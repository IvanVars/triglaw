/-!
# SiLaw.Basic: core types for Slovenian national law (PISRS) as Lean 4 data

Hand-written. Generated modules under `SiLaw/D`, `SiLaw/C`, and `SiLaw/Index.lean`
are produced by `tools/generate.py` from public Slovenian legislation data (PISRS /
lexifina/slovenia-law) and import only this file.

The law is plain data. Faults are data. Each check is a Boolean function, and each
generated check module proves, with `decide +kernel`, that the check returns exactly
the stated fault list. Core Lean 4 only: no Mathlib, no `native_decide`, no axioms,
no `sorry`.

## Heap-coded balanced binary tree

Following `degrootruben/lean-dutch-law` and `richardsondx/lean-canadian-law`, each
reference carries the heap code of the node it claims to target. Code `1` is the root;
reading from the lowest bit upward, `0` goes left and `1` goes right. Lookup is O(log n)
inside the Lean kernel with zero search. Code `0` (or any missing position) resolves to
`none`, placing that reference in the proved fault list.
-/

namespace SiLaw

/-- Balanced binary tree storing structural nodes in document order. -/
inductive T (α : Type) where
  | leaf : T α
  | node : T α → α → T α → T α

/-- O(log n) lookup by heap code `c` (root = 1; lowest bit: 0 = left, 1 = right). -/
def T.at {α : Type} : T α → Nat → Option α
  | .leaf, _ => none
  | .node l x r, c =>
    if c == 0 then none
    else if c == 1 then some x
    else if c % 2 == 0 then T.at l (c / 2) else T.at r (c / 2)

/-- Structural element of a Slovenian legal act:
    - `kind`: `"clen"` (article), `"poglavje"` (chapter), `"oddelek"` (section), `"del"` (part), ...
    - `nr`: canonical number (`"1"`, `"3a"`, `"68"`, `"I"`), `""` if unnumbered.
    - `parent`: heap code of the enclosing heading (`0` = act root).
    - `live`: `false` if explicitly repealed (`prenehal veljati` / `črtan` / `razveljavljen`).
    - `subs`: space-separated odstavki and točke present in this article (e.g. `"1 2 2.1 2.2 3"`).
    Full legal text stays in the source cache, not inside Lean. -/
structure Node where
  kind : String
  nr : String
  parent : Nat
  live : Bool
  subs : String

/-- One Slovenian legal act (Ustava, zakon, uredba, pravilnik, sklep). -/
structure Act where
  id : String
  kind : String
  shortName : String
  title : String
  inForce : String
  nodes : T Node

/-- Placeholder for a target act not present in the in-force index. -/
def Act.absent : Act := ⟨"", "", "", "", "", .leaf⟩

/-- Check whether the ancestor chain starting at `c` contains `w` as a subsequence. -/
def within (t : T Node) : Nat → List (String × String) → Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | fuel + 1, (k, n) :: w, c =>
    match t.at c with
    | none => false
    | some x =>
      if x.kind == k && x.nr == n then within t fuel w x.parent
      else within t fuel ((k, n) :: w) x.parent

/-- Check whether `subs` (space-separated tokens) contains `sub`, or `sub == ""`. -/
def hasSub (subs sub : String) : Bool :=
  if sub == "" then true
  else (subs.splitOn " ").contains sub

/-- Verify that the node at `pos` in `t` has the expected `kind`, `nr`, and containers `w`. -/
def hits (t : T Node) (kind nr : String) (w : List (String × String)) (pos : Nat) : Option Node :=
  match t.at pos with
  | none => none
  | some x => if x.kind == kind && x.nr == nr && within t 32 w x.parent then some x else none

/-- Internal cross-reference within the host act (e.g. "iz 2. odstavka 15. člena tega zakona"). -/
structure IRef where
  site : String
  kind : String
  nr : String
  sub : String
  w : List (String × String)
  pos : Nat

/-- Internal references whose target node does not exist in the host act. -/
def intFaults (a : Act) : List IRef → List (String × String × String)
  | [] => []
  | q :: qs =>
    match hits a.nodes q.kind q.nr q.w q.pos with
    | some _ => intFaults a qs
    | none => (q.site, q.kind, q.nr) :: intFaults a qs

/-- Internal references whose target article exists, but whose target odstavek/sub does not. -/
def intSubFaults (a : Act) : List IRef → List (String × String × String × String)
  | [] => []
  | q :: qs =>
    match hits a.nodes q.kind q.nr q.w q.pos with
    | some x =>
      if hasSub x.subs q.sub then intSubFaults a qs
      else (q.site, q.kind, q.nr, q.sub) :: intSubFaults a qs
    | none => intSubFaults a qs

/-- Internal references that resolve to a repealed (`črtan` / `razveljavljen`) article. -/
def intRepealed (a : Act) : List IRef → List (String × String × String)
  | [] => []
  | q :: qs =>
    match hits a.nodes q.kind q.nr q.w q.pos with
    | some x => if x.live then intRepealed a qs else (q.site, q.kind, q.nr) :: intRepealed a qs
    | none => intRepealed a qs

/-- External cross-reference to another Slovenian act (e.g. "po 15. členu ZGD-1"). -/
structure ERef where
  site : String
  actId : String
  ipos : Nat
  tgt : Act
  kind : String
  nr : String
  sub : String
  w : List (String × String)
  pos : Nat

/-- Verify that `q.actId` sits at `q.ipos` in the act index and matches `q.tgt`. -/
def actOk (index : T String) (q : ERef) : Bool :=
  match index.at q.ipos with
  | some b => b == q.actId && q.tgt.id == q.actId
  | none => false

/-- External references whose target act is not in the in-force index. -/
def extActFaults (index : T String) : List ERef → List (String × String)
  | [] => []
  | q :: qs => if actOk index q then extActFaults index qs else (q.site, q.actId) :: extActFaults index qs

/-- External references whose target act is in force, but whose target article does not exist. -/
def extNodeFaults (index : T String) : List ERef → List (String × String × String × String)
  | [] => []
  | q :: qs =>
    if actOk index q && q.kind != "" then
      match hits q.tgt.nodes q.kind q.nr q.w q.pos with
      | some _ => extNodeFaults index qs
      | none => (q.site, q.actId, q.kind, q.nr) :: extNodeFaults index qs
    else extNodeFaults index qs

/-- External references that resolve to a repealed article in the target act. -/
def extRepealed (index : T String) : List ERef → List (String × String × String × String)
  | [] => []
  | q :: qs =>
    if actOk index q && q.kind != "" then
      match hits q.tgt.nodes q.kind q.nr q.w q.pos with
      | some x => if x.live then extRepealed index qs else (q.site, q.actId, q.kind, q.nr) :: extRepealed index qs
      | none => extRepealed index qs
    else extRepealed index qs

end SiLaw
