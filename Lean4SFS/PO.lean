import SFS
import Assert

/-!
# PO:  proof obligations (`.po`) to Lean theorems

The SFS Proof Assistant's `VCgen.py` writes a model's verification conditions -- its initial proof
obligations -- to `<model>_0.po`, as BLESS's proof.txt writes theorems:  each a `Theorem
Part::Name` line, then `P [line] << ... >>`, `S [line] ...` (the body of a transition's `do action`,
or `->`), `Q [line] << ... >>`.  The file declares each part's occurrences (`Occurrences Part :
s, n, ...`, its ports and states) and ends with the part's labelled assertions, which the
obligations call (`PACE(now)`).  Its lines are at most 100 columns (2026-11-29):  a declaration
continues on indented lines, a comment (the header, an obligation's why) on lines starting `--  `,
a formula on any following line, all read back joined.  The theorems it writes have lines of at most
120 columns (2026-11-30, `wrapFormula`).  Obligations derived from generation `n` go to `<model>_<n+1>.po`
(`ReduceComposite.py`):  each is named for its parent with `.1`, `.2`, ... appended (in Lean, one
name component, `«T3_PACE_LRL_AFTER_VP.1»`) and has `From: parent` and `By: rule` lines, kept in its
doc comment.

This file reads a `.po` and writes a `.lean` beside it, one theorem per obligation, to be proved
(or, when the `.po` is in its design's `PO` folder and the design has a `Lean` folder, there:
`leanFile`):

    lake env lean --run PO.lean "<dir>/VVI_0.po"      -- writes <dir>/VVI_0.lean
    lake env lean --run PO.lean "<design>/PO/PCA_0.po"      -- writes <design>/Lean/PCA_0.lean

Each theorem states `holds (cond% << Name : decls : (P) implies (Q) >>)`:
- the part's assumptions (`Assume Part [n] << A >>`, its `@Assert{k=AssertKind::'assume'}`s)
  are a hypothesis of every theorem:  `(A) implies ((P) implies (Q))`;
- the labelled assertions' calls are expanded first, by textual substitution
  (`SFS.Assert.expandAssertCalls`), as `sysml%` does;
- with `S ->`, the obligation is `P implies Q` at every instant `now`;
- a `P [n] << true >>` (a state with no assertion and no guard, true in BLESS) is left out:  the
  theorem states `(Q)`, or `(A) implies (Q)`, since the literal `true` is a value set, not a
  proposition;
- with a `do action`, it is the Hoare triple `Triple(P, effect, Q)`, unfolded as `SFS.Triple` is
  defined:  `P` with `now` read as `birth(effect)` implies `Q` with `now` read as
  `effectiveEnd(effect)`.  Stated for every `effect`, it is proved only with the effect's semantics:
  reducing it (`Sequence`, `Send`, `Assignment`, ...) is what derives the next generation's
  obligations.  The `do action`'s text is in the theorem's doc comment;
- the part's occurrences the formula names are declared `~Occurrence`, so that a port stands as the
  condition that an event is at it (`s@now`), but those a `Values: c` line names (VCgen's value
  VCs of a connection, `c = e`, c its value there);
- `holds` (below) closes the `cond%` reading over all its arguments:  the names it binds, the
  features `I[[d::f,t]]` names, and the instant `now`.

It also holds what a proof of a part puts together (2026-11-10):  `po_apply`, which applies a
generated theorem by unification; lemmas that ReduceComposite's and ReduceAtomic's obligations
imply the ones they were derived from (`reduce_succession`, `reduce_if_then`,
`reduce_if_then_else`, `reduce_send_event_port`, `reduce_assignment`, `triple_send_assign`, ...),
given the actions' semantics; and
`machine_correct`, that a part whose state machine's VCs hold is correct (`Machine`, `Run`,
`VCs`, `Correct`).  The SFS Proof Assistant's `Examples/VVI/VVI.lean` proves VVI correct with them.
-/

namespace PO

/-- `holds f`:  `f`, a proposition or a function giving one, is true for all its arguments --
`∀ x₁ ... xₙ, f x₁ ... xₙ`, whatever binders `cond%` gives a formula. -/
class Holds (α : Sort u) where
  holds : α → Prop

instance : Holds Prop := ⟨id⟩

instance {β : Sort v} {α : Sort u} [Holds α] : Holds (β → α) :=
  ⟨fun f => ∀ b, Holds.holds (f b)⟩

export Holds (holds)

/-! ## Applying an obligation -/

/-- `po_apply h hA hP`:  the conclusion of obligation `h` -- a theorem `holds (cond% << ... :
(A) implies ((P) implies (Q)) >>)` of a generated file -- from its assumptions `hA` and its
precondition `hP`.  Its binders (the names the formula binds, its features, `now`) are found by
unifying `Q` with the goal, whatever order `cond%` binds them in. -/
syntax "po_apply " term:max ppSpace term:max ppSpace term:max : tactic
macro_rules
  | `(tactic| po_apply $h $a $p) => `(tactic| first
      | exact $h _ $a $p
      | exact $h _ _ $a $p
      | exact $h _ _ _ $a $p
      | exact $h _ _ _ _ $a $p
      | exact $h _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a $p)

/-- `po_conclude h hA`:  the conclusion of obligation `h` whose precondition is true -- a theorem
`holds (cond% << ... : (A) implies (Q) >>)`, as `PO.lean` writes one whose `P` is `true` (Serban's
theorem of a state with no assertion, 2026-11-30) -- from its assumptions `hA`, its binders found
by unifying `Q` with the goal, as `po_apply`'s. -/
syntax "po_conclude " term:max ppSpace term:max : tactic
macro_rules
  | `(tactic| po_conclude $h $a) => `(tactic| first
      | exact $h _ $a
      | exact $h _ _ $a
      | exact $h _ _ _ $a
      | exact $h _ _ _ _ $a
      | exact $h _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a
      | exact $h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $a)

/-! ## Propositional obligations (2026-12-07)

An obligation that is propositional in its atoms -- a projection of its precondition, an atom
`a = a` -- is proved by `po_tauto`:  it unfolds the formula language's connectives on
propositions, `and`, `or`, `=` (`Assert.DSLAnd`, `DSLOr`, `DSLEq`, by `dsl_and`, `dsl_or`,
`dsl_eq`), and nothing else, then `tauto`.  Until SFS.lean's models were made opaque
(`Classical.choice` of their witnesses, the same day), `unfold_projs` unfolded its primitives to
their consistency witnesses -- `portEventModel`'s `PortEvent` was `False` -- and `tauto` then
proved anything from a precondition with `p@now`, a statement about that witness, not the model.
The models are opaque now, so that cannot happen -- and port events and arrivals are no longer
models at all, but hypotheses (`[PortEventFn] [ArrivalFn]`, 2026-12-09), with nothing to unfold;
`po_tauto` still unfolds no more than it needs. -/

theorem dsl_and (a b : Prop) : SFS.Assert.DSLAnd.conj a b = (a ∧ b) := rfl
theorem dsl_or (a b : Prop) : SFS.Assert.DSLOr.disj a b = (a ∨ b) := rfl
theorem dsl_eq {α : Type _} (a b : α) : SFS.Assert.DSLEq.eq a b = (a = b) := rfl

/-- Two literals of one enumeration are the same value set just when they are the same literal
(`SFS.enumItem_injective`, 2026-12-08):  with it `simp` decides a test of an enumeration
attribute against literals, `I[[Part::la,now]] = LastAction::StartPriming`, once the attribute's
literal is known. -/
theorem enumItem_eq_iff {e l l' : String} : SFS.enumItem e l = SFS.enumItem e l' ↔ l = l' :=
  ⟨fun h => (SFS.enumItem_injective _ _ _ _ h).2, fun h => h ▸ rfl⟩

theorem enumItem_ne {e l l' : String} (h : l ≠ l') : SFS.enumItem e l ≠ SFS.enumItem e l' :=
  fun h' => h (enumItem_eq_iff.mp h')

/-- `po_tauto`:  a propositional obligation (see above), its connectives unfolded, SFS.lean's
primitives not.  `tauto` only if the unfolding leaves a goal (it closes `a = a`, an enumeration
literal assigned its own value, 2026-12-07). -/
macro "po_tauto" : tactic => `(tactic| (
  simp only [holds, id]; intros
  try simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at *
  all_goals tauto))

/-- `po_last`:  the conclusion is a conjunct of the precondition -- a composed connection's
(VCgen --compose, 2026-12-08), whose precondition is the sending component's assumptions and
then its guaranty, and whose conclusion is the receiving one's assumption, the same.  Peels
the precondition's conjunctions, left to right, until one is the goal; no `tauto`, which may
search the many assumptions too long. -/
macro "po_last" : tactic => `(tactic| (
  simp only [holds, id]; intros; rename_i hP
  repeat (first | exact hP | obtain ⟨-, hP⟩ := hP)))

/-! ## Reductions are sound

ReduceComposite and ReduceAtomic replace an obligation by obligations that imply it.  These
lemmas say so:  with the semantics of the action an obligation is about -- facts the SFS library
states but the Lean models leave opaque, so they are hypotheses here -- the derived obligations
(implications, `Imp`) give the triple they were derived from. -/

section Soundness
open SFS

/-- `P -> Q` at every instant:  what an `S ->` obligation states (its assumptions given). -/
def Imp (P Q : Condition) : Prop := ∀ t, P t → Q t

/-- `P and Q`, pointwise. -/
def Cand (P Q : Condition) : Condition := fun t => P t ∧ Q t

/-- ReduceComposite's succession (rule `Sequence` with `Consequence`):  `P -> P₁`, a span from
the first subaction `a₁` to the last `aₖ` (`span_one`, `span_step`:  the triples of the actions
and the successions' assertions carried across them), and `Qₖ -> Q`, give `<<P>> s <<Q>>`. -/
theorem reduce_succession {P P₁ Qₖ Q : Condition} {s a₁ aₖ : Occurrence}
    (hP : Imp P P₁) (hstart : CarryStart P₁ s a₁) (hspan : Span P₁ a₁ aₖ Qₖ)
    (hdone : CarryDone Qₖ aₖ s) (hQ : Imp Qₖ Q) : Triple P s Q :=
  triple_consequence hP (triple_sequence hstart hspan hdone) hQ

/-- `not G`, pointwise:  an `if`'s test false. -/
def Cnot (G : Condition) : Condition := fun t => ¬ G t

/-- ReduceComposite's `if` without `else` (rule `IfThen`, SFS's `triple_ifThen`), the test `G`
read from the model:  `P and G -> PT` (the branch's precondition:  its outline's, else `P and G`
itself, `fun _ h => h`), carried to the branch's start, the tick after the `if`'s
(`CarryTest`), the branch's triple `<<PT>> th <<Q>>`, and `P and not G -> Q` (the obligation
`<<P and not B>> -> <<Q>>`) give `<<P>> a <<Q>>`.  The `if`'s semantics (`IfThenSemantics`) and
the carry are hypotheses, as `reduce_succession`'s carries are. -/
theorem reduce_if_then {P PT Q G : Condition} {a th : Occurrence}
    (hsem : IfThenSemantics G a th)
    (hB : Imp (Cand P G) PT) (hc : CarryTest PT a th) (hth : Triple PT th Q)
    (hnB : Imp (Cand P (Cnot G)) Q) : Triple P a Q :=
  triple_ifThen hsem (fun t h => hB t h) hc hth (fun t h => hnB t h)

/-- ReduceComposite's `if` with `else` (rule `IfThenElse`, SFS's `triple_ifThenElse`):  as
`reduce_if_then`, the else branch `el` taking `P and not G -> PE`, carried to its start, and
its triple `<<PE>> el <<Q>>`. -/
theorem reduce_if_then_else {P PT PE Q G : Condition} {a th el : Occurrence}
    (hsem : IfThenElseSemantics G a th el)
    (hB : Imp (Cand P G) PT) (hct : CarryTest PT a th) (hth : Triple PT th Q)
    (hnB : Imp (Cand P (Cnot G)) PE) (hce : CarryTest PE a el) (hel : Triple PE el Q) :
    Triple P a Q :=
  triple_ifThenElse hsem (fun t h => hB t h) hct hth (fun t h => hnB t h) hce hel

/-- ReduceAtomic's SendEventPort:  a send `a` via event port `port` whose guaranty is `M`.
`P -> M` and `P and port@now and Occurs(port,now) -> Q` give `<<P>> a <<Q>>`, and `M` when the
send starts:  what a receiver relies on.  The send's semantics, as its proof uses them:  `P` holds
across it (it takes microsteps and changes nothing in its context, `Unchanged`), and its event at
`port` occurs when it is done (`Occurs`, 2026-11-17; so it is `port@now` then too):  a send via the
part's own port is done when its payload is loaded (`SFS.send_event_occurs`). -/
theorem reduce_send_event_port [PortEventFn] {P Q M : Condition} {a port : Occurrence}
    (hacross : P (birth a) → P (effectiveEnd a)) (hev : Occurs port (effectiveEnd a))
    (hM : Imp P M) (hQ : Imp (Cand P (fun t => PortEvent port t ∧ Occurs port t)) Q) :
    Triple P a Q ∧ (P (birth a) → M (birth a)) :=
  ⟨fun hp => hQ _ ⟨hacross hp, occurs_portEvent hev, hev⟩, hM _⟩

/-- ReduceAtomic's SendDataPort (2026-12-08):  a send `a` via an out data port, `send p.itm via p`,
puts out the value the port's item was assigned, and changes nothing in its context.  Its
semantics, as the proof uses them:  `P` holds across it.  `P -> Q` gives `<<P>> a <<Q>>`;  and
`P -> V`, `V` the port's guaranties and value, gives `V` when the send starts:  what a receiver
connected to the port relies on. -/
theorem reduce_send_data_port {P Q V : Condition} {a : Occurrence}
    (hacross : P (birth a) → P (effectiveEnd a)) (hV : Imp P V) (hQ : Imp P Q) :
    Triple P a Q ∧ (P (birth a) → V (birth a)) :=
  ⟨fun hp => hQ _ (hacross hp), hV _⟩

/-- ReduceAtomic's Assignment:  `P -> Qsub`, `Qsub` being `Q` with the assigned feature's value
`I[[Part::f,now]]` replaced by the expression's, gives `<<P>> a <<Q>>`.  The assignment's
semantics, as its proof uses them:  `Qsub` when it starts gives `Q` when it is done
(`AssignmentSemantics`, `subst_wp`:  `f` then holds the value, nothing else changed). -/
theorem reduce_assignment {P Q Qsub : Condition} {a : Occurrence}
    (hwp : Qsub (birth a) → Q (effectiveEnd a)) (h : Imp P Qsub) : Triple P a Q :=
  fun hp => hwp (h _ hp)

/-- ReduceAtomic's Accept:  an accept `a`, a transition's effect taking the event its dispatch on
`Arrived(port)` found.  `P -> Q` gives `<<P>> a <<Q>>`.  The accept's semantics, as its proof uses
them:  `P` holds across it (within a transition it takes microsteps, and it changes nothing in its
context, `Unchanged`). -/
theorem reduce_accept {P Q : Condition} {a : Occurrence}
    (hacross : P (birth a) → P (effectiveEnd a)) (h : Imp P Q) : Triple P a Q :=
  fun hp => h _ (hacross hp)

/-- A transition `a` and its effect `eff`:  a precondition true when the transition starts still
holds when its effect starts (`CarryTest`; carry a consequence of the transition's precondition,
not its `NoneSince`), and the transition is done when its effect is.  Then the effect's triple is
the transition's. -/
theorem triple_via_effect {P Q : Condition} {a eff : Occurrence}
    (hc : CarryTest P a eff) (he : effectiveEnd eff = effectiveEnd a) (h : Triple P eff Q) :
    Triple P a Q :=
  fun hp => he ▸ h (hc hp)

/-- A transition `a` with no effect, its VC `P -> Q`:  `Q`, true when it starts, still holds when
it is done (it takes microsteps, in which nothing in its context changes). -/
theorem triple_no_effect {P Q : Condition} {a : Occurrence}
    (hacross : Q (birth a) → Q (effectiveEnd a)) (h : Imp P Q) : Triple P a Q :=
  fun hp => hacross (h _ hp)

/-- The facts about a transition `a` whose effect is `first start; then send ... via port; then
assign f := e; then done;` that its reduction uses:  its effect `eff`, the send `a₁` and the
assignment `a₂`; the send's precondition `P₁` -- which the transition's precondition `P` gives
when the transition starts -- carried to the effect's start and on to the send's (as
`triple_dispatch` carries `P₁`, not `P`:  `P`'s `NoneSince` does not hold a microstep later, the
dispatch condition having held); the successions' assertions `R` (the send's postcondition) and
`Q₂` (the assignment's) carried across them; the send's and the assignment's semantics
(`reduce_send_event_port`, `reduce_assignment`, `Qsub` the assignment's wp). -/
def SendAssign [PortEventFn] (P₁ R Q₂ Qsub : Condition) (port a : Occurrence) : Prop :=
  ∃ eff a₁ a₂ : Occurrence,
    CarryTest P₁ a eff ∧ effectiveEnd eff = effectiveEnd a ∧
    CarryStart P₁ eff a₁ ∧ Carry R a₁ a₂ ∧ CarryDone Q₂ a₂ eff ∧
    (P₁ (birth a₁) → P₁ (effectiveEnd a₁)) ∧ Occurs port (effectiveEnd a₁) ∧
    (Qsub (birth a₂) → Q₂ (effectiveEnd a₂))

/-- A transition whose effect sends then assigns:  its VC `<<P>> a <<Q>>` from the obligations
ReduceComposite and ReduceAtomic derive from it -- `P -> P₁` (succession),
`P₁ and port@now and Occurs(port,now) -> R` (SendEventPort), `R -> Qsub` (Assignment), `Q₂ -> Q`
(succession).  (SendEventPort's other
obligation, `P₁ -> M(port)`, is the port's guaranty, `reduce_send_event_port`.) -/
theorem triple_send_assign [PortEventFn] {P P₁ R Q₂ Qsub Q : Condition} {port a : Occurrence}
    (hsem : SendAssign P₁ R Q₂ Qsub port a)
    (h₁ : Imp P P₁) (h₂ : Imp (Cand P₁ (fun t => PortEvent port t ∧ Occurs port t)) R)
    (h₃ : Imp R Qsub) (h₄ : Imp Q₂ Q) : Triple P a Q := by
  obtain ⟨eff, a₁, a₂, hc, he, hs, hcr, hd, hacross, hev, hwp⟩ := hsem
  have hsend : Triple P₁ a₁ R :=
    (reduce_send_event_port (M := P₁) hacross hev (fun _ h => h) h₂).1
  have hassign : Triple R a₂ Q₂ := reduce_assignment hwp h₃
  have heff : Triple P₁ eff Q :=
    reduce_succession (fun _ h => h) hs (span_step (span_one hsend) hcr hassign) hd h₄
  exact fun hP => he ▸ heff (hc (h₁ _ hP))

/-- The facts about a transition `a` whose effect is `first start; then accept ... via port;
then done;` (the event its dispatch on `Arrived(port)` found) that its reduction uses:  its effect
`eff` and the accept `a₁`; the accept's precondition `P₁` -- which the transition's precondition
gives when the transition starts -- carried to the effect's start, on to the accept's, across it
(`reduce_accept`), and on to the effect's done. -/
def AcceptEffect (P₁ : Condition) (a : Occurrence) : Prop :=
  ∃ eff a₁ : Occurrence,
    CarryTest P₁ a eff ∧ effectiveEnd eff = effectiveEnd a ∧
    CarryStart P₁ eff a₁ ∧ (P₁ (birth a₁) → P₁ (effectiveEnd a₁)) ∧ CarryDone P₁ a₁ eff

/-- A transition whose effect takes the event it dispatched on:  its VC `<<P>> a <<Q>>` from the
obligations ReduceComposite and ReduceAtomic derive from it -- `P -> P₁` (succession) and
`P₁ -> Q` (Accept, then succession; both trivially true when `P₁` is `Q`, as in VVI). -/
theorem triple_accept_effect {P P₁ Q : Condition} {a : Occurrence}
    (hsem : AcceptEffect P₁ a) (h₁ : Imp P P₁) (h₂ : Imp P₁ Q) : Triple P a Q := by
  obtain ⟨eff, a₁, hc, he, hs, hacross, hd⟩ := hsem
  have hacc : Triple P₁ a₁ P₁ := reduce_accept hacross (fun _ h => h)
  have heff : Triple P₁ eff Q := reduce_succession (fun _ h => h) hs (span_one hacc) hd h₂
  exact fun hP => he ▸ heff (hc (h₁ _ hP))

/-! ## A part is correct when its state machine's VCs are

BLESS's view of a FlatStates state machine:  states with assertions `M(s)`, the part's invariant
`I`, transitions from source to target with a condition `x` (guard and trigger; leaving a
complete state, also `NoneSince` the state's occurrence started).  Its VCs (VCgen) are, per
transition, `<<M(source) and x>> a <<M(target)>>` for each performance `a` (the effect reduced as
above); per complete state, `M(s) -> I`; per execution state, Serban's theorem, `M(s) -> x₁ or
... or xₙ` over the transitions leaving it.  A run is the transitions taken in order, by the
semantics of FlatStates:  each taken when its condition holds, each state's assertion, true when
it is entered, still true when the next transition is taken (a complete state's while waiting,
BLESS's semantics of suspension; an execution state's across its microsteps).

A complete state's history assertion (one with a shift `^`, 2026-11-30) is not still true then:
it holds at the state's entry, and at the dispatch a period later what holds is it AGED, each
shift a period longer (VCgen's `AGED(M(s))`, SFS's `aging`, `ago_rebase`).  So a state has a
`dispatch` assertion as well, what holds when a transition leaving it is taken -- its assertion,
but AGED for a history -- from which the transition's VC starts, and the invariant VC is the
assertion's, at entry. -/

/-- A state machine as its VCs see it.  `condition τ o` is transition `τ`'s condition when its
source state's occurrence is `o` (its `NoneSince` counts from `birth(o)`); `performs τ o a` says
`a` is a performance of `τ` leaving occurrence `o`, with the semantics its VC's proof uses. -/
structure Machine where
  State : Type
  Trans : Type
  assertion : State → Condition
  /-- what holds of state `s` when a transition leaving it is taken:  its assertion, unless it
  is a history read AGED at the dispatch -/
  dispatch : State → Condition := assertion
  invariant : Condition
  complete : State → Prop
  execution : State → Prop
  source : Trans → State
  target : Trans → State
  condition : Trans → Occurrence → Condition
  performs : Trans → Occurrence → Occurrence → Prop

/-- A transition's VC precondition, `M(source) and x` (`AGED(M(source)) and x` for a history). -/
def Machine.pre (m : Machine) (τ : m.Trans) (o : Occurrence) : Condition :=
  fun t => m.dispatch (m.source τ) t ∧ m.condition τ o t

/-- The machine's verification conditions (VCgen's, for a part's FlatStates machine). -/
structure VCs (m : Machine) : Prop where
  transition : ∀ τ o a, m.performs τ o a → Triple (m.pre τ o) a (m.assertion (m.target τ))
  invariant : ∀ s, m.complete s → Imp (m.assertion s) m.invariant
  serban : ∀ s, m.execution s → ∀ t, m.dispatch s t →
    ∃ τ, m.source τ = s ∧ ∀ o, m.condition τ o t

/-- The first `n` transitions of a run:  from state `state i` (its occurrence `stateOcc i`)
transition `step i` is taken, performed by `perf i`, to `state (i+1)`. -/
structure Run (m : Machine) (n : ℕ) where
  state : ℕ → m.State
  stateOcc : ℕ → Occurrence
  step : ℕ → m.Trans
  perf : ℕ → Occurrence
  source_step : ∀ i < n, m.source (step i) = state i
  target_step : ∀ i < n, m.target (step i) = state (i + 1)
  performs : ∀ i < n, m.performs (step i) (stateOcc i) (perf i)
  /-- a transition is taken when its condition holds (FlatStates:  a dispatch transition at the
  first instant one leaving its complete state does, `waitsForGuard`) -/
  taken : ∀ i < n, m.condition (step i) (stateOcc i) (birth (perf i))
  /-- a state's assertion, true when it is entered, still true when the next transition is taken --
  AGED, for a history (`dispatch`) -/
  persists : ∀ i, i + 1 < n →
    m.assertion (state (i + 1)) (effectiveEnd (perf i)) →
      m.dispatch (state (i + 1)) (birth (perf (i + 1)))

/-- A run is correct:  each state's assertion (AGED, for a history) holds when the transition
leaving it is taken, the part's invariant holds in each complete state when it is entered, no
execution state is left without an enabled transition, and the last state's assertion holds when
it is entered. -/
structure Correct (m : Machine) {n : ℕ} (r : Run m n) : Prop where
  assertion : ∀ i < n, m.dispatch (r.state i) (birth (r.perf i))
  invariant : ∀ i < n, m.complete (r.state (i + 1)) → m.invariant (effectiveEnd (r.perf i))
  progress : ∀ i < n, m.execution (r.state i) →
    ∃ τ, m.source τ = r.state i ∧ m.condition τ (r.stateOcc i) (birth (r.perf i))
  last : ∀ i, i + 1 = n → m.assertion (r.state n) (effectiveEnd (r.perf i))

/-- A part is correct when its state machine's VCs are (BLESS's soundness of its VCs):  every run
that starts with the initial state's assertion true is correct.  By induction on the run:  the
transition VC carries the source's assertion and the condition to the target's assertion, which
persists until the next transition. -/
theorem machine_correct (m : Machine) (vc : VCs m) {n : ℕ} (r : Run m n)
    (hinit : 0 < n → m.dispatch (r.state 0) (birth (r.perf 0))) : Correct m r := by
  have step : ∀ i < n, m.dispatch (r.state i) (birth (r.perf i)) →
      m.assertion (r.state (i + 1)) (effectiveEnd (r.perf i)) := by
    intro i hi h
    have ht := vc.transition _ _ _ (r.performs i hi)
      ⟨by rw [r.source_step i hi]; exact h, r.taken i hi⟩
    rwa [r.target_step i hi] at ht
  have hall : ∀ i < n, m.dispatch (r.state i) (birth (r.perf i)) := by
    intro i
    induction i with
    | zero => exact fun h0 => hinit h0
    | succ k ih =>
      intro hk
      exact r.persists k hk (step k (by omega) (ih (by omega)))
  refine ⟨hall, fun i hi hc => vc.invariant _ hc _ (step i hi (hall i hi)), ?_, ?_⟩
  · intro i hi he
    obtain ⟨τ, hs, hx⟩ := vc.serban _ he _ (hall i hi)
    exact ⟨τ, hs, hx _⟩
  · intro i hi
    subst hi
    exact step i (by omega) (hall i (by omega))

/-! ## A component with subcomponents is correct when its compositional VCs are

BLESS's view of a component with subcomponents (VCgen's `container_vcs`, 2026-11-30):  its
connections, each from a source end to a target end -- a subcomponent's out port to another's in
port, or across a delegation the component's own port to a subcomponent's, or a subcomponent's to
the component's -- and for each, an assertion at either end:  the source's guaranty (or, across a
delegation inward, the component's assumption), the target's assumption (or, outward, the
component's guaranty).  A value connection's ends state the value it carries (`AssertKind::value`):
its VC reads each as `c = e`, `c` the value.  The VCs are, per connection, the source end's assertion
implies the target end's, at every instant (a connection whose target asserts nothing is trivially
true, and has none).  The component's correctness is the assume-guarantee reading:  whatever a
connection's source end guarantees, its target end may assume. -/

/-- A component with subcomponents as its VCs see it:  its connections, each with the type of the
value it carries (`Unit` for one carrying none, an event or a guaranty about one), and its source
and target ends' assertions about it. -/
structure Composite where
  Conn : Type
  Val : Conn → Type
  source : (k : Conn) → Val k → Condition
  target : (k : Conn) → Val k → Condition

/-- Its verification conditions (VCgen's, for a component with subcomponents):  each connection's
source end's assertion implies its target end's, for each value it may carry. -/
structure Composite.VCs (c : Composite) : Prop where
  connection : ∀ k v, Imp (c.source k v) (c.target k v)

/-- A component with subcomponents is correct:  at every instant, what each connection's source
end asserts, its target end may rely on -- an assumption discharged by the guaranty connected to
it, a value expected the value sent. -/
def Composite.Correct (c : Composite) : Prop :=
  ∀ k v t, c.source k v t → c.target k v t

/-- A component with subcomponents is correct when its VCs are. -/
theorem composite_correct (c : Composite) (vc : c.VCs) : c.Correct :=
  fun k v t h => vc.connection k v t h

end Soundness

/-! ## Integer values

VCgen states each integer attribute's typing as an assumption, `0 <= I[[Part::f,now]]` for a
`Natural` (VCgen's `integer_typing`):  `SFS.IntLe` holds only between integers' value sets, so it
says the value set is an integer's.  With it, the comparisons of a guard's disjuncts
(`num_samples < 30 or num_samples = 30 or num_samples > 30`, Serban's theorem) are trichotomy. -/

section IntValues

open SFS

/-- `IsIntVal a`:  the value set `a` is some integer's. -/
def IsIntVal (a : Set Item) : Prop := ∃ z, a = ofInt z

theorem isIntVal_of_le_left {a b : Set Item} (h : IntLe a b) : IsIntVal a :=
  let ⟨m, _, ha, _, _⟩ := h; ⟨m, ha⟩

theorem isIntVal_of_le_right {a b : Set Item} (h : IntLe a b) : IsIntVal b :=
  let ⟨_, n, _, hb, _⟩ := h; ⟨n, hb⟩

theorem isIntVal_of_lt_left {a b : Set Item} (h : IntLt a b) : IsIntVal a :=
  let ⟨m, _, ha, _, _⟩ := h; ⟨m, ha⟩

theorem isIntVal_of_lt_right {a b : Set Item} (h : IntLt a b) : IsIntVal b :=
  let ⟨_, n, _, hb, _⟩ := h; ⟨n, hb⟩

/-- A numeral's value set (`numItem`) is an integer's. -/
theorem isIntVal_numeral (k : ℕ) : IsIntVal (OfNat.ofNat k : Set Item) := ⟨k, rfl⟩

theorem isIntVal_ofInt (z : ℤ) : IsIntVal (ofInt z) := ⟨z, rfl⟩

theorem isIntVal_sub {a b : Set Item} (ha : IsIntVal a) (hb : IsIntVal b) : IsIntVal (a - b) := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; exact ⟨m - n, ofInt_sub m n⟩

theorem isIntVal_add {a b : Set Item} (ha : IsIntVal a) (hb : IsIntVal b) : IsIntVal (a + b) := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; exact ⟨m + n, ofInt_add m n⟩

/-- Trichotomy of integers' value sets:  `a < b or a = b or a > b`, as the DSL writes it. -/
theorem intLt_trichotomy {a b : Set Item} (ha : IsIntVal a) (hb : IsIntVal b) :
    IntLt a b ∨ a = b ∨ IntLt b a := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb
  rcases lt_trichotomy m n with h | h | h
  · exact Or.inl (intLt_ofInt.mpr h)
  · exact Or.inr (Or.inl (congrArg ofInt h))
  · exact Or.inr (Or.inr (intLt_ofInt.mpr h))

/-- `a < b or a >= b` of integers' value sets, as the DSL writes it (`>=` is `b <= a`). -/
theorem intLt_or_intLe {a b : Set Item} (ha : IsIntVal a) (hb : IsIntVal b) :
    IntLt a b ∨ IntLe b a := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb
  rcases lt_or_ge m n with h | h
  · exact Or.inl (intLt_ofInt.mpr h)
  · exact Or.inr (intLe_ofInt.mpr h)

/-- A guard and its complement, as VCgen writes a pair of transitions' guards (`c and a < b`,
`not c or a >= b`):  one of them holds -- Serban's theorem for PO-SA's SupplemetalOxygenThread. -/
theorem and_lt_or_not_or_le (p : Prop) (a b : ℝ) : (p ∧ a < b) ∨ (¬p ∨ b ≤ a) := by
  by_cases hp : p
  · rcases lt_or_ge a b with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl hp)

end IntValues

/-! ## Text -/

def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `s` with each whole-word occurrence of a key of `subst` replaced by its value. -/
def replaceWords (subst : List (String × String)) (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if isIdChar cs[i]! && (i == 0 || !isIdChar cs[i - 1]!) then
      let mut j := i
      while j < cs.size && isIdChar cs[j]! do j := j + 1
      let w := String.ofList (cs.extract i j).toList
      out := out ++ (subst.lookup w).getD w
      i := j
    else
      out := out.push cs[i]!
      i := i + 1
  return out

/-- The whole words of `s` that are not feature names (`d::f`, `f` after `::`). -/
def wordsOf (s : String) : List String := Id.run do
  let cs := s.toList.toArray
  let mut ws : List String := []
  let mut i := 0
  while i < cs.size do
    if isIdChar cs[i]! && (i == 0 || !isIdChar cs[i - 1]!) then
      let mut j := i
      while j < cs.size && isIdChar cs[j]! do j := j + 1
      let afterColons := i ≥ 2 && cs[i - 1]! == ':' && cs[i - 2]! == ':'
      let beforeColons := j + 1 < cs.size && cs[j]! == ':' && cs[j + 1]! == ':'
      unless afterColons || beforeColons do
        ws := ws ++ [String.ofList (cs.extract i j).toList]
      i := j
    else i := i + 1
  return ws.eraseDups

/-- The words of `s` as features and as anything else (2026-12-07):  a word right after `::` within
`I[[...]]` is a feature (`I[[d::f,t]]`'s `f`), any other (`d`, a port, a variable) is not. -/
def featureUses (s : String) : List String × List String := Id.run do
  let cs := s.toList.toArray
  let mut feats : List String := []
  let mut others : List String := []
  let mut depth := 0
  let mut i := 0
  while i < cs.size do
    if i + 2 < cs.size && cs[i]! == 'I' && cs[i + 1]! == '[' && cs[i + 2]! == '[' &&
        (i == 0 || !isIdChar cs[i - 1]!) then
      depth := depth + 1
      i := i + 3
    else if i + 1 < cs.size && cs[i]! == ']' && cs[i + 1]! == ']' && depth > 0 then
      depth := depth - 1
      i := i + 2
    else if isIdChar cs[i]! && (i == 0 || !isIdChar cs[i - 1]!) then
      let mut j := i
      while j < cs.size && isIdChar cs[j]! do j := j + 1
      let w := String.ofList (cs.extract i j).toList
      let afterColons := i ≥ 2 && cs[i - 1]! == ':' && cs[i - 2]! == ':'
      if afterColons && depth > 0 then feats := feats ++ [w] else others := others ++ [w]
      i := j
    else i := i + 1
  return (feats.eraseDups, others.eraseDups)

/-- `s` with each feature use (`featureUses`) of a word in `clash` renamed `w_feature`
(2026-12-07):  in one formula a name may be a port's and a record's field's (the Open PCA Pump's
`vtbi`, `I[[vtbi::itm::value,now]]` and `I[[Prescription_Checker::myRx::vtbi,now]]`), and
`cond%` binds one name once -- an occurrence, or a feature.  A feature in `I[[d::f,t]]` is a
variable `holds` closes over, so renaming it, the same in the whole theorem, says the same. -/
def renameFeatureUses (clash : List String) (s : String) : String := Id.run do
  if clash.isEmpty then return s
  let cs := s.toList.toArray
  let mut out := ""
  let mut depth := 0
  let mut i := 0
  while i < cs.size do
    if i + 2 < cs.size && cs[i]! == 'I' && cs[i + 1]! == '[' && cs[i + 2]! == '[' &&
        (i == 0 || !isIdChar cs[i - 1]!) then
      depth := depth + 1
      out := out ++ "I[["
      i := i + 3
    else if i + 1 < cs.size && cs[i]! == ']' && cs[i + 1]! == ']' && depth > 0 then
      depth := depth - 1
      out := out ++ "]]"
      i := i + 2
    else if isIdChar cs[i]! && (i == 0 || !isIdChar cs[i - 1]!) then
      let mut j := i
      while j < cs.size && isIdChar cs[j]! do j := j + 1
      let w := String.ofList (cs.extract i j).toList
      let afterColons := i ≥ 2 && cs[i - 1]! == ':' && cs[i - 2]! == ':'
      out := out ++ (if afterColons && depth > 0 && clash.contains w then w ++ "_feature" else w)
      i := j
    else
      out := out.push cs[i]!
      i := i + 1
  return out

/-- `s` with every run of whitespace a single space, none at the ends. -/
def collapse (s : String) : String :=
  " ".intercalate ((s.toList.splitBy (fun a b => a.isWhitespace == b.isWhitespace)).filterMap
    fun run => if run.all Char.isWhitespace then none else some (String.ofList run))

/-- How many more parentheses `t` opens than it closes. -/
def parenDelta (t : String) : Int :=
  (t.toList.filter (· == '(')).length - (t.toList.filter (· == ')')).length

/-- `s`, a formula, as lines of at most `width` columns (2026-11-30), the first indented `ind`,
the rest `ind + 2`:  each line as long as it may be, broken at a space at the shallowest nesting
(the fewest parentheses open) in its second half, before a connective (`and`, `or`, `implies`,
`iff`, `then`, `else`) where it can, else the latest such space.  A word longer than the width
has a line of its own.  Whitespace is all that changes, so `collapse` gives the formula back. -/
def wrapFormula (s : String) (ind : Nat) (width : Nat := 120) : List String := Id.run do
  let toks := ((collapse s).splitOn " ").toArray
  let mut depth : Array Int := #[]
  let mut d : Int := 0
  for t in toks do
    depth := depth.push d
    d := d + parenDelta t
  let conn := ["and", "or", "implies", "iff", "then", "else"]
  let mut lines : List String := []
  let mut start := 0
  while start < toks.size do
    -- a word too long for the line is moved left until it fits, but no further than column 1
    let pad0 := if lines.isEmpty then ind else ind + 2
    let pad := if toks[start]!.length + pad0 > width then max 1 (width - toks[start]!.length) else pad0
    let avail := width - pad
    let mut j := start + 1
    let mut len := toks[start]!.length
    while j < toks.size && len + 1 + toks[j]!.length ≤ avail do
      len := len + 1 + toks[j]!.length
      j := j + 1
    let mut brk := j
    if j < toks.size then
      -- the line toks[start:k] for each k in (start, j], at least half the width long
      let mut best : Option (Int × Nat × Nat) := none
      let mut l := toks[start]!.length
      for k in [start + 1:j + 1] do
        if 2 * l ≥ avail then
          let score : Int × Nat × Nat :=
            (depth[k]!, if conn.contains toks[k]! then 0 else 1, toks.size - k)
          if best.all (fun b => score.1 < b.1 ∨ (score.1 = b.1 ∧ (score.2.1 < b.2.1 ∨
              (score.2.1 = b.2.1 ∧ score.2.2 < b.2.2)))) then
            best := some score
            brk := k
        if k < toks.size then l := l + 1 + toks[k]!.length
    lines := lines ++ [String.ofList (List.replicate pad ' ') ++ " ".intercalate (toks.extract start brk).toList]
    start := brk
  return lines

def startsWith (s p : String) : Bool := s.toList.take p.length == p.toList

def dropChars (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)

/-- `<< body >>`'s body. -/
def unwrap (s : String) : String :=
  let t := collapse s
  let t := if startsWith t "<<" then collapse (dropChars 2 t) else t
  let r := t.toList.reverse
  if r.take 2 == ['>', '>'] then collapse (String.ofList (r.drop 2).reverse) else t

/-- `[n] rest` (after a `P `, `S ` or `Q `):  `n` and `rest`. -/
def bracketed (s : String) : Option Nat × String :=
  match s.toList with
  | '[' :: cs =>
    let (n, rest) := cs.span (· != ']')
    (String.ofList n |>.toNat?, collapse (String.ofList (rest.drop 1)))
  | _ => (none, s)

/-! ## The `.po` file -/

structure Obligation where
  part : String
  name : String
  why : String
  block : List String    -- the P, S and Q lines, as written
  pre : String
  effect : Option String -- the do action's body; none for `->`
  post : String
  deriving Inhabited

structure Labelled where
  part : String
  name : String
  formula : String
  deriving Inhabited

structure File where
  source : String
  occurrences : List (String × List String)
  assumptions : List (String × String) := []  -- (part, formula):  `Assume Part [n] << A >>`
  obligations : Array Obligation
  labelled : Array Labelled
  deriving Inhabited

/-- The `P`/`Q` formula of the lines from `lines[i]` (which starts with `tag [`) up to (not
including) the first line `stop` accepts. -/
def gather (lines : Array String) (i : Nat) (stop : String → Bool) : List String × Nat := Id.run do
  let mut j := i + 1
  while j < lines.size && !stop lines[j]! do j := j + 1
  return ((lines.extract i j).toList, j)

def parse (text : String) : Except String File := do
  let lines := (text.splitOn "\n").toArray
  let mut file : File := default
  let mut i := 0
  let mut why := ""
  let mut inLabelled := Bool.false
  let mut labelOwner : Option (String × String) := none
  while i < lines.size do
    let ln := lines[i]!
    if i == 0 && startsWith ln "-- " then
      -- the header, `-- Tool: what`:  `-- VCgen: verification conditions of VVI.sysml`,
      -- `-- ReduceComposite: VVI_0.po with successions reduced`
      let what := match ln.splitOn ": " with
        | _ :: rest@(_ :: _) => ": ".intercalate rest
        | _ => dropChars 3 ln
      file := { file with source := collapse what }
      i := i + 1
      -- its continuation lines, `--   B.sysml, ...` (lines are at most 100 columns, 2026-11-29)
      while i < lines.size && startsWith lines[i]! "--  " do
        file := { file with source := file.source ++ " " ++ collapse (dropChars 2 lines[i]!) }
        i := i + 1
    else if startsWith ln "-- Labelled assertions" then
      inLabelled := Bool.true; i := i + 1
    else if startsWith ln "Occurrences " then
      -- with its continuation lines, indented
      let (ls, j) := gather lines i (fun l => !startsWith l " ")
      let ln := " ".intercalate ls
      match (dropChars "Occurrences ".length ln).splitOn " : " with
      | [part, names] =>
        let ns := (names.splitOn ",").map collapse |>.filter (· != "")
        file := { file with occurrences := file.occurrences ++ [(collapse part, ns)] }
      | _ => throw s!"line {i + 1}: expected `Occurrences Part : a, b, ...`"
      i := j
    else if startsWith ln "Assume " then
      -- `Assume Part [n] << A >>`:  a hypothesis of every obligation of Part, with its
      -- continuation lines, indented
      let (ls, j) := gather lines i (fun l => !startsWith l " ")
      let ln := " ".intercalate ls
      match (dropChars "Assume ".length ln).splitOn " [" with
      | part :: rest@(_ :: _) =>
        let (_, a) := bracketed ("[" ++ " [".intercalate rest)
        file := { file with assumptions := file.assumptions ++ [(collapse part, unwrap a)] }
      | _ => throw s!"line {i + 1}: expected `Assume Part [n] << A >>`"
      i := j
    else if inLabelled && startsWith ln "-- " then
      -- `-- NAME:  on OWNER[, for PART][, kind]`:  `for PART` (2026-12-01) when it is written
      -- outside the part, in an imported package (VCgen's `visible_defs`)
      match (dropChars 3 ln).splitOn ":  on " with
      | [name, rest] =>
        let segs := (rest.splitOn ",").map collapse
        let owner := segs.head!
        let part := match segs.find? (startsWith · "for ") with
          | some p => collapse (dropChars 4 p)
          | none => collapse ((owner.splitOn "::").head!)
        labelOwner := some (collapse name, part)
      | _ => labelOwner := none
      i := i + 1
    else if inLabelled && startsWith ln "[" then
      let (ls, j) := gather lines i (fun l => collapse l == "")
      let (_, first) := bracketed (collapse (ls.head!))
      let formula := collapse (" ".intercalate (first :: ls.tail))
      if let some (name, part) := labelOwner then
        file := { file with labelled := file.labelled.push { part, name, formula } }
      i := j
    else if startsWith ln "--  " then
      -- a comment's continuation line
      why := why ++ " " ++ collapse (dropChars 2 ln); i := i + 1
    else if startsWith ln "-- " then
      why := dropChars 3 ln; i := i + 1
    else if startsWith ln "Theorem " then
      let qn := collapse (dropChars "Theorem ".length ln)
      let (part, name) := match qn.splitOn "::" with
        | [p, n] => (p, n)
        | _ => ("", qn)
      -- a derived obligation's `From: parent` and `By: rule` lines
      let mut a := i + 1
      while a < lines.size && (startsWith lines[a]! "From: " || startsWith lines[a]! "By: " ||
          startsWith lines[a]! "Values: ") do
        a := a + 1
      let attrs := (lines.extract (i + 1) a).toList
      let (pLines, j) := gather lines a (startsWith · "S [")
      let (sLines, k) := gather lines j (startsWith · "Q [")
      let (qLines, m) := gather lines k (fun l => collapse l == "")
      if pLines.isEmpty || sLines.isEmpty || qLines.isEmpty then
        throw s!"line {i + 1}: {qn} lacks a P, S or Q line"
      let pre := unwrap (" ".intercalate ((bracketed (dropChars 2 pLines.head!)).2 :: pLines.tail))
      let post := unwrap (" ".intercalate ((bracketed (dropChars 2 qLines.head!)).2 :: qLines.tail))
      let sHead := (bracketed (dropChars 2 sLines.head!)).2
      -- `S [n] ` is as wide as the do action's indentation in the following lines
      let width := (sLines.head!.toList.takeWhile (· != ']')).length + 2
      let effect : Option String :=
        if sHead == "->" then none else some ("\n".intercalate (sLines.map (dropChars width)))
      let o : Obligation :=
        { part := part, name := name, why := why, block := attrs ++ pLines ++ sLines ++ qLines,
          pre := pre, effect := effect, post := post }
      file := { file with obligations := file.obligations.push o }
      i := m
    else i := i + 1
  return file

/-! ## The Lean file -/

/-- The header of a labelled assertion `<< Name : params : body >>`, or a value `<< Name : params
:= e >>` or `<< Name : params returns T := e >>` (2026-11-28, `AssertKind::value`):  its formals
and body, or `none` (not a named formula). -/
def assertDef? (l : Labelled) : Option SFS.Assert.AssertDef := do
  let t := unwrap l.formula
  -- `Name : params : body`, the second `:` the first single one after the name's
  let cs := t.toList.toArray
  let single (i : Nat) : Bool := cs[i]! == ':' && (i + 1 ≥ cs.size || (cs[i + 1]! != ':' && cs[i + 1]! != '='))
    && (i == 0 || cs[i - 1]! != ':')
  let colons := (List.range cs.size).filter single
  -- a value's `:=`, after the name's `:` and before any second single `:`
  let assign := (List.range (cs.size - 1)).find? fun i =>
    cs[i]! == ':' && cs[i + 1]! == '=' && (colons.head?.map fun c => decide (c < i)).getD Bool.false &&
      (colons.drop 1).all fun c => decide (i < c)
  -- `returns T` ends a value's parameters
  let returnsAt (a b : Nat) : Nat := Id.run do
    let seg := String.ofList (cs.extract a b).toList
    match seg.splitOn " returns " with
    | pre :: _ :: _ => return a + pre.length
    | _ => return b
  match colons, assign with
  | c1 :: _, some a =>
    let name := collapse (String.ofList (cs.extract 0 c1).toList)
    let params := String.ofList (cs.extract (c1 + 1) (returnsAt (c1 + 1) a)).toList
    let body := collapse (String.ofList (cs.extract (a + 2) cs.size).toList)
    let formals := (params.splitOn ",").filterMap fun p =>
      let x := collapse ((p.splitOn "~").head!)
      if x == "" then none else some x
    if name != l.name then none
    pure { name, formals, body }
  | c1 :: c2 :: _, none =>
    let name := collapse (String.ofList (cs.extract 0 c1).toList)
    let params := String.ofList (cs.extract (c1 + 1) c2).toList
    let body := collapse (String.ofList (cs.extract (c2 + 1) cs.size).toList)
    let formals := (params.splitOn ",").filterMap fun p =>
      let x := collapse ((p.splitOn "~").head!)
      if x == "" then none else some x
    if name != l.name then none
    pure { name, formals, body }
  | _, _ => pure { name := l.name, formals := [], body := t }

/-! ## Recursive labelled assertions (2026-12-01)

A labelled assertion whose body calls itself, as BLESS's `PATIENT_REQUEST_NOT_TOO_SOON` (the Open
PCA Pump:  a patient's request at `x` is allowed when none was in the minimum time before it) is
not a definition the formula language can expand (`SFS.Assert.callsItself`).  BLESS took it as an
equation it may unfold one level.  So does a theorem here:  the theorem binds its name, opaque,
as a function of its parameters' types (`Instant` → `Time`, `Nat` → `ℕ`, `Real` → `ℝ`), and
takes its defining equation as a hypothesis, `forall x~Instant are (R(x) implies (body)) and
((body) implies R(x))`, beside the part's assumptions.  Sound when the equation has a solution,
owed once per recursive assertion and not checked here.  A recursion through a window of
earlier seconds has exactly one (`SFS.existsUnique_window_rec`, 2026-12-22, over dense time), given
that what starts it starts at an instant (`SFS.FromRight`), as a feature's value or a port's event does;
the Open PCA Pump's `NotTooSoon.lean` proves it for `PATIENT_REQUEST_NOT_TOO_SOON`. -/

/-- A recursive labelled assertion:  its name, its formals with their DSL types, its body. -/
structure Recursive where
  name : String
  formals : List (String × String)
  body : String
  deriving Inhabited

/-- `l` as a recursive assertion, if its body calls itself:  its formals' types read from its
header, `<< Name : x~Instant, ... : body >>`. -/
def recursiveOf? (l : Labelled) : Option Recursive := do
  let d ← assertDef? l
  if !SFS.Assert.callsItself d then none
  -- the header's parameters:  between the name's `:` and the next single `:`
  let t := unwrap l.formula
  let parts := t.splitOn " : "
  let params := match parts with
    | _ :: ps :: _ :: _ => ps
    | _ => ""
  let formals := (params.splitOn ",").filterMap fun p =>
    match (p.splitOn "~").map collapse with
    | [x, ty] => if x == "" then none else some (x, ty)
    | _ => none
  pure { name := d.name, formals, body := d.body }

/-- The Lean type of a recursive assertion of these formals' DSL types. -/
def Recursive.leanType (r : Recursive) : Except String String := do
  let tys ← r.formals.mapM fun (x, ty) => match ty with
    | "Instant" => pure "Time"
    | "Nat" => pure "ℕ"
    | "Real" => pure "ℝ"
    | _ => throw s!"{r.name}:  a recursive assertion's parameter {x}~{ty}:  only Instant, Nat and Real are bound"
  pure (" → ".intercalate (tys ++ ["Prop"]))

/-- Its defining equation, as a formula, its body's other calls expanded by `defs`. -/
def Recursive.equation (r : Recursive) (defs : List SFS.Assert.AssertDef) :
    Except String String := do
  let body ← SFS.Assert.expandAssertCalls defs r.body
  let call := s!"{r.name}({", ".intercalate (r.formals.map (·.1))})"
  let eq := s!"({call} implies ({body})) and (({body}) implies {call})"
  if r.formals.isEmpty then pure eq
  else
    let binders := ", ".intercalate (r.formals.map fun (x, ty) => s!"{x}~{ty}")
    pure s!"forall {binders} are ({eq})"

/-- Whether `s` calls `name`:  the word, then `(`. -/
def callsName (name s : String) : Bool :=
  (s.splitOn (name ++ "(")).length > 1 &&
    (wordsOf s).contains name

/-- Text for a `/- ... -/` comment, which must neither close it nor open a nested one. -/
def commentSafe (s : String) : String :=
  ((s.splitOn "-/").foldl (fun acc p => if acc == "" then p else acc ++ "- /" ++ p) "").splitOn "/-"
    |>.foldl (fun acc p => if acc == "" then p else acc ++ "/ -" ++ p) ""

/-- A doc comment's text, which must not close the comment. -/
def docSafe (s : String) : String := (s.splitOn "-/").foldl (fun acc p => if acc == "" then p else acc ++ "- /" ++ p) ""

/-! ## Proofs kept from an earlier `.lean` file -/

/-- An earlier theorem:  its statement (from `theorem` to the cond%'s closing `>>)`, whitespace
collapsed) and its proof (all after the `:=` that follows). -/
structure Earlier where
  statement : String
  proof : String
  deriving Inhabited

def isSorry (proof : String) : Bool := collapse proof == "by sorry"

/-- The theorems of an earlier `.lean` file written by this one, by `Part.name` -- the namespace
`<stem>.<Part>` without its stem, so that generations match:  each runs from its `theorem` line to
the next doc comment, module doc comment (a note in place of a theorem), theorem, `namespace` or
`end`. -/
def earlierProofs (text : String) : List (String × Earlier) := Id.run do
  let lines := (text.splitOn "\n").toArray
  let ends (l : String) : Bool :=
    startsWith l "/--" || startsWith l "/-!" || startsWith l "theorem " ||
      startsWith l "namespace " || startsWith l "end "
  let mut ns := ""
  let mut out : List (String × Earlier) := []
  let mut i := 0
  while i < lines.size do
    let ln := lines[i]!
    if startsWith ln "namespace " then
      ns := collapse (dropChars "namespace ".length ln); i := i + 1
    else if startsWith ln "theorem " then
      let mut j := i + 1
      while j < lines.size && !ends lines[j]! do j := j + 1
      let block := "\n".intercalate (lines.extract i j).toList
      match block.splitOn ">>) :=" with
      | stmt :: rest@(_ :: _) =>
        let name := ((collapse (dropChars "theorem ".length ln)).splitOn " ").head!
        let proof := String.ofList ((">>) :=".intercalate rest).toList.reverse.dropWhile Char.isWhitespace).reverse
        let part := ".".intercalate (ns.splitOn ".").tail
        out := out ++ [(part ++ "." ++ name, { statement := collapse (stmt ++ ">>)"), proof })]
      | _ => pure ()
      i := j
    else i := i + 1
  return out

/-- How the earlier proofs fared:  kept (the statement unchanged), seeded (from the previous
generation's file, the statement the same), or set aside (the statement changed:  the proof is
kept in a comment after `sorry`). -/
structure Kept where
  kept : Nat := 0
  seeded : Nat := 0
  setAside : List String := []
  /-- triples the next generation reduces, written as notes -/
  reduced : Nat := 0

/-- The theorem for obligation `o`, its statement and its proof:  the proof of the same statement
in the file it replaces (`earlier`), else in the previous generation's file (`prior`, for an
obligation carried over unchanged), else `sorry`. -/
def theoremOf (f : File) (o : Obligation) (earlier prior : List (String × Earlier))
    (next : Option (String × List String) := none) (later : List (String × Earlier) := []) :
    StateT Kept (Except String) String := do
  let labelled := (f.labelled.filter (·.part == o.part)).toList
  -- a recursive assertion (`Recursive`) is not expanded:  bound, opaque, with its equation
  let recs := labelled.filterMap recursiveOf?
  let defs := labelled.filterMap assertDef? |>.filter fun d => !recs.any (·.name == d.name)
  let pre ← SFS.Assert.expandAssertCalls defs o.pre
  let post ← SFS.Assert.expandAssertCalls defs o.post
  -- the part's assumptions (`Assume` lines), a hypothesis of every obligation
  let assumed ← (f.assumptions.filter (·.1 == o.part)).mapM fun (_, a) =>
    SFS.Assert.expandAssertCalls defs a
  let assume := " and ".intercalate (assumed.map fun a => s!"({a})")
  let (assume, pre, post, effectDecl) := match o.effect with
    | none => (assume, pre, post, [])
    | some _ =>
      (replaceWords [("now", "birth(effect)")] assume, replaceWords [("now", "birth(effect)")] pre,
        replaceWords [("now", "effectiveEnd(effect)")] post, ["effect"])
  -- a name both a feature and something else (a port) in the theorem:  its feature uses renamed
  let uses := [assume, pre, post].map featureUses
  let feats := uses.flatMap (·.1)
  let others := uses.flatMap (·.2)
  let clash := (feats.filter others.contains).eraseDups
  let (assume, pre, post) :=
    (renameFeatureUses clash assume, renameFeatureUses clash pre, renameFeatureUses clash post)
  -- the recursive assertions the obligation calls, their equations hypotheses before the
  -- assumptions (an equation may call another recursive one, so the closure)
  let mut used : List Recursive := []
  let mut todo := [assume, pre, post]
  while !todo.isEmpty do
    let s := todo.head!
    todo := todo.tail
    for r in recs do
      if callsName r.name s && !used.any (·.name == r.name) then
        used := used ++ [r]
        todo := todo ++ [r.body]
  let eqs ← used.mapM (·.equation defs)
  let assume := " and ".intercalate (eqs.map (s!"({·})") ++ (if assume == "" then [] else [assume]))
  let binders := String.join (← used.mapM fun r => do pure s!" ({r.name} : {← r.leanType})")
  -- a `Values: c` line (VCgen's value VCs, `c = e`):  c is a value there, not an occurrence
  let values := o.block.filter (startsWith · "Values: ") |>.flatMap fun l =>
    ((dropChars "Values: ".length l).splitOn ",").map collapse
  let occ := ((f.occurrences.lookup o.part).getD []).filter fun n =>
    !values.contains n &&
      ((wordsOf pre).contains n || (wordsOf post).contains n || (wordsOf assume).contains n)
  let decls := effectDecl ++ occ
  let header := if decls.isEmpty then "" else ",".intercalate decls ++ "~Occurrence"
  let kind := if o.effect.isSome then
      "The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` " ++
      "when it is done.  It holds only with the semantics of the action (below):  reducing it by " ++
      "the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's " ++
      "obligations."
    else "`P implies Q` at every instant `now`."
  -- a derived obligation's name has its parent's with `.1`, `.2`, ... appended:  one Lean name
  -- component, `«T3_PACE_LRL_AFTER_VP.1»`; the cond% label has `_` for `.`
  let leanName := if o.name.contains '.' then s!"«{o.name}»" else o.name
  let label := o.name.map fun c => if c == '.' then '_' else c
  let doc := docSafe ("\n".intercalate ([o.why, "", kind, "", "```"] ++ o.block ++ ["```"]))
  -- `Q [n] << true >>` (2026-11-30), a triple into a state with no assertion:  the formula
  -- language has no proposition `true`, and the triple holds whatever its action does; what its
  -- action's rule requires (a send, its port's guaranty) is the next generation's obligations, so
  -- it is a note here, not a theorem
  -- a triple the next generation reduces (2026-11-30:  an obligation there has `From:` it):  as
  -- `holds` closes over `effect`, any occurrence, it would say `P` at the start of every occurrence
  -- gives `Q` at its end -- false, nothing tying `effect` to the transition's.  It holds of the
  -- transition's effect by its action's rules from the next generation's obligations, which the
  -- part-level proof puts together (`reduce_succession`, `reduce_assignment`, ...):  a note here
  if o.effect.isSome then
    if let some (nextStem, parents) := next then
      -- its own obligations' parent, or (ReduceComposite reducing nested actions at once, mat1's
      -- ifs in its succession) a descendant's, `mat1.1`
      let me := o.part ++ "::" ++ o.name
      if parents.any fun q => q == me || startsWith q (me ++ ".") then
        modify fun k => { k with reduced := k.reduced + 1 }
        return s!"/-! ### {o.part}::{o.name}

{doc}

Reduced in `{nextStem}` (its obligations derived from `{o.part}::{o.name}`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `{nextStem}`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/
"
  if o.effect.isSome && collapse post == "true" then
    return s!"/-! ### {o.part}::{o.name}

{doc}

`Q` is true, which the formula language cannot state:  no theorem.  What the action's rules
require of it (a send, its port's guaranty) are the next generation's obligations. -/
"
  -- `P [n] << true >>`, a state with no assertion and no guard (BLESS:  it asserts true):  the
  -- formula language has no proposition `true` (the literal is a value set, `SFS.trueItem`), so
  -- `P implies Q` is `Q`
  let trueP := collapse pre == "true"
  -- each formula's lines at most 120 columns (wrapFormula), `implies` on a line of its own
  let w (x : String) : List String := wrapFormula x 4
  let imp := ["    implies"]
  let body :=
    if trueP then
      if assume == "" then w s!"({post})" else w s!"({assume})" ++ imp ++ w s!"({post})"
    else if assume == "" then w s!"({pre})" ++ imp ++ w s!"({post})"
    else w s!"({assume})" ++ imp ++ w s!"(({pre})" ++ imp ++ w s!"({post}))"
  -- the first line broken after the theorem's name when it would be longer than 120 columns
  let opening := s!"theorem {leanName}{binders} : holds (cond% << {label} : {header} :"
  let opening := if opening.length ≤ 120 then opening
    else s!"theorem {leanName}{binders} :\n    holds (cond% << {label} : {header} :"
  let statement := s!"{opening}
{"\n".intercalate body} >>)"
  let key := o.part ++ "." ++ leanName
  let proves (e : Earlier) : Bool := !isSorry e.proof && e.statement == collapse statement
  -- the previous generation's proof, else (2026-11-30) the next's, of an obligation carried over
  -- unchanged:  `prior` is consulted first, then `later`
  let prior := match prior.lookup key with
    | some p => if proves p then prior else
      match later.lookup key with
      | some l => if proves l then (key, l) :: prior else prior
      | none => prior
    | none => match later.lookup key with
      | some l => (key, l) :: prior
      | none => prior
  let proof ← match earlier.lookup key, prior.lookup key with
    | some e, _ =>
      if proves e then do
        modify fun k => { k with kept := k.kept + 1 }
        pure e.proof
      else match prior.lookup key with
        | some p =>
          if proves p then do
            modify fun k => { k with seeded := k.seeded + 1 }
            pure p.proof
          else if isSorry e.proof then pure " by\n  sorry"
          else do
            modify fun k => { k with setAside := k.setAside ++ [o.name] }
            pure s!" by\n  sorry\n  /- the proof of this theorem's earlier statement, since changed:\n{commentSafe e.proof}\n  -/"
        | none =>
          if isSorry e.proof then pure " by\n  sorry"
          else do
            modify fun k => { k with setAside := k.setAside ++ [o.name] }
            pure s!" by\n  sorry\n  /- the proof of this theorem's earlier statement, since changed:\n{commentSafe e.proof}\n  -/"
    | none, some p =>
      if proves p then do
        modify fun k => { k with seeded := k.seeded + 1 }
        pure p.proof
      else pure " by\n  sorry"
    | none, none => pure " by\n  sorry"
  pure s!"/-- {doc} -/
{statement} :={proof}
"

/-- The Lean file for `.po` file `f`, named `stem` (`VVI_0`), with the proofs of unchanged
statements kept from the file it replaces (`earlier`) or seeded from the previous generation's
(`prior`). -/
def leanOf (f : File) (stem : String) (poName : String) (earlier prior : List (String × Earlier))
    (next : Option (String × List String) := none) (later : List (String × Earlier) := []) :
    StateT Kept (Except String) String := do
  let mut out := s!"import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# {stem}:  {f.source}

Generated from `{poName}` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/
"
  let parts := (f.obligations.toList.map (·.part)).eraseDups
  for part in parts do
    out := out ++ s!"\nnamespace {stem}.{part}\n"
    for o in f.obligations.filter (·.part == part) do
      out := out ++ "\n" ++ (← theoremOf f o earlier prior next later)
    out := out ++ s!"\nend {stem}.{part}\n"
  return out

/-- The previous generation's stem, `VVI_1` for `VVI_2`; none for generation 0. -/
def priorStem (stem : String) : Option String :=
  match (stem.splitOn "_").reverse with
  | n :: rest@(_ :: _) =>
    match n.toNat? with
    | some (k + 1) => some ("_".intercalate rest.reverse ++ "_" ++ toString k)
    | _ => none
  | _ => none

/-- The next generation's stem, `VVI_1` for `VVI_0`. -/
def nextStem (stem : String) : Option String :=
  match (stem.splitOn "_").reverse with
  | n :: rest@(_ :: _) =>
    n.toNat?.map fun k => "_".intercalate rest.reverse ++ "_" ++ toString (k + 1)
  | _ => none

/-- The obligations a `.po` derives its own from:  its `From: Part::name` lines, and the
obligations whose reduction is trivially true there, reported in a comment and no obligation --
`-- VVI: <<P>> -> <<Q>> for input on port s (Accept) in T4_VS_AFTER_VP.2`, then
`--   trivially true:  P is Q` (ReduceAtomic's accept, `P -> P`). -/
def parentsOf (text : String) : List String := Id.run do
  let lines := (text.splitOn "\n").toArray
  let mut out : List String := []
  let mut i := 0
  while i < lines.size do
    let l := lines[i]!
    if startsWith l "From: " then
      out := out ++ [collapse (dropChars 6 l)]; i := i + 1
    else if startsWith l "-- " && !startsWith l "--   " then
      -- a comment, its continuation lines indented:  is it a trivially true reduction?
      let mut j := i + 1
      let mut head := l
      while j < lines.size && startsWith lines[j]! "--   " &&
          !startsWith lines[j]! "--   trivially true" do
        head := head ++ " " ++ collapse (dropChars 2 lines[j]!); j := j + 1
      if j < lines.size && startsWith lines[j]! "--   trivially true" then
        let body := collapse (dropChars 3 head)
        match body.splitOn ":", (body.splitOn " in ").getLast? with
        | part :: _ :: _, some name =>
          if (body.splitOn " in ").length > 1 then
            out := out ++ [collapse part ++ "::" ++ collapse name]
        | _, _ => pure ()
      i := j
    else i := i + 1
  return out

/-- Where a `.po`'s Lean file goes, as the SFS Proof Assistant's `pofile.lean_folder` has it:  in the
design's `Lean` folder, if the `.po` is in its `PO` folder and there is one, else beside the `.po`. -/
def leanFile (path : System.FilePath) : IO System.FilePath := do
  let file := path.withExtension "lean"
  match path.parent with
  | some dir =>
    match dir.fileName, dir.parent with
    | some "PO", some design =>
      let lean := design / "Lean"
      if ← lean.isDir then return lean / (file.fileName.getD "PO.lean") else return file
    | _, _ => return file
  | none => return file

/-- `lake env lean --run PO.lean <file>.po [<file>.lean]` -/
def main (args : List String) : IO UInt32 := do
  match args with
  | po :: rest =>
    let path : System.FilePath := po
    let out : System.FilePath ← match rest.head? with
      | some o => pure o
      | none => leanFile path
    let stem := (path.fileStem.getD "PO")
    let earlier ← if ← out.pathExists then pure (earlierProofs (← IO.FS.readFile out)) else pure []
    let priorPath := (priorStem stem).map fun s => out.withFileName (s ++ ".lean")
    let prior ← match priorPath with
      | some p => if ← p.pathExists then pure (earlierProofs (← IO.FS.readFile p)) else pure []
      | none => pure []
    -- the next generation's `.po`, beside this one:  the triples it reduces are notes here
    let next ← match nextStem stem with
      | some n =>
        let p := path.withFileName (n ++ ".po")
        if ← p.pathExists then pure (some (n, parentsOf (← IO.FS.readFile p))) else pure none
      | none => pure none
    -- the next generation's `.lean`:  a proof there of an obligation carried over unchanged
    let later ← match nextStem stem with
      | some n =>
        let p := out.withFileName (n ++ ".lean")
        if ← p.pathExists then pure (earlierProofs (← IO.FS.readFile p)) else pure []
      | none => pure []
    match parse (← IO.FS.readFile path) >>= fun f =>
        (leanOf f stem (path.fileName.getD po) earlier prior next later).run {} with
    | .error e => IO.eprintln s!"PO: {po}: {e}"; return 1
    | .ok (text, k) =>
      IO.FS.writeFile out text
      IO.println (s!"{out}:  {k.kept} proofs kept, {k.seeded} seeded from the previous " ++
        s!"or next generation, {k.reduced} triples reduced in the next")
      unless k.setAside.isEmpty do
        IO.println s!"  statement changed, proof kept in a comment after sorry:  {", ".intercalate k.setAside}"
      return 0
  | [] => IO.eprintln "usage: lake env lean --run PO.lean <file>.po [<file>.lean]"; return 1

end PO

def main (args : List String) : IO UInt32 := PO.main args
