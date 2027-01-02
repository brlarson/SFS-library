/-
Lean 4 formalization of `~/git3/set.mm/SFS.mm` (the Metamath database backing this
repository's `@Assert`/`@Invariant` "Supplemental Formal Semantics" content).

## Scope (project decision, three-part)

- **Skipped entirely**: SFS.mm lines 1-970 ("BLESS Helpers" -- wff-lists, class-lists,
  and multiterm-arithmetic machinery that exists only because Metamath has no native
  n-ary/variadic connectives or associative operators). None of it carries independent
  mathematical content; Lean's `∧`/`∨`/`+`/`*` are already n-ary, associative, and
  commutative where appropriate, so nothing here needs restating.
- **Real definitions** (SFS.mm lines 973-2726, "BLESS Logic" plus the `@`/`^.`
  operators): `TIME`, temporal precedence, and the interpretation-function (`𝐈⟦·⟧`)
  machinery are given concrete Lean definitions, chosen so the ~200 "distribute `@`
  (or `^.`) over connective/operator X" theorems in SFS.mm become provable one-liners
  (frequently `rfl`) instead of a wall of separately-axiomatized near-duplicates.
- **Axioms** (SFS.mm lines 2726-3150): Mereology, Region/Location, Allen's Intervals,
  `next` and its supporting lemmas, and the KerML element-kind enumeration are stated
  as `axiom`s mirroring SFS.mm's own `$c`/`$a` structure ("everything as axioms,
  first pass").

## A finding surfaced while grounding the semantics

SFS.mm's untimed interpretation `boldI[[ph]]` is described in prose as "tautologies"
i.e. things true at every instant -- the standard modal *necessity* (`□`) reading,
which this file implements literally as `interp φ := ∀ t, φ t`. Under that reading
(the only one consistent with SFS.mm's own commentary), `□` distributes over `∧`/`∀`
both ways (`df-bl.an`, `df-bl.al` are sound) but, as with any normal modal box
operator, only *one direction* is valid for `∨`/`¬`/`→`/`↔`/`∃` in general (classic
K-axiom asymmetry). SFS.mm nonetheless states `df-bl.or`, `df-bl.not`, `df-bl.im`,
`df-bl.bi`, and (via `bl.dfrex2`) `bl.ex` as full, unconditional biconditionals. Below,
each of these is witnessed by a two-instant counterexample showing the "extra"
direction is false in general, so only the sound direction is proved -- this file does
not axiomatize the unsound direction. This is the same character of issue as the
pre-existing `df-rec` (formerly `df-exc`)/`df-flmc` class-typed-existential bug documented in
`reference_metamath_sfs_toolchain.md`: a `$a` axiom that doesn't survive contact with
a concrete model. Not in scope to fix in SFS.mm itself here.

## Second-pass audit (2026-08-13)

A full cross-check of every SFS.mm `$a`/`$p` label in the in-scope range against this
file found: the entire "Distribute `^.` over logic/arithmetic/relations/quantifiers"
section (SFS.mm lines ~2896-3070ish) had been silently skipped (the first pass read up
through `bl.tscomci` and stopped); `@`/`^.` distributing over `=`/`<`/`≤`/`∀`/`∃`; the
`@`/value congruence axioms `df-bl.atbi`/`df-bl.ateqc`; `ax-bl.bi`/`ax-bl.eq`;
`bl.ty`/`bl.tyt`; `df-bl.ralt`/`df-bl.rext`; `bl.3an`; untimed value arithmetic for
`-`/`×`/`÷`/negation (only `+` had been done); and `df-pch` in Mereology. All are now
present below, each tagged with the SFS.mm label(s) it covers. Left deliberately out of
scope, same reasoning as the first pass: anything depending on the skipped multiterm-
list plumbing (`bl.atad`/`atmul`/`tsani`/`tsori`/`tsadi`/`tsmuli` and friends), and `@`/
`^.` distributing over `sum_`/`prod_`/`if` (`df-bl.atsum`/`atprod`/`atqq` and their
`^.` analogues, plus the `bl.tsoi` side-condition helper) -- these would need real
`Finset.sum`/conditional-expression integration, not just unfolding a `def`.

## Third pass: restrict everything to `TIME` (2026-08-15)

`TVal`/`TProp` (and everything built on them: `interp`/`interpAt`/`interpValAt`/
`interpVal`, and every downstream section) now range over `Time := ↥TIME`, not all of
`Instant` (then `ℝ`; superdense `ℝ ×ₗ ℕ` since 2026-11-09). Only the handful of theorems genuinely *about* temporal precedence
itself (`tprec`/`tprecEq`/`dl_before`/`dl_beforeeq`/`tprec_congr1`/
`tprec_congr2`/`dl_nowt`, just above) stay on bare `Instant` -- matching SFS.mm's own
`wtp`/`wtpe`, which are similarly unrestricted syntax axioms whose *meaning* is only
pinned to `<`/`≤` within `TIME` (`df-bl.before`/`df-bl.beforeeq`). This is more
faithful to SFS.mm than the first two passes: nearly every SFS.mm theorem in the
BLESS-Logic/`@`/`^.` sections carries an explicit `t0 ∈ TIME` (or `t1,t2 ∈ TIME`,
...) hypothesis, which the first two passes only sometimes threaded through; making
`Time` a genuine type forces it everywhere at once, and those hypotheses simply
vanish (they're now automatic from `t0 : Time`'s own type).

The one place this has real mathematical teeth, not just bookkeeping: `^.`
(`shiftP`/`shiftC` in the earlier passes) shifts an instant by a real offset, which
can leave `TIME` even when the starting instant doesn't -- exactly why SFS.mm's own
`df-bl.ts`/`bl.tsi` carry a `(t0+D×A) ∈ TIME` side condition. Under the second pass's
design (`TVal`/`TProp` as functions on all of `ℝ`) this was silently ignorable. Under
this pass it cannot be: `shiftP`/`shiftC` are replaced by `shiftEval`/`shiftEvalC`,
which take the landing-in-`TIME` proof as an explicit argument rather than pretending
the shift is always defined. (A "default to `False`/unshifted-value when out of
`TIME`" alternative was tried first and rejected: it makes `shiftP` total again, but
breaks negation -- `shiftP(¬ₜφ)`'s default is `False` while `¬ₜ(shiftP φ)`'s default
is `¬False = True`, so no fixed junk value keeps both sides consistent. The
hypothesis-carrying design sidesteps this because it never evaluates outside `TIME`
at all.)
-/
import Mathlib
import RootAS
import CoreAS
import Temporal

namespace SFS

/-! ## Time (SFS.mm lines 1002-1099) -/

/-- SFS.mm `cnow`/`df-bl.nowrr`: a fixed nonnegative real, the end of recorded time.
Class-based (2026-08-26, at direct request, porting the `Lifetimes` recipe here
too): `now` needs no guard the way `birth`/`death`/`timeof` did -- "does a
nonnegative real exist" is trivially true (witnessed by `0` itself) -- so this is
the simplest instance of the pattern: no new axiom, `Classical.choice` alone
(already one of Lean's own standard axioms) is enough to build a real model. -/
class Now where
  now : ℝ
  now_nonneg : 0 ≤ now
  /-- The microstep at `now` seconds at which recorded time ends (superdense time,
  2026-11-09):  the last instant is `(now, nowStep)`. -/
  nowStep : ℕ

export Now (now now_nonneg nowStep)

/-- The consistency certificate, exactly as trivial as the class itself: `0` is a
genuine witness, `Classical.choose` just picks *some* nonnegative real (opaquely,
matching what `axiom now : ℝ` asserted directly before) rather than committing to
`0` specifically -- fixing `now := 0` here would be wrong, not just inelegant:
`TIME` would collapse to the instants at 0 seconds, degenerating everything built on
`Time` (density arguments, `next`'s distinctness, ...).  `nowStep` likewise, some
natural number. -/
noncomputable instance nowModel : Now :=
  ⟨Classical.choose (⟨0, le_refl (0:ℝ)⟩ : ∃ x : ℝ, 0 ≤ x),
    Classical.choose_spec (⟨0, le_refl (0:ℝ)⟩ : ∃ x : ℝ, 0 ≤ x),
    Classical.choose (⟨0, trivial⟩ : ∃ _ : ℕ, True)⟩

/-- Superdense time (2026-11-09):  an instant is a pair `(r, k)`, `r` real seconds since
start-of-operation and `k` a microstep, ordered lexicographically (`ℝ ×ₗ ℕ`).  Real time
advances only while waiting -- a dispatch transition waiting in a complete state, a blocking
accept; everything else (the actions of a transition, execution states) takes microsteps at the
same real time, so a transition takes negligible time.  Before, `Instant := ℝ`, and immediate
successions inside a transition's effect advanced real time. -/
abbrev Instant := ℝ ×ₗ ℕ

/-- The last instant of recorded time:  `now` seconds, microstep `nowStep`. -/
noncomputable def nowI : Instant := toLex (now, nowStep)

/-- The instants at `0` seconds and later come after `0 = (0, 0)`; `(r, k) ≤ (r', k')` iff
`r < r'`, or `r = r'` and `k ≤ k'` (`Prod.Lex.le_iff`). -/
theorem toLex_le_toLex {r r' : ℝ} {k k' : ℕ} :
    toLex (r, k) ≤ toLex (r', k') ↔ r < r' ∨ (r = r' ∧ k ≤ k') := Prod.Lex.le_iff

theorem zero_le_nowI : (0 : Instant) ≤ nowI :=
  toLex_le_toLex.mpr (now_nonneg.lt_or_eq.imp id (fun h => ⟨h, Nat.zero_le _⟩))

/-- SFS.mm `ctime`/`df-bl.time`:  `[0, now]`, superdense since 2026-11-09. -/
def TIME : Set Instant := Set.Icc 0 nowI

theorem TIME_nonempty : (0 : Instant) ∈ TIME := ⟨le_refl 0, zero_le_nowI⟩

-- SFS.mm `ctops` (`$c tops $.`/`class tops`) is declared but never used anywhere
-- else in SFS.mm -- no defining axiom, no citations -- so there is nothing to
-- translate.
-- SFS.mm `bl.rt`/`bl.ert`/`bl.etir`/`bl.etial0`/`bl.etiamn` (`TIME ⊆ ℝ`/`ℝ*`, and
-- every time is a real `≥ 0`) are vacuous here:  `TIME` is a `Set Instant` by
-- construction, and an instant's seconds are `≥ 0` by `seconds_nonneg` below.

/-- SFS.mm `wtp`/`df-bl.before`: temporal precedence, defined directly as `<` on all
of `Instant` rather than only characterized on `TIME`. Consequently its Leibniz congruence
(`bl.tpeq1`/`bl.tpeq2` in SFS.mm -- needed there as *extra axioms* because `wtp` is a
bare primitive, not built via the generic `wbr` relation mechanism `breq1`/`breq2`
apply to) is just `congrArg`, free of charge; see [[reference_metamath_sfs_toolchain]]
for why that mattered in the Metamath development. -/
def tprec (t1 t2 : Instant) : Prop := t1 < t2
infix:50 " ≺ " => tprec

/-- SFS.mm `df-bl.before`. -/
theorem dl_before {t1 t2 : Instant} (_ : t1 ∈ TIME) (_ : t2 ∈ TIME) :
    (t1 ≺ t2) ↔ t1 < t2 := Iff.rfl

/-- SFS.mm `bl.tpeq1`, free (`congrArg (· ≺ _)`), not an axiom here. -/
theorem tprec_congr1 {A B : Instant} (h : A = B) (C : Instant) : (A ≺ C) ↔ (B ≺ C) := h ▸ Iff.rfl

/-- SFS.mm `bl.tpeq2`, free. -/
theorem tprec_congr2 {A B : Instant} (h : A = B) (C : Instant) : (C ≺ A) ↔ (C ≺ B) := h ▸ Iff.rfl

/-- SFS.mm `wtpe`/`df-bl.beforeeq`. -/
def tprecEq (t1 t2 : Instant) : Prop := t1 ≤ t2
infix:50 " ≼ " => tprecEq

theorem dl_beforeeq {t1 t2 : Instant} (_ : t1 ∈ TIME) (_ : t2 ∈ TIME) :
    (t1 ≼ t2) ↔ (t1 < t2 ∨ t1 = t2) := le_iff_lt_or_eq

/-- SFS.mm `bl.nowt`: `now` is itself a time (its last instant, `nowI`). -/
theorem dl_nowt : nowI ∈ TIME := ⟨zero_le_nowI, le_refl nowI⟩

/-- The actual domain temporal values/predicates are evaluated over -- an instant
*together with* a proof it's in `TIME`, not a bare `Instant`. Everything from here
down (`TVal`/`TProp`/`interp`/`interpAt`/`interpValAt`/`interpVal` and everything
built on them) uses this, not `Instant`; see the file-level "Third pass" doc comment
for why. -/
abbrev Time := ↥TIME

/-! ### Instants, seconds and microsteps (2026-11-04; superdense 2026-11-09)

A `Time` is a world of the modal logic, where `I[[d::f,t]]` is evaluated (Domain.kerml's
`Instant`).  Its time is `seconds(t)`, a real number of seconds since start-of-operation, and
its microstep `microstep(t)`:  instants at the same seconds are ordered by microstep
(superdense time).  `instant(s)` is the first instant at `s` seconds, microstep 0.  Arithmetic is
on seconds:  `instant(seconds(t) + d)`.  Instants are ordered as their seconds are, except that
instants at the same seconds are ordered by microstep:  `seconds(t1) < seconds(t2)` implies
`t1 < t2`, and `t1 < t2` implies `seconds(t1) <= seconds(t2)`. -/

/-- Domain.kerml's `start`:  the instant operation begins, at 0 seconds, microstep 0. -/
def start : Time := ⟨0, TIME_nonempty⟩

/-- Domain.kerml's `seconds(t)`:  the time of instant `t`, in seconds since `start`. -/
def seconds (t : Time) : ℝ := (ofLex t.val).1

/-- Domain.kerml's `microstep(t)`:  which of the instants at `seconds(t)` the instant `t` is. -/
def microstep (t : Time) : ℕ := (ofLex t.val).2

/-- An instant is its seconds and its microstep. -/
theorem toLex_seconds_microstep (t : Time) : toLex (seconds t, microstep t) = t.val := rfl

theorem Time.ext_seconds {t1 t2 : Time} (hs : seconds t1 = seconds t2)
    (hm : microstep t1 = microstep t2) : t1 = t2 := by
  apply Subtype.ext
  rw [← toLex_seconds_microstep t1, ← toLex_seconds_microstep t2, hs, hm]

theorem seconds_nonneg (t : Time) : 0 ≤ seconds t := by
  rcases toLex_le_toLex.mp (show toLex ((0 : ℝ), 0) ≤ toLex (seconds t, microstep t) from t.2.1)
    with h | h
  · exact h.le
  · exact h.1.le

theorem seconds_le_now (t : Time) : seconds t ≤ now := by
  rcases toLex_le_toLex.mp (show toLex (seconds t, microstep t) ≤ toLex (now, nowStep) from t.2.2)
    with h | h
  · exact h.le
  · exact h.1.le

/-- The first instant at `s` seconds is a time when `0 ≤ s ≤ now`. -/
theorem toLex_mem_TIME {s : ℝ} (h0 : 0 ≤ s) (hn : s ≤ now) : toLex (s, (0 : ℕ)) ∈ TIME :=
  ⟨toLex_le_toLex.mpr (h0.lt_or_eq.imp id (fun h => ⟨h, le_refl 0⟩)),
    toLex_le_toLex.mpr (hn.lt_or_eq.imp id (fun h => ⟨h, Nat.zero_le _⟩))⟩

open Classical in
/-- Domain.kerml's `instant(s)`:  the first instant `s` seconds after `start`, microstep 0, for
`0 ≤ s ≤ now`.  Outside that it is `start`, about which nothing is meant:  a formula using
`instant(s)` says `s` is in range. -/
noncomputable def instant (s : ℝ) : Time :=
  if h : toLex (s, (0 : ℕ)) ∈ TIME then ⟨toLex (s, 0), h⟩ else start

/-- Domain.kerml `SecondsStart`. -/
theorem seconds_start : seconds start = 0 := rfl

theorem microstep_start : microstep start = 0 := rfl

/-- Domain.kerml `InstantSeconds`:  an instant at microstep 0 is the first instant at its
seconds.  (Before superdense time, every instant was; now the instants at later microsteps of
the same seconds are not.) -/
theorem instant_seconds (t : Time) (h : microstep t = 0) : instant (seconds t) = t := by
  have ht : toLex (seconds t, (0 : ℕ)) = t.val := by rw [← h]; rfl
  unfold instant
  rw [dite_eq_left (ht ▸ t.2)]
  exact Subtype.ext ht

/-- Domain.kerml `SecondsInstant`. -/
theorem seconds_instant {s : ℝ} (h0 : 0 ≤ s) (hn : s ≤ seconds ⟨nowI, dl_nowt⟩) :
    seconds (instant s) = s := by
  unfold instant; rw [dite_eq_left (toLex_mem_TIME h0 hn)]; rfl

/-- Domain.kerml `MicrostepInstant`:  `instant(s)` is at microstep 0 (in range or not:  `start`
is too). -/
theorem microstep_instant (s : ℝ) : microstep (instant s) = 0 := by
  unfold instant; split <;> rfl

/-- Domain.kerml `SecondsOrder`:  an instant at fewer seconds is earlier. -/
theorem seconds_lt (t1 t2 : Time) (h : seconds t1 < seconds t2) : tprec t1.val t2.val := by
  show toLex (seconds t1, microstep t1) < toLex (seconds t2, microstep t2)
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

/-- Domain.kerml `SecondsMono`:  a later instant is at no fewer seconds. -/
theorem seconds_le_of_le {t1 t2 : Time} (h : t1.val ≼ t2.val) : seconds t1 ≤ seconds t2 := by
  rcases toLex_le_toLex.mp (show toLex (seconds t1, microstep t1) ≤ toLex (seconds t2, microstep t2)
    from h) with h | h
  · exact h.le
  · exact h.1.le

theorem seconds_le_of_lt {t1 t2 : Time} (h : t1.val ≺ t2.val) : seconds t1 ≤ seconds t2 :=
  seconds_le_of_le (le_of_lt h)

/-- `instant(seconds(t) - d)` is no later than `t` when `d ≥ 0` (2026-11-10):  the window
`instant(seconds(now) - d)..now` of a formula such as VVI's `PACE` contains `now`. -/
theorem instant_sub_le (t : Time) {d : ℝ} (hd : 0 ≤ d) : instant (seconds t - d) ≤ t := by
  unfold instant
  split
  · show toLex (seconds t - d, (0 : ℕ)) ≤ toLex (seconds t, microstep t)
    rcases (sub_le_self (seconds t) hd).lt_or_eq with h | h
    · exact toLex_le_toLex.mpr (Or.inl h)
    · exact toLex_le_toLex.mpr (Or.inr ⟨h, Nat.zero_le _⟩)
  · exact t.2.1

/-- Domain.kerml `MicrostepOrder`:  instants at the same seconds are ordered by microstep. -/
theorem lt_iff_microstep {t1 t2 : Time} (h : seconds t1 = seconds t2) :
    tprec t1.val t2.val ↔ microstep t1 < microstep t2 := by
  show t1.val < t2.val ↔ _
  rw [← toLex_seconds_microstep t1, ← toLex_seconds_microstep t2, Prod.Lex.lt_iff]
  simp [h]

/-- A BLESS-logic temporal value: what SFS.mm's `A` denotes when read as varying
with the world/instant -- one plain value per instant. -/
abbrev TVal (α : Type*) := Time → α

/-- A BLESS-logic temporal predicate: SFS.mm's `ph`, read as a function from instants
to truth values rather than an opaque schema letter, so every "interpretation
distributes over connective X" fact below is an ordinary fact about pointwise-defined
functions. -/
abbrev TProp := Time → Prop

/-- SFS.mm `wboldit`, i.e. `boldI [[ ph , t_0 ]]`: interpretation at a specific
instant. Definitionally just application, since `TProp` already *is* "value at each
instant". -/
def interpAt (φ : TProp) (t0 : Time) : Prop := φ t0

/-- SFS.mm `wboldi`, i.e. `boldI [[ ph ]]`: untimed/"always" interpretation -- `φ`
holds at every instant (the modal `□`, matching SFS.mm's own gloss "Tautologies are
expressed as `boldI [[ ph ]]`"). -/
def interp (φ : TProp) : Prop := ∀ t, φ t

/-- SFS.mm `ax-bl.taut`. Provable here, not axiomatized: a plain (non-temporal)
Metamath wff `ph`, embedded as a `TProp` via the constant function, is trivially
`interp`-true once any instant exists (`TIME_nonempty` guarantees one). -/
theorem ax_dl_taut {p : Prop} : p → interp (fun (_ : Time) => p) := fun h _ => h

/-- SFS.mm `bl.ty` (SFS.mm's own `$= ?`, unproven there). Same constant-embedding
argument as `ax_dl_taut`: a plain set-membership fact `A ∈ B` is trivially
`interp`-true once embedded. -/
theorem dl_ty {α} {A : α} {B : Set α} : A ∈ B → interp (fun (_ : Time) => A ∈ B) :=
  ax_dl_taut

/-- SFS.mm `ax-bl.models`. The `t_0 ∈ TIME` hypothesis SFS.mm carries is no longer
stated separately: it's now automatic from `t0`'s type. -/
theorem ax_dl_models {φ : TProp} {t0 : Time} : interp φ → interpAt φ t0 := fun h => h t0

/-- SFS.mm `bl.tyt` (SFS.mm's own `$= ?`, unproven there). Timed counterpart of
`bl.ty`, same argument, now trivially both directions since `interpAt` is literal
evaluation. -/
theorem dl_tyt {α} {A : α} {B : Set α} {t0 : Time} : A ∈ B ↔ interpAt (fun _ => A ∈ B) t0 := Iff.rfl

/-- SFS.mm `ax-bl.bi`. Read with `ph`/`ps` as ordinary (non-temporally-varying) Props,
embedded the same constant way as `ax_dl_taut`/`bl.ty` -- the only reading under which
the axiom's antecedent `(ph <-> ps)`, a bare untimed biconditional with no `boldI`
wrapper at all, is well-formed independent of any instant. Under that reading it is
`Iff.rfl`, not a fresh axiom. SFS.mm's `t_1,t_2 ∈ TIME` hypotheses are likewise
automatic now, from `t1 t2 : Time`. -/
theorem ax_dl_bi {p q : Prop} {t1 t2 : Time} (_ : t1 = t2) :
    (p ↔ q) ↔ (interpAt (fun (_ : Time) => p) t1 ↔ interpAt (fun (_ : Time) => q) t2) := Iff.rfl

/-- SFS.mm `wboldic`/`wboldict`: untimed and timed interpretation of *values*.
Timed is again literal evaluation; untimed is anchored at instant `0` (`0 ∈ TIME` via
`TIME_nonempty`). Unlike predicate-`interp` this is not a `∀`-aggregation, so it
commutes with every pointwise-defined value operator unconditionally (see
`interpVal_add` etc. below) -- SFS.mm's `ax-bl.modelsc` (only meaningful when `A`
is actually constant) is not restated as an axiom since it is not needed to make any
of the value-side distribution facts below provable. -/
def interpValAt {α} (A : TVal α) (t0 : Time) : α := A t0
def interpVal {α} (A : TVal α) : α := A ⟨0, TIME_nonempty⟩

/-- SFS.mm `ax-bl.eq`, the value-level counterpart of `ax_dl_bi` above, same reading
(`A`/`B` as ordinary, non-temporally-varying values). -/
theorem ax_dl_eq {α} {A B : α} {t1 t2 : Time} (_ : t1 = t2) :
    (A = B) ↔ (interpValAt (fun (_ : Time) => A) t1 = interpValAt (fun (_ : Time) => B) t2) :=
  Iff.rfl

/-! ### Temporal interval quantification (SFS.mm lines 1100-1174)

`bl.alldd`/`bl.allcd`/`bl.allcc`/`bl.alldc` just unfold what membership in a
closed/open-left/open/open-right interval means arithmetically -- already exactly
Mathlib's `Set.mem_Icc`/`Set.mem_Ioc`/`Set.mem_Ioo`/`Set.mem_Ico`. SFS.mm carries
`t1,t2 ∈ TIME` as an explicit `$e` hypothesis on this family (unlike `bl.exdd` and
friends below, which have none) -- `t1 t2 : Time` here makes that automatic instead.
`bl.exdd`/`bl.excc`/`bl.excd`/`bl.exdc` are the same generic classical fact
(`∃x,Px ↔ ¬∀x,¬Px`) instantiated at each of the four intervals in turn -- proved
once below (`exists_iff_not_forall_not`), not four times; their `t1,t2` stay plain
`Instant`s, matching SFS.mm's own (hypothesis-free) statement of them -- only the
bound `x` is forced to `Time`, by `φ`'s type. -/

theorem dl_alldd (t1 t2 : Time) (φ : TProp) :
    (∀ x : Time, x.val ∈ Set.Icc t1.val t2.val ∧ φ x) ↔
      (∀ x : Time, t1.val ≤ x.val ∧ x.val ≤ t2.val ∧ φ x) := by
  simp [Set.mem_Icc, and_assoc]

theorem dl_allcd (t1 t2 : Time) (φ : TProp) :
    (∀ x : Time, x.val ∈ Set.Ioc t1.val t2.val ∧ φ x) ↔
      (∀ x : Time, t1.val < x.val ∧ x.val ≤ t2.val ∧ φ x) := by
  simp [Set.mem_Ioc, and_assoc]

theorem dl_allcc (t1 t2 : Time) (φ : TProp) :
    (∀ x : Time, x.val ∈ Set.Ioo t1.val t2.val ∧ φ x) ↔
      (∀ x : Time, t1.val < x.val ∧ x.val < t2.val ∧ φ x) := by
  simp [Set.mem_Ioo, and_assoc]

theorem dl_alldc (t1 t2 : Time) (φ : TProp) :
    (∀ x : Time, x.val ∈ Set.Ico t1.val t2.val ∧ φ x) ↔
      (∀ x : Time, t1.val ≤ x.val ∧ x.val < t2.val ∧ φ x) := by
  simp [Set.mem_Ico, and_assoc]

/-- The common shape behind `bl.exdd`/`bl.excc`/`bl.excd`/`bl.exdc`: plain classical
De Morgan, nothing interval-specific about it. -/
theorem exists_iff_not_forall_not {D : Type*} (P : D → Prop) : (∃ x, P x) ↔ ¬ ∀ x, ¬ P x := by
  constructor
  · rintro ⟨x, hx⟩ h; exact h x hx
  · intro h; by_contra hne; exact h (fun x hx => hne ⟨x, hx⟩)

/-- SFS.mm `bl.exdd`. -/
theorem dl_exdd (t1 t2 : Instant) (φ : TProp) :
    (∃ x : Time, x.val ∈ Set.Icc t1 t2 ∧ φ x) ↔ ¬ ∀ x : Time, ¬ (x.val ∈ Set.Icc t1 t2 ∧ φ x) :=
  exists_iff_not_forall_not _
/-- SFS.mm `bl.excc`. -/
theorem dl_excc (t1 t2 : Instant) (φ : TProp) :
    (∃ x : Time, x.val ∈ Set.Ioo t1 t2 ∧ φ x) ↔ ¬ ∀ x : Time, ¬ (x.val ∈ Set.Ioo t1 t2 ∧ φ x) :=
  exists_iff_not_forall_not _
/-- SFS.mm `bl.excd`. -/
theorem dl_excd (t1 t2 : Instant) (φ : TProp) :
    (∃ x : Time, x.val ∈ Set.Ioc t1 t2 ∧ φ x) ↔ ¬ ∀ x : Time, ¬ (x.val ∈ Set.Ioc t1 t2 ∧ φ x) :=
  exists_iff_not_forall_not _
/-- SFS.mm `bl.exdc`. -/
theorem dl_exdc (t1 t2 : Instant) (φ : TProp) :
    (∃ x : Time, x.val ∈ Set.Ico t1 t2 ∧ φ x) ↔ ¬ ∀ x : Time, ¬ (x.val ∈ Set.Ico t1 t2 ∧ φ x) :=
  exists_iff_not_forall_not _

/-! ### Logic operators, pointwise (SFS.mm's `boldI`-distribution sections) -/

def tand (φ ψ : TProp) : TProp := fun t => φ t ∧ ψ t
def tor (φ ψ : TProp) : TProp := fun t => φ t ∨ ψ t
def tnot (φ : TProp) : TProp := fun t => ¬ φ t
def timp (φ ψ : TProp) : TProp := fun t => φ t → ψ t
def tiff (φ ψ : TProp) : TProp := fun t => φ t ↔ ψ t

infixr:70 " ∧ₜ " => tand
infixr:65 " ∨ₜ " => tor
prefix:75 "¬ₜ" => tnot
infixr:60 " →ₜ " => timp
infix:55 " ↔ₜ " => tiff

/- SFS.mm `df-bl.ant` (timed conjunction) and every other *timed* two- or three-place
connective distribution law (`df-bl.ort`, `df-bl.imt`, `df-bl.bit`, `df-bl.nott`,
`bl.an3t`, `bl.or3t`, ...): all `rfl`, since `interpAt` is literal evaluation and
every `t_` combinator above is defined pointwise. One proof stands for the whole
family regardless of arity or nesting. -/
-- (illustrative `example`s below cannot themselves carry a `/-- -/` docstring)
example (φ ψ : TProp) (t0 : Time) : interpAt (φ ∧ₜ ψ) t0 ↔ (interpAt φ t0 ∧ interpAt ψ t0) := Iff.rfl
example (φ ψ : TProp) (t0 : Time) : interpAt (φ ∨ₜ ψ) t0 ↔ (interpAt φ t0 ∨ interpAt ψ t0) := Iff.rfl
example (φ ψ : TProp) (t0 : Time) : interpAt (φ →ₜ ψ) t0 ↔ (interpAt φ t0 → interpAt ψ t0) := Iff.rfl
example (φ ψ : TProp) (t0 : Time) : interpAt (φ ↔ₜ ψ) t0 ↔ (interpAt φ t0 ↔ interpAt ψ t0) := Iff.rfl
example (φ : TProp) (t0 : Time) : interpAt (¬ₜφ) t0 ↔ ¬ interpAt φ t0 := Iff.rfl

/-- SFS.mm `df-bl.an` (untimed). Sound: `□` distributes over `∧` (`forall_and`). -/
theorem dl_an (φ ψ : TProp) : interp (φ ∧ₜ ψ) ↔ (interp φ ∧ interp ψ) := forall_and

/-- SFS.mm `df-bl.al` (untimed universal quantification exportation). Sound: swapping
two `∀`s is always valid. -/
theorem dl_al {D : Type*} (φ : D → TProp) : interp (fun t => ∀ x, φ x t) ↔ ∀ x, interp (φ x) :=
  forall_comm

/-- SFS.mm `bl.3an` (untimed, three terms): a direct corollary of `dl_an`
(applied to the flat right-associated shape), not a fresh axiom. -/
theorem dl_3an (φ ψ ch : TProp) : interp (φ ∧ₜ ψ ∧ₜ ch) ↔ (interp φ ∧ interp ψ ∧ interp ch) := by
  simp only [interp, tand, forall_and]

/-- SFS.mm `bl.dfrex2` (untimed). Unlike `bl.ex` below, this one *is* sound: it
compares `interp` of two *pointwise*-equivalent `TProp`s (`∃x∈A,φxt` and
`¬∀x∈A,¬φxt` are classically equivalent for every fixed `t`, no swap of `∀t` past
`∃x` involved), so it is a congruence fact, not a K-axiom-asymmetry one. -/
theorem dl_dfrex2 {D : Type*} (A : Set D) (φ : D → TProp) :
    interp (fun t => ∃ x ∈ A, φ x t) ↔ interp (fun t => ¬ ∀ x ∈ A, ¬ φ x t) := by
  apply forall_congr'
  intro t
  constructor
  · rintro ⟨x, hx, hφ⟩ h
    exact h x hx hφ
  · intro h
    by_contra hne
    push Not at hne
    exact h hne

/-- SFS.mm `df-bl.or` (untimed), sound direction only. The converse
(`interp (φ ∨ₜ ψ) → interp φ ∨ interp ψ`) is **false** in general: witnessed on
`TIME` as soon as it has two distinct instants `t1 ≠ t2` by `φ := (· = t1)`,
`ψ := (· = t2)` -- `φ ∨ₜ ψ` holds at every instant in `{t1, t2}` but neither disjunct
holds at both, so `interp (φ ∨ₜ ψ)` restricted to `{t1,t2}` would hold while
`interp φ ∨ interp ψ` fails. SFS.mm's `df-bl.or` states the full (unsound)
biconditional; not restated here. See the file-level doc comment. -/
theorem dl_or_sound (φ ψ : TProp) : (interp φ ∨ interp ψ) → interp (φ ∨ₜ ψ) := by
  rintro (h | h) t
  · exact Or.inl (h t)
  · exact Or.inr (h t)

/-- SFS.mm `bl.3or` (untimed, three terms), sound direction only -- same asymmetry
as `df-bl.or`, one level deeper. -/
theorem dl_3or_sound (φ ψ ch : TProp) : (interp φ ∨ interp ψ ∨ interp ch) → interp (φ ∨ₜ ψ ∨ₜ ch) := by
  rintro (h | h | h) t
  · exact Or.inl (h t)
  · exact Or.inr (Or.inl (h t))
  · exact Or.inr (Or.inr (h t))

-- Witness that the converse of `df-bl.or` (untimed) is not derivable. `interp` now
-- quantifies over all of `Time` (i.e. `TIME = [0,now]`), so the earlier `ℝ`-wide
-- witness (`φ := 0≤·`, `ψ := ·<0`) no longer even makes sense as a counterexample --
-- every `t : Time` already satisfies `0 ≤ seconds t`. Split `TIME` at its own midpoint
-- instead: `φ := (seconds · ≤ now/2)`, `ψ := (now/2 < seconds ·)`. `∀t,φt∨ψt` is trichotomy,
-- unconditionally true. Disproving `∀t,φt` needs `TIME` to have more than one point
-- (`0 < now`) -- if `now = 0`, `TIME = {0}` and `φ` would be a tautology too, so this
-- hypothesis is genuinely necessary here, not just convenient.
example (_hgt : 0 < now) :
    interp ((fun t : Time => seconds t ≤ now / 2) ∨ₜ (fun t : Time => now / 2 < seconds t)) := by
  intro t
  by_cases h : seconds t ≤ now / 2
  · exact Or.inl h
  · exact Or.inr (not_le.mp h)

example (hgt : 0 < now) : ¬ interp (fun t : Time => seconds t ≤ now / 2) :=
  fun h => absurd (show now ≤ now / 2 from h ⟨nowI, dl_nowt⟩) (not_le.mpr (by linarith))

example : ¬ interp (fun t : Time => now / 2 < seconds t) :=
  fun h => absurd (show now / 2 < 0 from h ⟨0, TIME_nonempty⟩) (not_lt.mpr (by linarith [now_nonneg]))

/-- SFS.mm `df-bl.not` (untimed), sound direction only: `interp(¬ₜφ) → ¬interp φ`
is the valid direction (if `φ` fails at every instant it certainly doesn't hold at
every instant). The converse is **false** in general, same K-axiom-asymmetry
character as `df-bl.or`: reusing `φ := (seconds · ≤ now/2)` from above, `interp(¬ₜφ)` is
false (`φ` holds, doesn't fail, at `0`) regardless of `interp φ`. Not restated as a
full axiom; see the file-level doc comment. -/
theorem dl_not_sound (φ : TProp) : interp (¬ₜφ) → ¬ interp φ :=
  fun h hall => h ⟨0, TIME_nonempty⟩ (hall ⟨0, TIME_nonempty⟩)

example : ¬ interp (¬ₜ(fun t : Time => seconds t ≤ now / 2)) :=
  fun h => h ⟨0, TIME_nonempty⟩ (show (0 : ℝ) ≤ now / 2 by linarith [now_nonneg])

/-- SFS.mm `df-bl.im` (untimed), sound direction only (the modal K-axiom shape). The
converse fails by the same shape as `df-bl.or` (take `ψ := fun _ => False` so
`φ →ₜ ψ` becomes `¬ₜφ`, reducing to the `¬` case). Not restated as an axiom; see the
file-level doc comment. -/
theorem dl_im_sound (φ ψ : TProp) : interp (φ →ₜ ψ) → (interp φ → interp ψ) :=
  fun h hφ t => h t (hφ t)

/-- SFS.mm `df-bl.bi` (untimed), sound direction only, same K-axiom-asymmetry
character as `df-bl.or`/`df-bl.not`/`df-bl.im`. Unlike those three, the file-level doc
comment above named this one as unsound too but never supplied its own witness -- added
here (and the counterexample just below) to actually establish that claim before it's
used to justify weakening `SFS.mm`'s `df-bl.bi`. -/
theorem dl_bi_sound (φ ψ : TProp) : interp (φ ↔ₜ ψ) → (interp φ ↔ interp ψ) :=
  fun h => ⟨fun hφ t => (h t).mp (hφ t), fun hψ t => (h t).mpr (hψ t)⟩

-- Witness that the converse of `df-bl.bi` (untimed) is not derivable: `φ := (seconds ·=0)`,
-- `ψ := (seconds ·=now)` are both non-tautological on `TIME` (each fails at the other's unique
-- point, given `0 < now`), so `interp φ ↔ interp ψ` holds vacuously (`False ↔ False`),
-- while `φ ↔ₜ ψ` itself fails at `0` (`φ` holds there, `ψ` doesn't), so
-- `interp (φ ↔ₜ ψ)` is false -- `(True) → (False)`, the implication fails.
example (hgt : 0 < now) :
    (interp (fun t : Time => seconds t = 0) ↔ interp (fun t : Time => seconds t = now)) ∧
    ¬ interp ((fun t : Time => seconds t = 0) ↔ₜ (fun t : Time => seconds t = now)) := by
  have hφ0 : ¬ interp (fun t : Time => seconds t = 0) :=
    fun h => absurd (show now = 0 from h ⟨nowI, dl_nowt⟩) (by linarith)
  have hψ0 : ¬ interp (fun t : Time => seconds t = now) :=
    fun h => absurd (show (0 : ℝ) = now from h ⟨0, TIME_nonempty⟩) (by linarith)
  refine ⟨⟨fun h => (hφ0 h).elim, fun h => (hψ0 h).elim⟩, fun h => ?_⟩
  have h0 := h ⟨0, TIME_nonempty⟩
  exact absurd (show (0 : ℝ) = now from h0.mp rfl) (by intro he; linarith [he.symm])

/-- SFS.mm `bl.dfrex2`/`bl.ex` (untimed existential exportation), sound direction
only. The converse (`interp (fun t => ∃ x, φ x t) → ∃ x, interp (φ x)`) is the classic
invalid `∀∃`-to-`∃∀` swap: different instants may need different witnesses. Not
restated as an axiom; see the file-level doc comment. -/
theorem dl_ex_sound {D : Type*} (φ : D → TProp) :
    (∃ x, interp (φ x)) → interp (fun t => ∃ x, φ x t) :=
  fun ⟨x, hx⟩ t => ⟨x, hx t⟩

/-- SFS.mm `df-bl.ralt`, timed restricted universal quantification: `rfl`, same
reason every other timed fact is -- `interpAt` is literal evaluation. -/
theorem dl_ralt {D : Type*} (φ : D → TProp) (A : Set D) (t0 : Time) :
    interpAt (fun t => ∀ x ∈ A, φ x t) t0 ↔ ∀ x, x ∈ A → interpAt (φ x) t0 := Iff.rfl

/-- SFS.mm `df-bl.rext`, timed restricted existential quantification. -/
theorem dl_rext {D : Type*} (φ : D → TProp) (A : Set D) (t0 : Time) :
    interpAt (fun t => ∃ x ∈ A, φ x t) t0 ↔ ∃ x, x ∈ A ∧ interpAt (φ x) t0 := Iff.rfl

/-! ### Value-level operators (SFS.mm's arithmetic `boldI`-distribution sections) -/

/-- SFS.mm `df-bl.addt`/`df-bl.add`/`df-bl.subt`/`df-bl.sub`/`df-bl.mult`/`df-bl.mul`/
`df-bl.divt`/`df-bl.div`/`df-bl.umt`/`df-bl.um`: all `rfl`. `interpVal`/`interpValAt`
are point evaluation (at `0`, resp. `t0`) of ordinary Mathlib `Pi`-instance pointwise
arithmetic on `Instant → ℝ`, and point evaluation always commutes with pointwise
operators -- no constancy assumption needed, unlike the predicate case above. -/
example (A B : TVal ℝ) (t0 : Time) : interpValAt (A + B) t0 = interpValAt A t0 + interpValAt B t0 := rfl
example (A B : TVal ℝ) : interpVal (A + B) = interpVal A + interpVal B := rfl
example (A B : TVal ℝ) (t0 : Time) : interpValAt (A - B) t0 = interpValAt A t0 - interpValAt B t0 := rfl
example (A B : TVal ℝ) : interpVal (A - B) = interpVal A - interpVal B := rfl
example (A B : TVal ℝ) (t0 : Time) : interpValAt (A * B) t0 = interpValAt A t0 * interpValAt B t0 := rfl
example (A B : TVal ℝ) : interpVal (A * B) = interpVal A * interpVal B := rfl
example (A B : TVal ℝ) (t0 : Time) : interpValAt (A / B) t0 = interpValAt A t0 / interpValAt B t0 := rfl
example (A B : TVal ℝ) : interpVal (A / B) = interpVal A / interpVal B := rfl
example (A : TVal ℝ) (t0 : Time) : interpValAt (-A) t0 = -interpValAt A t0 := rfl
example (A : TVal ℝ) : interpVal (-A) = -interpVal A := rfl

/-- SFS.mm `df-bl.eq`/`df-bl.eqt`/`df-bl.lt`/`df-bl.ltt`/`df-bl.am`/`df-bl.amt`:
relations between temporal values, lifted pointwise the same way. -/
def teq (A B : TVal ℝ) : TProp := fun t => A t = B t
def tlt (A B : TVal ℝ) : TProp := fun t => A t < B t
def tle (A B : TVal ℝ) : TProp := fun t => A t ≤ B t

example (A B : TVal ℝ) (t0 : Time) : interpAt (teq A B) t0 ↔ interpValAt A t0 = interpValAt B t0 := Iff.rfl
example (A B : TVal ℝ) (t0 : Time) : interpAt (tlt A B) t0 ↔ interpValAt A t0 < interpValAt B t0 := Iff.rfl
example (A B : TVal ℝ) (t0 : Time) : interpAt (tle A B) t0 ↔ interpValAt A t0 ≤ interpValAt B t0 := Iff.rfl

/-- SFS.mm `bl.bitrit`: transitivity of timed `boldI`-biconditional -- literally
`Iff.trans`, not a fresh fact, since `interpAt` is just evaluation. -/
theorem dl_bitrit {φ ψ ch : TProp} {t0 : Time} (h1 : interpAt (φ ↔ₜ ψ) t0)
    (h2 : interpAt (ψ ↔ₜ ch) t0) : interpAt (φ ↔ₜ ch) t0 := h1.trans h2

/-! ## The `@` operator (SFS.mm lines 1560-2067) -/

/-- SFS.mm `wat`/`clat0`, i.e. `(ph @ t_0)`/`(A @ t_0)`: evaluate at `t0`, freezing
the result into a *constant* temporal predicate/value (so it can validly be `@`'d
again, matching `df-bl.at2`'s "double `@` is inconsequential"). Because the result is
constant, `@` distributing over any pointwise-defined connective or operator is `rfl`
-- this one construction subsumes SFS.mm's entire "Distribute Temporal Operator @"
section (`bl.atan2i`/`bl.atan3i`/`bl.atan3ri`/`bl.atan3li`/`bl.ator2i`/... and their
value/arithmetic analogues, ~100 theorems), for arbitrary composition depth, not just
the specific two- or three-term/left/right shapes SFS.mm had to spell out one by one. -/
def atP (φ : TProp) (t0 : Time) : TProp := fun _ => φ t0
def atC {α} (A : TVal α) (t0 : Time) : TVal α := fun _ => A t0

/-- SFS.mm `df-bl.at`. -/
theorem dl_at (φ : TProp) (t0 : Time) : interp (atP φ t0) ↔ interpAt φ t0 :=
  ⟨fun h => h t0, fun h _ => h⟩

/-- SFS.mm `df-bl.atc`. -/
theorem dl_atc {α} (A : TVal α) (t0 : Time) : interpVal (atC A t0) = interpValAt A t0 := rfl

/-- SFS.mm `df-bl.at2`: double `@` collapses to the first (outer) evaluation. -/
theorem dl_at2 (φ : TProp) (t1 t2 : Time) : interp (atP (atP φ t1) t2) ↔ interpAt φ t1 :=
  (dl_at (atP φ t1) t2).trans Iff.rfl

/-- SFS.mm `df-bl.at2c`. -/
theorem dl_at2c {α} (A : TVal α) (t1 t2 : Time) :
    interpVal (atC (atC A t1) t2) = interpValAt A t1 := rfl

/-- SFS.mm `bl.atintro`. SFS.mm's `t_0 ∈ TIME` hypothesis is automatic now. -/
theorem dl_atintro {φ : TProp} {t0 : Time} : interp φ → interp (atP φ t0) :=
  fun h _ => h t0

/-- General @-distributes-over-any-pointwise-binary-connective fact, SFS.mm
`bl.atan2i`/`bl.ator2i`/... in one shot. -/
theorem atP_binop (g : Prop → Prop → Prop) (φ ψ : TProp) (t0 : Time) :
    atP (fun t => g (φ t) (ψ t)) t0 = fun _ => g (φ t0) (ψ t0) := rfl

/-- SFS.mm `df-bl.atan2`/`bl.atan2i`. -/
theorem atP_and (φ ψ : TProp) (t0 : Time) : atP (φ ∧ₜ ψ) t0 = atP φ t0 ∧ₜ atP ψ t0 := rfl
/-- SFS.mm `df-bl.ator2`/`bl.ator2i`. -/
theorem atP_or (φ ψ : TProp) (t0 : Time) : atP (φ ∨ₜ ψ) t0 = atP φ t0 ∨ₜ atP ψ t0 := rfl
/-- SFS.mm `df-bl.atnot`/`bl.atnoti`. -/
theorem atP_not (φ : TProp) (t0 : Time) : atP (¬ₜφ) t0 = ¬ₜ(atP φ t0) := rfl
theorem atP_imp (φ ψ : TProp) (t0 : Time) : atP (φ →ₜ ψ) t0 = atP φ t0 →ₜ atP ψ t0 := rfl
/-- SFS.mm `df-bl.atbid`/`bl.atbidi`. -/
theorem atP_iff (φ ψ : TProp) (t0 : Time) : atP (φ ↔ₜ ψ) t0 = atP φ t0 ↔ₜ atP ψ t0 := rfl
/- Three-term, and any-nesting, conjunction/disjunction all fall out of `atP_and`/
`atP_or` for free (SFS.mm `bl.atan3i`/`bl.atan3ri`/`bl.atan3li`/`bl.ator3i`/
`bl.ator3ri`/`bl.ator3li`): e.g. `(φ ∧ₜ ψ) ∧ₜ ch` is already `fun t => (φ ∧ₜ ψ) t ∧ ch t`,
so `atP_and` applied twice covers it, no separate lemma needed. -/
example (φ ψ ch : TProp) (t0 : Time) :
    atP (φ ∧ₜ ψ ∧ₜ ch) t0 = atP φ t0 ∧ₜ atP ψ t0 ∧ₜ atP ch t0 := rfl

/-- SFS.mm `df-bl.atad2`/`bl.atad2i`. -/
theorem atC_add (A B : TVal ℝ) (t0 : Time) : atC (A + B) t0 = atC A t0 + atC B t0 := rfl
/-- SFS.mm `df-bl.atsub`/`bl.atsubi`. -/
theorem atC_sub (A B : TVal ℝ) (t0 : Time) : atC (A - B) t0 = atC A t0 - atC B t0 := rfl
/-- SFS.mm `df-bl.atmul2`/`bl.atmul2i`. -/
theorem atC_mul (A B : TVal ℝ) (t0 : Time) : atC (A * B) t0 = atC A t0 * atC B t0 := rfl
/-- SFS.mm `df-bl.atdiv`/`bl.atdivi`. -/
theorem atC_div (A B : TVal ℝ) (t0 : Time) : atC (A / B) t0 = atC A t0 / atC B t0 := rfl
/-- SFS.mm `df-bl.atum`/`bl.atumi`. -/
theorem atC_neg (A : TVal ℝ) (t0 : Time) : atC (-A) t0 = -atC A t0 := rfl

-- SFS.mm `bl.atad3`/`bl.atad3l`/`bl.atad`/`bl.atmul3`/`bl.atmul3l`/`bl.atmul` (the
-- 3-term and "generic list" `+(cl_1,cl_2)x`/`*(cl_1,cl_2)x` variants) depend on the
-- multiterm-arithmetic-list machinery from SFS.mm's skipped lines 1-970; out of
-- scope for the same reason those lines are. `atC_add`/`atC_mul` already give the
-- 2-term case, and the 3-term case is `atC_add`/`atC_mul` applied twice, same as
-- the `@`-over-conjunction 3-term case above.

/-- SFS.mm `df-bl.ateq`/`bl.ateq`. -/
theorem atP_teq (A B : TVal ℝ) (t0 : Time) : atP (teq A B) t0 = teq (atC A t0) (atC B t0) := rfl
/-- SFS.mm `df-bl.atlt`/`bl.atlti`. -/
theorem atP_tlt (A B : TVal ℝ) (t0 : Time) : atP (tlt A B) t0 = tlt (atC A t0) (atC B t0) := rfl
/-- SFS.mm `bl.atami`. -/
theorem atP_tle (A B : TVal ℝ) (t0 : Time) : atP (tle A B) t0 = tle (atC A t0) (atC B t0) := rfl

/-- SFS.mm `df-bl.atal`, `@` distributing over restricted universal quantification. -/
theorem atP_ralt {D : Type*} (φ : D → TProp) (A : Set D) (t0 : Time) :
    atP (fun t => ∀ x ∈ A, φ x t) t0 = fun t => ∀ x ∈ A, atP (φ x) t0 t := rfl

/-- SFS.mm `df-bl.atexi`, `@` distributing over restricted existential quantification. -/
theorem atP_rext {D : Type*} (φ : D → TProp) (A : Set D) (t0 : Time) :
    atP (fun t => ∃ x ∈ A, φ x t) t0 = fun t => ∃ x ∈ A, atP (φ x) t0 t := rfl

-- SFS.mm `df-bl.atsum`/`df-bl.atprod`/`df-bl.atqq` (`@` distributing over `sum_`/
-- `prod_`/conditional expressions) are out of scope: unlike every fact above, these
-- would need real `Finset.sum`/`if`-`then`-`else` integration, not just unfolding a
-- `def`, and are a different (and larger) undertaking from the rest of this section.

/-- SFS.mm `df-bl.atbi`: `@`-congruence for predicates. `ph`/`ps` read as pointwise-
equivalent `TProp`s (`interp (φ ↔ₜ ψ)`), the same convention as `ax_dl_bi`/`ax_dl_eq`
extended to genuinely temporal (not just constant-embedded) predicates -- this is
what "`(ph<->ps)`, no `boldI` wrapper, no time index" must mean for `ph`/`ps` that
*do* vary with time, since a bare `<->` between two `Instant → Prop`s doesn't
otherwise typecheck as a single `Prop`. SFS.mm's `bl.atbii` is the same fact with
its hypotheses spelled out as separate premises; not restated separately. -/
theorem dl_atbi {φ ψ : TProp} {t1 t2 : Time} (ht : t1 = t2) (hpq : interp (φ ↔ₜ ψ)) :
    interp (atP φ t1) ↔ interp (atP ψ t2) := by
  rw [dl_at, dl_at, ht]
  exact hpq t2

/-- SFS.mm `df-bl.ateqc`: `@`-congruence for values, literal substitution (`A = B`
and `t1 = t2` as actual equalities, unlike `dl_atbi`'s pointwise-iff reading,
since values genuinely can be compared by `=`). SFS.mm's `bl.ateqci` is the same
fact with hypotheses spelled out separately; not restated. -/
theorem dl_ateqc {α} {A B : TVal α} {t1 t2 : Time} (ht : t1 = t2) (hAB : A = B) :
    interpVal (atC A t1) = interpVal (atC B t2) := by subst ht; subst hAB; rfl

-- SFS.mm `bl.atintroc` and `df-bl.atrt` are not restated: `bl.atintroc` ("a constant
-- value's `@`-frozen value is still that constant") needs the same "`A` is actually
-- constant" side condition `ax-bl.modelsc` needed and wasn't restated for (see the
-- `interpVal`/`interpValAt` doc comment above) -- `atC A t0`'s value only matches
-- `interpVal A`'s *anchor-at-`0`* value when `A` doesn't vary, which isn't assumed
-- here. `df-bl.atrt` ("applying `@` retains type") is automatic in a typed setting:
-- if `A : TVal α` then `atC A t0 : TVal α` by construction, nothing to prove.

/-! ## The `^.` operator (SFS.mm lines 2067-2726)

`shiftP`/`shiftC` from earlier passes are gone. A shift by `D×n` can carry an instant
outside `TIME` even when the starting instant is inside it -- exactly why SFS.mm's own
`df-bl.ts`/`bl.tsi` carry a `(t0+D×A) ∈ TIME` side condition (`bl.tsi`'s fourth
hypothesis) that earlier passes here could silently ignore (`TVal`/`TProp` ranged over
all of `ℝ` then). Now that they range over `Time`, that hypothesis is unavoidable, so
`shiftEval`/`shiftEvalC` take it as an explicit argument rather than pretending the
shift is always defined; see the file-level "Third pass" doc comment for why a
"default when out of `TIME`" alternative doesn't work (it breaks negation). Every
theorem below is `rfl`/`Iff.rfl` all the same -- the hypothesis is threaded, not
discharged by a tactic. -/

/-- An instant shifted by `d` seconds, at the same microstep (superdense time, 2026-11-09):
`^.`'s `t0+D×A` is arithmetic on seconds. -/
def shiftI (x : Instant) (d : ℝ) : Instant := toLex ((ofLex x).1 + d, (ofLex x).2)

/-- SFS.mm `wts`/`clats`: evaluate `φ`/`A` shifted by `n` whole multiples of step
size `D` from `t0`, given that lands back in `TIME`. `Prop`/value-valued (not
`TProp`/`TVal`-valued): tied to one specific `t0` together with its validity proof,
matching `df-bl.ts`'s own shape (`boldI[[(ph^.A),t0]] <-> boldI[[ph,(t0+D×A)]]`,
itself only characterized under this same side condition) rather than trying to keep
`^.` reusable as a free-standing operator the way `@` (`atP`/`atC`) is -- `@` needs no
such condition, since freezing at an already-valid `t0` can't leave `TIME`. -/
def shiftEval (φ : TProp) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) : Prop :=
  φ ⟨shiftI t0.val (D * n), h⟩

/-- Value-level counterpart of `shiftEval`. -/
def shiftEvalC {α} (A : TVal α) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) : α :=
  A ⟨shiftI t0.val (D * n), h⟩

/-- The DSL's `^` (2026-11-29), BLESS's history `φ^(-k)` of a periodic thread:  the dispatch
instant of the period `k` periods before the one `t` is in, `instant((⌊seconds(t)/P⌋ - k) * P)`,
`P` the thread's period, microstep 0;  `start` when that is before start-of-operation.  A shift
never reaches past `t` (`ago_le`):  the worlds of the modal logic are the instants of
`TIME = [start, now]`, and BLESS's `φ^1` (the next period, where a transition's new values are
seen, BLESS having no microsteps) has no counterpart.  A periodic thread is dispatched at the
multiples of its period from start-of-operation (AADL's default, no `Dispatch_Offset`), so
`ago P t 0` is the dispatch that began `t`'s period (`ago_dispatch`), the start of its
transition's action, which takes microsteps at the same seconds:  in a transition's Q, `x^0`
is `x` when the action started, `x` itself its value when the action is done.  Total, so `^`
may stand under a quantifier over the number of periods (`forall j~Nat in 0 .. 10 are
(P)^(-j)`) with no side condition.  It replaces `shiftT` (2026-11-28), which shifted by any
integer number of periods, keeping the microstep. -/
noncomputable def ago (P : ℝ) (t : Time) (k : ℕ) : Time :=
  instant (((⌊seconds t / P⌋ - k : ℤ) : ℝ) * P)

/-- A shift lands on a dispatch, at microstep 0. -/
theorem microstep_ago (P : ℝ) (t : Time) (k : ℕ) : microstep (ago P t k) = 0 :=
  microstep_instant _

/-- A shift never reaches past `t`:  `^` reads only the past and present, never the future. -/
theorem ago_le {P : ℝ} (hP : 0 < P) (t : Time) (k : ℕ) : (ago P t k).val ≤ t.val := by
  have hs : seconds (ago P t k) ≤ seconds t := by
    unfold ago instant
    split
    · show (((⌊seconds t / P⌋ - k : ℤ) : ℝ) * P) ≤ seconds t
      have hf : (⌊seconds t / P⌋ : ℝ) * P ≤ seconds t := by
        have := Int.floor_le (seconds t / P)
        calc (⌊seconds t / P⌋ : ℝ) * P ≤ seconds t / P * P := by
              exact mul_le_mul_of_nonneg_right this hP.le
          _ = seconds t := div_mul_cancel₀ _ hP.ne'
      have hk : (0 : ℝ) ≤ (k : ℝ) * P := mul_nonneg (Nat.cast_nonneg k) hP.le
      push_cast; nlinarith
    · exact seconds_nonneg t
  rw [← toLex_seconds_microstep (ago P t k), ← toLex_seconds_microstep t, microstep_ago]
  exact toLex_le_toLex.mpr (hs.lt_or_eq.imp id (fun h => ⟨h, Nat.zero_le _⟩))

/-- At a dispatch (a multiple of the period, microstep 0), `^0` is now. -/
theorem ago_dispatch {P : ℝ} (hP : 0 < P) {t : Time} (j : ℤ) (hs : seconds t = j * P)
    (hm : microstep t = 0) : ago P t 0 = t := by
  unfold ago
  rw [hs, mul_div_cancel_right₀ _ hP.ne', Int.floor_intCast, Nat.cast_zero, sub_zero, ← hs]
  exact instant_seconds t hm

/-- Aging (2026-11-29):  in the next period, each shift is a period longer.  With the frame of a
complete state's wait (its context unchanged from its entry to its dispatch), this is how a
state assertion read at the state's entry gives `AGED(S)` at the dispatch that leaves it, a period
later:  `S` with each `^(-k)` read as `^(-(k + 1))` (the SFS Proof Assistant's VCgen). -/
theorem ago_rebase {P : ℝ} {t t' : Time} (h : ⌊seconds t' / P⌋ = ⌊seconds t / P⌋ + 1) (k : ℕ) :
    ago P t' (k + 1) = ago P t k := by
  unfold ago; rw [h]; congr 1; push_cast; ring

/-- A period later is the next period. -/
theorem floor_add_period {P : ℝ} (hP : P ≠ 0) (x : ℝ) : ⌊(x + P) / P⌋ = ⌊x / P⌋ + 1 := by
  rw [add_div, div_self hP, Int.floor_add_one]

/-- Aging (2026-11-29), the dispatch of a complete state a period after its entry:  a state
assertion `S`, its shifts read from its entry `e` (`F (ago P e) ve`, `ve` the values of the
features it reads there), is `AGED(S)` at the dispatch `d` -- each shift a period longer -- when
those features are unchanged (`vd = ve`:  nothing in the thread runs while it waits;  inputs,
which arrive while it waits, `S` reads only under a shift).  The SFS Proof Assistant's VCgen
states a dispatch's precondition so:  BLESS's `S^1` at the state's entry, read where it is true. -/
theorem aging {α : Sort _} {P : ℝ} {e d : Time} {F : (ℕ → Time) → α → Prop} {ve vd : α}
    (hp : ⌊seconds d / P⌋ = ⌊seconds e / P⌋ + 1) (hv : vd = ve) (hS : F (ago P e) ve) :
    F (fun k => ago P d (k + 1)) vd := by
  subst hv
  have : (fun k => ago P d (k + 1)) = ago P e := funext (ago_rebase hp)
  rw [this]; exact hS

/-- SFS.mm `df-bl.ts`/`bl.tsi`. -/
theorem dl_ts (φ : TProp) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval φ t0 D n h = interpAt φ ⟨shiftI t0.val (D * n), h⟩ := rfl

/-- SFS.mm `df-bl.tsc`/`bl.tsci`. -/
theorem dl_tsc {α} (A : TVal α) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEvalC A t0 D n h = interpValAt A ⟨shiftI t0.val (D * n), h⟩ := rfl

/-- SFS.mm `bl.ts0`: an unspecified shift is a shift by `0`. -/
theorem dl_ts0 (φ : TProp) (t0 : Time) (D : ℝ) (h : shiftI t0.val (D * (0 : ℤ)) ∈ TIME) :
    shiftEval φ t0 D 0 h ↔ interpAt φ t0 := by
  have heq : (⟨shiftI t0.val (D * (0 : ℤ)), h⟩ : Time) = t0 := Subtype.ext (by simp [shiftI])
  simp only [shiftEval, interpAt, heq]

/-- SFS.mm `bl.tsc0`, value-level counterpart. -/
theorem dl_tsc0 {α} (A : TVal α) (t0 : Time) (D : ℝ) (h : shiftI t0.val (D * (0 : ℤ)) ∈ TIME) :
    shiftEvalC A t0 D 0 h = interpValAt A t0 := by
  have heq : (⟨shiftI t0.val (D * (0 : ℤ)), h⟩ : Time) = t0 := Subtype.ext (by simp [shiftI])
  simp only [shiftEvalC, interpValAt, heq]

/-- SFS.mm `bl.tscomi`: composing two shifts by the same step size adds the
multipliers. -/
theorem dl_tscomi (φ : TProp) (t0 : Time) (D : ℝ) (m n : ℤ)
    (h1 : shiftI t0.val (D * m) ∈ TIME) (h2 : shiftI (shiftI t0.val (D * m)) (D * n) ∈ TIME)
    (h3 : shiftI t0.val (D * ((m + n : ℤ) : ℝ)) ∈ TIME) :
    shiftEval φ ⟨shiftI t0.val (D * m), h1⟩ D n h2 ↔ shiftEval φ t0 D (m + n) h3 := by
  have heq : (⟨shiftI (shiftI t0.val (D * m)) (D * n), h2⟩ : Time) = ⟨shiftI t0.val (D * ((m + n : ℤ) : ℝ)), h3⟩ :=
    Subtype.ext (by simp [shiftI, add_assoc, mul_add])
  simp only [shiftEval, heq]

/-- SFS.mm `bl.tscomci`, value-level counterpart. -/
theorem dl_tscomci {α} (A : TVal α) (t0 : Time) (D : ℝ) (m n : ℤ)
    (h1 : shiftI t0.val (D * m) ∈ TIME) (h2 : shiftI (shiftI t0.val (D * m)) (D * n) ∈ TIME)
    (h3 : shiftI t0.val (D * ((m + n : ℤ) : ℝ)) ∈ TIME) :
    shiftEvalC A ⟨shiftI t0.val (D * m), h1⟩ D n h2 = shiftEvalC A t0 D (m + n) h3 := by
  have heq : (⟨shiftI (shiftI t0.val (D * m)) (D * n), h2⟩ : Time) = ⟨shiftI t0.val (D * ((m + n : ℤ) : ℝ)), h3⟩ :=
    Subtype.ext (by simp [shiftI, add_assoc, mul_add])
  simp only [shiftEvalC, heq]

/-- SFS.mm `bl.tsbii`: `^.`-congruence for predicates, same pointwise-iff convention
as `dl_atbi`. -/
theorem dl_tsbii {φ ψ : TProp} {D : ℝ} {m n : ℤ} (hpq : interp (φ ↔ₜ ψ)) (hmn : m = n)
    {t0 : Time} {h : shiftI t0.val (D * m) ∈ TIME} {h' : shiftI t0.val (D * n) ∈ TIME} :
    shiftEval φ t0 D m h ↔ shiftEval ψ t0 D n h' := by
  subst hmn; exact hpq ⟨shiftI t0.val (D * m), h⟩

/-- SFS.mm `bl.tseqi`: `^.`-congruence for values. -/
theorem dl_tseqi {α} {A B : TVal α} {D : ℝ} {m n : ℤ} (hAB : A = B) (hmn : m = n)
    {t0 : Time} {h : shiftI t0.val (D * m) ∈ TIME} {h' : shiftI t0.val (D * n) ∈ TIME} :
    shiftEvalC A t0 D m h = shiftEvalC B t0 D n h' := by subst hAB; subst hmn; rfl

/-! ### Distribute `^.` over logic -/

/-- SFS.mm `bl.tsan2i`. -/
theorem shiftEval_and (φ ψ : TProp) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (φ ∧ₜ ψ) t0 D n h ↔ shiftEval φ t0 D n h ∧ shiftEval ψ t0 D n h := Iff.rfl
/-- SFS.mm `bl.tsor2i`. -/
theorem shiftEval_or (φ ψ : TProp) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (φ ∨ₜ ψ) t0 D n h ↔ shiftEval φ t0 D n h ∨ shiftEval ψ t0 D n h := Iff.rfl
theorem shiftEval_not (φ : TProp) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (¬ₜφ) t0 D n h ↔ ¬ shiftEval φ t0 D n h := Iff.rfl
theorem shiftEval_imp (φ ψ : TProp) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (φ →ₜ ψ) t0 D n h ↔ (shiftEval φ t0 D n h → shiftEval ψ t0 D n h) := Iff.rfl
theorem shiftEval_iff (φ ψ : TProp) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (φ ↔ₜ ψ) t0 D n h ↔ (shiftEval φ t0 D n h ↔ shiftEval ψ t0 D n h) := Iff.rfl

-- SFS.mm `bl.tsan3i`/`bl.tsan3ri`/`bl.tsan3li`/`bl.tsor3i`/`bl.tsor3ri`/`bl.tsor3li`
-- (3-term/left/right variants) fall out of `shiftEval_and`/`shiftEval_or` applied
-- twice, same as the `@`-over-conjunction 3-term case earlier; `bl.tsani`/`bl.tsori`
-- (wff-list variants) depend on the skipped multiterm-list plumbing, same as
-- `bl.atad3` etc. above.

/-! ### Distribute `^.` over arithmetic -/

/-- SFS.mm `bl.tsad2i`. -/
theorem shiftEvalC_add (A B : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEvalC (A + B) t0 D n h = shiftEvalC A t0 D n h + shiftEvalC B t0 D n h := rfl
/-- SFS.mm `bl.tssubi`. -/
theorem shiftEvalC_sub (A B : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEvalC (A - B) t0 D n h = shiftEvalC A t0 D n h - shiftEvalC B t0 D n h := rfl
/-- SFS.mm `bl.tsmul2i`. -/
theorem shiftEvalC_mul (A B : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEvalC (A * B) t0 D n h = shiftEvalC A t0 D n h * shiftEvalC B t0 D n h := rfl
/-- SFS.mm `bl.tsdivi`. -/
theorem shiftEvalC_div (A B : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEvalC (A / B) t0 D n h = shiftEvalC A t0 D n h / shiftEvalC B t0 D n h := rfl
/-- SFS.mm `bl.tsumi`. -/
theorem shiftEvalC_neg (A : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEvalC (-A) t0 D n h = -shiftEvalC A t0 D n h := rfl

-- SFS.mm `bl.tsad3ri`/`bl.tsad3li`/`bl.tsmul3ri`/`bl.tsmul3li` (3-term variants)
-- fall out of `shiftEvalC_add`/`shiftEvalC_mul` applied twice; `bl.tsadi`/`bl.tsmuli`
-- (list variants) depend on the skipped multiterm-list plumbing, same as above.

/-! ### Distribute `^.` over relations and quantifiers -/

/-- SFS.mm `bl.tsdeqi`. -/
theorem shiftEval_teq (A B : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (teq A B) t0 D n h ↔ shiftEvalC A t0 D n h = shiftEvalC B t0 D n h := Iff.rfl
/-- SFS.mm `bl.tslti`. -/
theorem shiftEval_tlt (A B : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (tlt A B) t0 D n h ↔ shiftEvalC A t0 D n h < shiftEvalC B t0 D n h := Iff.rfl
/-- SFS.mm `bl.tsami`. -/
theorem shiftEval_tle (A B : TVal ℝ) (t0 : Time) (D : ℝ) (n : ℤ) (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (tle A B) t0 D n h ↔ shiftEvalC A t0 D n h ≤ shiftEvalC B t0 D n h := Iff.rfl

/-- SFS.mm `df-bl.tsali`. -/
theorem shiftEval_ralt {D' : Type*} (φ : D' → TProp) (A : Set D') (t0 : Time) (D : ℝ) (n : ℤ)
    (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (fun t => ∀ x ∈ A, φ x t) t0 D n h ↔ ∀ x ∈ A, shiftEval (φ x) t0 D n h := Iff.rfl
/-- SFS.mm `df-bl.tsexi`. -/
theorem shiftEval_rext {D' : Type*} (φ : D' → TProp) (A : Set D') (t0 : Time) (D : ℝ) (n : ℤ)
    (h : shiftI t0.val (D * n) ∈ TIME) :
    shiftEval (fun t => ∃ x ∈ A, φ x t) t0 D n h ↔ ∃ x ∈ A, shiftEval (φ x) t0 D n h := Iff.rfl

-- SFS.mm `df-bl.tssumi`/`df-bl.tsprodi`/`df-bl.tsqq` (`^.` distributing over `sum_`/
-- `prod_`/conditional expressions), and `bl.tsoi` (the `TIME`-membership
-- side-condition helper for converting `^.` into `@`), are out of scope for the
-- same reasons `df-bl.atsum`/`atprod`/`atqq` were: real `Finset.sum`/`if`-`then`-
-- `else` integration, or a technical side lemma about hypotheses rather than
-- independent content.

/-! ## Domain ontology (SFS.mm lines 2726-3150)

Everything below mirrors SFS.mm's own `$c`/`$a` declarations, per the project's
"everything as axioms, first pass" decision -- but honoring SFS.mm's own `df-`
naming discipline: a `df-X` statement in SFS.mm *defines* a new derived symbol `X`
purely in terms of already-introduced primitives and ordinary logic (Metamath uses
`$a` for these only because it lacks an automatic eliminable-definition checker for
this shape, not because they are independently axiomatic), so those become Lean
`def`s with the stated biconditional following as `Iff.rfl`/`rfl`. Genuinely
primitive relations (`PartOf`, `Location`, `InRegion`, `OnSurface`, `birth`,
`death`, ...) and the non-`df`-named constraints *on* them (`df-par`, `df-ptr`,
`df-lfu`, `df-lin`, `df-rdi`, `df-apar`, `df-pec`, `df-rni`, `df-birth`,
`df-death`) remain `axiom`s, since nothing here can derive them.

Opaque carrier types stand in for SFS.mm's Metamath typecodes `part`/`region`/
`point`/`surface`. -/

/-- Carrier for what an occurrence's temporal extent is a set *of*; SFS.mm leaves
this fully generic (its `A` is an unconstrained class). Moved up from its original
position under "Time -- Allen's Intervals" below (still where SFS.mm itself
introduces it, line-number-wise) -- `Mereology`'s own `PartOf` now needs `Occurrence`
to already exist, per the 2026-08-21 `Part`-retirement (see that axiom's own doc
comment); genuine forward-reference, not a reorganization for its own sake.

**Class-based (2026-08-26, at direct request, extending the `Now` recipe to every
axiom with no characterizing law at all)**: unlike `birth`/`death`/`timeof`/`now`,
`Item` (and every other axiom converted alongside it below -- `Region`/`Point`/
`Surface`/`PartOf`/`Location`/`InRegion`/`OnSurface`/`Adjacent`/`featureAccess`/
`featureAccessProp`/`wonce`/`trueItem`/`falseItem`) never asserted a satisfiability
condition to begin with (no biconditional, no guard) -- `axiom Item : Type` just
posited a free constant of that type, with nothing to prove consistent.  (Two of
them have a law since 2026-09-24: `Item` must be nonempty, and `trueItem ≠
falseItem`; see `ItemT`/`BoolItems`.) Converting
these still shrinks `#print axioms`' trust footprint for the same reason `now` did:
each becomes a `Classical.choose` witness of a *trivial* `∃ x : T, True` rather than
an independent axiom, so it's derived from Lean's standard classical axioms (already
present) instead of adding new ones. `Classical.choose` (not a concrete pick like
`ℕ`) is used throughout this batch for the same reason it was for `now`: it keeps
the witness opaque, so nothing downstream can accidentally exploit structure (e.g.
`ℕ`'s successor/order) that an opaque primitive was never meant to have. -/
class ItemT where
  Item : Type
  /-- Added 2026-09-24, so that `BoolItems` can make `trueItem ≠ falseItem` a law:
  over an empty `Item`, `Set Item` has exactly one value, and no two value sets
  differ.  The witness is still opaque; this is its only law. -/
  item_nonempty : Nonempty Item
  /-- Added 2026-11-02, for arithmetic on values (`IntItems`):  the integers are among the
  items -- KerML's `Integer` values are data values, distinct integers distinct values.  Since
  2026-11-03 the reals (`RealItems`), of which the integers are some, as KerML's `Integer`
  specializes `Real`:  an instant held as a feature's value (`Domain::Instant`, a `Real`) is
  one.  Still opaque:  which items they are is not said. -/
  item_reals : ∃ f : ℝ → Item, Function.Injective f

export ItemT (Item item_nonempty item_reals)

theorem item_exists : ∃ T : Type, Nonempty T ∧ ∃ f : ℝ → T, Function.Injective f :=
  ⟨ℝ, ⟨0⟩, id, Function.injective_id⟩

noncomputable instance itemModel : ItemT :=
  ⟨Classical.choose item_exists, (Classical.choose_spec item_exists).1,
    (Classical.choose_spec item_exists).2⟩

/-! ### Ticks:  the instants at which something changes

Restated 2026-12-22.  `finitePartition` was an axiom about every function of time, `TVal α` for
every `α`.  Time itself is one (`fun t => t`), so it made `Time` finite, and `Time` being all of
`[0, now]`, made `now = 0`:  no positive time ever passed.  What it was for is that the system's
own values, its occurrences', change at finitely many instants.  That is now part of what an
`Occurrence` is (`Discrete`), and `finitePartition` is a theorem.  Time is dense, superdense with
its microsteps, and has no granularity:  the ticks are any finitely many of its instants, however
close, and a function of time that is not an occurrence -- a clock, a formula, a timeout -- need
not be constant between them. -/

/-- The ticks:  finitely many instants, in order, from `start` to `now`.  Which they are stays
opaque. -/
class TickModel where
  tickCount : ℕ
  ticks : Fin (tickCount + 1) → Time
  ticks_zero : ticks 0 = ⟨0, TIME_nonempty⟩
  ticks_last : ticks (Fin.last tickCount) = ⟨nowI, dl_nowt⟩
  ticks_mono : ∀ i j : Fin (tickCount + 1), i < j → (ticks i).val ≺ (ticks j).val
export TickModel (tickCount ticks ticks_zero ticks_last ticks_mono)

/-- There are such ticks, whatever `now` is:  `start` and `now`, or `start` alone if they are the
same instant. -/
theorem ticks_exist : Nonempty TickModel := by
  by_cases h : (0 : Instant) = nowI
  · exact ⟨{ tickCount := 0, ticks := fun _ => ⟨0, TIME_nonempty⟩, ticks_zero := rfl
             ticks_last := Subtype.ext h
             ticks_mono := fun i j hij => by have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega }⟩
  · refine ⟨{ tickCount := 1
              ticks := fun i => if i = 0 then ⟨0, TIME_nonempty⟩ else ⟨nowI, dl_nowt⟩
              ticks_zero := by simp
              ticks_last := by simp
              ticks_mono := fun i j hij => ?_ }⟩
    have hij' : i.val < j.val := hij
    have hi : i = 0 := Fin.ext (by have := j.isLt; show i.val = 0; omega)
    have hj : j ≠ 0 := fun e => by rw [e] at hij'; exact absurd hij' (Nat.not_lt_zero _)
    simp only [hi, hj, if_true, if_false]
    exact lt_of_le_of_ne zero_le_nowI h

noncomputable instance tickModel : TickModel := Classical.choice ticks_exist

theorem ticks_mono_le {i j : Fin (tickCount + 1)} (h : i ≤ j) : (ticks i).val ≼ (ticks j).val := by
  rcases h.lt_or_eq with hlt | heq
  · exact (ticks_mono i j hlt).le
  · exact heq ▸ le_refl _


/-- `d` changes only at ticks:  its value is the same at `t1` and `t2` when no tick is in
`(t1, t2]`.  So it changes at finitely many instants, and has its new value at the tick itself. -/
def Discrete {α : Type} (d : TVal α) : Prop :=
  ∀ t1 t2 : Time, t1.val ≼ t2.val →
    (¬ ∃ i : Fin (tickCount + 1), (ticks i).val ∈ Set.Ioc t1.val t2.val) → d t1 = d t2

theorem discrete_const {α : Type} (a : α) : Discrete (fun _ : Time => a) := fun _ _ _ _ => rfl

/-- Whatever is read, at each instant, from discrete values is discrete. -/
theorem Discrete.map {α β : Type} {d : TVal α} (hd : Discrete d) (f : α → β) :
    Discrete (fun t => f (d t)) := fun t1 t2 h hno => congrArg f (hd t1 t2 h hno)
theorem Discrete.map₂ {α β γ : Type} {d : TVal α} {e : TVal β} (hd : Discrete d) (he : Discrete e)
    (f : α → β → γ) : Discrete (fun t => f (d t) (e t)) := fun t1 t2 h hno => by
  simp only [hd t1 t2 h hno, he t1 t2 h hno]

/-- A discrete value's constancy between ticks. -/
theorem ticks_constant {α : Type} {d : TVal α} (hd : Discrete d) {t1 t2 : Time}
    (h : t1.val ≼ t2.val)
    (hno : ¬ ∃ i : Fin (tickCount + 1), (ticks i).val ∈ Set.Ioc t1.val t2.val) :
    interpValAt d t1 = interpValAt d t2 := hd t1 t2 h hno

/-- `t` is one of the finitely many shared ticks. -/
def isTick (t : Time) : Prop := ∃ i : Fin (tickCount + 1), ticks i = t

/-- Every instant `t`'s `d`-value matches the `d`-value at the *largest* shared
tick `≤ t` (`t`'s "bucket anchor") -- `ticks 0 = 0` guarantees the candidate set is
always nonempty, so `Finset.max'` gives a real witness, and `ticks_constant`
(no tick strictly between the anchor and `t`, since the anchor is the *largest*
one `≤ t`) gives the constancy. -/
theorem ticks_bucket {α : Type} {d : TVal α} (hd : Discrete d) (t : Time) :
    ∃ j : Fin (tickCount + 1), (ticks j).val ≼ t.val ∧ d t = d (ticks j) := by
  classical
  set S : Finset (Fin (tickCount + 1)) := Finset.univ.filter (fun i => (ticks i).val ≼ t.val)
    with hSdef
  have hSne : S.Nonempty :=
    ⟨0, by simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, ticks_zero]
           exact t.2.1⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (S.max'_mem hSne)).2, ?_⟩
  symm
  apply ticks_constant hd (Finset.mem_filter.mp (S.max'_mem hSne)).2
  rintro ⟨i, hi1, hi2⟩
  have hiS : i ∈ S := by simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi2
  exact absurd (ticks_mono_le (S.le_max' i hiS)) (not_le.mpr hi1)

/-- SFS.mm's implicit type for `A` in `exists`/`birth`/`death`/Allen's-relations: a
temporal value whose extent, at each instant, is a set of `Item`s (empty = doesn't
exist then). Reuses the real `TVal`/`interpValAt` machinery from the BLESS-logic
section above rather than re-axiomatizing evaluation-at-an-instant. -/
structure Occurrence where
  /-- its value, a set of items, at each instant -/
  valueAt : TVal (Set Item)
  /-- it changes only at ticks -/
  discrete : Discrete valueAt

instance : CoeFun Occurrence (fun _ => Time → Set Item) := ⟨Occurrence.valueAt⟩
instance : Coe Occurrence (TVal (Set Item)) := ⟨Occurrence.valueAt⟩

@[ext] theorem Occurrence.ext' {A B : Occurrence} (h : ∀ t, A t = B t) : A = B := by
  cases A; cases B; congr; exact funext h

/-- The occurrence with the same value at every instant. -/
def Occurrence.const (s : Set Item) : Occurrence := ⟨fun _ => s, discrete_const s⟩

/-- **The finite partition of time**, shared by every occurrence:  finitely many instants, from
`start` to `now`, between which no occurrence's value changes.  An axiom until 2026-12-22. -/
theorem finitePartition :
    ∃ (n : ℕ) (breaks : Fin (n + 1) → Time),
      breaks 0 = ⟨0, TIME_nonempty⟩ ∧ breaks (Fin.last n) = ⟨nowI, dl_nowt⟩ ∧
      (∀ i j : Fin (n + 1), i < j → (breaks i).val ≺ (breaks j).val) ∧
      ∀ (d : Occurrence) (t1 t2 : Time), t1.val ≼ t2.val →
        (¬ ∃ i : Fin (n + 1), (breaks i).val ∈ Set.Ioc t1.val t2.val) → d t1 = d t2 :=
  ⟨tickCount, ticks, ticks_zero, ticks_last, ticks_mono, fun d => d.discrete⟩

/-! ### Mereology (SFS.mm lines 2726-2816) -/

/-- SFS.mm `wpartof`: primitive. **Typed over `Occurrence`, not a separate opaque
`Part` carrier type** -- `Mereology.kerml` itself (the real KerML source, not a
translation choice made independently here) declares `PartOf`'s own `x`/`y` as
`Occurrence`, not a distinct `Part` classifier (2026-08-21 edit, matching this file's
change the same day). The formerly-separate `axiom Part : Type` is retired
entirely -- every definition/theorem below that used to be `Part`-typed (and
`Location`/`lfu`/`lin`/`AtomicRegion`/`apar`/`expansivity` further down, which share
the same variable with `PartOf`/`AtomPart` calls) is `Occurrence`-typed now too, not
just this one axiom, since a stale `Part` anywhere in this cluster would no longer
type-check against the others.

**Class-based (2026-08-26, at direct request, upgrading the earlier bare
`PartOfRel` conversion): `PartOf`/`par`/`ptr`/`pch` bundled together**, unlike the
`Item`-style batch above -- `par`/`ptr`/`pch` are genuine constraints (not derivable
from a bare `PartOf` alone), so eliminating them as `axiom`s (per the axiom survey's
category 3) needs an actual constructed relation satisfying all three at once, not
just a trivial existence witness for `PartOf`'s own type. `pch`'s `PartDisjoint x y`
conjunct is inlined here as `¬ ∃ z, PartOf z x ∧ PartOf z y` (its unfolding) rather
than calling the `PartDisjoint`/`Overlap` `def`s below, since those are defined
*in terms of* this class's own exported `PartOf` and so can't be referenced from
inside the class that produces it -- definitionally identical either way.

`ContainedBy`/`containment`/`uniqueContainer` (2026-08-27, `Mereology.kerml`'s own
new relation, added directly in the KerML source, then ported here and to SFS.mm's
own new `df-containment`/`df-uniquecontainer`) are bundled into this same class too
(2026-09-09, folded in from a formerly-separate `Containment` class) -- the real
KerML package declares `PartOf` and `ContainedBy` as siblings in the single
`Mereology` package (`Mereology::PartOf`, `Mereology::ContainedBy`), not as two
separate concepts, so this Lean class now mirrors that flat structure. `containment`/
`uniqueContainer` refer to `PartOf` by its plain field name (the class's own
telescope, not the exported top-level name), same as `par`/`ptr`/`pch` already do,
so there's no forward-reference problem bundling them here. -/
class Mereology where
  PartOf : Occurrence → Occurrence → Prop
  par : ∀ x, ¬ PartOf x x
  ptr : ∀ {x y z}, PartOf x y → PartOf y z → PartOf x z
  pch : ∀ x y, ((PartOf x y ∨ PartOf y x) ∨ (x = y ∨ ¬ ∃ z, PartOf z x ∧ PartOf z y)) ∧
      ¬ (PartOf x y ∧ PartOf y x)
  ContainedBy : Occurrence → Occurrence → Prop
  /-- Mereology.kerml's own `Containment`: every direct container is also a
  (general) part. -/
  containment : ∀ x y, ContainedBy x y → PartOf x y
  /-- Mereology.kerml's own `UniqueContainer`: each occurrence has at most one
  direct container. -/
  uniqueContainer : ∀ x y z, ContainedBy x y → ContainedBy x z → y = z

export Mereology (PartOf par ptr pch ContainedBy containment uniqueContainer)

/-- The consistency certificate's existence half: the "nothing is ever part of,
or directly contained by, anything" relation pair genuinely satisfies all five
laws at once -- `ptr`/`par` vacuously (their hypotheses are always `False`),
`pch`'s only real content (comparability) holds because an always-`False`
`PartOf` makes `Overlap` always `False` too, so every pair is unconditionally
`PartDisjoint`, satisfying `pch`'s fourth disjunct unconditionally, and
`containment`/`uniqueContainer` hold vacuously the same way `ptr`/`par` do. This
doesn't commit `PartOf`/`ContainedBy` themselves to this trivial relation
(`mereologyModel` below goes through `Classical.choose`, same as `Lifetimes`/
`Now`, so the actual witness stays opaque) -- it only certifies *a* model
exists, which is what turns these five laws from assumed to proven. -/
theorem mereology_exists :
    ∃ PC : (Occurrence → Occurrence → Prop) × (Occurrence → Occurrence → Prop),
      (∀ x, ¬ PC.1 x x) ∧
      (∀ x y z, PC.1 x y → PC.1 y z → PC.1 x z) ∧
      (∀ x y, ((PC.1 x y ∨ PC.1 y x) ∨ (x = y ∨ ¬ ∃ z, PC.1 z x ∧ PC.1 z y)) ∧
        ¬ (PC.1 x y ∧ PC.1 y x)) ∧
      (∀ x y, PC.2 x y → PC.1 x y) ∧
      (∀ x y z, PC.2 x y → PC.2 x z → y = z) := by
  refine ⟨(fun _ _ => False, fun _ _ => False), fun _ h => h, fun _ _ _ h _ => h, fun _ _ => ?_,
    fun _ _ h => h.elim, fun _ _ _ h _ => h.elim⟩
  simp

noncomputable instance mereologyModel : Mereology where
  PartOf := (Classical.choose mereology_exists).1
  par := (Classical.choose_spec mereology_exists).1
  ptr {x y z} := (Classical.choose_spec mereology_exists).2.1 x y z
  pch := (Classical.choose_spec mereology_exists).2.2.1
  ContainedBy := (Classical.choose mereology_exists).2
  containment := (Classical.choose_spec mereology_exists).2.2.2.1
  uniqueContainer := (Classical.choose_spec mereology_exists).2.2.2.2

/-- `Tangibility.kerml`'s own `Physical`/`Virtual` (2026-09-09, new SFS library --
no `SFS.mm` counterpart yet, confirmed absent by grep): every `Occurrence` may be
classified `Physical`, `Virtual`, or neither -- `abstract classifier Virtual :>
Occurrence` and `abstract classifier Physical :> Occurrence disjoint from
Virtual` are both partial subclassifiers of `Occurrence`, not a two-way
partition, so "neither" is simply `¬ Physical x ∧ ¬ Virtual x`, not a third
predicate. `physicalVirtualDisjoint` is `Tangibility.kerml`'s own `disjoint from
Virtual` clause on `Physical`'s declaration. `physicalPartsPhysical`/
`virtualPartsVirtual` are the mereology closure this library is *for* (the
2026-09-08 "Physical and Virtual" presentation's "Mereology" section: "Physical
things can only have physical parts. Virtual things can have only virtual
parts."), stated over `PartOf` (the general, possibly-indirect relation) rather
than `ContainedBy` (direct containment only) so the closure holds for every
part, not just immediate ones -- composes through `ptr`-chained `PartOf` calls
for free, no induction needed. Occurrences that are neither `Physical` nor
`Virtual` get no closure constraint at all here, matching the presentation's
"things that are neither physical, nor virtual, can contain either, or both."
Same class-based, `Classical.choose`-proven treatment as `Mereology` above. -/
class Tangibility where
  Physical : Occurrence → Prop
  Virtual : Occurrence → Prop
  physicalVirtualDisjoint : ∀ x, ¬ (Physical x ∧ Virtual x)
  physicalPartsPhysical : ∀ x y, Physical y → PartOf x y → Physical x
  virtualPartsVirtual : ∀ x y, Virtual y → PartOf x y → Virtual x

export Tangibility (Physical Virtual physicalVirtualDisjoint physicalPartsPhysical
  virtualPartsVirtual)

/-- The consistency certificate's existence half, same trick as
`mereology_exists`: "nothing is ever Physical or Virtual" satisfies all three
laws vacuously. -/
theorem tangibility_exists :
    ∃ PV : (Occurrence → Prop) × (Occurrence → Prop),
      (∀ x, ¬ (PV.1 x ∧ PV.2 x)) ∧
      (∀ x y, PV.1 y → PartOf x y → PV.1 x) ∧
      (∀ x y, PV.2 y → PartOf x y → PV.2 x) :=
  ⟨(fun _ => False, fun _ => False), fun _ h => h.1, fun _ _ h _ => h, fun _ _ h _ => h⟩

noncomputable instance tangibilityModel : Tangibility where
  Physical := (Classical.choose tangibility_exists).1
  Virtual := (Classical.choose tangibility_exists).2
  physicalVirtualDisjoint := (Classical.choose_spec tangibility_exists).1
  physicalPartsPhysical := (Classical.choose_spec tangibility_exists).2.1
  virtualPartsVirtual := (Classical.choose_spec tangibility_exists).2.2

/-- `Tangibility::Holds` (2027-01-02):  `x` has the physical thing `p` at `t`, `x` being the value of `p`'s
feature `holder`:  the part that made it or last accepted it, the buffer it waits in, or the transfer that moves it.
Primitive, like `Mereology`'s `ContainedBy`.  Its law is `Physical::holder[0..1]`:  one thing at most. -/
class HolderFn where
  Holds : Occurrence → Occurrence → Time → Prop
  one_holder : ∀ {x y p : Occurrence} {t : Time}, Holds x p t → Holds y p t → x = y
export HolderFn (Holds one_holder)
/-- Opaque, by the witness that nothing has anything:  a proof can use only the class's law. -/
noncomputable instance holderModel : HolderFn :=
  Classical.choice ⟨⟨fun _ _ _ => False, fun h => h.elim⟩⟩

/-- `Tangibility::Has`:  `x` has `p`, or has a physical thing that has it. -/
inductive Has : Occurrence → Occurrence → Time → Prop
  | holds {x p : Occurrence} {t : Time} : Holds x p t → Has x p t
  | through {x y p : Occurrence} {t : Time} : Physical y → Holds y p t → Has x y t → Has x p t

/-- `Has`, as its `@Assert` says it. -/
theorem has_iff {x p : Occurrence} {t : Time} :
    Has x p t ↔ Holds x p t ∨ ∃ y, Physical y ∧ Holds y p t ∧ Has x y t :=
  ⟨fun h => h.casesOn Or.inl (fun a b c => Or.inr ⟨_, a, b, c⟩),
    fun h => h.elim .holds (fun ⟨_, a, b, c⟩ => .through a b c)⟩

/-- A physical thing is in one place:  if whatever it is in has it, as a buffer does what is put in it, it
is not in two. -/
theorem one_place {p : Occurrence} {t : Time} {In : Occurrence → Prop} (h : ∀ b, In b → Holds b p t)
    {b c : Occurrence} (hb : In b) (hc : In c) : b = c :=
  one_holder (h b hb) (h c hc)

/-- What something not physical has, a buffer or a transfer, nothing else has in any way:  it is out of its
sender's hands until it is accepted. -/
theorem has_of_holds {x b p : Occurrence} {t : Time} (hb : ¬ Physical b) (hold : Holds b p t) (h : Has x p t) :
    x = b := by
  cases h with
  | holds hx => exact one_holder hx hold
  | through hy hyp _ => exact absurd (one_holder hyp hold ▸ hy) hb

/-- SFS.mm `df-pov`. -/
def Overlap (x y : Occurrence) : Prop := ∃ z, PartOf z x ∧ PartOf z y

/-- SFS.mm `df-pun`. -/
def Underlap (x y : Occurrence) : Prop := ∃ z, PartOf x z ∧ PartOf y z

/-- SFS.mm `df-pim`. -/
def ImproperPart (x y : Occurrence) : Prop := PartOf x y ∨ x = y

/-- SFS.mm `df-pdj`. SFS.mm's own text reads `p_x Disjoint p_y <-> -. p_y Overlap
p_y` (self-overlap of `y`, not overlap of `x` and `y`) -- almost certainly a
transcription slip for `-. p_x Overlap p_y`, which is what is used here; flagged,
not corrected in SFS.mm itself. -/
def PartDisjoint (x y : Occurrence) : Prop := ¬ Overlap x y

/-- SFS.mm `df-pch`: despite the `df-` name this doesn't define a new symbol -- it's
purely a constraint (any two parts are comparable, equal, or disjoint, and not
mutually part of each other), not derivable from `df-par`/`df-ptr` alone. Now a real
theorem (see `Mereology`'s own `pch` field far above), restated here in terms of
`PartDisjoint` -- its original, non-inlined shape -- since `PartDisjoint` itself
wasn't in scope yet at the class declaration. -/
theorem pch' (x y : Occurrence) :
    ((PartOf x y ∨ PartOf y x) ∨ (x = y ∨ PartDisjoint x y)) ∧ ¬ (PartOf x y ∧ PartOf y x) :=
  pch x y

/-- SFS.mm `df-pat`. -/
def AtomPart (x : Occurrence) : Prop := ¬ ∃ z, PartOf z x

/-- SFS.mm `df-pwh`. -/
def WholePart (x : Occurrence) : Prop := ∀ z, PartOf z x ∨ x = z

/-- `Occurrences.kerml`'s `suboccurrences`/`immediatePredecessors`/
`immediateSuccessors`: association-derived collections, given as opaque binary
relations (2026-08-26) -- not `Occurrence → Set Occurrence` functions, which would
need an implicit `self`/`this` receiver threaded through the DSL side for no real
benefit, and every other KerML-association-derived primitive here (`PartOf`,
`Adjacent`) is already binary-relation-shaped, not collection-valued. No
characterizing law baked in (same treatment as `Adjacent`) -- each real `@Assert`
below states a genuine constraint on the relation, not a definition of it. -/
class SuboccurrenceRelations where
  IsSuboccurrenceOf : Occurrence → Occurrence → Prop
  IsImmediatePredecessorOf : Occurrence → Occurrence → Prop
  IsImmediateSuccessorOf : Occurrence → Occurrence → Prop
export SuboccurrenceRelations (IsSuboccurrenceOf IsImmediatePredecessorOf IsImmediateSuccessorOf)
noncomputable instance suboccurrenceRelationsModel : SuboccurrenceRelations :=
  ⟨Classical.choose (⟨fun _ _ => False, trivial⟩ : ∃ _ : Occurrence → Occurrence → Prop, True),
    Classical.choose (⟨fun _ _ => False, trivial⟩ : ∃ _ : Occurrence → Occurrence → Prop, True),
    Classical.choose (⟨fun _ _ => False, trivial⟩ : ∃ _ : Occurrence → Occurrence → Prop, True)⟩

/-- `Occurrences.kerml`'s own `class Life specializes Occurrence` (line 964) and the
`expr getLife` that finds it (line 111): a `Life` is a top-level `Occurrence`, the
suboccurrence of no other, and `getLife` walks `superoccurrence` up to it.

Two opaque primitives, no characterizing law baked in -- the same treatment as
`Adjacent` and `SuboccurrenceRelations` above, and for the same reason: `getLife`'s
own `@Assert` (`during(this,result) and not exists p~Occurrence that
ContainedBy(result,p)`) states the constraint, so encoding it here as well would
make the `@Assert` a restatement rather than a claim.

`getLife` is `Occurrence → Occurrence`, not `Occurrence → Life`: `Life` is a
*specialization* of `Occurrence` in the KerML, and modelling it as a Lean subtype
would make `this.getLife = o.getLife` a subtype equation that `DSLEq α α Prop`
cannot see through. `IsLife` carries the distinction instead, which is what the
`@Assert` actually needs. `Assert.lean`'s `elabDslType` maps the DSL type name
`Life` to `Occurrence` to match, exactly as it already does for `Performance` and
`Object`. -/
class Lives where
  IsLife : Occurrence → Prop
  getLife : Occurrence → Occurrence
export Lives (IsLife getLife)
noncomputable instance livesModel : Lives :=
  ⟨Classical.choose (⟨fun _ => False, trivial⟩ : ∃ _ : Occurrence → Prop, True),
    Classical.choose (⟨fun o => o, trivial⟩ : ∃ _ : Occurrence → Occurrence, True)⟩

-- SFS.mm's `povrfl`/`punrfl`/`pimrfl`/`pdjrfl` are unproven placeholders (`$= ?`)
-- there too (see `reference_metamath_sfs_toolchain.md`'s baseline-placeholder list).
-- Three are, in fact, real theorems here, needing no axiom:
theorem povrfl (x y : Occurrence) : Overlap x y ↔ Overlap y x :=
  exists_congr fun _ => and_comm
theorem punrfl (x y : Occurrence) : Underlap x y ↔ Underlap y x :=
  exists_congr fun _ => and_comm
theorem pdjrfl (x y : Occurrence) : PartDisjoint x y ↔ PartDisjoint y x := by
  unfold PartDisjoint; rw [povrfl]
-- `pimrfl` (`ImproperPart x y ↔ ImproperPart y x`, i.e. `PartOf x y ∨ x=y ↔
-- PartOf y x ∨ y=x`) is deliberately *not* translated: given only `df-par`
-- (antireflexive) and `df-ptr` (transitive) for `PartOf`, it is not provable, and
-- for any concrete antisymmetric part-of relation (the ordinary reading of
-- mereological parthood) it is false whenever `x` is a proper part of `y`.
-- Asserting it as an axiom would make the axiom set inconsistent with such a
-- model; SFS.mm itself leaves it as an unproven `$= ?`, never cited elsewhere.

/-! ### Region and Location (SFS.mm lines 2816-2962) -/

/-- Generic (`Region`/`Point` still free) restatements of `RegionOverlap`/
`RegionContainment`/`AtomicRegion` below, needed *before* `RegionModel` exists so
`lin`/`rdi`/`apar`/`expansivity` can be stated as fields of the very class that
produces `Region`/`Point`/`Location`/`InRegion` -- same forward-reference problem
`Mereology`'s `pch` field solved by inlining, here solved by parameterizing instead
(cleaner given how much these three get reused across `rdi`/`apar`/`expansivity`).
Once `RegionModel`'s fields are exported, `RegionOverlap r1 r2` etc. below are
definitionally identical to these applied to the exported `InRegion`/`Location`. -/
private def regionOverlapOf {Region Point : Type} (InRegion : Point → Region → Prop)
    (r1 r2 : Region) : Prop := ∃ p, InRegion p r1 ∧ InRegion p r2

private def regionContainmentOf {Region Point : Type} (InRegion : Point → Region → Prop)
    (r1 r2 : Region) : Prop := ∀ p, InRegion p r2 → InRegion p r1

private def atomicRegionOf {Region Point : Type} (Location : Occurrence → Region)
    (InRegion : Point → Region → Prop) (r0 : Region) : Prop :=
  ∀ (x : Occurrence) (r1 : Region), Location x = r1 ∧ regionContainmentOf InRegion r0 r1 → r0 = r1

/-- **Class-based (2026-08-26, at direct request, upgrading the earlier separate
`RegionT`/`PointT`/`LocationFn`/`InRegionRel` conversions): `Region`/`Point`/
`Location`/`InRegion` bundled together with `lin`/`rdi`/`apar`/`expansivity`**, same
upgrade `Mereology` got over the bare `PartOfRel` conversion -- these four are
genuine constraints tying `Location`/`InRegion` to each other and to `PartOf`, so
eliminating them needs one jointly-constructed model, not independent trivial
witnesses per primitive (which is why the earlier `RegionT`/`PointT` witnesses
carried no relationship between `Region`'s size and `Occurrence`'s -- fine for
`Item`-style axioms with no law, fatal for `lin`, which needs `Location` injective).

**`expansivity`'s conclusion is `RegionContainment r2 r1`, not `r1 r2`** --
`Regions.kerml`'s own real `EXPNS` formula (`Kernel.lean`'s `#check kernel%
@Assert{n="EXPNS";...}` block) concludes `RegionContainment(r2,r1)` (whole's region
contains part's region), but the axiom this replaced had `r1 r2` (part contains
whole) -- a transcription slip discovered while building this model, same kind as
the already-flagged `df-pdj`/`PartDisjoint` one earlier in the file. Fixed here to
match the real source, not silently carried forward.

**`no_interpenetration` folded in too (2026-08-26, at direct request, extending this
same class rather than a fresh one)**: unlike `lin`/`rdi`/`apar`/`expansivity`,
`no_interpenetration` isn't tied to `Location`/`AtomPart` at all -- it's a bare
laminarity statement about `InRegion` and `PartOf` (any two overlapping regions must
be nested), so it needed re-verifying against the *same* witness below (`base_region_laws`'
own proof), not a new one: given a common point `p` of `r1`/`r2`, `pch`'s own
comparable-or-disjoint guarantee (with the "disjoint" branch directly contradicted by
`p` itself) forces `r1`/`r2` into exactly the cases `expansivity`'s own transitivity
argument already handles. -/
class RegionModel where
  Region : Type
  Point : Type
  Location : Occurrence → Region
  InRegion : Point → Region → Prop
  lin : ∀ {x y : Occurrence} {r : Region}, Location x = r → Location y = r → x = y
  rdi : ∀ {r1 r2 : Region}, atomicRegionOf Location InRegion r1 → atomicRegionOf Location InRegion r2 →
      ¬ regionOverlapOf InRegion r1 r2 ∨ r1 = r2
  apar : ∀ {x : Occurrence} {r0 : Region}, Location x = r0 → AtomPart x →
      atomicRegionOf Location InRegion r0
  expansivity : ∀ {x y : Occurrence} {r1 r2 : Region}, Location x = r1 → Location y = r2 →
      PartOf x y → regionContainmentOf InRegion r2 r1
  no_interpenetration : ∀ {r1 r2 : Region}, regionOverlapOf InRegion r1 r2 →
      regionContainmentOf InRegion r1 r2 ∨ regionContainmentOf InRegion r2 r1

export RegionModel (Region Point Location InRegion lin rdi apar expansivity
  no_interpenetration)

/-- The five `RegionModel` laws for a given `Location`/`InRegion`, stated once so the
base witness (`base_region_laws`) and the extended one (`xRegion_laws`) share them. -/
@[reducible] private def regionLawsOf (Region Point : Type) (Location : Occurrence → Region)
    (InRegion : Point → Region → Prop) : Prop :=
  (∀ {x y : Occurrence} {r : Region}, Location x = r → Location y = r → x = y) ∧
  (∀ {r1 r2 : Region}, atomicRegionOf Location InRegion r1 → atomicRegionOf Location InRegion r2 →
      ¬ regionOverlapOf InRegion r1 r2 ∨ r1 = r2) ∧
  (∀ {x : Occurrence} {r0 : Region}, Location x = r0 → AtomPart x →
      atomicRegionOf Location InRegion r0) ∧
  (∀ {x y : Occurrence} {r1 r2 : Region}, Location x = r1 → Location y = r2 →
      PartOf x y → regionContainmentOf InRegion r2 r1) ∧
  (∀ {r1 r2 : Region}, regionOverlapOf InRegion r1 r2 →
      regionContainmentOf InRegion r1 r2 ∨ regionContainmentOf InRegion r2 r1)

/-- The base witness: `Region := Point := Occurrence`,
`Location := id` (trivially injective, giving `lin` for free), and
`InRegion p r := (p = r) ∨ PartOf p r` (a point "is in" a region iff it equals it or
is a `PartOf` it). Under this witness `atomicRegionOf ... r0` turns out to be
*exactly* `AtomPart r0` (nothing is ever `PartOf` `r0`) -- which makes `apar` an
identity, `rdi` follow from atoms-can't-overlap, and `expansivity` follow directly
from `ptr` (transitivity).  Since 2026-09-24 it is not the model itself but its
occurrence part: `xRegion_laws` below extends it with extra points and regions so that
surfaces are non-empty, and lifts these five laws to the extension. -/
private theorem base_region_laws :
    regionLawsOf Occurrence Occurrence id (fun p r => p = r ∨ PartOf p r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y r hx hy
    exact hx.trans hy.symm
  · intro r1 r2 h1 h2
    by_cases heq : r1 = r2
    · exact Or.inr heq
    · refine Or.inl ?_
      have hno1 : ¬ ∃ z, PartOf z r1 := by
        rintro ⟨z, hz⟩
        have hcont : regionContainmentOf (fun p r => p = r ∨ PartOf p r) r1 z := by
          intro q hq
          rcases hq with hq | hq
          · exact hq ▸ Or.inr hz
          · exact Or.inr (ptr hq hz)
        have hz' : z = r1 := (h1 z z (And.intro rfl hcont)).symm
        exact par r1 (hz' ▸ hz)
      have hno2 : ¬ ∃ z, PartOf z r2 := by
        rintro ⟨z, hz⟩
        have hcont : regionContainmentOf (fun p r => p = r ∨ PartOf p r) r2 z := by
          intro q hq
          rcases hq with hq | hq
          · exact hq ▸ Or.inr hz
          · exact Or.inr (ptr hq hz)
        have hz' : z = r2 := (h2 z z (And.intro rfl hcont)).symm
        exact par r2 (hz' ▸ hz)
      rintro ⟨p, hp1, hp2⟩
      rcases hp1 with hp1 | hp1
      · rcases hp2 with hp2 | hp2
        · exact heq (hp1.symm.trans hp2)
        · exact hno2 ⟨r1, hp1 ▸ hp2⟩
      · exact hno1 ⟨p, hp1⟩
  · intro x r0 hloc hatom x' r1' hyp
    have hloc' : x = r0 := hloc
    obtain ⟨hx', hcont⟩ := hyp
    rcases hcont r1' (Or.inl rfl) with h | h
    · exact h.symm
    · exact absurd ⟨r1', hloc'.symm ▸ h⟩ hatom
  · intro x y r1 r2 hx hy hxy p hp
    have hx' : x = r1 := hx
    have hy' : y = r2 := hy
    subst hx'
    subst hy'
    rcases hp with hp | hp
    · subst hp
      exact Or.inr hxy
    · exact Or.inr (ptr hp hxy)
  · intro r1 r2 hover
    have partOf_contains : ∀ {x y : Occurrence}, PartOf x y →
        ∀ p, (p = x ∨ PartOf p x) → (p = y ∨ PartOf p y) := by
      intro x y hxy p hp
      rcases hp with hp | hp
      · subst hp; exact Or.inr hxy
      · exact Or.inr (ptr hp hxy)
    obtain ⟨p, hp1, hp2⟩ := hover
    rcases hp1 with hp1 | hp1
    · rcases hp2 with hp2 | hp2
      · left
        have heq : r1 = r2 := hp1.symm.trans hp2
        subst heq
        exact fun q hq => hq
      · right
        have hpr : PartOf r1 r2 := by subst hp1; exact hp2
        exact partOf_contains hpr
    · rcases hp2 with hp2 | hp2
      · left
        have hpr : PartOf r2 r1 := by subst hp2; exact hp1
        exact partOf_contains hpr
      · rcases (pch r1 r2).1 with (hc | hc) | (heq | hdisj)
        · right; exact partOf_contains hc
        · left; exact partOf_contains hc
        · left; subst heq; exact fun q hq => hq
        · exact absurd ⟨p, hp1, hp2⟩ hdisj

/-- SFS.mm `df-rsurf` (the book's Metaphysics chapter, "Surface and Interior"),
`RegionSurface`'s defining property: a point is on the surface of `r0` iff it is in
`r0` and adjacent to some point not in `r0`.  `Regions::RegionSurface`'s @Assert
states exactly this, and is pinned to it in `Assert.lean`.  (Before 2026-09-24, SFS.mm
`df-rs`'s weaker property: every surface point is in `r0` and outside some region
`r1` -- with a third, malformed conjunct dropped.) -/
private def regionSurfacePropOf {Region Point Surface : Type} (InRegion : Point → Region → Prop)
    (OnSurface : Point → Surface → Prop) (Adjacent : Point → Point → Prop)
    (RegionSurface : Region → Surface) (r0 : Region) : Prop :=
  ∀ p, OnSurface p (RegionSurface r0) ↔ InRegion p r0 ∧ ∃ p2, Adjacent p p2 ∧ ¬ InRegion p2 r0

/-- SFS.mm `df-rint` (the book's Metaphysics chapter), `RegionInterior`'s defining
property: a point is in the interior of `r0` iff it is in `r0` and not on its surface.
`Regions::RegionInterior`'s @Assert states exactly this, and is pinned to it in
`Assert.lean`.  (Before 2026-09-24, SFS.mm `df-ri`'s property with its arguments
reversed: `RegionInterior r0` was a region whose interior held all of `r0`, so `r0`
was contained in its "interior" rather than the reverse.) -/
private def regionInteriorPropOf {Region Point Surface : Type} (InRegion : Point → Region → Prop)
    (OnSurface : Point → Surface → Prop) (RegionSurface : Region → Surface)
    (RegionInterior : Region → Region) (r0 : Region) : Prop :=
  ∀ p, InRegion p (RegionInterior r0) ↔ InRegion p r0 ∧ ¬ OnSurface p (RegionSurface r0)

/-- SFS.mm `df-rfilm` (the book's Metaphysics chapter, "Surface and Interior"), `RegionFilm`'s
defining property: a point is on the film of `r0` iff it is not in `r0` but is
adjacent to a point on `r0`'s surface.  `Regions::RegionFilm`'s @Assert states exactly
this, and is pinned to it in `Assert.lean`. -/
private def regionFilmPropOf {Region Point Surface : Type} (InRegion : Point → Region → Prop)
    (OnSurface : Point → Surface → Prop) (RegionSurface : Region → Surface)
    (Adjacent : Point → Point → Prop) (RegionFilm : Region → Surface) (r0 : Region) : Prop :=
  ∀ p, OnSurface p (RegionFilm r0) ↔
    ¬ InRegion p r0 ∧ ∃ p2, OnSurface p2 (RegionSurface r0) ∧ Adjacent p p2

/-- **Class-based (2026-08-26, at direct request): `Surface`/`OnSurface`/
`RegionSurface`/`RegionInterior` bundled together with `regionSurfaceProp`/
`regionInteriorProp`**, same reasoning as `RegionModel`/`Mereology` above -- these
tie `Surface`/`OnSurface` to `RegionSurface`/`RegionInterior` (and to `Region`/
`InRegion`, already fixed by `RegionModel`), so eliminating them needs one jointly-
constructed model, not the independent trivial witnesses the earlier `SurfaceT`/
`OnSurfaceRel` conversions used (which carried no relationship to `RegionSurface`/
`RegionInterior` at all).

**`Adjacent` joined the class 2026-09-24**, when the three laws became the book's
`df-rsurf`/`df-rint`/`df-rfilm`.  `df-rint` needs `RegionInterior r0` to be a genuine
`Region` holding exactly `r0`'s non-surface points, and whether one exists depends on
which points are adjacent: `Region`/`InRegion` are opaque, and `RegionModel`'s
`no_interpenetration` rules out arbitrary point sets as regions.  With `Adjacent`
chosen separately (it was its own `AdjacentRel` class) no model could be shown to
exist; chosen jointly, one can.

**Parameterized by `[RegionModel]`, and chosen jointly with it (2026-09-24)**, so that
`exists_surface_point` can hold: with `Region`/`InRegion` opaque, nothing says any
region has a point, let alone one adjacent to a point outside it, so no surface over
the separately-chosen region model could be shown non-empty.  `spatial_exists` below
constructs both classes together. -/
class SurfaceModel [RegionModel] where
  /-- `df-adjp`, `Regions.kerml`'s `Adj(p)`: `p1`/`p2` are infinitesimally close
  points.  A primitive relation, added 2026-08-21 at direct request (not an SFS.mm
  translation then; SFS.mm gained `wadj` 2026-09-24).  No further constraint
  (symmetry, irreflexivity, ...) is asserted -- none was requested, and inventing one
  would be exactly the kind of forced semantics this file avoids elsewhere.  Its only
  laws are the three below, which use it. -/
  Adjacent : Point → Point → Prop
  Surface : Type
  OnSurface : Point → Surface → Prop
  RegionSurface : Region → Surface
  RegionInterior : Region → Region
  RegionFilm : Region → Surface
  regionSurfaceProp : ∀ r0 : Region,
      regionSurfacePropOf InRegion OnSurface Adjacent RegionSurface r0
  regionInteriorProp : ∀ r0 : Region,
      regionInteriorPropOf InRegion OnSurface RegionSurface RegionInterior r0
  regionFilmProp : ∀ r0 : Region,
      regionFilmPropOf InRegion OnSurface RegionSurface Adjacent RegionFilm r0
  /-- Some two regions are externally connected (SFS.mm `ax-ecne`): they do not
  overlap, yet a point of `r1`'s film lies in `r2`.  `ExternallyConnected` itself is
  defined later, so it is spelled out here; `exists_externallyConnected` restates it
  once that definition exists.  Added 2026-09-24.  Without it every law above holds
  with nothing adjacent and every surface, film, and `ExternallyConnected` pair
  empty -- which was the only model there was.  It implies that surfaces are not
  all empty (`exists_surface_point`, SFS.mm `surfne`). -/
  exists_externally_connected : ∃ r1 r2 : Region,
    ¬ regionOverlapOf InRegion r1 r2 ∧ ∃ p, OnSurface p (RegionFilm r1) ∧ InRegion p r2

export SurfaceModel (Adjacent Surface OnSurface RegionSurface RegionInterior RegionFilm
  regionSurfaceProp regionInteriorProp regionFilmProp exists_externally_connected)

/-- Surfaces are not all empty: some point lies on some region's surface (SFS.mm
`surfne`).  Derived from `exists_externally_connected`: a point `p` on `r1`'s film is,
by `df-rfilm`, adjacent to a point on `r1`'s surface. -/
theorem exists_surface_point [RegionModel] [SurfaceModel] :
    ∃ (r : Region) (p : Point), OnSurface p (RegionSurface r) := by
  obtain ⟨r1, _, _, p, hp, _⟩ := exists_externally_connected
  obtain ⟨_, p2, hp2, _⟩ := (regionFilmProp r1 p).mp hp
  exact ⟨r1, p2, hp2⟩

/-! #### The extended witness (2026-09-24)

`base_region_laws`' model plus two points `a`/`b` and three regions `A = {a}`,
`B = {b}`, and an empty `E`, with `a`/`b` adjacent to each other and nothing else
adjacent.  Then `A`'s surface is `{a}` (`a ∈ A`, adjacent to `b ∉ A`), `B`'s is `{b}`,
both interiors are `E`, `A`'s film is `{b}` and `B`'s is `{a}` -- so `A`/`B` are
externally connected: they touch without overlapping.  The occurrence regions keep
empty surfaces and are their own interiors.  The extra regions share no point with an
occurrence region, so the five region laws lift from `base_region_laws` unchanged. -/

private inductive XPoint | a | b
private inductive XRegion | A | B | E

private def xIn : Occurrence ⊕ XPoint → Occurrence ⊕ XRegion → Prop
  | .inl p, .inl r => p = r ∨ PartOf p r
  | .inr .a, .inr .A => True
  | .inr .b, .inr .B => True
  | _, _ => False

private theorem xIn_inl {p : Occurrence ⊕ XPoint} {r : Occurrence} (h : xIn p (.inl r)) :
    ∃ q, p = .inl q ∧ (q = r ∨ PartOf q r) := by
  rcases p with q | q
  · exact ⟨q, rfl, h⟩
  · cases q <;> exact h.elim

/-- Overlapping regions are equal unless both are occurrence regions. -/
private theorem xOverlap_cases {r1 r2 : Occurrence ⊕ XRegion} (h : regionOverlapOf xIn r1 r2) :
    r1 = r2 ∨ ∃ a b, r1 = .inl a ∧ r2 = .inl b := by
  obtain ⟨p, h1, h2⟩ := h
  rcases p with q | (_ | _) <;> rcases r1 with r1 | (_ | _ | _) <;>
    rcases r2 with r2 | (_ | _ | _) <;> simp_all [xIn]

private theorem xCont_inl {r1 r2 : Occurrence} :
    regionContainmentOf xIn (.inl r1) (.inl r2) ↔
      regionContainmentOf (fun p r => p = r ∨ PartOf p r) r1 r2 := by
  constructor
  · intro h q hq
    exact h (.inl q) hq
  · intro h p hp
    obtain ⟨q, rfl, hq⟩ := xIn_inl hp
    exact h q hq

private theorem xOverlap_inl {r1 r2 : Occurrence} :
    regionOverlapOf xIn (.inl r1) (.inl r2) ↔
      regionOverlapOf (fun p r => p = r ∨ PartOf p r) r1 r2 := by
  constructor
  · rintro ⟨p, h1, h2⟩
    obtain ⟨q, rfl, hq⟩ := xIn_inl h1
    exact ⟨q, hq, h2⟩
  · rintro ⟨q, h1, h2⟩
    exact ⟨.inl q, h1, h2⟩

private theorem xAtomic_inl {r : Occurrence} :
    atomicRegionOf Sum.inl xIn (.inl r) ↔
      atomicRegionOf id (fun p r => p = r ∨ PartOf p r) r := by
  constructor
  · rintro h x r1 ⟨hx, hc⟩
    have hx' : x = r1 := hx
    subst hx'
    exact Sum.inl.inj (h x (.inl x) ⟨rfl, xCont_inl.mpr hc⟩)
  · rintro h x r1 ⟨hx, hc⟩
    subst hx
    exact congrArg Sum.inl (h x x ⟨rfl, xCont_inl.mp hc⟩)

private theorem xRegion_laws :
    regionLawsOf (Occurrence ⊕ XRegion) (Occurrence ⊕ XPoint) Sum.inl xIn := by
  obtain ⟨_, brdi, bapar, bexp, bnoint⟩ := base_region_laws
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y r hx hy
    exact Sum.inl.inj (hx.trans hy.symm)
  · intro r1 r2 h1 h2
    by_cases ho : regionOverlapOf xIn r1 r2
    · rcases xOverlap_cases ho with h | ⟨a, b, rfl, rfl⟩
      · exact Or.inr h
      · rcases brdi (xAtomic_inl.mp h1) (xAtomic_inl.mp h2) with h | h
        · exact (h (xOverlap_inl.mp ho)).elim
        · exact Or.inr (congrArg Sum.inl h)
    · exact Or.inl ho
  · intro x r0 hloc hatom
    subst hloc
    exact xAtomic_inl.mpr (bapar rfl hatom)
  · intro x y r1 r2 hx hy hxy
    subst hx
    subst hy
    exact xCont_inl.mpr (bexp rfl rfl hxy)
  · intro r1 r2 ho
    rcases xOverlap_cases ho with h | ⟨a, b, rfl, rfl⟩
    · subst h
      exact Or.inl fun p hp => hp
    · rcases bnoint (xOverlap_inl.mp ho) with h | h
      · exact Or.inl (xCont_inl.mpr h)
      · exact Or.inr (xCont_inl.mpr h)

-- A witness value, not an instance.
set_option warn.classDefReducibility false in
private def xRegionModel : RegionModel where
  Region := Occurrence ⊕ XRegion
  Point := Occurrence ⊕ XPoint
  Location := Sum.inl
  InRegion := xIn
  lin := xRegion_laws.1
  rdi := xRegion_laws.2.1
  apar := xRegion_laws.2.2.1
  expansivity := xRegion_laws.2.2.2.1
  no_interpenetration := xRegion_laws.2.2.2.2

private def xAdj (p q : Occurrence ⊕ XPoint) : Prop :=
  (p = .inr .a ∧ q = .inr .b) ∨ (p = .inr .b ∧ q = .inr .a)

private def xSurf (r : Occurrence ⊕ XRegion) : Set (Occurrence ⊕ XPoint) :=
  {p | xIn p r ∧ ∃ q, xAdj p q ∧ ¬ xIn q r}

private def xInterior : Occurrence ⊕ XRegion → Occurrence ⊕ XRegion
  | .inr .A => .inr .E
  | .inr .B => .inr .E
  | r => r

private theorem xInterior_prop (r : Occurrence ⊕ XRegion) (p : Occurrence ⊕ XPoint) :
    xIn p (xInterior r) ↔ xIn p r ∧ p ∉ xSurf r := by
  rcases r with r | R
  · show xIn p (.inl r) ↔ _
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    rintro ⟨_, q, hadj, _⟩
    obtain ⟨q', rfl, _⟩ := xIn_inl h
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · cases R <;> rcases p with q | q <;> (try cases q) <;>
      simp [xInterior, xIn, xSurf, xAdj]

-- A witness value, not an instance.
set_option warn.classDefReducibility false in
private def xSurfaceModel : @SurfaceModel xRegionModel :=
  letI := xRegionModel
  { Adjacent := xAdj
    Surface := Set (Occurrence ⊕ XPoint)
    OnSurface := fun p s => p ∈ s
    RegionSurface := xSurf
    RegionInterior := xInterior
    RegionFilm := fun r => {p | ¬ xIn p r ∧ ∃ q, q ∈ xSurf r ∧ xAdj p q}
    regionSurfaceProp := fun _ _ => Iff.rfl
    regionInteriorProp := xInterior_prop
    regionFilmProp := fun _ _ => Iff.rfl
    exists_externally_connected :=
      ⟨.inr .A, .inr .B,
        by rintro ⟨(_ | (_ | _)), h1, h2⟩ <;> first | exact False.elim h1 | exact False.elim h2,
        .inr .b, ⟨id, .inr .a, ⟨trivial, .inr .b, Or.inl ⟨rfl, rfl⟩, id⟩, Or.inr ⟨rfl, rfl⟩⟩,
        trivial⟩ }

/-- The consistency certificate for `RegionModel` and `SurfaceModel` together: the
extended witness above satisfies every law of both, including
`exists_externally_connected` (by `A` and `B`).  Both instances go through `Classical.choose`/
`Classical.choice`, so the actual values stay opaque -- this only certifies *a*
model exists.  (Before 2026-09-24 the two were certified separately, and the only
surface model had nothing adjacent and every surface empty.) -/
theorem spatial_exists : ∃ R : RegionModel, Nonempty (@SurfaceModel R) :=
  ⟨xRegionModel, ⟨xSurfaceModel⟩⟩

noncomputable instance regionModelInstance : RegionModel := Classical.choose spatial_exists

noncomputable instance surfaceModelInstance : SurfaceModel :=
  Classical.choice (Classical.choose_spec spatial_exists)


/- SFS.mm `wrp`/`won`: `Surface`/`OnSurface` themselves are now produced by
`SurfaceModel` above (bundled with `RegionSurface`/`RegionInterior`/
`regionSurfaceProp`/`regionInteriorProp`, for the same reason `Region`/`Point`/
`Location`/`InRegion` had to be: those four genuinely tie `Surface`/`OnSurface` to
`RegionSurface`/`RegionInterior`, so eliminating them needs one jointly-constructed
model, not independent trivial witnesses per primitive. -/

/- SFS.mm `wloc`/`win`: `Location`/`InRegion` themselves are now produced by
`RegionModel` far above (bundled with `lin`/`rdi`/`apar`/`expansivity`, since those
tie `Location`/`InRegion` together and to `PartOf` and so can't be witnessed
independently). **Function-valued (`Occurrence → Region`), not a relation** --
2026-08-21 change, at direct request: `Regions.kerml`'s own real `Location` is
declared as a function (`o~Occurrence := result~Region | o L result`, a `:=`-body,
KerML's own functional shape for it), and `LFU`/`LIN`/`EXPNS`/`APAR` all call
`Location(x)` as a one-argument function returning a `Region`, not a two-argument
predicate. Deliberately does **not** attempt to wire up the infix `L` notation
those same real formulas' own *definitions* use (`o L result`) -- disregarded at
request, `SFS.lean` still has no `L`, and `Location`'s own `@Assert` formula is
expected to keep failing for that specific reason; see `Assert.lean`'s own note. -/

/- `Adjacent` (`df-adjp`) is declared in `SurfaceModel` below, not here: since
2026-09-24 it is chosen jointly with the surfaces it determines (see that class). -/

/-- SFS.mm `df-lfu`: locational functionality. Was a genuine axiom (a constraint on
a *relation*, not derivable); now a real theorem, since a Lean function is
automatically single-valued -- `Location`'s own new function-valued type already
proves this, `lfu` just restates it in the `Location x = r1 → Location x = r2 →
r1 = r2` shape downstream content still expects. -/
theorem lfu {x : Occurrence} {r1 r2 : Region} (h1 : Location x = r1) (h2 : Location x = r2) :
    r1 = r2 := h1 ▸ h2

/- SFS.mm `df-lin`: injectivity of location. Now a real theorem (see `RegionModel`'s
own `lin` field far above) -- proven, not a genuine independent constraint, once
`Location`/`Region` are jointly constructed rather than each opaque on its own. -/

/-- SFS.mm `df-rov`. -/
def RegionOverlap (r1 r2 : Region) : Prop := ∃ p, InRegion p r1 ∧ InRegion p r2

/-- SFS.mm `df-rco`. -/
def RegionContainment (r1 r2 : Region) : Prop := ∀ p, InRegion p r2 → InRegion p r1

/-- SFS.mm `df-rat`. -/
def AtomicRegion (r0 : Region) : Prop :=
  ∀ (x : Occurrence) (r1 : Region), Location x = r1 ∧ RegionContainment r0 r1 → r0 = r1

/- SFS.mm `df-rdi`: atomic regions are disjoint or equal. Now a real theorem (see
`RegionModel`'s own `rdi` field far above). -/

/- SFS.mm `df-apar`: atomic parts have atomic regions. Now a real theorem (see
`RegionModel`'s own `apar` field far above). -/

/- SFS.mm `df-pec`: expansivity, tying `PartOf` to `RegionContainment` via
`Location`. Now a real theorem (see `RegionModel`'s own `expansivity` field far
above, including the argument-order fix documented there). -/

/- SFS.mm `df-rni`: no interpenetration. Now a real theorem (see `RegionModel`'s own
`no_interpenetration` field far above), folded into that class once it turned out to
follow from the same witness's `pch`/`ptr` reasoning `expansivity` already used. -/

/- SFS.mm `wrs`, function-valued (`Region → Surface`), not a relation -- 2026-08-21
change, at direct request, same reasoning as `Location` above:
`Regions.kerml`'s own real `RegionSurface`/`RegionInterior`/`RegionFilm` are all
declared as one-argument functions (`r~Region := result~Surface | ...`), and every
real formula calling them (`RegionInterior`'s/`RegionFilm`'s own bodies,
`ExternallyConnected`/`FilmConnected`) does so as a one-arg call, not a two-arg
predicate. **Unlike `Location`, this is genuinely new primitive content, not just a
tightened restatement of something already axiomatized**: the old `RegionSurface`
(a `def`, derived purely from `InRegion`/`OnSurface`) never asserted uniqueness --
`SFS.mm`'s then-`df-rs` (now `df-rsurf`) described *a* satisfying surface, not *the* surface. Making
`RegionSurface` a function asserts, for the first time, that every region has
*exactly one* surface -- a real modeling decision, not a mechanical consequence of
anything already stated, done here because it matches `Regions.kerml`'s own
functional declaration and was explicitly requested, not derived. -/

/- `RegionFilm` is a `SurfaceModel` field (2026-09-24), characterized by the book's
`df-rfilm`: the points not in `r0` but adjacent to a point on `r0`'s surface -- the
layer just outside `r0`.  It was a `def`, `RegionSurface (RegionInterior r0)`, after
SFS.mm's former `df-rf` (the surface of a region whose interior is `r0`), which SFS.mm
has since relabeled `df-rfilm` and restated to match the book.  `RegionInterior` then
ran backwards -- `RegionInterior r0` was a region *enclosing* `r0` (see
`regionInteriorPropOf`) -- so that film did lie outside `r0`, but it was
characterized structurally rather than by adjacency, and disagreed with
`Regions::RegionFilm`'s @Assert, which states `df-rfilm`.  (A note here from
2026-09-24 said the old film lay *inside* `r0`; that read `RegionInterior` the book's
way, not the way it was then defined.)  Nothing about the film needs
`RegionInterior`, so the film no longer goes through it.  `regionFilmProp` is the @Assert, verbatim up to `DSLAnd`,
and `Assert.lean` checks that. -/

/-- SFS.mm `df-rec` (the book's Metaphysics chapter, "Region Connection"): RCC's
externally-connected relation -- `r1` and `r2` do not overlap, yet some point of
`r1`'s film lies in `r2`.  `regionFilmProp` keeps every film point *outside* `r1`
(a film point is never `InRegion` `r1`), so the film is the layer just beyond
`r1`'s surface, and a disjoint `r2` can reach into it: the two conjuncts are
jointly satisfiable, and the relation is not vacuous.

Changed 2026-09-24 from SFS.mm's former `df-exc`, a shared-surface-point reading,
`∃ p, OnSurface p (RegionSurface r1) ∧ OnSurface p (RegionSurface r2)`, which SFS.mm
has since relabeled `df-rec` and restated to match the book.  That reading has
no non-overlap conjunct, so it holds of two regions that overlap substantially
elsewhere while sharing one surface point -- not "touch, but don't overlap", as the
book's prose defines EC.  `Regions::ExternallyConnected`'s @Assert already stated
`df-rec` (fixed 2026-07-17) and is now pinned to this definition with `rfl`
(`Assert.lean`). -/
def ExternallyConnected (r1 r2 : Region) : Prop :=
  ¬ RegionOverlap r1 r2 ∧ ∃ p : Point, OnSurface p (RegionFilm r1) ∧ InRegion p r2

/-- SFS.mm `ax-ecne`: some two regions are externally connected --
`SurfaceModel.exists_externally_connected`, restated with this definition. -/
theorem exists_externallyConnected : ∃ r1 r2 : Region, ExternallyConnected r1 r2 :=
  exists_externally_connected

/-- SFS.mm `df-flmc`. Same simplification as `ExternallyConnected`, via `RegionFilm`
instead of `RegionSurface`. -/
def FilmConnected (r1 r2 : Region) : Prop :=
  ∃ p : Point, OnSurface p (RegionFilm r1) ∧ OnSurface p (RegionFilm r2)

/-! ### Time -- Allen's Intervals (SFS.mm lines 2962-3117) -/

/-- SFS.mm `df-exists`. A genuine `def`, not an axiom: already fully determined by
`interpValAt`. -/
def existsAt (A : Occurrence) (t0 : Time) : Prop := interpValAt A t0 ≠ ∅

/-! `birth`/`death`, class-based (2026-08-26), porting `Repaired.lean`'s own recipe
(guard the characterizing law with its presupposition, keep the function total --
or here `Option`-valued -- with an unconstrained/undefined value when the
presupposition fails, then *prove* a model exists) from toy `ℕ` to the real
`Instant`/`Time`/`TIME`. The port is not mechanical: `ℕ` is well-ordered for free
(`Nat.strongRecOn`), so *any* nonempty subset has a least element with no extra
assumption. An arbitrary subset of the dense continuum `Time` need not (e.g.
`{t | t.val < 0.5}` has an infimum but no attained minimum), so `birth`'s guard
originally needed a further, separately-axiomatized structural fact
(`hasFirstInstant`, asserting -- falsely, in general, for a dense order -- that
*every* satisfiable `Time → Prop` predicate has an attained least witness) that the
`ℕ` case got for free from well-ordering. That axiom is retired (2026-08-26):  `birth`'s
guard goes through the theorem `hasFirstTick`, which needs only that an occurrence changes
at ticks (`Occurrence.discrete`, 2026-12-22; between the two dates, the axiom
`finitePartition` said so of every function of time). `timeof`'s formula need not change only
at ticks, nor have a first instant (`seconds(t) > 3` has none), so its guard is that it has
one. `death`, by contrast, needs no such extra fact at all:
its guard is "self-certifying" (`death_exists`'s proof gets a witness handed to it
directly whenever the presupposition holds, and `none` is always available when it
doesn't), the same reasoning that already justified `endShot`'s `Option` redesign
in the first place. -/

class Lifetimes where
  /-- Primitive (no construction of "the first instant `A` exists" is given, only
  the guarded characterizing property `birthIff` below). Returns `Time`, not bare
  `Instant`: an occurrence's birth is itself one of the instants under discussion. -/
  birth : Occurrence → Time
  /-- `Occurrences.kerml`'s own `endShot: Instant[0..1]` (`//SFS`-marked: "The
  Occurrence may not have ended at time now"), unlike `startShot: Instant[1]`,
  which stays mandatory -- `birth` stays total, `death` doesn't. -/
  death : Occurrence → Option Time
  /-- SFS.mm `df-birth`, guarded on `A` existing somewhere (`Repaired.lean`'s own
  pattern): unconditional would force even a never-existing `A` to have *some*
  birth instant. SFS.mm's own text quantifies `A. t_1 e. (0[,)t_0) -. exists(A,t_0)`
  -- reusing the outer `t_0` inside the body instead of the bound `t_1` -- almost
  certainly a transcription slip; read here with `t_1`, matching `deathIff`'s own
  (correct) shape below. -/
  birthIff : ∀ {A : Occurrence} {t0 : Time}, (∃ s, existsAt A s) →
    (birth A = t0 ↔ existsAt A t0 ∧ ∀ t1 : Time, t1.val ∈ Set.Ico (0 : Instant) t0.val → ¬ existsAt A t1)
  /-- SFS.mm `df-death`, restated for `death`'s `Option` codomain: only
  characterizes `death A = some t0`, says nothing about when `death A = none`
  (ongoing) occurs -- `none` isn't itself characterized as "occurs exactly when no
  such `t0` exists"; it's simply the case this law doesn't constrain, which is what
  avoids the old total-`death`'s inconsistency (nothing forces `death A` to be
  `some` for an occurrence that never exists). Needs no extra guard, unlike
  `birthIff`: the `Option` codomain already *is* the guard. -/
  deathIff : ∀ {A : Occurrence} {t0 : Time},
    death A = some t0 ↔ existsAt A t0 ∧ ∀ t1 : Time, t1.val ∈ Set.Ioc t0.val nowI → ¬ existsAt A t1
  /-- SFS.mm `df-bl.timeof`: primitive, "the first instant `φ` holds" -- nearly
  `birth`'s own shape (`existsAt A` replaced by `interpAt φ`), bundled into this
  same class since it needs the same guard-and-prove treatment. -/
  timeof : TProp → Time
  /-- SFS.mm `df-bl.timeof`'s characterizing property, guarded on `φ` having a first instant
  (2026-12-22) -- a formula over dense time may hold and have none.  A discrete one that holds
  somewhere has one (`hasFirstTick`). -/
  timeofIff : ∀ {φ : TProp} {t1 : Time}, (∃ s, IsLeast {t : Time | interpAt φ t} s) →
    (timeof φ = t1 ↔ interpAt φ t1 ∧ ∀ t : Time, t.val ∈ Set.Ico (0 : Instant) t1.val → ¬ interpAt φ t)

export Lifetimes (birth death birthIff deathIff timeof timeofIff)

/-! ### Discrete values over dense time -/

/-- A discrete value takes finitely many values. -/
theorem Discrete.finite_range {α : Type} {d : TVal α} (hd : Discrete d) : (Set.range d).Finite :=
  (Set.finite_range (fun i => d (ticks i))).subset (by
    rintro _ ⟨t, rfl⟩; obtain ⟨j, -, hj⟩ := ticks_bucket hd t; exact ⟨j, hj.symm⟩)

/-- `B`, with `w`, holds from a first instant on, at any real time it holds arbitrarily soon after:
if `B` holds at real times arbitrarily soon after `s`, it holds at `s`, with the `w` it has from
then on for a while. -/
def FromRight (B : Time → Prop) (w : Time → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → (∀ ε > 0, ∃ x, s < seconds x ∧ seconds x < s + ε ∧ B x) →
    ∃ x, seconds x = s ∧ B x ∧
      ∃ ε > 0, ∀ y, s < seconds y → seconds y < s + ε → w y = w x

/-- Finitely many seconds:  nothing holds arbitrarily soon after. -/
theorem fromRight_of_finite {B : Time → Prop} (w : Time → ℝ) (h : (seconds '' {x | B x}).Finite) :
    FromRight B w := by
  intro s _ hs
  exfalso
  have hF : ((seconds '' {x | B x}) ∩ Set.Ioi s).Finite := h.inter_of_left _
  obtain ⟨x0, h0, -, hB0⟩ := hs 1 one_pos
  obtain ⟨m, ⟨-, hm⟩, hmin⟩ := hF.exists_minimalFor id _ ⟨_, ⟨x0, hB0, rfl⟩, h0⟩
  obtain ⟨x, h1, h2, hB⟩ := hs (m - s) (sub_pos.mpr hm)
  have h3 : seconds x < m := by linarith
  exact absurd (hmin ⟨⟨x, hB, rfl⟩, h1⟩ h3.le) (not_le.mpr h3)

theorem fromRight_of_discrete {B : Time → Prop} {w : Time → ℝ} (hB : Discrete B)
    (hw : Discrete w) : FromRight B w := by
  classical
  intro s hs0 hs
  -- some tick's interval has instants of `B` arbitrarily soon after `s`
  have hP : ∀ x : Time, ∃ j : Fin (tickCount + 1), (ticks j).val ≼ x.val ∧
      (∀ i, (ticks i).val ≼ x.val → (ticks i).val ≼ (ticks j).val) := by
    intro x
    let F : Finset (Fin (tickCount + 1)) := Finset.univ.filter fun i => (ticks i).val ≼ x.val
    have hF : F.Nonempty := ⟨0, by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, ticks_zero]; exact x.2.1⟩
    refine ⟨F.max' hF, (Finset.mem_filter.mp (F.max'_mem hF)).2, fun i hi => ?_⟩
    exact ticks_mono_le (F.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  choose j hj1 hj2 using hP
  -- `(s, K)` for the microstep `K` past every tick at `s`
  obtain ⟨x1, hx1, -, hBx1⟩ := hs 1 one_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ i : Fin (tickCount + 1), microstep (ticks i) ≤ K :=
    ⟨Finset.univ.sup fun i => microstep (ticks i), fun i =>
      Finset.le_sup (f := fun i => microstep (ticks i)) (Finset.mem_univ i)⟩
  have hlt : ∀ x : Time, s < seconds x → toLex (s, K) < x.val := fun x hx =>
    Prod.Lex.lt_iff.mpr (Or.inl hx)
  let z : Time := ⟨toLex (s, K), ⟨toLex_le_toLex.mpr (hs0.lt_or_eq.imp id fun h => ⟨h, Nat.zero_le _⟩),
    (hlt x1 hx1).le.trans x1.2.2⟩⟩
  -- no tick soon after `s`
  obtain ⟨δ, hδ, hnt⟩ : ∃ δ > 0, ∀ i : Fin (tickCount + 1), ¬ (s < seconds (ticks i) ∧
      seconds (ticks i) < s + δ) := by
    let F : Finset (Fin (tickCount + 1)) := Finset.univ.filter fun i => s < seconds (ticks i)
    by_cases hF : F.Nonempty
    · obtain ⟨m, hm, hmin⟩ := F.exists_min_image (fun i => seconds (ticks i)) hF
      refine ⟨seconds (ticks m) - s, sub_pos.mpr (Finset.mem_filter.mp hm).2, fun i hi => ?_⟩
      have := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩)
      linarith [hi.2]
    · exact ⟨1, one_pos, fun i hi => hF ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩⟩
  have hc : ∀ y : Time, s < seconds y → seconds y < s + δ →
      ¬ ∃ i : Fin (tickCount + 1), (ticks i).val ∈ Set.Ioc z.val y.val := by
    rintro y - hy2 ⟨i, hi1, hi2⟩
    have h2 : seconds (ticks i) ≤ seconds y := seconds_le_of_le hi2
    refine hnt i ⟨?_, by linarith⟩
    rcases Prod.Lex.lt_iff.mp (show toLex (s, K) < toLex (seconds (ticks i), microstep (ticks i)) from hi1) with h | h
    · exact h
    · exact absurd h.2 (not_lt.mpr (hK i))
  refine ⟨z, rfl, ?_, ?_⟩
  · obtain ⟨y, h1, h2, h3⟩ := hs δ hδ
    exact (hB z y (hlt y h1).le (hc y h1 h2)).symm ▸ h3
  · exact ⟨δ, hδ, fun y h1 h2 => (hw z y (hlt y h1).le (hc y h1 h2)).symm⟩

/-! ### A recursion on an earlier window, over dense time -/

section WindowRec
variable (B : Time → Prop) (w : Time → ℝ)

/-- `R` solves the recursion at the instants before `s` seconds:  `R x` when `B x` and `R` held at
no instant in the `w x` seconds before `x`. -/
def SolvesBefore (s : ℝ) (R : Time → Prop) : Prop :=
  ∀ x, seconds x < s →
    (R x ↔ (B x ∧ ¬ ∃ t : Time, seconds x - w x < seconds t ∧ seconds t < seconds x ∧ R t))

/-- `x` is a candidate from `s` on:  `B x`, and `R` held at no instant before `s` in its window. -/
def Candidate (s : ℝ) (R : Time → Prop) (x : Time) : Prop :=
  B x ∧ ¬ ∃ t : Time, seconds x - w x < seconds t ∧ seconds t < s ∧ R t

/-- `R` before `s`, and from there, for `δ`:  the first candidates, and those with no window. -/
def extend (δ s : ℝ) (R : Time → Prop) (x : Time) : Prop :=
  (seconds x < s ∧ R x) ∨ (s ≤ seconds x ∧ Candidate B w s R x ∧
    (w x ≤ 0 ∨ ∀ y, s ≤ seconds y → seconds y < s + δ → Candidate B w s R y → seconds x ≤ seconds y))

variable {B w} {δ s : ℝ}

/-- The candidates in `[s, s + δ)` have a first real time. -/
theorem candidate_first (hB : FromRight B w) (hs0 : 0 ≤ s) (R : Time → Prop) {x : Time}
    (h1 : s ≤ seconds x) (h2 : seconds x < s + δ) (h3 : Candidate B w s R x) :
    ∃ c, s ≤ seconds c ∧ seconds c < s + δ ∧ Candidate B w s R c ∧
      ∀ y, s ≤ seconds y → seconds y < s + δ → Candidate B w s R y → seconds c ≤ seconds y := by
  let N : Set Time := {x | s ≤ seconds x ∧ seconds x < s + δ ∧ Candidate B w s R x}
  have hN : N.Nonempty := ⟨x, h1, h2, h3⟩
  have hbdd : BddBelow (seconds '' N) := ⟨s, by rintro _ ⟨y, hy, rfl⟩; exact hy.1⟩
  obtain ⟨I, hI⟩ : ∃ I, I = sInf (seconds '' N) := ⟨_, rfl⟩
  have hsI : s ≤ I := hI ▸ le_csInf (hN.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hy.1)
  have hIle : ∀ y ∈ N, I ≤ seconds y := fun y hy => hI ▸ csInf_le hbdd ⟨y, hy, rfl⟩
  by_cases hat : ∃ c ∈ N, seconds c = I
  · obtain ⟨c, hc, hcI⟩ := hat
    exact ⟨c, hc.1, hc.2.1, hc.2.2, fun y a b d => hcI ▸ hIle y ⟨a, b, d⟩⟩
  · exfalso
    have hnear : ∀ ε > 0, ∃ y ∈ N, I < seconds y ∧ seconds y < I + ε := by
      intro ε hε
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hN.image seconds)
        (show sInf (seconds '' N) < I + ε by rw [← hI]; linarith)
      exact ⟨y, hy, lt_of_le_of_ne (hIle y hy) fun e => hat ⟨y, hy, e.symm⟩, hlt⟩
    obtain ⟨z, hz, hBz, ε, hε, hwz⟩ := hB I (hs0.trans hsI) fun ε hε => by
      obtain ⟨y, hy, a, b⟩ := hnear ε hε
      exact ⟨y, a, b, hy.2.2.1⟩
    refine hat ⟨z, ⟨hz ▸ hsI, ?_, hBz, ?_⟩, hz⟩
    · obtain ⟨y, hy, a, -⟩ := hnear 1 one_pos
      rw [hz]; exact a.trans hy.2.1
    · rintro ⟨t, ht1, ht2, hRt⟩
      rw [hz] at ht1
      obtain ⟨y, hy, a, b⟩ := hnear (min ε (seconds t - (I - w z))) (lt_min hε (by linarith))
      have b1 : seconds y < I + ε := b.trans_le (by linarith [min_le_left ε (seconds t - (I - w z))])
      have b2 := min_le_right ε (seconds t - (I - w z))
      exact hy.2.2.2 ⟨t, by rw [hwz y a b1]; linarith, ht2, hRt⟩

theorem extend_solves (hB : FromRight B w) (hδw : ∀ x, 0 < w x → δ ≤ w x) (hs0 : 0 ≤ s)
    {R : Time → Prop} (hR : SolvesBefore B w s R) :
    SolvesBefore B w (s + δ) (extend B w δ s R) := by
  intro x hx
  have hlow : ∀ t, seconds t < s → (extend B w δ s R t ↔ R t) := fun t ht =>
    ⟨fun h => h.elim And.right fun h => absurd ht (not_lt.mpr h.1), fun h => Or.inl ⟨ht, h⟩⟩
  rcases lt_or_ge (seconds x) s with hxs | hxs
  · rw [hlow x hxs, hR x hxs]
    refine and_congr_right fun _ => not_congr (exists_congr fun t => and_congr_right fun _ =>
      and_congr_right fun ht => (hlow t (ht.trans hxs)).symm)
  rcases le_or_gt (w x) 0 with hw0 | hw0
  · have hno : ∀ t : Time, seconds x - w x < seconds t → ¬ seconds t < seconds x := fun t a b => by
      linarith
    constructor
    · rintro (h | h)
      · exact absurd h.1 (not_lt.mpr hxs)
      · exact ⟨h.2.1.1, fun ⟨t, a, b, _⟩ => hno t a b⟩
    · exact fun h => Or.inr ⟨hxs, ⟨h.1, fun ⟨t, a, b, _⟩ => hno t a (b.trans_le hxs)⟩, Or.inl hw0⟩
  · have hwδ := hδw x hw0
    constructor
    · rintro (h | ⟨-, hC, hm⟩)
      · exact absurd h.1 (not_lt.mpr hxs)
      · have hm := hm.resolve_left (not_le.mpr hw0)
        refine ⟨hC.1, ?_⟩
        rintro ⟨t, a, b, ht⟩
        rcases ht with ht | ht
        · exact hC.2 ⟨t, a, ht.1, ht.2⟩
        · exact absurd (hm t ht.1 (b.trans hx) ht.2.1) (not_le.mpr b)
    · rintro ⟨hBx, hno⟩
      have hC : Candidate B w s R x :=
        ⟨hBx, fun ⟨t, a, b, ht⟩ => hno ⟨t, a, b.trans_le hxs, Or.inl ⟨b, ht⟩⟩⟩
      obtain ⟨c, c1, c2, c3, c4⟩ := candidate_first hB hs0 R hxs hx hC
      refine Or.inr ⟨hxs, hC, Or.inr fun y a b d => ?_⟩
      refine le_trans ?_ (c4 y a b d)
      by_contra hlt
      exact hno ⟨c, by linarith, not_le.mp hlt, Or.inr ⟨c1, c3, Or.inr c4⟩⟩

theorem solves_eq_extend (hB : FromRight B w) (hδw : ∀ x, 0 < w x → δ ≤ w x) (hs0 : 0 ≤ s)
    {R : Time → Prop} (hR : SolvesBefore B w (s + δ) R) {x : Time} (hx : seconds x < s + δ) :
    R x ↔ extend B w δ s R x := by
  rcases lt_or_ge (seconds x) s with hxs | hxs
  · exact ⟨fun h => Or.inl ⟨hxs, h⟩, fun h => h.elim And.right fun h => absurd hxs (not_lt.mpr h.1)⟩
  have hcand : ∀ y, s ≤ seconds y → seconds y < s + δ → R y → Candidate B w s R y := by
    intro y a b hy
    obtain ⟨h1, h2⟩ := (hR y b).mp hy
    exact ⟨h1, fun ⟨t, c, d, e⟩ => h2 ⟨t, c, d.trans_le a, e⟩⟩
  -- a candidate not after another is in `R`
  have hin : ∀ y, s ≤ seconds y → seconds y < s + δ → Candidate B w s R y →
      (∀ z, s ≤ seconds z → seconds z < s + δ → Candidate B w s R z → seconds y ≤ seconds z) →
        R y := by
    intro y a b hC hm
    refine (hR y b).mpr ⟨hC.1, ?_⟩
    rintro ⟨t, c, d, e⟩
    rcases lt_or_ge (seconds t) s with ht | ht
    · exact hC.2 ⟨t, c, ht, e⟩
    · exact absurd (hm t ht (d.trans b) (hcand t ht (d.trans b) e)) (not_le.mpr d)
  constructor
  · intro h
    have hC := hcand x hxs hx h
    refine Or.inr ⟨hxs, hC, ?_⟩
    rcases le_or_gt (w x) 0 with hw0 | hw0
    · exact Or.inl hw0
    refine Or.inr fun y a b d => ?_
    obtain ⟨c, c1, c2, c3, c4⟩ := candidate_first hB hs0 R hxs hx hC
    refine le_trans ?_ (c4 y a b d)
    by_contra hlt
    have hwδ := hδw x hw0
    exact ((hR x hx).mp h).2 ⟨c, by linarith, not_le.mp hlt, hin c c1 c2 c3 c4⟩
  · rintro (h | ⟨-, hC, hm | hm⟩)
    · exact absurd h.1 (not_lt.mpr hxs)
    · exact (hR x hx).mpr ⟨hC.1, fun ⟨t, a, b, _⟩ => by linarith⟩
    · exact hin x hxs hx hC hm

/-- **A recursion on an earlier window has exactly one solution**, over dense time:  `R x` when
`B x` and `R` held at no instant in the `w x` seconds before `x`.  The windows' lengths are
finitely many (`w` is a feature's value, or constant), and `B` holds from a first instant
(`FromRight`:  so a discrete `B`, or a port's events).  Without the second there may be none:  were
`B` true at exactly the instants after `s`, no first one could be accepted, nor could none. -/
theorem existsUnique_window_rec (hw : (Set.range w).Finite) (hB : FromRight B w) :
    ∃! R : Time → Prop, ∀ x, R x ↔
      (B x ∧ ¬ ∃ t : Time, seconds x - w x < seconds t ∧ seconds t < seconds x ∧ R t) := by
  obtain ⟨δ, hδ, hδw⟩ : ∃ δ > 0, ∀ x, 0 < w x → δ ≤ w x := by
    by_cases hF : (Set.range w ∩ Set.Ioi 0).Nonempty
    · obtain ⟨m, ⟨-, hm⟩, hmin⟩ := (hw.inter_of_left _).exists_minimalFor id _ hF
      refine ⟨m, hm, fun x hx => ?_⟩
      by_contra hlt
      exact hlt (hmin ⟨⟨x, rfl⟩, hx⟩ (not_le.mp hlt).le)
    · exact ⟨1, one_pos, fun x hx => absurd ⟨_, ⟨x, rfl⟩, hx⟩ hF⟩
  have main : ∀ n : ℕ, (∃ R, SolvesBefore B w (n * δ) R) ∧
      ∀ R R', SolvesBefore B w (n * δ) R → SolvesBefore B w (n * δ) R' →
        ∀ x, seconds x < n * δ → (R x ↔ R' x) := by
    intro n
    induction n with
    | zero =>
      have h0 : ∀ x : Time, ¬ seconds x < ((0 : ℕ) : ℝ) * δ := fun x h => by
        rw [Nat.cast_zero, zero_mul] at h; exact absurd h (not_lt.mpr (seconds_nonneg x))
      exact ⟨⟨fun _ => False, fun x hx => absurd hx (h0 x)⟩, fun _ _ _ _ x hx => absurd hx (h0 x)⟩
    | succ n ih =>
      have hs0 : 0 ≤ (n : ℝ) * δ := by positivity
      have he : ((n + 1 : ℕ) : ℝ) * δ = n * δ + δ := by push_cast; ring
      rw [he]
      obtain ⟨⟨R, hR⟩, huniq⟩ := ih
      refine ⟨⟨_, extend_solves hB hδw hs0 hR⟩, fun R1 R2 h1 h2 x hx => ?_⟩
      have hlow : ∀ y, seconds y < n * δ → (R1 y ↔ R2 y) := huniq R1 R2
        (fun y hy => h1 y (by linarith)) (fun y hy => h2 y (by linarith))
      have hC : ∀ y, Candidate B w (n * δ) R1 y ↔ Candidate B w (n * δ) R2 y := fun y =>
        and_congr_right fun _ => not_congr (exists_congr fun t => and_congr_right fun _ =>
          and_congr_right fun ht => hlow t ht)
      rw [solves_eq_extend hB hδw hs0 h1 hx, solves_eq_extend hB hδw hs0 h2 hx]
      unfold extend
      simp only [hC]
      exact or_congr_left (and_congr_right fun h => hlow x h)
  obtain ⟨n, hn⟩ := exists_nat_gt (now / δ)
  have hall : ∀ x : Time, seconds x < n * δ := fun x =>
    (seconds_le_now x).trans_lt ((div_lt_iff₀ hδ).mp hn)
  obtain ⟨⟨R, hR⟩, huniq⟩ := main n
  exact ⟨R, fun x => hR x (hall x), fun R' hR' => funext fun x => propext
    (huniq R' R (fun y _ => hR' y) hR x (hall x))⟩

end WindowRec

/-- Any predicate of a discrete value that's satisfiable somewhere has a *first*
instant where it holds, and that instant is always one of the finitely many
shared ticks -- unlike the retired `hasFirstInstant`, this is a real theorem, not
an axiom: `Time`'s dense order gives no well-ordering on its own, but
`Discrete d` means `P (d ·)` can only ever change value at a tick
(`ticks_bucket`), so a finite search over `Fin (tickCount + 1)` (`Finset.min'`)
suffices. Stated generically (not fixed to `existsAt A`):  `birth` below takes
`d := A`, `P := (· ≠ ∅)`. -/
theorem hasFirstTick {α : Type} {d : TVal α} (hd : Discrete d) (P : α → Prop)
    (h : ∃ s : Time, P (d s)) :
    ∃ τ, IsLeast {t : Time | P (d t)} τ := by
  classical
  have htick : ∃ i : Fin (tickCount + 1), P (d (ticks i)) := by
    obtain ⟨s, hs⟩ := h
    obtain ⟨j, _, hj⟩ := ticks_bucket hd s
    exact ⟨j, hj ▸ hs⟩
  set T : Finset (Fin (tickCount + 1)) := Finset.univ.filter (fun i => P (d (ticks i)))
    with hTdef
  have hTne : T.Nonempty := by
    obtain ⟨i, hi⟩ := htick
    exact ⟨i, by simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
  set i0 := T.min' hTne with hi0def
  have hi0P : P (d (ticks i0)) := (Finset.mem_filter.mp (T.min'_mem hTne)).2
  refine ⟨ticks i0, hi0P, ?_⟩
  rintro t (ht : P (d t))
  by_contra hlt
  have hlt' : t.val ≺ (ticks i0).val := not_le.mp hlt
  obtain ⟨j, hjle, hjeq⟩ := ticks_bucket hd t
  have hjP : P (d (ticks j)) := hjeq ▸ ht
  have hjT : j ∈ T := by simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact hjP
  exact absurd (ticks_mono_le (T.min'_le j hjT) |>.trans hjle) (not_le.mpr hlt')

/-- `ticks` is injective: immediate from `ticks_mono` (distinct indices give
`≺`-related, hence distinct, tick values in either order). -/
theorem ticks_injective : Function.Injective ticks := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (congrArg (·.val) hij) (ticks_mono i j h).ne
  · exact h
  · exact absurd (congrArg (·.val) hij.symm) (ticks_mono j i h).ne

/-- `Chapter/KerMLExecution.tex` `df-change`: the instants at which `d`'s value
actually changes -- a tick (`i > 0`) whose value differs from the immediately
preceding tick's. Restricted to ticks rather than an open-ended existential over
`Time`: `ticks_bucket` above already shows every instant's value matches its
largest-tick-below anchor, so a genuine change can only ever be *at* a tick,
never strictly between two of them -- matching the book's own disclosure that a
`Lean` counterpart of `df-change` can be proved finite from `ticks`
rather than assumed so. -/
def changeSet {α : Type} (d : TVal α) : Set Time :=
  {τ : Time | ∃ i : Fin (tickCount + 1), ticks i = τ ∧
    ∃ h : 0 < (i : ℕ), interpValAt d (ticks i) ≠ interpValAt d (ticks ⟨(i : ℕ) - 1, by omega⟩)}

/-- `changeSet` membership at a tick, restated without the existential over
which index -- `ticks_injective` collapses it to the unique index `i` itself. -/
theorem changeSet_iff {α : Type} (d : TVal α) (i : Fin (tickCount + 1)) (h : 0 < (i : ℕ)) :
    ticks i ∈ changeSet d ↔
      interpValAt d (ticks i) ≠ interpValAt d (ticks ⟨(i : ℕ) - 1, by omega⟩) := by
  constructor
  · rintro ⟨i', hi', hpos', hne⟩
    obtain rfl : i' = i := ticks_injective hi'
    exact hne
  · intro hne
    exact ⟨i, rfl, h, hne⟩

/-- `df-change`'s finiteness claim, proved rather than assumed: `changeSet d` is a
subset of the finitely many shared `ticks`, hence finite. -/
theorem changeSet_subset_ticks {α : Type} (d : TVal α) : changeSet d ⊆ Set.range ticks := by
  rintro τ ⟨i, hi, -, -⟩
  exact ⟨i, hi⟩

theorem changeSet_finite {α : Type} (d : TVal α) : (changeSet d).Finite :=
  (Set.finite_range ticks).subset (changeSet_subset_ticks d)

/-- One index-step of `df-nochange`: if `ticks i` isn't itself a change instant,
`d`'s value there matches the immediately preceding tick's -- the contrapositive
of `changeSet_iff`. -/
theorem changeSet_step {α : Type} (d : TVal α) (i : Fin (tickCount + 1)) (h : 0 < (i : ℕ))
    (hnotin : ticks i ∉ changeSet d) :
    interpValAt d (ticks i) = interpValAt d (ticks ⟨(i : ℕ) - 1, by omega⟩) := by
  by_contra hne
  exact hnotin ((changeSet_iff d i h).mpr hne)

/-- `df-nochange`: if no element of `changeSet d` falls in `(t1,t2]`, `d`'s value
is the same at `t1` and `t2` -- constancy between (and beyond) the actual change
instants, sharper than `ticks_constant` (which needs no tick at all in range, not
just no *changing* tick: a "wasted" tick with no real jump is allowed inside).
Proved by chaining `changeSet_step` index-by-index from `t1`'s bucket anchor up
to `t2`'s. -/
theorem changeSet_constant {α : Type} {d : TVal α} (hd : Discrete d) {t1 t2 : Time} (h : t1.val ≼ t2.val)
    (hno : ¬ ∃ τ ∈ changeSet d, τ.val ∈ Set.Ioc t1.val t2.val) :
    interpValAt d t1 = interpValAt d t2 := by
  classical
  set S1 : Finset (Fin (tickCount + 1)) := Finset.univ.filter (fun i => (ticks i).val ≼ t1.val)
    with hS1def
  set S2 : Finset (Fin (tickCount + 1)) := Finset.univ.filter (fun i => (ticks i).val ≼ t2.val)
    with hS2def
  have hS1ne : S1.Nonempty :=
    ⟨0, by simp only [hS1def, Finset.mem_filter, Finset.mem_univ, true_and, ticks_zero]
           exact t1.2.1⟩
  have hS2ne : S2.Nonempty :=
    ⟨0, by simp only [hS2def, Finset.mem_filter, Finset.mem_univ, true_and, ticks_zero]
           exact t2.2.1⟩
  set j1 := S1.max' hS1ne with hj1def
  set j2 := S2.max' hS2ne with hj2def
  have hj1mem : j1 ∈ S1 := S1.max'_mem hS1ne
  have hj2mem : j2 ∈ S2 := S2.max'_mem hS2ne
  have hj1le : (ticks j1).val ≼ t1.val := (Finset.mem_filter.mp hj1mem).2
  have hj2le : (ticks j2).val ≼ t2.val := (Finset.mem_filter.mp hj2mem).2
  have hd1 : interpValAt d t1 = interpValAt d (ticks j1) := by
    symm; apply ticks_constant hd hj1le
    rintro ⟨i, hi1, hi2⟩
    have hiS1 : i ∈ S1 := by
      simp only [hS1def, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi2
    exact absurd (ticks_mono_le (S1.le_max' i hiS1)) (not_le.mpr hi1)
  have hd2 : interpValAt d t2 = interpValAt d (ticks j2) := by
    symm; apply ticks_constant hd hj2le
    rintro ⟨i, hi1, hi2⟩
    have hiS2 : i ∈ S2 := by
      simp only [hS2def, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi2
    exact absurd (ticks_mono_le (S2.le_max' i hiS2)) (not_le.mpr hi1)
  have hj1j2 : j1 ≤ j2 := by
    have hj1inS2 : j1 ∈ S2 := by
      simp only [hS2def, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj1le.trans h
    exact S2.le_max' j1 hj1inS2
  have hj1max : ∀ i : Fin (tickCount + 1), (j1 : ℕ) < (i : ℕ) → t1.val ≺ (ticks i).val := by
    intro i hi
    by_contra hcon
    have hcon' : (ticks i).val ≼ t1.val := not_lt.mp hcon
    have hiS1 : i ∈ S1 := by
      simp only [hS1def, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcon'
    have : (i : ℕ) ≤ (j1 : ℕ) := S1.le_max' i hiS1
    omega
  have key : ∀ n : ℕ, ∀ hn : n < tickCount + 1, (j1 : ℕ) ≤ n → n ≤ (j2 : ℕ) →
      interpValAt d (ticks j1) = interpValAt d (ticks ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn hge _
      have hfin : j1 = (⟨0, hn⟩ : Fin (tickCount + 1)) := Fin.ext (show (j1 : ℕ) = 0 by omega)
      rw [hfin]
    | succ n ih =>
      intro hn hge hle
      set jn1 : Fin (tickCount + 1) := ⟨n + 1, hn⟩ with hjn1def
      rcases hge.eq_or_lt with heq | hgt
      · have hfin : j1 = jn1 := Fin.ext heq
        rw [hfin]
      · have hn' : n < tickCount + 1 := by omega
        set jn : Fin (tickCount + 1) := ⟨n, hn'⟩ with hjndef
        have step1 : interpValAt d (ticks j1) = interpValAt d (ticks jn) :=
          ih hn' (by omega) (by omega)
        have hjn1_gt : (j1 : ℕ) < (jn1 : ℕ) := by rw [hjn1def]; omega
        have hjn1_le2 : (jn1 : ℕ) ≤ (j2 : ℕ) := by rw [hjn1def]; omega
        have hnotin : ticks jn1 ∉ changeSet d := by
          intro hmem
          apply hno
          refine ⟨ticks jn1, hmem, hj1max jn1 hjn1_gt, ?_⟩
          exact (ticks_mono_le (show jn1 ≤ j2 by exact_mod_cast hjn1_le2)).trans hj2le
        have hpos : 0 < (jn1 : ℕ) := by rw [hjn1def]; omega
        have step2 := changeSet_step d jn1 hpos hnotin
        have hpred_eq : (⟨(jn1 : ℕ) - 1, by omega⟩ : Fin (tickCount + 1)) = jn :=
          Fin.ext (show (jn1 : ℕ) - 1 = (jn : ℕ) by simp only [hjn1def, hjndef]; omega)
        rw [hpred_eq] at step2
        rw [step1, step2]
  have hn2 : (j2 : ℕ) < tickCount + 1 := j2.isLt
  have hkey := key (j2 : ℕ) hn2 (by exact_mod_cast hj1j2) (le_refl _)
  have hj2eq : (⟨(j2 : ℕ), hn2⟩ : Fin (tickCount + 1)) = j2 := Fin.ext rfl
  rw [hj2eq] at hkey
  rw [hd1, hd2, hkey]

/-- A total selector satisfying `birthIff`'s guarded spec exists for every
occurrence: `hasFirstTick`'s witness when `A` exists somewhere, `Time`'s own
`⟨nowI, dl_nowt⟩` (unconstrained junk, matching this file's own precedent for an
arbitrary-but-valid `Time` witness) otherwise. -/
theorem birth_exists (A : Occurrence) :
    ∃ t0 : Time, (∃ s, existsAt A s) →
      (existsAt A t0 ∧ ∀ t1 : Time, t1.val ∈ Set.Ico (0 : Instant) t0.val → ¬ existsAt A t1) := by
  by_cases h : ∃ s, existsAt A s
  · obtain ⟨τ, hτmem, hτlb⟩ := hasFirstTick A.discrete (· ≠ ∅) h
    refine ⟨τ, fun _ => ⟨hτmem, fun t1 ht1 hex1 => ?_⟩⟩
    exact absurd (hτlb hex1) (not_le.mpr ht1.2)
  · exact ⟨⟨nowI, dl_nowt⟩, fun hex => absurd hex h⟩

/-- SFS.mm `df-bl.timeof`'s own guarded existence, `birth_exists`'s argument with
`existsAt A` replaced by `interpAt φ`; the first instant is the guard's, since a formula
need not change only at ticks. -/
theorem timeof_exists (φ : TProp) :
    ∃ t1 : Time, (∃ s, IsLeast {t : Time | interpAt φ t} s) →
      (interpAt φ t1 ∧ ∀ t : Time, t.val ∈ Set.Ico (0 : Instant) t1.val → ¬ interpAt φ t) := by
  by_cases h : ∃ s, IsLeast {t : Time | interpAt φ t} s
  · obtain ⟨τ, hτmem, hτlb⟩ := h
    refine ⟨τ, fun _ => ⟨hτmem, fun t ht hφt => ?_⟩⟩
    exact absurd (hτlb hφt) (not_le.mpr ht.2)
  · exact ⟨⟨nowI, dl_nowt⟩, fun hφ => absurd hφ h⟩

/-- Existence set membership `t0 ∈ {t | existsAt A t}` together with "nothing
exists strictly after `t0`" is exactly `IsGreatest {t | existsAt A t} t0` -- the
bridge `death_exists` below uses in both directions. -/
theorem death_isGreatest_iff (A : Occurrence) (t0 : Time) :
    (existsAt A t0 ∧ ∀ t1 : Time, t1.val ∈ Set.Ioc t0.val nowI → ¬ existsAt A t1) ↔
      IsGreatest {t : Time | existsAt A t} t0 := by
  constructor
  · rintro ⟨hex, hno⟩
    refine ⟨hex, fun t1 ht1mem => ?_⟩
    by_contra hlt
    exact hno t1 ⟨not_le.mp hlt, t1.2.2⟩ ht1mem
  · rintro ⟨hex, hub⟩
    refine ⟨hex, fun t1 ht1 hex1 => absurd (hub hex1) (not_le.mpr ht1.1)⟩

/-- A total selector satisfying `deathIff`'s guarded spec exists for every
occurrence, `none` when no greatest existence instant exists -- pure classical
logic, *no* extra axiom needed (unlike `birth_exists`): `death_isGreatest_iff`
already hands the `some`-branch a witness satisfying `IsGreatest` directly, so no
well-ordering-style assumption about `Occurrence` is ever needed; uniqueness of
`IsGreatest` (`IsGreatest.unique`) gives uniqueness of the selected value. -/
theorem death_exists (A : Occurrence) :
    ∃ d : Option Time, ∀ t0 : Time, d = some t0 ↔
      (existsAt A t0 ∧ ∀ t1 : Time, t1.val ∈ Set.Ioc t0.val nowI → ¬ existsAt A t1) := by
  by_cases h : ∃ τ, IsGreatest {t : Time | existsAt A t} τ
  · obtain ⟨τ, hτ⟩ := h
    refine ⟨some τ, fun t0 => ?_⟩
    rw [death_isGreatest_iff A t0]
    constructor
    · intro heq; rw [Option.some.injEq] at heq; exact heq ▸ hτ
    · intro hg; exact congrArg some (hτ.unique hg)
  · refine ⟨none, fun t0 => ?_⟩
    rw [death_isGreatest_iff A t0]
    constructor
    · intro heq; exact absurd heq (by simp)
    · intro hg; exact absurd ⟨t0, hg⟩ h

/-- The consistency certificate: a real model, named so it can be audited
(`#print axioms model`) below -- exactly the construction that would be impossible
without `birthIff`/`deathIff`'s guards. A plain (not locally-scoped) `instance`, so
every downstream use of `birth`/`death`/`birthIff`/`deathIff` elsewhere in this
project resolves to it automatically, unchanged. -/
noncomputable instance model : Lifetimes where
  birth A := Classical.choose (birth_exists A)
  death A := Classical.choose (death_exists A)
  birthIff {A} {t0} h := by
    have spec := Classical.choose_spec (birth_exists A) h
    constructor
    · rintro rfl; exact spec
    · rintro ⟨hex, hno⟩
      have h1 : ¬ t0.val < (Classical.choose (birth_exists A)).val := fun hlt =>
        spec.2 t0 ⟨t0.2.1, hlt⟩ hex
      have h2 : ¬ (Classical.choose (birth_exists A)).val < t0.val := fun hlt =>
        hno (Classical.choose (birth_exists A)) ⟨(Classical.choose (birth_exists A)).2.1, hlt⟩ spec.1
      exact Subtype.ext (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
  deathIff {A} {t0} := by
    have spec := Classical.choose_spec (death_exists A)
    exact spec t0
  timeof φ := Classical.choose (timeof_exists φ)
  timeofIff {φ} {t1} h := by
    have spec := Classical.choose_spec (timeof_exists φ) h
    constructor
    · rintro rfl; exact spec
    · rintro ⟨hφ, hno⟩
      have h1 : ¬ t1.val < (Classical.choose (timeof_exists φ)).val := fun hlt =>
        spec.2 t1 ⟨t1.2.1, hlt⟩ hφ
      have h2 : ¬ (Classical.choose (timeof_exists φ)).val < t1.val := fun hlt =>
        hno (Classical.choose (timeof_exists φ)) ⟨(Classical.choose (timeof_exists φ)).2.1, hlt⟩ spec.1
      exact Subtype.ext (le_antisymm (not_lt.mp h1) (not_lt.mp h2))

/- The audit (`Repaired.lean`'s own convention): `model` depends on Lean's standard
classical axioms and nothing else (2026-12-22).  Dense `Time` has no well-ordering such as
`Repaired.lean`'s toy `ℕ` case got for free;  what rules out an occurrence whose existence
has an unattained infimum is that an `Occurrence` changes only at the finitely many ticks,
part of its type.  `hasFirstInstant`, then `finitePartition`, were axioms for this. -/
#print axioms model

/-- Domain.kerml `ExistsAtBirth` (2026-11-11):  an occurrence that exists at all exists at its
birth.  `A` occurs -- a performance, it is performed -- when it exists at some instant,
`∃ t, existsAt A t`; one that never exists has a `birth` about which `birthIff` says nothing. -/
theorem existsAt_birth {A : Occurrence} (h : ∃ t, existsAt A t) : existsAt A (birth A) :=
  ((birthIff h).mp rfl).1

/-- `Occurrences.kerml`'s "active-now" property (2026-08-27, at direct request,
replacing the whole Strong Kleene layer this section used to hold): an `Occurrence`
is active-now exactly when it hasn't reached its `endShot` yet. -/
def activeNow (A : Occurrence) : Prop := death A = none

/-- The *effective* end of an `Occurrence`, always evaluated at the fixed `now`:
`death A` when it's known, else `now` itself -- "if the endShot has not been
reached, the end of the interval is considered to be now" (2026-08-27, at direct
request). Total, unlike `death` -- the key move that lets every Allen predicate
below drop `Option Prop` entirely: `death`'s own partiality was the *only* source
of it anywhere in this file. Retires `kand`/`kor`/`klt`/`kle`/`keq`/`nextO` (all
Strong Kleene machinery built specifically to propagate `death`'s partiality
through comparisons/connectives, added 2026-08-25/26) outright -- once the thing
being compared is total, there's nothing left to propagate. `Assert.lean`'s own
DSL routes the real `@Assert` formulas' `death(x)` calls to this function, not
`SFS.lean`'s `death` directly (see that file's matching special-case) -- the
formula text itself is unchanged, only what "death" denotes when evaluated. -/
noncomputable def effectiveEnd (A : Occurrence) : Time := (death A).getD ⟨nowI, dl_nowt⟩

/-! ### `Temporal`'s endpoint classes, instantiated at `Occurrence`

`Temporal.lean`'s "Grafting into SFS.lean" section, carried out.  The carrier is
`Instant`, not `Time`: every Allen predicate below already compares `.val`s, so
projecting through `.val` here makes the generalized predicates *definitionally*
the bodies that were written out by hand before.

The point of the graft is not brevity.  It is that `precedes`/`overlaps`/`during`
stop being about `Occurrence` at all -- they now read whatever has endpoints, so
`Instant` sits at either end of a succession (via `Temporal.instHasEndSelf` /
`instHasStartSelf`), which is what `first start then putIt` needs and what the
widening of `HappensBefore`'s ends to `Domain::Temporal` says on the library side. -/

noncomputable instance : Temporal.HasStart Instant Occurrence := ⟨fun A => (birth A).val⟩
noncomputable instance : Temporal.HasEnd   Instant Occurrence := ⟨fun A => (effectiveEnd A).val⟩

/-- SFS.mm `df-lifetime`, now total via `effectiveEnd` -- no longer `Option`-valued,
since `effectiveEnd` isn't. -/
noncomputable def life (A : Occurrence) : Set Instant := Set.Icc (birth A).val (effectiveEnd A).val

/-- SFS.mm `df-precedes`, now total via `effectiveEnd`; since 2026-09-22 a use of
`Temporal.precedes`, definitionally the former body. -/
noncomputable def precedes (A B : Occurrence) : Prop := Temporal.precedes A B
/-- SFS.mm `df-overlaps`, now total; a use of `Temporal.overlaps`, definitionally
the former body. -/
noncomputable def overlaps (A B : Occurrence) : Prop := Temporal.overlaps A B
/-- `Domain::Interval` itself, `Occurrences.kerml`'s own `,,` term-literal target
(`startShot ,, endShot`, `middleTimeSlice`'s real `@Assert`): a genuine two-endpoint
value with boundary-openness flags, mirroring `Domain.kerml`'s real `classifier
Interval { lowerBound; upperBound; openLeft; openRight; inv {lowerBound <=
upperBound} }` structurally. A plain record, not a class-based opaque primitive like
`Occurrence`'s own `birth`/`death`/`openLeft`/`openRight` -- its four fields ARE its
whole content, nothing further to characterize (the real `inv`'s `lowerBound <=
upperBound` isn't baked in as a proof-carrying field, matching how `Occurrence`'s own
analogous constraints stay separate axioms/theorems rather than type-level proofs). -/
structure Interval where
  lowerBound : Time
  upperBound : Time
  openLeft : Bool
  openRight : Bool

/-- `,,`'s own reading, "open interval `[a,b]`, open on both ends" -- at direct
request ("middleTimeSlice is a time interval open on both ends. Can you make `,,`
mean that?"), matching `,,`'s existing `dslRange` convention exactly (comma side of
each `dslRange` separator already means "open" -- `.,`/`,.`'s own comma marks the
open end, `..`/`,,` the fully-closed/fully-open extremes), now given a `dslTerm`-
level (not just range-bound) reading too. -/
def mkOpenInterval (a b : Time) : Interval := ⟨a, b, true, true⟩

/-- `Interval`'s boundary-openness features (`Domain.kerml`'s `openLeft`/`openRight`),
reused on `Occurrence` here since `Allen.kerml`'s own `starts`/`finishes`/`coincident`/
`nearlyMeets` all call them on `x`/`y : Occurrence`. Fresh primitives: nothing here
represented interval boundary openness before `df-nearlymeets` was added to `SFS.mm`.
Declared here, ahead of `starts` below (rather than immediately before `nearlyMeets`,
where they first appeared 2026-08-25), so `starts`/`finishes`/`coincident` can
reference them too. Class-based (2026-08-26), same batch/treatment as `Item` above
-- no characterizing law (nothing else constrains what `openLeft`/`openRight` say
about a given `Occurrence`), bundled together (like `Now`'s `now`/`now_nonneg` or
`BoolItems`' `trueItem`/`falseItem`) since they're declared and used as a pair,
though each is chosen independently. -/
class OpenBoundary where
  openLeft : Occurrence → Prop
  openRight : Occurrence → Prop
export OpenBoundary (openLeft openRight)
noncomputable instance openBoundaryModel : OpenBoundary :=
  ⟨Classical.choose (⟨fun _ => False, trivial⟩ : ∃ _ : Occurrence → Prop, True),
    Classical.choose (⟨fun _ => False, trivial⟩ : ∃ _ : Occurrence → Prop, True)⟩

/-- `Temporal.HasBoundary` at `Occurrence`, completing the graft: the open/closed
flags become carried structure for the generalized predicates too, not just for
`starts`/`finishes`/`coincident` below. -/
instance : Temporal.HasBoundary Occurrence := ⟨openLeft, openRight⟩

/-- SFS.mm `df-meets`, now total.  Gained the two boundary conjuncts 2026-09-22,
finishing the batch `starts`/`finishes`/`coincident` got 2026-08-26: `Allen.kerml`'s
body and doc comment always carried them, only its `@Assert` formula was missing
them (corrected there the same day).  Without them `meets` overlaps `nearlyMeets`,
whose own formula `(x.openRight or y.openLeft)` is exactly their De Morgan dual.

Written out rather than routed through `Temporal.meets` like `precedes`/`overlaps`/
`during` above: those compare `.val`s, so the `Instant`-carrier instances make them
definitionally the hand-written bodies, but `meets` compares `Time` values whole
(`effectiveEnd A = birth B`, the subtype equality the `@Assert` DSL elaborates to),
and `Temporal.meets` at the `Instant` carrier would compare `.val`s instead.  Same
proposition either way -- `Subtype.ext_iff` -- but not the same term, and
`Assert.lean`'s agreement test is `rfl`.

Defined here rather than beside `precedes`/`overlaps` because its two boundary
conjuncts need `OpenBoundary`'s `export`ed projections, introduced just above --
the same reason `starts`/`finishes`/`coincident` sit here. -/
noncomputable def meets (A B : Occurrence) : Prop :=
  effectiveEnd A = birth B ∧ ¬ openRight A ∧ ¬ openLeft B
/-- SFS.mm `df-starts`, now total via `effectiveEnd`. `openLeft A = openLeft B`
(2026-08-26) matches `Allen.kerml`'s real formula -- both boundaries must agree
open/closed the same way for `starts` to hold.  `A` ends first, as Allen has it (2026-12-29:
it was the converse, started by). -/
noncomputable def starts (A B : Occurrence) : Prop :=
  birth A = birth B ∧ (effectiveEnd A).val ≺ (effectiveEnd B).val ∧ openLeft A = openLeft B
/-- SFS.mm `df-during`, now total via `effectiveEnd`; a use of `Temporal.during`,
definitionally the former body. -/
noncomputable def during (A B : Occurrence) : Prop := Temporal.during A B
/-- SFS.mm `df-finishes`, now total via `effectiveEnd` -- `openRight A = openRight B`
(2026-08-26) matches `Allen.kerml`'s real formula. -/
noncomputable def finishes (A B : Occurrence) : Prop :=
  (birth B).val ≺ (birth A).val ∧ effectiveEnd A = effectiveEnd B ∧ openRight A = openRight B
/-- SFS.mm `df-coincident`, now total via `effectiveEnd` -- both boundary conjuncts
(2026-08-26), matching `Allen.kerml`'s real formula. -/
noncomputable def coincident (A B : Occurrence) : Prop :=
  birth B = birth A ∧ effectiveEnd A = effectiveEnd B ∧
    (openLeft A = openLeft B ∧ openRight A = openRight B)
/-- SFS.mm `df-nonoverlaps`: `death(x) < birth(y) ∨ death(y) < birth(x)`, i.e.
exactly `precedes A B ∨ precedes B A` -- now a plain `Or`, total like everything
else here. -/
noncomputable def nonoverlaps (A B : Occurrence) : Prop := precedes A B ∨ precedes B A

/- `tickCount`/`ticks`/`ticks_zero`/`ticks_last`/`ticks_mono`/`ticks_constant`/`isTick` and
`finitePartition` are earlier, before `Occurrence`, whose type uses them (2026-12-22). -/

/-- SFS.mm `df-next`: `t_2` immediately follows `t_1`. Redefined 2026-08-26 (was
"`t_1 ≺ t_2` and no `Time` value strictly between them," provably vacuous on
dense `ℝ` regardless of `t_1`/`t_2` -- see the retired `next_dense`) as "`t_1`,
`t_2` are both shared ticks, `t_1 ≺ t_2`, and no *other tick* lies strictly
between them" -- genuine successor-in-a-finite-set, not "no real number between,"
so no longer forced to be `False` for every input. -/
noncomputable def next (t1 t2 : Time) : Prop :=
  isTick t1 ∧ isTick t2 ∧ t1.val ≺ t2.val ∧
    ¬ ∃ x : Time, isTick x ∧ t1.val ≺ x.val ∧ x.val ≺ t2.val

/-- SFS.mm `bl.nexttp`. Free, `rfl`-adjacent, not an axiom -- unaffected by
`next`'s redesign, still just the third conjunct. -/
theorem next_tprec {t1 t2 : Time} (h : next t1 t2) : t1.val ≺ t2.val := h.2.2.1

/-- SFS.mm `bl.nextuniq`, genuinely reinstated (was vacuously true via the old,
now-retired `next_dense` before this redesign): if `t2` and `t3` are each the
tick immediately following `t1`, they're the same tick -- via `ticks_mono` and
linear-order trichotomy on their indices, whichever tick has the smaller index
turns out to be strictly between `t1` and the other, contradicting that other's
own "nothing between" clause. -/
theorem next_uniq {t1 t2 t3 : Time} (h2 : next t1 t2) (h3 : next t1 t3) : t2 = t3 := by
  obtain ⟨_, ⟨i2, hi2⟩, h12, hno2⟩ := h2
  obtain ⟨_, ⟨i3, hi3⟩, h13, hno3⟩ := h3
  rcases lt_trichotomy i2 i3 with hlt | heq | hgt
  · exact absurd ⟨t2, ⟨i2, hi2⟩, h12, hi2 ▸ hi3 ▸ ticks_mono i2 i3 hlt⟩ hno3
  · rw [← hi2, ← hi3, heq]
  · exact absurd ⟨t3, ⟨i3, hi3⟩, h13, hi3 ▸ hi2 ▸ ticks_mono i3 i2 hgt⟩ hno2

/-- `next_uniq`'s converse:  if `t3` is the tick immediately following both `t1` and `t2`, they
are the same tick -- whichever has the smaller index lies strictly between the other and `t3`,
contradicting that other's "nothing between" clause.  So the dispatch transitions leaving a
complete state, each starting the tick before the state ends (`FlatStates::DispatchTransition`'s
`DispatchSemantics`), all start at the same instant. -/
theorem previous_uniq {t1 t2 t3 : Time} (h1 : next t1 t3) (h2 : next t2 t3) : t1 = t2 := by
  obtain ⟨⟨i1, hi1⟩, _, h13, hno1⟩ := h1
  obtain ⟨⟨i2, hi2⟩, _, h23, hno2⟩ := h2
  rcases lt_trichotomy i1 i2 with hlt | heq | hgt
  · exact absurd ⟨t2, ⟨i2, hi2⟩, hi1 ▸ hi2 ▸ ticks_mono i1 i2 hlt, h23⟩ hno1
  · rw [← hi1, ← hi2, heq]
  · exact absurd ⟨t1, ⟨i1, hi1⟩, hi2 ▸ hi1 ▸ ticks_mono i2 i1 hgt, h13⟩ hno2

/-- SFS.mm `df-nearlymeets`, now total via `effectiveEnd` -- `next`'s own argument
no longer needs any `Option`-lifting at all, since `effectiveEnd A` is already a
plain `Time`. The `next (effectiveEnd A) (birth B)` disjunct is, before
2026-08-26's tick redesign, provably always `False` (`next` was vacuous on dense
`ℝ`); now genuinely possible whenever `effectiveEnd A`/`birth B` are consecutive
shared ticks. -/
noncomputable def nearlyMeets (A B : Occurrence) : Prop :=
  (birth B = effectiveEnd A ∧ (openRight A ∨ openLeft B)) ∨ next (effectiveEnd A) (birth B)

/-- `Domain::next` at the `Instant` carrier, for `Temporal.nearlyMeets`:  both instants are
times, and consecutive ticks. -/
noncomputable instance : Temporal.HasNext Instant :=
  ⟨fun x y => ∃ (hx : x ∈ TIME) (hy : y ∈ TIME), next ⟨x, hx⟩ ⟨y, hy⟩⟩

/-- `nearlyMeets` on two `Occurrence`s is `Temporal.nearlyMeets`, the generalization that
`HappensJustBefore` (`HJB`) uses for its `Domain::Temporal` ends.  Not definitionally:  like
`meets`, `nearlyMeets` compares `Time` values whole, the generalization their `.val`s. -/
theorem nearlyMeets_iff_temporal (A B : Occurrence) :
    nearlyMeets A B ↔ Temporal.nearlyMeets A B := by
  unfold nearlyMeets Temporal.nearlyMeets
  constructor
  · rintro (⟨h, hb⟩ | hn)
    · exact Or.inl ⟨congrArg Subtype.val h, hb⟩
    · exact Or.inr ⟨(effectiveEnd A).2, (birth B).2, hn⟩
  · rintro (⟨h, hb⟩ | ⟨_, _, hn⟩)
    · exact Or.inl ⟨Subtype.ext h, hb⟩
    · exact Or.inr hn

/-- A mixed `HJB` (an action, then the `Instant` its successor's `endShot` names) elaborates. -/
example (A : Occurrence) (t : Instant) : Prop := Temporal.nearlyMeets A t

-- The old `nearlyMeets_iff` (an unconditional collapse to just the open-boundary
-- disjunct, via `next_dense`'s vacuity) is retired along with `next_dense` itself:
-- the `next` disjunct is no longer dead weight, so there is no longer a genuine
-- simplification to state here -- unfolding the `def` above is the whole story.

/-- KerML `succession first f1 then f2;` (§8.4.4.6.3): book-original, not ported
from a real `.kerml` file's `@Assert` -- unlike every other `df-`/`ax-` above,
`succession` is KerML's own concrete syntax (a connector subsetting
`Occurrences::happensBeforeLinks`), not a domain predicate a modeler writes into a
`.kerml` file, so there is nothing to port *from*. Defined directly as `precedes`,
matching `Supplemental-Semantics`'s own `df-succession`: `succession first f1 then
f2; ⇒ ⊢ precedes(f1,f2)`. -/
def Succession (f1 f2 : Occurrence) : Prop := precedes f1 f2

/-- `Supplemental-Semantics`'s own `df-succession` biconditional, trivial by
unfolding `Succession` -- same "df-X defines a derived symbol purely in terms of
already-introduced primitives" treatment as every real SFS.mm `df-` above. -/
theorem df_succession (f1 f2 : Occurrence) : Succession f1 f2 ↔ precedes f1 f2 := Iff.rfl

/-- KerML `binding f1 = f2;` (§8.4.4.6.2, the book's own `df-bind`): book-original,
same reason as `Succession` above -- `binding` is KerML's own concrete syntax (a
connector subsetting `Links::selfLinks`), not a domain predicate a modeler writes
into a `.kerml` file. Its real semantic content is exactly `Links::SelfLink`'s own
`@Assert{f="<< thisThing = sameThing >>";}`: declares identity, not mere equality
-- "the same thing, not equal things" (`Supplemental-Semantics`'s own words). Lean's
`Eq` already *is* identity of terms (Leibniz equality), so `Binding` needs no extra
apparatus beyond it. Polymorphic (`Sort*`, matching `Eq`'s own generality), since
`SelfLink`'s `thisThing`/`sameThing` are `Anything`-typed, not tied to `Occurrence`. -/
def Binding {α : Sort*} (f1 f2 : α) : Prop := f1 = f2

/-- `Supplemental-Semantics`'s own `df-bind` biconditional, trivial by unfolding
`Binding` -- and, since `Binding` literally is `Eq`, definitionally the same fact
as `Links::SelfLink`'s own real `@Assert` too. -/
theorem df_bind {α : Sort*} (f1 f2 : α) : Binding f1 f2 ↔ f1 = f2 := Iff.rfl

/-! ### KerML Element Representation and Type Definition (SFS.mm lines 3246-3324) -/

/-- SFS.mm `cci`/`cuid`: `CI`/`UI` (Class Identifiers / Unique Identifiers) are both
described only as strings (a name, or a `::`-separated qualified name, or a
fully-qualified name concatenated with a "wonce") -- `abbrev`s over `String`, not fresh
opaque types, matching that description exactly rather than adding an unstated
constraint. -/
abbrev CI := String
abbrev UI := String

/-- SFS.mm `ctagb`/`cwonce`: the tag-boundary separator string and an unspecified wonce.
Both are left as opaque `String`-valued primitives here, exactly mirroring SFS.mm's own
`df-wonce`: neither SFS.mm's axiomatization nor the book's prose actually enforce
"freshness" (a new, distinct wonce each time) as part of the definition itself -- that's
an informal side condition on how `mkUid` gets *used*, not a fact `mkUid` itself proves.
Class-based, same batch/treatment as `Item` above. -/
def tb : String := "\\#"
class Wonce where
  wonce : String
export Wonce (wonce)
noncomputable instance wonceModel : Wonce :=
  ⟨Classical.choose (⟨"", trivial⟩ : ∃ _ : String, True)⟩

/-- SFS.mm `df-wonce`: creation of a Unique Identifier from a Class Identifier by
appending the tag-boundary and a wonce. -/
noncomputable def mkUid (ci : CI) : UI := ci ++ tb ++ wonce

/- The former `KElement` -- an opaque stand-in for "the universe of KerML elements a
design can contain" -- has been **replaced** (2026-08-20, full-replacement redesign) by
the real `KerML.Root.Element` metaclass from `Root.lean`/`Core.lean` (a from-spec
formalization of the actual OMG KerML metamodel, see the `[[project_kerml_metamodel_lean]]`
memory). Only `Element` itself is brought into scope unqualified below -- *not* the rest
of `KerML.Root`'s names (in particular not `Membership`, which would silently collide
with Mathlib's own `Membership` typeclass powering `∈` notation). Reference other
`Root`/`Core` names (`KerML.Core.KType`, etc.) fully qualified. -/
open KerML.Root (Element)

/- `ElementKind`/`DesignKind`/`Design`/`VT`/`Specializes`/`df_specializes`/
`df_multspec` moved to `Core.lean` 2026-08-21: they describe the KerML *model
representation* itself (which real metaclasses exist in a design, tagged and typed
against `Element`), so they belong alongside `Element`/`KType`/`Specialization` there
rather than across the import boundary -- the reverse direction is impossible
(`Core.lean` cannot import `SFS.lean`: `Kernel.lean` imports `Assert.lean` which
imports `SFS.lean`, so `SFS → Core` and `Core → SFS` together would close a cycle).
`isTypeDeclOf`/`df_types` below still need `Design`/`DesignKind`/`VT`, so they're
brought back in here; `ElementKind` is needed too, for `ElementRep` further down.
`df_types` itself also moved to `Core.lean` (2026-08-26, folded into its own
`CoreDesignModel` class alongside `Design`/`VT` -- see that class's doc comment),
since it needs the exact same treatment as `Core.lean`'s own `df_feature`/
`df_classifier` and `Design`/`VT` are shared, load-bearing primitives for a much
larger cluster there, not private to `df_types`; brought in here too. -/
open KerML.Core (ElementKind DesignKind Design VT df_types)

/-- SFS.mm `cID`: the class of identifiers (strings naming KerML elements -- previously
declared but unused in `SFS.mm` until `df-type` reused it). Kept as a plain `String`
alias for continuity with `SFS.mm`'s own `cID`, even though `Design`/`VT` (now in
`Core.lean`) hold real `Element`s rather than bare `ID`s -- `Element.declaredName :
Option String` plays `ID`'s role directly. -/
abbrev ID := String

/-- The Lean-level reading of concrete KerML text `"type A"`: a `Design` element tagged
`.type` whose `declaredName` is literally `A` -- the genuine syntax-to-`Design`
association `df-type`'s redesigns were chasing, now expressible because `Element`
(unlike the old bare `ID`) actually carries a `declaredName` field populated by KerML's
own grammar. -/
def isTypeDeclOf (A : ID) (e : Element) : Prop :=
  e.declaredName = some A ∧ ∃ C : Set Element, (DesignKind.type, e, C) ∈ Design

/-- The connection `isTypeDeclOf` was introduced for but never actually drawn: concrete
KerML text `"type A"` (`isTypeDeclOf A e`) really does put `e` in `VT`, via `df_types`
applied directly to `isTypeDeclOf`'s own second conjunct. -/
theorem isTypeDeclOf_mem_VT {A : ID} {e : Element} (h : isTypeDeclOf A e) : e ∈ VT :=
  df_types e h.2

/- SFS.mm `df-types`: for every `Element` `e`, if `e` is declared with the bare `type`
keyword (i.e. tagged `.type` in `Design`, the same reading `df-type` gives that text),
then `e ∈ VT`. Now a real theorem, not an axiom -- see `Core.lean`'s own
`CoreDesignModel`/`df_types`, opened in above alongside `Design`/`VT`. -/

/-- `Chapter/CoreSemanticsChapter.tex` §2.1.3 `df-rep` ("Representation of Elements as
Triples") -- book-only, like `Model` below: `df-rep` has no SFS.mm formalization, only
`df-kind` (translated as `Core.lean`'s `ElementKind`, opened above) and `df-wonce`
(translated as `mkUid` above, covering `id`'s `CI`/`UI` domain) do. Ontologically a
KerML element is *defined*
as a ZFC-class, but is *represented* as the triple `⟨k,id,C⟩`: `k` its `ElementKind`;
`id` its unique/qualified-name identifier -- typed here as plain `String` rather than
`UI` specifically, since `df-rep` itself doesn't commit to `id` always being a
freshly-`mkUid`-minted value (a plain named identifier, per `df-rep`'s own prose, is
just as valid); `C` the class the element defines (its extension: the `Element`s it
classifies/contains, the same "collection defined by a rule" reading `Model.E`'s doc
comment below uses for a KerML element treated as a class). This describes the *shape*
every `Element` has under `df-rep`, not a new type distinct from `Element` -- `Element`
itself is `Root.lean`'s real metaclass, unchanged here. -/
structure ElementRep where
  k : ElementKind
  id : String
  C : Set Element

/-! ## The dynamic architecture model 𝔐 (`df-model`, `Supplemental-Semantics`
`Chapter/KernelSemanticsChapter.tex`, *not* SFS.mm)

`df-model` has no Metamath formalization anywhere in SFS.mm (confirmed absent -- LaTeX-only),
so unlike everything above, it isn't part of the "translate SFS.mm" scope this file otherwise
sticks to. Added anyway, on request. `T` and `≺` are not separate fields of `Model` below: the
book states them as the first two components of the tuple, but this whole file already treats
`TIME`/`≺` as global, ambient primitives rather than something that varies per model (matching
how SFS.mm's own `ctime`/`wtp` are likewise bare, file-level constants, not parameters to
anything) -- a `Model` field for them would just rename what's already here. -/

/-- `df-model`'s tuple, `𝔐 ≡ ⟨T,≺,D,E,P,I⟩`, bundled as a `structure`. `D`/`E`/`P`/`I`
now range over `Root.lean`'s real `Element` (2026-08-20 full-replacement redesign;
formerly the opaque `KElement`). -/
structure Model where
  /-- `D`: a design expressed in KerML. -/
  D : Set Element
  /-- `E`: the KerML element selected to be modeled. The book states `E ∈ D` on first
  introduction, then immediately reinterprets `E` itself as a *class* ("`E` will be treated
  as a set theory class: a collection defined by a rule" -- "`E` may have many possible
  elements at time `τ`; interpretation picks just one"). The second reading is the one
  formalized here (`E ⊆ D`, not `E ∈ D`), since it's the one under which "interpretation
  picks one member of `E`" is meaningful at all; the first-stated `E ∈ D` is not separately
  restated as an axiom. -/
  E : Set Element
  E_sub_D : E ⊆ D
  /-- `P(τ)`: the system boundary at `τ` -- sensor/actuator input/output, in the sense of the
  Parnas four-variable model (named in the book itself). Unrelated to the `PartOf` Mereology
  primitive above despite the letter `P` in both. -/
  P : Time → Set Element
  /-- `I⟦d,τ⟧`: the interpretation of design element `d` at `τ`. Given a `Set Element` value
  at each instant, matching this file's own `Occurrence := TVal (Set Item)` convention for
  "the extent of a thing at a given time" (see the Allen's-Intervals section above) rather
  than inventing a differently-shaped codomain. -/
  I : Element → TVal (Set Element)

/-! ## Feature access (`Lean4SFS/Assert.lean` elaboration support, not an SFS.mm
translation)

`d::f` (KerML feature navigation) and the `I[[d::f,tau]]`/`I[[d::f]]`
interpretation-bracket notation used throughout `Domain.kerml`'s `Get`/`GetNow`/
`SetNow`/`GetChange` `@Assert` formulas have no SFS.mm formalization (confirmed
absent -- see the [[project_lean4sfs]] memory). `featureAccess`/`Get`/`GetC` are new
primitives added specifically so `Assert.lean`'s elaborator has something to translate
`I[[·::·,·]]` into; they are not translations of any existing SFS.mm axiom, the same
way `Model` above isn't. -/

/-- `d::f`: the feature `f` of occurrence `d`, itself an occurrence (KerML features
are themselves typed elements, so themselves `Occurrence`-shaped here). Class-based,
same batch/treatment as `Item` above. -/
class FeatureAccessFn where
  featureAccess : Occurrence → Element → Occurrence
export FeatureAccessFn (featureAccess)
noncomputable instance featureAccessModel : FeatureAccessFn :=
  ⟨Classical.choose (⟨fun _ _ => Occurrence.const ∅, trivial⟩ : ∃ _ : Occurrence → Element → Occurrence, True)⟩

/-- `RunTimeServices.kerml`'s buffer steps, as timed relations: `put v t` is "the
`put` step ran with value `v` at instant `t`", and likewise `get`/`evict`.
`matching sample t` is the set of values `matching(sample)` could yield at `t`.
`take v t` is "the blocking `take` step returned `v` at `t`" -- the instant it ended,
since `take` waits until its sample is in the buffer (`TakeBlocks`).
Typed `Element → TProp` (i.e. `Element → Time → Prop`) because the formulas use
them through `@` -- `put(v)@t2` -- and `@` elaborates to `interpAt φ τ`, which
needs `φ : TProp`.

Opaque, no characterizing law: `Buffer`'s own `@Assert`s (`GetWhatsPut`, `FIFO`,
`EvictWhatsPut`, `MatchingWhatsPut`, `TakeBlocks`) and `OutBuffer`'s (`OutGetWhatsPut`,
`OutGetIdempotent`) ARE the laws, so encoding them here would make those
formulas restatements -- same treatment as `Adjacent`/`Lives` above.

One set of relations serves both `Buffer` and `OutBuffer`.  The formulas name
the steps bare (`get(v)`, as scoped inside their own `struct`), and this project
has no symbol table to tell `Buffer::get` from `OutBuffer::get`; each @Assert is
a claim about "this struct's" operations.  Since none of these are ever asserted
as axioms on the Lean side -- they are elaborated and checked, not assumed --
sharing the names cannot produce an inconsistency here.  It would matter the day
both structs' laws are asserted together (`FIFO`'s destructive `get` against
`OutGetIdempotent`'s non-destructive one): split them then, by receiver. -/
class BufferOps where
  put : Element → TProp
  get : Element → TProp
  evict : Element → TProp
  matching : Element → TVal (Set Element)
  take : Element → TProp
export BufferOps (put get evict matching take)
noncomputable instance bufferOpsModel : BufferOps :=
  ⟨Classical.choose (⟨fun _ _ => False, trivial⟩ : ∃ _ : Element → TProp, True),
    Classical.choose (⟨fun _ _ => False, trivial⟩ : ∃ _ : Element → TProp, True),
    Classical.choose (⟨fun _ _ => False, trivial⟩ : ∃ _ : Element → TProp, True),
    Classical.choose (⟨fun _ _ => ∅, trivial⟩ : ∃ _ : Element → TVal (Set Element), True),
    Classical.choose (⟨fun _ _ => False, trivial⟩ : ∃ _ : Element → TProp, True)⟩

/-- KerML's `null`, as a value: the "no value" of an `Anything[0..1]` feature
(what `Buffer::get` returns from an empty buffer: `if isEmpty()? null else
head(elements)`).  A designated stub element, so that `v <> null` is a real
claim about `v`.  Before this existed `null` was an ordinary identifier to the
DSL and auto-bound as a fresh parameter, making `v <> null` mean "`v` differs
from some arbitrary element" -- not vacuous in the `Sort` sense, just wrong. -/
def nullElement : Element := { elementId := "null" }

/-- A feature, as a formula's header names one (`f~AFeature`, 2026-11-02):  the `f` of
`I[[d::f,t]]`, a model element, `Domain.kerml`'s `AFeature` (an alias for the reflective
`KerML::Core::Feature`) -- as opposed to a value, `~Anything`.  Both are `Element` here. -/
abbrev AFeature := Element

/-- `I[[d::f,tau]]`: the value of feature `f` of `d` at `tau`. -/
def Get (d : Occurrence) (f : Element) (tau : Time) : Set Item := interpValAt (featureAccess d f) tau

/-- `I[[d::f]]`: the (untimed/constant) value of feature `f` of `d`. -/
def GetC (d : Occurrence) (f : Element) : Set Item := interpVal (featureAccess d f)

/-- `I[[d::f::g,tau]]`: the value at `tau` of feature `g` of `d::f` (KerML `d.f.g`) -- e.g. a
buffer's contents, `I[[receiver::incomingBuffer::elements,t]]`, where `I[[receiver::incomingBuffer,
t]]` is the buffer object itself. -/
def GetIn (d : Occurrence) (f g : Element) (tau : Time) : Set Item :=
  interpValAt (featureAccess (featureAccess d f) g) tau

/-- A feature's value changes only at ticks:  it is an occurrence's. -/
theorem get_discrete (d : Occurrence) (f : Element) : Discrete (Get d f) :=
  (featureAccess d f).discrete
theorem getIn_discrete (d : Occurrence) (f g : Element) : Discrete (GetIn d f g) :=
  (featureAccess (featureAccess d f) g).discrete

/-! ### Ordered features:  SequenceFunctions' `'#'` (2026-11-29)

`Get`'s `Set Item` forgets the order and the duplicates of an `ordered nonunique` feature's
values, which is what an array's index tells (BLESS's `heart_rate_store[s]`, the reading `s`
periods ago).  `seqAt o t` is the values of `o` at `t` in order, with their duplicates:
primitive, like `PortEvent` -- which order a feature's values have is not derived here -- with
the one law that holds of any order:  each element of the sequence is one of the values
(`seqAt_mem`).  `GetSeq`/`GetSeqIn` read `I[[d::f,t]]`/`I[[d::f::g,t]]` so, and `seqIndex` is
`SequenceFunctions::'#'` (`@Lean{l="fun seq i => seq[i - 1]?";}`, 1-based) read as a value set:
the element at position `i`, or none.  The DSL writes it as KerML does, `I[[d::f,t]]#(i)`. -/
class SeqFn where
  seqAt : Occurrence → Time → List Item
  seqAt_mem : ∀ {o : Occurrence} {t : Time} {x : Item}, x ∈ seqAt o t → x ∈ interpValAt o t
  /-- The order, as the values, changes only at ticks (2026-12-22). -/
  seqAt_discrete : ∀ o : Occurrence, Discrete (seqAt o)
export SeqFn (seqAt seqAt_mem seqAt_discrete)
/-- Opaque (2026-12-07):  `Classical.choice` of the witness, as the other models' `Classical.choose`,
so that a proof can use only the class's laws, not the witness's values (a definitional
unfolding -- `tauto`'s, `unfold_projs`' -- would otherwise read `seqAt = []` and prove anything
from a sequence's element). -/
noncomputable instance seqModel : SeqFn :=
  Classical.choice ⟨⟨fun _ _ => [], fun h => absurd h List.not_mem_nil, fun _ => discrete_const []⟩⟩

/-- `I[[d::f,tau]]` in order:  the sequence of feature `f` of `d`'s values at `tau`. -/
noncomputable def GetSeq (d : Occurrence) (f : Element) (tau : Time) : List Item :=
  seqAt (featureAccess d f) tau

/-- `I[[d::f::g,tau]]` in order (`I[[PO::HEART_RATE_HISTORY::samples,now]]`). -/
noncomputable def GetSeqIn (d : Occurrence) (f g : Element) (tau : Time) : List Item :=
  seqAt (featureAccess (featureAccess d f) g) tau

/-- `SequenceFunctions::'#'`, `seq#(i)`:  the element at position `i` of `seq` (1-based), as a
value set -- `{x}`, or `∅` when `i` is `0` or past the end (KerML's `Anything[0..1]`). -/
def seqIndex (s : List Item) (i : ℕ) : Set Item := {x | 0 < i ∧ s[i - 1]? = some x}

/-- An indexed element of `I[[d::f,tau]]` is one of its values. -/
theorem seqIndex_subset_get (d : Occurrence) (f : Element) (tau : Time) (i : ℕ) :
    seqIndex (GetSeq d f tau) i ⊆ Get d f tau := fun _ ⟨_, hx⟩ =>
  seqAt_mem (List.mem_of_getElem? hx)

/-- The position past the end of `s ++ [a]`'s first part is `a`:  appending a value (SPA's
`spo2_hist := (spo2_hist, ssq)`) puts it at `s.length + 1` and leaves the others in place. -/
theorem seqIndex_append (s : List Item) (a : Item) (i : ℕ) :
    seqIndex (s ++ [a]) i = if i = s.length + 1 then {a} else seqIndex s i := by
  ext x
  unfold seqIndex
  split_ifs with h
  · subst h; simp [eq_comm]
  · simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hi, hx⟩
      refine ⟨hi, ?_⟩
      rcases lt_or_ge (i - 1) s.length with hl | hl
      · rwa [List.getElem?_append_left hl] at hx
      · rw [List.getElem?_append_right hl] at hx
        have : i - 1 - s.length ≠ 0 := by omega
        simp_all
    · rintro ⟨hi, hx⟩
      refine ⟨hi, ?_⟩
      have hl : i - 1 < s.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
      rwa [List.getElem?_append_left hl]

/-- Position `i` of `a :: s` is position `i - 1` of `s`, past the first:  prepending a value (HR's
`heart_rate_store := (v, heart_rate_store)`) ages each element by one. -/
theorem seqIndex_cons (a : Item) (s : List Item) {i : ℕ} (h : 1 < i) :
    seqIndex (a :: s) i = seqIndex s (i - 1) := by
  ext x
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  simp [seqIndex]

/-- `SequenceFunctions::including`'s own KerML body is `union(seq, values)` --
`Get`/`GetC`'s codomain is `Set Item`, not an order/duplicate-preserving `List`,
so this is the abstract, set-theoretic reading of `including`, matching every
other multi-valued feature `Get` already abstracts the same way -- not the
concrete operational one (`@Lean{l="List.append";}`, used for the pure-function
smoke tests elsewhere, a different, order-preserving encoding of the same KerML
function for a different purpose). -/
def including {α : Type} (a b : Set α) : Set α := a ∪ b

/-- `SequenceFunctions::includingAt`'s own KerML body inserts `values` at
`index` -- purely a matter of *where* in the list, not *whether* an element is
present, so at the `Set Item` level (order already gone, same as `including`
above) it's indistinguishable from plain `including`: the index has no effect
on set membership regardless of its value, so this is exact, not approximate,
for the shape `Get` already commits to. `index`'s own type is left fully
generic (`β`), never constrained to a specific `Positive`-like Lean type --
it's discarded either way. -/
def includingAt {α β : Type} (a b : Set α) (_index : β) : Set α := a ∪ b

/-- `SequenceFunctions::excluding`'s own KerML body (`seq->reject{in x;
values->includes(x)}`) removes every element of `seq` that's a member of
`values` -- ordinary set difference, and (unlike `includingAt`/`excludingAt`)
needs no order/position information at all to be exact: which elements get
removed is determined purely by value membership in `values`, never by where
they sit in `seq`. -/
def excluding {α : Type} (a b : Set α) : Set α := a \ b

/-- `SequenceFunctions::excludingAt` removes elements *by position*
(`startIndex`..`endIndex`), not by value -- unlike `includingAt`/`excluding`
above, which values get removed genuinely depends on order/position
information `Get`'s `Set Item` codomain has already discarded (`[x,y,z]`
minus index 1 is `{y,z}`; minus index 2 is `{x,z}` -- different sets from the
very same set `{x,y,z}`, since a `Set` remembers no positions to index by).
No exact `Set α → Set α` reading exists at this abstraction level, so this is
deliberately *not* given one; `removeAt`'s own `@Assert` below is weakened to
the one honest claim that *does* hold regardless of position -- the result is
always a subset of the original -- via this relation instead. Named `subsetOf`, not `subset` -- the bare word
`subset` is already a reserved token elsewhere in this project's own grammar
(`Kernel.lean`'s `subset`/`subsets` relationship keyword), confirmed via a
real "unexpected token" build error. -/
def subsetOf {α : Type} (a b : Set α) : Prop := a ⊆ b

/-- `SequenceFunctions::notEmpty`, for a `[0..1]`-typed feature read as `Option α`
(`Tangibility.kerml`'s own real `notEmpty(allocatedTo)`, `allocatedTo[0..1]`) --
distinct from `notEmpty`'s own `List`-flavored declared body (`not isEmpty(seq)`,
`@Lean{l="fun seq => !List.isEmpty seq";}`), same relationship `including` above
has to its own `@Lean` tag: the abstract domain-logic reading for the shape a
real formula actually needs, not the concrete operational one. -/
def notEmpty {α : Type} (o : Option α) : Prop := o ≠ none

/-- `SequenceFunctions::isEmpty`, the complement of `notEmpty` above, for the same
`[0..1]`-feature-as-`Option α` reading (`Objects.kerml`'s `isEmpty(structuredSpaceBoundary)`,
formerly written `structuredSpaceBoundary->empty`, a name no library package declares).
Added 2026-09-24. -/
def isEmpty {α : Type} (o : Option α) : Prop := o = none

/-- The predicate-reading counterpart to `featureAccess` above, for `d::f` when `f`
is itself Boolean-valued (KerML's `BooleanEvaluation`, `Domain.kerml`'s own real
`GetBooleanChange`/`GetChangeToTrue`/`GetChangeToFalse` -- `I[[d::e,tau]]` used bare,
not compared against anything). `Item` is a fully opaque axiom (no internal
true/false structure), so there is no sound way to *derive* "this `Occurrence`
denotes true" from `featureAccess`'s `Set Item` result -- this is a genuinely new,
independently-axiomatized accessor, mirroring `featureAccess` exactly except its
codomain is `TProp` (a time-varying `Prop`) instead of `Occurrence` (a time-varying
`Set Item`), matching KerML's own `\S`3.13.1 distinction between class-expressions
(`A`, evaluated via `I[[·,·]]`/`Get`) and Boolean expressions/predicates (`φ`,
evaluated via this and `GetP` below) -- the same "class vs. wff" split `Assert.lean`'s
own `dslTerm`/`dslWff` categories already make, now given a real target on this side
too. Class-based, same batch/treatment as `Item` above. -/
class FeatureAccessPropFn where
  featureAccessProp : Occurrence → Element → TProp
  /-- Changing only at ticks, as other features' values do (2026-12-22). -/
  featureAccessProp_discrete : ∀ d f, Discrete (featureAccessProp d f)
export FeatureAccessPropFn (featureAccessProp featureAccessProp_discrete)
noncomputable instance featureAccessPropModel : FeatureAccessPropFn :=
  Classical.choice ⟨⟨fun _ _ => fun _ => False, fun _ _ => discrete_const False⟩⟩

/-- `I[[d::e,tau]]`, predicate reading: whether Boolean feature `e` of `d` holds at
`tau` -- `interpAt` (already used for `\S`3.13.1's `φ @ τ`) applied to
`featureAccessProp` the same way `Get` applies `interpValAt` to `featureAccess`. -/
def GetP (d : Occurrence) (f : Element) (tau : Time) : Prop := interpAt (featureAccessProp d f) tau

/-- `I[[d::e]]`, untimed predicate reading -- `GetP`'s own sibling, added 2026-09-13
at direct request, exactly mirroring how `GetC` already sits alongside `Get`
(`Get`/`GetC` : timed/untimed value reading via `interpValAt`/`interpVal`; `GetP`/
`GetPC` : timed/untimed predicate reading via `interpAt`/`interp`). Deliberately
*not* `GetC`'s own "pin to instant `0`" convention (`interpVal A := A ⟨0, ...⟩`) --
that convention exists only because an arbitrary `Occurrence`/`Set Item` value has
no natural time-independent reading to fall back on, whereas a `Prop`-valued
`TProp` already has one: `interp φ := ∀ t, φ t`, "holds at every instant" -- a
genuinely meaningful untimed reading for a boolean feature (unlike an arbitrary
class-valued one, "always true" is a real, useful condition to ask for), and
already exactly `interpAt`/`interpValAt`'s own `interp`/`interpVal` pairing
pattern, reused here unchanged rather than inventing a third convention. -/
def GetPC (d : Occurrence) (f : Element) : Prop := interp (featureAccessProp d f)

/-- `Domain.kerml`'s own `SetNow` behavior, formalized 2026-08-21 at direct request
("SetNow is crucial to SFS modal world semantics... formalize the interpretation
I[[...]] so that SetNow has the desired result"). Not a separate operational
primitive -- `SetNow d f v` *is* `Domain.kerml`'s own `SetNow` assertion
(`I[[d::f,now]] = v`) by definition, so this `def` adds no new axiomatic content;
it names the exact proposition the KerML behavior already asserts, so `Assert.lean`
elaborating that formula produces this term up to `rfl` (see its own smoke test).

**Why this already gives "the desired result" (worlds don't retroactively change,
only the current one is being set), with no extra persistence axiom needed**:
`Occurrence := Time → Set Item` is a pure, total function -- `Get d f t0` for any
instant `t0` is just that function applied to `t0`, a fixed value with no dependence
on *when* it's evaluated (Lean has no mutable state to make it otherwise).
`SetNow d f v` only constrains `Get d f now`, i.e. `featureAccess d f` applied to
*one specific* argument (`now`); it says nothing about `featureAccess d f` applied to
any other instant `t0 ≠ now`. So once `now` has advanced past some earlier `t0`,
`Get d f t0` is unaffected by anything asserted about `now` today, in either
direction -- not because some new axiom protects it, but because it was never a
function *of* `now` to begin with. Formalizing `SetNow` this way is what makes that
guarantee explicit and connects it to `Get`, not what creates it. -/
def SetNow (d : Occurrence) (f : Element) (v : Set Item) : Prop := Get d f ⟨nowI, dl_nowt⟩ = v

/-- KerML `classifier C { feature f:F=e; }` (§8.4.4.11, the book's own `df-bl.bfv`):
book-original, not ported from a real `.kerml` file's `@Assert` -- `=` binding a
feature's value permanently is KerML's own concrete syntax, not a domain predicate a
modeler writes into a `.kerml` file. Says `f`'s value is the fixed `e` throughout
`C`'s whole `life`, via `Get`. -/
def BoundFeatureValue (C : Occurrence) (f : Element) (e : Set Item) : Prop :=
  ∀ tau : Time, tau.val ∈ life C → Get C f tau = e

/-- `Supplemental-Semantics`'s own `df-bl.bfv` biconditional, trivial by unfolding
`BoundFeatureValue`. -/
theorem df_bl_bfv (C : Occurrence) (f : Element) (e : Set Item) :
    BoundFeatureValue C f e ↔ ∀ tau : Time, tau.val ∈ life C → Get C f tau = e := Iff.rfl

/-- KerML `classifier C { var feature f:F := e; }` (§8.4.4.11, the book's own
`df-bl.ifv`): book-original, same reason as `BoundFeatureValue` above -- `:=`
assigning a feature's initial value is KerML's own concrete syntax. Says `f`'s value
is `e` specifically at `C`'s `birth`, via `Get` (unlike `BoundFeatureValue`, only at
one instant, not throughout `life`). -/
def InitialFeatureValue (C : Occurrence) (f : Element) (e : Set Item) : Prop :=
  Get C f (birth C) = e

/-- `Supplemental-Semantics`'s own `df-bl.ifv` biconditional, trivial by unfolding
`InitialFeatureValue`. -/
theorem df_bl_ifv (C : Occurrence) (f : Element) (e : Set Item) :
    InitialFeatureValue C f e ↔ Get C f (birth C) = e := Iff.rfl

/-- `Domain.kerml`'s own `GetChange` behavior, formalized 2026-08-21 at direct
request, same treatment as `SetNow` immediately above: not a new primitive, just the
exact proposition `Domain.kerml`'s own `GetChange` assertion names -- "if the value
of `d::f` was stable at `Get d f tau` throughout `[tau, now)`, and has changed as of
`now`, then `v` is that new (changed) value." `t="df-bl.changed"` (the `@Assert`'s
citation) was previously left unupdated because no `SFS.lean` declaration existed to
cite; now one does. -/
def GetChange (d : Occurrence) (f : Element) (tau : Time) (v : Set Item) : Prop :=
  (Get d f tau ≠ Get d f ⟨nowI, dl_nowt⟩ ∧ ∀ t ∈ Set.Ico tau (⟨nowI, dl_nowt⟩ : Time), Get d f t = Get d f tau)
    → v = Get d f ⟨nowI, dl_nowt⟩

/-- `Domain.kerml`'s own `GetBooleanChange` behavior, formalized 2026-08-21 at direct
request. `GetBooleanChange`'s real KerML declaration (`behavior GetBooleanChange :>
GetChange`) genuinely specializes `GetChange` -- its own `@Assert` formula is
`GetChange`'s, verbatim, with `e`/`b` in place of `f`/`v` (still via `Get`'s value
reading, not `GetP`, despite `e~BooleanEvaluation` -- `GetChangeToTrue`/
`GetChangeToFalse`, which do use the predicate reading, come later and aren't this
declaration). Defined directly in terms of `GetChange` rather than repeating its body,
mirroring that same specialization at the Lean level, not just the KerML one. -/
def GetBooleanChange (d : Occurrence) (e : Element) (tau : Time) (b : Set Item) : Prop :=
  GetChange d e tau b

/-- Opaque canonical `Set Item` values standing for the Boolean literals `true`/
`false` (the DSL's `true`/`false` elaborate to them), needed once `GetChangeToTrue`/
`GetChangeToFalse` compare `b` (inherited as `Set Item` from `GetBooleanChange`)
against a literal -- `Item` is fully opaque, with no internal true/false structure to
derive these from. Class-based, same batch/treatment as `Item` above -- bundled
together (like `Now`'s `now`/`now_nonneg`) since they're declared and used as a pair.

`trueItem_ne_falseItem` added 2026-09-24 (SFS.mm `ax-truefalse`).  Until then the
two were chosen independently, from the same trivial witness, and could coincide --
in which case `GetChangeToTrue` and `GetChangeToFalse` constrained `b` identically.
The model below witnesses the law with `{x}` and `∅` for some `x : Item`, which
`ItemT.item_nonempty` supplies; the values themselves stay opaque. -/
class BoolItems where
  trueItem : Set Item
  falseItem : Set Item
  trueItem_ne_falseItem : trueItem ≠ falseItem
export BoolItems (trueItem falseItem trueItem_ne_falseItem)

theorem boolItems_exist : ∃ t f : Set Item, t ≠ f :=
  let ⟨x⟩ := (item_nonempty : Nonempty Item)
  ⟨{x}, ∅, Set.singleton_ne_empty x⟩

noncomputable instance boolItemsModel : BoolItems where
  trueItem := Classical.choose boolItems_exist
  falseItem := Classical.choose (Classical.choose_spec boolItems_exist)
  trueItem_ne_falseItem := Classical.choose_spec (Classical.choose_spec boolItems_exist)

/-- The reals as items (2026-11-03):  `realItem r` is the data value `r`, distinct reals
distinct values (`ItemT.item_reals`).  Which items they are stays opaque.  An instant held as a
feature's value, `Domain::Instant` being a `Real`, is the item of its real number of seconds. -/
class RealItems where
  realItem : ℝ → Item
  realItem_injective : Function.Injective realItem
export RealItems (realItem realItem_injective)

noncomputable instance realItemsModel : RealItems :=
  ⟨Classical.choose item_reals, Classical.choose_spec item_reals⟩

/-- The integers as items (2026-11-02):  `intItem z` is the data value `z`, distinct integers
distinct values.  Since 2026-11-03 the real `z`'s item, KerML's `Integer` specializing `Real`.
Replaces `NumItems` (2026-10-22), whose `numItem n` had no law, so that `5 = 6` could not be
refuted and arithmetic on values had nothing to compute with. -/
noncomputable def intItem (z : ℤ) : Item := realItem z

theorem intItem_injective : Function.Injective intItem :=
  realItem_injective.comp Int.cast_injective

/-- Enumeration literals as value sets (2026-12-01):  `enumItem e l` is the value set of literal
`l` of the enumeration `e` (KerML's `enum def`, BLESS's `e'l`), the DSL's `LastAction::StartPriming`
or `iPCA_Types::LastAction::StartPriming`, as SysML names it.  Distinct
literals, or the same name in distinct enumerations, are distinct values (`enumItem_injective`);
which items they are stays opaque.  The enumeration is named without its package, as a formula
names it. -/
class EnumItems where
  enumItem : String → String → Set Item
  enumItem_injective : ∀ e l e' l', enumItem e l = enumItem e' l' → e = e' ∧ l = l'
export EnumItems (enumItem enumItem_injective)

/-- An injection of two names into the naturals, for `EnumItems`' model:  each name's
characters' codes, encoded. -/
def enumCode (e l : String) : ℕ :=
  Encodable.encode (e.toList.map Char.toNat, l.toList.map Char.toNat)

theorem enumCode_injective {e l e' l' : String} (h : enumCode e l = enumCode e' l') :
    e = e' ∧ l = l' := by
  have hc : Function.Injective Char.toNat := fun a b h =>
    Char.ext (UInt32.toNat_inj.mp h)
  have hs : Function.Injective String.toList := fun a b h => by
    simpa using congrArg String.ofList h
  have hp := Prod.ext_iff.mp (Encodable.encode_injective h)
  exact ⟨hs ((List.map_injective_iff.mpr hc) hp.1), hs ((List.map_injective_iff.mpr hc) hp.2)⟩

/-- `EnumItems` is consistent:  `{realItem (enumCode e l)}`. -/
theorem enumItems_nonempty : Nonempty EnumItems :=
  ⟨{ enumItem := fun e l => {realItem (enumCode e l)}
     enumItem_injective := fun e l e' l' h => by
       have := realItem_injective (Set.singleton_eq_singleton_iff.mp h)
       exact enumCode_injective (by exact_mod_cast this) }⟩

/-- Opaque (2026-12-07):  `Classical.choice` of the witness, as the other models' `Classical.choose`,
so that a proof can use only the class's laws, not the witness's values (a definitional
unfolding -- `tauto`'s, `unfold_projs`' -- would otherwise read `enumItem e l = {realItem (enumCode e l)}` and prove anything
from a literal's encoding). -/
noncomputable instance enumItemsModel : EnumItems := Classical.choice enumItems_nonempty

/-- The value set of the real `r`:  the single item `realItem r`. -/
def ofReal (r : ℝ) : Set Item := {realItem r}

theorem ofReal_injective : Function.Injective ofReal := fun _ _ h =>
  realItem_injective (Set.singleton_eq_singleton_iff.mp h)

/-- An instant's value set (2026-11-03):  a feature holding an instant (`Domain::Instant`, a
real number of seconds) has `ofReal t.val` as its value set.  So `I[[d::last_beat,now]] = now`
says `last_beat` holds the instant `now`. -/
def ofTime (t : Time) : Set Item := ofReal (seconds t)

/-- The instant a value set holds (2026-11-03), so that a feature's value can select the instant
at which a formula is evaluated:  `(n or p)@I[[d::last_beat,now]]`, `I[[d::f,I[[d::g,now]]]]`.
A value set holds only an instant's seconds (`ofTime`), so this is the first instant at those
seconds, microstep 0 (superdense time, 2026-11-09):  `instant(seconds(t))` when the value set
is `t`'s (`instantOf_ofTime`); otherwise, for a value set that is not an instant of the
timeline, `start`, about which nothing is meant.  A port event is observed in real time
(`portEvent_seconds`), so `p@I[[d::last_beat,now]]` does not depend on the microstep. -/
noncomputable def instantOf (a : Set Item) : Time :=
  open Classical in
  if h : ∃ t : Time, a = ofTime t then instant (seconds (Classical.choose h)) else start

/-- Two instants' value sets are the same when their seconds are. -/
theorem ofTime_eq_iff {t1 t2 : Time} : ofTime t1 = ofTime t2 ↔ seconds t1 = seconds t2 :=
  ⟨fun h => ofReal_injective h, fun h => congrArg ofReal h⟩

theorem instantOf_ofTime (t : Time) : instantOf (ofTime t) = instant (seconds t) := by
  have h : ∃ u : Time, ofTime t = ofTime u := ⟨t, rfl⟩
  rw [instantOf, dite_eq_left h, ofTime_eq_iff.mp (Classical.choose_spec h)]

theorem seconds_instantOf_ofTime (t : Time) : seconds (instantOf (ofTime t)) = seconds t := by
  rw [instantOf_ofTime]; exact seconds_instant (seconds_nonneg t) (seconds_le_now t)

/-- The real number a value set holds (2026-11-04), the inverse of `ofReal`, so that a `Real`
feature's value can take part in arithmetic on seconds:  `instant(seconds(now) -
realOf(I[[VVI::lrl_s,now]]))`.  The real `r` when the value set is `r`'s (`realOf_ofReal`);
otherwise 0, about which nothing is meant. -/
noncomputable def realOf (a : Set Item) : ℝ :=
  open Classical in if h : ∃ r : ℝ, a = ofReal r then Classical.choose h else 0

theorem realOf_ofReal (r : ℝ) : realOf (ofReal r) = r := by
  have h : ∃ u : ℝ, ofReal r = ofReal u := ⟨r, rfl⟩
  rw [realOf, dite_eq_left h]
  exact (ofReal_injective (Classical.choose_spec h)).symm

/-- An instant's value set holds its seconds. -/
theorem realOf_ofTime (t : Time) : realOf (ofTime t) = seconds t := realOf_ofReal (seconds t)

/-- The value set of the integer `z`:  the single item `intItem z`.  A feature whose value is
`z` at an instant has `{intItem z}` as its value set there. -/
def ofInt (z : ℤ) : Set Item := {intItem z}

theorem ofInt_eq_ofReal (z : ℤ) : ofInt z = ofReal z := rfl

/-- A numeral's value set, as `true`/`false` have theirs:  a proof-outline assertion compares a
feature's value with a number, `I[[A::a,now]] = 5` (`Hoare.kerml`'s Condition reading), so a
numeral at type `Set Item` is `numItem n`, the integer `n`'s value set.  Elsewhere a numeral is
still a number:  Lean picks this instance only where a `Set Item` is expected. -/
def numItem (n : ℕ) : Set Item := ofInt n

noncomputable instance (n : ℕ) : OfNat (Set Item) n := ⟨numItem n⟩

/-- `IsInt a z`:  the value set `a` is the integer `z`'s. -/
def IsInt (a : Set Item) (z : ℤ) : Prop := a = ofInt z

theorem ofInt_injective : Function.Injective ofInt := fun _ _ h =>
  intItem_injective (Set.singleton_eq_singleton_iff.mp h)

theorem isInt_ofInt {y z : ℤ} : IsInt (ofInt y) z ↔ y = z := ofInt_injective.eq_iff

/-- Integer arithmetic lifted to value sets:  the value set of `op m n` when `a` and `b` are the
integers `m` and `n`'s, otherwise empty (no value, as KerML's functions give for an operand that
is not a single integer). -/
def liftInt (op : ℤ → ℤ → ℤ) (a b : Set Item) : Set Item :=
  {x | ∃ m n, IsInt a m ∧ IsInt b n ∧ x = intItem (op m n)}

theorem liftInt_ofInt (op : ℤ → ℤ → ℤ) (m n : ℤ) : liftInt op (ofInt m) (ofInt n) = ofInt (op m n) := by
  ext x
  constructor
  · rintro ⟨m', n', hm, hn, h⟩
    rw [isInt_ofInt] at hm hn
    subst hm hn
    exact h
  · intro h
    exact ⟨m, n, isInt_ofInt.mpr rfl, isInt_ofInt.mpr rfl, h⟩

/-- `+`, `-`, `*` and unary `-` on values (2026-11-02), as `IntegerFunctions.kerml` defines them
on `Integer` (`@Lean`:  `Int.add`, `Int.sub`, `Int.mul`), and so on `Natural`
(`NaturalFunctions.kerml`'s `Nat.add`, `Nat.mul`, which agree with them on naturals).  `/` is
not given:  on integers it is rational division, and `div` is a separate function. -/
noncomputable instance : Add (Set Item) := ⟨liftInt Int.add⟩
noncomputable instance : Sub (Set Item) := ⟨liftInt Int.sub⟩
noncomputable instance : Mul (Set Item) := ⟨liftInt Int.mul⟩
noncomputable instance : Neg (Set Item) := ⟨fun a => liftInt (fun m _ => -m) a a⟩

theorem ofInt_add (m n : ℤ) : ofInt m + ofInt n = ofInt (m + n) := liftInt_ofInt _ m n
theorem ofInt_sub (m n : ℤ) : ofInt m - ofInt n = ofInt (m - n) := liftInt_ofInt _ m n
theorem ofInt_mul (m n : ℤ) : ofInt m * ofInt n = ofInt (m * n) := liftInt_ofInt _ m n
theorem ofInt_neg (m : ℤ) : -ofInt m = ofInt (-m) := liftInt_ofInt (fun m _ => -m) m m

/-- A value set read as a natural number, for a loop's bound (`Hoare::Measure`, natural-number
valued):  the integer's `Int.toNat` (`IntegerFunctions.kerml`'s `ToNatural`) when it is an
integer's value set, otherwise `0`. -/
noncomputable def valNat (a : Set Item) : ℕ :=
  open Classical in if h : ∃ z, IsInt a z then (Classical.choose h).toNat else 0

theorem valNat_ofInt (z : ℤ) : valNat (ofInt z) = z.toNat := by
  have h : ∃ y, IsInt (ofInt z) y := ⟨z, isInt_ofInt.mpr rfl⟩
  rw [valNat, dite_eq_left h, ← isInt_ofInt.mp (Classical.choose_spec h)]

/-- `<` and `<=` on values (2026-11-02), as `IntegerFunctions.kerml` defines them (`Int.decLt`,
`Int.decLe`):  both value sets are integers', and those integers compare.  Not `Set`'s own `<`
and `≤`, which are strict and plain inclusion. -/
def IntLt (a b : Set Item) : Prop := ∃ m n, IsInt a m ∧ IsInt b n ∧ m < n
def IntLe (a b : Set Item) : Prop := ∃ m n, IsInt a m ∧ IsInt b n ∧ m ≤ n

theorem intLt_ofInt {m n : ℤ} : IntLt (ofInt m) (ofInt n) ↔ m < n := by
  constructor
  · rintro ⟨m', n', hm, hn, h⟩
    rw [isInt_ofInt] at hm hn
    subst hm hn
    exact h
  · intro h
    exact ⟨m, n, isInt_ofInt.mpr rfl, isInt_ofInt.mpr rfl, h⟩
theorem intLe_ofInt {m n : ℤ} : IntLe (ofInt m) (ofInt n) ↔ m ≤ n := by
  constructor
  · rintro ⟨m', n', hm, hn, h⟩
    rw [isInt_ofInt] at hm hn
    subst hm hn
    exact h
  · intro h
    exact ⟨m, n, isInt_ofInt.mpr rfl, isInt_ofInt.mpr rfl, h⟩

/-- `Domain.kerml`'s own `GetChangeToTrue` behavior (`:> GetBooleanChange`). Uses
`GetP` (the predicate reading), not `Get`, since its own `@Assert` formula uses
`I[[d::e,tau]]` bare, not compared against anything -- matching `GetP`'s own doc note
that `GetChangeToTrue`/`GetChangeToFalse` are exactly the declarations that need it.
Does not wait if `d::e` is already true: unlike `GetBooleanChange`, there is no
"was stable, has changed" antecedent, just "holds now and didn't hold throughout
`[tau,now)`". -/
def GetChangeToTrue (d : Occurrence) (e : Element) (tau : Time) (b : Set Item) : Prop :=
  (GetP d e ⟨nowI, dl_nowt⟩ ∧ ∀ t ∈ Set.Ico tau (⟨nowI, dl_nowt⟩ : Time), ¬ GetP d e t)
    → b = trueItem

/-- `Domain.kerml`'s own `GetChangeToFalse` behavior, mirror of `GetChangeToTrue`. -/
def GetChangeToFalse (d : Occurrence) (e : Element) (tau : Time) (b : Set Item) : Prop :=
  (¬ GetP d e ⟨nowI, dl_nowt⟩ ∧ ∀ t ∈ Set.Ico tau (⟨nowI, dl_nowt⟩ : Time), GetP d e t)
    → b = falseItem

/-- `Chapter/KernelSemanticsChapter.tex` §3.1.5 `df-bl.changed`: redefined
2026-08-26 via the shared `ticks`, replacing the old unconditional
`axiom changed` + `changedIff` pair (which -- see the retired doc comment history
-- was close to vacuous for ordinary step-function `Occurrence`s: no `t2` ever
satisfied its three conditions jointly except when `t1` itself was a fresh
transition instant). `changed d t1` is now: among the ticks strictly before `t1`
where `d`'s value differs from `d t1`, take the greatest one (`Finset.max'` over a
finite, decidable set -- no infimum/supremum-of-a-continuum issue, unlike the old
formula's open-interval search), then report the *next* tick after it (the start
of `t1`'s own current, matching-`d t1` run); `0` if no such differing tick exists
(matching `df-bl.changed`'s own `t2=0` "hasn't changed before `t1`" case,
recovered here as a real consequence of the search coming up empty rather than a
separate disjunct). Total, no guard needed -- finiteness does all the work. -/
noncomputable def changed (d : Occurrence) (t1 : Time) : Time :=
  open Classical in
  let differing : Finset (Fin (tickCount + 1)) :=
    Finset.univ.filter fun i => (ticks i).val ≺ t1.val ∧ interpValAt d (ticks i) ≠ interpValAt d t1
  if h : differing.Nonempty then
    let i := differing.max' h
    if hlt : (i : ℕ) + 1 < tickCount + 1 then ticks ⟨i + 1, hlt⟩ else ⟨nowI, dl_nowt⟩
  else ⟨0, TIME_nonempty⟩

/-- Sanity check, not a full re-derivation of the old `changedIff`: if `d` never
differs from its own value at `t1` among any tick strictly before `t1`, `changed`
reports `0` -- `df-bl.changed`'s own "hasn't changed before `t1`" case, now a real
theorem rather than an axiomatized disjunct. -/
theorem changed_zero_of_no_diff {d : Occurrence} {t1 : Time}
    (h : ∀ i : Fin (tickCount + 1), (ticks i).val ≺ t1.val → interpValAt d (ticks i) = interpValAt d t1) :
    changed d t1 = ⟨0, TIME_nonempty⟩ := by
  unfold changed
  rw [dite_eq_right]
  simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff]
  exact fun i _ hcond => hcond.2 (h i hcond.1)

/-! ## `Lean4SFS/Assert.lean` name-compatibility aliases

Real `@Assert{n="..."}` names in `sysml.library/**/*.kerml` use the full KerML
predicate name; this file's Mereology section, closer to `SFS.mm`'s own more compact
naming, dropped the `Part`/`Atomic` prefix for three of them. Aliased here (not
renamed above) so `Assert.lean`'s elaborator can resolve formula bodies that cite the
KerML name directly, without disturbing this file's own established names or their
citations elsewhere. `Location`'s own `@Assert` formula uses infix `L` on an
`Occurrence` subject -- the *argument-type* half of the old mismatch (`Location` was
`Part → Region → Prop`) is gone as of the 2026-08-21 `Part`-retirement above
(`Location : Occurrence → Region → Prop`), confirmed via a real build, but the
formula still fails for two independent, unrelated reasons: no `abbrev L :=
Location` exists (the infix operator name `L` itself is unresolved), and `LFU`/
`LIN`/`EXPNS`/`APAR` call `Location(x)` as a *one-argument* function, but `Location`
is a genuine *two-argument* relation here (same one-arg-vs-two-arg mismatch already
documented for `RegionSurface`/`RegionFilm`/`RegionInterior`) -- see `Assert.lean`'s
own note. -/

/-! ## Hoare triples over timelines (2026-10-18)

BLESS treats every behavior as a Hoare triple `<<P>> S <<Q>>`, defines each construct by an
axiom or inference rule, and reduces triples *backwards* until only atomic actions remain, then
reduces each atomic action to an implication (`<<P>> v:=e <<Q>>` to `P -> WP(v:=e,Q)`).
These are the SFS counterparts, used by `SFS library/Hoare.kerml` and by the reduction rules
(`@Assert{k=AssertKind::rule; ...}`) on each action definition in `Systems Library/Actions.sysml`.

An assertion is a `Condition`: what is true at an instant.  A triple relates an action's
`birth` (its `start`) to its `effectiveEnd` (its `done`).  Successions are assumed immediate
(`Immediate`):  the later action starts at the tick `next` after the earlier one is done, with
nothing in between.  An assertion on a succession is the earlier action's postcondition; that it
still holds when the later action starts is a premise, `Carry` (true of an assertion about
feature values, since nothing happens in between; not of one about the time itself, such as a
deadline).  Concurrent
actions (parallel branches between a fork and a join) are supported when disjoint, as BLESS's
concurrent composition (&) is (2026-12-07, `triple_fork_join`):  no branch writes a feature that
another reads or writes, so each branch's assertions carry across the others' steps
(`ReadsOnly`, `carry_of_readsOnly`);  branches sharing features are not.  An action's frame
(`Frame`, `Unchanged`, `UnchangedExcept`) is what it is part of in its context, `Context a`
(KerML `this`):  the part owning it, or else the top-level action or state machine it belongs to,
with the actions and state machines around it; state machines and actions in other parts may
operate freely.

Each `triple_*` theorem below is the soundness of one reduction rule: its non-`Triple`
hypotheses named `hsem`/`h...` with a `birth`/`effectiveEnd` shape are the action's semantics
(facts true of every performance of that action definition); the others are the premises the
rule leaves to be proved. -/

/-- An assertion: a proposition about the state at an instant. -/
abbrev Condition := TProp

/-- `<<P>> a <<Q>>`: if `P` holds when `a` starts, `Q` holds when `a` is done. -/
def Triple (P : Condition) (a : Occurrence) (Q : Condition) : Prop :=
  P (birth a) → Q (effectiveEnd a)

/-- Weakest precondition of `Q` for `a`: at instant `t`, if `a` starts at `t` then `Q` holds when
`a` is done. -/
def WP (a : Occurrence) (Q : Condition) : Condition :=
  fun t => birth a = t → Q (effectiveEnd a)

/-- `Occurrences.kerml`'s `this`:  the context occurrence within which `a` takes place --
the part owning it (`Parts.sysml`'s `ownedActions::this`, `Objects.kerml`'s
`ownedPerformances::this`), otherwise the top-level action or state machine it is a
subperformance of (`Performances.kerml`'s `subperformances::this`), otherwise `a` itself.
Opaque, like `featureAccess`:  `Hoare.kerml`'s `Context` states what it is. -/
class ContextFn where
  Context : Occurrence → Occurrence
export ContextFn (Context)
noncomputable instance contextModel : ContextFn :=
  ⟨Classical.choose (⟨fun a => a, trivial⟩ : ∃ _ : Occurrence → Occurrence, True)⟩

/-- `RunTimeServices.kerml`'s `changes`:  `a` is one of the performances that change what buffer `b`
holds (its puts, gets, evictions, and removals by take).  Primitive, like `HasSuccession`:  which
steps a buffer has is the library's structure. -/
class BufferChangeFn where
  IsChangeOf : Occurrence → Occurrence → Prop
export BufferChangeFn (IsChangeOf)
noncomputable instance bufferChangeModel : BufferChangeFn :=
  Classical.choice ⟨⟨fun _ _ => False⟩⟩

/-- `RunTimeServices::Buffer`'s `OneAtATime`:  the changes of one buffer do not overlap. -/
def OneAtATime (self : Occurrence) : Prop :=
  ∀ a : Occurrence, IsChangeOf a self → ∀ b : Occurrence, IsChangeOf b self →
    a = b ∨ precedes a b ∨ precedes b a

/-- During `a`, no feature changes value of what `a` is part of in its context (`Context a`, KerML
`this`):  the context itself and the actions and state machines around `a`, including features
they own.  `a`'s own parameters and the steps it is made of do change (2026-12-31:  until then they
were covered, so no send, accept or assignment could satisfy it), and the features of other actions
going on meanwhile, and of occurrences in other contexts -- other parts, subparts included, and
buffer objects -- may. -/
def Unchanged (a : Occurrence) : Prop :=
  ∀ (o : Occurrence) (g : Element), Context o = Context a ∧ PartOf a o →
    Get o g (effectiveEnd a) = Get o g (birth a)

/-- `Unchanged`, but that `x`, which a feature may have had, it need not have any more:  the frame of sending
`x` (`Hoare::UnchangedBut`, 2027-01-02). -/
def UnchangedBut (a : Occurrence) (x : Item) : Prop :=
  ∀ (o : Occurrence) (g : Element) (v : Item), Context o = Context a ∧ PartOf a o ∧ ¬ v = x →
    (v ∈ Get o g (effectiveEnd a) ↔ v ∈ Get o g (birth a))

/-- What changes nothing changes nothing but `x`. -/
theorem Unchanged.but {a : Occurrence} (h : Unchanged a) (x : Item) : UnchangedBut a x :=
  fun o g _ ⟨hc, hp, _⟩ => by rw [h o g ⟨hc, hp⟩]

/-- And if no feature had `x`, or has it after, as none of the sender's has a copy just made, that is all. -/
theorem UnchangedBut.unchanged {a : Occurrence} {x : Item} (h : UnchangedBut a x)
    (hx : ∀ (o : Occurrence) (g : Element), x ∉ Get o g (birth a) ∧ x ∉ Get o g (effectiveEnd a)) : Unchanged a := by
  intro o g ⟨hc, hp⟩
  ext v
  by_cases hv : v = x
  · subst hv; exact ⟨fun hm => absurd hm (hx o g).2, fun hm => absurd hm (hx o g).1⟩
  · exact h o g v ⟨hc, hp, hv⟩

/-- `Unchanged` except for `x` and its parts (`PartOf`):  the frame of terminating `x`, which ends
it and, with it, the suboccurrences still in it (`Occurrences.kerml`'s `suboccurrencesEnd`).
`destroy` takes `x` out of no group, so no other feature changes. -/
def UnchangedExcept (a x : Occurrence) : Prop :=
  ∀ (o : Occurrence) (g : Element), Context o = Context a ∧ ¬ (o = x ∨ PartOf o x) ∧ PartOf a o →
    Get o g (effectiveEnd a) = Get o g (birth a)

/-- During `a`, no feature of what `a` is part of in its context changes value except feature
`f` of `d` (the frame of an assignment).  Occurrences in other contexts may change freely. -/
def Frame (a d : Occurrence) (f : Element) : Prop :=
  ∀ (o : Occurrence) (g : Element), Context o = Context a ∧ ¬ (o = d ∧ g = f) ∧ PartOf a o →
    Get o g (effectiveEnd a) = Get o g (birth a)

/-- Immediate succession `first a then b`:  `b` starts at the tick `next` after `a` is done,
with nothing in between. -/
def Immediate (a b : Occurrence) : Prop :=
  next (effectiveEnd a) (birth b)

/-- `Hoare::HasSuccession` (2026-11-09):  `s` owns a succession `first a then b` -- one written in
its body, `then b` after `a` included.  Primitive, like `PortEvent`:  which successions a model has
is its structure, read from the model, not derived.  Its law is what a succession asserts,
`HappensBefore`:  `a` precedes `b` (`hasSuccession_precedes`).  A short-form `then` cannot be typed
`HJB`, so `FlatStates`' transitions assert instead that every succession their effect owns is
immediate (`EffectImmediate`). -/
class SuccessionFn where
  HasSuccession : Occurrence → Occurrence → Occurrence → Prop
  hasSuccession_precedes : ∀ {s a b : Occurrence}, HasSuccession s a b → precedes a b
export SuccessionFn (HasSuccession hasSuccession_precedes)
/-- Opaque (2026-12-07):  `Classical.choice` of the witness, as the other models' `Classical.choose`,
so that a proof can use only the class's laws, not the witness's values (a definitional
unfolding -- `tauto`'s, `unfold_projs`' -- would otherwise read `HasSuccession = False` and prove anything
from any succession). -/
noncomputable instance successionModel : SuccessionFn :=
  Classical.choice ⟨⟨fun _ _ _ => False, fun h => h.elim⟩⟩

/-- `Hoare::EventPortAssertion` (2026-11-10):  `M` is the assertion on event port `p`, BLESS's
`M(p)` -- `p` is typed by a specialization of `IPI::EventPort`, and `M` is the conjunction of its
guaranties, the `@Assert{k=AssertKind::guaranty}`s on it.  Primitive, like `HasSuccession`:  read from the model.  A send via
`p` must establish `M` (`triple_send_event_port`). -/
class EventPortAssertionFn where
  EventPortAssertion : Occurrence → Condition → Prop
export EventPortAssertionFn (EventPortAssertion)
/-- Opaque (2026-12-07):  `Classical.choice` of the witness, as the other models' `Classical.choose`,
so that a proof can use only the class's laws, not the witness's values (a definitional
unfolding -- `tauto`'s, `unfold_projs`' -- would otherwise read `EventPortAssertion = False` and prove anything
from a port's guaranty). -/
noncomputable instance eventPortAssertionModel : EventPortAssertionFn :=
  Classical.choice ⟨⟨fun _ _ => False⟩⟩

/-- `Hoare::OwnPort` (2027-01-01):  `p` is a port of something `a` is in, the part `a` is performed by
or an action around it, a feature group's members included, but not a port of a subpart.  A send via it names no receiver
(`SendReceiverSemantics`) and is done when its payload is loaded (`SendViaPortSemantics`).  Primitive, like
`HasSuccession`:  read from the model.  Its law:  it is part of that context (`ownPort_partOf`). -/
class OwnPortFn where
  OwnPort : Occurrence → Occurrence → Prop
  ownPort_partOf : ∀ {p a : Occurrence}, OwnPort p a → PartOf p (Context a)
export OwnPortFn (OwnPort ownPort_partOf)
/-- Opaque, as `eventPortAssertionModel`:  a proof can use only the class's law. -/
noncomputable instance ownPortModel : OwnPortFn :=
  Classical.choice ⟨⟨fun _ _ => False, fun h => h.elim⟩⟩

/-- `FlatStates::InitialState`'s `InitialSemantics` (2026-12-31):  it is entered at `start`. -/
def InitialSemantics (s : Occurrence) : Prop := birth s = start

/-- `FlatStates`' `EffectImmediate`:  every succession `s` owns is immediate. -/
def EffectImmediate (s : Occurrence) : Prop :=
  ∀ a b : Occurrence, HasSuccession s a b → Immediate a b

/-- A succession of an effect whose successions are immediate is immediate. -/
theorem immediate_of_hasSuccession {s a b : Occurrence} (h : EffectImmediate s)
    (hs : HasSuccession s a b) : Immediate a b := h a b hs

/-- Across the immediate succession from `a` to `b`, assertion `R` still holds:  true when `a` is
done, true when `b` starts. -/
def Carry (R : Condition) (a b : Occurrence) : Prop :=
  R (effectiveEnd a) → R (birth b)

/-- Across the immediate succession from `a`'s test -- an `if`'s `ifTest` or a transition's
`guard`, evaluated instantaneously when `a` starts -- to `b`, assertion `R` still holds:  true
when `a` starts, true when `b` starts (the tick `next` after). -/
def CarryTest (R : Condition) (a b : Occurrence) : Prop :=
  R (birth a) → R (birth b)

/-- `Hoare::Negligible` (superdense time, 2026-11-09):  `a` takes negligible time, starting and
done at the same seconds, so it takes only microsteps.  A transition (`FlatStates::Transition`,
`DispatchTransition`) is negligible, and so is an execution state:  real time advances only while
waiting, in a complete state.  Everything within a negligible occurrence -- the subactions of a
transition's effect, the immediate successions between them -- is at those same seconds
(`seconds_eq_of_within`, `negligible_within`, `negligible_step`). -/
def Negligible (a : Occurrence) : Prop := seconds (birth a) = seconds (effectiveEnd a)

/-- `Hoare::Microstep` (superdense time, 2026-11-09):  the step from `a` done to `b` started
takes no real time, `b` starting at the seconds `a` is done.  A transition's step into its target
state is one (`FlatStates`' `EntrySemantics`). -/
def Microstep (a b : Occurrence) : Prop := seconds (effectiveEnd a) = seconds (birth b)

/-- Across a microstep, an instant held in a feature compares with `now` as before:
`I[[d::f,now]] = now` compares seconds (`ofTime`). -/
theorem ofTime_microstep {a b : Occurrence} (h : Microstep a b) :
    ofTime (effectiveEnd a) = ofTime (birth b) := ofTime_eq_iff.mpr h

/-- Every instant from a negligible occurrence's start until it is done is at its seconds. -/
theorem seconds_eq_of_within {a : Occurrence} (h : Negligible a) {u : Time}
    (h1 : (birth a).val ≼ u.val) (h2 : u.val ≼ (effectiveEnd a).val) :
    seconds u = seconds (birth a) :=
  le_antisymm (h ▸ seconds_le_of_le h2) (seconds_le_of_le h1)

/-- `Hoare::NegligibleWithin`:  an occurrence within a negligible one -- starting and done while
it is going on, as the subactions of a transition's effect are -- is negligible, at its seconds. -/
theorem negligible_within {a b : Occurrence} (h : Negligible a)
    (hb1 : (birth a).val ≼ (birth b).val) (hb2 : (birth b).val ≼ (effectiveEnd a).val)
    (he1 : (birth a).val ≼ (effectiveEnd b).val) (he2 : (effectiveEnd b).val ≼ (effectiveEnd a).val) :
    Negligible b ∧ seconds (birth b) = seconds (birth a) :=
  ⟨(seconds_eq_of_within h hb1 hb2).trans (seconds_eq_of_within h he1 he2).symm,
    seconds_eq_of_within h hb1 hb2⟩

/-- `Hoare::NegligibleStep`:  within a negligible `s`, a step from `a` done to `b` started -- an
immediate succession `first a then b` in a transition's effect -- is a microstep:  the seconds do
not change. -/
theorem negligible_step {s a b : Occurrence} (h : Negligible s)
    (ha1 : (birth s).val ≼ (effectiveEnd a).val) (ha2 : (effectiveEnd a).val ≼ (effectiveEnd s).val)
    (hb1 : (birth s).val ≼ (birth b).val) (hb2 : (birth b).val ≼ (effectiveEnd s).val) :
    seconds (effectiveEnd a) = seconds (birth b) :=
  (seconds_eq_of_within h ha1 ha2).trans (seconds_eq_of_within h hb1 hb2).symm

/-- `<<P>> a <<Q>>` iff `P -> WP(a,Q)` at every instant. -/
theorem triple_iff_wp {P Q : Condition} {a : Occurrence} :
    Triple P a Q ↔ ∀ t, P t → WP a Q t := by
  constructor
  · intro h t hP hb
    subst hb
    exact h hP
  · intro h hP
    exact h _ hP rfl

/-- Consequence: strengthen the precondition, weaken the postcondition.  Also the rule for an
action carrying its own `pre`/`post` assertions, and for performing an action whose definition
has been proved against its `pre`/`post`. -/
theorem triple_consequence {P P₁ Q₁ Q : Condition} {a : Occurrence}
    (hpre : ∀ t, P t → P₁ t) (h : Triple P₁ a Q₁) (hpost : ∀ t, Q₁ t → Q t) :
    Triple P a Q :=
  fun hP => hpost _ (h (hpre _ hP))

/-- Sequential composition `first a₁ then a₂` inside `s`, the succession asserting `R`, which
carries across it. -/
theorem triple_seq {P R Q : Condition} {a₁ a₂ s : Occurrence}
    (hb : birth a₁ = birth s) (he : effectiveEnd a₂ = effectiveEnd s)
    (h₁ : Triple P a₁ R) (hc : Carry R a₁ a₂) (h₂ : Triple R a₂ Q) :
    Triple P s Q := by
  intro hP
  rw [← he]
  exact h₂ (hc (h₁ (by rw [hb]; exact hP)))

/-- From `s`'s start to its first subaction `a`, `first start then a`:  `R` still holds when `a`
starts the tick after `s` does. -/
def CarryStart (R : Condition) (s a : Occurrence) : Prop :=
  R (birth s) → R (birth a)

/-- From `s`'s last subaction `a` to `s`'s done, `first a then done`:  `R` still holds when `s` is
done the tick after `a` is. -/
def CarryDone (R : Condition) (a s : Occurrence) : Prop :=
  R (effectiveEnd a) → R (effectiveEnd s)

/-- `<<P>> a ... b <<Q>>`:  a chain of actions in immediate succession from `a` to `b`; if `P`
holds when `a` starts, `Q` holds when `b` is done. -/
def Span (P : Condition) (a b : Occurrence) (Q : Condition) : Prop :=
  P (birth a) → Q (effectiveEnd b)

/-- A single action is a span. -/
theorem span_one {P Q : Condition} {a : Occurrence} (h : Triple P a Q) : Span P a a Q := h

/-- A span extends across a succession asserting `R`, which carries across it, to the next
action. -/
theorem span_step {P R Q : Condition} {a₁ a₂ a₃ : Occurrence}
    (h₁ : Span P a₁ a₂ R) (hc : Carry R a₂ a₃) (h₂ : Triple R a₃ Q) : Span P a₁ a₃ Q :=
  fun hP => h₂ (hc (h₁ hP))

/-- Rule `Sequence`:  a body `first start then a₁ then ... then a₂ then done` of subactions in
immediate succession.  `P` carries from `s`'s start to `a₁`'s (`CarryStart`), the chain from `a₁`
to `a₂` is a `Span`, and `Q` carries from `a₂`'s done to `s`'s (`CarryDone`).  `triple_seq`'s
`birth a₁ = birth s` and `effectiveEnd a₂ = effectiveEnd s` cannot hold with immediate
successions from `start` and to `done`, which put a tick between them. -/
theorem triple_sequence {P Q : Condition} {a₁ a₂ s : Occurrence}
    (hs : CarryStart P s a₁) (h : Span P a₁ a₂ Q) (hd : CarryDone Q a₂ s) : Triple P s Q :=
  fun hP => hd (h (hs hP))

/-- The old `Sequence` is the special case in which `a₁` starts with `s` and `a₂` ends with it. -/
theorem triple_seq_of_sequence {P R Q : Condition} {a₁ a₂ s : Occurrence}
    (hb : birth a₁ = birth s) (he : effectiveEnd a₂ = effectiveEnd s)
    (h₁ : Triple P a₁ R) (hc : Carry R a₁ a₂) (h₂ : Triple R a₂ Q) : Triple P s Q :=
  triple_sequence (fun h => hb ▸ h) (span_step (span_one h₁) hc h₂) (fun h => he ▸ h)

/-! ### Disjoint concurrency:  fork and join (2026-12-07)

BLESS's concurrent composition `S1 & ... & Sn` is SysML's fork and join with the `Si` its
branches, and BLESS's Concurrent Composition Rule is `triple_fork_join`:  `P` implies each
branch's precondition `Pb i`, each branch is a triple `<<Pb i>> b i <<Qb i>>`, and `F` -- what of
`P` no branch writes -- and the branches' postconditions imply `Q`.  The branches being disjoint
(no branch writes a feature, or sends via a port, that another reads, writes or sends via), each
branch's assertions read only features the others leave as they are (`ReadsOnly`), so whatever
the others do meanwhile, `Pb i` still holds when `b i` starts (`CarryBranch`), `Qb i` when the
fork is done (`CarryFrame`), and `F` from its start to its done (`CarryThrough`):  like `Carry`
on a succession, these are the premises disjointness discharges, not obligations
(`carry_of_readsOnly`).  The interleaving of the branches' microsteps does not matter:  they are
all at the effect's seconds (`Negligible`). -/

/-- From a fork's start to its branch `b`'s:  `R`, true when `s` starts, still holds when `b` does. -/
def CarryBranch (R : Condition) (s b : Occurrence) : Prop := R (birth s) → R (birth b)

/-- From a fork's branch `b` done to the fork's done (its join):  `R`, true when `b` is done, still
holds when `s` is. -/
def CarryFrame (R : Condition) (b s : Occurrence) : Prop := R (effectiveEnd b) → R (effectiveEnd s)

/-- Across all of `s`:  `R`, true when `s` starts, still holds when it is done. -/
def CarryThrough (R : Condition) (s : Occurrence) : Prop := R (birth s) → R (effectiveEnd s)

/-- `R` reads only the features `F` (pairs of an occurrence and a feature of it) and the seconds:
at two instants at the same seconds where each of `F` has the same value, `R` at the one gives `R`
at the other.  A port event is observed in real time (`portEvent_seconds`), so `p@now` reads only
the seconds. -/
def ReadsOnly (R : Condition) (F : Set (Occurrence × Element)) : Prop :=
  ∀ u v : Time, seconds u = seconds v → (∀ p ∈ F, Get p.1 p.2 u = Get p.1 p.2 v) → R u → R v

/-- Disjointness discharges a carry:  `R` reading only features `F` that nothing changes between
`u` and `v` -- no other branch writes them, and each branch changes only its own (its frame) --
at the same seconds, `R` at `u` gives `R` at `v`. -/
theorem carry_of_readsOnly {R : Condition} {F : Set (Occurrence × Element)} {u v : Time}
    (hR : ReadsOnly R F) (hs : seconds u = seconds v)
    (hF : ∀ p ∈ F, Get p.1 p.2 u = Get p.1 p.2 v) : R u → R v :=
  hR u v hs hF

/-- Rule `ForkJoin` (BLESS's Concurrent Composition Rule):  a fork and its join `s` with disjoint
branches `b 0, ..., b (n-1)`.  `hpre`, `htri` and `hpost` are the obligations; `hstart`, `hend`
and `hcarry` the carries disjointness discharges (`carry_of_readsOnly`). -/
theorem triple_fork_join {n : ℕ} {P F Q : Condition} {s : Occurrence}
    {b : Fin n → Occurrence} {Pb Qb : Fin n → Condition}
    (hpre : ∀ i t, P t → Pb i t)
    (hstart : ∀ i, CarryBranch (Pb i) s (b i))
    (htri : ∀ i, Triple (Pb i) (b i) (Qb i))
    (hend : ∀ i, CarryFrame (Qb i) (b i) s)
    (hframe : ∀ t, P t → F t) (hcarry : CarryThrough F s)
    (hpost : ∀ t, F t ∧ (∀ i, Qb i t) → Q t) : Triple P s Q :=
  fun hP => hpost _ ⟨hcarry (hframe _ hP),
    fun i => hend i (htri i (hstart i (hpre i _ hP)))⟩

/-- `ControlAction`'s semantics (Actions.sysml `ControlSemantics`):  a control node is
instantaneous (`start = done`) and changes nothing in its context. -/
def ControlSemantics (a : Occurrence) : Prop := birth a = effectiveEnd a ∧ Unchanged a

/-- `DecisionAction`'s rule `DecisionEnabled`:  the decision's precondition `P` implies the
disjunction `G` of its outgoing guards (`tor(G1,...,Gn)`), so some branch is enabled whenever
the decision is reached -- BLESS's requirement of an execution state (Serban's theorem).  An
obligation, not a triple:  each branch is then a `DecisionTransitionAction`
(`triple_guarded`). -/
def DecisionEnabled (P G : Condition) : Prop := ∀ t, P t → G t

/-- An instantaneous action (a control node: `start = done`) reduces to an implication. -/
theorem triple_instantaneous {P Q : Condition} {a : Occurrence}
    (hsem : ControlSemantics a) (h : ∀ t, P t → Q t) :
    Triple P a Q := by
  intro hP
  rw [← hsem.1]
  exact h _ hP

/-- An atomic action whose semantics `S` relates its start and done states (assignment, send,
accept, terminate) reduces to the implication `P ∧ S → Q`, i.e. `P -> WP(a,Q)`. -/
theorem triple_atomic {P Q : Condition} {a : Occurrence} {S : Prop}
    (hsem : S) (h : P (birth a) ∧ S → Q (effectiveEnd a)) :
    Triple P a Q :=
  fun hP => h ⟨hP, hsem⟩

/-! The four atomic actions of `Actions.sysml`, each `triple_atomic` with its own semantics `S`
(the action definition's semantics `@Assert`, named the same), so that each rule's `t=` names a
theorem whose statement is that rule. -/

/-- `SendAction`'s semantics:  when its `loadOutgoingBuffer`, `load`, is done, the payload is held in
the sender's own `outgoingBuffer` (its `element`), as BLESS's port output `p!(e)` leaves `e` on the
port, and when `a` is done nothing in its context (`Context a`) has changed.  Not "when `a` is done" of
both (2026-12-31):  a send to a receiver is done when its transfer is, and another send may have
replaced the payload in the buffer by then.  Nothing is said of the receiver:  it is
usually another part, which may already have taken the payload out of its `incomingBuffer`. -/
def SendSemantics (a load sender : Occurrence) (outgoingBuffer element : Element)
    (payload : Item) : Prop :=
  payload ∈ GetIn sender outgoingBuffer element (effectiveEnd load) ∧ UnchangedBut a payload

/-- Sending a virtual thing changes nothing in the sender's context:  what is sent is a copy. -/
def SendVirtualSemantics (a sent : Occurrence) : Prop := Virtual sent → Unchanged a

/-- A physical thing is sent only by what has it. -/
def SendHolds (a sent : Occurrence) : Prop := Physical sent → Holds (Context a) sent (birth a)

/-- What is waiting in a buffer, or being moved, cannot be sent, unless by that itself. -/
theorem not_sent_twice {a b p : Occurrence} (hp : Physical p) (hb : b ≠ Context a)
    (hold : Holds b p (birth a)) : ¬ SendHolds a p :=
  fun h => hb (one_holder hold (h hp))

/-- `Tangibility::OwnFeature`:  `f` is a feature the types of `v` give it.  Primitive:  read from the model. -/
class OwnFeatureFn where
  OwnFeature : Occurrence → Element → Prop
export OwnFeatureFn (OwnFeature)
noncomputable instance ownFeatureModel : OwnFeatureFn := Classical.choice ⟨⟨fun _ _ => False⟩⟩

/-- `Tangibility::copy`:  `c` is another thing than `v`, and has at `t` what `v` has of the features its types give it. -/
def CopyOf (c v : Occurrence) (t : Time) : Prop :=
  ¬ c = v ∧ ∀ f : Element, OwnFeature v f → Get c f t = Get v f t

/-- `Hoare::ThingChanged`:  what has the feature assignment `a` assigns.  Primitive:  read from the model. -/
class ThingChangedFn where
  ThingChanged : Occurrence → Occurrence
export ThingChangedFn (ThingChanged)
noncomputable instance thingChangedModel : ThingChangedFn := Classical.choice ⟨⟨id⟩⟩

/-- A physical thing is changed only by what has it, or is it. -/
def ChangesWhatItHas (a : Occurrence) : Prop :=
  Physical (ThingChanged a) → ThingChanged a = Context a ∨ Has (Context a) (ThingChanged a) (birth a)

/-- So while a buffer or a transfer, `b`, has it, which is not physical and assigns nothing, no assignment changes it
but its own:  a physical payload does not change on its way. -/
theorem unchanged_on_its_way {a b p : Occurrence} (h : ChangesWhatItHas a) (hp : Physical p) (hb : ¬ Physical b)
    (hold : Holds b p (birth a)) (hba : b ≠ Context a) (hown : p ≠ Context a) : ThingChanged a ≠ p := by
  intro e
  rcases h (e ▸ hp) with h | h
  · exact hown (e ▸ h)
  · exact hba (has_of_holds hb hold (e ▸ h)).symm

/-- `AcceptMessageAction`'s semantics:  at some instant while `a` is performed -- after any
wait -- the payload is among the contents (`elements`) of the receiver's `incomingBuffer`, and
nothing in its context changes.  It need not be there when `a` starts.  That it is then removed
is not stated:  other parts may put an equal item into the buffer meanwhile. -/
def AcceptSemantics (a receiver : Occurrence) (incomingBuffer elements : Element)
    (payload : Item) : Prop :=
  (∃ t : Time, birth a ≤ t ∧ t ≤ effectiveEnd a ∧ payload ∈ GetIn receiver incomingBuffer elements t)
    ∧ Unchanged a

/-- `TerminateAction`'s semantics:  the terminated occurrence has ended by the time `a` is done,
and nothing in its context changes but the terminated occurrence and its parts. -/
def TerminateSemantics (a terminatedOccurrence : Occurrence) : Prop :=
  effectiveEnd terminatedOccurrence ≤ effectiveEnd a ∧ UnchangedExcept a terminatedOccurrence

/-- `AssignmentAction`'s semantics:  when `a` is done, feature `f` of `target` has the
`replacementValues`, and nothing else in its context has changed. -/
def AssignmentSemantics (a target : Occurrence) (f : Element) (replacementValues : Set Item) :
    Prop :=
  Get target f (effectiveEnd a) = replacementValues ∧ Frame a target f

/-- Rule `Send`:  `<<P>> send payload to receiver <<Q>>` reduces to `P ∧ SendSemantics → Q`. -/
theorem triple_send {P Q : Condition} {a load sender : Occurrence} {outgoingBuffer element : Element}
    {payload : Item} (hsem : SendSemantics a load sender outgoingBuffer element payload)
    (h : P (birth a) ∧ SendSemantics a load sender outgoingBuffer element payload →
      Q (effectiveEnd a)) :
    Triple P a Q :=
  triple_atomic hsem h

/-- Rule `SendEventPort`:  a send via an event port `sender` with assertion `M`
(`EventPortAssertion`) reduces as `Send` does, and besides its precondition must imply `M`, BLESS's
port output `<<A>> -> <<M(p)>>`.  That premise is what a receiver relies on, not what the triple
needs, so the triple's soundness is `triple_send`'s. -/
theorem triple_send_event_port {P Q M : Condition} {a load sender : Occurrence}
    {outgoingBuffer element : Element} {payload : Item}
    (_hport : EventPortAssertion sender M) (_hpm : ∀ t, P t → M t)
    (hsem : SendSemantics a load sender outgoingBuffer element payload)
    (h : P (birth a) ∧ SendSemantics a load sender outgoingBuffer element payload →
      Q (effectiveEnd a)) :
    Triple P a Q :=
  triple_send hsem h

/-- Rule `Accept`:  `<<P>> accept payload via receiver <<Q>>` reduces to
`P ∧ AcceptSemantics → Q`. -/
theorem triple_accept {P Q : Condition} {a receiver : Occurrence}
    {incomingBuffer elements : Element} {payload : Item}
    (hsem : AcceptSemantics a receiver incomingBuffer elements payload)
    (h : P (birth a) ∧ AcceptSemantics a receiver incomingBuffer elements payload →
      Q (effectiveEnd a)) :
    Triple P a Q :=
  triple_atomic hsem h

/-- Rule `Terminate`:  `<<P>> terminate o <<Q>>` reduces to `P ∧ TerminateSemantics → Q`. -/
theorem triple_terminate {P Q : Condition} {a terminatedOccurrence : Occurrence}
    (hsem : TerminateSemantics a terminatedOccurrence)
    (h : P (birth a) ∧ TerminateSemantics a terminatedOccurrence → Q (effectiveEnd a)) :
    Triple P a Q :=
  triple_atomic hsem h

/-- A value set, what `I[[d::f,t]]` denotes:  an assignment's `replacementValues` in a
formula (`v~Values`). -/
abbrev Values := Set Item

/-- BLESS's substitution `Q|^{d::f}_v`, read over timelines:  `Q` holds at every instant at which
what `a` is part of in its context has its values at `t`, except that `d::f` is `v`.  For an
assignment `a` of `v` to `d::f` it is the weakest precondition `WP(d::f := v, Q)`:  true when `a`
starts, it guarantees `Q` when `a` is done (`subst_wp`).  A `Condition` is any proposition about an
instant, so `Q` cannot be rewritten syntactically; instead `Q` is evaluated at the instant whose
state is the substituted one, which for a performed assignment is the instant it is done. -/
def Subst (Q : Condition) (a d : Occurrence) (f : Element) (v : Values) (t : Time) : Prop :=
  ∀ t2 : Time, (∀ (o : Occurrence) (g : Element), Context o = Context a →
    ((o = d ∧ g = f) → Get o g t2 = v) ∧
    (¬ (o = d ∧ g = f) ∧ PartOf a o → Get o g t2 = Get o g t)) → Q t2

/-- The substitution is a precondition for `Q`:  with `AssignmentSemantics`, `Subst` at `a`'s start
gives `Q` when `a` is done, i.e. `Subst Q ⊆ WP a Q`. -/
theorem subst_wp {Q : Condition} {a d : Occurrence} {f : Element} {v : Values}
    (hsem : AssignmentSemantics a d f v) (t : Time) (h : Subst Q a d f v t) : WP a Q t := by
  intro hb
  subst hb
  obtain ⟨hv, hfr⟩ := hsem
  apply h (effectiveEnd a)
  intro o g hctx
  refine ⟨?_, fun hne => hfr o g ⟨hctx, hne⟩⟩
  rintro ⟨rfl, rfl⟩
  exact hv

/-- Rule `Assignment`, BLESS's assignment axiom:  `<<P>> target::f := replacementValues <<Q>>`
reduces to `P -> Q|^{target::f}_{replacementValues}`, i.e. `P -> WP(target::f :=
replacementValues, Q)` with the weakest precondition the substitution (`Subst`).
`replacementValues` (`rv`) is the assignment's parameter, the value of its expression, read when it
starts (2026-10-22):  for `v := b`, `b`'s value then.  So the premise is at the start only, where
`P` constrains it; at every instant `P` holds, as before, it could not be proved for `v := b`. -/
theorem triple_assignment {P Q : Condition} {a target : Occurrence} {f rv : Element}
    (hsem : AssignmentSemantics a target f (Get a rv (birth a)))
    (h : P (birth a) → Subst Q a target f (Get a rv (birth a)) (birth a)) :
    Triple P a Q :=
  fun hP => subst_wp hsem _ (h hP) rfl

/-- `FlowTransferBefore`'s semantics, a succession flow's:  when the flow `a` is done, the
target's input `f` has the value the source's output `g` had when the flow started, and nothing
else in the flow's context has changed.  It is `FlowPickUpBefore` and `FlowDropOffBefore` read
through the persistence of parameter values (`SysML.lean`'s `ParameterModel`), for a single-valued
output and input:  the flow is an assignment of the source's output to the target's input. -/
def SuccessionFlowSemantics (a source target : Occurrence) (g f : Element) : Prop :=
  AssignmentSemantics a target f (Get source g (birth a))

/-- Rule `SuccessionFlow`:  `<<P>> flow source.g to target.f <<Q>>` reduces to
`P -> Q|^{target::f}_{source::g}`, the assignment rule with the source's output, read when the flow
starts, as the replacement value. -/
theorem triple_succession_flow {P Q : Condition} {a source target : Occurrence} {g f : Element}
    (hsem : SuccessionFlowSemantics a source target g f)
    (h : ∀ t, P t → Subst Q a target f (Get source g t) t) :
    Triple P a Q :=
  triple_iff_wp.mpr fun t hP hb => by
    subst hb
    exact subst_wp hsem _ (h _ hP) rfl

/-- `DecisionTransitionAction`'s semantics (Actions.sysml `GuardedTransitionSemantics`, `G` its
guard as a condition):  a guarded succession, taken only when `G` holds; instantaneous, changing
nothing in its context. -/
def GuardedTransitionSemantics (G : Condition) (a : Occurrence) : Prop :=
  G (birth a) ∧ birth a = effectiveEnd a ∧ Unchanged a

/-- A guarded transition with no trigger or effect (a `DecisionTransitionAction`): it is taken
only when its guard `G` holds, and changes nothing. -/
theorem triple_guarded {P G Q : Condition} {a : Occurrence}
    (hsem : GuardedTransitionSemantics G a) (h : ∀ t, P t ∧ G t → Q t) :
    Triple P a Q := by
  intro hP
  rw [← hsem.2.1]
  exact h _ ⟨hP, hsem.1⟩

/-- `TransitionAction`'s semantics (Actions.sysml `TransitionSemantics`, `G` its guard as a
condition):  taken only when `G` holds, evaluated instantaneously when it starts, and done when
its effect `eff` is. -/
def TransitionSemantics (G : Condition) (a eff : Occurrence) : Prop :=
  G (birth a) ∧ effectiveEnd eff = effectiveEnd a

/-- `TransitionAction`'s `TransitionTriggered`:  its trigger, the `acceptedMessage`, is done
before its accepter starts (trigger, then guard, then accept), so a transition's accepter does
not wait, unlike a standalone accept (`AcceptSemantics`). -/
def TransitionTriggered (acceptedMessage accepter : Occurrence) : Prop :=
  (effectiveEnd acceptedMessage).val ≼ (birth accepter).val

/-- A transition `accept ... if G do eff` (`TransitionPerformances.kerml`:  trigger, then
guard, then accept, then effect):  taken only when its guard `G` holds, evaluated
instantaneously when it starts; the accepter starts the tick after (`guard then accept`, `HJB`),
and the effect after the accepter is done (`accept then effect`;  a state transition's source
state ends between the two, in successive ticks, since 2026-12-31). -/
theorem triple_transition {P P₁ R Q G : Condition} {a acc eff : Occurrence}
    (hsem : TransitionSemantics G a eff)
    (h₁ : ∀ t, P t ∧ G t → P₁ t) (hc₀ : CarryTest P₁ a acc) (h₂ : Triple P₁ acc R)
    (hc : Carry R acc eff) (h₃ : Triple R eff Q) :
    Triple P a Q := by
  intro hP
  rw [← hsem.2]
  exact h₃ (hc (h₂ (hc₀ (h₁ _ ⟨hP, hsem.1⟩))))

/-- A merge node: it passes on whichever branch arrived, so its precondition is the
disjunction of their assertions (`tor`). -/
theorem triple_merge {P₁ P₂ Q : Condition} {a : Occurrence}
    (hsem : ControlSemantics a) (h₁ : ∀ t, P₁ t → Q t) (h₂ : ∀ t, P₂ t → Q t) :
    Triple (tor P₁ P₂) a Q := by
  intro hP
  rw [← hsem.1]
  rcases hP with hP | hP
  · exact h₁ _ hP
  · exact h₂ _ hP

/-- `IfThenAction`'s semantics (Actions.sysml `IfThenSemantics`, 2026-11-11), `G` its test as a
condition, evaluated instantaneously when the `if` `a` starts.  When `G` holds, the `thenClause`
`th` is performed (it exists at some instant), starting the tick after (`ifTest then
thenClause`, `HJB`), and `a` is done when `th` is.  Otherwise there is no `thenClause` -- it never
exists, `IfThenPerformance`'s `ifTest() == thenClause->notEmpty()` -- and `a` is instantaneous. -/
def IfThenSemantics (G : Condition) (a th : Occurrence) : Prop :=
  (G (birth a) →
    (∃ t, existsAt th t) ∧ next (birth a) (birth th) ∧ effectiveEnd th = effectiveEnd a) ∧
  (¬ G (birth a) → birth a = effectiveEnd a ∧ ∀ t, ¬ existsAt th t)

/-- `IfThenElseAction`'s semantics (Actions.sysml `IfThenElseSemantics`):  the branch `G` selects
is performed, starting the tick after the `if` `a` starts, and `a` is done when it is; the other
branch never exists. -/
def IfThenElseSemantics (G : Condition) (a th el : Occurrence) : Prop :=
  (G (birth a) →
    (∃ t, existsAt th t) ∧ next (birth a) (birth th) ∧ effectiveEnd th = effectiveEnd a ∧
      ∀ t, ¬ existsAt el t) ∧
  (¬ G (birth a) →
    (∃ t, existsAt el t) ∧ next (birth a) (birth el) ∧ effectiveEnd el = effectiveEnd a ∧
      ∀ t, ¬ existsAt th t)

/-- `if G then th`: `G` is evaluated instantaneously when the `if` starts.  When it holds, `th` is
performed, starting the tick after (`ifTest then thenClause`, `HJB`), and the `if` is done when
`th` is; otherwise nothing happens (the `if` is instantaneous, and there is no `th`). -/
theorem triple_ifThen {P PT Q G : Condition} {a th : Occurrence}
    (hsem : IfThenSemantics G a th)
    (h₁ : ∀ t, P t ∧ G t → PT t) (hc : CarryTest PT a th) (h₂ : Triple PT th Q)
    (h₃ : ∀ t, P t ∧ ¬ G t → Q t) :
    Triple P a Q := by
  intro hP
  by_cases hG : G (birth a)
  · rw [← (hsem.1 hG).2.2]
    exact h₂ (hc (h₁ _ ⟨hP, hG⟩))
  · rw [← (hsem.2 hG).1]
    exact h₃ _ ⟨hP, hG⟩

/-- `if G then th else el`:  `G` is evaluated instantaneously when the `if` starts; the branch
it selects starts the tick after (`ifTest then thenClause`/`elseClause`, `HJB`), and the `if`
is done when that branch is. -/
theorem triple_ifThenElse {P PT PE Q G : Condition} {a th el : Occurrence}
    (hsem : IfThenElseSemantics G a th el)
    (h₁ : ∀ t, P t ∧ G t → PT t) (hct : CarryTest PT a th) (h₂ : Triple PT th Q)
    (h₃ : ∀ t, P t ∧ ¬ G t → PE t) (hce : CarryTest PE a el) (h₄ : Triple PE el Q) :
    Triple P a Q := by
  intro hP
  by_cases hG : G (birth a)
  · rw [← (hsem.1 hG).2.2.1]
    exact h₂ (hct (h₁ _ ⟨hP, hG⟩))
  · rw [← (hsem.2 hG).2.2.1]
    exact h₄ (hce (h₃ _ ⟨hP, hG⟩))

/-- `WhileLoopAction`'s `WhileLoopTests`:  `W` and `U` are its `whileTest` and `untilTest` as
conditions, true at an instant when the test's value is `true` there.  `triple_while` takes `W`
and `U` as conditions. -/
def WhileLoopTests (W U : Condition) (a : Occurrence) (whileTest untilTest : Element) : Prop :=
  ∀ t, (W t ↔ Get a whileTest t = trueItem) ∧ (U t ↔ Get a untilTest t = trueItem)

/-- `while W { body } until U` with invariant `I` (partial correctness).  The loop performs
`n` iterations `iter 0, ..., iter (n-1)`, each immediately after the last.  `W` is tested before
every iteration and `U` after; the loop ends at the instant `W` is false or `U` true.  The
premises are BLESS's: `P -> I`; `<<Pb>> body <<J>>` where `I ∧ W -> Pb`; `J ∧ ¬U -> I` (go
around again); `I ∧ ¬W -> Q` and `J ∧ U -> Q` (leave). -/
theorem triple_while {P I J Pb Q W U : Condition} {a : Occurrence} {iter : ℕ → Occurrence}
    {n : ℕ}
    (hnone : n = 0 → ¬ W (birth a) ∧ birth a = effectiveEnd a)
    (hfirst : 0 < n → birth (iter 0) = birth a)
    (hrun : ∀ k, k < n → W (birth (iter k)))
    (hnext : ∀ k, k + 1 < n → ¬ U (effectiveEnd (iter k)))
    (hlast : 0 < n → effectiveEnd (iter (n - 1)) = effectiveEnd a ∧
      (U (effectiveEnd (iter (n - 1))) ∨ ¬ W (effectiveEnd (iter (n - 1)))))
    (h₀ : ∀ t, P t → I t) (h₁ : ∀ t, I t ∧ W t → Pb t) (h₂ : ∀ k, Triple Pb (iter k) J)
    (h₃ : ∀ t, J t ∧ ¬ U t → I t) (h₄ : ∀ t, I t ∧ ¬ W t → Q t) (h₅ : ∀ t, J t ∧ U t → Q t)
    (hc : ∀ k, Carry I (iter k) (iter (k + 1))) :
    Triple P a Q := by
  intro hP
  rcases Nat.eq_zero_or_pos n with hn | hn
  · obtain ⟨hW, he⟩ := hnone hn
    rw [← he]
    exact h₄ _ ⟨h₀ _ hP, hW⟩
  -- the invariant holds at the start of every iteration
  have hinv : ∀ k, k < n → I (birth (iter k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hfirst hn]
      exact h₀ _ hP
    | succ k ih =>
      intro hk
      have hU := hnext k hk
      have hJ : J (effectiveEnd (iter k)) := h₂ k (h₁ _ ⟨ih (by omega), hrun k (by omega)⟩)
      exact hc k (h₃ _ ⟨hJ, hU⟩)
  have hlt : n - 1 < n := by omega
  have hJ : J (effectiveEnd (iter (n - 1))) := h₂ _ (h₁ _ ⟨hinv _ hlt, hrun _ hlt⟩)
  obtain ⟨he, hexit⟩ := hlast hn
  rw [← he]
  by_cases hU : U (effectiveEnd (iter (n - 1)))
  · exact h₅ _ ⟨hJ, hU⟩
  · have hW : ¬ W (effectiveEnd (iter (n - 1))) := hexit.resolve_left hU
    exact h₄ _ ⟨h₃ _ ⟨hJ, hU⟩, hW⟩

/-! ### Termination (2026-10-18)

A loop's bound (`@Assert{k=AssertKind::bound}`) is a `Measure`, a natural number at each instant,
that every iteration decreases (`Variant`).  Then at most `V (birth a)` iterations happen, so
the loop ends:  total correctness, `TotalTriple`. -/

/-- A loop's termination measure:  a natural number at each instant. -/
abbrev Measure := Time → ℕ

/-- `V` is a variant of `b` under `Pb`:  if `Pb` holds when `b` starts, `V` is smaller when `b`
is done. -/
def Variant (Pb : Condition) (b : Occurrence) (V : Measure) : Prop :=
  Pb (birth b) → V (effectiveEnd b) < V (birth b)

/-- Across the immediate succession from `a` to `b`, the measure `V` does not grow. -/
def CarryBound (V : Measure) (a b : Occurrence) : Prop :=
  V (birth b) ≤ V (effectiveEnd a)

/-- Total correctness `[P] a [Q]`:  if `P` holds when `a` starts, `a` ends (it has a death), and
`Q` holds when it is done. -/
def TotalTriple (P : Condition) (a : Occurrence) (Q : Condition) : Prop :=
  P (birth a) → ¬ activeNow a ∧ Q (effectiveEnd a)

/-- `while W { body } until U` with invariant `I` and bound `V` (total correctness).  Unlike
`triple_while`, the number of iterations is not given:  `performed k` says whether iteration `k`
happens (iterations are consecutive), and the loop ends once one does not.  Every iteration
decreasing `V` bounds the iterations by `V (birth a)`, so the loop ends, and `Q` holds when it
is done. -/
theorem triple_while_total {P I J Pb Q W U : Condition} {V : Measure} {a : Occurrence}
    {iter : ℕ → Occurrence} {performed : ℕ → Prop}
    (hdown : ∀ k, performed (k + 1) → performed k)
    (hnone : ¬ performed 0 → ¬ W (birth a) ∧ birth a = effectiveEnd a)
    (hfirst : performed 0 → birth (iter 0) = birth a)
    (hrun : ∀ k, performed k → W (birth (iter k)))
    (hnext : ∀ k, performed (k + 1) → ¬ U (effectiveEnd (iter k)))
    (hlast : ∀ k, performed k → ¬ performed (k + 1) →
      effectiveEnd (iter k) = effectiveEnd a ∧
        (U (effectiveEnd (iter k)) ∨ ¬ W (effectiveEnd (iter k))))
    (hends : (∃ n, ¬ performed n) → ¬ activeNow a)
    (h₀ : ∀ t, P t → I t) (h₁ : ∀ t, I t ∧ W t → Pb t) (h₂ : ∀ k, Triple Pb (iter k) J)
    (h₃ : ∀ t, J t ∧ ¬ U t → I t) (h₄ : ∀ t, I t ∧ ¬ W t → Q t) (h₅ : ∀ t, J t ∧ U t → Q t)
    (hc : ∀ k, Carry I (iter k) (iter (k + 1)))
    (hv : ∀ k, Variant Pb (iter k) V) (hvc : ∀ k, CarryBound V (iter k) (iter (k + 1))) :
    TotalTriple P a Q := by
  intro hP
  -- at the start of every iteration that happens, the invariant holds and `V` has dropped by
  -- at least one per earlier iteration
  have hb : ∀ k, performed k → I (birth (iter k)) ∧ V (birth (iter k)) + k ≤ V (birth a) := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [hfirst h]
      exact ⟨h₀ _ hP, by omega⟩
    | succ k ih =>
      intro hk1
      obtain ⟨hI, hle⟩ := ih (hdown k hk1)
      have hU := hnext k hk1
      have hPb : Pb (birth (iter k)) := h₁ _ ⟨hI, hrun k (hdown k hk1)⟩
      have hlt := hv k hPb
      have hstep := hvc k
      unfold CarryBound at hstep
      refine ⟨hc k (h₃ _ ⟨h₂ k hPb, hU⟩), ?_⟩
      omega
  -- so iteration number `V (birth a)` does not happen
  have hnot : ¬ performed (V (birth a)) := by
    intro h
    obtain ⟨hI, hle⟩ := hb _ h
    have hlt := hv _ (h₁ _ ⟨hI, hrun _ h⟩)
    omega
  refine ⟨hends ⟨_, hnot⟩, ?_⟩
  by_cases h0 : performed 0
  · classical
    have hex : ∃ n, ¬ performed n := ⟨_, hnot⟩
    have hn : ¬ performed (Nat.find hex) := Nat.find_spec hex
    have hpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
      · rw [hz] at hn
        exact absurd h0 hn
      · exact hz
    have hk : performed (Nat.find hex - 1) := not_not.mp (Nat.find_min hex (by omega))
    have hk1 : ¬ performed (Nat.find hex - 1 + 1) := by
      rw [Nat.sub_add_cancel hpos]
      exact hn
    obtain ⟨hI, _⟩ := hb _ hk
    have hJ := h₂ _ (h₁ _ ⟨hI, hrun _ hk⟩)
    obtain ⟨he, hexit⟩ := hlast _ hk hk1
    rw [← he]
    by_cases hU : U (effectiveEnd (iter (Nat.find hex - 1)))
    · exact h₅ _ ⟨hJ, hU⟩
    · exact h₄ _ ⟨h₃ _ ⟨hJ, hU⟩, hexit.resolve_left hU⟩
  · obtain ⟨hW, he⟩ := hnone h0
    rw [← he]
    exact h₄ _ ⟨h₀ _ hP, hW⟩

/-- A proved partial-correctness triple and termination together give total correctness. -/
theorem totalTriple_of_triple {P Q : Condition} {a : Occurrence}
    (h : Triple P a Q) (hend : P (birth a) → ¬ activeNow a) :
    TotalTriple P a Q :=
  fun hP => ⟨hend hP, h hP⟩

/-! ### Dispatch (AADL threads, BLESS; `FlatStates.sysml`)

A thread suspends on entering a complete state, and is dispatched at the first instant one of the
dispatch conditions of the transitions leaving it holds.  A dispatch condition is the transition's
guard, a disjunction of conjunctions of dispatch triggers (`FlatStates::Arrived`, `Timeout`,
`Elapsed`); `TransitionPerformances.kerml`'s `waitsForGuard` makes the transition wait for it. -/

/-- `D` held at no instant from `s`'s start (BLESS `tops`, the time of previous suspension)
until `t`:  BLESS's `not (exists u~time in tops,,now that D@u)`. -/
def NoneSince (D : Condition) (s : Occurrence) (t : Time) : Prop :=
  ∀ u : Time, (birth s).val ≤ u.val → u.val < t.val → ¬ D u

/-- An event at port `p` at `u`:  a transfer to `p` done at `u` (it arrives), or a send via `p`
done at `u` (it leaves, `SendEventSemantics`).  `FlatStates::Timeout`'s doc states what it is.  BLESS's `p@u` for a
port named in a `timeout`.  A hypothesis (2026-12-09), not a model:  every declaration from here
to the end of the section `PortEvents` takes `[PortEventFn]`, so a theorem about port events
holds for every model of them that satisfies these laws (`portEventFn_nonempty`:  there is one). -/
class PortEventFn where
  PortEvent : Occurrence → Time → Prop
  /-- Port events are observed in real time (superdense time, 2026-11-09):  an event at `p`
  at one microstep of `seconds(u)` is an event at every instant at those seconds.  So `p@t` is
  "an event at `p` at `seconds(t)`", whichever microstep of a transition sent it, and BLESS's
  `n@last_beat` holds after `send ... via n; then assign last_beat := currentTime`. -/
  portEvent_seconds : ∀ {p : Occurrence} {u v : Time}, seconds u = seconds v →
    (PortEvent p u ↔ PortEvent p v)
  /-- `Domain::Occurs` (2026-11-17):  an event at `p` occurs at `u`, at that microstep -- the
  transfer is done, or starts, at `u` itself.  `PortEvent` is its observation in real time:  an
  occurrence is a port event (`occurs_portEvent`), and a port event at `seconds(t)` occurred at
  some instant at those seconds (`portEvent_occurs`).  So `Occurs` tells an event earlier in an
  instant's seconds from one later in them, which `PortEvent` cannot (`TimedOut`). -/
  Occurs : Occurrence → Time → Prop
  occurs_portEvent : ∀ {p : Occurrence} {u : Time}, Occurs p u → PortEvent p u
  portEvent_occurs : ∀ {p : Occurrence} {t : Time}, PortEvent p t →
    ∃ u : Time, seconds u = seconds t ∧ Occurs p u
  /-- Events occur at ticks (2026-12-22):  an event is something that happens, so there are
  finitely many.  Until then every instant was a tick, and this said nothing. -/
  occurs_isTick : ∀ {p : Occurrence} {u : Time}, Occurs p u → isTick u
export PortEventFn (PortEvent portEvent_seconds Occurs occurs_portEvent portEvent_occurs
  occurs_isTick)
/-- `PortEventFn`'s laws are consistent:  a model of them, with no port events.  A theorem, not an
instance (2026-12-09; it was the opaque instance `portEventModel`, 2026-12-07):  a proof takes
`[PortEventFn]` as a hypothesis, so it can use only the class's laws -- a definitional unfolding
(`tauto`'s, `unfold_projs`') of this witness would read `PortEvent = False` and prove anything
from p@now. -/
theorem portEventFn_nonempty : Nonempty PortEventFn :=
  ⟨⟨fun _ _ => False, fun _ => Iff.rfl, fun _ _ => False, fun h => h.elim, fun h => h.elim,
    fun h => h.elim⟩⟩

section PortEvents
variable [PortEventFn]

/-- A port has events at finitely many real times. -/
theorem portEvent_finite (p : Occurrence) : (seconds '' {t | PortEvent p t}).Finite :=
  (Set.finite_range fun i => seconds (ticks i)).subset (by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, ho⟩ := portEvent_occurs ht
    obtain ⟨i, hi⟩ := occurs_isTick ho
    exact ⟨i, by simp only [hi, hu]⟩)

/-- Across a microstep, an event at a port is observed alike (`portEvent_seconds`). -/
theorem portEvent_microstep {a b : Occurrence} (h : Microstep a b) (p : Occurrence) :
    PortEvent p (effectiveEnd a) ↔ PortEvent p (birth b) := portEvent_seconds h

/-- `Domain::Arrives` (superdense time, 2026-11-09):  an input arrives at port `p` at `u` -- a
transfer from outside the part owning `p`, to `p`, is done at `u`, at any microstep.  (2027-01-01:  until
then only at microstep 0, so that none arrived during a transition;  but one that does waits in the
port's buffer, as a thread recognizes its inputs only when it dispatches, and an event sent or forwarded
within the system takes microsteps.  What enters the system from outside does so at microstep 0.)  An
arrival occurs at `p` when it arrives (`arrives_occurs`, 2026-11-17), so it is an event at `p` (`arrives_portEvent`).  Opaque, like `PortEvent`:  which transfers are inputs is not derived from
the model's connections.  A hypothesis, as `PortEventFn` is (2026-12-09):  every declaration to the
end of the section `PortEvents` takes `[ArrivalFn]` (`arrivalFn_nonempty`:  there is a model).  Transfers within a part -- a flow inside a transition's effect -- are
not arrivals and may end at any microstep. -/
class ArrivalFn where
  Arrives : Occurrence → Time → Prop
  arrives_occurs : ∀ {p : Occurrence} {u : Time}, Arrives p u → Occurs p u
export ArrivalFn (Arrives arrives_occurs)
/-- `ArrivalFn`'s laws are consistent, in every model of port events:  no inputs arrive.  A theorem,
not an instance (2026-12-09; it was the opaque instance `arrivalModel`):  a definitional unfolding
of this witness would read `Arrives = False` and prove anything from an arrival. -/
theorem arrivalFn_nonempty : Nonempty ArrivalFn :=
  ⟨⟨fun _ _ => False, fun h => h.elim⟩⟩

variable [ArrivalFn]

/-- `Domain::ArrivesPortEvent`:  an arrival is an event at its port. -/
theorem arrives_portEvent {p : Occurrence} {u : Time} (h : Arrives p u) : PortEvent p u :=
  occurs_portEvent (arrives_occurs h)

/-! ### Event connections (`ItemPortInterface.sysml`, 2026-11-30)

IPI's event connections between ports, each transferring every event sent via its source to its
target, by a message of its own (`IPI::MessageInterface`'s `move`):  what they do with it.  Not derived from the model's
connections:  a proof takes each connection it relies on as a hypothesis. -/

/-- `IPI::EventConnection` (`EventConnectionSemantics`):  an `out` event port connected to an
`in` event port of another part.  Each event occurring at the source arrives at the target no
earlier. -/
def EventConnectionSemantics (source target : Occurrence) : Prop :=
  ∀ t : Time, Occurs source t → ∃ u : Time, t ≤ u ∧ Arrives target u

/-- `IPI::EventConnectionOut` (`EventConnectionOutSemantics`):  an `out` event port of a contained
part delegated to an `out` event port of its container.  Each event occurring at the source
occurs at the target, no earlier, at the same seconds:  the container's `Forward` takes microsteps. -/
def EventConnectionOutSemantics (source target : Occurrence) : Prop :=
  ∀ t : Time, Occurs source t → ∃ u : Time, t ≤ u ∧ seconds u = seconds t ∧ Occurs target u

/-- `IPI::EventConnectionIn` (`EventConnectionInSemantics`):  an `in` event port of a containing
part delegated to an `in` event port of a contained part.  Each event arriving at the source
arrives at the target, no earlier, at the same seconds -- an input to the contained part too. -/
def EventConnectionInSemantics (source target : Occurrence) : Prop :=
  ∀ t : Time, Arrives source t → ∃ u : Time, t ≤ u ∧ seconds u = seconds t ∧ Arrives target u

/-- Delegations out, one after another, are as one. -/
theorem EventConnectionOutSemantics.trans {p q r : Occurrence} (h₁ : EventConnectionOutSemantics p q)
    (h₂ : EventConnectionOutSemantics q r) : EventConnectionOutSemantics p r := fun t h =>
  let ⟨u, hu, hs, ho⟩ := h₁ t h
  let ⟨v, hv, hs', ho'⟩ := h₂ u ho
  ⟨v, hu.trans hv, hs'.trans hs, ho'⟩

/-- Delegations in, one after another, are as one. -/
theorem EventConnectionInSemantics.trans {p q r : Occurrence} (h₁ : EventConnectionInSemantics p q)
    (h₂ : EventConnectionInSemantics q r) : EventConnectionInSemantics p r := fun t h =>
  let ⟨u, hu, hs, ho⟩ := h₁ t h
  let ⟨v, hv, hs', ho'⟩ := h₂ u ho
  ⟨v, hu.trans hv, hs'.trans hs, ho'⟩

/-- `SendAction`'s `SendEventSemantics` (2026-12-31):  a send via an event port `sender`, whose
assertion is `M`, is an event at it, which occurs when the send's `loadOutgoingBuffer`, `load`, is
done:  the port then holds the payload (`SendSemantics`). -/
def SendEventSemantics (load sender : Occurrence) (M : Condition) : Prop :=
  EventPortAssertion sender M → Occurs sender (effectiveEnd load)

/-- `SendAction`'s `SendReceiverSemantics` (2027-01-01):  a send `a` names a receiver, unless its
`sender` is one of the part's own ports:  the part does not know who receives, if anyone does. -/
def SendReceiverSemantics (a sender : Occurrence) (receiver : Element) : Prop :=
  (∃ r : Item, r ∈ Get a receiver (birth a)) ↔ ¬ OwnPort sender a

/-- `SendAction`'s `SendViaPortSemantics` (2027-01-01):  a send `a` via one of the part's own ports,
`sender`, is done when its `loadOutgoingBuffer`, `load`, is:  moving the payload on is the interfaces',
any number of them (`IPI::MessageInterface`). -/
def SendViaPortSemantics (a load sender : Occurrence) : Prop :=
  OwnPort sender a → effectiveEnd a = effectiveEnd load

/-- What the SFS Proof Assistant's port output takes of a send `a` via the part's own event port
(`PO.lean`'s `SendAssign`, `reduce_send_event_port`):  the event occurs when `a` is done. -/
theorem send_event_occurs {a load sender : Occurrence} {M : Condition}
    (hsem : SendEventSemantics load sender M) (hvia : SendViaPortSemantics a load sender)
    (hM : EventPortAssertion sender M) (hown : OwnPort sender a) : Occurs sender (effectiveEnd a) :=
  hvia hown ▸ hsem hM

/-- An event sent out of a part through delegations out (`EventConnectionOut`s), a connection
(`EventConnection`) and delegations in (`EventConnectionIn`s) arrives at the last port no earlier
than it was sent. -/
theorem eventConnection_delivers {p q r s : Occurrence} (hout : EventConnectionOutSemantics p q)
    (hc : EventConnectionSemantics q r) (hin : EventConnectionInSemantics r s) {t : Time}
    (h : Occurs p t) : ∃ u : Time, t ≤ u ∧ Arrives s u :=
  let ⟨a, hta, _, ha⟩ := hout t h
  let ⟨b, hab, hb⟩ := hc a ha
  let ⟨c, hbc, _, hc'⟩ := hin b hb
  ⟨c, (hta.trans hab).trans hbc, hc'⟩

/-- BLESS's `timeout (p q) d` at `t`:  the latest event at any of the ports `ps` was `d` ago,
`(p or q)@(t-d)`, and none has occurred since, up to and including `t` (2026-11-17):  no `Occurs`
at an instant `u ≤ t` after `t-d`'s seconds.  An event earlier in `t`'s own seconds restarts the
timer (`timedOut_restart`), but the event a dispatch on the timeout sends in its effect occurs
after `t` and does not count -- were it counted, as `t`'s seconds observe it (`portEvent_seconds`),
the timeout could never be taken.  (From 2026-11-10 "since" was in seconds before `t`'s, which
also left out an event earlier in them:  a complete state entered in the seconds of an event at
the ports, the one before exactly `d` earlier, was dispatched on the timeout at once.)  It
implies that seconds-only reading (`timedOut_none_seconds`). -/
def TimedOut (ps : Set Occurrence) (d : ℝ) (t : Time) : Prop :=
  (∃ q ∈ ps, ∃ u : Time, seconds u = seconds t - d ∧ PortEvent q u) ∧
    ∀ q ∈ ps, ∀ u : Time, seconds t - d < seconds u → u ≤ t → ¬ Occurs q u

omit [ArrivalFn] in
/-- At a timeout, no port event at seconds strictly between `t-d`'s and `t`'s:  such an event
occurred at those seconds, so before `t`. -/
theorem timedOut_none_seconds {ps : Set Occurrence} {d : ℝ} {t : Time} (h : TimedOut ps d t) :
    ∀ q ∈ ps, ∀ u : Time, seconds t - d < seconds u → seconds u < seconds t → ¬ PortEvent q u := by
  intro q hq u h1 h2 hp
  obtain ⟨w, hw, ho⟩ := portEvent_occurs hp
  rw [← hw] at h1 h2
  exact h.2 q hq w h1 (le_of_lt (seconds_lt w t h2)) ho

omit [ArrivalFn] in
/-- An event at one of the ports that occurred no later than `t`, in `t`'s seconds, restarts the
timer:  for `d > 0`, no timeout at `t`. -/
theorem timedOut_restart {ps : Set Occurrence} {d : ℝ} {t w : Time} {q : Occurrence}
    (hq : q ∈ ps) (hd : 0 < d) (hs : seconds w = seconds t) (hw : w ≤ t) (ho : Occurs q w) :
    ¬ TimedOut ps d t :=
  fun h => h.2 q hq w (by rw [hs]; linarith) hw ho

omit [ArrivalFn] in
/-- At a timeout, an event at one of its ports that occurred no later than `t` was at least `d`
before `t`. -/
theorem timedOut_last {ps : Set Occurrence} {d : ℝ} {t w : Time} {q : Occurrence}
    (hq : q ∈ ps) (h : TimedOut ps d t) (hw : w ≤ t) (ho : Occurs q w) :
    seconds w ≤ seconds t - d :=
  not_lt.mp fun hlt => h.2 q hq w hlt hw ho

omit [PortEventFn] [ArrivalFn] in
/-- **A timeout can happen**, whatever its length `d`, once `d` seconds are recorded:  for some
port events, an event at `p` at the start, and a timeout `d` later, with none between
(2026-12-22:  while `finitePartition` made `now = 0`, no positive timeout could). -/
theorem timedOut_possible (p : Occurrence) {d : ℝ} (hd : 0 < d) (hn : d ≤ now) :
    ∃ P : PortEventFn, @TimedOut P {p} d (instant d) := by
  have hs : seconds (instant d) = d := seconds_instant hd.le hn
  refine ⟨{ PortEvent := fun q t => q = p ∧ seconds t = 0
            portEvent_seconds := fun h => by rw [h]
            Occurs := fun q t => q = p ∧ t = start
            occurs_portEvent := fun ⟨h, ht⟩ => ⟨h, ht ▸ seconds_start⟩
            portEvent_occurs := fun ⟨h, ht⟩ => ⟨start, seconds_start.trans ht.symm, h, rfl⟩
            occurs_isTick := fun ⟨_, ht⟩ => ht ▸ ⟨0, ticks_zero⟩ }, ?_, ?_⟩
  · exact ⟨p, rfl, start, by rw [seconds_start, hs, sub_self], rfl, seconds_start⟩
  · rintro q - u hu - ⟨-, rfl⟩
    rw [seconds_start, hs, sub_self] at hu
    exact lt_irrefl _ hu

/-- BLESS's `timeout d` with no ports at `t`:  `d` has elapsed since `s` started, `tops = t-d`. -/
def ElapsedSince (s : Occurrence) (d : ℝ) (t : Time) : Prop :=
  seconds t - seconds (birth s) = d

end PortEvents

/-- A dispatch transition `a` from complete state `s`, with dispatch condition (guard) `G`, `D`
the disjunction of the dispatch conditions of all the transitions leaving `s`:  it is taken at
the first instant from `s`'s start at which one of them holds (`NoneSince`), and `G` holds then.
The effect starts after the guard (`guard then effect`), and the transition is done when the
effect is.  BLESS's precondition for the action of a transition leaving a complete state:  the
state's assertion, `G` now, and no dispatch condition since `tops`. -/
theorem triple_dispatch {P P₁ Q G D : Condition} {a s eff : Occurrence}
    (hguard : G (birth a)) (hfirst : NoneSince D s (birth a))
    (he : effectiveEnd eff = effectiveEnd a)
    (h₁ : ∀ t, P t ∧ G t ∧ NoneSince D s t → P₁ t) (hc : CarryTest P₁ a eff)
    (h₂ : Triple P₁ eff Q) :
    Triple P a Q := by
  intro hP
  rw [← he]
  exact h₂ (hc (h₁ _ ⟨hP, hguard, hfirst⟩))

/-- SFS.mm/KerML's `PartOverlap`. -/
abbrev PartOverlap := Overlap
/-- SFS.mm/KerML's `PartUnderlap`. -/
abbrev PartUnderlap := Underlap
/-- SFS.mm/KerML's `AtomicPart`. -/
abbrev AtomicPart := AtomPart
/-- `Regions.kerml`'s `PointInRegion` predicate, same KerML-vs-SFS.mm naming mismatch
as the three above -- `SFS.mm`'s own primitive is `win`/`InRegion`. -/
abbrev PointInRegion := InRegion
/-- `Regions.kerml`'s `PointOnSurface` predicate; `SFS.mm`'s own primitive is
`won`/`OnSurface`. -/
abbrev PointOnSurface := OnSurface

end SFS
