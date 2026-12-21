/-
`sysml.library/SFS library/LTL.kerml` in Lean: linear temporal logic over SFS timelines, and its
dualities.

A trace is a timeline's ticks (`SFS.isTick`), related in sequence by `SFS.next` (SFS.mm
`df-next`).  An operand is the truth of a Boolean expression at each instant, `p : Time → Prop`,
the reading of `I[[a::f,t]]` that `LTL.kerml`'s bodies compute with `Domain::Get`.  Each operator
is evaluated from an instant `τ`; `LTL.kerml` defaults it to `Domain::start`.  The definitions
below are those of `LTL.kerml`'s `@Assert` formulas, with ticks made explicit.

The dualities are theorems: each follows from the definitions alone (classically).  The
non-strict comparison `t.val ≤ u.val` is SFS's `≼`, the strict one `≺`.
-/
import SFS

namespace SFS.LTL

open SFS

variable (p q : Time → Prop) (τ : Time)

/-! ## The operators of `LTL.kerml` -/

/-- `X`, strong next: there is a next tick, and `p` holds at it. -/
def Next : Prop := ∃ t₂, next τ t₂ ∧ p t₂

/-- `WX`, weak next: `p` holds at the next tick, if there is one. -/
def WeakNext : Prop := ∀ t₂, next τ t₂ → p t₂

/-- `F`: `p` holds at some tick from `τ` on. -/
def Eventually : Prop := ∃ t, isTick t ∧ τ.val ≤ t.val ∧ p t

/-- `G`: `p` holds at every tick from `τ` on. -/
def Globally : Prop := ∀ t, isTick t ∧ τ.val ≤ t.val → p t

/-- `U`, strong until: `q` holds at some tick from `τ` on, and `p` at every tick before it. -/
def Until : Prop :=
  ∃ t₂, isTick t₂ ∧ τ.val ≤ t₂.val ∧ q t₂ ∧
    ∀ t₁, isTick t₁ ∧ τ.val ≤ t₁.val ∧ t₁.val ≺ t₂.val → p t₁

/-- `W`, weak until: `p` until `q`, or `p` at every tick from `τ` on. -/
def WeakUntil : Prop := Until p q τ ∨ Globally p τ

/-- `R`, release: `q` holds at every tick from `τ` on, unless `p` held at an earlier tick from
`τ`. -/
def Release : Prop :=
  ∀ t₂, isTick t₂ ∧ τ.val ≤ t₂.val →
    q t₂ ∨ ∃ t₁, isTick t₁ ∧ τ.val ≤ t₁.val ∧ t₁.val ≺ t₂.val ∧ p t₁

/-- `Y`, strong previous: there is a previous tick, and `p` held at it. -/
def Previous : Prop := ∃ t₁, next t₁ τ ∧ p t₁

/-- `O`: `p` held at some tick up to `τ`. -/
def Once : Prop := ∃ t, isTick t ∧ t.val ≤ τ.val ∧ p t

/-- `H`: `p` held at every tick up to `τ`. -/
def Historically : Prop := ∀ t, isTick t ∧ t.val ≤ τ.val → p t

/-- `S`: `q` held at some tick up to `τ`, and `p` at every tick after it up to `τ`. -/
def Since : Prop :=
  ∃ t₂, isTick t₂ ∧ t₂.val ≤ τ.val ∧ q t₂ ∧
    ∀ t₁, isTick t₁ ∧ t₂.val ≺ t₁.val ∧ t₁.val ≤ τ.val → p t₁

/-! ## Dualities -/

variable {p q τ}

/-- `G p ↔ ¬ F ¬p`. -/
theorem globally_iff_not_eventually_not :
    Globally p τ ↔ ¬ Eventually (fun t => ¬ p t) τ := by
  unfold Globally Eventually
  constructor
  · rintro h ⟨t, ht, hle, hn⟩
    exact hn (h t ⟨ht, hle⟩)
  · intro h t ⟨ht, hle⟩
    by_contra hn
    exact h ⟨t, ht, hle, hn⟩

/-- `F p ↔ ¬ G ¬p`. -/
theorem eventually_iff_not_globally_not :
    Eventually p τ ↔ ¬ Globally (fun t => ¬ p t) τ := by
  unfold Globally Eventually
  constructor
  · rintro ⟨t, ht, hle, hp⟩ h
    exact h t ⟨ht, hle⟩ hp
  · intro h
    by_contra hn
    exact h fun t ⟨ht, hle⟩ hp => hn ⟨t, ht, hle, hp⟩

/-- `WX p ↔ ¬ X ¬p`. -/
theorem weakNext_iff_not_next_not : WeakNext p τ ↔ ¬ Next (fun t => ¬ p t) τ := by
  unfold WeakNext Next
  constructor
  · rintro h ⟨t₂, hn, hp⟩
    exact hp (h t₂ hn)
  · intro h t₂ hn
    by_contra hp
    exact h ⟨t₂, hn, hp⟩

/-- `X p ↔ ¬ WX ¬p`. -/
theorem next_iff_not_weakNext_not : Next p τ ↔ ¬ WeakNext (fun t => ¬ p t) τ := by
  unfold WeakNext Next
  constructor
  · rintro ⟨t₂, hn, hp⟩ h
    exact h t₂ hn hp
  · intro h
    by_contra hn
    exact h fun t₂ hnx hp => hn ⟨t₂, hnx, hp⟩

/-- Strong next implies weak next: the next tick, when there is one, is unique (`next_uniq`). -/
theorem next_weakNext (h : Next p τ) : WeakNext p τ := by
  obtain ⟨t₂, hn, hp⟩ := h
  intro t₃ hn₃
  rw [← next_uniq hn hn₃]
  exact hp

/-- `p R q ↔ ¬ (¬p U ¬q)`. -/
theorem release_iff_not_until_not :
    Release p q τ ↔ ¬ Until (fun t => ¬ p t) (fun t => ¬ q t) τ := by
  unfold Release Until
  constructor
  · rintro h ⟨t₂, ht₂, hle₂, hq, hall⟩
    rcases h t₂ ⟨ht₂, hle₂⟩ with hq' | ⟨t₁, ht₁, hle₁, hlt, hp⟩
    · exact hq hq'
    · exact hall t₁ ⟨ht₁, hle₁, hlt⟩ hp
  · intro h t₂ ⟨ht₂, hle₂⟩
    by_contra hc
    push Not at hc
    obtain ⟨hq, hnp⟩ := hc
    exact h ⟨t₂, ht₂, hle₂, hq, fun t₁ ⟨ht₁, hle₁, hlt⟩ => hnp t₁ ht₁ hle₁ hlt⟩

/-- `p U q ↔ ¬ (¬p R ¬q)`. -/
theorem until_iff_not_release_not :
    Until p q τ ↔ ¬ Release (fun t => ¬ p t) (fun t => ¬ q t) τ := by
  rw [release_iff_not_until_not]
  simp only [not_not]

/-- `F p ↔ true U p`. -/
theorem eventually_iff_true_until : Eventually p τ ↔ Until (fun _ => True) p τ := by
  unfold Eventually Until
  constructor
  · rintro ⟨t, ht, hle, hp⟩
    exact ⟨t, ht, hle, hp, fun _ _ => trivial⟩
  · rintro ⟨t, ht, hle, hp, _⟩
    exact ⟨t, ht, hle, hp⟩

/-- `G p ↔ false R p`. -/
theorem globally_iff_false_release : Globally p τ ↔ Release (fun _ => False) p τ := by
  unfold Globally Release
  constructor
  · intro h t ht
    exact Or.inl (h t ht)
  · intro h t ht
    rcases h t ht with hp | ⟨_, _, _, _, hf⟩
    · exact hp
    · exact hf.elim

/-- `H p ↔ ¬ O ¬p`. -/
theorem historically_iff_not_once_not :
    Historically p τ ↔ ¬ Once (fun t => ¬ p t) τ := by
  unfold Historically Once
  constructor
  · rintro h ⟨t, ht, hle, hn⟩
    exact hn (h t ⟨ht, hle⟩)
  · intro h t ⟨ht, hle⟩
    by_contra hn
    exact h ⟨t, ht, hle, hn⟩

/-- `O p ↔ ¬ H ¬p`. -/
theorem once_iff_not_historically_not :
    Once p τ ↔ ¬ Historically (fun t => ¬ p t) τ := by
  unfold Historically Once
  constructor
  · rintro ⟨t, ht, hle, hp⟩ h
    exact h t ⟨ht, hle⟩ hp
  · intro h
    by_contra hn
    exact h fun t ⟨ht, hle⟩ hp => hn ⟨t, ht, hle, hp⟩

/-- `O p ↔ true S p`. -/
theorem once_iff_true_since : Once p τ ↔ Since (fun _ => True) p τ := by
  unfold Once Since
  constructor
  · rintro ⟨t, ht, hle, hp⟩
    exact ⟨t, ht, hle, hp, fun _ _ => trivial⟩
  · rintro ⟨t, ht, hle, hp, _⟩
    exact ⟨t, ht, hle, hp⟩

/-- Weak until is until or globally (its definition), so each implies it. -/
theorem until_weakUntil (h : Until p q τ) : WeakUntil p q τ := Or.inl h

theorem globally_weakUntil (h : Globally p τ) : WeakUntil p q τ := Or.inr h

/-- `p W q ↔ q R (q ∨ p)`.  Left to right is direct.  Right to left takes the first tick from
`τ` at which `p` fails, if any: ticks are finitely many and ordered by index (`ticks_mono`), so
there is a least such index.  `q R (q ∨ p)` at that tick gives `q` there or at an earlier tick,
and `p` holds at every tick from `τ` before it. -/
theorem weakUntil_iff_release :
    WeakUntil p q τ ↔ Release q (fun t => q t ∨ p t) τ := by
  constructor
  · rintro (⟨s, hs, hτs, hq, hall⟩ | hg) t₂ ⟨ht₂, hτ₂⟩
    · rcases lt_trichotomy t₂.val s.val with hlt | heq | hgt
      · exact Or.inl (Or.inr (hall t₂ ⟨ht₂, hτ₂, hlt⟩))
      · have : t₂ = s := Subtype.ext heq
        subst this
        exact Or.inl (Or.inl hq)
      · exact Or.inr ⟨s, hs, hτs, hgt, hq⟩
    · exact Or.inl (Or.inr (hg t₂ ⟨ht₂, hτ₂⟩))
  · intro h
    by_cases hg : Globally p τ
    · exact Or.inr hg
    · left
      classical
      have hex : ∃ n, ∃ hn : n < tickCount + 1,
          τ.val ≤ (ticks ⟨n, hn⟩).val ∧ ¬ p (ticks ⟨n, hn⟩) := by
        unfold Globally at hg
        push Not at hg
        obtain ⟨t, ⟨⟨i, rfl⟩, hτt⟩, hnp⟩ := hg
        exact ⟨i.val, i.isLt, hτt, hnp⟩
      obtain ⟨hm, hτm, hnpm⟩ := Nat.find_spec hex
      have below : ∀ t, isTick t → τ.val ≤ t.val →
          t.val < (ticks ⟨Nat.find hex, hm⟩).val → p t := by
        rintro t ⟨j, rfl⟩ hτt hlt
        by_contra hnp
        have hjm : j.val < Nat.find hex := by
          rcases lt_trichotomy j ⟨Nat.find hex, hm⟩ with h1 | h1 | h1
          · exact h1
          · rw [h1] at hlt
            exact absurd hlt (lt_irrefl _)
          · exact absurd (ticks_mono _ _ h1) (not_lt.mpr hlt.le)
        exact Nat.find_min hex hjm ⟨j.isLt, hτt, hnp⟩
      rcases h (ticks ⟨Nat.find hex, hm⟩) ⟨⟨⟨Nat.find hex, hm⟩, rfl⟩, hτm⟩ with
        (hq | hp) | ⟨t₁, ht₁, hτ₁, hlt₁, hq₁⟩
      · exact ⟨ticks ⟨Nat.find hex, hm⟩, ⟨⟨Nat.find hex, hm⟩, rfl⟩, hτm, hq,
          fun t₁ ⟨ht, hτt, hlt⟩ => below t₁ ht hτt hlt⟩
      · exact absurd hp hnpm
      · exact ⟨t₁, ht₁, hτ₁, hq₁,
          fun t₀ ⟨ht, hτt, hlt⟩ => below t₀ ht hτt (lt_trans hlt hlt₁)⟩

end SFS.LTL
