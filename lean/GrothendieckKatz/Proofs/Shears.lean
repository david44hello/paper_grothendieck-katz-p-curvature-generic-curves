-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The Euclidean algorithm by integral shears (Lemma 5.1)

Shear the larger entry (in absolute value) by an integer multiple of the smaller one to replace
it by its remainder; the sum of absolute values drops until one entry is zero.
-/

@[expose] public section

namespace GrothendieckKatz

private theorem shear_left_emod (a b : ℤ) : ShearStep (a, b) (a % b, b) := by
  have hstep := ShearStep.left a b (-(a / b))
  have he : a + -(a / b) * b = a % b := by rw [Int.emod_def]; ring
  rwa [he] at hstep

private theorem shear_right_emod (a b : ℤ) : ShearStep (a, b) (a, b % a) := by
  have hstep := ShearStep.right a b (-(b / a))
  have he : b + -(b / a) * a = b % a := by rw [Int.emod_def]; ring
  rwa [he] at hstep

private theorem natAbs_emod_lt (a b : ℤ) (hb : b ≠ 0) : (a % b).natAbs < b.natAbs := by
  have h0 := Int.emod_nonneg a hb
  have h1 := Int.emod_lt a hb
  have h2 : ((a % b).natAbs : ℤ) = a % b := Int.natAbs_of_nonneg h0
  omega

private theorem shears_aux : ∀ N : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs = N →
    ∃ p : ℤ × ℤ, Relation.ReflTransGen ShearStep (a, b) p ∧ (p.1 = 0 ∨ p.2 = 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN
    by_cases ha : a = 0
    · exact ⟨(a, b), Relation.ReflTransGen.refl, Or.inl ha⟩
    by_cases hb : b = 0
    · exact ⟨(a, b), Relation.ReflTransGen.refl, Or.inr hb⟩
    by_cases hab : b.natAbs ≤ a.natAbs
    · have hlt := natAbs_emod_lt a b hb
      obtain ⟨p, hp, hz⟩ := ih _ (by omega) (a % b) b rfl
      exact ⟨p, Relation.ReflTransGen.head (shear_left_emod a b) hp, hz⟩
    · have hlt := natAbs_emod_lt b a ha
      obtain ⟨p, hp, hz⟩ := ih _ (by omega) a (b % a) rfl
      exact ⟨p, Relation.ReflTransGen.head (shear_right_emod a b) hp, hz⟩

theorem lemma_5_1_shears_proof (a b : ℤ) :
    ∃ p : ℤ × ℤ, Relation.ReflTransGen ShearStep (a, b) p ∧ (p.1 = 0 ∨ p.2 = 0) :=
  shears_aux _ a b rfl

end GrothendieckKatz
