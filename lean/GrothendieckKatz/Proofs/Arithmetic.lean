-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Counting and winding arithmetic

Proofs of the arithmetic rows: the genus counts of §§4–5, the winding identities (12) and (13),
the rank condition of [LL] in §6, and the numerical conditions of §§1 and 9.
-/

@[expose] public section

open scoped BigOperators

namespace GrothendieckKatz

theorem formula_12_proof {s : ℕ} (wx wy wz wzrev : ZMod s) (h11 : wx + wy + wzrev = -1)
    (hrev : wzrev = -wz) :
    wz = wx + wy + 1 := by
  subst hrev
  linear_combination -h11

theorem formula_13_proof {s : ℕ} (t : ℕ) (outer : ZMod s) (inner core : Fin t → ZMod s)
    (h11 : outer + ∑ ν, inner ν = 1 - (t : ZMod s)) (hrev : ∀ ν, inner ν = -core ν) :
    outer - ∑ ν, core ν = 1 - (t : ZMod s) ∧ ((∀ ν, core ν = 1) → outer = 1) := by
  have hsum : ∑ ν, inner ν = -∑ ν, core ν := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun ν _ => hrev ν)
  have h1 : outer - ∑ ν, core ν = 1 - (t : ZMod s) := by
    rw [hsum] at h11
    linear_combination h11
  refine ⟨h1, fun hc => ?_⟩
  have hcore : ∑ ν, core ν = (t : ZMod s) := by
    simp [hc]
  rw [hcore] at h1
  linear_combination h1

theorem formula_14_proof (g r : ℕ) (h2 : 8 * r ^ 2 ≤ g) :
    8 * (r : ℤ) ^ 2 - 1 ≤ (g : ℤ) - 1 ∧
      2 * (2 * (2 * (r : ℤ) ^ 2) - 1) ≤ 8 * (r : ℤ) ^ 2 - 1 ∧
      2 * (2 * (2 * (r : ℤ) ^ 2) - 1) = 8 * (r : ℤ) ^ 2 - 2 := by
  have h : 8 * (r : ℤ) ^ 2 ≤ g := by exact_mod_cast h2
  exact ⟨by linarith, by linarith, by ring⟩

theorem prop_4_2_genus_count_proof (g r l m : ℕ) (h2 : 8 * r ^ 2 ≤ g) (hlm : l ≤ m)
    (hm : (m : ℤ) ≤ 2 * r ^ 2 - 1) :
    4 * (2 * (r : ℤ) ^ 2) ≤ g ∧
      4 * (2 * (r : ℤ) ^ 2) - 2 * (2 * r ^ 2 - 1) ≤ (g : ℤ) - l - m ∧
      2 * (2 * (r : ℤ) ^ 2) - 1 < 4 * (2 * r ^ 2) - 2 * (2 * r ^ 2 - 1) := by
  have h : 8 * (r : ℤ) ^ 2 ≤ g := by exact_mod_cast h2
  have hl : (l : ℤ) ≤ m := by exact_mod_cast hlm
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sec6_LL_range_proof (g r : ℕ) (h2 : 8 * r ^ 2 ≤ g) :
    r ^ 2 < g + 1 ∧ (r : ℝ) < Real.sqrt (g + 1) := by
  have h1 : r ^ 2 < g + 1 := by nlinarith
  refine ⟨h1, ?_⟩
  rw [Real.lt_sqrt (Nat.cast_nonneg r)]
  exact_mod_cast h1

theorem sec1_plane_curve_bound_proof (g e r : ℤ) (hg : 2 * g = (e - 1) * (e - 2)) :
    8 * r ^ 2 ≤ g ↔ 16 * r ^ 2 ≤ (e - 1) * (e - 2) := by
  rw [← hg]
  constructor <;> intro h <;> linarith

theorem sec9_1_s_pos_proof {n : ℕ} (e : Fin n → ℤ) (he : ∀ i, 1 ≤ e i) (g r s : ℤ)
    (hr : 1 ≤ r) (h2 : 8 * r ^ 2 ≤ g) (h18 : 2 * g - 2 = s * ∏ i, e i) :
    0 < s := by
  have hP : 0 < ∏ i, e i := Finset.prod_pos (fun i _ => lt_of_lt_of_le one_pos (he i))
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hg : 0 < s * ∏ i, e i := by rw [← h18]; linarith
  by_contra hs
  have hs' : s ≤ 0 := not_lt.mp hs
  nlinarith

end GrothendieckKatz
