-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Abel

/-!
# A unipotent matrix of finite order in characteristic zero is the identity (§7.2)

With `N = M - 1` nilpotent and `M ^ k = 1`, the geometric sum `S = ∑_{i < k} M ^ i` satisfies
`S * N = M ^ k - 1 = 0`. Also `S = k + T * N` for a polynomial `T` in `M`, so `S` is the unit `k`
(invertible in characteristic zero) plus a commuting nilpotent, hence a unit. So `N = 0`.
-/

@[expose] public section

open scoped BigOperators

namespace GrothendieckKatz

theorem sec7_2_unipotent_proof {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n K) (hu : IsNilpotent (M - 1)) (k : ℕ) (hk : 0 < k)
    (hM : M ^ k = 1) :
    M = 1 := by
  have hcomm : ∀ j : ℕ, Commute (M ^ j) (M - 1) := fun j =>
    ((Commute.refl M).pow_left j).sub_right (Commute.one_right _)
  set T : Matrix n n K := ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, M ^ j with hT
  have hTN : Commute T (M - 1) :=
    Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun j _ => hcomm j))
  have hpow : ∀ i, M ^ i = 1 + (∑ j ∈ Finset.range i, M ^ j) * (M - 1) := by
    intro i
    rw [geom_sum_mul]
    abel
  have hS : ∑ i ∈ Finset.range k, M ^ i = (k : Matrix n n K) + T * (M - 1) := by
    rw [Finset.sum_congr rfl (fun i _ => hpow i), Finset.sum_add_distrib, hT, Finset.sum_mul]
    simp
  have hk_unit : IsUnit (k : Matrix n n K) := by
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [← map_natCast (algebraMap K (Matrix n n K))]
    exact (isUnit_iff_ne_zero.mpr hk0).map _
  have hnil : IsNilpotent (T * (M - 1)) := hTN.isNilpotent_mul_left hu
  have hcomm_k : Commute (T * (M - 1)) (k : Matrix n n K) := Nat.commute_cast _ _
  have hunit : IsUnit (∑ i ∈ Finset.range k, M ^ i) := by
    rw [hS]
    exact hnil.isUnit_add_left_of_commute hk_unit hcomm_k
  have hzero : (∑ i ∈ Finset.range k, M ^ i) * (M - 1) = 0 := by
    rw [geom_sum_mul, hM, sub_self]
  exact sub_eq_zero.mp ((hunit.mul_right_eq_zero).mp hzero)

end GrothendieckKatz
