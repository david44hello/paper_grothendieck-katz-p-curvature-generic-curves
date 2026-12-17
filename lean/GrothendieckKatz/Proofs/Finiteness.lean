-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import GrothendieckKatz.Defs
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Noetherian trace tests and sums of roots of unity -/

public section
namespace GrothendieckKatz
open Polynomial

/-- Every order n with totient at most D divides the same positive integer.
Indeed p dividing n forces p - 1 to divide the totient. -/
theorem common_exponent (D : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → n.totient ≤ D → n ∣ N := by
  let S := Finset.Icc 1 (D+1)
  refine ⟨D.factorial * ∏ p ∈ S, p, Nat.mul_pos (Nat.factorial_pos D)
    (Finset.prod_pos fun _ hp => (Finset.mem_Icc.mp hp).1), ?_⟩
  intro n hn hd
  have hsub : n.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have h := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd dvd)
    rw [Nat.totient_prime prime] at h
    exact Finset.mem_Icc.mpr ⟨prime.pos, by omega⟩
  have hdiv : n ∣ n.totient * ∏ p ∈ n.primeFactors, p := by
    rw [Nat.totient_mul_prod_primeFactors]
    exact dvd_mul_right _ _
  exact hdiv.trans (mul_dvd_mul (Nat.dvd_factorial (Nat.totient_pos.mpr hn) hd)
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub))

/-- There are finitely many complex roots of unity of bounded rational degree. -/
theorem bounded_roots (D : ℕ) :
    {z : ℂ | IsOfFinOrder z ∧ (minpoly ℚ z).natDegree ≤ D}.Finite := by
  obtain ⟨N, pos, bound⟩ := common_exponent D
  apply (nthRootsFinset N (1 : ℂ)).finite_toSet.subset
  rintro z ⟨hz, hd⟩
  rw [← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf z) hz.orderOf_pos,
    natDegree_cyclotomic] at hd
  exact (mem_nthRootsFinset pos _).mpr
    (orderOf_dvd_iff_pow_eq_one.mp (bound _ hz.orderOf_pos hd))

theorem cor_6_1_finite_traces_proof (r B : ℕ) :
    {t : ℂ | ∃ ζ : Fin r → ℂ,
      (∀ i, (∃ n : ℕ, 0 < n ∧ ζ i ^ n = 1) ∧ (minpoly ℚ (ζ i)).natDegree ≤ B) ∧
        t = ∑ i, ζ i}.Finite := by
  let S := {z : ℂ | IsOfFinOrder z ∧ (minpoly ℚ z).natDegree ≤ B}
  have hs : {ζ : Fin r → ℂ | ∀ i, ζ i ∈ S}.Finite :=
    Set.Finite.pi' (fun _ => bounded_roots B)
  apply (hs.image (fun ζ => ∑ i, ζ i)).subset
  rintro _ ⟨ζ, hζ, rfl⟩
  refine ⟨ζ, ?_, rfl⟩
  intro i
  obtain ⟨⟨n, hn, he⟩, hd⟩ := hζ i
  exact ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr he) hn), hd⟩

theorem sec6_finite_sublist_proof {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {ι : Type*} (f : ι → R) :
    ∃ J : Finset ι, Ideal.span (f '' (J : Set ι)) = Ideal.span (Set.range f) ∧
      ∀ φ : R →ₐ[ℂ] ℂ, (∀ j ∈ J, φ (f j) = 0) → ∀ i, φ (f i) = 0 := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  obtain ⟨v, hv, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range f)).mp
    (IsNoetherian.noetherian _)
  obtain ⟨u, _, hu, hu'⟩ := v.finite_toSet.exists_subset_finite_image_eq
    (f := f) (s := Set.univ) (by rwa [Set.image_univ])
  refine ⟨hu.toFinset, ?_, fun φ vanish i => ?_⟩
  · rw [hu.coe_toFinset, hu']
    exact he.symm
  have hker : Submodule.span R (Set.range f) ≤ RingHom.ker φ := by
    rw [he, ← hu']
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact RingHom.mem_ker.mpr (vanish j (hu.mem_toFinset.mpr hj))
  exact RingHom.mem_ker.mp (hker (Submodule.subset_span (Set.mem_range_self i)))

end GrothendieckKatz
