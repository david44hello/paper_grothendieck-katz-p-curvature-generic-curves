-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Proofs.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Group.Submonoid.Membership

/-! # Finite traces on torsion elements

Specialize the finitely generated algebra of matrix entries to a number field.
This preserves all multiplicative relations and is injective on algebraic
elements of the algebra, in particular on traces of finite-order matrices.
Over the number field a uniform degree bound follows by finite dimensionality.
-/

public section
namespace GrothendieckKatz
open Polynomial

private theorem torsion_root {r : ℕ} [NeZero r]
    (M : Matrix (Fin r) (Fin r) ℂ) (hm : IsOfFinOrder M) {z : ℂ}
    (hz : z ∈ M.charpoly.roots) : IsOfFinOrder z := by
  have he := (Matrix.mem_spectrum_iff_isRoot_charpoly (A := M)).mpr (isRoot_of_mem_roots hz)
  have hp := spectrum.pow_mem_pow M (orderOf M) he
  rw [pow_orderOf_eq_one, spectrum.one_eq] at hp
  have hz' : orderOf z ∣ orderOf M := orderOf_dvd_iff_pow_eq_one.mpr hp
  exact orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hz' hm.orderOf_pos)

private theorem integral_trace {r : ℕ} [NeZero r]
    (M : Matrix (Fin r) (Fin r) ℂ) (hm : IsOfFinOrder M) :
    IsIntegral ℚ M.trace := by
  rw [M.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro z hz
  apply IsIntegral.of_pow (torsion_root M hm hz).orderOf_pos
  rw [pow_orderOf_eq_one]
  exact isIntegral_one

private theorem finite_sums {S : Set ℂ} (hS : S.Finite) (r : ℕ) :
    {x : ℂ | ∃ m : Multiset ℂ, m.card ≤ r ∧ (∀ z ∈ m, z ∈ S) ∧ m.sum = x}.Finite := by
  induction r with
  | zero =>
    apply (Set.finite_singleton 0).subset
    rintro _ ⟨m, hm, _, rfl⟩
    have hm' := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    simp [hm']
  | succ r ih =>
    apply ((hS.image2 (· + ·) ih).insert 0).subset
    rintro _ ⟨m, hm, hz, rfl⟩
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m _ =>
      rw [Multiset.card_cons] at hm
      exact Or.inr ⟨z, hz z (Multiset.mem_cons_self _ _), m.sum,
        ⟨m, Nat.le_of_succ_le_succ hm, fun y hy => hz y (Multiset.mem_cons_of_mem hy), rfl⟩,
        (Multiset.sum_cons _ _).symm⟩

/-- Torsion orders need not be specified beforehand. -/
theorem finite_torsion_traces (r D : ℕ) (hr : 0 < r) :
    {x : ℂ | ∃ M : Matrix (Fin r) (Fin r) ℂ, IsOfFinOrder M ∧
      (∀ z ∈ M.charpoly.roots, (minpoly ℚ z).natDegree ≤ D) ∧ M.trace = x}.Finite := by
  let _ : NeZero r := ⟨hr.ne'⟩
  apply (finite_sums (bounded_roots D) r).subset
  rintro _ ⟨M, hm, hd, rfl⟩
  refine ⟨M.charpoly.roots, ?_, ?_, M.trace_eq_sum_roots_charpoly.symm⟩
  · simpa [Matrix.charpoly_natDegree_eq_dim] using card_roots' M.charpoly
  intro z hz
  exact ⟨torsion_root M hm hz, hd z hz⟩

/-- Over a number field any eigenvalue of an r-by-r matrix satisfies a
rational polynomial of degree at most the dimension of the full matrix algebra. -/
private theorem degree_bound {r : ℕ} [NeZero r]
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] (φ : E →ₐ[ℚ] ℂ)
    (M : Matrix (Fin r) (Fin r) E) (z : ℂ) (hz : z ∈ (φ.mapMatrix M).charpoly.roots) :
    (minpoly ℚ z).natDegree ≤ Module.finrank ℚ (Matrix (Fin r) (Fin r) E) := by
  let p := minpoly ℚ M
  have ann : aeval (φ.mapMatrix M) (p.map (algebraMap ℚ ℂ)) = 0 := by
    rw [← aeval_eq_aeval_map (R := ℚ) (T := ℂ) (φ := algebraMap ℚ ℂ)
      (IsScalarTower.algebraMap_eq ℚ ℂ _).symm, aeval_algHom_apply]
    rw [show aeval M p = 0 from minpoly.aeval ℚ M, map_zero]
  have he := (Matrix.mem_spectrum_iff_isRoot_charpoly (A := φ.mapMatrix M)).mpr
    (isRoot_of_mem_roots hz)
  have root := spectrum.subset_polynomial_aeval (φ.mapMatrix M) (p.map (algebraMap ℚ ℂ))
    ⟨z, he, rfl⟩
  simp only [ann, spectrum.zero_eq, Set.mem_singleton_iff, eval_map] at root
  have dvd : minpoly ℚ z ∣ p := minpoly.dvd ℚ z root
  exact (natDegree_le_of_dvd dvd (minpoly.ne_zero
    (Algebra.IsIntegral.isIntegral (R := ℚ) M))).trans (minpoly.natDegree_le M)

private theorem torsion_map {A B : Type*} [Monoid A] [Monoid B] {F : Type*}
    [FunLike F A B] [MonoidHomClass F A B] (f : F) {x : A} (hx : IsOfFinOrder x) :
    IsOfFinOrder (f x) := by
  rw [isOfFinOrder_iff_pow_eq_one] at *
  obtain ⟨n, hn, he⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, he, map_one]⟩

/-- Specialization cannot identify distinct algebraic trace values. -/
private theorem injective_on_traces {r : ℕ} [NeZero r] (R : Subalgebra ℚ ℂ)
    (ψ : R →ₐ[ℚ] ℂ) :
    Set.InjOn ψ {x : R | ∃ M : Matrix (Fin r) (Fin r) R, IsOfFinOrder M ∧ M.trace = x} := by
  have integral (M : Matrix (Fin r) (Fin r) R) (hm : IsOfFinOrder M) :
      IsIntegral ℚ M.trace := by
    rw [← isIntegral_algHom_iff R.val Subtype.val_injective, AddMonoidHom.map_trace]
    exact integral_trace (R.val.mapMatrix M) (torsion_map R.val.mapMatrix hm)
  rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩ he
  by_contra hne
  have hu := ((integral M hM).sub (integral N hN)).isUnit (sub_ne_zero.mpr hne)
  exact (hu.map ψ).ne_zero (by rw [map_sub, he, sub_self])

/-- Finite traces for the torsion matrices over a fixed finitely generated
complex subalgebra over the rationals. -/
theorem finite_specialized_traces (r : ℕ) [NeZero r] (R : Subalgebra ℚ ℂ)
    [Algebra.FiniteType ℚ R] :
    {x : R | ∃ M : Matrix (Fin r) (Fin r) R, IsOfFinOrder M ∧ M.trace = x}.Finite := by
  obtain ⟨m, hmax⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ _
  let q := Ideal.Quotient.mkₐ ℚ m
  let φ : (R ⧸ m) →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ψ := φ.comp q
  apply Set.Finite.of_finite_image _ (injective_on_traces R ψ)
  let D := Module.finrank ℚ (Matrix (Fin r) (Fin r) (R ⧸ m))
  apply (finite_torsion_traces r D (NeZero.pos r)).subset
  rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  refine ⟨φ.mapMatrix (q.mapMatrix M), torsion_map φ.mapMatrix (torsion_map q.mapMatrix hM),
    degree_bound φ (q.mapMatrix M), ?_⟩
  rw [AddMonoidHom.map_trace]
  rfl

/-- In any finite-rank complex representation of a finitely generated
monoid, there are only finitely many possible traces of finite-order images.
For a finitely generated group, include the inverse generators in S. -/
theorem cor_6_1_torsion_traces_proof {G : Type*} [Monoid G] {r : ℕ} (hr : 0 < r)
    (ρ : G →* Matrix (Fin r) (Fin r) ℂ) (S : Finset G)
    (hS : Submonoid.closure (S : Set G) = ⊤) :
    {t : ℂ | ∃ g : G, IsOfFinOrder (ρ g) ∧ (ρ g).trace = t}.Finite := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let entries (p : S × Fin r × Fin r) := ρ p.1.val p.2.1 p.2.2
  let R := Algebra.adjoin ℚ (Set.range entries)
  have : Algebra.FiniteType ℚ R := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let φ := R.val.mapMatrix (m := Fin r)
  have hinj : Function.Injective φ := Matrix.map_injective Subtype.val_injective
  have hall : (⊤ : Submonoid G) ≤ (MonoidHom.mrange φ).comap ρ := by
    rw [← hS, Submonoid.closure_le]
    intro g hg
    have hentry (i j : Fin r) : ρ g i j ∈ R :=
      Algebra.subset_adjoin (Set.mem_range_self (f := entries) (⟨g, hg⟩, i, j))
    exact ⟨Matrix.of (fun i j => (⟨ρ g i j, hentry i j⟩ : R)), rfl⟩
  apply ((finite_specialized_traces r R).image R.val).subset
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, φ M = ρ g := hall (Submonoid.mem_top g)
  have ht : IsOfFinOrder M := by
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hinj (by rw [map_pow, hM, he, map_one])⟩
  refine ⟨M.trace, ⟨M, ht, rfl⟩, ?_⟩
  rw [AddMonoidHom.map_trace, ← hM]
  rfl

end GrothendieckKatz
