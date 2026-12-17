-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Proofs.TraceConstancy
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement

/-! # Passing from a dense set of finite monodromy fibers to all fibers

The finite-image fibers have the same kernel when their characters agree.
Detect this kernel by averaging powers of an individual torsion matrix.
Continuity then propagates each relation to the whole parameter space.
-/

public section
namespace GrothendieckKatz

open Set
variable {r : ℕ} {G : Type*} [Group G]

private theorem eq_one_of_power_traces (M : Matrix (Fin r) (Fin r) ℂ)
    (h : IsOfFinOrder M) (ht : ∀ i : ℕ, (M ^ i).trace = (1 : Matrix (Fin r) (Fin r) ℂ).trace) :
    M = 1 := by
  obtain ⟨n, hn, hp⟩ := h.exists_pow_eq_one
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let P := (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, M ^ i
  have fixed : P * M = P := by
    have hsum := geom_sum_mul M n
    rw [hp, sub_self, mul_sub, mul_one, sub_eq_zero] at hsum
    exact (smul_mul_assoc _ _ _).trans (congrArg (fun x => (n : ℂ)⁻¹ • x) hsum)
  have powers (i : ℕ) : P * M ^ i = P := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, fixed]
  have idem : IsIdempotentElem P := by
    change P * ((n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, M ^ i) = P
    rw [mul_smul_comm, Finset.mul_sum]
    simp only [powers, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hne]
  have tr : (1 - P).trace = 0 := by
    rw [Matrix.trace_sub, sub_eq_zero]
    unfold P
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp only [ht, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hne]
  have hlin := idem.one_sub.map Matrix.toLinAlgEquiv'
  have eq : 1 - P = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_zero]
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hlin
    exact (Matrix.trace_toLin'_eq (1 - P)).trans tr
  rw [← sub_eq_zero.mp eq, one_mul] at fixed
  exact fixed

private theorem torsion_of_finite_range (ρ : G →* Matrix (Fin r) (Fin r) ℂ)
    (h : (Set.range ρ).Finite) (g : G) : IsOfFinOrder (ρ g) := by
  have : Finite (Set.range ρ) := h.to_subtype
  obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => Set.rangeFactorization ρ (g ^ i))
  have hpow : ρ (g ^ a) = ρ (g ^ b) := congrArg Subtype.val he
  wlog hab : a < b generalizing a b
  · exact this b a hne.symm he.symm hpow.symm (by omega)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨b-a, by omega, ?_⟩
  calc
    _ = ρ (g ^ (b-a) * g ^ a * (g ^ a)⁻¹) := by rw [mul_inv_cancel_right, map_pow]
    _ = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hab.le, map_mul, ← hpow, ← map_mul, mul_inv_cancel, map_one]

/-- For a continuous family with constant traces, a dense set of finite-image
fibers forces finite image at every point. No semisimplicity is assumed. -/
theorem finite_image_of_dense {X : Type*} [TopologicalSpace X]
    (ρ : X → G →* Matrix (Fin r) (Fin r) ℂ) (hcont : ∀ g, Continuous fun x => ρ x g)
    (htr : ∀ x y g, (ρ x g).trace = (ρ y g).trace)
    (hd : Dense {x | (Set.range (ρ x)).Finite}) (b : X) :
    (Set.range (ρ b)).Finite := by
  let _ : Nonempty X := ⟨b⟩
  obtain ⟨a, ha⟩ := hd.nonempty
  have ker (g : G) (hg : ρ a g = 1) : ρ b g = 1 := by
    have eq : Set.EqOn (fun x => ρ x g) (fun _ => 1) {x | (Set.range (ρ x)).Finite} := by
      intro x hx
      apply eq_one_of_power_traces _ (torsion_of_finite_range (ρ x) hx g)
      intro i
      rw [← map_pow, htr x a, map_pow, hg, one_pow]
    exact eq.closure (hcont g) continuous_const (hd b)
  have rel (g h : G) (e : ρ a g = ρ a h) : ρ b g = ρ b h := by
    have hker := ker (g * h⁻¹) (by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one])
    rw [← inv_mul_cancel_right g h, map_mul, hker, one_mul]
  have : Finite (Set.range (ρ a)) := Set.Finite.to_subtype ha
  apply (Set.finite_range (fun z => ρ b (Set.rangeSplitting (ρ a) z))).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨Set.rangeFactorization (ρ a) g, rel _ _ (Set.apply_rangeSplitting _ _)⟩

/-- The analytic part of the specialization argument: a countable trace
constraint off a countable union of nowhere dense closed sets, together with
a dense set of finite-image fibers, suffices. -/
theorem prop_7_1_finite_image_proof {G : Type*} [Group G] {r m : ℕ} (V : Set (Fin m → ℂ))
    (hVo : IsOpen V) (hVc : IsPreconnected V) (ρ : (Fin m → ℂ) → G →* Matrix (Fin r) (Fin r) ℂ)
    (hcont : ∀ g, ContinuousOn (fun y => ρ y g) V)
    (han : ∀ g, AnalyticOnNhd ℂ (fun y => (ρ y g).trace) V)
    (T : Set ℂ) (hT : T.Countable) (Z : ℕ → Set (Fin m → ℂ))
    (hZc : ∀ n, IsClosed (Z n)) (hZi : ∀ n, interior (Z n) = ∅)
    (hval : ∀ b ∈ V, (∀ n, b ∉ Z n) → ∀ g, (ρ b g).trace ∈ T)
    (hd : Dense {x : V | (Set.range (ρ x.val)).Finite}) (b : V) :
    (Set.range (ρ b.val)).Finite := by
  apply finite_image_of_dense (fun x : V => ρ x.val)
    (fun g => continuousOn_iff_continuous_domRestrict.mp (hcont g)) _ hd b
  intro x y g
  exact prop_7_1_trace_constant_proof V hVo hVc _ (han g) T hT Z hZc hZi
    (fun z hz hg => hval z hz hg g) x.val x.property y.val y.property

end GrothendieckKatz
