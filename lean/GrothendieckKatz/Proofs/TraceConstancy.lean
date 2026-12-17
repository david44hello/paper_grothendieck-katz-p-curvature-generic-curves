-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Constancy on the analytic parameter ball -/

public section
namespace GrothendieckKatz
open Set Filter Topology

theorem prop_7_1_trace_constant_proof {m : ℕ} (V : Set (Fin m → ℂ)) (hVo : IsOpen V)
    (hVc : IsPreconnected V) (f : (Fin m → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f V)
    (T : Set ℂ) (hT : T.Countable) (Z : ℕ → Set (Fin m → ℂ))
    (hZc : ∀ n, IsClosed (Z n)) (hZi : ∀ n, interior (Z n) = ∅)
    (hval : ∀ b ∈ V, (∀ n, b ∉ Z n) → f b ∈ T) :
    ∀ b ∈ V, ∀ b' ∈ V, f b = f b' := by
  intro b hb b' hb'
  let _ : Nonempty V := ⟨⟨b, hb⟩⟩
  let _ : BaireSpace V := hVo.baireSpace
  let _ : Countable T := hT.to_subtype
  -- The parameter set is covered by exceptional sets and trace fibers.
  let cover : ℕ ⊕ T → Set V := Sum.elim
    (fun n => Subtype.val ⁻¹' Z n) (fun t => {x | f x.val = t.val})
  have closed : ∀ i, IsClosed (cover i) := by
    rintro (n | t)
    · exact (hZc n).preimage continuous_subtype_val
    · exact isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn)
        continuous_const
  have all : (⋃ i, cover i) = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    by_cases h : ∀ n, x.val ∉ Z n
    · exact ⟨Sum.inr ⟨f x.val, hval x.val x.property h⟩, rfl⟩
    · push Not at h
      obtain ⟨n, hn⟩ := h
      exact ⟨Sum.inl n, hn⟩
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed closed all
  have hopen : IsOpenMap (Subtype.val : V → (Fin m → ℂ)) := hVo.isOpenMap_subtype_val
  cases i with
  | inl n =>
    have hmem : x.val ∈ interior (Z n) := hopen.interior_preimage_subset_preimage_interior hx
    rw [hZi n] at hmem
    exact False.elim hmem
  | inr t =>
    have heq : f =ᶠ[𝓝 x.val] (fun _ => t.val) := by
      have hmem : x.val ∈ interior {y | f y = t.val} :=
        hopen.interior_preimage_subset_preimage_interior hx
      exact mem_interior_iff_mem_nhds.mp hmem
    have he := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hVc x.property heq
    exact (he hb).trans (he hb').symm

end GrothendieckKatz
