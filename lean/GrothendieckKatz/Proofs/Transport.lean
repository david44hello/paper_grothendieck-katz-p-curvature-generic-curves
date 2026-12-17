-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.Algebra.Algebra.Bilinear
public import GrothendieckKatz.Defs
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Paired transports and the common handle for two strands -/

open Module Submodule
open scoped TensorProduct
public section
namespace GrothendieckKatz

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

private lemma positive_rank {W : Submodule ℂ A} {x : A} (hx : x ∈ W) (hne : x ≠ 0) :
    0 < finrank ℂ W :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, fun e => hne (congrArg Subtype.val e)⟩

/-- Two monotone flags, read in opposite directions, have a common stationary
step when the total dimension available for strict changes is too small. -/
theorem common_step (L R : ℕ → Submodule ℂ A) (h : ℕ)
    (inc : Monotone L) (dec : Antitone R)
    (budget : finrank ℂ A + finrank ℂ A < h + finrank ℂ (L 0) + finrank ℂ (R h)) :
    ∃ t < h, L t = L (t+1) ∧ R (t+1) = R t := by
  by_contra fail
  have cost (n : ℕ) (hn : n ≤ h) :
      n + finrank ℂ (L 0) + finrank ℂ (R n) ≤ finrank ℂ (L n) + finrank ℂ (R 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih (Nat.le_of_succ_le hn)
      have stepL : L n ≤ L (n+1) := inc (Nat.le_succ n)
      have stepR : R (n+1) ≤ R n := dec (Nat.le_succ n)
      have hL := Submodule.finrank_mono stepL
      have hR := Submodule.finrank_mono stepR
      by_cases hl : L n = L (n+1)
      · have hr : R (n+1) ≠ R n := fun hr => fail ⟨n, hn, hl, hr⟩
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne stepR hr)
        omega
      · have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne stepL hl)
        omega
  exact (not_le.mpr budget) ((cost h le_rfl).trans
    (Nat.add_le_add (L h).finrank_le (R 0).finrank_le))

/-- Prefix dependence for the first strand and suffix dependence for the second.
With zero-based indices the shared band is numbered t+1 in the paper. -/
theorem common_prefix (f g : ℕ → A) (h : ℕ) (hf : f 0 ≠ 0) (hg : g h ≠ 0)
    (hh : 2 * finrank ℂ A ≤ h + 1) :
    ∃ t < h, f (t+1) ∈ span ℂ (f '' Set.Iic t) ∧
      g t ∈ span ℂ (g '' Set.Icc (t+1) h) := by
  let L (t : ℕ) := span ℂ (f '' Set.Iic t)
  let R (t : ℕ) := span ℂ (g '' Set.Icc t h)
  have inc : Monotone L := fun _ _ hab =>
    span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hab))
  have dec : Antitone R := fun _ _ hab =>
    span_mono (Set.image_mono (Set.Icc_subset_Icc hab le_rfl))
  have hl : 0 < finrank ℂ (L 0) := positive_rank (subset_span ⟨0, Set.mem_Iic.mpr le_rfl, rfl⟩) hf
  have hr : 0 < finrank ℂ (R h) := positive_rank (subset_span ⟨h, ⟨le_rfl, le_rfl⟩, rfl⟩) hg
  obtain ⟨t, ht, hL, hR⟩ := common_step L R h inc dec (by omega)
  refine ⟨t, ht, ?_, ?_⟩
  · change f (t+1) ∈ L t
    rw [hL]
    exact subset_span ⟨t+1, Set.mem_Iic.mpr le_rfl, rfl⟩
  · change g t ∈ R (t+1)
    rw [hR]
    exact subset_span ⟨t, ⟨le_rfl, ht.le⟩, rfl⟩

private def endpoint (back : Bool) (x : Aˣ) : A :=
  if back then (x : A) else ↑(x⁻¹)

omit [Algebra ℂ A] [FiniteDimensional ℂ A] in
private lemma endpoint_ne [Nontrivial A] (back : Bool) (x : Aˣ) :
    endpoint back x ≠ 0 := by
  cases back
  · exact x⁻¹.ne_zero
  · exact x.ne_zero

omit [FiniteDimensional ℂ A] in
private lemma segment_span (back : Bool) (P : ℕ → Aˣ) (s : Set ℕ) (i : ℕ)
    (dep : endpoint back (P i) ∈ span ℂ ((endpoint back ∘ P) '' s)) :
    (1 : A) ∈ span ℂ ((fun j => segment back (P j) (P i)) '' s) := by
  cases back
  · have hm := apply_mem_span_image_of_mem_span (LinearMap.mulRight ℂ (P i : A)) dep
    rw [Set.image_image] at hm
    change (↑((P i)⁻¹) : A) * ↑(P i) ∈ _ at hm
    rw [Units.inv_mul] at hm
    exact hm
  · have hm := apply_mem_span_image_of_mem_span (LinearMap.mulLeft ℂ (↑((P i)⁻¹) : A)) dep
    rw [Set.image_image] at hm
    change (↑((P i)⁻¹) : A) * ↑(P i) ∈ _ at hm
    rw [Units.inv_mul] at hm
    exact hm

/-- The one-flag version also applies to word spaces. -/
theorem stationary_step (L : ℕ → Submodule ℂ A) (h : ℕ) (inc : Monotone L)
    (hl : 0 < finrank ℂ (L 0)) (hh : finrank ℂ A ≤ h) :
    ∃ t < h, L t = L (t+1) := by
  have top_rank : finrank ℂ (⊤ : Submodule ℂ A) = finrank ℂ A := finrank_top _ _
  obtain ⟨t, ht, he, _⟩ := common_step L (fun _ => ⊤) h inc (fun _ _ _ => le_rfl)
    (by omega)
  exact ⟨t, ht, he⟩

/-- Adjacent endpoints, with either direction allowed. -/
theorem adjacent_span [Nontrivial A] (P : ℕ → Aˣ) (back : Bool)
    (d : ℕ) (hd : finrank ℂ A ≤ d) :
    ∃ t < d, (1 : A) ∈ span ℂ ((fun j => segment back (P j) (P (t+1))) '' Set.Iic t) := by
  let f := endpoint back ∘ P
  let L (t : ℕ) := span ℂ (f '' Set.Iic t)
  have inc : Monotone L := fun _ _ hab =>
    span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hab))
  have start : f 0 ∈ L 0 := subset_span ⟨0, Set.mem_Iic.mpr le_rfl, rfl⟩
  obtain ⟨t, ht, he⟩ := stationary_step L d inc (positive_rank start (endpoint_ne _ _)) hd
  refine ⟨t, ht, segment_span back P _ _ ?_⟩
  change f (t+1) ∈ L t
  rw [he]
  exact subset_span ⟨t+1, Set.mem_Iic.mpr le_rfl, rfl⟩

/-- A linear test of words vanishing at the unit detects any discrepancy
on a word of positive length strictly below the dimension. -/
theorem short_word [Nontrivial A] {ι : Type*} (gen : ι → A) (test : A →ₗ[ℂ] ℂ)
    (unit : test 1 = 0) (word : List ι) (hw : test (word.map gen).prod ≠ 0) :
    ∃ w : List ι, 0 < w.length ∧ w.length < finrank ℂ A ∧ test (w.map gen).prod ≠ 0 := by
  let S (t : ℕ) : Set A := {x | ∃ w : List ι, w.length ≤ t ∧ (w.map gen).prod = x}
  let L (t : ℕ) := span ℂ (S t)
  have inc : Monotone L := by
    intro n m hnm
    apply span_mono
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.trans hnm, rfl⟩
  have one (t : ℕ) : (1 : A) ∈ L t := subset_span ⟨[], Nat.zero_le _, rfl⟩
  obtain ⟨t, ht, he⟩ := stationary_step L _ inc (positive_rank (one 0) one_ne_zero) le_rfl
  have closed (a : ι) {x : A} (hx : x ∈ L t) : gen a * x ∈ L t := by
    rw [he]
    have hm := apply_mem_span_image_of_mem_span (LinearMap.mulLeft ℂ (gen a)) hx
    refine span_mono ?_ hm
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨a :: w, Nat.succ_le_succ hw, rfl⟩
  have contains (w : List ι) : (w.map gen).prod ∈ L t := by
    induction w with
    | nil => exact one t
    | cons a _ ih => exact closed a ih
  by_contra fail
  have vanishes : L t ≤ LinearMap.ker test := by
    apply span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    apply LinearMap.mem_ker.mpr
    by_cases emp : w = []
    · simpa [emp] using unit
    · exact Classical.byContradiction fun hn => fail ⟨w, List.length_pos_iff.mpr emp, hw.trans_lt ht, hn⟩
  exact hw (LinearMap.mem_ker.mp (vanishes (contains word)))

theorem formula_3_dim_proof (r : ℕ) :
    Module.finrank ℂ (Paired r) = 2 * r ^ 2 ∧ traceDiff r 1 = 0 := by
  exact ⟨by simp [Paired, finrank_prod, finrank_matrix, two_mul, sq], sub_self _⟩

theorem lemma_2_1_proof {G : Type*} [Group G] {r : ℕ} (ρ₁ ρ₂ : G →* Matrix (Fin r) (Fin r) ℂ)
    (S : Set G) (hS : Submonoid.closure S = ⊤)
    (hne : ∃ g : G, (ρ₁ g).trace ≠ (ρ₂ g).trace) :
    ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ 1 ≤ w.length ∧ w.length ≤ 2 * r ^ 2 - 1 ∧
      (ρ₁ w.prod).trace ≠ (ρ₂ w.prod).trace := by
  obtain ⟨g, hg⟩ := hne
  have hr : 0 < r := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact hg (congrArg Matrix.trace (Subsingleton.elim _ _))
  let _ : NeZero r := ⟨hr.ne'⟩
  let ρ := ρ₁.prod ρ₂
  let gen : S → Paired r := fun a => ρ a.val
  have prod (u : List S) : (u.map gen).prod = ρ (u.map Subtype.val).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  have hg' : g ∈ Submonoid.closure S := hS.symm ▸ Submonoid.mem_top g
  obtain ⟨l, hl, hlg⟩ := Submonoid.exists_list_of_mem_closure hg'
  let v : List S := l.attach.map fun a => ⟨a.val, hl a.val a.property⟩
  have hv : v.map Subtype.val = l := by simp [v, List.map_map, Function.comp_def]
  have hd : traceDiff r (v.map gen).prod ≠ 0 := by
    rw [prod, hv, hlg]
    exact sub_ne_zero.mpr hg
  obtain ⟨u, hu, hub, hut⟩ := short_word gen (traceDiff r) (formula_3_dim_proof r).2 v hd
  rw [(formula_3_dim_proof r).1] at hub
  rw [prod] at hut
  refine ⟨u.map Subtype.val, ?_, by rw [List.length_map]; exact hu, ?_, sub_ne_zero.mp hut⟩
  · intro s hs
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
    exact z.property
  · rw [List.length_map]
    omega

omit [FiniteDimensional ℂ A] in
private lemma reindex_left {t : ℕ} (f : ℕ → A) {x : A}
    (hx : x ∈ span ℂ (f '' Set.Iic t)) :
    x ∈ span ℂ ((fun j => f (j-1)) '' Set.Icc 1 (t+1)) := by
  refine span_mono ?_ hx
  rintro _ ⟨j, hj, rfl⟩
  change j ≤ t at hj
  exact ⟨j+1, ⟨Nat.le_add_left _ _, Nat.succ_le_succ hj⟩, rfl⟩

theorem lemma_2_2_proof {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    (B : ℕ → Aˣ) (back : Bool) :
    ∃ i ∈ Finset.Icc 1 (Module.finrank ℂ A),
      (1 : A) ∈ Submodule.span ℂ
        ((fun j => segment back (prefixProd B (j - 1)) (prefixProd B i)) '' Set.Icc 1 i) := by
  obtain ⟨t, ht, he⟩ := adjacent_span (prefixProd B) back _ le_rfl
  have hleft := reindex_left (t := t)
    (fun j => segment back (prefixProd B j) (prefixProd B (t+1))) he
  exact ⟨t+1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ht⟩, hleft⟩

theorem lemma_3_1_proof {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    (bandB bandA : ℕ → Aˣ) (back₁ back₂ : Bool) (h : ℕ)
    (hh : 2 * Module.finrank ℂ A - 1 ≤ h) :
    ∃ i ∈ Finset.Icc 1 h, ∃ c e : ℕ → ℂ,
      (1 : A) ⊗ₜ[ℂ] (1 : A) =
        ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc i h,
          (c j * e k) • (segment back₁ (prefixProd bandB (j - 1)) (prefixProd bandB i) ⊗ₜ[ℂ]
            segment back₂ (prefixProd bandA (i - 1)) (prefixProd bandA k)) := by
  let P := prefixProd bandB
  let Q := prefixProd bandA
  obtain ⟨t, ht, hl, hr⟩ := common_prefix (endpoint back₁ ∘ P) (endpoint (!back₂) ∘ Q) h
    (endpoint_ne _ _) (endpoint_ne _ _) (by omega)
  let U (j : ℕ) := segment back₁ (P (j-1)) (P (t+1))
  let V (k : ℕ) := segment back₂ (Q t) (Q k)
  have left : (1 : A) ∈ span ℂ (U '' (Finset.Icc 1 (t+1) : Set ℕ)) := by
    rw [Finset.coe_Icc]
    have hleft := reindex_left (t := t) (fun j => segment back₁ (P j) (P (t+1)))
      (segment_span back₁ P (Set.Iic t) (t+1) hl)
    exact hleft
  have right : (1 : A) ∈ span ℂ (V '' (Finset.Icc (t+1) h : Set ℕ)) := by
    rw [Finset.coe_Icc]
    have rev := segment_span (!back₂) Q (Set.Icc (t+1) h) t hr
    unfold V
    cases back₂ <;> exact rev
  obtain ⟨c, hc⟩ := (mem_span_image_finset_iff_exists_fun' ℂ).mp left
  obtain ⟨e, he⟩ := (mem_span_image_finset_iff_exists_fun' ℂ).mp right
  refine ⟨t+1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ht⟩, c, e, ?_⟩
  calc
    _ = (∑ j ∈ Finset.Icc 1 (t+1), c j • U j) ⊗ₜ[ℂ]
        (∑ k ∈ Finset.Icc (t+1) h, e k • V k) := by rw [hc, he]
    _ = _ := by
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
      exact Finset.sum_comm

end GrothendieckKatz
