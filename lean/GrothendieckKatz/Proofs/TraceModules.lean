-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The character criterion over a complex algebra

Cancel an isomorphic direct summand whenever a nonzero module map exists.
In the remaining case projection onto either factor commutes with the entire
module endomorphism ring. Jacobson density realizes it by a single algebra
element, so equal characters force the remaining dimensions to be zero.
-/

public section
namespace GrothendieckKatz
open Module LinearMap
universe u v
variable {A : Type v} [Ring A] [Algebra ℂ A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] [Module A M] [Module A N]
    [IsScalarTower ℂ A M] [IsScalarTower ℂ A N]
    [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]

@[expose] noncomputable def actionTrace (M : Type u) [AddCommGroup M]
    [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] (a : A) : ℂ :=
  LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M a)

omit [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] in
private lemma trace_equiv (e : M ≃ₗ[A] N) (a : A) :
    actionTrace M a = actionTrace N a := by
  have eq : (e.restrictScalars ℂ).conj (Algebra.lsmul ℂ ℂ M a) = Algebra.lsmul ℂ ℂ N a := by
    ext y
    change e (a • e.symm y) = a • y
    rw [map_smul, e.apply_symm_apply]
  exact (LinearMap.trace_conj' (Algebra.lsmul ℂ ℂ M a) (e.restrictScalars ℂ)).symm.trans
    (congrArg (LinearMap.trace ℂ N) eq)

private lemma trace_split (P Q : Submodule A M) (h : IsCompl P Q) (a : A) :
    actionTrace M a = actionTrace P a + actionTrace Q a := by
  have : FiniteDimensional ℂ P := inferInstanceAs (FiniteDimensional ℂ (P.restrictScalars ℂ))
  have : FiniteDimensional ℂ Q := inferInstanceAs (FiniteDimensional ℂ (Q.restrictScalars ℂ))
  rw [trace_equiv (P.prodEquivOfIsCompl Q h).symm]
  exact LinearMap.trace_prodMap' (Algebra.lsmul ℂ ℂ P a) (Algebra.lsmul ℂ ℂ Q a)

variable [IsSemisimpleModule A M] [IsSemisimpleModule A N]

private lemma separate_summands (hf : ∀ f : M →ₗ[A] N, f = 0)
    (hg : ∀ g : N →ₗ[A] M, g = 0) :
    ∃ a : A, (∀ m : M, a • m = m) ∧ (∀ n : N, a • n = 0) := by
  have sem : IsSemisimpleModule A (M × N) := by
    have ht : IsSemisimpleModule A (⊤ : Submodule A (M × N)) := by
      rw [← LinearMap.sup_range_inl_inr]
      exact (IsSemisimpleModule.range _).sup (IsSemisimpleModule.range _)
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  let p : Module.End (Module.End A (M × N)) (M × N) :=
    { toFun := fun z => (z.1, 0)
      map_add' := by intro x y; simp
      map_smul' := by
        intro f z
        have hz : (f (z.1, 0)).2 = 0 :=
          LinearMap.congr_fun (hf ((snd A M N).comp (f.comp (inl A M N)))) z.1
        have hw : (f (0, z.2)).1 = 0 :=
          LinearMap.congr_fun (hg ((fst A M N).comp (f.comp (inr A M N)))) z.2
        change ((f z).1, 0) = f (z.1, 0)
        apply Prod.ext
        · change (f z).1 = (f (z.1, 0)).1
          have he : f z = f (z.1, 0) + f (0, z.2) := by rw [← map_add]; simp
          rw [he, Prod.fst_add, hw, add_zero]
        · exact hz.symm }
  have : Module.Finite (Module.End A (M × N)) (M × N) :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective p
  exact ⟨a, fun m => congrArg Prod.fst (LinearMap.congr_fun ha (m, 0)),
    fun n => congrArg Prod.snd (LinearMap.congr_fun ha (0, n))⟩

private lemma trivial_of_separate (hf : ∀ f : M →ₗ[A] N, f = 0)
    (hg : ∀ g : N →ₗ[A] M, g = 0) (ht : ∀ a : A, actionTrace M a = actionTrace N a) :
    Subsingleton M := by
  obtain ⟨a, hm, hn⟩ := separate_summands hf hg
  have em : Algebra.lsmul ℂ ℂ M a = LinearMap.id := LinearMap.ext hm
  have en : Algebra.lsmul ℂ ℂ N a = 0 := LinearMap.ext hn
  specialize ht a
  unfold actionTrace at ht
  rw [em, en, trace_id, map_zero, Nat.cast_eq_zero] at ht
  exact (Module.finrank_eq_zero_iff_of_free ℂ M).mp ht

private lemma cancel_image (f : M →ₗ[A] N) (hf : f ≠ 0)
    (ht : ∀ a : A, actionTrace M a = actionTrace N a) :
    ∃ (P : Submodule A M) (Q : Submodule A N),
      finrank ℂ P + finrank ℂ Q < finrank ℂ M + finrank ℂ N ∧
      (∀ a : A, actionTrace P a = actionTrace Q a) ∧
      Nonempty ((P ≃ₗ[A] Q) → (M ≃ₗ[A] N)) := by
  obtain ⟨U, hu⟩ := exists_isCompl f.ker
  obtain ⟨Q, hq⟩ := exists_isCompl f.range
  let e : U ≃ₗ[A] f.range :=
    (f.ker.quotientEquivOfIsCompl U hu).symm.trans f.quotKerEquivRange
  refine ⟨f.ker, Q, ?_, ?_, ⟨fun e' => ?_⟩⟩
  · have h₁ : finrank ℂ f.ker < finrank ℂ M :=
      Submodule.finrank_lt (s := f.ker.restrictScalars ℂ)
        (fun he => hf (ker_eq_top.mp ((Submodule.restrictScalars_eq_top_iff ℂ A M).mp he)))
    have h₂ : finrank ℂ Q ≤ finrank ℂ N := (Q.restrictScalars ℂ).finrank_le
    exact Nat.add_lt_add_of_lt_of_le h₁ h₂
  · intro a
    specialize ht a
    rw [trace_split _ _ hu, trace_split _ _ hq.symm, trace_equiv e] at ht
    exact add_right_cancel ht
  · exact ((f.ker.prodEquivOfIsCompl U hu).symm.trans (e'.prodCongr e)).trans
      (Q.prodEquivOfIsCompl f.range hq.symm)

/-- Equal traces on all elements of the algebra determine a finite-dimensional
semisimple complex module up to isomorphism. -/
theorem module_equiv_of_trace (ht : ∀ a : A, actionTrace M a = actionTrace N a) :
    Nonempty (M ≃ₗ[A] N) := by
  suffices aux : ∀ (n : ℕ) (P Q : Type u) [AddCommGroup P] [AddCommGroup Q]
      [Module ℂ P] [Module ℂ Q] [Module A P] [Module A Q]
      [IsScalarTower ℂ A P] [IsScalarTower ℂ A Q] [FiniteDimensional ℂ P]
      [FiniteDimensional ℂ Q] [IsSemisimpleModule A P] [IsSemisimpleModule A Q],
      finrank ℂ P + finrank ℂ Q = n → (∀ a : A, actionTrace P a = actionTrace Q a) →
      Nonempty (P ≃ₗ[A] Q) from aux _ M N rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P Q _ _ _ _ _ _ _ _ _ _ _ _ hn he
    by_cases hf : ∃ f : P →ₗ[A] Q, f ≠ 0
    · obtain ⟨f, hne⟩ := hf
      obtain ⟨U, V, hlt, huv, ⟨build⟩⟩ := cancel_image f hne he
      have : FiniteDimensional ℂ U := inferInstanceAs (FiniteDimensional ℂ (U.restrictScalars ℂ))
      have : FiniteDimensional ℂ V := inferInstanceAs (FiniteDimensional ℂ (V.restrictScalars ℂ))
      exact (ih _ (hlt.trans_eq hn) U V rfl huv).map build
    push Not at hf
    by_cases hg : ∃ g : Q →ₗ[A] P, g ≠ 0
    · obtain ⟨g, hne⟩ := hg
      obtain ⟨V, U, hlt, hvu, ⟨build⟩⟩ := cancel_image g hne (fun a => (he a).symm)
      have : FiniteDimensional ℂ U := inferInstanceAs (FiniteDimensional ℂ (U.restrictScalars ℂ))
      have : FiniteDimensional ℂ V := inferInstanceAs (FiniteDimensional ℂ (V.restrictScalars ℂ))
      rw [Nat.add_comm] at hn
      exact (ih _ (hlt.trans_eq hn) V U rfl hvu).map (fun e => (build e).symm)
    push Not at hg
    have : Subsingleton P := trivial_of_separate hf hg he
    have : Subsingleton Q := trivial_of_separate hg hf (fun a => (he a).symm)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end GrothendieckKatz
