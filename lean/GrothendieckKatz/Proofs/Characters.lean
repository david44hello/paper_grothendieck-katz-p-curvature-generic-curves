-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Proofs.TraceModules
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RepresentationTheory.Subrepresentation

/-! # Equal characters of semisimple row representations

Right multiplication on row vectors gives a left action of the opposite
group. The group algebra then lets us apply the module character criterion.
-/

public section
namespace GrothendieckKatz

open Matrix
open scoped MonoidAlgebra

variable {G : Type*} [Group G] {r : ℕ}

private noncomputable def rows (ρ : G →* Matrix (Fin r) (Fin r) ℂ) :
    Representation ℂ Gᵐᵒᵖ (Fin r → ℂ) where
  toFun g := (ρ g.unop).vecMulLinear
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    rw [MulOpposite.unop_mul, map_mul]
    exact Matrix.toLinearMapRight'_mul _ _

private lemma row_semisimple (ρ : G →* Matrix (Fin r) (Fin r) ℂ)
    (hρ : ∀ W : Submodule ℂ (Fin r → ℂ), (∀ g, ∀ v ∈ W, Matrix.vecMul v (ρ g) ∈ W) →
      ∃ W' : Submodule ℂ (Fin r → ℂ), IsCompl W W' ∧ ∀ g, ∀ v ∈ W', Matrix.vecMul v (ρ g) ∈ W') :
    IsSemisimpleModule ℂ[Gᵐᵒᵖ] (rows ρ).asModule := by
  rw [isSemisimpleModule_iff]
  constructor
  intro W
  let U := Subrepresentation.ofSubmodule' (ρ := rows ρ) W
  obtain ⟨V, hV, hv⟩ := hρ U.toSubmodule
    (fun g _ h => U.apply_mem_toSubmodule (MulOpposite.op g) h)
  let V' : Subrepresentation (rows ρ) := ⟨V, fun g v h => hv g.unop v h⟩
  exact ⟨V'.asSubmodule, (Submodule.isCompl_restrictScalars_iff ℂ (s := W) (t := V'.asSubmodule)).mp hV⟩

private lemma trace_row (M : Matrix (Fin r) (Fin r) ℂ) :
    LinearMap.trace ℂ _ M.vecMulLinear = M.trace := by
  rw [← Matrix.mulVecLin_transpose]
  exact (Matrix.trace_toLin'_eq Mᵀ).trans M.trace_transpose

private lemma trace_algebra (ρ σ : G →* Matrix (Fin r) (Fin r) ℂ)
    (htr : ∀ g, (ρ g).trace = (σ g).trace) (a : ℂ[Gᵐᵒᵖ]) :
    actionTrace (rows ρ).asModule a = actionTrace (rows σ).asModule a := by
  change LinearMap.trace ℂ _ ((rows ρ).asAlgebraHom a) =
    LinearMap.trace ℂ _ ((rows σ).asAlgebraHom a)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single g c =>
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      map_smul, map_smul]
    exact congrArg (c • ·) ((trace_row (ρ g.unop)).trans
      ((htr g.unop).trans (trace_row (σ g.unop)).symm))

theorem sec6_equal_characters_proof {G : Type*} [Group G] {r : ℕ}
    (ρ σ : G →* Matrix (Fin r) (Fin r) ℂ)
    (hρ : ∀ W : Submodule ℂ (Fin r → ℂ), (∀ g, ∀ v ∈ W, Matrix.vecMul v (ρ g) ∈ W) →
      ∃ W' : Submodule ℂ (Fin r → ℂ), IsCompl W W' ∧ ∀ g, ∀ v ∈ W', Matrix.vecMul v (ρ g) ∈ W')
    (hσ : ∀ W : Submodule ℂ (Fin r → ℂ), (∀ g, ∀ v ∈ W, Matrix.vecMul v (σ g) ∈ W) →
      ∃ W' : Submodule ℂ (Fin r → ℂ), IsCompl W W' ∧ ∀ g, ∀ v ∈ W', Matrix.vecMul v (σ g) ∈ W')
    (htr : ∀ g, (ρ g).trace = (σ g).trace) :
    ∃ P : Matrix (Fin r) (Fin r) ℂ, IsUnit P ∧ ∀ g, σ g = P⁻¹ * ρ g * P := by
  have : IsSemisimpleModule ℂ[Gᵐᵒᵖ] (rows ρ).asModule := row_semisimple ρ hρ
  have : IsSemisimpleModule ℂ[Gᵐᵒᵖ] (rows σ).asModule := row_semisimple σ hσ
  obtain ⟨e⟩ := module_equiv_of_trace (trace_algebra ρ σ htr)
  let f := ((rows ρ).asModuleEquiv.symm.trans (e.restrictScalars ℂ)).trans (rows σ).asModuleEquiv
  let P := LinearMap.toMatrixRight' f.toLinearMap
  have hf : Matrix.toLinearMapRight' P = f.toLinearMap :=
    LinearMap.toMatrixRight'.symm_apply_apply _
  have hP : IsUnit P := Matrix.vecMul_injective_iff_isUnit.mp <| by
    change Function.Injective (Matrix.toLinearMapRight' P)
    rw [hf]
    exact f.injective
  refine ⟨P, hP, fun g => ?_⟩
  have commute : ρ g * P = P * σ g := by
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_mul, hf]
    apply LinearMap.ext
    intro v
    have he := e.map_smul (MonoidAlgebra.single (MulOpposite.op g) (1 : ℂ))
      ((rows ρ).asModuleEquiv.symm v)
    rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at he
    exact he
  rw [mul_assoc, commute, Matrix.nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det P).mp hP)]

end GrothendieckKatz
