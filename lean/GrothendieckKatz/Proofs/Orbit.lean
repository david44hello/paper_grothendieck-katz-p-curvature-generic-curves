-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# The finite orbit of §6

The stabilizer of a point in an action on a finite set has finitely many cosets. Its orbit
through `x` injects into the finite set of trace tuples with values in `F`. The whole orbit is the
union of the translates of that orbit by coset representatives.
-/

@[expose] public section

namespace GrothendieckKatz

theorem sec6_finite_orbit_proof {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
    [Finite Y] (w : Y) {n : ℕ} (τ : X → Fin n → ℂ) (hτ : Function.Injective τ) (F : Set ℂ)
    (hF : F.Finite) (x : X) (hx : ∀ γ ∈ MulAction.stabilizer Γ w, ∀ k, τ (γ • x) k ∈ F) :
    (MulAction.orbit Γ x).Finite := by
  set H := MulAction.stabilizer Γ w with hH
  have hcosets : Finite (Γ ⧸ H) := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ w)
  -- the translates of `x` by the stabilizer form a finite set
  set O : Set X := (fun h : H => (h : Γ) • x) '' Set.univ with hO
  have hOfin : O.Finite := by
    have hpi : (Set.univ.pi (fun _ : Fin n => F)).Finite := Set.Finite.pi (fun _ => hF)
    refine (hpi.preimage hτ.injOn).subset ?_
    rintro _ ⟨h, -, rfl⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact fun k => hx (h : Γ) h.2 k
  -- every point of the orbit is a coset representative applied to a point of `O`
  have hcover : MulAction.orbit Γ x ⊆
      (fun p : (Γ ⧸ H) × X => (Quotient.out p.1 : Γ) • p.2) '' (Set.univ ×ˢ O) := by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H γ
    refine ⟨((γ : Γ ⧸ H), (h⁻¹ : H) • x), ⟨Set.mem_univ _, ⟨h⁻¹, Set.mem_univ _, rfl⟩⟩, ?_⟩
    simp only
    rw [hh, Subgroup.smul_def, smul_smul, Subgroup.coe_inv, mul_inv_cancel_right]
  exact ((Set.finite_univ.prod hOfin).image _).subset hcover

end GrothendieckKatz
