-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Abel

/-! # Solvability from a filtration with trivial successive actions

For a matrix X consider the number of levels by which X - 1 lowers
the filtration. Products preserve a lower bound on this number. Taking
commutators doubles the lower bound, so the derived series terminates.
-/

public section
namespace GrothendieckKatz

open Matrix
open scoped commutatorElement

variable {r : ℕ} {H : Type*} [Group H]
    (F : H →* Matrix (Fin r) (Fin r) ℂ)
    (V : ℕ → Submodule ℂ (Fin r → ℂ))

private def Lowers (k : ℕ) (x : H) : Prop :=
  ∀ i, ∀ v ∈ V (i + k), v ᵥ* F x - v ∈ V i

variable {F V} {k : ℕ} {x y : H}

private lemma Lowers.preserves (hx : Lowers F V k x) (hmono : Monotone V)
    {i : ℕ} {v : Fin r → ℂ} (hv : v ∈ V i) : v ᵥ* F x ∈ V i := by
  have he := hx i v (hmono (Nat.le_add_right i k) hv)
  simpa only [sub_add_cancel] using (V i).add_mem he hv

private lemma Lowers.prod (hx : Lowers F V k x) (hy : Lowers F V k y) (hmono : Monotone V) :
    Lowers F V k (x * y) := by
  intro i v hv
  have he := (V i).add_mem (hy.preserves hmono (hx i v hv)) (hy i v hv)
  rwa [map_mul, ← vecMul_vecMul, ← sub_add_sub_cancel (v ᵥ* F x ᵥ* F y) (v ᵥ* F y),
    ← sub_vecMul]

private lemma Lowers.commutator (hx : Lowers F V k x) (hy : Lowers F V k y)
    (hxi : Lowers F V k x⁻¹) (hyi : Lowers F V k y⁻¹) (hk : 0 < k) (hmono : Monotone V) :
    Lowers F V (k+1) ⁅x,y⁆ := by
  intro i v hv
  have hv' : v ∈ V (i+k+k) := hmono (by omega : i+(k+1) ≤ i+k+k) hv
  have cross : v ᵥ* F (x*y) - v ᵥ* F (y*x) ∈ V i := by
    have hd := (V i).sub_mem (hy i _ (hx (i+k) v hv')) (hx i _ (hy (i+k) v hv'))
    convert hd using 1
    simp only [map_mul, sub_vecMul, vecMul_vecMul]
    abel
  have he := hyi.preserves hmono (hxi.preserves hmono cross)
  rw [sub_vecMul, sub_vecMul] at he
  simp only [vecMul_vecMul, ← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one,
    vecMul_one] at he
  exact he

private def filtrationSubgroup (F : H →* Matrix (Fin r) (Fin r) ℂ)
    (V : ℕ → Submodule ℂ (Fin r → ℂ)) (hmono : Monotone V) (k : ℕ) : Subgroup H where
  carrier := {x | Lowers F V k x ∧ Lowers F V k x⁻¹}
  one_mem' := by simp [Lowers]
  mul_mem' := by
    rintro x y ⟨hx, hxi⟩ ⟨hy, hyi⟩
    exact ⟨hx.prod hy hmono, by rw [_root_.mul_inv_rev]; exact hyi.prod hxi hmono⟩
  inv_mem' := by
    rintro x ⟨hx, hxi⟩
    exact ⟨hxi, by rw [inv_inv]; exact hx⟩

private lemma derived_lowers (hmono : Monotone V) (h : ∀ x, Lowers F V 1 x) (n : ℕ) :
    derivedSeries H n ≤ filtrationSubgroup F V hmono (n+1) := by
  induction n with
  | zero => exact fun x _ => ⟨h x, h x⁻¹⟩
  | succ n ih =>
    rw [derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨hx', hxi⟩ := ih hx
    obtain ⟨hy', hyi⟩ := ih hy
    exact ⟨hx'.commutator hy' hxi hyi (Nat.succ_pos _) hmono, by
      rw [commutatorElement_inv]
      exact hy'.commutator hx' hyi hxi (Nat.succ_pos _) hmono⟩

theorem prop_7_1_solvable_proof {G : Type*} [Group G] {r : ℕ} (ρ : G →* GL (Fin r) ℂ)
    (N : Subgroup G) (m : ℕ) (V : ℕ → Submodule ℂ (Fin r → ℂ)) (hmono : Monotone V)
    (h0 : V 0 = ⊥) (htop : V m = ⊤)
    (htriv : ∀ u ∈ N, ∀ i, ∀ v ∈ V (i + 1),
      Matrix.vecMul v (ρ u : Matrix (Fin r) (Fin r) ℂ) - v ∈ V i) :
    Group.IsSolvable (N.map ρ) := by
  let F : (N.map ρ) →* Matrix (Fin r) (Fin r) ℂ := (Units.coeHom _).comp (N.map ρ).subtype
  have hall (x : N.map ρ) : Lowers F V 1 x := by
    obtain ⟨u, hu, he⟩ := x.property
    change ∀ i, ∀ v ∈ V (i + 1), v ᵥ* (x.val : Matrix (Fin r) (Fin r) ℂ) - v ∈ V i
    rw [← he]
    exact htriv u hu
  refine ⟨m, le_bot_iff.mp ?_⟩
  intro x hx
  have step := (derived_lowers hmono hall m hx).1
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext_iff_vecMul.mpr
  intro v
  have hv := step 0 v (hmono (by omega : m ≤ 0 + (m+1))
    (show v ∈ V m by rw [htop]; trivial))
  rw [h0, Submodule.mem_bot, sub_eq_zero] at hv
  change v ᵥ* F x = v ᵥ* (1 : Matrix (Fin r) (Fin r) ℂ)
  rw [vecMul_one, hv]

end GrothendieckKatz
