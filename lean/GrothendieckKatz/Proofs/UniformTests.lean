-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Proofs.Finiteness
public import Mathlib.Algebra.Group.Submonoid.Membership

/-! # A uniform finite list of trace tests

Use independent matrix variables for each letter, allowing a distinct
letter for each inverse. The result applies to arbitrary matrix assignments,
hence also to those satisfying any specified group relations. -/

public section
namespace GrothendieckKatz

open Submodule MvPolynomial

private abbrev Letters (ι : Type*) (r : ℕ) := Bool × ι × Fin r × Fin r

private noncomputable def generic {ι : Type*} {r : ℕ} (b : Bool) (a : ι) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Letters ι r) ℂ) :=
  Matrix.of fun i j => X (b, a, i, j)

private lemma trace_eval {ι : Type*} {r : ℕ}
    (F : Bool → ι → Matrix (Fin r) (Fin r) ℂ) (w : List ι) (b : Bool) :
    eval (fun v : Letters ι r => F v.1 v.2.1 v.2.2.1 v.2.2.2)
      (w.map (generic (r := r) b)).prod.trace = (w.map (F b)).prod.trace := by
  let φ := eval (fun v : Letters ι r => F v.1 v.2.1 v.2.2.1 v.2.2.2)
  have h : (φ.mapMatrix (m := Fin r)) ∘ generic b = F b := by
    funext a
    ext i j
    simp [φ, RingHom.mapMatrix_apply, generic]
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map, h]

/-- One finite subfamily works for every pair of assignments of rank-r
matrices. The family of tests indexed by C may be infinite. -/
theorem finite_trace_tests {ι C : Type*} [Finite ι] (r : ℕ) (word : C → List ι) :
    ∃ s : Finset C, ∀ f g : ι → Matrix (Fin r) (Fin r) ℂ,
      (∀ c ∈ s, ((word c).map f).prod.trace = ((word c).map g).prod.trace) →
      ∀ c, ((word c).map f).prod.trace = ((word c).map g).prod.trace := by
  let p (c : C) := ((word c).map (generic (r := r) true)).prod.trace -
    ((word c).map (generic (r := r) false)).prod.trace
  obtain ⟨s, _, hs⟩ := sec6_finite_sublist_proof p
  refine ⟨s, fun f g h c => ?_⟩
  let F (b : Bool) := if b then f else g
  let φ : MvPolynomial (Letters ι r) ℂ →ₐ[ℂ] ℂ :=
    aeval (fun v : Letters ι r => F v.1 v.2.1 v.2.2.1 v.2.2.2)
  have he (x : C) : φ (p x) = 0 ↔
      ((word x).map f).prod.trace = ((word x).map g).prod.trace := by
    unfold p φ
    simp only [aeval_eq_eval, map_sub, trace_eval F, sub_eq_zero]
    rfl
  exact (he c).mp (hs φ (fun x hx => (he x).mpr (h x hx)) c)

/-- Any collection of tests from a finitely generated monoid has a finite
subfamily equivalent to it simultaneously for every pair of representations. -/
theorem sec6_finite_test_list_proof {G C : Type*} [Monoid G] (r : ℕ) (S : Finset G)
    (hS : Submonoid.closure (S : Set G) = ⊤) (test : C → G) :
    ∃ J : Finset C, ∀ ρ σ : G →* Matrix (Fin r) (Fin r) ℂ,
      (∀ j ∈ J, (ρ (test j)).trace = (σ (test j)).trace) →
      ∀ c, (ρ (test c)).trace = (σ (test c)).trace := by
  have rep (c : C) : ∃ w : List S, (w.map Subtype.val).prod = test c := by
    have hc : test c ∈ Submonoid.closure (S : Set G) := hS.symm ▸ Submonoid.mem_top _
    obtain ⟨l, hl, he⟩ := Submonoid.exists_list_of_mem_closure hc
    refine ⟨l.attach.map (fun a => ⟨a.val, hl a.val a.property⟩), ?_⟩
    simpa [List.map_map, Function.comp_def] using he
  choose word hw using rep
  obtain ⟨J, hJ⟩ := finite_trace_tests r word
  have apply_word (ρ : G →* Matrix (Fin r) (Fin r) ℂ) (c : C) :
      ((word c).map (fun a => ρ a.val)).prod = ρ (test c) := by
    rw [← hw c, map_list_prod, List.map_map]
    rfl
  refine ⟨J, fun ρ σ h c => ?_⟩
  rw [← apply_word ρ, ← apply_word σ]
  apply hJ
  intro j hj
  rw [apply_word, apply_word]
  exact h j hj

end GrothendieckKatz
