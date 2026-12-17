-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrothendieckKatz.Defs
public import GrothendieckKatz.Proofs.Filtration
public import GrothendieckKatz.Proofs.Characters
public import GrothendieckKatz.Proofs.DenseImage
public import GrothendieckKatz.Proofs.UniformTests
public import GrothendieckKatz.Proofs.Specialization
public import GrothendieckKatz.Proofs.Unipotent
public import GrothendieckKatz.Proofs.Transport
public import GrothendieckKatz.Proofs.TraceConstancy
public import GrothendieckKatz.Proofs.Shears
public import GrothendieckKatz.Proofs.Orbit
public import GrothendieckKatz.Proofs.Finiteness
public import GrothendieckKatz.Proofs.Arithmetic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Statements

One theorem per formalized claim of the paper
*The Grothendieck–Katz p-curvature conjecture for generic curves in the stable range*.
Each docstring names the section of the paper. Theorems A and B concern algebraic connections,
p-curvature, moduli of curves, simple closed curves on surfaces, mapping class groups and spin
structures, which are beyond Lean's library; `CLAIM_MAP.tsv` records what is outside the
formalization. The statements below are the linear-algebraic engine of §§2–3, the counting and
winding arithmetic of §§4–5, the algebraic steps of §§6–7, and the numerical conditions of
§§1 and 9.
-/

@[expose] public section

open scoped TensorProduct BigOperators

namespace GrothendieckKatz

/-! ## §2 Testing two representations at once -/

/-- Formula (3): the paired algebra `𝒜 = M_r(ℂ) ⊕ M_r(ℂ)` has dimension `d = 2r²`, and the
trace difference `λ` vanishes on the unit `I = (I_r, I_r)`. -/
theorem formula_3_dim (r : ℕ) :
    Module.finrank ℂ (Paired r) = 2 * r ^ 2 ∧ traceDiff r 1 = 0 :=
  formula_3_dim_proof r

/-- Lemma 2.1: if the characters of two rank `r` representations are distinct, then for any
generating system, including inverses (a set generating the group as a monoid), they differ on
a word of length `m` with `1 ≤ m ≤ d - 1`, where `d = 2r²`. -/
theorem lemma_2_1 {G : Type*} [Group G] {r : ℕ} (ρ₁ ρ₂ : G →* Matrix (Fin r) (Fin r) ℂ)
    (S : Set G) (hS : Submonoid.closure S = ⊤)
    (hne : ∃ g : G, (ρ₁ g).trace ≠ (ρ₂ g).trace) :
    ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ 1 ≤ w.length ∧ w.length ≤ 2 * r ^ 2 - 1 ∧
      (ρ₁ w.prod).trace ≠ (ρ₂ w.prod).trace :=
  lemma_2_1_proof ρ₁ ρ₂ S hS hne

/-- Lemma 2.2 (the linear identity in its proof): for band transports `B 1, B 2, …` in a
finite-dimensional complex algebra of dimension `d` with prefix products `P_t = B_1 ⋯ B_t`, in
either direction some `1 ≤ i ≤ d` makes the identity (the transport of the short collar arc in
flat bases) a linear combination of the transports `P_{j-1}⁻¹ P_i` (forward) or `P_i⁻¹ P_{j-1}`
(reverse), `1 ≤ j ≤ i`, of the detours through bands `j, …, i`. -/
theorem lemma_2_2 {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    (B : ℕ → Aˣ) (back : Bool) :
    ∃ i ∈ Finset.Icc 1 (Module.finrank ℂ A),
      (1 : A) ∈ Submodule.span ℂ
        ((fun j => segment back (prefixProd B (j - 1)) (prefixProd B i)) '' Set.Icc 1 i) :=
  lemma_2_2_proof B back

/-! ## §3 Two disjoint paths in place of a crossing -/

/-- Lemma 3.1 and formula (8): with `h ≥ 2d - 1` handles (formula (5)), band transports
`B_t, A_t` and prefix products `P_t = B_1 ⋯ B_t`, `Q_t = A_1 ⋯ A_t`, for either orientation of
each strand there are a single central block `i` and coefficients `c_j`, `e_k` with
`I ⊗ I = ∑_{j ≤ i} ∑_{k ≥ i} c_j e_k T(U_{ji}) ⊗ T(V_{ik})`, where `T(U_{ji})` is the transport
of the route `D → B` through `b_j, …, b_i` (or its reverse) and `T(V_{ik})` that of the route
`C → A` through `a_i, …, a_k` (or its reverse). -/
theorem lemma_3_1 {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    (bandB bandA : ℕ → Aˣ) (back₁ back₂ : Bool) (h : ℕ)
    (hh : 2 * Module.finrank ℂ A - 1 ≤ h) :
    ∃ i ∈ Finset.Icc 1 h, ∃ c e : ℕ → ℂ,
      (1 : A) ⊗ₜ[ℂ] (1 : A) =
        ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc i h,
          (c j * e k) • (segment back₁ (prefixProd bandB (j - 1)) (prefixProd bandB i) ⊗ₜ[ℂ]
            segment back₂ (prefixProd bandA (i - 1)) (prefixProd bandA k)) :=
  lemma_3_1_proof bandB bandA back₁ back₂ h hh

/-! ## §4 Matching endpoints and recovering the character -/

/-- Proposition 4.2 (the genus count in its proof): with `d = 2r²` and `g ≥ 8r²` (condition
(2)), for a word of length `m ≤ d - 1` using `l ≤ m` handles, `g ≥ 4d` and
`H - m = g - l - m ≥ 4d - 2(d - 1) > 2d - 1`, so condition (9) of Lemma 4.1 holds with
`H = g - l`. -/
theorem prop_4_2_genus_count (g r l m : ℕ) (h2 : 8 * r ^ 2 ≤ g) (hlm : l ≤ m)
    (hm : (m : ℤ) ≤ 2 * r ^ 2 - 1) :
    4 * (2 * (r : ℤ) ^ 2) ≤ g ∧
      4 * (2 * (r : ℤ) ^ 2) - 2 * (2 * r ^ 2 - 1) ≤ (g : ℤ) - l - m ∧
      2 * (2 * (r : ℤ) ^ 2) - 1 < 4 * (2 * r ^ 2) - 2 * (2 * r ^ 2 - 1) :=
  prop_4_2_genus_count_proof g r l m h2 hlm hm

/-! ## §5 Controlling the winding number -/

/-- Formula (12): if the band sum `z` of `x` and `y` is the third cuff of a pair of pants with
`x, y, -z` on its left, then formula (11) (`w(x) + w(y) + w(-z) = χ = -1`) and the reversal
rule `w(-z) = -w(z)` give `w(z) = w(x) + w(y) + 1`. -/
theorem formula_12 {s : ℕ} (wx wy wz wzrev : ZMod s) (h11 : wx + wy + wzrev = -1)
    (hrev : wzrev = -wz) :
    wz = wx + wy + 1 :=
  formula_12_proof wx wy wz wzrev h11 hrev

/-- Lemma 5.1 (the Euclidean algorithm in its proof): from any pair of integer winding lifts,
integral shears reach a pair with a zero entry. -/
theorem lemma_5_1_shears (a b : ℤ) :
    ∃ p : ℤ × ℤ, Relation.ReflTransGen ShearStep (a, b) p ∧ (p.1 = 0 ∨ p.2 = 0) :=
  lemma_5_1_shears_proof a b

/-- Formula (13): on the planar surface made of the disk and `t` bands (Euler characteristic
`1 - t`), formula (11) for the outer boundary (the closed detour) and the `t` inner boundaries
(each the negative of a chosen core) gives `w(closed detour) - ∑ w(core_ν) = 1 - t`; when each
core has winding one (Lemma 5.1), the closed detour has winding one. -/
theorem formula_13 {s : ℕ} (t : ℕ) (outer : ZMod s) (inner core : Fin t → ZMod s)
    (h11 : outer + ∑ ν, inner ν = 1 - (t : ZMod s)) (hrev : ∀ ν, inner ν = -core ν) :
    outer - ∑ ν, core ν = 1 - (t : ZMod s) ∧ ((∀ ν, core ν = 1) → outer = 1) :=
  formula_13_proof t outer inner core h11 hrev

/-- Formula (14): with `d = 2r²`, condition (2) gives `g - 1 ≥ 8r² - 1 ≥ 2(2d - 1) = 8r² - 2`. -/
theorem formula_14 (g r : ℕ) (h2 : 8 * r ^ 2 ≤ g) :
    8 * (r : ℤ) ^ 2 - 1 ≤ (g : ℤ) - 1 ∧
      2 * (2 * (2 * (r : ℤ) ^ 2) - 1) ≤ 8 * (r : ℤ) ^ 2 - 1 ∧
      2 * (2 * (2 * (r : ℤ) ^ 2) - 1) = 8 * (r : ℤ) ^ 2 - 2 :=
  formula_14_proof g r h2

/-! ## §6 Finite traces and finite image -/

/-- §6: the coordinate ring of the product of the representation varieties is a finitely
generated complex algebra, hence Noetherian, so the ideal generated by the functions (15) is
generated by a finite sublist; equality of traces on this list (vanishing at a complex point)
implies equality on the full test set. -/
theorem sec6_finite_sublist {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {ι : Type*} (f : ι → R) :
    ∃ J : Finset ι, Ideal.span (f '' (J : Set ι)) = Ideal.span (Set.range f) ∧
      ∀ φ : R →ₐ[ℂ] ℂ, (∀ j ∈ J, φ (f j) = 0) → ∀ i, φ (f i) = 0 :=
  sec6_finite_sublist_proof f

/-- §6 and Theorem B (the finiteness of the determining list, independent of the
representation): for a monoid generated by a finite set (for a group, include the inverses),
any family of test elements has a finite subfamily such that, for every pair of rank `r`
representations, equality of traces on the subfamily implies equality of traces on the whole
family. That the whole family of §§2–5 determines the character is the topological argument of
those sections, which is not formalized. -/
theorem sec6_finite_test_list {G C : Type*} [Monoid G] (r : ℕ) (S : Finset G)
    (hS : Submonoid.closure (S : Set G) = ⊤) (test : C → G) :
    ∃ J : Finset C, ∀ ρ σ : G →* Matrix (Fin r) (Fin r) ℂ,
      (∀ j ∈ J, (ρ (test j)).trace = (σ (test j)).trace) →
      ∀ c, (ρ (test c)).trace = (σ (test c)).trace :=
  sec6_finite_test_list_proof r S hS test

/-- §6 (equal characters give isomorphic semisimplifications): two rank `r` representations of
a group, each semisimple (every subspace of row vectors invariant under `v ↦ v ρ(g)` has an
invariant complement), with equal traces are conjugate by one invertible matrix. -/
theorem sec6_equal_characters {G : Type*} [Group G] {r : ℕ}
    (ρ σ : G →* Matrix (Fin r) (Fin r) ℂ)
    (hρ : ∀ W : Submodule ℂ (Fin r → ℂ), (∀ g, ∀ v ∈ W, Matrix.vecMul v (ρ g) ∈ W) →
      ∃ W' : Submodule ℂ (Fin r → ℂ), IsCompl W W' ∧ ∀ g, ∀ v ∈ W', Matrix.vecMul v (ρ g) ∈ W')
    (hσ : ∀ W : Submodule ℂ (Fin r → ℂ), (∀ g, ∀ v ∈ W, Matrix.vecMul v (σ g) ∈ W) →
      ∃ W' : Submodule ℂ (Fin r → ℂ), IsCompl W W' ∧ ∀ g, ∀ v ∈ W', Matrix.vecMul v (σ g) ∈ W')
    (htr : ∀ g, (ρ g).trace = (σ g).trace) :
    ∃ P : Matrix (Fin r) (Fin r) ℂ, IsUnit P ∧ ∀ g, σ g = P⁻¹ * ρ g * P :=
  sec6_equal_characters_proof ρ σ hρ hσ htr

/-- §6 (the finite orbit): let a group act on a finite set of classes and on a set of
semisimple conjugacy classes `X`, the latter determined by their traces on a finite list
(an injective map `τ`). If every translate of `x` under the stabilizer of a class `w` takes
trace values in a finite set `F`, then the orbit of `x` under the whole group is finite. -/
theorem sec6_finite_orbit {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [Finite Y]
    (w : Y) {n : ℕ} (τ : X → Fin n → ℂ) (hτ : Function.Injective τ) (F : Set ℂ)
    (hF : F.Finite) (x : X) (hx : ∀ γ ∈ MulAction.stabilizer Γ w, ∀ k, τ (γ • x) k ∈ F) :
    (MulAction.orbit Γ x).Finite :=
  sec6_finite_orbit_proof w τ hτ F hF x hx

/-- §6: condition (2) gives `g + 1 ≥ 8r² + 1 > r²`, so the rank condition `r < √(g + 1)` of
[LL, Theorem 1.2.1] holds. -/
theorem sec6_LL_range (g r : ℕ) (h2 : 8 * r ^ 2 ≤ g) :
    r ^ 2 < g + 1 ∧ (r : ℝ) < Real.sqrt (g + 1) :=
  sec6_LL_range_proof g r h2

/-- Corollary 6.1 (finiteness in its proof): there are only finitely many roots of unity of
bounded degree over `ℚ`, so sums of `r` of them take only finitely many values. -/
theorem cor_6_1_finite_traces (r B : ℕ) :
    {t : ℂ | ∃ ζ : Fin r → ℂ,
      (∀ i, (∃ n : ℕ, 0 < n ∧ ζ i ^ n = 1) ∧ (minpoly ℚ (ζ i)).natDegree ≤ B) ∧
        t = ∑ i, ζ i}.Finite :=
  cor_6_1_finite_traces_proof r B

/-- Corollary 6.1 (the finiteness that formula (16) yields in its proof): in a rank `r ≥ 1`
complex representation of a finitely generated monoid (for a group, include the inverses among
the generators), the traces of elements whose images have finite order take only finitely many
values. -/
theorem cor_6_1_torsion_traces {G : Type*} [Monoid G] {r : ℕ} (hr : 0 < r)
    (ρ : G →* Matrix (Fin r) (Fin r) ℂ) (S : Finset G)
    (hS : Submonoid.closure (S : Set G) = ⊤) :
    {t : ℂ | ∃ g : G, IsOfFinOrder (ρ g) ∧ (ρ g).trace = t}.Finite :=
  cor_6_1_torsion_traces_proof hr ρ S hS

/-! ## §7 From semisimple to arbitrary monodromy -/

/-- Proposition 7.1 (the Baire step in its proof): on a connected open parameter set, a
holomorphic (analytic) function whose values at all points outside countably many closed
nowhere dense sets lie in a countable set is constant. -/
theorem prop_7_1_trace_constant {m : ℕ} (V : Set (Fin m → ℂ)) (hVo : IsOpen V)
    (hVc : IsPreconnected V) (f : (Fin m → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f V)
    (T : Set ℂ) (hT : T.Countable) (Z : ℕ → Set (Fin m → ℂ))
    (hZc : ∀ n, IsClosed (Z n)) (hZi : ∀ n, interior (Z n) = ∅)
    (hval : ∀ b ∈ V, (∀ n, b ∉ Z n) → f b ∈ T) :
    ∀ b ∈ V, ∀ b' ∈ V, f b = f b' :=
  prop_7_1_trace_constant_proof V hVo hVc f hf T hT Z hZc hZi hval

/-- Proposition 7.1 (the solvable image in its proof): if every element of a subgroup `N` acts
trivially on every successive quotient of an increasing chain of subspaces of row vectors
`0 = V_0 ≤ V_1 ≤ ⋯ ≤ V_m = ℂ^r` (that is, `v ρ(u) - v ∈ V_i` for `v ∈ V_{i+1}`), then the image
`ρ(N)` is solvable. -/
theorem prop_7_1_solvable {G : Type*} [Group G] {r : ℕ} (ρ : G →* GL (Fin r) ℂ)
    (N : Subgroup G) (m : ℕ) (V : ℕ → Submodule ℂ (Fin r → ℂ)) (hmono : Monotone V)
    (h0 : V 0 = ⊥) (htop : V m = ⊤)
    (htriv : ∀ u ∈ N, ∀ i, ∀ v ∈ V (i + 1),
      Matrix.vecMul v (ρ u : Matrix (Fin r) (Fin r) ℂ) - v ∈ V i) :
    Group.IsSolvable (N.map ρ) :=
  prop_7_1_solvable_proof ρ N m V hmono h0 htop htriv

/-- Proposition 7.1 (finite image at every parameter, by another route than §7.2): take a
family of rank `r` representations of a group over a connected open parameter set, continuous
in the parameter, whose traces are analytic in the parameter and, at the points outside
countably many closed nowhere dense sets, lie in a countable set. If the image is finite on a
dense set of parameters, then it is finite at every parameter. In the paper §7.2 supplies this
hypothesis by applying [Bo, Theorem 2.9 and the following paragraph] at the dense algebraic
points after specialization and [K, (13.0.1)]; here it is an explicit hypothesis. -/
theorem prop_7_1_finite_image {G : Type*} [Group G] {r m : ℕ} (V : Set (Fin m → ℂ))
    (hVo : IsOpen V) (hVc : IsPreconnected V) (ρ : (Fin m → ℂ) → G →* Matrix (Fin r) (Fin r) ℂ)
    (hcont : ∀ g, ContinuousOn (fun y => ρ y g) V)
    (han : ∀ g, AnalyticOnNhd ℂ (fun y => (ρ y g).trace) V)
    (T : Set ℂ) (hT : T.Countable) (Z : ℕ → Set (Fin m → ℂ))
    (hZc : ∀ n, IsClosed (Z n)) (hZi : ∀ n, interior (Z n) = ∅)
    (hval : ∀ b ∈ V, (∀ n, b ∉ Z n) → ∀ g, (ρ b g).trace ∈ T)
    (hd : Dense {x : V | (Set.range (ρ x.val)).Finite}) (b : V) :
    (Set.range (ρ b.val)).Finite :=
  prop_7_1_finite_image_proof V hVo hVc ρ hcont han T hT Z hZc hZi hval hd b

/-- §7.2: a unipotent matrix of finite order in characteristic zero is the identity. -/
theorem sec7_2_unipotent {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n K) (hu : IsNilpotent (M - 1)) (k : ℕ) (hk : 0 < k)
    (hM : M ^ k = 1) :
    M = 1 :=
  sec7_2_unipotent_proof M hu k hk hM

/-! ## §§1 and 9 Numerical conditions for embedded curves -/

/-- §1: for a plane curve of degree `e`, whose genus satisfies `2g = (e - 1)(e - 2)`, the
condition `g ≥ 8r²` is `(e - 1)(e - 2) ≥ 16r²`. -/
theorem sec1_plane_curve_bound (g e r : ℤ) (hg : 2 * g = (e - 1) * (e - 2)) :
    8 * r ^ 2 ≤ g ↔ 16 * r ^ 2 ≤ (e - 1) * (e - 2) :=
  sec1_plane_curve_bound_proof g e r hg

/-- §9.1, formula (18): if `2g - 2 = s ∏ e_i` with positive degrees `e_i`, then condition (2)
with `r ≥ 1` forces `s > 0`. -/
theorem sec9_1_s_pos {n : ℕ} (e : Fin n → ℤ) (he : ∀ i, 1 ≤ e i) (g r s : ℤ) (hr : 1 ≤ r)
    (h2 : 8 * r ^ 2 ≤ g) (h18 : 2 * g - 2 = s * ∏ i, e i) :
    0 < s :=
  sec9_1_s_pos_proof e he g r s hr h2 h18

end GrothendieckKatz
