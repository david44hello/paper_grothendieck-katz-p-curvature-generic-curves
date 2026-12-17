-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Logic.Relation

/-!
# Definitions

The objects named in the statements: the paired matrix algebra of formula (3) with its trace
difference, the prefix products of band transports used in Lemmas 2.2 and 3.1, the directed
transport of a detour through consecutive bands, and the integral shears of Lemma 5.1.
-/

@[expose] public section

namespace GrothendieckKatz

/-- The algebra `𝒜 = M_r(ℂ) ⊕ M_r(ℂ)` of formula (3): one matrix for each of the two
representations being compared. -/
abbrev Paired (r : ℕ) := Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ

/-- The functional `λ(X, Y) = tr X - tr Y` of formula (3). -/
noncomputable def traceDiff (r : ℕ) : Paired r →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin r) ℂ ℂ).comp (LinearMap.fst ℂ _ _) -
    (Matrix.traceLinearMap (Fin r) ℂ ℂ).comp (LinearMap.snd ℂ _ _)

/-- Prefix products of band transports: `P 0 = 1` and `P t = B 1 * ⋯ * B t`
(the `P_t` and `Q_t` in the proofs of Lemmas 2.2 and 3.1; factors in order of traversal). -/
def prefixProd {M : Type*} [Monoid M] (B : ℕ → M) : ℕ → M
  | 0 => 1
  | t + 1 => prefixProd B t * B (t + 1)

/-- Directed transport of a detour between two prefix endpoints `x = P_{j-1}` and `y = P_i`
(or `x = Q_{i-1}`, `y = Q_k`). With `back = false` the detour runs forward through the bands
(`D → B` or `C → A` in §3.1) and its transport is `x⁻¹ * y`; with `back = true` it runs in the
reverse direction (`B → D` or `A → C`) and its transport is `y⁻¹ * x`. -/
def segment {A : Type*} [Monoid A] (back : Bool) (x y : Aˣ) : A :=
  if back then ((y⁻¹ : Aˣ) : A) * (x : A) else ((x⁻¹ : Aˣ) : A) * (y : A)

/-- One integral shear of a pair of integers (Lemma 5.1): add an integer multiple of one entry
to the other. Twisting one curve of a pair meeting once about the other `k` times changes the
windings in this way. -/
inductive ShearStep : ℤ × ℤ → ℤ × ℤ → Prop
  | left (a b k : ℤ) : ShearStep (a, b) (a + k * b, b)
  | right (a b k : ℤ) : ShearStep (a, b) (a, b + k * a)

end GrothendieckKatz
