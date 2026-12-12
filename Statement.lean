import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# The statement to review

This file imports only Mathlib. The coordinate sum selects the finite graph.
Every coordinate is a natural number. The condition that all coordinates are
less than k excludes exactly the d + 1 outer corners.

For each positive coordinate a, transferring one unit to any b ≠ a gives
the d neighbors in that incident cell. Every edge occurs once in this sum.
-/

open Finset

/-- On the canonical level-k gasket, constancy on a first-level cell
forces constancy on the whole first graph. -/
def GasketConjecture : Prop :=
  ∀ d k : ℕ, 2 ≤ d → 2 ≤ k →
  ∀ x : Fin (d + 1) → ℕ, (∑ j, x j) = k - 1 →
  ∀ f : (Fin (d + 1) → ℕ) → ℝ,
  -- The sum of the neighboring values is the degree times the central value.
  (∀ z : Fin (d + 1) → ℕ, (∑ j, z j) = k → (∀ j, z j < k) →
    (∑ a ∈ univ.filter (fun a => 0 < z a), ∑ b ∈ univ.erase a,
      f (fun j => (z j - if j = a then 1 else 0) + if j = b then 1 else 0)) =
    ((univ.filter (fun a => 0 < z a)).card : ℝ) * (d : ℝ) * f z) →
  -- The cell with base x has vertices x + e_i.
  ∀ c : ℝ, (∀ i, f (fun j => x j + if j = i then 1 else 0) = c) →
  ∀ z : Fin (d + 1) → ℕ, (∑ j, z j) = k → f z = c
