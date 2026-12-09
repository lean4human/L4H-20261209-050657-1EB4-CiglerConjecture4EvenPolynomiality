import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-- The coefficient of degree `t` in the `r`th Catalan power, extended by zero. -/
def CiglerConjecture4Even.catalanPowerCoeff (r : ℕ) (t : ℤ) : ℚ :=
  if 0 ≤ t then
    (r : ℚ) / (2 * (t.toNat : ℚ) + r) * ((2 * t.toNat + r).choose t.toNat : ℚ)
  else 0

/-- The Hankel determinant of order `N` with integer shift `m`. -/
def CiglerConjecture4Even.shiftedHankel (r : ℕ) (m : ℤ) (N : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin N =>
    CiglerConjecture4Even.catalanPowerCoeff r ((i : ℤ) + j + m)).det

/-- Cigler's Conjecture 4 for even Catalan convolution powers, equation (16). -/
def wishpool_target_prop : Prop :=
  ∀ (k j : ℕ) (m : ℤ), 1 ≤ k → j < k →
    ∃ P : Polynomial ℚ, ∀ n : ℕ,
      P.eval (n : ℚ) =
        (-1 : ℚ) ^ (n * k.choose 2) * CiglerConjecture4Even.shiftedHankel (2 * k) m (k * n + j)
