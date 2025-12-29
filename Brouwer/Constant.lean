import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Algebra.Defs


variable {N : ℕ}

open Function Metric Set

open Metric MeasureTheory

abbrev Rn := EuclideanSpace ℝ (Fin N)


lemma CPolynomial_constant_on_Ico {f : ℝ → ℝ}
  {a b c d y : ℝ}
  (h_poly : CPolynomialOn ℝ f (Icc a b))
  (h_const : ∀ x ∈ Ico c d, f x = y)
  (h_abcd : a ≤ c ∧ c < d ∧ d ≤ b) :
  ∀ x ∈ Icc a b, f x = y := by
  intro x hx
  have := h_poly x hx
  rcases this with ⟨p, ⟨n, ⟨r, hpnr⟩⟩⟩
  rcases hpnr with ⟨⟨r_le, r_pos, hasSum⟩ , hp_eq⟩
  have : ∀ n, 0<n → ∀ y ∈ EMetric.ball 0 r, p n y = 0 := by
    intro n hn y hy
    by_contra h; push_neg at h
    sorry
  have : ∀ x ∈ Ioo a b, HasFiniteFPowerSeriesOnBall f p x 0 (ENNReal.ofReal (min (x - a) (b - x))) := by
    intro x hx
    have h1 : 0 < min (x - a) (b - x) := by
      apply lt_min
      linarith [hx.1]
      linarith [hx.2]
    sorry
  sorry
