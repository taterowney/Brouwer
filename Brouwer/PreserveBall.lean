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
  admit


lemma not_exists_continuous_retraction_sphere (x : EuclideanSpace ℝ (Fin N)) :
  ¬ ∃ (r : Rn → Rn)
      (h_range : range r ⊆ frontier (closedBall x 1 : Set Rn))
      (h_c1 : ContDiffOn ℝ 1 r (closedBall x 1 : Set Rn)),
      (∀ (y : closedBall x 1), dist x y = 1 → IsFixedPt r y) := by
  by_contra h
  rcases h with ⟨r, h_range, h_c1, h_fixed⟩

  let g : Real → Rn → Rn :=
    fun t y => (1 - t) • (y) + t • (r y)

  let h : Rn → Rn := fun y => ((r y) : Rn) - (y : Rn)

  have is_lipschitz : ∃ (M : Real), 0 < M ∧ ∀ x₁ ∈ (closedBall x 1), ∀ x₂ ∈ (closedBall x 1), dist (h x₁) (h x₂) ≤ M * dist x₁ x₂ := by
    have h'_bounded : ∃ M, ∀ y ∈ (closedBall x 1), ‖(fderiv ℝ h) y‖ ≤ M := by admit
    obtain ⟨M, h'_bound⟩ := h'_bounded

    have : LipschitzWith M.toNNReal h := by admit -- lipschitzWith_of_nnnorm_deriv_le
    use M
    admit

  obtain ⟨M, h_Mpos, h_lipschitz⟩ := is_lipschitz

  have is_injective : ∀ t ∈ Ico (0 : Real) (min 1 (1 / M)), InjOn (g t) (ball x 1) := by
    by_contra h; push_neg at h
    rcases h with ⟨t, ht, h_not_inj⟩
    unfold InjOn at h_not_inj; push_neg at h_not_inj
    rcases h_not_inj with ⟨x₁, hx₁, x₂, hx₂, h_coincide, h_neq⟩
    have : t * M < 1 := by
      have : t * M < (1 / M) * M := mul_lt_mul_of_pos_right (lt_min_iff.mp (mem_Ico.mp ht).2 |>.2) (by linarith)
      rw [one_div] at this
      grind only [= subset_def, = mem_Ico, cases Or]
    have : dist x₁ x₂ < dist x₁ x₂ := by
      calc
        dist x₁ x₂ = t * dist (h x₁) (h x₂) := by
            unfold h
            have : t * dist (r x₁ - x₁) (r x₂ - x₂) = dist (t • (r x₁ - x₁)) (t • (r x₂ - x₂)) := by rw [dist_smul₀, Real.norm_of_nonneg (mem_Ico.mp ht).1]
            rw [this]
            have : dist (t • (r x₁ - x₁)) (t • (r x₂ - x₂)) = dist (t • (r x₁ - x₁) + x₁) (t • (r x₂ - x₂)+ x₁) := by simp only [dist_add_right]
            rw [this]
            have x1_ident : t • (r x₁ - x₁) + x₁ = t • r x₁ + (1-t) • x₁ := by
              rw [smul_sub, sub_smul, one_smul, sub_eq_neg_add x₁ (t • x₁), ← add_assoc, sub_eq_add_neg]
            have x2_ident : t • (r x₂ - x₂) + x₂ = t • r x₂ + (1-t) • x₂ := by
              rw [smul_sub, sub_smul, one_smul, sub_eq_neg_add x₂ (t • x₂), ← add_assoc, sub_eq_add_neg]
            unfold g at h_coincide
            rw [x1_ident, add_comm, h_coincide, ← add_comm, ← x2_ident]
            simp only [dist_add_left]
            exact PseudoMetricSpace.dist_comm x₁ x₂
        _ ≤ t * (M * dist x₁ x₂) := mul_le_mul_of_nonneg_left (h_lipschitz x₁ (mem_of_mem_of_subset hx₁ ball_subset_closedBall) x₂ (mem_of_mem_of_subset hx₂ ball_subset_closedBall)) (mem_Ico.mp ht).1
        _ < 1 * dist x₁ x₂ := by
          rw [← mul_assoc]
          exact mul_lt_mul_of_pos_right this (dist_pos.mpr h_neq)
        _ = dist x₁ x₂ := by rw [one_mul]
    exact lt_irrefl (dist x₁ x₂) this

  -- Derivative of g
  let g' : ℝ → Rn → Rn →L[ℝ] Rn := fun t => fderiv ℝ (g t)

  have jacobian_nonzero : ∃ (t0 : Real), 0 < t0 ∧ ∀ t ∈ Ico 0 t0, ∀ y ∈ (ball x 1), HasFDerivWithinAt (g t) (g' t y) (ball x 1) y := by admit
  obtain ⟨t0, ⟨h_t0, h_jacobian⟩⟩ := jacobian_nonzero

  have g_preserves_ball : ∀ t ∈ Ico 0 t0, (g t) '' (ball x 1) = ball x 1 := by
    intro t ht
    have image_open : IsOpen ( (g t) '' (ball x 1)) := by sorry -- Inverse function theorem
    have image_constrained : (g t) '' (ball x 1) ⊆ ball x 1 := by sorry -- Use image_open and the fact that g t is constrained to closedBall x 1
    have : ball x 1 ⊆ (g t) '' (ball x 1) := by
      have : ∀ y ∈ frontier ((g t) '' (ball x 1)), y ∈ frontier (ball x 1) := by
        intro y hy
        by_contra h
        sorry -- y must be in closedBall x 1 by image_constrained. If it were in the interior, we could find a sequence approaching y from within the image. Then find a sequence xn -> x0 whose image under (g t) is these y's; x0 is not in the interior by continuity of (g t) (because otherwise g t x0 would be in the image); so its on the boundary, and thus g t x0 = x0 by our assumption from the beginning, a contradiction since y0 is in the interior.
      sorry -- Everything maps to closedBall x 1, and the frontier of one must be mapped to by the frontier of the other, leaving only the interior points to map to interior points.
    sorry

  have balls_same_ae : ball x 1 =ᶠ[ae volume] closedBall x 1 := by
    have : volume (frontier (ball x 1)) = 0 := by
      rw [← Measure.addHaar_sphere_of_ne_zero volume x (r := 1) (by norm_num)]
      rw [frontier_ball x (r := 1) (by norm_num)]
    have := closure_ae_eq_of_null_frontier (s := ball x 1) this
    have test := closure_ball x (r := 1) (by norm_num)
    rw [← test]
    symm
    exact this

  have cursed_integral : ∀ t ∈ Ico 0 (min t0 (min 1 (1/M))),
     ∫ y in (ball x 1), |(g' t y).det| ∂(volume) = (volume (ball x 1)).toReal:= by
    intro t ht
    symm
    have in_t0 : t ∈ Ico 0 t0 := by
      simp only [mem_Ico]
      constructor
      · exact (mem_Ico.mp ht).1
      exact (lt_min_iff.mp (mem_Ico.mp ht).2).1
    have in_inj : t ∈ Ico 0 (min 1 (1 / M)) := by
      simp only [mem_Ico]
      constructor
      · exact (mem_Ico.mp ht).1
      exact (lt_min_iff.mp (mem_Ico.mp ht).2).2
    calc
      (volume (Metric.ball x 1)).toReal
      _ = (volume ((g t) '' (ball x 1))).toReal := by rw [g_preserves_ball t in_t0]
      _ = ∫ y in (g t) '' (ball x 1), (fun y => 1) y ∂(volume) := by
          rw [setIntegral_one_eq_measureReal]
          exact Eq.symm (Measure.real_def volume (g t '' ball x 1))
      _ = ∫ y in (ball x 1), |(g' t y).det| * 1 ∂(volume) := by
          apply integral_image_eq_integral_abs_det_fderiv_smul (E := Rn) volume (measurableSet_ball (x := x) (ε := 1)) (h_jacobian t in_t0) (is_injective t in_inj) (fun y => 1) -- Have to specify the lemmas manually or else tactic execution freezes for some reason...
      _ = ∫ y in (ball x 1), |(g' t y).det| ∂(volume) := by
        simp only [mul_one]

  have integral_is_poly : CPolynomialOn ℝ (fun t => ∫ y in (ball x 1), |(g' t y).det| ∂(volume)) (Icc 0 1) := by
    intro t ht
    have : ∫ y in (ball x 1), |(g' t y).det| ∂(volume) = ∫ y in (ball x 1), |(t • fderiv ℝ (fun y => r y - y) y + ContinuousLinearMap.id ℝ Rn).det| ∂(volume) := by
      calc
        ∫ y in (ball x 1), |(g' t y).det| ∂(volume) -- := setIntegral_congr_set (ae_eq_comm.mp balls_same_ae)
        _ = ∫ y in (ball x 1), |(t • fderiv ℝ (fun y => r y - y) y + ContinuousLinearMap.id ℝ Rn).det| ∂(volume) := by
            have : EqOn (fun y => |(g' t y).det|) (fun y => |(t • fderiv ℝ (fun y => r y - y) y + ContinuousLinearMap.id ℝ Rn).det|) (ball x 1) := by
              intro y hy
              simp only
              congr
              unfold g' g
              rw [← fderiv_id' (x := y), ← fderiv_const_smul, ← fderiv_add]
              congr
              rw [Pi.smul_def t, Pi.add_def]
              ext z
              congr
              rw [smul_sub, sub_smul, one_smul, sub_add_comm]
              -- exact ENNReal.ofReal t
              have d : DifferentiableAt ℝ (fun a => r a) y := by
                have := (h_c1.differentiableOn (by norm_num)).mono (ball_subset_closedBall)
                refine this.differentiableAt ?_
                exact IsOpen.mem_nhds (isOpen_ball (x := x) (ε := 1)) hy
              fun_prop
              fun_prop
              have d : DifferentiableAt ℝ (fun a => r a) y := by
                have := (h_c1.differentiableOn (by norm_num)).mono (ball_subset_closedBall)
                refine this.differentiableAt ?_
                exact IsOpen.mem_nhds (isOpen_ball (x := x) (ε := 1)) hy
              fun_prop
            exact MeasureTheory.setIntegral_congr_fun measurableSet_ball this
      rfl
    admit

  let r' := fderiv ℝ r
  have integral_is_constant :
    ∫ y in (ball x 1), |(r' y).det| ∂(volume) = volume.real (ball x 1) := by
      have := CPolynomial_constant_on_Ico integral_is_poly cursed_integral (⟨by rfl, ⟨lt_min_iff.mpr ⟨h_t0, lt_min_iff.mpr ⟨(by norm_num : 0<(1:Real)), (by norm_num [h_Mpos] : 0 < 1/M)⟩⟩, min_le_of_right_le (min_le_left 1 (1/M)) ⟩⟩ ) 1 (by norm_num)
      unfold g' g at this; unfold r'
      simp only [sub_self, zero_smul, one_smul, zero_add] at this
      exact this

  have r'_singular : ∀ y ∈ closedBall x 1, (r' y).det = 0 := by
    admit

  have final_contradiction :
    volume.real (ball x 1) = 0 := by
    calc
      volume.real (ball x 1)
          = ∫ y in (ball x 1), |(r' y).det| ∂(volume) := by rw [integral_is_constant]
      _ = ∫ y in (ball x 1), 0 ∂(volume) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_ball ?_
        intro y hy
        rw [abs_eq_zero, r'_singular y (ball_subset_closedBall hy)]
      _ = 0 := by exact setIntegral_eq_zero_of_forall_eq_zero fun x_1 => congrFun rfl

  have : 0 < volume.real (ball x 1) := by
    have := measure_ball_pos volume x (r := 1) (by norm_num)
    admit
  linarith
