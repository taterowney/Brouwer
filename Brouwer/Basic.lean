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
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Calculus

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
    have image_open : IsOpen ( (g t) '' (ball x 1)) := by admit
    have image_constrained : (g t) '' (ball x 1) ⊆ ball x 1 := by admit
    have : ball x 1 ⊆ (g t) '' (ball x 1) := by
      have : ∀ y ∈ frontier ((g t) '' (ball x 1)), y ∈ frontier (ball x 1) := by
        intro y hy
        by_contra h
        admit
      admit
    admit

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
              rw [smul_sub, sub_smul, one_smul, sub_add_comm]
              -- exact ENNReal.ofReal t
              have d : DifferentiableAt ℝ (fun a => r a) y := by
                refine ((h_c1.differentiableOn (by norm_num)).mono (ball_subset_closedBall)).differentiableAt ?_
                exact IsOpen.mem_nhds (isOpen_ball (x := x) (ε := 1)) hy
              fun_prop
              fun_prop
              have d : DifferentiableAt ℝ (fun a => r a) y := by
                refine ((h_c1.differentiableOn (by norm_num)).mono (ball_subset_closedBall)).differentiableAt ?_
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



lemma projection_unique (K : Set (EuclideanSpace ℝ (Fin N)))
  (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K)
  (hK_nonempty : K.Nonempty)
  (x0 : EuclideanSpace ℝ (Fin N)) :
  ∃! (x : EuclideanSpace ℝ (Fin N)), x ∈ K ∧ dist x0 x = infDist x0 K := by
    -- Since the distance function is continuous on a compact set, there exists a point x in K that minimizes the distance.
    obtain ⟨x, hx⟩ : ∃ x ∈ K, dist x0 x = Metric.infDist x0 K := by
      have h_closed : IsClosed K := by
        exact hK_compact.isClosed;
      have := h_closed.exists_infDist_eq_dist hK_nonempty;
      simpa only [ eq_comm ] using this x0;
    refine' ⟨ x, hx, _ ⟩;
    -- By the properties of the distance function and convexity, if $y \in K$ and $dist x0 y = dist x0 x$, then $y = x$.
    intros y hy
    by_contra h_neq
    have h_dist : dist x0 ((1 / 2 : ℝ) • (x + y)) < dist x0 x := by
      -- By the parallelogram law, we have $\|x_0 - \frac{x + y}{2}\|^2 + \|\frac{x - y}{2}\|^2 = \frac{1}{2}(\|x_0 - x\|^2 + \|x_0 - y\|^2)$.
      have h_parallelogram : ‖x0 - (1 / 2 : ℝ) • (x + y)‖^2 + ‖(1 / 2 : ℝ) • (x - y)‖^2 = (1 / 2 : ℝ) * (‖x0 - x‖^2 + ‖x0 - y‖^2) := by
        norm_num [ EuclideanSpace.norm_eq, Real.sq_sqrt <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ];
        rw [ ← Finset.sum_add_distrib, ← Finset.sum_add_distrib ] ; rw [ Finset.mul_sum _ _ _ ] ; exact Finset.sum_congr rfl fun i _ => by cases abs_cases ( x i - y i ) <;> nlinarith;
      norm_num [ dist_eq_norm ] at *;
      norm_num [ norm_smul, hx.2, hy.2 ] at *;
      nlinarith [ norm_pos_iff.mpr ( sub_ne_zero.mpr <| Ne.symm h_neq ), show 0 ≤ Metric.infDist x0 K from Metric.infDist_nonneg ];
    -- Since $K$ is convex, the midpoint $(1 / 2) • (x + y)$ is also in $K$.
    have h_midpoint : (1 / 2 : ℝ) • (x + y) ∈ K := by
      convert hK_convex hx.1 hy.1 ( by norm_num : ( 0 : ℝ ) ≤ 1 / 2 ) ( by norm_num : ( 0 : ℝ ) ≤ 1 / 2 ) ( by norm_num ) using 1 ; ext ; rw [@DistribMulAction.smul_add]
    exact h_dist.not_ge ( hx.2.symm ▸ Metric.infDist_le_dist_of_mem h_midpoint )

noncomputable def compactProjection {K : Set (EuclideanSpace ℝ (Fin N))}
  (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K)
  (hK_nonempty : K.Nonempty) :
  EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
  fun x0 => Classical.choose (projection_unique K hK_compact hK_convex hK_nonempty x0)

lemma projectionContinuous {K : Set (EuclideanSpace ℝ (Fin N))}
  (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K)
  (hK_nonempty : K.Nonempty) :
  Continuous (compactProjection hK_compact hK_convex hK_nonempty) := by
    -- To prove continuity, we use the fact that the projection operator is Lipschitz continuous with constant 1.
    have h_lipschitz : ∀ x y : EuclideanSpace ℝ (Fin N), dist (compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty y) ≤ dist x y := by
      -- By definition of the projection, we have that for any $x \in \mathbb{R}^N$, $P(x)$ is the unique point in $K$ such that $\|x - P(x)\| = \inf_{y \in K} \|x - y\|$.
      have h_proj_def : ∀ x : EuclideanSpace ℝ (Fin N), compactProjection hK_compact hK_convex hK_nonempty x ∈ K ∧ ∀ y ∈ K, dist x (compactProjection hK_compact hK_convex hK_nonempty x) ≤ dist x y := by
        intro x
        have h_proj : ∃! (y : EuclideanSpace ℝ (Fin N)), y ∈ K ∧ dist x y = infDist x K := by
          apply_rules [ projection_unique ];
        have := Classical.choose_spec h_proj;
        exact ⟨ this.1.1, fun y hy => this.1.2 ▸ Metric.infDist_le_dist_of_mem hy ⟩;
      -- By the properties of the inner product and the definition of the projection, we can derive the inequality.
      have h_inner : ∀ x y : EuclideanSpace ℝ (Fin N), ∀ z ∈ K, inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (z - compactProjection hK_compact hK_convex hK_nonempty x) ≤ 0 := by
        intro x y z hz
        have h_inner : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist x (compactProjection hK_compact hK_convex hK_nonempty x + t • (z - compactProjection hK_compact hK_convex hK_nonempty x)) ≥ dist x (compactProjection hK_compact hK_convex hK_nonempty x) := by
          intros t ht
          have h_convex : compactProjection hK_compact hK_convex hK_nonempty x + t • (z - compactProjection hK_compact hK_convex hK_nonempty x) ∈ K := by
            convert hK_convex ( h_proj_def x |>.1 ) hz ( show 0 ≤ 1 - t by linarith [ ht.1, ht.2 ] ) ( show 0 ≤ t by linarith [ ht.1, ht.2 ] ) ( by linarith [ ht.1, ht.2 ] ) using 1 ; ext ; norm_num ; ring;
          exact h_proj_def x |>.2 _ h_convex;
        -- By expanding the distance squared, we get:
        have h_expand : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x - (compactProjection hK_compact hK_convex hK_nonempty x + t • (z - compactProjection hK_compact hK_convex hK_nonempty x))‖^2 ≥ ‖x - compactProjection hK_compact hK_convex hK_nonempty x‖^2 := by
          exact fun t ht => by simpa only [ dist_eq_norm ] using pow_le_pow_left₀ ( norm_nonneg _ ) ( h_inner t ht ) 2;
        -- By expanding the distance squared, we get a quadratic inequality in $t$.
        have h_quad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x - compactProjection hK_compact hK_convex hK_nonempty x‖^2 + 2 * t * inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty x - z) + t^2 * ‖compactProjection hK_compact hK_convex hK_nonempty x - z‖^2 ≥ ‖x - compactProjection hK_compact hK_convex hK_nonempty x‖^2 := by
          convert h_expand using 3 ; norm_num [ EuclideanSpace.norm_eq, Real.sq_sqrt <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ] ; ring_nf;
          norm_num [ Finset.sum_add_distrib, Finset.mul_sum _ _ _, Finset.sum_mul _ _ _, inner ] ; ring_nf;
          simpa [ Finset.sum_add_distrib, Finset.mul_sum _ _ _, Finset.sum_mul _ _ _, mul_assoc, mul_comm, mul_left_comm, sq ] using by ring;
        -- By taking the limit as $t$ approaches $0$ from the right, we get:
        have h_limit : Filter.Tendsto (fun t : ℝ => (‖x - compactProjection hK_compact hK_convex hK_nonempty x‖^2 + 2 * t * inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty x - z) + t^2 * ‖compactProjection hK_compact hK_convex hK_nonempty x - z‖^2 - ‖x - compactProjection hK_compact hK_convex hK_nonempty x‖^2) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty x - z))) := by
          have h_limit : HasDerivAt (fun t : ℝ => ‖x - compactProjection hK_compact hK_convex hK_nonempty x‖^2 + 2 * t * inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty x - z) + t^2 * ‖compactProjection hK_compact hK_convex hK_nonempty x - z‖^2) (2 * inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty x - z)) 0 := by
            convert HasDerivAt.add ( HasDerivAt.add ( hasDerivAt_const _ _ ) ( HasDerivAt.mul ( HasDerivAt.mul ( hasDerivAt_const _ _ ) ( hasDerivAt_id ( 0 : ℝ ) ) ) ( hasDerivAt_const _ _ ) ) ) ( HasDerivAt.mul ( hasDerivAt_pow 2 ( 0 : ℝ ) ) ( hasDerivAt_const _ _ ) ) using 1 ; norm_num;
          simpa [ div_eq_inv_mul ] using h_limit.tendsto_slope_zero_right;
        -- Since the limit is non-negative, we have:
        have h_nonneg : 2 * inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty x - z) ≥ 0 := by
          exact le_of_tendsto_of_tendsto tendsto_const_nhds h_limit ( Filter.eventually_of_mem ( Ioo_mem_nhdsGT_of_mem ⟨ le_rfl, zero_lt_one ⟩ ) fun t ht => div_nonneg ( by linarith [ h_quad t ⟨ ht.1.le, ht.2.le ⟩ ] ) ht.1.le );
        norm_num [ inner_sub_left, inner_sub_right ] at * ; linarith;
      -- Applying the inner product property and using the fact that $P(y) - P(x)$ is in $K$, we get:
      have h_inner_apply : ∀ x y : EuclideanSpace ℝ (Fin N), inner ℝ (y - compactProjection hK_compact hK_convex hK_nonempty y) (compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y) ≤ 0 ∧ inner ℝ (x - compactProjection hK_compact hK_convex hK_nonempty x) (compactProjection hK_compact hK_convex hK_nonempty y - compactProjection hK_compact hK_convex hK_nonempty x) ≤ 0 := by
        exact fun x y => ⟨ h_inner y y _ ( h_proj_def x |>.1 ), h_inner x x _ ( h_proj_def y |>.1 ) ⟩;
      -- Adding these two inequalities, we get:
      have h_add : ∀ x y : EuclideanSpace ℝ (Fin N), inner ℝ (compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y) (compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y) ≤ inner ℝ (x - y) (compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y) := by
        intro x y; specialize h_inner_apply x y; norm_num [ inner_sub_left, inner_sub_right ] at *; linarith;
      -- By the properties of the inner product and the definition of the projection, we can derive the inequality using the Cauchy-Schwarz inequality.
      have h_cauchy_schwarz : ∀ x y : EuclideanSpace ℝ (Fin N), inner ℝ (compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y) (compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y) ≤ ‖x - y‖ * ‖compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y‖ := by
        exact fun x y => le_trans ( h_add x y ) ( by simpa only [ real_inner_comm ] using abs_le.mp ( abs_real_inner_le_norm ( x - y ) ( compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y ) ) |>.2 );
      simp_all +decide [ dist_eq_norm ];
      intro x y; specialize h_cauchy_schwarz x y; rw [ real_inner_self_eq_norm_sq ] at h_cauchy_schwarz; nlinarith [ norm_nonneg ( x - y ), norm_nonneg ( compactProjection hK_compact hK_convex hK_nonempty x - compactProjection hK_compact hK_convex hK_nonempty y ) ] ;
    rw [ Metric.continuous_iff ];
    exact fun x ε ε_pos => ⟨ ε, ε_pos, fun y hy => lt_of_le_of_lt ( h_lipschitz _ _ ) hy ⟩

lemma projectionIdentityInSet {K : Set (EuclideanSpace ℝ (Fin N))}
  (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K)
  (hK_nonempty : K.Nonempty) :
  ∀ x ∈ K, compactProjection hK_compact hK_convex hK_nonempty x = x := by
    intro x hx
    have : infDist x K = 0 := by
      exact infDist_zero_of_mem hx
    have unique := Classical.choose_spec (projection_unique K hK_compact hK_convex hK_nonempty x)
    -- Since the distance from x to itself is zero, we have dist x (Classical.choose (projection_unique K hK_compact hK_convex hK_nonempty x)) = 0.
    have h_dist_zero : dist x (Classical.choose (projection_unique K hK_compact hK_convex hK_nonempty x)) = 0 := by
      -- Substitute the value of `Metric.infDist x K` from `this` into the equation from `unique`.
      rw [unique.left.right, this];
    -- Since the distance between x and the chosen point is zero, they must be the same point.
    have h_eq : x = Classical.choose (projection_unique K hK_compact hK_convex hK_nonempty x) := by
      exact dist_eq_zero.mp h_dist_zero
    generalize_proofs at *;
    -- Substitute h_eq into the definition of compactProjection to conclude that compactProjection x = x.
    convert h_eq.symm using 1


/- TODO: could we use this for projection and stuff? -/
#check Topology.IsClosedEmbedding


theorem brouwer {K : Set (EuclideanSpace ℝ (Fin N))} {f : C(↑K, ↑K)}
  (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K)
  (hK_nonempty : K.Nonempty) :
  ∃ x : K, IsFixedPt f x:= by

    have ok_on_unit_ball (f : C((↑(closedBall 0 1) : Set (EuclideanSpace ℝ (Fin N))), (↑(closedBall 0 1): Set (EuclideanSpace ℝ (Fin N))))) : ∃ x : closedBall 0 1, IsFixedPt f x := by
      rcases ContinuousMap.exists_restrict_eq (Metric.isClosed_closedBall) f with ⟨⟨f2, hf2⟩, hf_restrict⟩
      have mollified : ∃ (g : ℕ → (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))),
        (∀ n, ContDiffOn ℝ 1 (g n) (closedBall 0 1 : Set (EuclideanSpace ℝ (Fin N)))) ∧
        (∀ n, (iSup fun y => ‖f2 y - g n y‖) < 1/n) := by
        sorry
      rcases mollified with ⟨g, hg_contdiff, hg_approx⟩

      have constrained : ∀ n, ∀ x, ‖g n x‖ ≤ 1 + 1/n := by
        intro n x
        have in_ball : ‖(f2 x).val‖ ≤ 1 := by sorry
        have approx := hg_approx n
        have close : ‖g n x‖ ≤ ‖(f2 x).val‖ + ‖f2 x - g n x‖ := by
          rw [← norm_sub_rev (g n x) (f2 x)]
          exact norm_le_norm_add_norm_sub' (g n x) ↑(f2 x)
        have : 0 ≤ ‖(f2 x).val‖ := by sorry
        have : 0 ≤  ‖(f2 x) - g n x‖ := by sorry
        sorry

      let h := fun n => fun x => (1 / (1 + 1 / n)) • (g n x)
      have h_contdiff : ∀ n, ContDiffOn ℝ 1 (h n) (closedBall 0 1 : Set (EuclideanSpace ℝ (Fin N))) := by
        fun_prop
      have h_range : ∀ n, range (h n) ⊆ (closedBall 0 1 : Set (EuclideanSpace ℝ (Fin N))) := by sorry

      have m_constrained_fixed_pts : ∀ n, ∃ x : EuclideanSpace ℝ (Fin N), IsFixedPt (h n) x := by
        by_contra! h_neg
        rcases h_neg with ⟨n, h_no_fixed⟩
        let ray_to_boundary : Rn → ℝ := fun x => ( ((inner (𝕜 := ℝ) x (h n x)) - ‖x‖ ^ 2) + √((inner (𝕜 := ℝ) x (h n x) - ‖x‖^2)^2 + ‖x-(h n x)‖^2 * (1-‖x‖^2)) ) / (‖h n x - x‖ ^ 2)

        have : ∀ x, (‖h n x - x‖ ^ 2) ≠ 0 := by
          by_contra! hyp
          rcases hyp with ⟨x, hx⟩
          rw [sq_eq_zero_iff, norm_sub_eq_zero_iff, ← IsFixedPt] at hx
          exact h_no_fixed x hx

        let j := fun x => x + ray_to_boundary x • (x - h n x) -- Function that projects unit ball onto its boundary along the line between x and (h n x). Always well-defined since there are no fixed points.
        have ray_fixes (x : Rn) (hx : ‖x‖ = 1) : ray_to_boundary x = 0 := by
          unfold ray_to_boundary
          have : (inner (𝕜 := ℝ) x (h n x)) -1 < 0 := by
            have : (inner (𝕜 := ℝ) x (h n x)) -1 ≤ 0 := by sorry
            sorry
          simp only [hx, one_pow, sub_self, mul_zero, add_zero, div_eq_zero_iff, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, Real.sqrt_sq_eq_abs,
            abs_of_neg this, neg_sub, sub_add_sub_cancel, sub_self, true_or]

        have : ∀ x ∈ closedBall 0 1, ‖j x‖ = 1 := by
          intro x hx
          sorry
        have j_range : range j ⊆ frontier (closedBall 0 1 : Set Rn) := by
          sorry


        have j_contdiff : ContDiffOn ℝ 1 j (closedBall 0 1 : Set Rn) := by
          have : ContDiffOn ℝ 1 (fun x => inner ℝ x (h n x)) (closedBall 0 1) := by exact ContDiffOn.inner _ (by fun_prop) (by fun_prop)
          have : ContDiffOn ℝ 1 (fun x => ‖x‖) (closedBall 0 1 : Set (EuclideanSpace ℝ (Fin N))) := by sorry
          have : ContDiff ℝ 1 (fun (x:EuclideanSpace ℝ (Fin N)) => ‖x‖) := by sorry

          have : ∀ x ∈ closedBall 0 1, (inner (𝕜 := ℝ) x (h n x) - ‖x‖^2)^2 + ‖x-(h n x)‖^2 * (1-‖x‖^2) ≠ 0 := by sorry

          fun_prop
          sorry

        have := not_exists_continuous_retraction_sphere (N := N) 0
        push_neg at this
        rcases this j j_range j_contdiff with ⟨y, ⟨y_on_sphere, y_fixed⟩⟩

        have sphere_fixed : IsFixedPt j y.val := by sorry
        contradiction



      -- -- have mollified : ∃ (m : ℕ → (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))),
      -- --   (∀ n, ContDiffOn ℝ 1 (m n) (closedBall 0 1 : Set Rn)) ∧
      -- --   (∀ n, (iSup fun y => ‖f y - m n y‖) < 1/n) := by
      -- --   sorry
      -- rcases mollified with ⟨m, hm_contdiff, hm_approx⟩
      -- have constrained : ∀ n, ∀ x, ‖m n x‖ ≤ 1 + 1/n := by sorry
      -- let m_constrained := fun n => fun x => (1 / (1 + 1 / n)) • (m n x)
      -- have m_constrained_contdiff : ∀ n, ContDiffOn ℝ 1 (m_constrained n) (closedBall 0 1 : Set Rn) := by
      --   fun_prop
      -- have m_constrained_range : ∀ n, range (m_constrained n) ⊆ (closedBall 0 1 : Set Rn) := by
      --   sorry

      -- have m_constrained_fixed_pts : ∀ n, ∃ x : EuclideanSpace ℝ (Fin N), IsFixedPt (m_constrained n) x := by
      --   by_contra h; push_neg at h
      --   rcases h with ⟨n, h_no_fixed⟩
      --   let ray_to_boundary : Rn → ℝ := fun x => ( ((inner (𝕜 := ℝ) x (m n x)) - ‖x‖ ^ 2) + √((inner (𝕜 := ℝ) x (m n x) - ‖x‖^2)^2 + ‖x-(m n x)‖^2 * (1-‖x‖^2)) ) / (‖m n x - x‖ ^ 2)
      --   have : ∀ x, (‖m n x - x‖ ^ 2) ≠ 0 := by
      --     sorry
      --   let g := fun x => x + ray_to_boundary x • (x - m n x) -- Function that projects unit ball onto its boundary along the line between x and (m n x). Always well-defined since there are no fixed points.
      --   have g_contdiff : ContinuousOn g (closedBall 0 1 : Set Rn) := by
      --     sorry
      --   have g_range : range g ⊆ frontier (closedBall 0 1 : Set Rn) := by
      --     have : ∀ x ∈ closedBall 0 1, ‖g x‖ = 1 := by
      --       intro x hx
      --       sorry
      --     sorry
      --   have := not_exists_continuous_retraction_sphere (N := N) 0
      --   sorry -- Contradiction
      -- sorry -- Take limit of fixed points of m_constrained n to get fixed point of f
      sorry

    have ok_on_all_balls (r : Real) (f : C((↑(closedBall 0 r) : Set (EuclideanSpace ℝ (Fin N))), (↑(closedBall 0 r): Set (EuclideanSpace ℝ (Fin N))))) (hr : 0 < r) : ∃ x : closedBall 0 r, IsFixedPt f x := by
      rcases f with ⟨f, hf_continuous⟩

      have scale1 (y : ↑(closedBall 0 1: Set (EuclideanSpace ℝ (Fin N)))) : r • y.val ∈ closedBall 0 r := by
        unfold closedBall; simp only [dist_zero_right, mem_setOf_eq]
        rw [norm_smul, Real.norm_of_nonneg (by
          apply le_of_lt
          exact hr)]
        have := y.property
        unfold closedBall at this; simp only [dist_zero_right, mem_setOf_eq] at this
        exact (mul_le_iff_le_one_right hr).mpr this

      have scale2 (y : ↑(closedBall 0 r: Set (EuclideanSpace ℝ (Fin N)))) : (1/r) • y.val ∈ closedBall 0 1 := by
        unfold closedBall;
        rw [mem_setOf_eq, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt (one_div_pos.mpr hr)), one_div]
        apply (mul_le_iff_le_one_right hr).mp
        rw [← mul_assoc, Field.mul_inv_cancel (r) (Ne.symm (ne_of_lt hr)), one_mul]
        have := y.property
        unfold closedBall at this; rw [mem_setOf_eq, dist_zero_right] at this
        exact this

      let g : (closedBall 0 1 : Set (EuclideanSpace ℝ (Fin N))) → (closedBall 0 1 : Set (EuclideanSpace ℝ (Fin N))) := fun y => ⟨(1/r) • (f (⟨r • y.val, scale1 y⟩)).val, scale2 _⟩
      have g_continuous : Continuous g := by fun_prop
      rcases ok_on_unit_ball ⟨g, g_continuous⟩ with ⟨x, x_fixed⟩
      use ⟨r • x.val, scale1 x⟩
      unfold IsFixedPt at x_fixed ⊢
      unfold g at x_fixed
      rw [ContinuousMap.coe_mk] at x_fixed ⊢
      rw [Subtype.mk_eq_mk] at x_fixed
      apply Mathlib.Tactic.LinearCombination.smul_const_eq (s := r) at x_fixed
      rw [← smul_assoc, smul_eq_mul, one_div, Field.mul_inv_cancel r (Ne.symm (ne_of_lt hr)), one_smul] at x_fixed
      exact SetCoe.ext x_fixed

    have bdd := Metric.isCompact_iff_isClosed_bounded.mp hK_compact |>.2
    obtain ⟨r, r_pos, hr⟩ := Bornology.IsBounded.subset_ball_lt bdd 0 0
    let g := fun y => compactProjection hK_compact hK_convex hK_nonempty (f y)
    have h_range_g : range g ⊆ K := by
      sorry
    have h_in_ball : range g ⊆ closedBall 0 r := by
      sorry
    have g_continuous : ContinuousOn g (closedBall 0 r) := by
      sorry
    obtain ⟨x, h_fixed⟩ := ok_on_all_balls r r_pos h_in_ball g_continuous
    have : x ∈ K := by
      sorry
    use x
    have : f x = x := by
      sorry
    exact this


-- TODO: rewrite compact projection stuff using new function formulation
