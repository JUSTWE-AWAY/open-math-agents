import OMAStatements.S_mo_159109
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @JUSTWE-AWAY

open Filter Set MeasureTheory Asymptotics
open scoped Topology

open OMA

private noncomputable def root (x : ℝ) : ℝ := Real.sqrt (max x 0)
private noncomputable def squarePos (x : ℝ) : ℝ := (max x 0) ^ 2
private noncomputable def loss (y t : ℝ) : ℝ :=
  y ^ 2 * (1 - Real.exp (-3 * t))

/-- The nonnegative square root decreases after removing the exponential growth.
The negative half-axis follows the linear expansion. -/
private noncomputable def advanceX (x y t : ℝ) : ℝ :=
  Real.exp (2 * t) * (min x 0 + squarePos (root x - loss y t))

private noncomputable def advanceY (y t : ℝ) : ℝ := y * Real.exp (-t)

private noncomputable def flow (p : S_mo_159109.State 2) (t : ℝ) :
    S_mo_159109.State 2 :=
  ![advanceX (p 0) (p 1) t, advanceY (p 1) t]

private noncomputable def field (p : S_mo_159109.State 2) : S_mo_159109.State 2 :=
  ![2 * p 0 - 6 * root (p 0) * (p 1) ^ 2, -p 1]

private theorem root_sq (x : ℝ) : root x ^ 2 = max x 0 :=
  Real.sq_sqrt (le_max_right _ _)

private theorem loss_nonneg (y : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ loss y t := by
  unfold loss
  apply mul_nonneg (sq_nonneg _)
  have h : Real.exp (-3 * t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
  simpa using sub_nonneg.mpr (show Real.exp (-3 * t) ≤ 1 by simpa using h)

private theorem clip_sub (z a : ℝ) (ha : 0 ≤ a) :
    max (max z 0 - a) 0 = max (z - a) 0 := by
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz]
  · rw [max_eq_right hz, max_eq_right (by linarith : 0 - a ≤ 0),
      max_eq_right (by linarith : z - a ≤ 0)]

private theorem root_advance (x y t : ℝ) (ht : 0 ≤ t) :
    root (advanceX x y t) = Real.exp t * max (root x - loss y t) 0 := by
  rcases le_total 0 x with hx | hx
  · have hn : 0 ≤ advanceX x y t := by
      simp only [advanceX, min_eq_right hx, zero_add, squarePos]
      positivity
    have hpow : Real.exp (2 * t) = Real.exp t ^ 2 := by
      rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, pow_two]
    unfold root at ⊢
    rw [max_eq_left hn, advanceX, min_eq_right hx, zero_add, squarePos, hpow,
      ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.exp_pos t).le (le_max_right _ _))]
    rfl
  · have hr : root x = 0 := by simp [root, max_eq_right hx]
    have hz : max (root x - loss y t) 0 = 0 :=
      max_eq_right (by rw [hr]; linarith [loss_nonneg y ht])
    have ha : advanceX x y t = Real.exp (2 * t) * x := by
      simp [advanceX, squarePos, min_eq_left hx, hz]
    have hn : advanceX x y t ≤ 0 := by
      rw [ha]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hx
    rw [hz, mul_zero]
    simp [root, max_eq_right hn]

private theorem min_advance (x y t : ℝ) (ht : 0 ≤ t) :
    min (advanceX x y t) 0 = Real.exp (2 * t) * min x 0 := by
  rcases le_total 0 x with hx | hx
  · have hn : 0 ≤ advanceX x y t := by
      simp only [advanceX, min_eq_right hx, zero_add, squarePos]
      positivity
    simp [min_eq_right hx, min_eq_right hn]
  · have hr : root x = 0 := by simp [root, max_eq_right hx]
    have hz : max (root x - loss y t) 0 = 0 :=
      max_eq_right (by rw [hr]; linarith [loss_nonneg y ht])
    have ha : advanceX x y t = Real.exp (2 * t) * x := by
      simp [advanceX, squarePos, min_eq_left hx, hz]
    have hn : advanceX x y t ≤ 0 := by
      rw [ha]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hx
    rw [min_eq_left hn, min_eq_left hx, ha]

private theorem loss_add (y s t : ℝ) :
    loss y (s + t) = loss y s + Real.exp (-s) * loss (advanceY y s) t := by
  simp only [loss, advanceY, show (-3 : ℝ) * (s + t) = -3 * s + -3 * t by ring,
    Real.exp_add, mul_pow]
  rw [show Real.exp (-s) ^ 2 = Real.exp (-s) * Real.exp (-s) by ring]
  rw [show Real.exp (-3 * s) = Real.exp (-s) * (Real.exp (-s) * Real.exp (-s)) by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring]
  ring

private theorem flow_zero (p : S_mo_159109.State 2) : flow p 0 = p := by
  have hx : advanceX (p 0) (p 1) 0 = p 0 := by
    have hr : 0 ≤ root (p 0) := Real.sqrt_nonneg _
    have hL : loss (p 1) 0 = 0 := by simp [loss]
    simp only [advanceX, mul_zero, Real.exp_zero, one_mul, hL, sub_zero, squarePos,
      max_eq_left hr, root_sq]
    rcases le_total 0 (p 0) with hn | hn
    · simp [min_eq_right hn, max_eq_left hn]
    · simp [min_eq_left hn, max_eq_right hn]
  funext i
  fin_cases i
  · simpa [flow] using hx
  · simp [flow, advanceY]

private theorem clip_scale (c z : ℝ) (hc : 0 ≤ c) :
    max (c * z) 0 = c * max z 0 := by
  simpa only [mul_zero] using (mul_max_of_nonneg z 0 hc).symm

private theorem advanceX_add (x y s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    advanceX (advanceX x y s) (advanceY y s) t = advanceX x y (s + t) := by
  have hrec : loss (advanceY y s) t =
      Real.exp s * (Real.exp (-s) * loss (advanceY y s) t) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  unfold advanceX at ⊢
  change Real.exp (2 * t) * (min (advanceX x y s) 0 +
    squarePos (root (advanceX x y s) - loss (advanceY y s) t)) = _
  rw [min_advance x y s hs, root_advance x y s hs, squarePos, hrec, ← mul_sub,
    clip_scale _ _ (Real.exp_pos s).le, mul_pow,
    clip_sub _ _ (mul_nonneg (Real.exp_pos _).le (loss_nonneg _ ht))]
  have hpow : Real.exp s ^ 2 = Real.exp (2 * s) := by
    rw [show (2 : ℝ) * s = s + s by ring, Real.exp_add, pow_two]
  rw [hpow]
  simp only [loss_add, squarePos]
  rw [show (2 : ℝ) * (s + t) = 2 * s + 2 * t by ring, Real.exp_add]
  rw [show root x - (loss y s + Real.exp (-s) * loss (advanceY y s) t) =
    root x - loss y s - Real.exp (-s) * loss (advanceY y s) t by ring]
  ring

private theorem flow_add (p : S_mo_159109.State 2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (flow p s) t = flow p (s + t) := by
  funext i
  fin_cases i
  · simpa [flow] using advanceX_add (p 0) (p 1) s t hs ht
  · change (p 1 * Real.exp (-s)) * Real.exp (-t) = p 1 * Real.exp (-(s + t))
    rw [neg_add, Real.exp_add, mul_assoc]

private theorem flow_continuous : Continuous (Function.uncurry flow) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : S_mo_159109.State 2 × ℝ =>
      advanceX (q.1 0) (q.1 1) q.2)
    unfold advanceX squarePos root loss
    fun_prop
  · change Continuous (fun q : S_mo_159109.State 2 × ℝ => advanceY (q.1 1) q.2)
    unfold advanceY
    fun_prop

private theorem squarePos_deriv (x : ℝ) : HasDerivAt squarePos (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [max_eq_right hneg.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hneg] with z hz
    simp [squarePos, max_eq_right hz.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
    intro c hc
    filter_upwards [gt_mem_nhds hc] with u hu
    simp only [zero_add, squarePos, max_self, zero_pow (by decide : 2 ≠ 0),
      sub_zero, smul_zero, Real.norm_eq_abs]
    rcases le_total 0 u with hnonneg | hnonpos
    · rw [max_eq_left hnonneg, abs_of_nonneg (sq_nonneg u), abs_of_nonneg hnonneg]
      simpa [pow_two, mul_comm] using mul_le_mul_of_nonneg_left hu.le hnonneg
    · simp [max_eq_right hnonpos, mul_nonneg hc.le (abs_nonneg u)]
  · rw [max_eq_left hpos.le]
    have h : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hpos] with z hz
    simp [squarePos, max_eq_left hz.le]

private theorem exp_deriv (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp

private theorem loss_deriv (y t : ℝ) :
    HasDerivAt (loss y) (3 * y ^ 2 * Real.exp (-3 * t)) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).sub (exp_deriv (-3) t)).const_mul (y ^ 2)
  refine h.congr_deriv ?_
  ring

private theorem advanceX_deriv (x y t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (advanceX x y)
      (2 * advanceX x y t - 6 * root (advanceX x y t) * (advanceY y t) ^ 2) t := by
  have hinner := (hasDerivAt_const t (root x)).sub (loss_deriv y t)
  have hclip := (squarePos_deriv (root x - loss y t)).comp t hinner
  have h := (exp_deriv 2 t).mul ((hasDerivAt_const t (min x 0)).add hclip)
  refine h.congr_deriv ?_
  rw [root_advance x y t ht]
  simp only [advanceX, advanceY, Pi.add_apply, Pi.sub_apply, Function.comp_apply, zero_sub,
    zero_add, mul_pow]
  have heq : Real.exp (2 * t) * Real.exp (-3 * t) =
      Real.exp t * Real.exp (-t) ^ 2 := by
    rw [pow_two, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  nlinarith [congrArg (fun z : ℝ => z * (6 * max (root x - loss y t) 0 * y ^ 2)) heq]

private theorem flow_deriv (p : S_mo_159109.State 2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (flow p) (field (flow p t)) (Ici 0) t := by
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [flow, field] using advanceX_deriv (p 0) (p 1) t ht
  · have h : HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-t)) t := by
      simpa only [neg_one_mul] using exp_deriv (-1) t
    simpa [flow, field, advanceY] using h.const_mul (p 1)

private noncomputable def linearPart :
    S_mo_159109.State 2 →L[ℝ] S_mo_159109.State 2 :=
  ContinuousLinearMap.pi (fun i =>
    ![(2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2),
      -ContinuousLinearMap.proj (1 : Fin 2)] i)

private theorem field_zero : field 0 = 0 := by
  funext i
  fin_cases i <;> simp [field]

private theorem field_linearization : HasFDerivAt field linearPart 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  have hcont : Continuous (fun p : S_mo_159109.State 2 => 6 * root (p 0) * p 1) := by
    unfold root
    fun_prop
  have hT : Tendsto (fun p : S_mo_159109.State 2 => ‖6 * root (p 0) * p 1‖)
      (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using hcont.norm.continuousAt (x := (0 : S_mo_159109.State 2))
  filter_upwards [hT.eventually (gt_mem_nhds hc)] with p hp
  simp only [zero_add, field_zero, sub_zero]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · change ‖2 * p 0 - 6 * root (p 0) * (p 1) ^ 2 - 2 * p 0‖ ≤ c * ‖p‖
    rw [show 2 * p 0 - 6 * root (p 0) * (p 1) ^ 2 - 2 * p 0 =
      -(6 * root (p 0) * p 1 * p 1) by ring, norm_neg, norm_mul]
    exact mul_le_mul hp.le (norm_le_pi_norm p 1) (norm_nonneg _) hc.le
  · change ‖-p 1 - -p 1‖ ≤ c * ‖p‖
    simp [mul_nonneg hc.le (norm_nonneg _)]

private theorem unstable : S_mo_159109.IsUnstableEquilibrium field 0 := by
  refine ⟨field_zero, linearPart, 2, 0, ![1, 0], 0, field_linearization, by norm_num,
    Or.inl ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num at h0
  · funext i
    fin_cases i <;> norm_num [linearPart]
  · simp

private noncomputable def energy (p : S_mo_159109.State 2) : ℝ :=
  -(p 0) ^ 2 + 11 * (p 1) ^ 8

private theorem energy_deriv (p : S_mo_159109.State 2) :
    ∃ dV : S_mo_159109.State 2 →L[ℝ] ℝ, HasFDerivAt energy dV p ∧
      (field p ≠ 0 → dV (field p) < 0) := by
  have hx := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).pow 2
  have hy := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).pow 8
  have hd := hx.neg.add (hy.const_mul (11 : ℝ))
  refine ⟨_, hd, ?_⟩
  intro hf
  let x := p 0
  let y := p 1
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hf
    have hp : p = 0 := by
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    simpa [hp] using field_zero
  have target :
      -2 * x * (2 * x - 6 * root x * y ^ 2) + 88 * y ^ 7 * (-y) < 0 := by
    have hnegative : -x ^ 2 - 7 * y ^ 8 < 0 := by
      rcases hxy with hx' | hy'
      · nlinarith [sq_pos_of_ne_zero hx', pow_nonneg (sq_nonneg y) 4,
          show (y ^ 2) ^ 4 = y ^ 8 by ring]
      · have hv : 0 < y ^ 8 := by
          rw [show y ^ 8 = (y ^ 2) ^ 4 by ring]
          positivity
        nlinarith [sq_nonneg x]
    suffices h : -2 * x * (2 * x - 6 * root x * y ^ 2) + 88 * y ^ 7 * (-y) ≤
        -x ^ 2 - 7 * y ^ 8 from h.trans_lt hnegative
    rcases le_total 0 x with hx' | hx'
    · have hsq : root x ^ 2 = x := by rw [root_sq, max_eq_left hx']
      have hyoung : 4 * root x ^ 3 * y ^ 2 ≤ root x ^ 4 + 27 * y ^ 8 := by
        have hprod : 0 ≤ (root x - 3 * y ^ 2) ^ 2 *
            (root x ^ 2 + 2 * root x * y ^ 2 + 3 * y ^ 4) := by
          have hr : 0 ≤ root x := Real.sqrt_nonneg _
          positivity
        nlinarith only [hprod]
      have hcube : root x ^ 3 = x * root x := by
        rw [show root x ^ 3 = root x ^ 2 * root x by ring, hsq]
      rw [hcube, show root x ^ 4 = (root x ^ 2) ^ 2 by ring, hsq] at hyoung
      nlinarith only [hyoung]
    · have hr : root x = 0 := by simp [root, max_eq_right hx']
      rw [hr]
      nlinarith [sq_nonneg x, pow_nonneg (sq_nonneg y) 4,
        show (y ^ 2) ^ 4 = y ^ 8 by ring]
  simp [x, y, field, mul_assoc, mul_left_comm, mul_comm] at target ⊢
  nlinarith only [target]

private def rectangle : Set (S_mo_159109.State 2) :=
  {p | 0 < p 0 ∧ p 0 < 1 / 100 ∧ 1 < p 1 ∧ p 1 < 2}

private theorem rectangle_open : IsOpen rectangle := by
  exact (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).inter
    ((isOpen_lt (continuous_apply (0 : Fin 2)) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).inter
        (isOpen_lt (continuous_apply (1 : Fin 2)) continuous_const)))

private theorem rectangle_nonempty : rectangle.Nonempty := by
  refine ⟨![(1 / 200 : ℝ), 3 / 2], ?_⟩
  norm_num [rectangle]

private theorem basin (p : S_mo_159109.State 2) (hp : p ∈ rectangle) :
    Tendsto (flow p) atTop (𝓝 0) := by
  have hp' : 0 < p 0 ∧ p 0 < 1 / 100 ∧ 1 < p 1 ∧ p 1 < 2 := hp
  have hroot : root (p 0) < (p 1) ^ 2 := by
    have hsq : root (p 0) ^ 2 = p 0 := by rw [root_sq, max_eq_left hp'.1.le]
    have hr : 0 ≤ root (p 0) := Real.sqrt_nonneg _
    have h1 : root (p 0) < 1 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ root (p 0) + 1)]
    nlinarith [mul_pos (sub_pos.mpr hp'.2.2.1) (by linarith : 0 < p 1 + 1)]
  have hE : Tendsto (fun t : ℝ => Real.exp (-3 * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have hL : Tendsto (loss (p 1)) atTop (𝓝 ((p 1) ^ 2)) := by
    change Tendsto (fun t : ℝ => (p 1) ^ 2 * (1 - Real.exp (-3 * t))) atTop (𝓝 ((p 1) ^ 2))
    simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := (p 1) ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hE)
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · apply tendsto_const_nhds.congr'
    filter_upwards [hL.eventually (lt_mem_nhds hroot)] with t ht
    change (0 : ℝ) = advanceX (p 0) (p 1) t
    simp [advanceX, squarePos, min_eq_right hp'.1.le,
      max_eq_right (sub_nonpos.mpr ht.le)]
  · simpa [flow, advanceY] using
      (tendsto_const_nhds (x := p 1)).mul Real.tendsto_exp_neg_atTop_nhds_zero

private theorem omega_zero {v : ℝ → S_mo_159109.State 2}
    (h : Tendsto v atTop (𝓝 0)) : S_mo_159109.IsOmegaLimitPoint v 0 := by
  intro T ε hε
  have hball : ∀ᶠ t in atTop, dist (v t) 0 < ε :=
    h.eventually (Metric.ball_mem_nhds _ hε)
  rcases (eventually_atTop.1 hball) with ⟨b, hb⟩
  exact ⟨max b (max 0 T), le_max_right _ _, hb _ (le_max_left _ _)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109.main) := by
  intro h
  have hzero := h 2 field flow flow_continuous.continuousOn flow_zero flow_add flow_deriv
    ⟨energy, energy_deriv⟩
  have hpos : 0 < volume rectangle := rectangle_open.measure_pos volume rectangle_nonempty
  have hincl : rectangle ⊆ {p | ∃ z, S_mo_159109.IsUnstableEquilibrium field z ∧
      S_mo_159109.IsOmegaLimitPoint (flow p) z} :=
    fun p hp => ⟨0, unstable, omega_zero (basin p hp)⟩
  have hle := measure_mono (μ := volume) hincl
  rw [hzero] at hle
  exact (not_le_of_gt hpos) hle
