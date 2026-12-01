import OMAStatements.S_mo_233462

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.Sol233462

open OMA.S_mo_233462

noncomputable def phi (H K δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ (H*K-1-δ) * p.2 ^ (H*K-1) + (2*H*K-1) * (p.1 ^ (-δ) * |p.1 - p.2| ^ (2*H*K-2))

noncomputable def Cc (H K δ : ℝ) : ℝ :=
  1 / (H*K-1-δ+1) * (1 / (H*K-1+1)) + (2*H*K-1) * (1 / (-δ+1) * (2 / (2*H*K-2+1)))

noncomputable def Fw (H K θ : ℝ) (t : ℝ × ℝ) : ℝ :=
  Real.exp (θ * t.1) * Real.exp (θ * t.2) * kernel H K t

noncomputable def Gw (H K θ : ℝ) (s : ℝ × ℝ) : ℝ :=
  Real.exp (-θ * s.1) * Real.exp (-θ * s.2) * kernel H K s

lemma kernel_meas (H K : ℝ) : Measurable (kernel H K) := by
  unfold kernel
  exact continuous_abs.measurable.comp
    ((((measurable_fst.mul measurable_snd).pow_const _).mul
      (((measurable_fst.pow_const _).add (measurable_snd.pow_const _)).pow_const _)).add
      (measurable_const.mul
        ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)))

lemma kernel_nonneg (H K : ℝ) (p : ℝ × ℝ) : 0 ≤ kernel H K p := by
  unfold kernel; exact abs_nonneg _

lemma int_rpow {r T : ℝ} (hr : -1 < r) (hT : 0 < T) :
    Integrable (fun x : ℝ => x ^ r) (volume.restrict (Ioc (0:ℝ) T)) ∧
    ∫ x, x ^ r ∂(volume.restrict (Ioc (0:ℝ) T)) = T ^ (r+1) / (r+1) := by
  refine ⟨(intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hr).1, ?_⟩
  rw [← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hr),
    Real.zero_rpow (by linarith : (0:ℝ) < r + 1).ne', sub_zero]

lemma J_bound {a T x : ℝ} (ha : -1 < a) (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    Integrable (fun y : ℝ => |x - y| ^ a) (volume.restrict (Ioc (0:ℝ) T)) ∧
    ∫ y, |x - y| ^ a ∂(volume.restrict (Ioc (0:ℝ) T)) ≤ 2 * T ^ (a+1) / (a+1) := by
  have ha1 : 0 < a + 1 := by linarith
  have hT : 0 ≤ T := le_trans hx0 hxT
  have hL : IntervalIntegrable (fun y : ℝ => (x - y) ^ a) volume 0 x := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := x) (b := 0) ha).comp_sub_left x
    rw [sub_self, sub_zero] at this
    exact this
  have hR : IntervalIntegrable (fun y : ℝ => (y - x) ^ a) volume x T := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T - x) ha).comp_sub_right x
    rw [zero_add, sub_add_cancel] at this
    exact this
  have eqL : EqOn (fun y : ℝ => (x - y) ^ a) (fun y : ℝ => |x - y| ^ a) (Set.uIcc 0 x) := by
    intro y hy
    rw [Set.uIcc_of_le hx0] at hy
    show (x - y) ^ a = |x - y| ^ a
    rw [abs_of_nonneg (by linarith [hy.2] : (0:ℝ) ≤ x - y)]
  have eqR : EqOn (fun y : ℝ => (y - x) ^ a) (fun y : ℝ => |x - y| ^ a) (Set.uIcc x T) := by
    intro y hy
    rw [Set.uIcc_of_le hxT] at hy
    show (y - x) ^ a = |x - y| ^ a
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1] : (0:ℝ) ≤ y - x)]
  have hL' : IntervalIntegrable (fun y : ℝ => |x - y| ^ a) volume 0 x :=
    (intervalIntegrable_congr (eqL.mono Set.uIoc_subset_uIcc)).mp hL
  have hR' : IntervalIntegrable (fun y : ℝ => |x - y| ^ a) volume x T :=
    (intervalIntegrable_congr (eqR.mono Set.uIoc_subset_uIcc)).mp hR
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hL'.trans hR'), ?_⟩
  rw [← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_add_adjacent_intervals hL' hR']
  have e1 : ∫ y in (0:ℝ)..x, |x - y| ^ a = x ^ (a+1) / (a+1) := by
    rw [← intervalIntegral.integral_congr eqL]
    rw [show (∫ y in (0:ℝ)..x, (x - y) ^ a) = ∫ y in x - x..x - 0, y ^ a from
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ a) x]
    rw [sub_self, sub_zero, integral_rpow (Or.inl ha), Real.zero_rpow ha1.ne', sub_zero]
  have e2 : ∫ y in x..T, |x - y| ^ a = (T - x) ^ (a+1) / (a+1) := by
    rw [← intervalIntegral.integral_congr eqR]
    rw [show (∫ y in x..T, (y - x) ^ a) = ∫ y in x - x..T - x, y ^ a from
      intervalIntegral.integral_comp_sub_right (fun y : ℝ => y ^ a) x]
    rw [sub_self, integral_rpow (Or.inl ha), Real.zero_rpow ha1.ne', sub_zero]
  rw [e1, e2, ← add_div, div_le_div_iff_of_pos_right ha1]
  have h1 : x ^ (a+1) ≤ T ^ (a+1) := Real.rpow_le_rpow hx0 hxT ha1.le
  have h2 : (T - x) ^ (a+1) ≤ T ^ (a+1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) ha1.le
  linarith

lemma exp_neg_le {u δ : ℝ} (hu : 0 < u) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (-u) ≤ u ^ (-δ) := by
  have h1 : u ^ δ ≤ Real.exp u := by
    have : u ^ δ ≤ 1 + u := by
      rcases le_total u 1 with h | h
      · have := Real.rpow_le_one hu.le h hδ0
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h hδ1
        rw [Real.rpow_one] at this
        linarith
    linarith [Real.add_one_le_exp u]
  rw [Real.rpow_neg hu.le, Real.exp_neg]
  exact inv_anti₀ (Real.rpow_pos_of_pos hu δ) h1

lemma kernel_le {H K δ p1 p2 : ℝ} (hH : 0 < H) (hK1 : K < 1) (hHK : 1 < 2*H*K)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    p1 ^ (-δ) * kernel H K (p1, p2) ≤ phi H K δ (p1, p2) := by
  have hA0 : 0 ≤ (p1*p2) ^ (2*H-1) * (p1^(2*H)+p2^(2*H))^(K-2) :=
    mul_nonneg (Real.rpow_nonneg (mul_pos hp1 hp2).le _)
      (Real.rpow_nonneg (add_pos (Real.rpow_pos_of_pos hp1 _) (Real.rpow_pos_of_pos hp2 _)).le _)
  have hB0 : 0 ≤ (2*H*K-1) * |p1-p2|^(2*H*K-2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  have hk : kernel H K (p1, p2) = (p1*p2) ^ (2*H-1) * (p1^(2*H)+p2^(2*H))^(K-2) +
      (2*H*K-1) * |p1-p2|^(2*H*K-2) := by
    unfold kernel
    exact abs_of_nonneg (add_nonneg hA0 hB0)
  have hu := Real.rpow_pos_of_pos hp1 H
  have hv := Real.rpow_pos_of_pos hp2 H
  have hsq1 : p1 ^ (2*H) = (p1 ^ H) ^ 2 := by
    rw [show 2*H = H*2 by ring, Real.rpow_mul hp1.le, Real.rpow_two]
  have hsq2 : p2 ^ (2*H) = (p2 ^ H) ^ 2 := by
    rw [show 2*H = H*2 by ring, Real.rpow_mul hp2.le, Real.rpow_two]
  have hs : (p1*p2) ^ H ≤ p1^(2*H)+p2^(2*H) := by
    rw [Real.mul_rpow hp1.le hp2.le, hsq1, hsq2]
    nlinarith [sq_nonneg (p1^H - p2^H), mul_pos hu hv]
  have hP : 0 < p1*p2 := mul_pos hp1 hp2
  have hPH : 0 < (p1*p2)^H := Real.rpow_pos_of_pos hP H
  have hpow : (p1^(2*H)+p2^(2*H))^(K-2) ≤ ((p1*p2)^H)^(K-2) :=
    Real.rpow_le_rpow_of_nonpos hPH hs (by linarith)
  have hA : (p1*p2) ^ (2*H-1) * (p1^(2*H)+p2^(2*H))^(K-2) ≤ p1^(H*K-1) * p2^(H*K-1) := by
    calc (p1*p2) ^ (2*H-1) * (p1^(2*H)+p2^(2*H))^(K-2)
        ≤ (p1*p2) ^ (2*H-1) * ((p1*p2)^H)^(K-2) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hP.le _)
      _ = (p1*p2)^(H*K-1) := by
          rw [← Real.rpow_mul hP.le, ← Real.rpow_add hP]
          congr 1
          ring
      _ = p1^(H*K-1) * p2^(H*K-1) := Real.mul_rpow hp1.le hp2.le
  have hq := Real.rpow_pos_of_pos hp1 (-δ)
  have hd : p1 ^ (H*K-1-δ) = p1 ^ (-δ) * p1 ^ (H*K-1) := by
    rw [← Real.rpow_add hp1]
    congr 1
    ring
  have hA' := mul_le_mul_of_nonneg_left hA hq.le
  rw [hk]
  show p1 ^ (-δ) * ((p1*p2) ^ (2*H-1) * (p1^(2*H)+p2^(2*H))^(K-2) +
      (2*H*K-1) * |p1-p2|^(2*H*K-2)) ≤
    p1 ^ (H*K-1-δ) * p2 ^ (H*K-1) + (2*H*K-1) * (p1 ^ (-δ) * |p1 - p2| ^ (2*H*K-2))
  rw [hd]
  calc p1 ^ (-δ) * ((p1*p2) ^ (2*H-1) * (p1^(2*H)+p2^(2*H))^(K-2) +
      (2*H*K-1) * |p1-p2|^(2*H*K-2))
      = p1 ^ (-δ) * ((p1*p2) ^ (2*H-1) * (p1^(2*H)+p2^(2*H))^(K-2)) +
        (2*H*K-1) * (p1 ^ (-δ) * |p1 - p2| ^ (2*H*K-2)) := by ring
    _ ≤ p1 ^ (-δ) * (p1^(H*K-1) * p2^(H*K-1)) +
        (2*H*K-1) * (p1 ^ (-δ) * |p1 - p2| ^ (2*H*K-2)) := by linarith
    _ = p1 ^ (-δ) * p1 ^ (H*K-1) * p2 ^ (H*K-1) +
        (2*H*K-1) * (p1 ^ (-δ) * |p1 - p2| ^ (2*H*K-2)) := by ring

lemma ae_mem (T : ℝ) :
    ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))),
      p.1 ∈ Ioc (0:ℝ) T ∧ p.2 ∈ Ioc (0:ℝ) T := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

lemma phi_int {H K δ T : ℝ} (hH : 0 < H) (hK1 : K < 1) (hHK : 1 < 2*H*K)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hδ : δ < H*K) (hT : 0 < T) :
    Integrable (phi H K δ)
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ∧
    ∫ p, phi H K δ p ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T)))
      ≤ Cc H K δ * T ^ (2*H*K-δ) := by
  have ha : -1 < 2*H*K-2 := by linarith
  have h1 := int_rpow (r := H*K-1-δ) (by linarith) hT
  have h2 := int_rpow (r := H*K-1) (by linarith) hT
  have h3 := int_rpow (r := -δ) (by linarith) hT
  have hg1 : Integrable (fun p : ℝ × ℝ => p.1 ^ (H*K-1-δ) * p.2 ^ (H*K-1))
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) :=
    h1.1.mul_prod h2.1
  have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 ^ (-δ) * |p.1 - p.2| ^ (2*H*K-2))
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) :=
    ((measurable_fst.pow_const _).mul
      ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)).aestronglyMeasurable
  have hinner : ∀ x ∈ Ioc (0:ℝ) T,
      ∫ y, x ^ (-δ) * |x - y| ^ (2*H*K-2) ∂(volume.restrict (Ioc (0:ℝ) T)) ≤
        x ^ (-δ) * (2 * T ^ (2*H*K-2+1) / (2*H*K-2+1)) := by
    intro x hx
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (J_bound ha hx.1.le hx.2).2 (Real.rpow_nonneg hx.1.le _)
  have hg2 : Integrable (fun p : ℝ × ℝ => p.1 ^ (-δ) * |p.1 - p.2| ^ (2*H*K-2))
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) := by
    rw [integrable_prod_iff hm2]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (J_bound ha hx.1.le hx.2).1.const_mul _
    · refine Integrable.mono' (h3.1.mul_const (2 * T ^ (2*H*K-2+1) / (2*H*K-2+1)))
        hm2.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have e : ∫ y, ‖x ^ (-δ) * |x - y| ^ (2*H*K-2)‖ ∂(volume.restrict (Ioc (0:ℝ) T)) =
          ∫ y, x ^ (-δ) * |x - y| ^ (2*H*K-2) ∂(volume.restrict (Ioc (0:ℝ) T)) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (abs_nonneg _) _))
      show ‖∫ y, ‖x ^ (-δ) * |x - y| ^ (2*H*K-2)‖ ∂(volume.restrict (Ioc (0:ℝ) T))‖ ≤ _
      rw [e, Real.norm_of_nonneg (integral_nonneg fun y =>
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (abs_nonneg _) _))]
      exact hinner x hx
  have hI2 : ∫ p, p.1 ^ (-δ) * |p.1 - p.2| ^ (2*H*K-2)
      ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ≤
      T ^ (-δ+1) / (-δ+1) * (2 * T ^ (2*H*K-2+1) / (2*H*K-2+1)) := by
    rw [integral_prod _ hg2, ← h3.2, ← integral_mul_const]
    refine integral_mono_of_nonneg ?_ (h3.1.mul_const _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact integral_nonneg fun y =>
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hinner x hx
  have hI1 : ∫ p, p.1 ^ (H*K-1-δ) * p.2 ^ (H*K-1)
      ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) =
      T ^ (H*K-1-δ+1) / (H*K-1-δ+1) * (T ^ (H*K-1+1) / (H*K-1+1)) := by
    rw [integral_prod_mul (fun x : ℝ => x ^ (H*K-1-δ)) (fun y : ℝ => y ^ (H*K-1)), h1.2, h2.2]
  have hphi : phi H K δ = fun p : ℝ × ℝ => p.1 ^ (H*K-1-δ) * p.2 ^ (H*K-1) +
      (2*H*K-1) * (p.1 ^ (-δ) * |p.1 - p.2| ^ (2*H*K-2)) := rfl
  have hint : Integrable (phi H K δ)
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) := by
    rw [hphi]
    exact hg1.add (hg2.const_mul _)
  refine ⟨hint, ?_⟩
  have p1 : T ^ (H*K-1-δ+1) * T ^ (H*K-1+1) = T ^ (2*H*K-δ) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have p2 : T ^ (-δ+1) * T ^ (2*H*K-2+1) = T ^ (2*H*K-δ) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hc : 0 ≤ 2*H*K-1 := by linarith
  rw [hphi, integral_add hg1 (hg2.const_mul (2*H*K-1)), integral_const_mul, hI1]
  calc T ^ (H*K-1-δ+1) / (H*K-1-δ+1) * (T ^ (H*K-1+1) / (H*K-1+1)) +
        (2*H*K-1) * ∫ p, p.1 ^ (-δ) * |p.1 - p.2| ^ (2*H*K-2)
          ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T)))
      ≤ T ^ (H*K-1-δ+1) / (H*K-1-δ+1) * (T ^ (H*K-1+1) / (H*K-1+1)) +
        (2*H*K-1) * (T ^ (-δ+1) / (-δ+1) * (2 * T ^ (2*H*K-2+1) / (2*H*K-2+1))) := by
          have := mul_le_mul_of_nonneg_left hI2 hc
          linarith
    _ = (T ^ (H*K-1-δ+1) * T ^ (H*K-1+1)) * (1 / (H*K-1-δ+1) * (1 / (H*K-1+1))) +
        (T ^ (-δ+1) * T ^ (2*H*K-2+1)) *
          ((2*H*K-1) * (1 / (-δ+1) * (2 / (2*H*K-2+1)))) := by ring
    _ = Cc H K δ * T ^ (2*H*K-δ) := by
          rw [p1, p2, Cc]
          ring

lemma integrand_eq (H K θ : ℝ) :
    integrand H K θ = fun z => Fw H K θ z.1 * Gw H K θ z.2 := by
  funext z
  unfold integrand Fw Gw
  rw [show θ*(z.1.1-z.2.1) = θ*z.1.1 + -θ*z.2.1 by ring,
    show θ*(z.1.2-z.2.2) = θ*z.1.2 + -θ*z.2.2 by ring, Real.exp_add, Real.exp_add]
  ring

lemma meas_eq (T : ℝ) :
    ((volume.prod volume).prod (volume.prod volume)).restrict (square T ×ˢ square T) =
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))).prod
        ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) := by
  simp only [square]
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := T)),
    Measure.prod_restrict, Measure.prod_restrict]

lemma F_pt {H K θ T t1 t2 : ℝ} (hH : 0 < H) (hK1 : K < 1) (hHK : 1 < 2*H*K) (hθ : 0 < θ)
    (h1 : 0 < t1 ∧ t1 ≤ T) (h2 : 0 < t2 ∧ t2 ≤ T) :
    0 ≤ Fw H K θ (t1, t2) ∧ Fw H K θ (t1, t2) ≤ Real.exp (2*θ*T) * phi H K 0 (t1, t2) := by
  have hk := kernel_le (δ := 0) hH hK1 hHK h1.1 h2.1
  rw [neg_zero, Real.rpow_zero, one_mul] at hk
  have hk0 := kernel_nonneg H K (t1, t2)
  unfold Fw
  refine ⟨mul_nonneg (by positivity) hk0, ?_⟩
  show Real.exp (θ * t1) * Real.exp (θ * t2) * kernel H K (t1, t2) ≤ _
  have e1 : Real.exp (θ * t1) ≤ Real.exp (θ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1.2 hθ.le)
  have e2 : Real.exp (θ * t2) ≤ Real.exp (θ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2.2 hθ.le)
  have e3 : Real.exp (2*θ*T) = Real.exp (θ * T) * Real.exp (θ * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e3]
  have e12 : Real.exp (θ * t1) * Real.exp (θ * t2) ≤ Real.exp (θ * T) * Real.exp (θ * T) :=
    mul_le_mul e1 e2 (Real.exp_pos _).le (Real.exp_pos _).le
  exact mul_le_mul e12 hk hk0 (by positivity)

lemma G_pt {H K θ T t1 t2 : ℝ} (hH : 0 < H) (hK1 : K < 1) (hHK : 1 < 2*H*K) (hθ : 0 < θ)
    (h1 : 0 < t1 ∧ t1 ≤ T) (h2 : 0 < t2 ∧ t2 ≤ T) :
    0 ≤ Gw H K θ (t1, t2) ∧
      Gw H K θ (t1, t2) ≤ θ ^ (-(1/2:ℝ)) * phi H K (1/2) (t1, t2) := by
  have hk := kernel_le (δ := 1/2) hH hK1 hHK h1.1 h2.1
  have hk0 := kernel_nonneg H K (t1, t2)
  unfold Gw
  refine ⟨mul_nonneg (by positivity) hk0, ?_⟩
  show Real.exp (-θ * t1) * Real.exp (-θ * t2) * kernel H K (t1, t2) ≤ _
  have e1 : Real.exp (-θ * t1) ≤ θ ^ (-(1/2:ℝ)) * t1 ^ (-(1/2:ℝ)) := by
    rw [neg_mul, ← Real.mul_rpow hθ.le h1.1.le]
    exact exp_neg_le (mul_pos hθ h1.1) (by norm_num) (by norm_num)
  have e2 : Real.exp (-θ * t2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_pos hθ h2.1]
  have hθp := Real.rpow_pos_of_pos hθ (-(1/2:ℝ))
  have ht1p := Real.rpow_pos_of_pos h1.1 (-(1/2:ℝ))
  calc Real.exp (-θ * t1) * Real.exp (-θ * t2) * kernel H K (t1, t2)
      ≤ (θ ^ (-(1/2:ℝ)) * t1 ^ (-(1/2:ℝ))) * 1 * kernel H K (t1, t2) :=
        mul_le_mul (mul_le_mul e1 e2 (Real.exp_pos _).le (mul_pos hθp ht1p).le) le_rfl hk0
          (mul_nonneg (mul_pos hθp ht1p).le zero_le_one)
    _ = θ ^ (-(1/2:ℝ)) * (t1 ^ (-(1/2:ℝ)) * kernel H K (t1, t2)) := by ring
    _ ≤ θ ^ (-(1/2:ℝ)) * phi H K (1/2) (t1, t2) :=
        mul_le_mul_of_nonneg_left hk hθp.le

lemma FG {H K θ T : ℝ} (hH : 0 < H) (hK1 : K < 1) (hHK : 1 < 2*H*K) (hθ : 0 < θ)
    (hT : 0 < T) :
    Integrable (Fw H K θ)
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ∧
    Integrable (Gw H K θ)
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ∧
    0 ≤ ∫ t, Fw H K θ t
      ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ∧
    ∫ t, Fw H K θ t
      ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ≤
      Real.exp (2*θ*T) * (Cc H K 0 * T ^ (2*H*K-0)) ∧
    0 ≤ ∫ t, Gw H K θ t
      ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ∧
    ∫ t, Gw H K θ t
      ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) ≤
      θ ^ (-(1/2:ℝ)) * (Cc H K (1/2) * T ^ (2*H*K-1/2)) := by
  have hP0 := phi_int (δ := 0) hH hK1 hHK le_rfl (by norm_num) (by nlinarith) hT
  have hP1 := phi_int (δ := 1/2) hH hK1 hHK (by norm_num) (by norm_num) (by linarith) hT
  have hFm : Measurable (Fw H K θ) :=
    ((Real.measurable_exp.comp (measurable_fst.const_mul θ)).mul
      (Real.measurable_exp.comp (measurable_snd.const_mul θ))).mul (kernel_meas H K)
  have hGm : Measurable (Gw H K θ) :=
    ((Real.measurable_exp.comp (measurable_fst.const_mul (-θ))).mul
      (Real.measurable_exp.comp (measurable_snd.const_mul (-θ)))).mul (kernel_meas H K)
  have hFb : ∀ᵐ t ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))),
      0 ≤ Fw H K θ t ∧ Fw H K θ t ≤ Real.exp (2*θ*T) * phi H K 0 t := by
    filter_upwards [ae_mem T] with t ht
    obtain ⟨t1, t2⟩ := t
    exact F_pt hH hK1 hHK hθ ht.1 ht.2
  have hGb : ∀ᵐ t ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))),
      0 ≤ Gw H K θ t ∧ Gw H K θ t ≤ θ ^ (-(1/2:ℝ)) * phi H K (1/2) t := by
    filter_upwards [ae_mem T] with t ht
    obtain ⟨t1, t2⟩ := t
    exact G_pt hH hK1 hHK hθ ht.1 ht.2
  have hFi : Integrable (Fw H K θ)
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) := by
    refine Integrable.mono' (hP0.1.const_mul (Real.exp (2*θ*T))) hFm.aestronglyMeasurable ?_
    filter_upwards [hFb] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2
  have hGi : Integrable (Gw H K θ)
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) := by
    refine Integrable.mono' (hP1.1.const_mul (θ ^ (-(1/2:ℝ)))) hGm.aestronglyMeasurable ?_
    filter_upwards [hGb] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2
  refine ⟨hFi, hGi, ?_, ?_, ?_, ?_⟩
  · exact integral_nonneg_of_ae (hFb.mono fun t ht => ht.1)
  · calc ∫ t, Fw H K θ t
          ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T)))
        ≤ ∫ t, Real.exp (2*θ*T) * phi H K 0 t
          ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) :=
          integral_mono_ae hFi (hP0.1.const_mul _) (hFb.mono fun t ht => ht.2)
      _ = Real.exp (2*θ*T) * ∫ t, phi H K 0 t
          ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) :=
          integral_const_mul _ _
      _ ≤ Real.exp (2*θ*T) * (Cc H K 0 * T ^ (2*H*K-0)) :=
          mul_le_mul_of_nonneg_left hP0.2 (Real.exp_pos _).le
  · exact integral_nonneg_of_ae (hGb.mono fun t ht => ht.1)
  · calc ∫ t, Gw H K θ t
          ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T)))
        ≤ ∫ t, θ ^ (-(1/2:ℝ)) * phi H K (1/2) t
          ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) :=
          integral_mono_ae hGi (hP1.1.const_mul _) (hGb.mono fun t ht => ht.2)
      _ = θ ^ (-(1/2:ℝ)) * ∫ t, phi H K (1/2) t
          ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))) :=
          integral_const_mul _ _
      _ ≤ θ ^ (-(1/2:ℝ)) * (Cc H K (1/2) * T ^ (2*H*K-1/2)) :=
          mul_le_mul_of_nonneg_left hP1.2 (Real.rpow_pos_of_pos hθ _).le

end OMA.Sol233462

open OMA.S_mo_233462 OMA.Sol233462 in
theorem OMA.solution : type_of% @OMA.S_mo_233462.main := by
  intro H K θ σ C hH hH1 hK hK1 hHK hθ
  refine ⟨fun T hT => ?_, 0, ?_⟩
  · obtain ⟨hFi, hGi, -⟩ := FG hH hK1 hHK hθ hT
    rw [IntegrableOn, meas_eq, integrand_eq]
    exact hFi.mul_prod hGi
  · have key : ∀ T : ℝ, 0 < T → integralValue H K θ σ C T =
        σ^4*C^2/(4*T^(4*H*K)*Real.exp (2*θ*T)) *
          ((∫ t, Fw H K θ t
            ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T)))) *
          (∫ t, Gw H K θ t
            ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T))))) := by
      intro T hT
      unfold integralValue
      rw [meas_eq, integrand_eq, integral_prod_mul (Fw H K θ) (Gw H K θ)]
    have hlim : Tendsto (fun T : ℝ => (σ^4*C^2/4 * Cc H K 0 * (θ ^ (-(1/2:ℝ)) * Cc H K (1/2))) *
        T ^ (-(1/2:ℝ))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul
        (σ^4*C^2/4 * Cc H K 0 * (θ ^ (-(1/2:ℝ)) * Cc H K (1/2)))
      rwa [mul_zero] at this
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with T hT
      obtain ⟨-, -, hF0, -, hG0, -⟩ := FG hH hK1 hHK hθ hT
      rw [key T hT]
      have hE := Real.exp_pos (2*θ*T)
      have hP := Real.rpow_pos_of_pos hT (4*H*K)
      exact mul_nonneg (div_nonneg (by positivity) (mul_pos (mul_pos (by norm_num) hP) hE).le)
        (mul_nonneg hF0 hG0)
    · filter_upwards [eventually_gt_atTop 0] with T hT
      obtain ⟨-, -, hF0, hF, hG0, hG⟩ := FG hH hK1 hHK hθ hT
      rw [key T hT]
      have hE := Real.exp_pos (2*θ*T)
      have hP := Real.rpow_pos_of_pos hT (4*H*K)
      have hnn : 0 ≤ σ^4*C^2/(4*T^(4*H*K)*Real.exp (2*θ*T)) :=
        div_nonneg (by positivity) (mul_pos (mul_pos (by norm_num) hP) hE).le
      have e : T ^ (2*H*K-0) * T ^ (2*H*K-1/2) = T ^ (4*H*K) * T ^ (-(1/2:ℝ)) := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]
        congr 1
        ring
      calc σ^4*C^2/(4*T^(4*H*K)*Real.exp (2*θ*T)) *
            ((∫ t, Fw H K θ t
              ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T)))) *
            (∫ t, Gw H K θ t
              ∂((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict (Ioc (0:ℝ) T)))))
          ≤ σ^4*C^2/(4*T^(4*H*K)*Real.exp (2*θ*T)) *
            ((Real.exp (2*θ*T) * (Cc H K 0 * T ^ (2*H*K-0))) *
              (θ ^ (-(1/2:ℝ)) * (Cc H K (1/2) * T ^ (2*H*K-1/2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hF hG hG0 (le_trans hF0 hF)) hnn
        _ = (σ^4*C^2/4 * Cc H K 0 * (θ ^ (-(1/2:ℝ)) * Cc H K (1/2))) *
              (T ^ (2*H*K-0) * T ^ (2*H*K-1/2)) * (Real.exp (2*θ*T) / Real.exp (2*θ*T)) /
              T ^ (4*H*K) := by ring
        _ = (σ^4*C^2/4 * Cc H K 0 * (θ ^ (-(1/2:ℝ)) * Cc H K (1/2))) *
              (T ^ (4*H*K) * T ^ (-(1/2:ℝ))) * (Real.exp (2*θ*T) / Real.exp (2*θ*T)) /
              T ^ (4*H*K) := by rw [e]
        _ = (σ^4*C^2/4 * Cc H K 0 * (θ ^ (-(1/2:ℝ)) * Cc H K (1/2))) * T ^ (-(1/2:ℝ)) *
              (T ^ (4*H*K) / T ^ (4*H*K)) * (Real.exp (2*θ*T) / Real.exp (2*θ*T)) := by ring
        _ = (σ^4*C^2/4 * Cc H K 0 * (θ ^ (-(1/2:ℝ)) * Cc H K (1/2))) * T ^ (-(1/2:ℝ)) := by
            simp only [div_self hP.ne', div_self hE.ne', mul_one]
