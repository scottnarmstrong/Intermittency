module

public import MatrixChaos.Spectra.Variational.Geometry
public import MatrixChaos.Frozen.Defs.traceSpectrum
import MatrixChaos.Spectra.Variational.Dual
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-! # The trace value function (`12-spectra.tex:189–191`)

The rate sublevels are compact and convex. Minimizing over each level fiber
gives the concave upper semicontinuous dimension function used in the duality.
-/

public section

open Set Metric Matrix Filter Topology

namespace MatrixChaos.Spectra

variable {d : ℕ} {hd : 2 ≤ d} {v : ℝ} {hv : 0 < v}

private theorem convexOn_qrRate (hd : 2 ≤ d) (hv : 0 < v) :
    ConvexOn ℝ univ (qrRate d hd v hv) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [qrRate, dotProduct, ← mul_div_assoc, smul_eq_mul, ← add_div]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (spectraK_pos hd hv).le)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  let X := x i - qrDrift d hd v i
  let Y := y i - qrDrift d hd v i
  have heq : a * x i + b * y i - qrDrift d hd v i = a * X + b * Y := by
    dsimp [X, Y]
    linear_combination (qrDrift d hd v i) * hab
  rw [heq]
  change (a * X + b * Y) * (a * X + b * Y) ≤ a * (X * X) + b * (Y * Y)
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X - Y)),
    congrArg (fun c : ℝ => c * (a * X ^ 2 + b * Y ^ 2)) hab]

private theorem isCompact_qrRate_sublevel (hd : 2 ≤ d) (hv : 0 < v) (c : ℝ) :
    IsCompact {z | qrRate d hd v hv z ≤ c} := by
  let ℓ := qrDrift d hd v
  let k := spectraK d hd v
  have hk : 0 < 2 * k := mul_pos (by norm_num) (spectraK_pos hd hv)
  by_cases hc : 0 ≤ c
  · let U := EuclideanSpace ℝ (Fin d)
    have heq : {z | qrRate d hd v hv z ≤ c} =
        WithLp.ofLp '' closedBall (WithLp.toLp 2 ℓ : U) (Real.sqrt (2 * k * c)) := by
      ext z
      constructor
      · intro hz
        refine ⟨WithLp.toLp 2 z, ?_, rfl⟩
        change qrRate d hd v hv z ≤ c at hz
        rw [qrRate_eq_norm_sq, div_le_iff₀ hk] at hz
        rw [mem_closedBall, dist_eq_norm]
        have hn : (WithLp.toLp 2 z : U) - WithLp.toLp 2 ℓ = WithLp.toLp 2 (z - ℓ) := rfl
        rw [hn, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by simpa only [mul_comm c (2 * k)] using hz)
      · rintro ⟨w, hw, rfl⟩
        rw [mem_closedBall, dist_eq_norm] at hw
        change qrRate d hd v hv (WithLp.ofLp w) ≤ c
        rw [qrRate_eq_norm_sq, div_le_iff₀ hk]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hw 2
        rw [Real.sq_sqrt (mul_nonneg hk.le hc)] at hsq
        have hn : w - WithLp.toLp 2 ℓ = WithLp.toLp 2 (w.ofLp - ℓ) := by
          ext i
          rfl
        rw [← hn]
        simpa only [mul_comm c (2 * k)] using hsq
    rw [heq]
    exact (isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  · have heq : {z | qrRate d hd v hv z ≤ c} = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro z hz
      have hnon : 0 ≤ qrRate d hd v hv z := by
        rw [qrRate_eq_norm_sq]
        exact div_nonneg (sq_nonneg _) hk.le
      exact hc (hnon.trans hz)
    rw [heq]
    exact isCompact_empty

private theorem trace_rateSet_convex (hd : 2 ≤ d) (hv : 0 < v) :
    Convex ℝ {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} := by
  have hc := (convexOn_qrRate hd hv).convex_le (d : ℝ)
  simp only [mem_univ, true_and] at hc
  exact (convex_qrCone d).inter hc

private theorem trace_rateSet_compact (hd : 2 ≤ d) (hv : 0 < v) :
    IsCompact {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} :=
  (isCompact_qrRate_sublevel hd hv d).inter_left (isClosed_qrCone d)

variable [NeZero d]

theorem exists_traceLevel_interval (hd : 2 ≤ d) (hv : 0 < v) :
    ∃ a b : ℝ, a ≤ b ∧
      qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b := by
  let S := qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d}
  have hS : IsCompact S := (trace_rateSet_compact hd hv).image (continuous_qrLevel v)
  have hz : qrDrift d hd v ∈ {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} :=
    ⟨qrDrift_mem_qrCone hd hv, qrRate_qrDrift hd hv ▸ Nat.cast_nonneg d⟩
  have hne : S.Nonempty := ⟨_, qrDrift d hd v, hz, rfl⟩
  have hcv : Convex ℝ S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, trace_rateSet_convex hd hv hx hy ha hb hab, ?_⟩
    exact qrLevel_combination v x y hab
  obtain ⟨a, ha⟩ := hS.exists_isLeast hne
  obtain ⟨b, hb⟩ := hS.exists_isGreatest hne
  exact ⟨a, b, ha.2 hb.1, Subset.antisymm (fun _ hx => ⟨ha.2 hx, hb.2 hx⟩)
    (hcv.ordConnected.out ha.1 hb.1)⟩

theorem exists_traceLevel_rate_minimizer (hd : 2 ≤ d) (hv : 0 < v) {α : ℝ}
    (hα : α ∈ qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d}) :
    ∃ z, z ∈ qrCone d ∧ qrLevel d v z = α ∧ qrRate d hd v hv z ≤ d ∧
      ∀ y ∈ qrCone d, qrLevel d v y = α → qrRate d hd v hv z ≤ qrRate d hd v hv y := by
  let S := {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} ∩ (qrLevel d v ⁻¹' {α})
  have hS : IsCompact S := (trace_rateSet_compact hd hv).inter_right
    (isClosed_singleton.preimage (continuous_qrLevel v))
  obtain ⟨x, hx, hxa⟩ := hα
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn ⟨x, hx, hxa⟩ (continuous_qrRate hd hv).continuousOn
  refine ⟨z, hz.1.1, hz.2, hz.1.2, fun y hy hya => ?_⟩
  by_cases hy' : qrRate d hd v hv y ≤ d
  · exact hmin ⟨⟨hy, hy'⟩, hya⟩
  · exact hz.1.2.trans (le_of_not_ge hy')

/-- Real value of the attained fiber minimum on the trace level interval. -/
private noncomputable def traceLevelValue (hd : 2 ≤ d) (hv : 0 < v) (α : ℝ) : ℝ :=
  (d : ℝ) - (⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
    (qrRate d hd v hv z : EReal)).toReal

theorem iInf_qrRate_eq_of_minimizer {α : ℝ} {z : Fin d → ℝ}
    (hz : z ∈ qrCone d) (hzα : qrLevel d v z = α)
    (hmin : ∀ y ∈ qrCone d, qrLevel d v y = α → qrRate d hd v hv z ≤ qrRate d hd v hv y) :
    (⨅ (y : Fin d → ℝ) (_ : y ∈ qrCone d ∧ qrLevel d v y = α),
        (qrRate d hd v hv y : EReal)) = qrRate d hd v hv z :=
  le_antisymm (iInf_le_of_le z (iInf_le _ ⟨hz, hzα⟩))
    (le_iInf fun y => le_iInf fun hy => EReal.coe_le_coe_iff.2 (hmin y hy.1 hy.2))

private theorem traceLevelValue_eq {α : ℝ} {z : Fin d → ℝ}
    (hz : z ∈ qrCone d) (hzα : qrLevel d v z = α)
    (hmin : ∀ y ∈ qrCone d, qrLevel d v y = α → qrRate d hd v hv z ≤ qrRate d hd v hv y) :
    traceLevelValue hd hv α = d - qrRate d hd v hv z := by
  rw [traceLevelValue, iInf_qrRate_eq_of_minimizer hz hzα hmin, EReal.toReal_coe]

private theorem le_traceLevelValue {α : ℝ} {z : Fin d → ℝ}
    (hz : z ∈ qrCone d) (hzα : qrLevel d v z = α) (hzd : qrRate d hd v hv z ≤ d) :
    d - qrRate d hd v hv z ≤ traceLevelValue hd hv α := by
  obtain ⟨y, hy, hya, _, hmin⟩ := exists_traceLevel_rate_minimizer hd hv ⟨z, ⟨hz, hzd⟩, hzα⟩
  rw [traceLevelValue_eq hy hya hmin]
  exact sub_le_sub_left (hmin z hz hzα) _

private theorem concaveOn_traceLevelValue (hd : 2 ≤ d) (hv : 0 < v) {a b : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b) :
    ConcaveOn ℝ (Icc a b) (traceLevelValue hd hv) := by
  refine ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩
  obtain ⟨z, hz, hzx, hzd, hminz⟩ := exists_traceLevel_rate_minimizer hd hv (hI ▸ hx)
  obtain ⟨w, hw, hwy, hwd, hminw⟩ := exists_traceLevel_rate_minimizer hd hv (hI ▸ hy)
  have hzw := trace_rateSet_convex hd hv (show z ∈ _ from ⟨hz, hzd⟩)
    (show w ∈ _ from ⟨hw, hwd⟩) hs ht hst
  have hA : qrLevel d v (s • z + t • w) = s • x + t • y := by
    rw [qrLevel_combination v z w hst, hzx, hwy]
    rfl
  have hbnd := le_traceLevelValue hzw.1 hA hzw.2
  have hcv := (convexOn_qrRate hd hv).2 (mem_univ z) (mem_univ w) hs ht hst
  rw [traceLevelValue_eq hz hzx hminz, traceLevelValue_eq hw hwy hminw]
  simp only [smul_eq_mul] at hcv hbnd ⊢
  linarith only [hbnd, hcv, congrArg (fun r : ℝ => (d : ℝ) * r) hst]

private theorem upperSemicontinuousOn_traceLevelValue (hd : 2 ≤ d) (hv : 0 < v) {a b : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b) :
    UpperSemicontinuousOn (traceLevelValue hd hv) (Icc a b) := by
  rw [upperSemicontinuousOn_iff_preimage_Ici]
  intro c
  let S := {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} ∩
    {z | qrRate d hd v hv z ≤ d - c}
  let T := qrLevel d v '' S
  have hS : IsCompact S := (trace_rateSet_compact hd hv).inter_right
    (isClosed_le (continuous_qrRate hd hv) continuous_const)
  refine ⟨T, (hS.image (continuous_qrLevel v)).isClosed, ?_⟩
  ext α
  constructor
  · rintro ⟨hα, hval⟩
    obtain ⟨z, hz, hzα, hzd, hmin⟩ := exists_traceLevel_rate_minimizer hd hv (hI ▸ hα)
    change c ≤ traceLevelValue hd hv α at hval
    rw [traceLevelValue_eq hz hzα hmin] at hval
    exact ⟨hα, z, ⟨⟨hz, hzd⟩, le_sub_comm.1 hval⟩, hzα⟩
  · rintro ⟨hα, z, hz, hzα⟩
    refine ⟨hα, ?_⟩
    have h := le_traceLevelValue hz.1.1 hzα hz.1.2
    have h' : qrRate d hd v hv z ≤ d - c := hz.2
    change c ≤ traceLevelValue hd hv α
    linarith only [h, h']

private theorem coe_traceLevelValue_eq (hd : 2 ≤ d) (hv : 0 < v) {α : ℝ}
    (hα : α ∈ qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d}) :
    (traceLevelValue hd hv α : EReal) =
      (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
        (qrRate d hd v hv z : EReal) := by
  obtain ⟨z, hz, hzα, _, hmin⟩ := exists_traceLevel_rate_minimizer hd hv hα
  rw [traceLevelValue_eq hz hzα hmin, iInf_qrRate_eq_of_minimizer hz hzα hmin, EReal.coe_sub]
  rfl

theorem continuousOn_traceLevel_dimension (hd : 2 ≤ d) (hv : 0 < v) {a b : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b) :
    ContinuousOn (fun α => (d : EReal) -
      ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
        (qrRate d hd v hv z : EReal)) (Icc a b) := by
  let f := traceLevelValue hd hv
  suffices hf : ContinuousOn f (Icc a b) by
    refine (continuous_coe_real_ereal.comp_continuousOn hf).congr fun α hα => ?_
    exact (coe_traceLevelValue_eq hd hv (hI ▸ hα)).symm
  by_cases hab : a < b
  · have hconc : ConcaveOn ℝ (Icc a b) f := concaveOn_traceLevelValue hd hv hI
    rw [continuousOn_iff_lower_upperSemicontinuousOn]
    refine ⟨?_, upperSemicontinuousOn_traceLevelValue hd hv hI⟩
    let w : ℝ → ℝ := fun x => (x - a) / (b - a)
    let g : ℝ → ℝ := fun x => (1 - w x) * f a + w x * f b
    have hg : Continuous g := by dsimp [g, w]; fun_prop
    have hga : g a = f a := by simp [g, w]
    have hgb : g b = f b := by simp [g, w, (sub_pos.2 hab).ne']
    have hgf (x : ℝ) (hx : x ∈ Icc a b) : g x ≤ f x := by
      have hw₀ : 0 ≤ w x := div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hab).le
      have hw₁ : w x ≤ 1 := (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hx.2 _)
      have h := hconc.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
        (sub_nonneg.2 hw₁) hw₀ (sub_add_cancel 1 (w x))
      change g x ≤ f ((1 - w x) * a + w x * b) at h
      have hw := div_mul_cancel₀ (x - a) (sub_pos.2 hab).ne'
      change w x * (b - a) = x - a at hw
      rwa [show (1 - w x) * a + w x * b = x by linarith only [hw]] at h
    intro x hx
    by_cases h : x = a ∨ x = b
    · have heq : g x = f x := h.elim (fun h => h ▸ hga) (fun h => h ▸ hgb)
      intro y hy
      have h' : y < g x := heq ▸ hy
      filter_upwards [hg.continuousWithinAt.eventually (lt_mem_nhds h'), self_mem_nhdsWithin]
        with z hz hzs
      exact hz.trans_le (hgf z hzs)
    · have hx' : x ∈ interior (Icc a b) := by
        rw [interior_Icc]
        exact ⟨lt_of_le_of_ne hx.1 (Ne.symm (fun ha => h (Or.inl ha))),
          lt_of_le_of_ne hx.2 (fun hb => h (Or.inr hb))⟩
      exact ((hconc.continuousOn_interior x hx').continuousAt
        (isOpen_interior.mem_nhds hx')).continuousWithinAt.lowerSemicontinuousWithinAt
  · rcases eq_or_lt_of_le (le_of_not_gt hab) with h | h
    · subst b
      simpa only [Icc_self] using
        (continuousOn_singleton f a)
    · rw [Icc_eq_empty (not_le_of_gt h)]
      exact continuousOn_empty f

private theorem traceSpectrum_eq_scalar (hd : 2 ≤ d) (hv : 0 < v) {a b : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b) (q : ℝ) :
    traceSpectrum d hd v hv q =
      ⨅ α : Icc a b, ((q * α.val - traceLevelValue hd hv α : ℝ) : EReal) := by
  apply le_antisymm
  · refine le_iInf fun α => ?_
    obtain ⟨z, hz, hzα, hzd, hmin⟩ :=
      exists_traceLevel_rate_minimizer hd hv (by rw [hI]; exact α.property)
    refine iInf_le_of_le z (iInf_le_of_le ⟨hz, hzd⟩ ?_)
    rw [traceLevelValue_eq hz hzα hmin, hzα]
    exact EReal.coe_le_coe_iff.2 (by ring_nf; rfl)
  · refine le_iInf fun z => le_iInf fun hz => ?_
    have hzα : qrLevel d v z ∈ Icc a b := hI ▸ (mem_image_of_mem _ hz)
    refine iInf_le_of_le ⟨qrLevel d v z, hzα⟩ (EReal.coe_le_coe_iff.2 ?_)
    have h := le_traceLevelValue hz.1 rfl hz.2
    linarith only [h]

theorem traceSpectrum_duality_nonzero (hd : 2 ≤ d) (hv : 0 < v) {a b : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b)
    (α : ℝ) :
    (⨅ (q : ℝ) (_ : q ≠ 0), ((q * α : ℝ) : EReal) - traceSpectrum d hd v hv q) =
      if α ∈ Icc a b then
        (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
          (qrRate d hd v hv z : EReal)
      else ⊥ := by
  classical
  by_cases hα : α ∈ Icc a b
  · rw [ite_eq_left hα, ← coe_traceLevelValue_eq hd hv (hI ▸ hα)]
    simp_rw [traceSpectrum_eq_scalar hd hv hI]
    exact iInf_sub_iInf_concaveOn_Icc
      (concaveOn_traceLevelValue hd hv hI) (upperSemicontinuousOn_traceLevelValue hd hv hI) hα
  · simp_rw [ite_eq_right hα, traceSpectrum_eq_scalar hd hv hI]
    exact iInf_sub_iInf_eq_bot_outside_Icc (upperSemicontinuousOn_traceLevelValue hd hv hI) hα

theorem traceSpectrum_duality (hd : 2 ≤ d) (hv : 0 < v) {a b : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b)
    {α : ℝ} (hα : α ∈ Icc a b) :
    (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
        (qrRate d hd v hv z : EReal) =
      ⨅ q : ℝ, ((q * α : ℝ) : EReal) - traceSpectrum d hd v hv q := by
  have hnz := traceSpectrum_duality_nonzero hd hv hI α
  rw [ite_eq_left hα] at hnz
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hzα, hzd, hmin⟩ := exists_traceLevel_rate_minimizer hd hv (hI ▸ hα)
    rw [iInf_qrRate_eq_of_minimizer hz hzα hmin]
    refine le_iInf fun q => ?_
    have hobj : traceSpectrum d hd v hv q ≤
        ((q * qrLevel d v z - d + qrRate d hd v hv z : ℝ) : EReal) :=
      iInf_le_of_le z (iInf_le _ ⟨hz, hzd⟩)
    refine le_trans ?_ (EReal.sub_le_sub le_rfl hobj)
    rw [hzα, ← EReal.coe_sub, show (d : EReal) = ((d : ℝ) : EReal) by rfl, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.2 (by ring_nf; rfl)
  · rw [← hnz]
    exact le_iInf fun q => le_iInf fun _ => iInf_le _ q

omit [NeZero d] in
private theorem qrRate_toward_drift_lt (hd : 2 ≤ d) (hv : 0 < v) {z : Fin d → ℝ}
    (hz : qrRate d hd v hv z ≤ d) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    qrRate d hd v hv ((1 - t) • z + t • qrDrift d hd v) < d := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [qrRate_toward_drift]
  refine (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans_lt ?_
  have hsq : (1 - t) ^ 2 < 1 := by
    simpa only [one_pow] using
      (sq_lt_sq₀ (sub_nonneg.2 ht') zero_le_one).2 (by linarith only [ht] : 1 - t < 1)
  simpa only [one_mul] using mul_lt_mul_of_pos_right hsq hdp

theorem exists_traceLevel_strict_of_mem_Ioo (hd : 2 ≤ d) (hv : 0 < v) {a b : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc a b)
    {α : ℝ} (hα : α ∈ Ioo a b) :
    ∃ z, z ∈ qrCone d ∧ qrLevel d v z = α ∧ qrRate d hd v hv z < d := by
  let ℓ := qrDrift d hd v
  let c := qrLevel d v ℓ
  have hℓ : ℓ ∈ qrCone d := qrDrift_mem_qrCone hd hv
  have hbetween (x : ℝ) (hx : x ∈ Icc a b) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
      (heq : (1 - t) * x + t * c = α) :
      ∃ z, z ∈ qrCone d ∧ qrLevel d v z = α ∧ qrRate d hd v hv z < d := by
    obtain ⟨w, hw, hwx⟩ := (show x ∈ _ from hI ▸ hx)
    have hsum : 1 - t + t = 1 := sub_add_cancel _ _
    exact ⟨(1 - t) • w + t • ℓ, convex_qrCone d hw.1 hℓ (sub_nonneg.2 ht') ht.le hsum,
      by rw [qrLevel_combination v w ℓ hsum, hwx]; exact heq,
      qrRate_toward_drift_lt hd hv hw.2 ht ht'⟩
  rcases le_total α c with hac | hca
  · let t := (α - a) / (c - a)
    have hp : 0 < c - a := sub_pos.2 (hα.1.trans_le hac)
    have hm : t * (c - a) = α - a := div_mul_cancel₀ _ hp.ne'
    exact hbetween a ⟨le_rfl, (hα.1.trans hα.2).le⟩ (div_pos (sub_pos.2 hα.1) hp)
      ((div_le_iff₀ hp).2 (by linarith only [hac])) (by linarith only [hm])
  · let t := (b - α) / (b - c)
    have hp : 0 < b - c := sub_pos.2 (hca.trans_lt hα.2)
    have hm : t * (b - c) = b - α := div_mul_cancel₀ _ hp.ne'
    exact hbetween b ⟨(hα.1.trans hα.2).le, le_rfl⟩ (div_pos (sub_pos.2 hα.2) hp)
      ((div_le_iff₀ hp).2 (by linarith only [hca])) (by linarith only [hm])

theorem traceSpectrum_eq_iInf_strict (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ) :
    traceSpectrum d hd v hv q =
      ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrRate d hd v hv z < d),
        ((q * qrLevel d v z - d + qrRate d hd v hv z : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun z => le_iInf fun hz => iInf_le_of_le z
    (iInf_le _ ⟨hz.1, hz.2.le⟩)) ?_
  refine le_iInf fun z => le_iInf fun hz => ?_
  let f : ℝ → Fin d → ℝ := fun t => (1 - t) • z + t • qrDrift d hd v
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = z := by simp [f]
  have hc : Continuous (fun t => q * qrLevel d v (f t) - d + qrRate d hd v hv (f t)) :=
    (((continuous_qrLevel v).comp hf).const_mul q |>.sub continuous_const).add
      ((continuous_qrRate hd hv).comp hf)
  have hlim : Tendsto (fun t => ((q * qrLevel d v (f t) - d + qrRate d hd v hv (f t) : ℝ) :
      EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ((q * qrLevel d v z - d + qrRate d hd v hv z : ℝ) : EReal)) := by
    rw [← hf0]
    exact (continuous_coe_real_ereal.comp hc).continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [(nhdsGT_basis 0).mem_of_mem zero_lt_one] with t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ht
  have htc : f t ∈ qrCone d :=
    convex_qrCone d hz.1 (qrDrift_mem_qrCone hd hv) (sub_nonneg.2 ht'.2.le) ht'.1.le
      (sub_add_cancel _ _)
  exact iInf_le_of_le (f t) (iInf_le _ ⟨htc, qrRate_toward_drift_lt hd hv hz.2 ht'.1 ht'.2.le⟩)

end MatrixChaos.Spectra
