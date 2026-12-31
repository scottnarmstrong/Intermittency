module

public import MatrixChaos.Spectra.Variational.Direction
public import MatrixChaos.Frozen.Defs.traceSpectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! # The trace minimizer on the ordered cone (`12-spectra.tex:187`)

Completing the square identifies the minimizer with a Hilbert projection.
The variational inequalities give its continuity under changes of order.
-/

public section

open Set Matrix
open scoped InnerProductSpace

namespace MatrixChaos.Spectra

variable {d : ℕ} [NeZero d] {v : ℝ}

private theorem projection_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u u' p p' : E}
    (h : ⟪u - p, p' - p⟫_ℝ ≤ 0) (h' : ⟪u' - p', p - p'⟫_ℝ ≤ 0) :
    ‖p - p'‖ ≤ ‖u - u'‖ := by
  have heq : ⟪u - u', p - p'⟫_ℝ - ‖p - p'‖ ^ 2 =
      ⟪u - p, p - p'⟫_ℝ - ⟪u' - p', p - p'⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left]
    ring
  have hn : 0 ≤ ⟪u - p, p - p'⟫_ℝ := by
    rw [show p - p' = -(p' - p) by abel, inner_neg_right]
    exact neg_nonneg.2 h
  have hsq := real_inner_le_norm (u - u') (p - p')
  by_contra! hlt
  have hn' : 0 < ‖p - p'‖ := (norm_nonneg _).trans_lt hlt
  have hmul := mul_lt_mul_of_pos_right hlt hn'
  nlinarith only [heq, hn, h', hsq, hmul]

private theorem trace_complete_square (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ)
    (z : Fin d → ℝ) (hz : z ∈ sumZero d) :
    let k := spectraK d hd v
    let ℓ := qrDrift d hd v
    let θ := thetaE d
    let u := tiltPoint d hd v (q • θ) (smul_thetaE_mem_sumZero q)
    q * qrLevel d v z + qrRate d hd v hv z =
      ‖(WithLp.toLp 2 (u - z) : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (2 * k) +
        q * qrLevel d v ℓ - k * q ^ 2 * (θ ⬝ᵥ θ) / 2 := by
  intro k ℓ θ u
  have hℓ : ℓ ∈ sumZero d := (qrDrift_mem_qrCone hd hv).2
  have hk : 0 < k := spectraK_pos hd hv
  have hnorm :
      ‖(WithLp.toLp 2 (u - z) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      (z - ℓ) ⬝ᵥ (z - ℓ) - 2 * (k * q) * (2 * z 0 - 2 * ℓ 0) +
        (k * q) ^ 2 * (θ ⬝ᵥ θ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hu : u - z = (k * q) • θ - (z - ℓ) := by
      change ℓ + k • (q • θ) - z = _
      rw [smul_smul]
      abel
    have hdots : ((u - z) ⬝ᵥ (u - z)) =
        ∑ i, (WithLp.toLp 2 (u - z) : EuclideanSpace ℝ (Fin d)) i ^ 2 := by
      simp only [dotProduct, pow_two]
    have hθz : θ ⬝ᵥ z = 2 * z 0 := thetaE_dotProduct_of_sumZero z hz
    have hθℓ : θ ⬝ᵥ ℓ = 2 * ℓ 0 := thetaE_dotProduct_of_sumZero ℓ hℓ
    rw [← hdots, hu]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_comm z θ, dotProduct_comm ℓ θ, hθz, hθℓ, smul_eq_mul]
    ring
  rw [hnorm]
  change q * (d + spectraB d v - 2 * z 0) + (z - ℓ) ⬝ᵥ (z - ℓ) / (2 * k) =
    _ / (2 * k) + q * (d + spectraB d v - 2 * ℓ 0) - k * q ^ 2 * (θ ⬝ᵥ θ) / 2
  field_simp [hk.ne']
  ring

private theorem trace_minimizer_iff_projection (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ)
    {z : Fin d → ℝ} (hz : z ∈ qrCone d) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := WithLp.ofLp ⁻¹' qrCone d
    let u := (WithLp.toLp 2 (tiltPoint d hd v (q • thetaE d) (smul_thetaE_mem_sumZero q)) :
      EuclideanSpace ℝ (Fin d))
    (∀ y ∈ qrCone d, q * qrLevel d v z + qrRate d hd v hv z ≤
      q * qrLevel d v y + qrRate d hd v hv y) ↔
      ‖u - WithLp.toLp 2 z‖ = ⨅ w : C, ‖u - w‖ := by
  intro C u
  have hnorm {y : Fin d → ℝ} (hy : y ∈ qrCone d) :
      q * qrLevel d v z + qrRate d hd v hv z ≤ q * qrLevel d v y + qrRate d hd v hv y ↔
        ‖u - WithLp.toLp 2 z‖ ≤ ‖u - WithLp.toLp 2 y‖ := by
    rw [trace_complete_square hd hv q z hz.2, trace_complete_square hd hv q y hy.2]
    rw [sub_le_sub_iff_right, add_le_add_iff_right,
      div_le_div_iff_of_pos_right (mul_pos (by norm_num) (spectraK_pos hd hv))]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)
  have : Nonempty C := ⟨⟨WithLp.toLp 2 z, hz⟩⟩
  have hge (w : C) : (⨅ w : C, ‖u - w‖) ≤ ‖u - w‖ :=
    ciInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact norm_nonneg _⟩ w
  constructor
  · intro hm
    exact le_antisymm (le_ciInf fun w => (hnorm w.2).1 (hm _ w.2)) (hge ⟨_, hz⟩)
  · intro h y hy
    exact (hnorm hy).2 (h ▸ hge ⟨WithLp.toLp 2 y, hy⟩)

private theorem trace_projection_convex (d : ℕ) :
    Convex ℝ (WithLp.ofLp ⁻¹' qrCone d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx y hy a b ha hb hab
  exact convex_qrCone d hx hy ha hb hab

private theorem existsUnique_trace_minimizer (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ) :
    ∃! z : Fin d → ℝ, z ∈ qrCone d ∧
      ∀ y ∈ qrCone d, q * qrLevel d v z + qrRate d hd v hv z ≤
        q * qrLevel d v y + qrRate d hd v hv y := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := WithLp.ofLp ⁻¹' qrCone d
  let u := (WithLp.toLp 2 (tiltPoint d hd v (q • thetaE d) (smul_thetaE_mem_sumZero q)) :
    EuclideanSpace ℝ (Fin d))
  have hne : C.Nonempty := ⟨WithLp.toLp 2 (qrDrift d hd v), qrDrift_mem_qrCone hd hv⟩
  have hc : IsClosed C := (isClosed_qrCone d).preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have hcv : Convex ℝ C := trace_projection_convex d
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv u
  refine ⟨WithLp.ofLp p, ⟨hp, (trace_minimizer_iff_projection hd hv q hp).2 hmin⟩, ?_⟩
  intro y hy
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  have hw : w ∈ C := hy.1
  have hmin' := (trace_minimizer_iff_projection hd hv q hy.1).1 hy.2
  have hl := (norm_eq_iInf_iff_real_inner_le_zero hcv hp).1 hmin w hw
  have hr := (norm_eq_iInf_iff_real_inner_le_zero hcv hw).1 hmin' p hp
  have hdist : ‖p - w‖ ≤ ‖u - u‖ := projection_norm_sub_le hl hr
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hdist
  exact (congrArg WithLp.ofLp hdist).symm

/-- The unique minimizer of the trace objective on the ordered cone. -/
noncomputable def traceMinimizer (d : ℕ) [NeZero d] (hd : 2 ≤ d) (v : ℝ)
    (hv : 0 < v) (q : ℝ) : Fin d → ℝ :=
  (existsUnique_trace_minimizer hd hv q).exists.choose

theorem traceMinimizer_spec (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ) :
    let z := traceMinimizer d hd v hv q
    z ∈ qrCone d ∧ ∀ y ∈ qrCone d, q * qrLevel d v z + qrRate d hd v hv z ≤
      q * qrLevel d v y + qrRate d hd v hv y :=
  (existsUnique_trace_minimizer hd hv q).exists.choose_spec

theorem continuous_traceMinimizer (hd : 2 ≤ d) (hv : 0 < v) :
    Continuous (traceMinimizer d hd v hv) := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := WithLp.ofLp ⁻¹' qrCone d
  let u : ℝ → E := fun q =>
    WithLp.toLp 2 (tiltPoint d hd v (q • thetaE d) (smul_thetaE_mem_sumZero q))
  let p : ℝ → E := fun q => WithLp.toLp 2 (traceMinimizer d hd v hv q)
  have hC : Convex ℝ C := trace_projection_convex d
  have hu : Continuous u := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    change Continuous (fun q : ℝ => qrDrift d hd v + spectraK d hd v • (q • thetaE d))
    fun_prop
  have hw (q : ℝ) : p q ∈ C := (traceMinimizer_spec hd hv q).1
  have hp (q : ℝ) := (norm_eq_iInf_iff_real_inner_le_zero hC (hw q)).1
    ((trace_minimizer_iff_projection hd hv q (traceMinimizer_spec hd hv q).1).1
      (traceMinimizer_spec hd hv q).2)
  have hdist (q q' : ℝ) : dist (p q) (p q') ≤ dist (u q) (u q') := by
    rw [dist_eq_norm, dist_eq_norm]
    exact projection_norm_sub_le (hp q (p q') (hw q')) (hp q' (p q) (hw q))
  have hpc : Continuous p := by
    rw [Metric.continuous_iff] at hu ⊢
    intro q ε hε
    obtain ⟨δ, hδ, h⟩ := hu q ε hε
    exact ⟨δ, hδ, fun q' hq' => (hdist q' q).trans_lt (h q' hq')⟩
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp hpc

theorem traceMinimizer_of_nonneg (hd : 2 ≤ d) (hv : 0 < v) {q : ℝ} (hq : 0 ≤ q) :
    traceMinimizer d hd v hv q = tiltPoint d hd v (q • thetaE d) (smul_thetaE_mem_sumZero q) := by
  let z := tiltPoint d hd v (q • thetaE d) (smul_thetaE_mem_sumZero q)
  have hz : z ∈ qrCone d := tiltPoint_thetaE_mem_qrCone hd hv hq
  have hmin (y : Fin d → ℝ) (hy : y ∈ qrCone d) :
      q * qrLevel d v z + qrRate d hd v hv z ≤ q * qrLevel d v y + qrRate d hd v hv y := by
    rw [trace_complete_square hd hv q z hz.2, trace_complete_square hd hv q y hy.2]
    dsimp only
    rw [show tiltPoint d hd v (q • thetaE d) (smul_thetaE_mem_sumZero q) - z = 0 from sub_self z]
    simp only [WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero, zero_div]
    gcongr
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (spectraK_pos hd hv).le)
  exact (existsUnique_trace_minimizer hd hv q).unique (traceMinimizer_spec hd hv q) ⟨hz, hmin⟩

theorem traceMinimizer_rate_of_nonneg (hd : 2 ≤ d) (hv : 0 < v) {q : ℝ} (hq : 0 ≤ q) :
    qrRate d hd v hv (traceMinimizer d hd v hv q) = v / 2 * q ^ 2 := by
  rw [traceMinimizer_of_nonneg hd hv hq, tiltPoint_thetaE_rate]

theorem traceMinimizer_rate_monotone (hd : 2 ≤ d) (hv : 0 < v) :
    MonotoneOn (fun q => qrRate d hd v hv (traceMinimizer d hd v hv q)) (Ici 0) ∧
    AntitoneOn (fun q => qrRate d hd v hv (traceMinimizer d hd v hv q)) (Iic 0) := by
  have opt (q r : ℝ) :=
    (traceMinimizer_spec hd hv q).2 _ (traceMinimizer_spec hd hv r).1
  have hA {q r : ℝ} (h : q < r) :
      qrLevel d v (traceMinimizer d hd v hv r) ≤ qrLevel d v (traceMinimizer d hd v hv q) := by
    apply le_of_sub_nonpos
    apply nonpos_of_mul_nonpos_left _ (sub_pos.2 h)
    linarith only [opt q r, opt r q]
  constructor
  · intro q hq r _ h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    have hm := mul_le_mul_of_nonneg_left (hA h) hq
    linarith only [hm, opt q r]
  · intro q _ r hr h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    have hm := mul_le_mul_of_nonpos_left (hA h) hr
    linarith only [hm, opt r q]

end MatrixChaos.Spectra
