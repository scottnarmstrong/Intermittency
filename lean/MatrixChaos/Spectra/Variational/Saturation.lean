module

public import MatrixChaos.Spectra.Variational.Minimizer
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Convex.Topology

/-! # The trace saturation orders (`12-spectra.tex:187`)

On each side of zero the cost is monotone. The negative sublevel either
extends to all negative orders or has a finite first saturation order.
-/

public section

open Set Filter Topology

namespace MatrixChaos.Spectra

variable {d : ℕ} [NeZero d] {v : ℝ}

theorem traceMinimizer_rate_le_iff_of_nonneg (hd : 2 ≤ d) (hv : 0 < v) {q : ℝ}
    (hq : 0 ≤ q) :
    qrRate d hd v hv (traceMinimizer d hd v hv q) ≤ d ↔ q ≤ Real.sqrt (2 * d / v) := by
  obtain ⟨hc, hsq⟩ := criticalOrder_pos_and_sq hd hv
  rw [traceMinimizer_rate_of_nonneg hd hv hq]
  conv_lhs => rw [← hsq]
  exact (mul_le_mul_iff_right₀ (half_pos hv)).trans (sq_le_sq₀ hq hc.le)

omit [NeZero d] in
theorem criticalOrder_lt_momentThreshold (hv : 0 < v) (hv' : v < 2 * d) :
    Real.sqrt (2 * d / v) < 2 * d / v := by
  have hx : 1 < 2 * (d : ℝ) / v := by rwa [lt_div_iff₀ hv, one_mul]
  have hsq := Real.sq_sqrt (zero_lt_one.trans hx).le
  have hs : 1 < Real.sqrt (2 * d / v) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    exact hx
  nlinarith only [hsq, mul_pos (sub_pos.2 hs) (zero_lt_one.trans hs)]

theorem continuous_traceMinimizer_rate (hd : 2 ≤ d) (hv : 0 < v) :
    Continuous (fun q => qrRate d hd v hv (traceMinimizer d hd v hv q)) :=
  (continuous_qrRate hd hv).comp (continuous_traceMinimizer hd hv)

/-- The good negative orders fill the whole half-line or a closed interval with endpoint cost d. -/
theorem traceMinimizer_negative_saturation (hd : 2 ≤ d) (hv : 0 < v) :
    let I := fun q => qrRate d hd v hv (traceMinimizer d hd v hv q)
    (∀ q ≤ 0, I q ≤ d) ∨
      ∃ q₀ : ℝ, q₀ < 0 ∧ I q₀ = d ∧ {q | q ≤ 0 ∧ I q ≤ d} = Icc q₀ 0 := by
  intro I
  by_cases hall : ∀ q ≤ 0, I q ≤ d
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨r, hr, hrd⟩ := hall
    right
    have hc : Continuous I := continuous_traceMinimizer_rate hd hv
    have hanti : AntitoneOn I (Iic 0) := (traceMinimizer_rate_monotone hd hv).2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have h0 : I 0 = 0 := by
      change qrRate d hd v hv (traceMinimizer d hd v hv 0) = 0
      rw [traceMinimizer_rate_of_nonneg hd hv le_rfl]
      ring
    let S := {q | q ≤ 0 ∧ I q ≤ d}
    have hS : IsClosed S := isClosed_Iic.inter (isClosed_le hc continuous_const)
    have hzero : I 0 < d := by rw [h0]; exact hdpos
    have hne : S.Nonempty := ⟨0, le_rfl, hzero.le⟩
    have hb : BddBelow S := by
      refine ⟨r, fun q hq => ?_⟩
      by_contra! h
      exact hrd.not_ge ((hanti hq.1 hr h.le).trans hq.2)
    let q₀ := sInf S
    have hq₀ : q₀ ∈ S := hS.csInf_mem hne hb
    have hI : S = Icc q₀ 0 := by
      ext q
      exact ⟨fun hq => ⟨csInf_le hb hq, hq.1⟩,
        fun hq => ⟨hq.2, (hanti hq₀.1 hq.2 hq.1).trans hq₀.2⟩⟩
    have hleft (x : ℝ) (hx : I x < d) :
        ∃ y < x, I y < d := by
      have hh : ∀ᶠ y in 𝓝[<] x, I y < d :=
        (hc.continuousWithinAt.eventually (gt_mem_nhds hx))
      have hh' : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
      exact (hh'.and hh).exists
    obtain ⟨y, hy, hyd⟩ := hleft 0 hzero
    have hlt : q₀ < 0 := (csInf_le hb (show y ∈ S from ⟨hy.le, hyd.le⟩)).trans_lt hy
    refine ⟨q₀, hlt, le_antisymm hq₀.2 ?_, hI⟩
    by_contra! h
    obtain ⟨z, hz, hzd⟩ := hleft q₀ h
    exact hz.not_ge (csInf_le hb (show z ∈ S from ⟨(hz.trans hlt).le, hzd.le⟩))

theorem traceSpectrum_le_objective (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ)
    {z : Fin d → ℝ} (hz : z ∈ qrCone d) (hzd : qrRate d hd v hv z ≤ d) :
    traceSpectrum d hd v hv q ≤ ((q * qrLevel d v z - d + qrRate d hd v hv z : ℝ) : EReal) :=
  iInf_le_of_le z (iInf_le _ ⟨hz, hzd⟩)

theorem traceSpectrum_eq_at_traceMinimizer (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ)
    (hq : qrRate d hd v hv (traceMinimizer d hd v hv q) ≤ d) :
    let z := traceMinimizer d hd v hv q
    traceSpectrum d hd v hv q = ((q * qrLevel d v z - d + qrRate d hd v hv z : ℝ) : EReal) := by
  intro z
  have hs := traceMinimizer_spec hd hv q
  refine le_antisymm (traceSpectrum_le_objective hd hv q hs.1 hq) ?_
  refine le_iInf fun y => le_iInf fun hy => EReal.coe_le_coe_iff.2 ?_
  linarith only [hs.2 y hy.1]

theorem traceK_eq_at_traceMinimizer (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ) :
    let z := traceMinimizer d hd v hv q
    traceK d hd v hv q = q * (2 * z 0 - spectraB d v) - qrRate d hd v hv z := by
  intro z
  have hs := traceMinimizer_spec hd hv q
  let f := fun y : Fin d → ℝ => q * (2 * y 0 - spectraB d v) - qrRate d hd v hv y
  have hub : ∀ y ∈ qrCone d, f y ≤ f z := by
    intro y hy
    have h := hs.2 y hy
    change q * qrLevel d v z + qrRate d hd v hv z ≤
      q * qrLevel d v y + qrRate d hd v hv y at h
    unfold qrLevel at h
    dsimp [f]
    linarith only [h]
  change sSup (f '' qrCone d) = f z
  have hz : f z ∈ f '' qrCone d := ⟨z, hs.1, rfl⟩
  have hupper : f z ∈ upperBounds (f '' qrCone d) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hub y hy
  exact le_antisymm (csSup_le ⟨_, hz⟩ hupper) (le_csSup ⟨_, hupper⟩ hz)

/-- At any admissible order the trace exponent equals the moment expression. -/
theorem traceSpectrum_eq_moment_at_admissible (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ)
    (hq : qrRate d hd v hv (traceMinimizer d hd v hv q) ≤ d) :
    traceSpectrum d hd v hv q = (((d : ℝ) * (q - 1) - traceK d hd v hv q : ℝ) : EReal) := by
  rw [traceSpectrum_eq_at_traceMinimizer hd hv q hq, traceK_eq_at_traceMinimizer hd hv q]
  congr 1
  unfold qrLevel
  ring

end MatrixChaos.Spectra
