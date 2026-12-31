module

public import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Closed.CountableEvent
import SpontaneousStochasticity.Closed.DenseData
import SpontaneousStochasticity.Closed.DyadicTransport
import SpontaneousStochasticity.Closed.Oscillation
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The common closed-cube event

The transported annealed bound gives a common summability event for dense
tests on the countable grid of cubes. Uniform data stability extends the
limits to all continuous loads and positive discounts.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions Filter Homogenization
open Interfaces.Closed Interfaces.Strongrate MeasureTheory Pairing Resolvent Set TopologicalSpace
open scoped ENNReal BigOperators Topology

private theorem closed_geometricMoments_ne_top {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (s : ℕ → S → ℝ≥0∞) (a C β : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hβ : 0 < β)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (h : ∀ n : ℕ, (∫⁻ j, s n j ∂μ) ≤
      ENNReal.ofReal (C * (a * ((1 : ℝ) / 2) ^ n) ^ β) * B) :
    ∑' n, ∫⁻ j, s n j ∂μ ≠ ⊤ := by
  let q := ENNReal.ofReal (((1 : ℝ) / 2) ^ β)
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  let A := ENNReal.ofReal (C * a ^ β) * B
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hh (n : ℕ) : ENNReal.ofReal (C * (a * ((1 : ℝ) / 2) ^ n) ^ β) * B = A * q ^ n := by
    dsimp only [A, q]
    rw [Real.mul_rpow ha.le (by positivity), mul_assoc,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2),
      mul_comm (n : ℝ) β, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2),
      Real.rpow_natCast,
      ← mul_assoc, ENNReal.ofReal_mul (p := C * a ^ β) (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    ac_rfl
  have hb : (∑' n : ℕ, q ^ n) ≠ ⊤ := (tsum_geometric_lt_top.mpr hq).ne
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hb)
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun n => (h n).trans_eq (hh n))

private theorem closedCube_load_eq {d : ℕ} (z : Vec d) (r : ℝ)
    (f : KilledBoundedLoad (openCube z r)) (v : C(closure (openCube z r), ℝ))
    (hf : f.1 =ᵐ[volume.restrict (openCube z r)] pairingClosedMapExtension v) :
    f = closedCubeContinuousLoad z r v :=
  Subtype.ext (Lp.ext (hf.trans (closedCubeContinuousLoad_ae z r v).symm))

/-- The probability-one closed-cube event and the expected dyadic bound.
The hypotheses are the statements l.holder.moments and l.strong.rate. -/
theorem closedCubeStmt_cond (h_holder : holderMomentsStmt) (h_strong : strongRateStmt) :
    closedCubeStmt := by
  intro d cstar hd hcstar κ hκ
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let β := strongRateExponent d κ / (2 * ((d : ℝ) + 1))
  have hβ : 0 < β := div_pos (div_pos hκ.1 (by positivity)) (by positivity)
  obtain ⟨γ₀, hγ₀, hcap, hD⟩ := closedCubeDyadic_cond h_holder h_strong d cstar hd hcstar κ hκ
  refine ⟨γ₀, hγ₀, hcap, ?_⟩
  intro γ hγ hsmall
  let hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hγ, hsmall.trans hcap⟩
  constructor
  · intro P hP
    let μ := P.toMeasure
    let L := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
    have : L.NeBot := closedCube_positiveViscosity_neBot
    have hreg := Model.omegaReg_measure_eq_one P hP
    have hrmeas := Model.omegaReg_measurableSet (d := d) γ
    let F (M : ℤ) := (3 : ℝ) ^ M
    let center (M : ℤ) (n : Fin d → ℤ) : Vec d :=
      fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ)
    have hE (c : ℤ × (Fin d → ℤ)) :
        ∃ E : Set (ShellSequence d), MeasurableSet E ∧ μ E = 1 ∧ E ⊆ OmegaReg d γ ∧
          ∀ (j : OmegaReg d γ), j.1 ∈ E → ∀ (adjoint : Bool) (k : ℕ)
            (p : Fin (k + 1) → Ioi (0 : ℝ) × C(closure (openCube (center c.1 c.2) (F c.1)), ℝ)),
            let j' := if adjoint then killedNegateSample j else j
            ∃ u, Tendsto (fun nu : Ioi (0 : ℝ) =>
              closedCubeContinuousIterate hd hg j' (center c.1 c.2)
                (zpow_pos zero_lt_three c.1) nu p) L (𝓝 u) := by
      let z := center c.1 c.2
      let r := F c.1
      let hr : 0 < r := zpow_pos zero_lt_three c.1
      let Q := openCube z r
      let hQ := killed_openCube_domain z r
      let : CompactSpace (closure Q) :=
        isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
      let : LocallyCompactSpace (closure Q) := isClosed_closure.locallyCompactSpace
      let : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
      obtain ⟨ρ, hρ⟩ := exists_dense_seq (Ioi (0 : ℝ))
      obtain ⟨v, hv⟩ := exists_dense_seq C(closure Q, ℝ)
      let I := Σ k : ℕ, Bool × (Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ)
      let dsc (i : I) (j : Fin (i.1 + 1)) := ρ (i.2.2.1 j)
      let ld (i : I) (j : Fin (i.1 + 1)) := closedCubeContinuousLoad z r (v (i.2.2.2 j))
      let a := (3 : ℝ) ^ (γ * ((c.1 : ℝ) - 1))
      have ha : 0 < a := Real.rpow_pos_of_pos zero_lt_three _
      let t (n : ℕ) := a * ((1 : ℝ) / 2) ^ n
      let V (i : I) (nu : Ioi (0 : ℝ)) (j : ShellSequence d) :=
        killedIteratedResolventRepOnSamples hd hg
          (if i.2.1 then ShellField.negateSequence j else j) z hr nu (dsc i 0) (ld i 0)
          (List.ofFn fun l : Fin i.1 => (dsc i l.succ, ld i l.succ))
      let s (i : I) (n : ℕ) (j : ShellSequence d) :=
        ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
          ⨆ (_ : (mu : ℝ) ∈ Icc (t n / 2) (t n)), ⨆ (_ : (nu : ℝ) ∈ Icc (t n / 2) (t n)),
          ⨆ x : closure Q, ENNReal.ofReal |V i mu j x - V i nu j x|
      have hsm (i : I) (n : ℕ) : Measurable (s i n) :=
        closedCubeOscillation_measurable hd hg z hr (dsc i 0) (ld i 0)
          (List.ofFn fun l : Fin i.1 => (dsc i l.succ, ld i l.succ)) i.2.1 (t n)
      have hsfin (i : I) : ∑' n, ∫⁻ j, s i n j ∂μ ≠ ⊤ := by
        obtain ⟨C, hC, hRate⟩ := hD γ hγ hsmall c.1 i.1 (dsc i 0)
          (fun l : Fin i.1 => dsc i l.succ)
        apply closed_geometricMoments_ne_top μ (s i) a C β ha hC.le hβ
          (eLpNorm (ld i 0).1 ∞ (volume.restrict Q) *
            ∏ l : Fin i.1, eLpNorm (ld i l.succ).1 ∞ (volume.restrict Q))
        · exact ENNReal.mul_ne_top (ld i 0).2.eLpNorm_ne_top
            (ENNReal.prod_ne_top fun l _ => (ld i l.succ).2.eLpNorm_ne_top)
        · intro n
          have ht : 0 < t n := mul_pos ha (by positivity)
          have ht' : t n ≤ a := mul_le_of_le_one_right ha.le
            (pow_le_one₀ (by norm_num) (by norm_num))
          exact (hRate P hP z i.2.1 (ld i 0) (fun l : Fin i.1 => ld i l.succ) (t n) ht ht').2
      obtain ⟨E, hEm, hEp, hEr, hEs⟩ := closedCube_countableSummabilityEvent P hreg s hsm hsfin
      refine ⟨E, hEm, hEp, hEr, ?_⟩
      intro j hj adjoint k p j'
      let U (nu : Ioi (0 : ℝ)) := closedCubeContinuousIterate hd hg j' z hr nu p
      apply closed_tendsto_of_uniformApprox U
      intro ε hε
      obtain ⟨m, n, hApprox⟩ := closedCubeContinuousIterate_approx hd hg j' z hr ρ v hρ hv p ε hε
      let i : I := ⟨k, adjoint, m, n⟩
      let W (nu : Ioi (0 : ℝ)) :=
        closedCubeContinuousIterate hd hg j' z hr nu (fun j => (ρ (m j), v (n j)))
      have hV (nu) (x : closure Q) : V i nu j.1 x = W nu x := by
        classical
        have hj' : j'.1 = (if adjoint then ShellField.negateSequence j.1 else j.1) := by
          cases adjoint <;> rfl
        simp only [V, W, dsc, ld, i, closedCubeContinuousIterate,
          killedIteratedResolventRepOnSamples, killedExtendRegular, ← hj', dite_eq_left j'.2]
      obtain ⟨u, hu⟩ := closed_tendsto_of_scaled_dyadic_oscillation W (fun n => s i n j.1)
        (hEs j.1 hj i) a ha (by
          intro n mu nu hmu hnu
          have ht : a * ((1 : ℝ) / 2) ^ (n + 1) = t n / 2 := by
            dsimp only [t]
            rw [pow_succ]
            ring
          rw [ht] at hmu hnu
          rw [ContinuousMap.edist_eq_iSup]
          refine iSup_le fun x => ?_
          rw [edist_dist, Real.dist_eq, ← hV, ← hV]
          exact le_iSup_of_le mu (le_iSup_of_le nu (le_iSup_of_le hmu
            (le_iSup_of_le hnu (le_iSup (fun x => ENNReal.ofReal |V i mu j.1 x - V i nu j.1 x|) x)))))
      exact ⟨W, u, hApprox, hu⟩
    choose E hEm hEp hEr hElim using hE
    let Ec := OmegaReg d γ ∩ ⋂ c, E c
    have hEcm : MeasurableSet Ec := hrmeas.inter (MeasurableSet.iInter hEm)
    have haer : ∀ᵐ j ∂μ, j ∈ OmegaReg d γ :=
      (ae_iff_measure_eq hrmeas.nullMeasurableSet).mpr (hreg.trans measure_univ.symm)
    have haeE : ∀ᵐ j ∂μ, ∀ c, j ∈ E c :=
      ae_all_iff.mpr fun c => (ae_iff_measure_eq (hEm c).nullMeasurableSet).mpr
        ((hEp c).trans measure_univ.symm)
    have hae : ∀ᵐ j ∂μ, j ∈ Ec := by
      filter_upwards [haer, haeE] with j hj hE'
      exact ⟨hj, mem_iInter.mpr hE'⟩
    refine ⟨Ec, hEcm, ((ae_iff_measure_eq hEcm.nullMeasurableSet).mp hae).trans measure_univ,
      inter_subset_left, ?_⟩
    intro j hj M n k z r Q lam discounts f data hf hgdata adjoint
    obtain ⟨v, hv⟩ := hf
    choose w hw using hgdata
    let p : Fin (k + 1) → Ioi (0 : ℝ) × C(closure Q, ℝ) :=
      Fin.cons (lam, v) fun i => (discounts i, w i)
    have hF := closedCube_load_eq z r f v hv
    have hG (i) := closedCube_load_eq z r (data i) (w i) (hw i)
    have hT := hElim (M, n) j (mem_iInter.mp hj.2 (M, n)) adjoint k p
    let j' := if adjoint then killedNegateSample j else j
    let tail := List.ofFn fun i => (discounts i, data i)
    let U (nu : Ioi (0 : ℝ)) :=
      killedIteratedResolventRep hd hg j' z (zpow_pos zero_lt_three M) nu lam f tail
    have he (nu : Ioi (0 : ℝ)) :
        closedCubeContinuousIterate hd hg j' z (zpow_pos zero_lt_three M) nu p = U nu := by
      have hF' : f = closedCubeContinuousLoad z ((3 : ℝ) ^ M) v := hF
      have hG' (i : Fin k) : data i = closedCubeContinuousLoad z ((3 : ℝ) ^ M) (w i) := hG i
      simp only [U, p, closedCubeContinuousIterate, Fin.cons_zero, Fin.cons_succ, ← hF', ← hG', tail]
    obtain ⟨u, hu⟩ := hT
    have hlim : Tendsto U L (𝓝 u) := hu.congr he
    refine ⟨u, ⟨hlim, ?_⟩, fun v' hv' => tendsto_nhds_unique hv'.1 hlim⟩
    intro x hx
    have heval (nu : Ioi (0 : ℝ)) : U nu x = 0 :=
      (killedIteratedResolventRep_spec hd hg j' z (zpow_pos zero_lt_three M) nu lam f tail).1 x hx
    exact tendsto_nhds_unique ((continuous_eval_const x).tendsto u |>.comp hlim)
      (tendsto_const_nhds.congr (fun nu => (heval nu).symm))
  · intro M k lam l
    obtain ⟨C, hC, hrate⟩ := hD γ hγ hsmall M k lam l
    refine ⟨C, hC, ?_⟩
    intro P hP n z r Q adjoint f g _ _ a ha ha₁ R O
    obtain ⟨hm, h⟩ := hrate P hP z adjoint f g a ha ha₁
    exact ⟨hm.aemeasurable, by simpa only [← mul_assoc] using h⟩

end SpontaneousStochasticity.Closed
