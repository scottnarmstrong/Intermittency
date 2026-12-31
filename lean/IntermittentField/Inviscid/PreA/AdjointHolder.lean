module

public import IntermittentField.Inviscid.PreA.Sup
public import IntermittentField.Inviscid.PreA.HolderData
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import IntermittentField.Inviscid.PreB.Holder
import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.Holdercut.Stream
import SpontaneousStochasticity.Trace.Density

/-! # The Hölder estimate for the adjoint solution (Lemma 7.1(iii), last bound) -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open SpontaneousStochasticity SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.CutoffRegularity SpontaneousStochasticity.Newton
open Algsuperdiff.Section5.Support
open scoped ENNReal

namespace IntermittentField

/-- The `C^{0,θ}` estimate of the zero-trace solution of the adjoint problem on the closed unit
cube, in terms of a bound `A` on its sup norm, at the literal depth of SS. -/
theorem ivpre_adj_holder (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (floor C : ℝ) (kFloor : ℕ), 2 ≤ floor ∧ 0 < C ∧ 11 ≤ kFloor ∧
      ∀ C1 : ℝ, floor ≤ C1 → ∀ kC : ℕ, kFloor ≤ kC →
      ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
        ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
          ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
            let hP := ivbridge_shellLaw M hM hc
            ∀ (ν : {v : ℝ // 0 < v}) (θ : ℝ), 0 < θ → θ ≤ 1 - Creg * Real.sqrt γ →
              ∀ᵐ ω ∂M.P.toMeasure, Cutoff.LowerTailGood ω ∧
                let X := literalCutoffDepth hP ν C1 θ kC 0 0 ω
                ∀ (g : Vec d → ℝ), MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) →
                lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
                ∀ v : H10Function (cube (0 : Vec d) 0),
                IsDivFormWeakSolutionOn (adjointCoeffField (coeffField ν.1 0 ω).toFun)
                  (cube (0 : Vec d) 0) v.toH1Function (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) →
                ∀ A : ℝ, 0 ≤ A → (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), |v.toH1Function.toFun x| ≤ A) →
                ∃ w : Vec d → ℝ, ContinuousOn w (closure (cube (0 : Vec d) 0)) ∧
                  w =ᵐ[volume.restrict (cube (0 : Vec d) 0)] v.toH1Function.toFun ∧
                  (∀ x ∈ frontier (cube (0 : Vec d) 0), w x = 0) ∧
                  ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
                    |w x - w y| ≤ C * (3 : ℝ) ^ ((1 - θ) * (X : ℝ) / 2) *
                      (A + (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹) *
                      euclideanDist x y ^ θ := by
  obtain ⟨floor, Kgrid, kFloor, hfloor, hKgrid, hkFloor, hgrid⟩ := literalCutoff_grid d
  obtain ⟨Chold, hChold, hstream⟩ := holdercut_stream d
  obtain ⟨KG, hKG, hdata⟩ := ivpre_newton_dataSeminorm hd
  refine ⟨floor, Chold * Kgrid * max 1 KG, kFloor, hfloor, by positivity, hkFloor,
    ivpre_depth_threshold d cstar hc hfloor hkFloor fun C1 hC1 Creg hCr ↦ ?_⟩
  obtain ⟨γG, hγG, hgrid⟩ := hgrid C1 hC1 cstar Creg hc hCr
  refine ⟨γG, hγG, fun γ hγ hsmall hγ32 M hM ν θ hθ hθ₁ hθlt kC hkC hE ↦ ?_⟩
  let hP := ivbridge_shellLaw M hM hc
  filter_upwards [hgrid hP hsmall ν θ hθ hθ₁ kC hkC 0 0 hE] with ω hω
  obtain ⟨hj, hbound⟩ := hω
  have hγp : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hγ32⟩
  have hgood : Cutoff.LowerTailGood ω := Gauge.lowerTailGood_of_omegaReg hγ (⟨ω, hj⟩ : OmegaReg d γ)
  refine ⟨hgood, ?_⟩
  intro X g hg hg1 v hv A hA hvA
  have hs : 0 < (effectiveDiffusivity M.P hP 0 ν : ℝ) := (effectiveDiffusivity M.P hP 0 ν).2
  have e : cube (0 : Vec d) 0 = openCube 0 ((3 : ℝ) ^ (0 : ℤ)) := by
    rw [zpow_zero]; exact ivpre_cube_eq_openCube
  let w := castH10 e v
  have hweak : IsDivFormWeakSolutionOn (fun x ↦ ν.1 • (1 : Mat d) +
      (-1 : ℝ) • Cutoff.cutoff 0 (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hj⟩) x)
      (openCube 0 ((3 : ℝ) ^ (0 : ℤ))) w.toH1Function (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) := by
    have h0 : (fun x ↦ ν.1 • (1 : Mat d) +
        (-1 : ℝ) • Cutoff.cutoff 0 (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hj⟩) x) =
        adjointCoeffField (coeffField ν.1 0 ω).toFun :=
      funext fun x ↦ (ivpre_adjointField_eq ν.1 ω hgood x).symm
    rw [h0]
    generalize hQ : cube (0 : Vec d) 0 = U at v hv e
    subst e
    exact hv
  have hGfin : holdercutDataSeminorm (openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)))
      (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) < ⊤ := by
    rw [zpow_zero]
    exact (hdata g hg hg1).trans_lt ENNReal.ofReal_lt_top
  have key := hstream 0 0 ν.1 (effectiveDiffusivity M.P hP 0 ν) θ ν.2 hs ⟨hθ, hθlt⟩
    (literalCutoffDepth hP ν C1 θ kC 0 0 ω) Kgrid hKgrid hγp ⟨ω, hj⟩ (-1)
    (fun l hl ↦ by
      have h := hbound false l hl
      simp only [Bool.false_eq_true, ite_false] at h
      exact h) (some 0) (by simp)
    (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) hGfin w.toH1Function hweak
    (closure (openCube 0 ((3 : ℝ) ^ (0 : ℤ)))) (Or.inr ⟨rfl, w, rfl⟩)
  obtain ⟨wr, hae, hcont, hzero, hh⟩ := key
  have hμ : volume.restrict (cube (0 : Vec d) 0) =
      volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ))) := congrArg _ e
  have hQ1 : openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)) = openCube 0 1 := by rw [zpow_zero]
  have hopen : IsOpen (openCube (0 : Vec d) 1) := (Trace.trace_openCube_domain (0 : Vec d) 1).isOpen
  have hwv : ∀ x, w.toH1Function.toFun x = v.toH1Function.toFun x := castH10_toFun e v
  have hQmeas : volume (openCube (0 : Vec d) 1) = 1 := by
    rw [Classical.volume_openCube_side 0 one_pos]; simp
  have hosc : normalizedCubeOscillation (openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ))) w.toH1Function.toFun ≤ A := by
    refine ivpre_oscillation_le_sup (by rw [hQ1, hQmeas]; exact one_pos)
      (by rw [hQ1, hQmeas]; exact ENNReal.one_ne_top) w.toH1Function.memL2 hA ?_
    rw [hμ] at hvA
    simpa only [hwv] using hvA
  refine ⟨wr, ?_, ?_, ?_, fun x hx y hy ↦ ?_⟩
  · rw [ivpre_cube_eq_openCube]; simpa only [hQ1] using hcont
  · rw [hμ]
    rw [Set.inter_eq_right.2 subset_closure] at hae
    exact hae.trans (Filter.Eventually.of_forall hwv)
  · intro x hx
    rw [ivpre_cube_eq_openCube, hopen.frontier_eq] at hx
    rw [hQ1] at hzero
    exact hzero rfl x hx
  · rw [ivbridge_sigmaBar_eq M hP 0 ν]
    have hx' : x ∈ closure (openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ))) := by
      rwa [hQ1, ← ivpre_cube_eq_openCube]
    have hy' : y ∈ closure (openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ))) := by
      rwa [hQ1, ← ivpre_cube_eq_openCube]
    have h := hh x hx' y hy'
    have hsem : (holdercutDataSeminorm (openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)))
        (fun x ↦ WithLp.ofLp (newtonField 0 1 g x))).toReal ≤ KG := by
      rw [zpow_zero]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdata g hg hg1)).trans_eq
        (ENNReal.toReal_ofReal hKG.le)
    have hsinv : 0 ≤ ((effectiveDiffusivity M.P hP 0 ν : ℝ))⁻¹ := inv_nonneg.2 hs.le
    have hdatum : holdercutEstimateDatum 0 0 (effectiveDiffusivity M.P hP 0 ν : ℝ)
        w.toH1Function.toFun (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) ≤
        max 1 KG * (A + ((effectiveDiffusivity M.P hP 0 ν : ℝ))⁻¹) := by
      unfold holdercutEstimateDatum
      simp only [Int.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
      refine (add_le_add hosc (mul_le_mul_of_nonneg_left hsem hsinv)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left 1 KG) hA,
        mul_le_mul_of_nonneg_right (le_max_right 1 KG) hsinv]
    have hR : 0 ≤ (3 : ℝ) ^ ((1 - θ) * (X : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at h
    refine h.trans ?_
    have hD : 0 ≤ euclideanDist x y ^ θ := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
    calc _ ≤ Chold * Kgrid * (3 : ℝ) ^ ((1 - θ) * (X : ℝ) / 2) *
          (max 1 KG * (A + ((effectiveDiffusivity M.P hP 0 ν : ℝ))⁻¹)) * euclideanDist x y ^ θ := by
          gcongr
      _ = _ := by ring

end IntermittentField
