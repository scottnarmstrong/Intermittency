module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockBounds
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.Probability
public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Solution
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.TiltedGrowth
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.MeanField

/-!
# The event of the sample

Section 11, Steps 6d–6g (`12-order.tex:300–385`). `exists_sample_event` chooses the constants of the blocks,
in the order `r`, `δ`, `(L_s, J)`, `(ε, L_hom)`, `D_sp`, `L_act`, `γ`, and gives the event `𝖠` of the sample
`ω'`, on which the shells and the homogenization error on `U_*` are bounded and the solutions grow. The pair
is in `𝖠 ∩ 𝖥_o` with probability at least `(1/4) exp(-3δ(s + C_g))`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Weighted
open QuenchedIntermittency.OrderBlock QuenchedIntermittency.OrderLowerCopy
open QuenchedIntermittency.OrderLowerBlock QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

/-- The choice of `L_act`. -/
private theorem exists_act {spacer : ℤ} (hs : 0 ≤ spacer) (a : ℕ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ act : ℤ, a ≤ act ∧ 1 ≤ act ∧ 3 * (act + spacer) ≤ 4 * act ∧ x ≤ act ∧
      (1 - ε) * ((act : ℝ) + spacer) ≤ act := by
  obtain ⟨n, hn⟩ := exists_nat_ge (|x| + spacer / ε)
  have hs' : (0 : ℝ) ≤ spacer := by exact_mod_cast hs
  have h1 : 0 ≤ (spacer : ℝ) / ε := by positivity
  have hx := abs_nonneg x
  have hx' := le_abs_self x
  have hle : (n : ℝ) ≤ ((a + 1 + 3 * spacer + n : ℤ) : ℝ) := by
    push_cast
    linarith only [hs', (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  refine ⟨a + 1 + 3 * spacer + n, by lia, by lia, by lia, by linarith only [hle, hn, h1, hx'], ?_⟩
  set A : ℝ := ((a + 1 + 3 * spacer + n : ℤ) : ℝ)
  have h2 : (spacer : ℝ) ≤ ε * A := by
    have h3 : (spacer : ℝ) / ε ≤ A := by linarith only [hle, hn, hx]
    rwa [div_le_iff₀' hε] at h3
  nlinarith only [h2, mul_nonneg hε.le hs']

/-- The number of the active shells, and the scale of the last cube `W_0^+`. -/
private theorem copyBlocks_size {act outer inner hom spacer l : ℤ} {jd : ℕ} (ha : 1 ≤ act)
    (hs : 0 ≤ spacer) {ε Cg : ℝ} (hε₁ : ε ≤ 1)
    (hact : (1 - ε) * ((act : ℝ) + spacer) ≤ act) (hl : l + jd + 7 + outer ≤ 0)
    (hCg : jd + 7 + outer + (act + spacer) ≤ Cg) :
    let G := copyBlocks act outer inner hom spacer jd l
    (1 - ε) * (-(l : ℝ) - Cg) ≤ G.count * act ∧ (G.active.card : ℝ) = G.count * act ∧
      G.outerScale 0 + 2 ≤ l + jd + 4 + (outer + (act + spacer) + 2).toNat := by
  intro G
  have hP : 0 < G.period := show 0 < act + spacer by lia
  have hN : G.outer + 3 ≤ -(l + jd + 4) := show outer + 3 ≤ _ by lia
  have hcard : (G.active.card : ℝ) = G.count * act := by
    exact_mod_cast G.card_active (show 0 ≤ act by lia) hs
  have h0 : G.outerScale 0 + -(l + jd + 4) < outer + (act + spacer) :=
    (G.outerScale_zero_mem hP hN rfl).2
  refine ⟨?_, hcard, by lia⟩
  have h1 : (act : ℝ) / (act + spacer : ℤ) * (((-(l + jd + 4) : ℤ) : ℝ) - outer - 3 - (act + spacer : ℤ)) ≤
      G.active.card := G.le_card_active (show 0 ≤ act by lia) hs hP hN rfl
  rw [hcard] at h1
  have hP' : (0 : ℝ) < act + spacer := by exact_mod_cast hP
  have hNc : (0 : ℝ) ≤ G.count * act :=
    mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (show 0 ≤ act by lia))
  rcases le_or_gt (-(l : ℝ) - Cg) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hε₁]) h).trans hNc
  · push_cast at h1
    have h2 : 1 - ε ≤ (act : ℝ) / (act + spacer) := (le_div_iff₀ hP').2 hact
    refine le_trans ?_ h1
    exact mul_le_mul h2 (by linarith only [hCg]) h.le ((sub_nonneg.2 hε₁).trans h2)

/-- The choice of `δ`. -/
private theorem exists_delta {CY Cch δch δ₁ δm : ℝ} (hCY : 0 < CY) (hCch : 0 < Cch) (hδch : 0 < δch)
    (hδ₁ : 0 < δ₁) (hδm : 0 < δm) (q : ℕ) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), δ ≤ δ₁ ∧ δ ≤ δm ∧ 8 * δ ≤ min 1 (δch / (2 * Cch)) * δch / 2 ∧
      1 ≤ (1 + CY) / (δ * (1 - δ) ^ q) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_between
    (show 0 < min (min (1 / 2) δ₁) (min δm (min 1 (δch / (2 * Cch)) * δch / 16)) by positivity)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδ
  obtain ⟨h1, h3⟩ := lt_min_iff.1 h1
  obtain ⟨h2, h4⟩ := lt_min_iff.1 h2
  refine ⟨δ, ⟨hδ0, h1.le⟩, h3.le, h2.le, by linarith only [h4], ?_⟩
  have h5 : 0 < 1 - δ := by linarith only [h1]
  have h6 : (1 - δ) ^ q ≤ 1 := pow_le_one₀ h5.le (by linarith only [hδ0])
  have h7 : δ * (1 - δ) ^ q ≤ 1 * 1 := mul_le_mul (by linarith only [h1]) h6 (by positivity) zero_le_one
  exact (one_le_div (by positivity)).2 (by linarith only [h7, hCY])

/-- **The event of the sample** (`12-order.tex:300–385`). -/
theorem exists_sample_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ₀ Λ₁ ε' δ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁)
    (hε' : 0 < ε') (hε'₁ : ε' ≤ 1 / 4) (hδ₀ : 0 < δ₀) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2)
    (r₀ : ℕ) {δch δm εd : ℝ} (hδch : 0 < δch) (hδm : 0 < δm) (hεd : 0 < εd) (hεd₁ : εd ≤ 1)
    (far : ℝ → ℝ → ℝ) (hfar : ∀ T, 1 ≤ T → ∀ C, 0 < far T C) :
    ∃ r : ℕ, r₀ ≤ r ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ δm ∧ ∃ act outer inner hom spacer : ℤ,
    ∃ T : ℝ, 1 ≤ T ∧ ∃ C γ₀ ϱ₀ Cg : ℝ, ∃ S₁ : ℤ, 0 < γ₀ ∧ 0 < ϱ₀ ∧ 0 ≤ Cg ∧
    ∀ l : ℤ, l ≤ -S₁ → let G := copyBlocks act outer inner hom spacer jd l
    l + jd + 4 ≤ -1 ∧ (1 - εd) * (-(l : ℝ) - Cg) ≤ G.count * act ∧
    (G.active.card : ℝ) = G.count * act ∧
    ∀ (γ : ℝ) (M : ABKModel d), γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
    molecularRatio M.nu γ cstar (G.cutoff 1) ≤ ϱ₀ → (∀ k ∈ G.active, l < k) ∧ ∀ K ∈ Set.Icc Λ₀ Λ₁,
    ∃ A : Set (ℤ → ShellField d), MeasurableSet A ∧ A ⊆ likelihoodEvent M cstar r G.active K δch ∧
    (∀ Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞,
      (∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) →
      (∀ i, ∀ᵐ ω ∂completedLaw M,
        condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
          (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8) →
      1 / 4 * Real.exp (-(3 * δ * (-(l : ℝ) + Cg))) ≤
        (tiltCopyLaw M cstar r 0 G.active K l (cube 0 (l + jd))).real
          (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' copyGoodEvent M jd l (far T C) Ξ)) ∧
    ∀ ω ∈ A, Cutoff.LowerTailGood ω ∧
      (∀ k ≤ 0, countShellSup M.gamma k (cube 0 (l + jd + 4)) (ω k) ≤
        ENNReal.ofReal (qibZetaBound T (l + jd + 4) k)) ∧
      homogErrorS (1 / 128) 1 0 (l + jd + 4) (qibTilde M.nu ω 0 (l + jd + 4))
        (sigmaBar M (l + jd + 4)) ≤ C * Real.sqrt M.gamma ∧
      ∀ y : Vec d, cube (0 : Vec d) (-1) ⊆ cube y 0 → cube y 0 ⊆ cube 0 1 →
      ∀ ψ : H10Function (cube y 0),
        IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube y 0) (affineSolution (basisVec 0) ψ) 0 →
        1 / 2 * Real.exp ((1 - ε') * tiltedMean M cstar r K * Real.sqrt γ * (G.count * act)) ≤
            vecNorm (cubeSlope 0 (l + jd + 4) (affineSolution (basisVec 0) ψ).toFun) ∧
          cubeExcess 0 (l + jd + 4) (affineSolution (basisVec 0) ψ).toFun ≤
            δ₀ * vecNorm (cubeSlope 0 (l + jd + 4) (affineSolution (basisVec 0) ψ).toFun) := by
  obtain ⟨g₁, r₁, hr₁, hgrow⟩ := exists_tilted_growth d hd cstar hcstar hΛ₀ hΛ hε' hε'₁ hδ₀
  obtain ⟨r, hr1, hr0⟩ : ∃ r : ℕ, r₁ ≤ r ∧ r₀ ≤ r := ⟨max r₁ r₀, le_max_left .., le_max_right ..⟩
  obtain ⟨CY, Chom, C, Cch, hCY, hChom, hC, hCch, hprob⟩ :=
    exists_tiltCopyLaw_good_prob d hd cstar hcstar.1 r Λ₁
  obtain ⟨δ₁, hδ₁, hgrow⟩ := hgrow r hr1 C hC
  obtain ⟨δ, hδ, hδ1, hδm', hδ8, hT1⟩ := exists_delta hCY hCch hδch hδ₁ hδm (2 * r + 5)
  obtain ⟨o₁, ho₁, J₁, hJ₁, hgrow⟩ := hgrow δ hδ hδ1
  have hprob := fun ε hε ↦ hprob ε hε δ hδ δch hδch hδ8 jd hjd
  obtain ⟨T, hT⟩ : ∃ T, (1 + CY) / (δ * (1 - δ) ^ (2 * r + 5)) = T := ⟨_, rfl⟩
  rw [hT] at hT1
  simp only [hT] at hprob
  obtain ⟨ε₁, hε₁, D₁, hgrow⟩ := hgrow o₁ J₁ le_rfl le_rfl T hT1
  obtain ⟨εs, hεs0, hεs1, hεs2⟩ : ∃ εs : ℝ, 0 < εs ∧ εs ≤ ε₁ ∧ εs ≤ 1 / 2 :=
    ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), min_le_left .., min_le_right ..⟩
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℤ, 1 ≤ L ∧ Chom * |Real.log εs| ≤ L :=
    ⟨max 1 ⌈Chom * |Real.log εs|⌉, le_max_left ..,
      (Int.le_ceil _).trans (by exact_mod_cast le_max_right ..)⟩
  obtain ⟨hom, hhom⟩ : ∃ hom : ℤ, hom = L + D₁ := ⟨_, rfl⟩
  obtain ⟨spacer, hspacer⟩ : ∃ spacer : ℤ, spacer = o₁ + J₁ + hom + g₁ + r + 6 := ⟨_, rfl⟩
  have hsp0 : 0 ≤ spacer := by omega
  obtain ⟨a₁, -, hgrow⟩ := hgrow εs ⟨hεs0, hεs1⟩ L hom hL1 hhom.ge spacer (by omega)
  obtain ⟨act, ha₁, hact1, hact3, hactx, hactd⟩ :=
    exists_act hsp0 a₁ (Real.log (4 * d / δ) + (r + 5)) hεd
  obtain ⟨γg, ϱ₁, hγg, hϱ₁, hgrow⟩ := hgrow act ha₁ ((o₁ : ℤ) + (act + spacer) + 2).toNat
  have hlen : Real.log (4 * d / δ) + (r + 5) ≤ ((o₁ : ℤ) : ℝ) + act + ((J₁ : ℤ) : ℝ) + hom := by
    have h1 : (0 : ℝ) ≤ hom := by exact_mod_cast (show 0 ≤ hom by omega)
    push_cast
    linarith only [hactx, h1, (Nat.cast_nonneg o₁ : (0 : ℝ) ≤ o₁), (Nat.cast_nonneg J₁ : (0 : ℝ) ≤ J₁)]
  obtain ⟨γq, hγq, S₁, Cg, hCg, hprob⟩ := hprob εs ⟨hεs0, hεs2⟩ (far T (C * T ^ 2)) (hfar T hT1 _)
    act o₁ J₁ hom spacer hact1 (by omega) (by omega) (by omega) (by omega) hact3 hlen
  obtain ⟨Cg', hCg1, hCg2⟩ : ∃ Cg' : ℝ, Cg ≤ Cg' ∧ (jd + 7 + (o₁ : ℤ) + (act + spacer) : ℝ) ≤ Cg' :=
    ⟨_, le_max_left .., le_max_right ..⟩
  refine ⟨r, hr0, δ, hδ.1, hδm', act, o₁, J₁, hom, spacer, T, hT1, C * T ^ 2, min γg γq, ϱ₁, Cg',
    max S₁ (jd + 7 + o₁), lt_min hγg hγq, hϱ₁, hCg.trans hCg1, ?_⟩
  intro l hl G
  have hlS : l ≤ -S₁ := hl.trans (neg_le_neg (le_max_left ..))
  have hlo : l + jd + 7 + o₁ ≤ 0 := by have := le_max_right S₁ (jd + 7 + (o₁ : ℤ)); omega
  obtain ⟨hdens, hcard, hP⟩ := copyBlocks_size (inner := J₁) (hom := hom) (ε := εd) (Cg := Cg') hact1 hsp0
    hεd₁ hactd hlo hCg2
  have hl1 : l + jd + 4 ≤ -1 := by omega
  refine ⟨hl1, hdens, hcard, fun γ M hγ hM hR hmol ↦ ?_⟩
  obtain ⟨h1, h2, hprob⟩ := hprob γ M hM hR (hγ.trans (min_le_right ..)) L hL2 l hlS
  refine ⟨h2, fun K hK ↦ ?_⟩
  have hK' : K ∈ Set.Icc 0 Λ₁ := ⟨hΛ₀.le.trans hK.1, hK.2⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨-, -, mean, -, -, hmean⟩ := exists_shellTilt_mean cstar hcstar M hM hR r
    (hr₁.trans (pow_le_pow_right₀ (by norm_num) hr1)) 0 G.active hK'.1
  have hv : ∀ j, G.innerScale j ≤ G.outerScale j := fun j ↦
    have h := G.scales_lt (show 1 ≤ (o₁ : ℤ) by omega) (show 1 ≤ (J₁ : ℤ) by omega) (show 1 ≤ hom by omega)
      hact1 (show (o₁ : ℤ) + J₁ + hom + 2 ≤ spacer by omega) j
    ((h.2.2.1.trans_le h.2.2.2.1).trans h.2.2.2.2).le
  obtain ⟨Good, hGood, hgood, hprob⟩ := hprob K hK' mean hmean hv
  refine ⟨Good ∩ likelihoodEvent M cstar r G.active K δch,
    hGood.inter (measurableSet_likelihoodEvent ..), Set.inter_subset_right, fun Ξ hΞ h8 ↦ ?_, ?_⟩
  · refine le_trans ?_ (hprob Ξ hΞ h8)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith only [hCg1]) (by linarith only [hδ.1])
  · rintro ω ⟨hω, -⟩
    obtain ⟨hω0, hS0, hS1, hfl⟩ := hgood ω hω
    obtain ⟨h3, h4, -⟩ := hS0 (l + jd + 4) le_rfl (by omega)
    refine ⟨hω0, h3, h4, fun y hy hy' ψ hψ ↦ ?_⟩
    have h5 := hgrow γ M hγ0 (hγ.trans (min_le_left ..)) hM hR G.count K hK mean
      (fun k x i j ↦ (hmean k x i j).2) hmol hv (l + jd + 4) h1 ω hω0 hS0 hS1 hfl y hy hy'
      (affineSolution (basisVec 0) ψ) hψ ⟨ψ, .of_forall fun x ↦ by
        rw [affineSolution_toFun]; exact (add_sub_cancel_left _ _).symm⟩
    exact h5.2 (l + jd + 4) h1 hP

end QuenchedIntermittency.OrderLowerFinal
