module

public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Fluctuation
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodEvent
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodErrors

/-! # The good event of the tilted law and its bounds

Section 11, Steps 6c–6d (`12-order.tex:291–320`), centred at `0`.
`exists_tilt_goodVertices` names the bad events of the scales and of the blocks: the relative local lemma holds for them, the
bounds of Step 6d with the top scale `m` hold off the events of the scales up to `m + D_*`, and
(e.ord6.fluc) holds for a block off its own event. `exists_tilt_goodSample` is the resulting single
event `G`, with the lower bound (e.ord6.G), on which the bounds hold for every top scale `m' ≤ m`:
the paper uses them for the fields `a_0` and `a_1` in the same sample.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

/-- The bounds of Step 6d for one sample and the field `a_m`, for the size `T` of the variables, the
parameter `ε`, the cutoff `L` and the scales `n ≤ ρ ≤ m`. The top scale `m` is also the infrared
cutoff of the field: `qibTilde M.nu ω m ρ = a_m - (k_m - k_ρ)_{□_ρ}`. -/
@[expose] def SampleBounds {d : ℕ} [NeZero d] (M : ABKModel d) (C T ε : ℝ) (L n m : ℤ)
    (ω : ℤ → ShellField d) : Prop :=
  ∀ ρ : ℤ, n ≤ ρ → ρ ≤ m →
    (∀ k ≤ m, countShellSup M.gamma k (cube 0 ρ) (ω k) ≤ ENNReal.ofReal (qibZetaBound T ρ k)) ∧
    homogErrorS (1 / 128) 1 0 ρ (qibTilde M.nu ω m ρ) (sigmaBar M ρ) ≤
      C * T ^ 2 * Real.sqrt M.gamma ∧
    (∀ b ≤ ρ, ρ ≤ b + 6 →
      homogErrorS (1 / 128) 1 0 ρ (coeffField M.nu b ω) (sigmaBar M b) ≤
        C * T ^ 2 * Real.sqrt M.gamma ∧
      ∀ (y : Vec d) (k : ℤ), k ≤ ρ → cube y k ⊆ cube 0 ρ →
        homogErrorS (1 / 32) 1 y k (coeffField M.nu b ω) (sigmaBar M b) ≤
          C * (3 : ℝ) ^ (1 / 128 * ((ρ : ℝ) - k)) * T ^ 2 * Real.sqrt M.gamma) ∧
    ∀ b D : ℤ, 0 ≤ D → b + L + D ≤ ρ →
      homogErrorS (1 / 64) 1 0 ρ (coeffField M.nu b ω) (sigmaBar M b) ≤
        C * (Real.sqrt (T * ε) + T ^ 2 * (3 : ℝ) ^ (-(9 / 1024 * (D : ℝ)))) * Real.sqrt M.gamma

/-- The bounds of Step 6d hold if `Y_i ≤ T/w_i` for all `i ≤ m + D_*`. -/
theorem exists_sampleBounds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ T : ℝ, 1 ≤ T → T * γ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ L : ℤ, 2 ≤ L → ∀ ω : ℤ → ShellField d,
      Cutoff.LowerTailGood ω → ∀ n m : ℤ,
      (∀ i ≤ m + qibDs d, tiltY M ε L ω i ≤ ENNReal.ofReal (T / qibWeight n i)) →
      SampleBounds M C T ε L n m ω := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, h₁⟩ := exists_full_error_le d hd cstar hcstar
  obtain ⟨C₂, γ₂, hC₂, hγ₂, h₂⟩ := exists_fine_error_le d hd cstar hcstar
  refine ⟨C₁ + C₂, min γ₁ γ₂, by linarith, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ T hT hTγ ε hε L hL ω hω n m hY ρ hnρ hρm
  have hg : M.gamma = γ := hM.1
  have hT0 : 0 ≤ T := by linarith
  have hYb : ∀ i ≤ m + qibDs d, QibYBound M ω T n i := fun i hi ↦ qibYBound_of_tiltY_le (hY i hi)
  obtain ⟨h1, h2⟩ := h₁ γ M hM (hγ.trans (min_le_left _ _)) T hT hTγ ω hω n m hYb ρ hnρ hρm
  have h3 := h₂ γ M hM (hγ.trans (min_le_right _ _)) T hT hTγ ε hε L hL ω hω n m hY
  rw [hg]
  have hs := Real.sqrt_nonneg γ
  refine ⟨hg ▸ qibackA_shellBound M ω hT0 hnρ hρm hYb, h1.trans ?_, fun b hb hb' ↦ ?_,
    fun b D hD hbD ↦ (h3 b ρ D hnρ hρm hD hbD).trans ?_⟩
  · gcongr; linarith
  · obtain ⟨h4, h5⟩ := h2 b hb hb'
    refine ⟨h4.trans ?_, fun y k hk hsub ↦ (h5 y k hk hsub).trans ?_⟩ <;> gcongr <;> linarith
  · gcongr; linarith

/-- The bound (e.ord6.fluc) for one block `(b, l]` and one sample `ω`: for every `ξ`, the solution
`ψ ∈ H¹₀(□_l)` of `-σ̄_b Δψ = ∇·(∑_{b < k ≤ l} (j_k - mean_k) ξ)` has oscillation on `□_l`, affine
slope and affine excess on `□_v` at most `C √((l - b) log (4d/η)) √γ |ξ|`. -/
@[expose] def BlockFluctuationBound {d : ℕ} [NeZero d] (M : ABKModel d) (C η : ℝ) {b l v : ℤ}
    (hv : v ≤ l) (mean ω : ℤ → ShellField d) : Prop :=
  ∀ (ξ : Vec d) (ψ : H10Function (cube (0 : Vec d) l)),
    IsDivFormWeakSolutionOn (fun _ ↦ (sigmaBar M b : ℝ) • (1 : Mat d)) (cube (0 : Vec d) l)
      ψ.toH1Function (fun x ↦ matVecMul (∑ k ∈ Finset.Ioc b l, (ω k x - mean k x)) ξ) →
    let u := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) v).1
      (chainA_cube_subset (0 : Vec d) hv)
    cubeOscillation (cube (0 : Vec d) l) l ψ.toH1Function.toFun +
        vecNorm (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
          (u.memL2.toLp u.toFun)) +
        affineExcessScaled v (cube (0 : Vec d) v) u.toFun ≤
      C * Real.sqrt (((l : ℝ) - b) * Real.log (4 * d / η)) * Real.sqrt M.gamma * vecNorm ξ

/-- **The bad events of the tilted law and the bounds off them** (Steps 6c–6d). The constants `C_Y`,
`C_hom`, `A`, `C` depend only on `d`, `c*`, `r` and `K₁`; let `q = δ (1-δ)^{2r+5}`. If `γ` is small,
depending on `ε, δ ∈ (0, 1/2]`, and `(b_j, l_j]` are finitely many blocks of scales with gaps at
least `r + 5`, `3^{γ(l_j - b_j)} ≤ 2` and `log (4d/η_j) ≤ 2 (l_j - b_j)` for
`η_j = δ (1-δ)^{l_j - b_j + r + 4}`, then there are events `F_j` of the blocks, each observing only
the shells which `vertexRead` allows, such that, for every `n`, with `B` the family of the events of
the scales (at the size `C_Y/q`) and of the events `F_j`:
* the relative local lemma (e.ord6.lll) holds for `B`;
* no event of `B` with a scale at most `m` occurs with probability at least
  `exp (-2δ (m - n + #blocks + A))`;
* off the events of the scales `i ≤ m + D_*`, the bounds of Step 6d hold for the field `a_m`;
* off `F_j`, (e.ord6.fluc) holds for the block `j`. -/
theorem exists_tilt_goodVertices (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (r : ℕ) (K₁ : ℝ) :
    ∃ CY Chom A C : ℝ, 0 < CY ∧ 8 ≤ Chom ∧ 0 ≤ A ∧ 1 ≤ C ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > 0,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
      ∀ L : ℤ, Chom * |Real.log ε| ≤ L → ∀ (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ →
      let Q := shellTilt M cstar r 0 I K
      ∀ mean : ℤ → ShellField d,
      (∀ k x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) Q ∧
        mean k x i j = ∫ ω, ω k x i j ∂Q) →
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (b l v : κ → ℤ), (∀ j, b j < l j) →
      ∀ hv : ∀ j, v j ≤ l j,
      (Pairwise fun j j' ↦ l j + r + 5 ≤ b j' ∨ l j' + r + 5 ≤ b j) →
      (∀ j, (3 : ℝ) ^ (γ * ((l j : ℝ) - b j)) ≤ 2) →
      let η : κ → ℝ := fun j ↦ δ * (1 - δ) ^ ((l j - b j).toNat + r + 4)
      (∀ j, Real.log (4 * d / η j) ≤ 2 * ((l j : ℝ) - b j)) →
      ∃ F : κ → Set (ℤ → ShellField d), (∀ j, MeasurableSet (F j)) ∧
        (∀ j, MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b l (.inr j)))]
          (F j)) ∧
        (∀ ω j, ω ∉ F j → BlockFluctuationBound M C (η j) (b := b j) (hv j) mean ω) ∧
        ∀ n : ℤ,
        let B := vertexEvent M ε L (CY / (δ * (1 - δ) ^ (2 * r + 5))) n F
        (∀ (V : Set (ℤ ⊕ κ)) (J : Finset (ℤ ⊕ κ)),
          ENNReal.ofReal (∏ v ∈ J, (1 - vertexWeight δ n v)) * Q (⋂ v ∈ V \ J, (B v)ᶜ) ≤
            Q (⋂ v ∈ V, (B v)ᶜ)) ∧
        (∀ m : ℤ, n ≤ m → Real.exp (-(2 * δ * (m - n + Fintype.card κ + A))) ≤
          Q.real {ω | Cutoff.LowerTailGood ω ∧ (∀ i ≤ m, ω ∉ B (.inl i)) ∧ ∀ j, ω ∉ F j}) ∧
        ∀ ω, Cutoff.LowerTailGood ω → ∀ m : ℤ, (∀ i ≤ m + qibDs d, ω ∉ B (.inl i)) →
          SampleBounds M C ((1 + CY) / (δ * (1 - δ) ^ (2 * r + 5))) ε L n m ω := by
  obtain ⟨CY, Chom, A, hCY, hChom, hA, hgood⟩ := exists_tilt_goodEvent d cstar hcstar r K₁
  obtain ⟨C₁, γ₁, hC₁, hγ₁, hfluc⟩ := exists_fluctuationEvent d cstar hcstar K₁
  obtain ⟨C₂, γ₂, hC₂, hγ₂, hbd⟩ := exists_sampleBounds d hd cstar hcstar
  refine ⟨CY, Chom, A, C₁ + C₂, hCY, hChom, hA, by linarith, fun ε hε δ hδ ↦ ?_⟩
  obtain ⟨γ₃, hγ₃, hgood⟩ := hgood ε hε
  have h1δ : 0 < 1 - δ := by linarith [hδ.2]
  set q : ℝ := δ * (1 - δ) ^ (2 * r + 5) with hq
  have hq0 : 0 < q := mul_pos hδ.1 (pow_pos h1δ _)
  have hpow (a : ℕ) : δ * (1 - δ) ^ a ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (by linarith [hδ.2])).trans
      (pow_le_one₀ h1δ.le (by linarith [hδ.1]))
  have hq1 : q ≤ 1 := hpow _
  set T : ℝ := (1 + CY) / q with hTdef
  have hT : 1 ≤ T := (one_le_div hq0).2 (by linarith)
  refine ⟨min γ₁ (min γ₂ (min γ₃ (1 / T))),
    lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (by positivity))), ?_⟩
  intro γ M hM hR hγ L hL I K hK Q mean hmean κ _ _ b l v hbl hv hgap hblock η hη
  have hT0 : 0 < T := by linarith
  have hγT : T * γ ≤ 1 := by
    have h := hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [le_div_iff₀ hT0, mul_comm] at h
  have hL2 : 2 ≤ L := by
    have h1 : Real.log 2 ≤ |Real.log ε| := by
      rw [abs_of_neg (Real.log_neg hε.1 (by linarith [hε.2])), ← Real.log_inv]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_inv_comm₀ (by norm_num) hε.1]
      exact hε.2.trans_eq (by norm_num)
    have h2 : (2 : ℝ) ≤ L := by
      have h3 := mul_le_mul hChom h1 (Real.log_nonneg (by norm_num)) (by linarith)
      linarith [Real.log_two_gt_d9]
    exact_mod_cast h2
  have hη1 (j : κ) : η j ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos hδ.1 (pow_pos h1δ _), hpow _⟩
  choose F hF hFo hFp hFb using fun j ↦ hfluc M γ hM (hγ.trans (min_le_left _ _)) r 0 I K hK mean
    hmean (b j) (l j) (v j) (hbl j) (hv j) (hblock j) (η j) (hη1 j) (hη j)
  refine ⟨F, hF, hFo, fun ω j hω ξ ψ hψ ↦ ?_, fun n ↦ ?_⟩
  · refine (hFb j ω hω ξ ψ hψ).trans ?_
    have := vecNorm_nonneg ξ
    rw [hM.1]
    gcongr; linarith
  have h₀ := hgood γ M hM hR (hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))) L hL I K hK δ hδ κ b l (fun j ↦ (hbl j).le) hgap F hF hFo hFp n
  refine ⟨h₀.1, h₀.2, fun ω hω m hωY ↦ ?_⟩
  have h := hbd γ M hM (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) T hT hγT ε hε.1
    L hL2 ω hω n m fun i hi ↦ (not_lt.1 (hωY i hi)).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro ρ hnρ hρm
    have hC : C₂ ≤ C₁ + C₂ := by linarith
    obtain ⟨h1, h2, h3, h4⟩ := h ρ hnρ hρm
    refine ⟨h1, h2.trans (by gcongr), fun a ha ha' ↦ ?_, fun a D hD' ha ↦
      (h4 a D hD' ha).trans ?_⟩
    · obtain ⟨h5, h6⟩ := h3 a ha ha'
      exact ⟨h5.trans (by gcongr), fun y k hk hs ↦ (h6 y k hk hs).trans (by gcongr)⟩
    · have := hε.1; gcongr
  · have h1 := (qibWeight_bounds n i).1
    have h2 : CY / q ≤ T := div_le_div_of_nonneg_right (by linarith) hq0.le
    exact div_le_div_of_nonneg_right h2 h1.le

/-- **The good event of the tilted law with its bounds** (Steps 6c–6d). In the setting of
`exists_tilt_goodVertices`, with `T = C_Y/(δ (1-δ)^{2r+5})`: for `n ≤ m` there is one event `G` with
`P_K[G] ≥ exp (-2δ (m + D_* - n + #blocks + A))` on which the bounds of Step 6d hold for the fields
`a_{m'}` with every top scale `m' ≤ m`, and (e.ord6.fluc) holds for every block. -/
theorem exists_tilt_goodSample (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (r : ℕ) (K₁ : ℝ) :
    ∃ CY Chom A C : ℝ, 1 ≤ CY ∧ 8 ≤ Chom ∧ 0 ≤ A ∧ 1 ≤ C ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > 0,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
      ∀ L : ℤ, Chom * |Real.log ε| ≤ L → ∀ (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ →
      let Q := shellTilt M cstar r 0 I K
      ∀ mean : ℤ → ShellField d,
      (∀ k x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) Q ∧
        mean k x i j = ∫ ω, ω k x i j ∂Q) →
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (b l v : κ → ℤ), (∀ j, b j < l j) →
      ∀ hv : ∀ j, v j ≤ l j,
      (Pairwise fun j j' ↦ l j + r + 5 ≤ b j' ∨ l j' + r + 5 ≤ b j) →
      (∀ j, (3 : ℝ) ^ (γ * ((l j : ℝ) - b j)) ≤ 2) →
      let η : κ → ℝ := fun j ↦ δ * (1 - δ) ^ ((l j - b j).toNat + r + 4)
      (∀ j, Real.log (4 * d / η j) ≤ 2 * ((l j : ℝ) - b j)) →
      ∀ n m : ℤ, n ≤ m → ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
        Real.exp (-(2 * δ * (m + qibDs d - n + Fintype.card κ + A))) ≤ Q.real G ∧
        ∀ ω ∈ G, Cutoff.LowerTailGood ω ∧
          (∀ m' ≤ m, SampleBounds M C (CY / (δ * (1 - δ) ^ (2 * r + 5))) ε L n m' ω) ∧
          ∀ j, BlockFluctuationBound M C (η j) (b := b j) (hv j) mean ω := by
  obtain ⟨CY, Chom, A, C, hCY, hChom, hA, hC, h⟩ :=
    exists_tilt_goodVertices d hd cstar hcstar r K₁
  refine ⟨1 + CY, Chom, A, C, by linarith, hChom, hA, hC, fun ε hε δ hδ ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h⟩ := h ε hε δ hδ
  refine ⟨γ₁, hγ₁, ?_⟩
  intro γ M hM hR hγ L hL I K hK Q mean hmean κ _ _ b l v hbl hv hgap hblock η hη n m hnm
  obtain ⟨F, hF, -, hFb, h⟩ :=
    h γ M hM hR hγ L hL I K hK mean hmean κ b l v hbl hv hgap hblock hη
  obtain ⟨-, hprob, hbd⟩ := h n
  have hD : (0 : ℤ) ≤ qibDs d := by unfold qibDs; positivity
  have hprob := hprob (m + qibDs d) (by lia)
  refine ⟨_, ?_, by push_cast at hprob; exact hprob, ?_⟩
  · refine (Cutoff.measurableSet_lowerTailGoodSet d).inter (MeasurableSet.inter ?_ ?_)
    · refine measurableSet_setOfPred.2
        (Measurable.forall fun i ↦ Measurable.imp measurable_const ?_)
      exact measurableSet_setOfPred.1
        (measurableSet_lt measurable_const (measurable_tiltY M ε L i)).compl
    · exact measurableSet_setOfPred.2
        (Measurable.forall fun j ↦ measurableSet_setOfPred.1 (hF j).compl)
  · rintro ω ⟨hω, hωY, hωF⟩
    exact ⟨hω, fun m' hm ↦ hbd ω hω m' fun i hi ↦ hωY i (by lia), fun j ↦ hFb ω j (hωF j)⟩

end QuenchedIntermittency.OrderTiltEvent
