module

public import SpontaneousStochasticity.Holderlocal.LocalOscillation
public import SpontaneousStochasticity.Holderlocal.PatchEstimate

/-! # The energy form of the local Hölder estimate -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open SpontaneousStochasticity.Classical CutoffRegularity
open scoped ENNReal

private theorem scaled_holder_potential_le {d : ℕ} {V : Set (Vec d)} {f : Vec d → ℝ}
    {α D B : ℝ} (hD : 0 < D)
    (h : ∀ x ∈ V, ∀ y ∈ V, D * |f x - f y| ≤ B * euclideanDist x y ^ α) :
    ENNReal.ofReal D * Pairing.pairingHolderSeminormOn V α f ≤ ENNReal.ofReal B := by
  have hh : Pairing.pairingHolderSeminormOn V α f ≤ ENNReal.ofReal (B / D) := by
    refine iSup_le (fun x => iSup_le (fun hx => iSup_le (fun y => iSup_le (fun hy =>
      iSup_le (fun hxy => ENNReal.ofReal_le_ofReal ?_)))))
    rw [Real.norm_eq_abs]
    have ht : 0 < euclideanDist x y := by
      rw [euclideanDist_eq_norm_sub_ofVec]
      have h := (HilbertVec.continuousLinearEquivVec d).symm.injective
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hxy (h he)))
    have hp : 0 < euclideanDist x y ^ α := Real.rpow_pos_of_pos ht _
    apply (div_le_div_iff₀ hp hD).mpr
    rw [mul_comm |f x - f y|]
    exact h x hx y hy
  exact (mul_le_mul' le_rfl hh).trans_eq (by
    rw [← ENNReal.ofReal_mul hD.le, ← mul_div_assoc, mul_comm D B, mul_div_cancel_right₀ _ hD.ne'])

private theorem holderlocal_pair_algebra {D C₀ n Y L E B O : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C₀) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hO : O ≤ C₀ * (Real.sqrt L * E + L * B)) :
    n * Y * (D * O + D * B) + B ≤
      (n * (D * C₀ + D + 1)) * Y * Real.sqrt L * E +
      (n * (D * C₀ + D + 1)) * Y * (1 + L) * B := by
  have hnY : 1 ≤ n * Y := by nlinarith only [hn, hY, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hY)]
  have hnr : 0 ≤ n * Y := zero_le_one.trans hnY
  calc
    _ ≤ n * Y * (D * (C₀ * (Real.sqrt L * E + L * B)) + D * B) + B :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hO hD) le_rfl) hnr) le_rfl
    _ ≤ n * Y * (D * (C₀ * (Real.sqrt L * E + L * B)) + D * B) + n * Y * B :=
      add_le_add le_rfl (le_mul_of_one_le_left hB hnY)
    _ = n * Y * ((D * C₀) * (Real.sqrt L * E) + ((D * C₀) * L + D + 1) * B) := by ring
    _ ≤ n * Y * ((D * C₀ + D + 1) * (Real.sqrt L * E) +
        ((D * C₀ + D + 1) * (1 + L)) * B) := by
      apply mul_le_mul_of_nonneg_left _ hnr
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith only [hD]) (mul_nonneg (Real.sqrt_nonneg _) hE)
      · exact mul_le_mul_of_nonneg_right (by
          nlinarith only [mul_nonneg hD hC, mul_nonneg hD hL, hL]) hB
    _ = _ := by ring

private theorem holderlocal_depth_factor_real {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (Creg : ℝ) (hCreg : 0 ≤ Creg)
    (ω : ShellSequence d) (hN : ∀ k : HolderTiles d m,
      localCutoffDepth hP ν (1 - Creg * Real.sqrt γ) Creg m m (holderTileCenter z k) ω ≠ ⊤) :
    let X := holderTileDepthFactor hP ν Creg m z ω
    X ≠ ⊤ ∧ 1 ≤ X.toReal := by
  classical
  intro X
  have hn : Nonempty (HolderTiles d m) := Fintype.card_pos_iff.mp
    (by rw [holderTiles_card]; positivity)
  let β := Creg * Real.sqrt γ
  let E (k : HolderTiles d m) := ENNReal.ofReal ((3 : ℝ) ^
    (β * ((localCutoffDepth hP ν (1 - β) Creg m m (holderTileCenter z k) ω).toNat : ℝ)))
  have he : X = ⨆ k : HolderTiles d m, E k := iSup_congr (fun k => ite_eq_right (hN k))
  obtain ⟨k, hk⟩ := Finite.ciSup_mem E
  rw [he, ← hk]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  dsimp only [E]
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg hCreg (Real.sqrt_nonneg _)) (by positivity))

/-- The energy-form estimate of sections/04-fixed-cutoff.tex:685 on the
regularity event where every tile depth is finite. -/
theorem holderlocal_energy_bound (d : ℕ) [NeZero d] :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d γ cstar P) (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d)
      (Creg : ℝ), 1 ≤ Creg → Creg * Real.sqrt γ ≤ 1 / 4 →
      ∀ ω : OmegaReg d γ,
        (∀ k : HolderTiles d m, localCutoffDepth hP ν (1 - Creg * Real.sqrt γ)
          Creg m m (holderTileCenter z k) ω.1 ≠ ⊤) →
        let β := Creg * Real.sqrt γ
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let V := openCube z ((3 : ℝ) ^ (m + 1))
        let R := holderlocalEnergyPrefactor hP ν (C₀ * Creg) Creg m z ω.1
        let R₂ := holderlocalForcingPrefactor hP ν (C₀ * Creg) Creg m z ω.1
        ∀ (sign : Bool) (f : H1Function U) (F : Vec d → Vec d),
          ContinuousOn F (closure U) →
          let K := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
          K < ⊤ →
          IsDivFormWeakSolutionOn (holderlocalSignedCoeff m (m + 2) z ν sign ω.1) U f F →
          ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] f.toFun ∧
            Pairing.holderPairNorm m β s V v F ≤
              R * ENNReal.ofReal (s ^ (-1 / 2 : ℝ) *
                (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x)))) +
              R₂ * (ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * K) := by
  obtain ⟨C, hC, hosc⟩ := holderlocal_signed_oscillation d
  let D := (3 : ℝ) ^ d
  have hD₁ : (d : ℝ) ≤ D := by
    have hh : d ≤ (3 : ℕ) ^ d := by
      exact (Nat.lt_pow_self (n := d) (by norm_num : 1 < 3)).le
    dsimp only [D]
    exact_mod_cast hh
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let n := 8 * (d : ℝ) + 1
  let C₀ := n * (D * C + D + 1)
  have hn : 1 ≤ n := le_add_of_nonneg_left (by positivity)
  refine ⟨C₀, by dsimp [C₀, n]; positivity, ?_⟩
  intro γ cstar P hP hγ ν m z Creg hCreg hβcap ω hN β s U V R R₂ sign f F hcont K hK hw
  let X := holderTileDepthFactor hP ν Creg m z ω.1
  let Y := Creg * X.toReal
  let L := holderlocalInverseEllipticity hP ν m z ω.1
  let A := s ^ (-1 / 2 : ℝ) * (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x)))
  let B := s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * K.toReal
  let O := (3 : ℝ) ^ (-m) * normalizedCubeOscillation U f.toFun
  have hCreg₀ := zero_le_one.trans hCreg
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hX, hX₁⟩ := holderlocal_depth_factor_real hP ν m z Creg hCreg₀ ω.1 hN
  have hXeq : ENNReal.ofReal X.toReal = X := ENNReal.ofReal_toReal hX
  have hY : 1 ≤ Y := one_mul (1 : ℝ) ▸
    mul_le_mul hCreg hX₁ (by norm_num : (0 : ℝ) ≤ 1) hCreg₀
  have hβ : 0 < β := mul_pos (zero_lt_one.trans_le hCreg) (Real.sqrt_pos.mpr hγ)
  have hL : 0 ≤ L := (holderlocalInverseEllipticity_pos hP ν m z ω.1).le
  have hA : 0 ≤ A := by dsimp [A, normalizedL2On]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hO : 0 ≤ O := by dsimp [O, normalizedCubeOscillation, normalizedL2On]; positivity
  have hB₀ : O ≤ C * (Real.sqrt L * A + L * B) :=
    hosc hP ν m z ω.1 sign β hβ hβcap f F hcont hK hw
  obtain ⟨v, hvae, hv⟩ := holderlocal_patch_estimate hP hγ ω ν m z hCreg₀ hβcap hN sign F f hw hK
  have hV : V ⊆ U := by
    rw [show V = Metric.ball z ((3 : ℝ) ^ (m + 1) / 2) from openCube_eq_supBall _ (by positivity),
      show U = Metric.ball z ((3 : ℝ) ^ (m + 2) / 2) from openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)) (by norm_num))
  have hK' : Pairing.pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ F) ≤ K :=
    iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
      iSup_le fun hxy => le_iSup_of_le x (le_iSup_of_le (hV hx) (le_iSup_of_le y
        (le_iSup_of_le (hV hy) (le_iSup_of_le hxy le_rfl))))
  have hpot := scaled_holder_potential_le (V := V) (f := v) (α := 1 - β)
    (D := (3 : ℝ) ^ (-β * (m : ℝ))) (B := n * Y * (D * O + D * B))
    (by positivity) (fun x hx y hy => by
      refine (hv x hx y hy).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))
      have ht : n * Creg * X.toReal * (D * O + (d : ℝ) * B) ≤ n * Y * (D * O + D * B) := by
        rw [mul_assoc n Creg]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (D * O)) (mul_le_mul_of_nonneg_right hD₁ hB)) (by positivity)
      exact le_trans (le_of_eq (by dsimp only [n, Y, O, B]; ring)) ht)
  have hforce : ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * K =
      ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul (by positivity)]
  have hsum : Pairing.holderPairNorm m β s V v F ≤ ENNReal.ofReal (n * Y * (D * O + D * B) + B) := by
    rw [Pairing.holderPairNorm, ENNReal.ofReal_add (by positivity) hB]
    exact add_le_add hpot ((mul_le_mul' le_rfl hK').trans_eq hforce)
  refine ⟨v, hvae, hsum.trans ?_⟩
  refine (ENNReal.ofReal_le_ofReal (holderlocal_pair_algebra hD hC.le hn hY hL hA hB hB₀)).trans_eq ?_
  rw [hforce]
  change _ = (ENNReal.ofReal (C₀ * Creg * Real.sqrt L) * X) * ENNReal.ofReal A +
    (ENNReal.ofReal (C₀ * Creg * (1 + L)) * X) * ENNReal.ofReal B
  rw [← hXeq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [C₀, Y]
  ring

end SpontaneousStochasticity.Holderlocal
