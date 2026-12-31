module

public import SpontaneousStochasticity.Perturb.SmallCube
public import SpontaneousStochasticity.Perturb.Depth
import SpontaneousStochasticity.Perturb.StepCover
import SpontaneousStochasticity.Depth.Covariance

/-! # The single step between two concentric radii -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set Pairing CutoffRegularity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open SpontaneousStochasticity.Classical
open scoped ENNReal NNReal Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {μ : ProbabilityMeasure (ShellSequence d)}

/-- The constant in the single perturbation step, including the two
comparisons to the parent mean. -/
@[expose] noncomputable def perturbStepConstant (d : ℕ) (Creg : ℝ) : ℝ :=
  6 * (d : ℝ) * Creg * max ((3 : ℝ) ^ (d : ℝ)) ((d : ℝ) ^ (4 : ℕ) * (5 / 3)) +
    2 * (3 : ℝ) ^ (3 * (d : ℝ) / 2 + 2)

theorem perturbStepConstant_pos (d : ℕ) {Creg : ℝ} (hC : 0 ≤ Creg) :
    0 < perturbStepConstant d Creg := by
  unfold perturbStepConstant
  positivity

private theorem perturb_step_budget {d k Z L G H Ψ A B : ℝ}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hZ : 1 ≤ Z) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hΨ : 0 ≤ Ψ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let R := (3 : ℝ) ^ ((5 / 4 + d / 2) * k)
    let S := (3 : ℝ) ^ (-k / 2)
    A * Z * (R * L + G + S * H * Ψ) + B * (3 : ℝ) ^ ((1 + d / 2) * k) * L ≤
      (A + B) * Z * R * (L + G) + (A + B) * Z * S * H * Ψ := by
  intro R S
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by positivity)
  have hR₀ := zero_le_one.trans hR
  have hZ₀ := zero_le_one.trans hZ
  have hT : (3 : ℝ) ^ ((1 + d / 2) * k) ≤ R :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only : 1 + d / 2 ≤ 5 / 4 + d / 2) hk)
  have hfirst : A * Z * (R * L + G) ≤ A * Z * R * (L + G) := by
    rw [mul_assoc (A * Z), mul_add R]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_left hG hR) _)
      (mul_nonneg hA hZ₀)
  have hsecond : B * (3 : ℝ) ^ ((1 + d / 2) * k) * L ≤ B * Z * R * (L + G) := by
    calc
      _ ≤ B * R * L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hB) hL
      _ ≤ B * Z * R * L := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left hR₀ hZ) hL) hB
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG) (by positivity)
  have hlast : A * Z * S * H * Ψ ≤ (A + B) * Z * S * H * Ψ := by
    gcongr
    exact le_add_of_nonneg_right hB
  calc
    _ = (A * Z * (R * L + G) + B * (3 : ℝ) ^ ((1 + d / 2) * k) * L) +
        A * Z * S * H * Ψ := by ring
    _ ≤ (A * Z * R * (L + G) + B * Z * R * (L + G)) + (A + B) * Z * S * H * Ψ :=
      add_le_add (add_le_add hfirst hsecond) hlast
    _ = _ := by ring

private theorem perturb_scaled_seminorm_of_pairs {U : Set (Vec d)} {f C α : ℝ}
    (hf : 0 < f) (hC : 0 ≤ C) {v : Vec d → ℝ}
    (hp : ∀ x ∈ U, ∀ y ∈ U, f * |v x - v y| ≤ C * euclideanDist x y ^ α) :
    f * (pairingHolderSeminormOn U α v).toReal ≤ C := by
  have h := perturb_holder_le_of_pairs (f := v) (C := C / f) (α := α)
    (fun x hx y hy => by
      rw [Real.norm_eq_abs, div_mul_eq_mul_div]
      exact (le_div_iff₀ hf).mpr (by rw [mul_comm |v x - v y|]; exact hp x hx y hy))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg hC hf.le)] at hr
  rw [mul_comm f]
  exact (le_div_iff₀ hf).mp hr

/-- The Hölder estimate between two radii at a given fitting grid scale.
The scalar comparison is used only as a numerical bound for the ratio
of the two reference conductivities. -/
theorem perturb_holder_step [NeZero d] (hμ : ShellLaw d gamma cstar μ) (hγ : 0 < gamma)
    (hγcap : gamma ≤ 1 / 4) (ω : OmegaReg d gamma) (nu : {r : ℝ // 0 < r})
    (m : ℤ) (k : ℕ) (z : Vec d) {ρ ρ' Creg : ℝ} (hρ : 1 / 3 ≤ ρ) (hρcap : ρ' ≤ 7 / 8)
    (hgap : (3 : ℝ) ^ (-(k : ℤ)) ≤ ρ' - ρ) (hC : 0 ≤ Creg) (sign : Bool) :
    let β := Creg * Real.sqrt gamma
    let α := 1 - β
    let j := m - (k : ℤ)
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let W := fun r => openCube z (r * (3 : ℝ) ^ (m + 2))
    let sM := (effectiveDiffusivity μ hμ m nu : ℝ)
    let sJ := (effectiveDiffusivity μ hμ j nu : ℝ)
    let a : CoeffField d := fun x => (nu : ℝ) • (1 : Mat d) +
      (if sign then (1 : ℝ) else -1) • Blocks.retainedShellSum m ∅ ∅ ω.1 x
    let M := perturbDepthSlope d Creg
    let Y := perturbDepth hμ nu Creg m (ShellField.translateSequence z ω.1)
    β ≤ 1 / 4 → β * (M : ℝ) ≤ 1 / 4 → Y < ⊤ →
    sM / sJ ≤ (5 / 3 : ℝ) * (3 : ℝ) ^ (gamma * (k : ℝ)) →
    ∀ {h : CoeffField d} {g : Vec d → Vec d} {u : H1Function U},
    ContDiffOn ℝ 1 h (closure U) →
    (∃ J : ℝ≥0, LipschitzOnWith J (fderivWithin ℝ h (closure U)) (closure U)) →
    (∀ x ∈ closure U, matTranspose (h x) = -h x) →
    ContinuousOn g (closure U) →
    pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ g) < ∞ →
    IsDivFormWeakSolutionOn (fun x => a x + h x) U u g →
    ∀ {v : Vec d → ℝ}, ContinuousOn v U → v =ᵐ[volume.restrict U] u.toFun →
    pairingHolderSeminormOn (W ρ') α v < ∞ →
    let Z := (3 : ℝ) ^ (β * (Y.toNat : ℝ))
    let H := perturbSize m z sM h
    let L := (3 : ℝ) ^ (-m) * normalizedCubeOscillation U v
    let G := sM⁻¹ * (3 : ℝ) ^ (α * (m : ℝ)) *
      (pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ g)).toReal
    let Ψ := fun r => (3 : ℝ) ^ (-β * (m : ℝ)) * (pairingHolderSeminormOn (W r) α v).toReal
    Ψ ρ ≤ perturbStepConstant d Creg * Z *
        (3 : ℝ) ^ ((5 / 4 + (d : ℝ) / 2) * (k : ℝ)) * (L + G) +
      perturbStepConstant d Creg * Z * (3 : ℝ) ^ (-(k : ℝ) / 2) * H * Ψ ρ' := by
  intro β α j U W sM sJ a M Y hβ hM hY hratio h g u hh hLip hskew hgc hg hu v hvc hva hvH Z H L G Ψ
  let K := max ((3 : ℝ) ^ (d : ℝ)) ((d : ℝ) ^ (4 : ℕ) * (5 / 3))
  let C₀ := perturbStepConstant d Creg
  let D := Creg * K * Z * ((3 : ℝ) ^ ((5 / 4 + (d : ℝ) / 2) * (k : ℝ)) * L +
    G + (3 : ℝ) ^ (-(k : ℝ) / 2) * H * Ψ ρ')
  have hs : 0 < sM := (effectiveDiffusivity μ hμ m nu).2
  have hH : 0 ≤ H := perturb_size_nonneg hs.le hLip
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hL : 0 ≤ L := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hΨ : 0 ≤ Ψ ρ' := by dsimp [Ψ]; positivity
  have hβ₀ : 0 ≤ β := mul_nonneg hC (Real.sqrt_nonneg _)
  have hβeq : 1 - α = β := by dsimp [α]; ring
  have hα : α ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [α]; linarith only [hβ], sub_le_self _ hβ₀⟩
  have hρ' : 0 < ρ' := by
    have := sub_pos.mp (lt_of_lt_of_le (by positivity) hgap)
    linarith only [hρ, this]
  have hZ : 1 ≤ Z := Real.one_le_rpow (by norm_num) (mul_nonneg hβ₀ (Nat.cast_nonneg _))
  have hK : 0 ≤ K := (Real.rpow_nonneg (by norm_num) _).trans (le_max_left _ _)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hv : MemLp v 2 (volume.restrict U) := MemLp.ae_eq hva.symm u.memL2
  have hloc := perturb_step_cover m k z (by linarith only [hρ] : 0 < ρ)
    hρcap hgap hα hD hv (fun w hw hQW => by
      let y := triadicLatticePoint (m - (k : ℤ) - 2) w + z
      have hN := localCutoffDepth_le_perturbDepth hμ nu Creg m (ShellField.translateSequence z ω.1) hw
      have ht := Depth.localCutoffDepth_translate hμ nu hα.2 hC j m
        (triadicLatticePoint (m - (k : ℤ) - 2) w) z ω.1
      have hN' : localCutoffDepth hμ nu α Creg j m y ω.1 ≤ ((Y.toNat + M * k : ℕ) : ℕ∞) := by
        rw [ht, Nat.cast_add, ENat.natCast_toNat_eq_self.mpr hY.ne]
        exact hN
      simpa only [hβeq] using
        perturb_small_cube_pair_bound hμ hγ hγcap ω nu m k z y
          hρ' hρcap ⟨hβ₀, hβ⟩ hC Y.toNat M hM sign hQW hN' hratio hh hLip hskew hgc hg hu
            hvc hva hvH)
  rw [hβeq] at hloc
  have hKsol := perturb_scaled_seminorm_of_pairs (by positivity)
    (show 0 ≤ 6 * (d : ℝ) * D + 2 * (3 : ℝ) ^ (3 * (d : ℝ) / 2 + 2) *
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (k : ℝ)) * L by positivity) hloc
  refine hKsol.trans ?_
  have hb := perturb_step_budget (d := (d : ℝ)) (k := (k : ℝ)) (A := 6 * (d : ℝ) * Creg * K)
    (B := 2 * (3 : ℝ) ^ (3 * (d : ℝ) / 2 + 2))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZ hL hG hH hΨ (by positivity) (by positivity)
  change 6 * (d : ℝ) * D + _ ≤ C₀ * Z * _ * (L + G) + C₀ * Z * _ * H * Ψ ρ'
  dsimp only [D, C₀, perturbStepConstant, K] at hb ⊢
  linear_combination hb

end SpontaneousStochasticity.Perturb
