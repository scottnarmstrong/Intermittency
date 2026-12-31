module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.OneShell3.Differences
import AnomalousScaling.FirstOrder.OneShell3.Sum
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.FirstOrder.Shell.Forcing
import AnomalousScaling.FirstOrder.Shell.Whole
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.TwoLevel.ChainB.Cells

/-!
# The remainder on the good event

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:332-355`). With
`u, u', u''` the solutions of `a_m, a'_m, a''_m` with boundary datum `ℓ_ξ` on `V = □_m` and `ψ`
the constant-coefficient response of the resampled shell, the slope of `u - u' - ψ` on `W'` is
bounded on the good event by the four negative sizes `𝗊(V;·)` of `(e.fo.fresh)`'s bracket, an
amplitude term which is quadratic in `ς` and the shell size, and the defect of `σ̄_L` against
`σ`. The shell sizes enter through the number `B ≥ σ⁻¹ 𝔰` of `13:341`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **AZ `(e.fo.rem)`, the deterministic part.** The fields are `η 0 = a_m`, `η 1 = a'_m`,
`η 2 = a''_m` on `V = x₀ + □_m`, which differ by shells, and `η 3 = a_L` on `z + □_L`. -/
theorem fo_oneShell_remainder (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ} (hκ : 2 / 3 < κ)
    (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ} (hs : 0 < s)
    (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ →
      ∀ σ ν : ℝ, 0 < σ → 0 < ν → ∀ L' m : ℤ, m - L' = (j + 1) * h →
      ∀ (x₀ z : Vec d) (L : ℤ), (∃ w : Fin d → ℤ, x₀ = latticePt (L' - 2) w) →
      (∃ w : Fin d → ℤ, z = latticePt (L' - 2) w) → L' ≤ L → L ≤ m →
      ∀ η : Fin 4 → CoeffField d,
      (∀ i, IsUniformlyElliptic (cube (![x₀, x₀, x₀, z] i) (![m, m, m, L] i)) (η i)) →
      (∀ i, ∀ᵐ y ∂volume.restrict (cube (![x₀, x₀, x₀, z] i) (![m, m, m, L] i)),
        symmPart (η i y) = ν • (1 : Mat d)) →
      IsFoGood s σ L' (εbar / (2 * j * h)) ![x₀, x₀, x₀, z] ![m, m, m, L] η →
      ∀ k : ℤ, L' < k → k ≤ m → ∀ J J' J'' : ShellField d,
      (∀ y, η 0 y = η 1 y + (J y - J' y)) → (∀ y, η 1 y = η 2 y + (J' y - J'' y)) →
      ∀ B : ℝ, σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) J).toReal ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) J').toReal ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) J'').toReal ≤ B →
      ∀ (ξ : Vec d) (u₀ u₁ u₂ : H1Function (cube x₀ m)),
      IsDivFormWeakSolutionOn (η 0) (cube x₀ m) u₀ 0 →
      IsDivFormWeakSolutionOn (η 1) (cube x₀ m) u₁ 0 →
      IsDivFormWeakSolutionOn (η 2) (cube x₀ m) u₂ 0 →
      (∃ w : H10Function (cube x₀ m), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube x₀ m)] fun y ↦ u₀.toFun y - vecDot ξ y) →
      (∃ w : H10Function (cube x₀ m), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube x₀ m)] fun y ↦ u₁.toFun y - vecDot ξ y) →
      (∃ w : H10Function (cube x₀ m), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube x₀ m)] fun y ↦ u₂.toFun y - vecDot ξ y) →
      ∀ (σL : ℝ) (ψ : H10Function (cube x₀ m)),
      IsDivFormWeakSolutionOn (fun _ ↦ σL • (1 : Mat d)) (cube x₀ m) ψ.toH1Function
        (fun y ↦ matVecMul (J y - J' y) ξ) →
      ∀ z' : Vec d, (∃ w : Fin d → ℤ, z' = latticePt (L' - 2) w) →
      ‖z' - x₀‖ ≤ (3 : ℝ) ^ (m - 2) →
      ∀ hF : MemLp (fun y ↦ u₀.toFun y - u₁.toFun y - ψ.toH1Function.toFun y) 2
          (volume.restrict (cube z' L')),
        let ς := foSigma s σ L' m ![x₀, x₀, x₀, z] ![m, m, m, L] η
        vecNorm (affineSlope (cube z' L') (AnomalousScaling.TwoLevel.isBox_cube z' L').affineDomain
            (hF.toLp _)) ≤
          C * ((foNegForcing σ x₀ m (partitionForcing J k x₀ m u₁.toFun) +
                foNegForcing σ x₀ m (partitionForcing J k x₀ m fun y ↦ vecDot ξ y) +
                foNegForcing σ x₀ m (partitionForcing J' k x₀ m u₂.toFun) +
                foNegForcing σ x₀ m (partitionForcing J' k x₀ m fun y ↦ vecDot ξ y)) +
            B * vecNorm ξ * h * γ ^ (-(1 / 128) : ℝ) * (1 + γ ^ (-(1 / 128) : ℝ) * ς) *
              (ς + B) +
            |1 - σL / σ| *
              (normalizedL2On (cube x₀ m) (fun y ↦ vecNorm (ψ.toH1Function.grad y)) +
                ∑ t ∈ Finset.Ioc L' (m - 2),
                  normalizedL2On (cube z' t) fun y ↦ vecNorm (ψ.toH1Function.grad y))) := by
  have hNr : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by omega)
  have hs8 : s ≤ 1 / 8 := by
    have := le_mul_of_one_le_right (show 0 ≤ s * 128 by positivity) hNr
    linarith only [this, hsN, hs]
  have hs2 : s ≤ 1 / 2 := hs8.trans (by norm_num)
  obtain ⟨Cg, εg, hCg, hεg, hεg1, Hg⟩ := fo_good d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cc, hCc, Hc⟩ := fo_shell_forcing_cube d hs hs2
  obtain ⟨Cw, hCw, Hw⟩ := fo_shell_forcing_whole d hs hs2
  obtain ⟨Cs, hCs, Hs⟩ := fo_oneShell_sum d hd hs hs8
  obtain ⟨Ca, hCa, Ha⟩ := os3_amplitude d hs hs2
  set K : ℝ := Ca * Cg with hK
  have hK0 : 0 < K := by positivity
  set A : ℝ := 2 * Cg * K + 12 * K + 2 * Cw * Cg * K + 4 * Cc * Cg * (j + 1) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨Cs * (A + 2), εg, mul_pos hCs (by linarith only [hA0]), hεg, hεg1, ?_⟩
  intro γ hγ hγ256 h hh σ ν hσ hν L' m hm x₀ z L hx₀ hz hL hLm η hη hsymm hgood k hLk hkm
    J J' J'' h01 h12 B hB hB' hB'' ξ u₀ u₁ u₂ hu₀ hu₁ hu₂ hb₀ hb₁ hb₂ σL ψ hψ z' hz' hz'x hF ς
  have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
  have hh1 : 1 ≤ h := by
    have hlog : Real.logb 3 γ < 0 :=
      Real.logb_neg (by norm_num) hγ (hγ256.trans_lt (by norm_num))
    have : 0 < AnomalousScaling.blockLength κ γ :=
      Int.ceil_pos.2 (mul_pos (by linarith only [hκ]) (abs_pos.2 hlog.ne))
    omega
  have hh1r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hm2s : L' < m - 2 := by
    have : 3 * 1 ≤ ((j : ℤ) + 1) * h := mul_le_mul (by omega) (by omega) zero_le_one (by omega)
    omega
  have hm2 : L' ≤ m - 2 := hm2s.le
  have hcard : ((Finset.Ioc L' (m - 2)).card : ℝ) ≤ (j + 1) * h := by
    have : (Finset.Ioc L' (m - 2)).card ≤ (j + 1) * h := by
      rw [Int.card_Ioc, Int.toNat_le]
      push_cast
      omega
    exact_mod_cast this
  have hLm' : L' ≤ m := by omega
  have G := Hg γ hγ hγ256 h hh σ ν hσ hν L' m hm ![x₀, x₀, x₀, z] ![m, m, m, L] η
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by
      fin_cases i
      exacts [⟨hLm', le_rfl⟩, ⟨hLm', le_rfl⟩, ⟨hLm', le_rfl⟩, ⟨hL, hLm⟩])
    hη hsymm hgood
  obtain ⟨⟨hsmall, hchain, -⟩, G0⟩ := G 0
  obtain ⟨-, G1⟩ := G 1
  obtain ⟨-, G2⟩ := G 2
  have hς0 : 0 ≤ ς := foSigma_nonneg hs ..
  have hB0 : 0 ≤ B := (mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg).trans hB
  have hξ0 : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  have hγ'1 : 1 ≤ γ ^ (-(1 / 128) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (by norm_num)
  have hforce : ∀ (y : Vec d) (t : ℤ) (g : Vec d → Vec d) (θ : ℝ), t ≤ m →
      HasFoAmplitude σ s θ y t k g → foForcing σ s y t g ≤ 3 * γ ^ (-(1 / 128) : ℝ) * θ :=
    fun y t g θ ht ha ↦
      os3_forcing_le hγ hγ1 hκ1.le hh hs.le hσ hN hsN hm hLk ht ha
  generalize γ ^ (-(1 / 128) : ℝ) = γ' at hγ'1 hforce G0 G1 ⊢
  have hγ'0 : 0 ≤ γ' := zero_le_one.trans hγ'1
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = K * B * vecNorm ξ := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ mul_nonneg (mul_nonneg hK0.le hB0) hξ0
  have hθ' : Ca * B * (Cg * vecNorm ξ) = θ := by rw [hθ, hK]; ring
  have h3in : ∀ t ∈ Finset.Ioc L' (m - 2), IsFoInner 3 L' x₀ m z' t := fun t ht ↦ by
    rw [Finset.mem_Ioc] at ht
    refine isFoInner_of (by norm_num) ht.1.le ht.2 hz' (hz'x.trans ?_)
    exact le_mul_of_one_le_left (zpow_nonneg zero_le_three _) (by norm_num)
  have hsub : cube z' (m - 2) ⊆ cube x₀ m :=
    (h3in (m - 2) (Finset.mem_Ioc.2 ⟨hm2s, le_rfl⟩)).1.2.2.2
  -- the affine solutions and the two differences
  have hb1 := (G1 k hLk hkm).1 ξ u₁ hu₁ hb₁
  have hb2 := (G2 k hLk hkm).1 ξ u₂ hu₂ hb₂
  have amp1 := Ha x₀ m k L' hkm σ hσ J J' B hB hB' u₁ _ (mul_nonneg hCg.le hξ0)
    (le_add_self.trans hb1.1) fun y l hyl ↦ (hb1.2.2.2 y l hyl).1
  have amp2 := Ha x₀ m k L' hkm σ hσ J' J'' B hB' hB'' u₂ _ (mul_nonneg hCg.le hξ0)
    (le_add_self.trans hb2.1) fun y l hyl ↦ (hb2.2.2.2 y l hyl).1
  rw [hθ'] at amp1 amp2
  obtain ⟨δ, hδf, hδ⟩ := os3_difference (k := k) (hη 0) (hη 1) h01 hu₀ hu₁ hb₀ hb₁
  obtain ⟨δ', hδ'f, hδ'⟩ := os3_difference (k := k) (hη 1) (hη 2) h12 hu₁ hu₂ hb₁ hb₂
  have hc0 := (G0 k hLk hkm).2 3 (Or.inr rfl) θ _ δ hδ amp1.1 amp1.2
  have hc1 := (G1 k hLk hkm).2 3 (Or.inr rfl) θ _ δ' hδ' amp2.1 amp2.2
  -- the functions of the sum
  have : IsFiniteMeasure (volume.restrict (cube x₀ m)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x₀ m).ne
  have hℓ2 : MemLp (fun y ↦ vecDot ξ y) 2 (volume.restrict (cube x₀ m)) :=
    AnomalousScaling.TwoLevel.twoRemAffine_toFun x₀ m ξ ▸ (AnomalousScaling.TwoLevel.twoRemAffine x₀ m ξ).memL2
  have hint : ∀ v : H1Function (cube x₀ m), IntegrableOn v.toFun (cube x₀ m) := fun v ↦
    v.memL2.integrable one_le_two
  obtain ⟨φ, hφf⟩ : ∃ φ : H1Function (cube x₀ m),
      φ.toFun = fun y ↦ u₁.toFun y - vecDot ξ y :=
    ⟨u₁ - AnomalousScaling.TwoLevel.twoRemAffine x₀ m ξ,
      by rw [H1Function.sub_toFun, AnomalousScaling.TwoLevel.twoRemAffine_toFun]⟩
  have hGφ : ∀ (I : ShellField d) (y : Vec d), partitionForcing I k x₀ m φ.toFun y =
      partitionForcing I k x₀ m u₁.toFun y -
        partitionForcing I k x₀ m (fun y ↦ vecDot ξ y) y := fun I y ↦ by
    rw [hφf]
    exact os3_partitionForcing_sub I k x₀ m (hint u₁) (hℓ2.integrable one_le_two) y
  have hL2 : ∀ (I : ShellField d) (f : Vec d → ℝ), MemLp f 2 (volume.restrict (cube x₀ m)) →
      MemVectorL2 (cube x₀ m) (partitionForcing I k x₀ m f) := fun I f hf ↦
    AnomalousScaling.TwoLevel.chain_memVectorL2_forcing I k
      (compare_cube_domain x₀ m).1.isOpen.measurableSet subset_rfl hf
  obtain ⟨S, hSdef⟩ : ∃ S : Vec d → Vec d,
      S = fun y ↦ (σL - σ) • ψ.toH1Function.grad y := ⟨_, rfl⟩
  have hS : MemVectorL2 (cube x₀ m) S :=
    hSdef ▸ ψ.toH1Function.grad_memVectorL2.const_smul (σL - σ)
  obtain ⟨b, hbdef⟩ : ∃ b : Vec d → Vec d, b = fun y ↦
      (partitionForcing J k x₀ m φ.toFun y - partitionForcing J' k x₀ m φ.toFun y) - S y :=
    ⟨_, rfl⟩
  have hb : MemVectorL2 (cube x₀ m) b :=
    hbdef ▸ MemLp.sub (MemLp.sub (hL2 J _ φ.memL2) (hL2 J' _ φ.memL2)) hS
  have hψσ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x₀ m) ψ.toH1Function
      ((fun y ↦ partitionForcing J k x₀ m u₁.toFun y -
        partitionForcing J' k x₀ m u₁.toFun y) - b) := by
    have hgb : (fun y ↦ partitionForcing J k x₀ m u₁.toFun y -
          partitionForcing J' k x₀ m u₁.toFun y) - b =
        fun y ↦ (partitionForcing J k x₀ m (fun y ↦ vecDot ξ y) y -
          partitionForcing J' k x₀ m (fun y ↦ vecDot ξ y) y) +
            (σL - σ) • ψ.toH1Function.grad y := by
      funext y
      simp only [Pi.sub_apply, hbdef, hSdef, hGφ]
      abel
    rw [hgb]
    exact os3_psi_equation hψ
  -- `(e.fo.sum)`
  have hm2' : cube z' L' ⊆ cube x₀ m := (compare_cube_mono z' hm2).trans hsub
  have hF' : MemLp (fun y ↦ δ.toH1Function.toFun y - ψ.toH1Function.toFun y) 2
      (volume.restrict (cube z' L')) :=
    (δ.toH1Function.memL2.mono_measure (Measure.restrict_mono hm2' le_rfl)).sub
      (ψ.toH1Function.memL2.mono_measure (Measure.restrict_mono hm2' le_rfl))
  have htoLp : hF.toLp _ = hF'.toLp _ := by
    refine MemLp.toLp_congr hF hF' ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hm2' hδf] with y hy
    rw [hy]
  rw [htoLp]
  refine (Hs x₀ m z' L' hm2 hsub (η 0) (hη 0) ν hν (hsymm 0) σ hσ δ ψ _ b amp1.1.1
    amp1.1.2.1 hb hδ hψσ hF').trans ?_
  rw [mul_assoc Cs]
  refine mul_le_mul_of_nonneg_left ?_ hCs.le
  -- the terms of the sum
  have hτS : ∀ (U : Set (Vec d)),
      σ⁻¹ * normalizedL2On U (fun y ↦ vecNorm (S y)) =
        |1 - σL / σ| * normalizedL2On U fun y ↦ vecNorm (ψ.toH1Function.grad y) := fun U ↦ by
    simp only [hSdef]
    rw [os3_norm_smul, abs_sub_comm, ← mul_assoc, one_sub_div hσ.ne', abs_div, abs_of_pos hσ,
      inv_mul_eq_div]
  have hτ0 : 0 ≤ |1 - σL / σ| := abs_nonneg _
  generalize |1 - σL / σ| = τ at hτS hτ0 ⊢
  have hτ8 : 0 < s / 8 := by linarith only [hs]
  have hcubeV : IsFoLatticeCube L' x₀ m x₀ m := ⟨hLm', le_rfl, hx₀, subset_rfl⟩
  have hεV : foError (s / 8) σ x₀ m (η 0) ≤ ς := by
    have h1 := hchain x₀ {m} fun t ht ↦ by
      rw [Finset.mem_singleton.1 ht]
      exact hcubeV
    rwa [Finset.sum_singleton] at h1
  have hεsum : ∑ t ∈ Finset.Ioc L' (m - 2), foError (s / 8) σ z' t (η 0) ≤ ς :=
    hchain z' _ fun t ht ↦ (h3in t ht).1
  -- the whole cube
  have hqV := os3_bracket hσ x₀ m (G := fun y ↦
      partitionForcing J' k x₀ m u₁.toFun y - partitionForcing J' k x₀ m u₂.toFun y)
    (hL2 J _ u₁.memL2) (hL2 J _ hℓ2) (hL2 J' _ u₂.memL2) (hL2 J' _ hℓ2)
    (MemLp.sub (hL2 J' _ u₁.memL2) (hL2 J' _ u₂.memL2)) hS
  have hsplit : (fun y ↦ ((partitionForcing J k x₀ m u₁.toFun y -
          partitionForcing J k x₀ m (fun y ↦ vecDot ξ y) y) -
        (partitionForcing J' k x₀ m u₂.toFun y -
          partitionForcing J' k x₀ m (fun y ↦ vecDot ξ y) y)) -
      ((partitionForcing J' k x₀ m u₁.toFun y - partitionForcing J' k x₀ m u₂.toFun y) -
        -S y)) = b := by
    funext y
    simp only [hbdef, hGφ]
    abel
  have hG'n : σ⁻¹ * normalizedL2On (cube x₀ m) (fun y ↦ vecNorm
      (partitionForcing J' k x₀ m u₁.toFun y - partitionForcing J' k x₀ m u₂.toFun y)) ≤
      Cw * B * (Cg * θ) := by
    have hA' := (Hw x₀ m k hkm δ'.toH1Function J' σ hσ).2.2.1
    have hbar' : (foBbar s x₀ m k δ'.toH1Function.toFun).toReal ≤ Cg * θ :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCg.le hθ0) (le_add_self.trans hc1.1)
    rw [os3_norm_forcing_sub J' k x₀ m (hint u₁) (hint u₂) hδ'f]
    refine (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg zero_le_three _)
      (foForcing_nonneg hσ.le ..))).trans (hA'.trans ?_)
    rw [mul_assoc Cw]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB' hCw.le) hbar' ENNReal.toReal_nonneg
      (mul_nonneg hCw.le hB0)
  rw [hsplit, hτS] at hqV
  have heV : foEnergy σ ν (cube x₀ m) δ.toH1Function.grad ≤ Cg * θ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCg.le hθ0)).1 (le_self_add.trans hc0.1)
  have hV1 := os3_term (foError_nonneg hτ8 σ x₀ m (η 0)) (hsmall x₀ m hcubeV) heV
    (foForcing_nonneg hσ.le ..) (hforce x₀ m _ θ le_rfl amp1.1)
  have hF0 : 0 ≤ 3 * γ' * θ := mul_nonneg (mul_nonneg zero_le_three hγ'0) hθ0
  have hCθ : 0 ≤ Cg * θ := mul_nonneg hCg.le hθ0
  have hV2 := mul_le_mul_of_nonneg_right hεV
    (add_nonneg hCθ (mul_nonneg zero_le_two hF0))
  -- the cubes of the chain
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Cg * θ * h * (1 + γ' * ς) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ mul_nonneg (mul_nonneg hCθ (Nat.cast_nonneg _))
    (add_nonneg zero_le_one (mul_nonneg hγ'0 hς0))
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 4 * (Cc * B * (Cg * vecNorm ξ * ς)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hCc.le hB0)
    (mul_nonneg (mul_nonneg hCg.le hξ0) hς0))
  have hterm : ∀ t ∈ Finset.Ioc L' (m - 2),
      foError (s / 8) σ z' t (η 0) * foEnergy σ ν (cube z' t) δ.toH1Function.grad +
          foError (s / 8) σ z' t (η 0) * (1 + foError (s / 8) σ z' t (η 0)) *
            foForcing σ s z' t (fun y ↦ partitionForcing J k x₀ m u₁.toFun y -
              partitionForcing J' k x₀ m u₁.toFun y) + foNegForcing σ z' t b ≤
        foError (s / 8) σ z' t (η 0) * (E + 2 * (3 * γ' * θ)) + R +
          2 * τ * normalizedL2On (cube z' t) (fun y ↦ vecNorm (ψ.toH1Function.grad y)) := by
    intro t ht
    have hin := h3in t ht
    have hUV : cube z' t ⊆ cube x₀ m := hin.1.2.2.2
    have hle : volume.restrict (cube z' t) ≤ volume.restrict (cube x₀ m) :=
      Measure.restrict_mono hUV le_rfl
    have he : foEnergy σ ν (cube z' t) δ.toH1Function.grad ≤ E := by
      have h' := (hc0.2.2 z' t hin (δ.toH1Function.memL2.mono_measure hle)).1
      rw [hE]
      refine le_trans (le_add_of_nonneg_left (add_nonneg ?_ (vecNorm_nonneg _))) h'
      exact mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
    have h12'' := os3_term (foError_nonneg hτ8 σ z' t (η 0)) (hsmall z' t hin.1) he
      (foForcing_nonneg hσ.le ..)
      (hforce z' t _ θ ((Finset.mem_Ioc.1 ht).2.trans (sub_le_self m zero_le_two))
        (amp1.2 z' t hin))
    have hG : ∀ I : ShellField d, σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) I).toReal ≤ B →
        σ⁻¹ * normalizedL2On (cube z' t)
            (fun y ↦ vecNorm (partitionForcing I k x₀ m φ.toFun y)) ≤
          Cc * B * (Cg * vecNorm ξ * ς) := fun I hI ↦ by
      refine (Hc x₀ m k hkm φ I σ hσ z' t hUV).1.trans ?_
      have h0 : (foB0 x₀ m k z' t φ.toFun).toReal ≤ Cg * vecNorm ξ * ς := by
        rw [hφf]
        exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hCg.le hξ0) hς0)
          (hb1.2.2.2 z' t hin).2
      rw [mul_assoc Cc σ⁻¹]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((os3_shellSize_mono hσ k I hUV).trans hI) hCc.le) h0
        ENNReal.toReal_nonneg (mul_nonneg hCc.le hB0)
    have hq := os3_negForcing_pair hσ z' t ((hL2 J _ φ.memL2).mono_measure hle)
      ((hL2 J' _ φ.memL2).mono_measure hle) (hS.mono_measure hle)
    rw [hτS] at hq
    rw [hbdef, hR]
    linarith only [h12'', hq, hG J hB, hG J' hB']
  have hsum := (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum])
  have hsum1 := mul_le_mul_of_nonneg_right hεsum
    (add_nonneg hE0 (mul_nonneg zero_le_two hF0))
  have hsum2 := mul_le_mul_of_nonneg_right hcard hR0
  -- collection
  have key : ς * (Cg * θ) + ς * (6 * γ' * θ) + 2 * (Cw * B * (Cg * θ)) +
      ς * (E + 6 * γ' * θ) + (j + 1) * h * R ≤
      A * (B * vecNorm ξ * h * γ' * (1 + γ' * ς) * (ς + B)) := by
    rw [hE, hR, hθ, hA]
    exact os3_collect hCg.le hCw.le hCc.le hK0.le hB0 hξ0 hς0 hγ'1 hh1r (Nat.cast_nonneg j)
  have hM0 : 0 ≤ B * vecNorm ξ * h * γ' * (1 + γ' * ς) * (ς + B) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 hξ0)
      (Nat.cast_nonneg _)) hγ'0) (add_nonneg zero_le_one (mul_nonneg hγ'0 hς0)))
      (add_nonneg hς0 hB0)
  have hQ : 0 ≤ foNegForcing σ x₀ m (partitionForcing J k x₀ m u₁.toFun) +
      foNegForcing σ x₀ m (partitionForcing J k x₀ m fun y ↦ vecDot ξ y) +
      foNegForcing σ x₀ m (partitionForcing J' k x₀ m u₂.toFun) +
      foNegForcing σ x₀ m (partitionForcing J' k x₀ m fun y ↦ vecDot ξ y) :=
    add_nonneg (add_nonneg (add_nonneg (foNegForcing_nonneg hσ.le ..)
      (foNegForcing_nonneg hσ.le ..)) (foNegForcing_nonneg hσ.le ..))
      (foNegForcing_nonneg hσ.le ..)
  have hnV0 : 0 ≤ normalizedL2On (cube x₀ m) (fun y ↦ vecNorm (ψ.toH1Function.grad y)) :=
    normalizedL2On_nonneg _ _
  have hnsum : 0 ≤ ∑ t ∈ Finset.Ioc L' (m - 2),
      normalizedL2On (cube z' t) (fun y ↦ vecNorm (ψ.toH1Function.grad y)) :=
    Finset.sum_nonneg fun t _ ↦ normalizedL2On_nonneg _ _
  have f1 := mul_nonneg hA0.le hQ
  have f2 := mul_nonneg hA0.le (mul_nonneg hτ0 (add_nonneg hnV0 hnsum))
  linarith only [hV1, hV2, hqV, hG'n, hsum, hsum1, hsum2, key, f1, f2, hQ, hM0,
    mul_nonneg hτ0 (add_nonneg hnV0 hnsum)]

end AnomalousScaling.FirstOrder
