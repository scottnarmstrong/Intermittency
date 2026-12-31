module

public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Chain.Chain
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.LocalStability.Modified34.Cube
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.Defs.Sigma
import Algsuperdiff.Section3.Provider.Base.AnnealedPlateau
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.OscillationNestedTransport
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The oscillation on the collar cube

Step 2 of the proof of AZ Lemma `l.loc.collar` (`sections/12-local-stability.tex:431-443`): a
solution `F` of the equation of `a_L` on `W = z + □_L`, with forcing `g` of size at most `Δ`,
has `M(U_{L^♯}; F) ≤ C (M(W; F) + Δ)` when all the errors `e_l = ℰ_{1/32}(U_l; L)`,
`L^♯ ≤ l < L`, are at most `t ≤ c_a / (L - L^♯)` (Lemma `l.loc.chain`); otherwise volume
comparison gives the cap `3^{(1+d/2)(L - L^♯)} M(W; F)`, counted once for each `l` with
`e_l > t`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `∑_{k ≥ 1} 3^{-k/2}`, cut at `n` terms. -/
private theorem collar_sum_le_two (l₀ L : ℤ) {a : ℝ} (ha : 1 / 2 ≤ a) :
    ∑ l ∈ Finset.Icc l₀ (L - 1), (3 : ℝ) ^ (-(a * ((L - l : ℤ) : ℝ))) ≤ 2 := by
  have hr : (3 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 5 := by
    rw [Real.rpow_neg zero_le_three, ← Real.sqrt_eq_rpow]
    have h : (5 / 3 : ℝ) ≤ √3 := by
      rw [Real.le_sqrt (by norm_num) zero_le_three]
      norm_num
    exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  set f : ℤ → ℝ := fun l ↦ (3 : ℝ) ^ (-(a * ((L - l : ℤ) : ℝ))) with hf
  have hind : ∀ n : ℕ, ∑ l ∈ Finset.Icc (L - n) (L - 1), f l ≤ 3 / 2 * (1 - (3 / 5) ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega)]
      norm_num
    | succ n ih =>
      have hins : Finset.Icc (L - ((n + 1 : ℕ) : ℤ)) (L - 1) =
          insert (L - ((n + 1 : ℕ) : ℤ)) (Finset.Icc (L - n) (L - 1)) := by
        ext l
        simp only [Finset.mem_insert, Finset.mem_Icc]
        push_cast
        omega
      have hnot : L - ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (L - n) (L - 1) := by
        rw [Finset.mem_Icc]
        push_cast
        omega
      have hterm : f (L - ((n + 1 : ℕ) : ℤ)) ≤ (3 / 5) ^ (n + 1) := by
        have he : L - (L - ((n + 1 : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ) := by omega
        simp only [hf, he, Int.cast_natCast]
        rw [← neg_mul, Real.rpow_mul_natCast zero_le_three]
        refine pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) ?_ _
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ha])).trans hr
      rw [hins, Finset.sum_insert hnot]
      refine (add_le_add hterm ih).trans_eq ?_
      rw [pow_succ]
      ring
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc
    (show L - ((L - l₀).toNat : ℤ) ≤ l₀ by omega) le_rfl)
    fun l _ _ ↦ Real.rpow_nonneg zero_le_three _).trans ((hind _).trans ?_)
  have h0 : (0 : ℝ) ≤ (3 / 5) ^ (L - l₀).toNat := by positivity
  linarith only [h0]

theorem exists_collar_chain_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ ca K γ₀ : ℝ, 0 < ca ∧ ca ≤ 1 ∧ 1 ≤ K ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (z z' : Vec d) (L' L : ℤ), farOffset d + 3 ≤ L - L' → z' ∈ cube z (L - 2) →
      ∀ (ω : ℤ → ShellField d) (g : Vec d → Vec d), MemVectorL2 (cube z L) g →
      ∀ F : H1Function (cube z L),
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z L) F g →
      ∀ Δ : ℝ≥0∞,
        (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ cube z L →
          sizeDelta (sigmaBar M) l (cube x l) g ≤
            Δ * ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((L - l : ℤ) : ℝ))))) →
      ∀ t : ℝ, t * ((L - farScale d L' : ℤ) : ℝ) ≤ ca →
        ENNReal.ofReal (cubeOscillation (cube z' (farScale d L')) (farScale d L') F) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (cubeOscillation (cube z L) L F) + Δ) +
            ∑ l ∈ Finset.Icc (farScale d L') (L - 1),
              if t < TwoLevel.cubeError M (1 / 32) z' l L ω then
                ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((L - farScale d L' : ℤ) : ℝ))) *
                  ENNReal.ofReal (cubeOscillation (cube z L) L F)
              else 0 := by
  obtain ⟨ca, Cc, _, hca, hca1, hCc, hchain⟩ := exists_loc_chain d hd
  obtain ⟨Cf, hCf, hfrac⟩ := fracSeminorm_le_holderHalfSeminorm d
  obtain ⟨_, γs, _, hγs, hroot⟩ := Root.sigmaBar_root_bounds d hc
  set A : ℝ := (3 : ℝ) ^ (1 + (d : ℝ) / 2) with hA
  have hexp : (0 : ℝ) ≤ 1 + (d : ℝ) / 2 := by positivity
  have hA1 : 1 ≤ A := Real.one_le_rpow (by norm_num) hexp
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  set K : ℝ := max 1 (Cc * (A + 2 * Cf)) with hK
  refine ⟨ca, K, min γs (1 / 256), hca, hca1, le_max_left _ _, lt_min hγs (by norm_num), ?_⟩
  intro γ M hM hγ z z' L' L hgap hz ω g hg F heq Δ hΔ t ht
  have hγM : M.gamma = γ := hM.1
  have hγ256 : γ ≤ 1 / 256 := hγ.trans (min_le_right _ _)
  set l₀ := farScale d L' with hl₀
  have hl : l₀ < L - 1 := by
    rw [hl₀]
    unfold farScale
    omega
  set MW := cubeOscillation (cube z L) L F with hMW
  have hMW0 : 0 ≤ MW := mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
  have htop : cube z' (L - 1) ⊆ cube z L := loc_far_top_subset_child hz
  have hFL : MemLp F.toFun 2 (volume.restrict (cube z L)) := F.memL2
  have hFtop : MemLp F.toFun 2 (volume.restrict (cube z' (L - 1))) :=
    hFL.mono_measure (Measure.restrict_mono htop le_rfl)
  have h1 : cubeOscillation (cube z' (L - 1)) (L - 1) F ≤ A * MW := by
    refine (collar_cubeOscillation_le htop hFL).trans_eq ?_
    rw [hA, hMW]
    congr 2
    push_cast
    ring
  by_cases hbad : ∃ l ∈ Finset.Icc l₀ (L - 1), t < TwoLevel.cubeError M (1 / 32) z' l L ω
  · -- the cap
    obtain ⟨l, hlmem, hlt⟩ := hbad
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hlmem)
    rw [ite_eq_left hlt, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (collar_cubeOscillation_le (compare_cube_mono z' hl.le) hFtop).trans ?_
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_three _)).trans_eq ?_
    rw [← mul_assoc, hA, ← Real.rpow_add three_pos]
    congr 2
    push_cast
    ring
  · -- the chain
    refine le_trans ?_ le_self_add
    rcases eq_or_ne Δ ∞ with hΔtop | hΔtop
    · rw [hΔtop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2
        (zero_lt_one.trans_le (le_max_left _ _))).ne']
      exact le_top
    have hσ : ∀ k, 0 < sigmaBar M k := fun k ↦
      M.nu_pos.trans_le (Algsuperdiff.Section3.Provider.Base.annealedPlateau M k).1
    have hopen : ∀ k, IsOpen (cube z' k) := fun k ↦ (compare_cube_domain z' k).1.isOpen
    set G := F.restrict (hopen (L - 1)) htop with hG
    have hGeq : IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z' (L - 1)) G g :=
      Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
        (hopen (L - 1)) htop heq
    have hsub : ∀ k ≤ L - 1, cube z' k ⊆ cube z L := fun k hk ↦
      (compare_cube_mono z' hk).trans htop
    have hsize : ∀ k ≤ L - 1, sizeDelta (sigmaBar M) k (cube z' k) g ≤
        Δ * ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((L - k : ℤ) : ℝ)))) := fun k hk ↦
      hΔ z' k (by omega) (hsub k hk)
    have hcoef : ∀ k : ℤ, (0 : ℝ) < (sigmaBar M k)⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2) := fun k ↦
      mul_pos (inv_pos.2 (hσ k)) (Real.rpow_pos_of_pos three_pos _)
    have hhold : ∀ k ≤ L - 1, holderHalfSeminorm (cube z' k) g ≠ ∞ := fun k hk htopk ↦ by
      have h := hsize k hk
      rw [sizeDelta, htopk, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hcoef k)).ne', top_le_iff] at h
      exact ENNReal.mul_ne_top hΔtop ENNReal.ofReal_ne_top h
    have hfr : ∀ k : ℤ, fracSeminorm (1 / 8) (cube z' k) g ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ ((1 / 2 - 1 / 8) * (k : ℝ))) *
          holderHalfSeminorm (cube z' k) g := fun k ↦ by
      have h := hfrac (1 / 8) ⟨by norm_num, by norm_num⟩ 1 (one_mem _) z' k g
      rwa [compare_rotCube_one] at h
    have hfrfin : ∀ k ≤ L - 1, fracSeminorm (1 / 8) (cube z' k) g ≠ ∞ := fun k hk ↦
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hhold k hk)) (hfr k)
    set e : ℤ → ℝ := fun k ↦ homogErrorS (1 / 32) 1 z' k
      (fun x ↦ coeffField M.nu L ω x - volumeAverageMat (cube z' k) (TwoLevel.shellBand ω k L))
      (sigmaBar M k) with he
    set D : ℤ → ℝ := fun k ↦ (sigmaBar M k)⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * k) *
      (fracSeminorm (1 / 8) (cube z' k) g).toReal) with hD
    have hratio : ∀ k ∈ Finset.Ico l₀ (L - 1),
        sigmaBar M k / sigmaBar M (k + 1) ∈ Set.Icc (1 / 3 : ℝ) 3 := fun k _ ↦ by
      obtain ⟨-, hup, hlow, -⟩ := hroot M hM.2.1 (hγM ▸ hγ.trans (min_le_left _ _)) k (k + 1)
        (by omega)
      change (sigmaBar M k : ℝ) ≤ 2 * sigmaBar M (k + 1) at hup
      change 2 * (sigmaBar M (k + 1) : ℝ) ≤
        4 * (3 : ℝ) ^ (M.gamma * (((k + 1 : ℤ) : ℝ) - k)) * sigmaBar M k at hlow
      have h32 : (3 : ℝ) ^ (M.gamma * (((k + 1 : ℤ) : ℝ) - k)) ≤ 3 / 2 := by
        have he1 : M.gamma * (((k + 1 : ℤ) : ℝ) - k) = M.gamma := by
          push_cast
          ring
        rw [he1]
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (show M.gamma ≤ 1 / 4 by rw [hγM]; linarith only [hγ256])).trans ?_
        have h4 : (3 : ℝ) ≤ (3 / 2) ^ (4 : ℕ) := by norm_num
        refine (Real.rpow_le_rpow zero_le_three h4 (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast_mul (by norm_num)]
        norm_num
      have h2 := mul_le_mul_of_nonneg_right h32 (hσ k).le
      rw [Set.mem_Icc, le_div_iff₀ (hσ _), div_le_iff₀ (hσ _)]
      constructor <;> linarith only [hup, hlow, h2, hσ k, hσ (k + 1)]
    have hmain := (hchain z' l₀ (L - 1) hl (coeffField M.nu L ω)
      (coeffField_isUniformlyElliptic M.nu_pos L ω
        (compare_cube_domain z' (L - 1)).1.isBoundedDomain.isBounded)
      G (sigmaBar M) (fun k ↦ volumeAverageMat (cube z' k) (TwoLevel.shellBand ω k L))
      (fun _ ↦ g) (fun k _ ↦ hσ k) hratio (fun k _ ↦ modified_centre_skew ω k L _)
      (fun k hk ↦ Algsuperdiff.Section3.Provider.Diffusivity.Corrector.memVectorL2_mono
        (hsub k (Finset.mem_Icc.1 hk).2) hg)
      (fun k hk ↦ hfrfin k (Finset.mem_Icc.1 hk).2)
      (fun k _ hk ↦ Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
        (hopen k) (compare_cube_mono z' hk) hGeq) e D (fun _ ↦ rfl) (fun _ ↦ rfl)).2
    have hsume : ∑ k ∈ Finset.Icc l₀ (L - 1), e k ≤ ca := by
      have hle : ∀ k ∈ Finset.Icc l₀ (L - 1), e k ≤ t := fun k hk ↦ by
        refine le_of_not_gt fun h ↦ hbad ⟨k, hk, h.trans_eq ?_⟩
        have hkL : k ≤ L := (Finset.mem_Icc.1 hk).2.trans (by omega)
        unfold TwoLevel.cubeError
        simp only [he, ite_eq_left hkL, min_eq_left hkL]
      refine (Finset.sum_le_sum hle).trans (le_of_eq_of_le ?_ ht)
      have hcard : ((L - 1 + 1 - l₀).toNat : ℤ) = L - l₀ := by omega
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast hcard
    have hDle : ∀ k ∈ Finset.Icc l₀ (L - 1),
        D k ≤ Cf * Δ.toReal * (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - k : ℤ) : ℝ))) := fun k hk ↦ by
      have hk' := (Finset.mem_Icc.1 hk).2
      have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - k : ℤ) : ℝ))) :=
        Real.rpow_nonneg zero_le_three _
      have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top hΔtop ENNReal.ofReal_ne_top)
        (hsize k hk')
      rw [sizeDelta, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hcoef k).le,
        ENNReal.toReal_ofReal h3] at hs
      have hf := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hhold k hk'))
        (hfr k)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (mul_nonneg hCf.le (Real.rpow_nonneg zero_le_three _))] at hf
      have hpow : (3 : ℝ) ^ ((1 / 8 : ℝ) * k) * (3 : ℝ) ^ ((1 / 2 - 1 / 8) * (k : ℝ)) =
          (3 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_add three_pos]
        congr 1
        ring
      calc D k ≤ (sigmaBar M k)⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * k) *
            (Cf * (3 : ℝ) ^ ((1 / 2 - 1 / 8) * (k : ℝ)) *
              (holderHalfSeminorm (cube z' k) g).toReal)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
              (Real.rpow_nonneg zero_le_three _)) (inv_nonneg.2 (hσ k).le)
        _ = Cf * ((sigmaBar M k)⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2) *
              (holderHalfSeminorm (cube z' k) g).toReal) := by
            rw [← hpow]
            ring
        _ ≤ Cf * (Δ.toReal * (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - k : ℤ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hs hCf.le
        _ = _ := by ring
    have hsumD : ∑ k ∈ Finset.Icc l₀ (L - 1), D k ≤ 2 * Cf * Δ.toReal := by
      refine (Finset.sum_le_sum hDle).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (collar_sum_le_two l₀ L (by linarith only [hγ256]))
        (mul_nonneg hCf.le ENNReal.toReal_nonneg)).trans_eq ?_
      ring
    have hfinal := (hmain hsume).trans (mul_le_mul_of_nonneg_left (add_le_add h1 hsumD) hCc.le)
    have hreal : cubeOscillation (cube z' l₀) l₀ F ≤ K * (MW + Δ.toReal) := by
      refine (show cubeOscillation (cube z' l₀) l₀ F ≤ Cc * (A * MW + 2 * Cf * Δ.toReal) from
        hfinal).trans ?_
      have h2 : A * MW + 2 * Cf * Δ.toReal ≤ (A + 2 * Cf) * (MW + Δ.toReal) := by
        have h3 := mul_nonneg hA0 (ENNReal.toReal_nonneg (a := Δ))
        have h4 := mul_nonneg hCf.le hMW0
        linarith only [h3, h4]
      refine (mul_le_mul_of_nonneg_left h2 hCc.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg hMW0 ENNReal.toReal_nonneg)
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _)),
      ENNReal.ofReal_add hMW0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΔtop]

end AnomalousScaling.LocalStability
