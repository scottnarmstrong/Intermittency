module

public import QuenchedIntermittency.Separation.Growth.Errors.Prefix
public import QuenchedIntermittency.Separation.Growth.Errors.Poisson
import QuenchedIntermittency.Separation.Growth.Errors.ActiveComparison
import QuenchedIntermittency.Separation.Growth.Errors.ActiveReadout
import QuenchedIntermittency.Separation.Growth.Errors.ActiveDrift
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.ExpA.Far

/-! # Comparison and affine fit across one active shift -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder

namespace QuenchedIntermittency.Separation

private theorem qigrowA_shift_sum_skew {d : ℕ} (γ K : ℝ) (f : ShellField d) (I : Finset ℤ) (x : Vec d) :
    matTranspose (qigrowA_shiftSum γ f K I x) = -qigrowA_shiftSum γ f K I x := by
  ext i j
  simp only [qigrowA_shiftSum, matTranspose, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (qicm_shellShift γ f K I k).skew_entry x j i

/-- Subtracting the background mean on the observation cube preserves the
equation on its parent. The two full errors use further constant skew
subtractions, one for each of the two cubes. -/
theorem qigrowA_active_fields {d : ℕ} [NeZero d]
    (M : ABKModel d) (ω : ℤ → ShellField d) (m l : ℤ) (hl : l + 2 ≤ m)
    (γ K : ℝ) (f : ShellField d) (I : Finset ℤ)
    (u : H1Function (cube (0 : Vec d) m))
    (hu : IsDivFormWeakSolutionOn
      (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) (cube 0 m) u 0) :
    let U := cube (0 : Vec d) (l + 2)
    let v := u.restrict (cube_isDomain 0 (l + 2)).1 (compare_cube_mono 0 hl)
    let a := fun x ↦ qibTilde M.nu ω m l x + qigrowA_shiftSum γ f K I x
    IsUniformlyElliptic U a ∧ IsDivFormWeakSolutionOn a U v 0 ∧
      (∀ x, symmPart (a x) = M.nu • (1 : Mat d)) ∧
      ∀ r ≤ m, ∃ H : Mat d, matTranspose H = -H ∧
        homogErrorS (1 / 64) 1 0 r (fun x ↦ a x - H) (sigmaBar M r) =
          qigrowA_error M ω m r γ f K I := by
  intro U v a
  let G (r : ℤ) := volumeAverageMat (cube (0 : Vec d) r)
    (fun z ↦ coeffField M.nu m ω z - coeffField M.nu r ω z)
  have hG (r : ℤ) (hr : r ≤ m) : (G r).transpose = -(G r) := by
    simpa only [rootCutoffShift, G, ite_eq_left hr, compare_rotCube_one, matTranspose] using
      rootCutoffShift_isSkew M.nu (1 : Mat d) 0 r m ω
  have hGl := hG l (by omega)
  have hshift : a = fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x - G l := by
    funext x
    change coeffField M.nu m ω x - G l + _ = _
    abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := qigrowA_shifted_elliptic M.nu M.nu_pos ω l m γ f K I 1 (one_mem _) 0 (l + 2)
    rwa [compare_rotCube_one] at h
  · rw [hshift]
    exact isDivFormWeakSolutionOn_sub_const_of_skew hGl
      (isDivFormWeakSolutionOn_restrict (cube_isDomain 0 (l + 2)).1 (compare_cube_mono 0 hl) hu)
  · intro x
    rw [hshift, symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_sub,
      Matrix.transpose_add, hGl,
      show (qigrowA_shiftSum γ f K I x).transpose = -_ from qigrowA_shift_sum_skew γ K f I x,
      show coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x - G l +
        ((coeffField M.nu m ω x).transpose + -qigrowA_shiftSum γ f K I x - -G l) =
          coeffField M.nu m ω x + (coeffField M.nu m ω x).transpose by abel]
    have hs := osa_symmPart_coeffField M.nu m ω x
    rw [symmPart_eq_smul_add_transpose, matTranspose] at hs
    exact hs
  · intro r hr
    let P := volumeAverageMat (cube (0 : Vec d) r) (qigrowA_shiftSum γ f K (I.filter (r < ·)))
    have hP := (qigrowA_partition_fields M ω m r γ f K
      (I := ∅) (J := I.filter (r < ·)) (by simp)).2.2.2
    change matTranspose P = -P at hP
    refine ⟨G r - G l + P, ?_, ?_⟩
    · change (G r - G l + P).transpose = _
      rw [Matrix.transpose_add, Matrix.transpose_sub,
        hG r hr, hGl, show P.transpose = -P from hP]
      abel
    · unfold qigrowA_error
      congr 1
      funext x
      change coeffField M.nu m ω x - G l + qigrowA_shiftSum γ f K I x -
        (G r - G l + P) = coeffField M.nu m ω x - G r + qigrowA_shiftSum γ f K I x - P
      abel

/-- Step 2 for one shell, a prefix and outer shifts. The remainder is
bounded before applying the inner volume factor, which depends on the
observation length and readout depth alone. -/
theorem qigrowA_active_shell {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar C_f Q : ℝ}
    (hcstar : 0 < cstar) (hCf : 0 < C_f) (hQ : 0 < Q) :
    ∃ C γd : ℝ, 0 < C ∧ 0 < γd ∧
      ∀ (L J : ℤ) (_hL : 1 ≤ L) (_hJ : 2 ≤ J),
      ∃ C_J δ : ℝ, 0 < C_J ∧ 0 < δ ∧
      ∀ (Ds k m r₀ : ℤ), L ≤ Ds → ∀ (_hm : k + L + 2 ≤ m),
      ∀ (P O : Finset ℤ), k ∉ P → k ∉ O → Disjoint P O → (∀ q ∈ O, k + Ds ≤ q) →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γd →
      ∀ K > 0, K * Real.sqrt γ ≤ δ →
      ∀ (ω : ℤ → ShellField d) (f : ShellField d), (∀ y, shellWeight 0 f y ≤ C_f) →
      let X := K * Real.sqrt γ
      let l := L + k
      let r := -J + k
      let σ := sigmaBar M l
      let η := K * (3 : ℝ) ^ (γ * (k : ℝ)) / σ
      η ≤ Q * X → sigmaBar M (l + 2) ≤ 2 * σ →
      let I := P ∪ ({k} ∪ O)
      let E := qigrowA_prefixError M ω m l γ f K P
      E ≤ 1 → qigrowA_error M ω m l γ f K I ≤ 1 → qigrowA_error M ω m (l + 2) γ f K I ≤ 1 →
      ∀ (u : H1Function (cube (0 : Vec d) m)),
      IsDivFormWeakSolutionOn (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x)
        (cube 0 m) u 0 →
      ∀ (e : Vec d), vecNorm e = 1 →
      let U := cube (0 : Vec d) (l + 2)
      let W := cube (0 : Vec d) l
      let V := cube (0 : Vec d) r
      let up := u.restrict (cube_isDomain 0 (l + 2)).1 (compare_cube_mono 0 (by omega))
      let v := up.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (by omega))
      let vi := v.restrict (cube_isDomain 0 r).1 (compare_cube_mono 0 (by omega))
      let ξ := affineSlope W (cube_isDomain 0 l) (v.memL2.toLp v.toFun)
      let α := vecDot e ξ
      let dj := affineExcessScaled (l + 2) U up.toFun / α
      0 < α → vecNorm (ξ - α • e) ≤ α / 4 → dj ≤ X → X ≤ 1 →
      ∀ (D : Mat d) (w : H10Function (cube (0 : Vec d) L)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube 0 L) w.toH1Function
        (fun x ↦ matVecMul (f x) ξ) →
      let p := (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2))
      let q := (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)
      cubeOscillation (cube 0 L) L w.toH1Function.toFun ≤ C_f * p * vecNorm ξ →
      let w₀ := w.toH1Function.restrict (cube_isDomain 0 (-J)).1 (compare_cube_mono 0 (by omega))
      vecNorm (affineSlope (cube 0 (-J)) (cube_isDomain 0 (-J)) (w₀.memL2.toLp w₀.toFun) -
        matVecMul D ξ) + affineExcessScaled (-J) (cube 0 (-J)) w₀.toFun ≤ C_f * q * vecNorm ξ →
      ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ C_J * (E + X ^ 2 + (3 : ℝ) ^ (-(Ds : ℝ) / 2) * X) ∧
        vecNorm (affineSlope V (cube_isDomain 0 r) (vi.memL2.toLp vi.toFun) -
          (ξ + η • matVecMul D ξ)) + affineExcessScaled r V vi.toFun ≤
            (C * dj + C * X * (p + q) + C_J * ε) * α := by
  obtain ⟨Cd, γd, hCd, hγd, hDrift⟩ := qigrowA_active_drift d hcstar hCf
  obtain ⟨Ce, hCe, hCompare⟩ := qigrowA_active_comparison d hd
  obtain ⟨Cr, hCr, hRead⟩ := qigrowA_active_readout d
  let Q' := (5 / 4 : ℝ) * Q * C_f
  have hQ' : 0 ≤ Q' := by dsimp only [Q']; positivity
  let C := (1 + Cr) * (1 + Q')
  refine ⟨C, γd, by dsimp only [C]; positivity, hγd, ?_⟩
  intro L J hL hJ
  let G := Cd * (3 : ℝ) ^ (2 * (L.toNat : ℝ))
  let B₀ := Cd * (3 : ℝ) ^ ((L : ℝ) / 2)
  let R := (3 : ℝ) ^ (L + J) * Real.sqrt (((3 : ℝ) ^ (L + J)) ^ d)
  let CJ := Ce * (1 + G + B₀) + Cr + 15 * R
  have hG : 0 < G := by dsimp only [G]; positivity
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  refine ⟨CJ, G⁻¹, by dsimp only [CJ]; positivity, inv_pos.mpr hG, ?_⟩
  intro Ds k m r₀ hspace hm P O hkP hkO hPO hO γ M hM hγ K hK hδ ω f hf X l r σ η hηX hratio
    I E hE he hep u hu e he₁ U W V up v vi ξ α dj hα hcone hdj hX₁ D w hw p q hwOsc w₀ hwFit
  have hX : 0 ≤ X := mul_nonneg hK.le (Real.sqrt_nonneg _)
  have hσ : 0 < σ := (Annealed.sigmaBar M l).2
  have hη : 0 < η := div_pos (mul_pos hK (Real.rpow_pos_of_pos three_pos _)) hσ
  have hξ : vecNorm ξ ≤ (5 / 4 : ℝ) * α := by
    have hh := chain_vecNorm_add_le (ξ - α • e) (α • e)
    rw [sub_add_cancel, chain_vecNorm_smul, abs_of_pos hα, he₁, mul_one] at hh
    linarith only [hh, hcone]
  obtain ⟨aFull, huFull, hsym, hcent⟩ := qigrowA_active_fields M ω m l (by dsimp only [l]; omega) γ K f I u hu
  obtain ⟨H, hH, hEH⟩ := hcent l (by dsimp only [l]; omega)
  obtain ⟨Hp, hHp, hEHp⟩ := hcent (l + 2) (by dsimp only [l]; omega)
  let a := fun x ↦ qibTilde M.nu ω m l x + qigrowA_shiftSum γ f K P x
  let F := qigrowA_shiftSum γ f K {k}
  let Fout := qigrowA_shiftSum γ f K O
  have hpart : Disjoint P ({k} ∪ O) :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_right.mpr hkP, hPO⟩
  have hsum : qigrowA_shiftSum γ f K ({k} ∪ O) = fun x ↦ F x + Fout x :=
    qigrowA_union_shift (Finset.disjoint_singleton_left.mpr hkO)
  have hfull : (fun x ↦ qibTilde M.nu ω m l x + qigrowA_shiftSum γ f K I x) =
      fun x ↦ a x + (F x + Fout x) := by
    simp only [I, qigrowA_union_shift hpart, hsum, a, add_assoc]
  rw [hfull] at aFull huFull hsym hEH hEHp
  have ha : IsUniformlyElliptic W a := (qigrowA_partition_fields M ω m l γ f K hpart).1
  have hsmooth (I : Finset ℤ) (i j : Fin d) : ContDiff ℝ 2
      (fun x ↦ qigrowA_shiftSum γ f K I x i j) := by
    open scoped Matrix.Norms.Elementwise in
    exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp
      (ContDiff.sum (s := I) fun k _ ↦ (qicm_shellShift γ f K I k).contDiff_two)
  have hcast : l - k ≤ L.toNat := by rw [Int.toNat_of_nonneg (by omega)]; dsimp only [l]; omega
  have hbase : max ((k : ℝ) - l) 0 = 0 := max_eq_right (sub_nonpos.mpr (by
    exact_mod_cast (show k ≤ l by dsimp only [l]; omega)))
  have ht (i : ℤ) (hi : i ∈ {k} ∪ O) : k ≤ i := by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (Finset.mem_singleton.mp hi).ge
    · have := hO i hi
      omega
  have htail := hDrift γ M hM hγ K hK.le f hf ({k} ∪ O) l k L.toNat hcast ht
  have hsingle := hDrift γ M hM hγ K hK.le f hf {k} l k L.toNat hcast
    (fun i hi ↦ (Finset.mem_singleton.mp hi).ge)
  have hout := hDrift γ M hM hγ K hK.le f hf O l (k + Ds) 0 (by dsimp only [l]; omega) hO
  simp only [hbase, zero_div, sub_zero, hsum] at htail hsingle
  have hbudget : Cd * X * (3 : ℝ) ^ (2 * (L.toNat : ℝ)) * σ = (G * X) * σ := by
    dsimp only [G]; ring
  rw [hbudget] at htail hsingle
  let B := B₀ * ((3 : ℝ) ^ (-(Ds : ℝ) / 2) * X)
  have houter : Cd * X * (3 : ℝ) ^ (2 * ((0 : ℕ) : ℝ) - max (((k + Ds : ℤ) : ℝ) - l) 0 / 2) * σ =
      B * σ := by
    have hc : ((k + Ds : ℤ) : ℝ) - l = (Ds : ℝ) - L := by
      dsimp only [l]; push_cast; ring
    rw [hc, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hspace))]
    norm_num only [Nat.cast_zero, mul_zero, zero_sub]
    rw [show -(((Ds : ℝ) - L) / 2) = (L : ℝ) / 2 + (-(Ds : ℝ) / 2) by ring,
      Real.rpow_add three_pos]
    dsimp only [B, B₀]
    ring
  rw [houter] at hout
  obtain ⟨c, hmin⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) l) v.memL2
  let dom := (isBox_cube (0 : Vec d) l).isDomain.isSobolevRegularDomain
  let : IsFiniteMeasure (volumeMeasureOn W) := isFiniteMeasure_restrict.2
    (cube_isDomain (0 : Vec d) l).2.1.measure_lt_top.ne
  let ell := affineLiftH1 dom 0 c ξ
  have hell : ell.toFun = affineEval c ξ := by
    funext y
    rw [affineLiftH1_toFun, affineLift_eq_affineEval, vecDot_zero_right, sub_zero]
  have hellg : ell.grad = fun _ ↦ ξ := funext (affineLiftH1_grad dom 0 c ξ)
  obtain ⟨ψ, hψ, hψosc, hψfit, hψex⟩ := qigrowA_scaled_poisson L J k (by omega) γ K σ hK hσ
    f ξ {k} (Finset.mem_singleton_self _) w hw
  have hψeq : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) W ψ.toH1Function
      (fun x ↦ matVecMul (F x) ξ) := by simpa only [F, qigrowA_shiftSum, Finset.sum_singleton] using hψ
  have hGX : G * X ≤ 1 := (mul_le_mul_of_nonneg_left hδ hG.le).trans_eq (mul_inv_cancel₀ hG.ne')
  have hex : affineExcessScaled (l + 2) U up.toFun ≤ α := by
    simpa only [one_mul] using (div_le_iff₀ hα).mp (hdj.trans hX₁)
  obtain ⟨h, hharm, hrem⟩ := hCompare l a F Fout ha aFull (hsmooth {k}) (hsmooth O) (qigrowA_shift_sum_skew γ K f {k})
    (qigrowA_shift_sum_skew γ K f O) M.nu M.nu_pos (.of_forall hsym) σ hσ (sigmaBar M (l + 2)) (Annealed.sigmaBar M _).2
    hratio H Hp hH hHp (hEH.trans_le he) (hEHp.trans_le hep) hE up huFull e he₁ hα hcone hex
    c ell hell hellg hmin (G * X) B (by positivity) hGX (by dsimp only [B]; positivity)
    htail.2.1 htail.2.2 hsingle.2.1 hout.2.1 ψ.toH1Function hψeq
  let ε := (3 : ℝ) ^ (-l) * normalizedL2On W
    (fun x ↦ v.toFun x - ell.toFun x - ψ.toH1Function.toFun x - h.toFun x) / α
  have hε : 0 ≤ ε := div_nonneg
    (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)) hα.le
  have hεeq : ε * α = (3 : ℝ) ^ (-l) * normalizedL2On W
    (v - ell - ψ.toH1Function - h).toFun := by
    simp only [H1Function.sub_toFun, ε, div_mul_cancel₀ _ hα.ne']
  have hεbound : ε ≤ Ce * (E + G * X * dj + B) := (div_le_iff₀ hα).mpr hrem
  have hEn : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hB : 0 ≤ (3 : ℝ) ^ (-(Ds : ℝ) / 2) * X :=
    mul_nonneg (Real.rpow_nonneg three_pos.le _) hX
  have hεCJ : ε ≤ CJ * (E + X ^ 2 + (3 : ℝ) ^ (-(Ds : ℝ) / 2) * X) := by
    refine hεbound.trans ?_
    have hprod := mul_le_mul_of_nonneg_left hdj (mul_nonneg hG.le hX)
    have hCoeff : Ce * (1 + G + B₀) ≤ CJ := by dsimp only [CJ]; linarith only [hCr, hR]
    calc
      _ ≤ Ce * (E + G * X ^ 2 + B₀ * ((3 : ℝ) ^ (-(Ds : ℝ) / 2) * X)) := by
        apply mul_le_mul_of_nonneg_left _ hCe.le
        dsimp only [B]
        nlinarith only [hprod]
      _ ≤ Ce * (1 + G + B₀) * (E + X ^ 2 + (3 : ℝ) ^ (-(Ds : ℝ) / 2) * X) := by
        rw [mul_assoc Ce (1 + G + B₀)]
        apply mul_le_mul_of_nonneg_left _ hCe.le
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add
          (le_mul_of_one_le_left hEn (by linarith only [hG, hB₀]))
          (mul_le_mul_of_nonneg_right (by linarith only [hB₀]) (sq_nonneg X)))
          (mul_le_mul_of_nonneg_right (by linarith only [hG]) hB)
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (add_nonneg (add_nonneg hEn (sq_nonneg X)) hB)
  refine ⟨ε, hε, hεCJ, ?_⟩
  let ψi := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) r).1
    (compare_cube_mono 0 (by dsimp only [r, l]; omega))
  have hfit : vecNorm (affineSlope V (cube_isDomain 0 r) (ψi.memL2.toLp ψi.toFun) -
      η • matVecMul D ξ) + affineExcessScaled r V ψi.toFun ≤ η * (C_f * q * vecNorm ξ) := by
    change affineSlope V _ (ψi.memL2.toLp ψi.toFun) = _ at hψfit
    change affineExcessScaled r V ψi.toFun = _ at hψex
    rw [hψfit, hψex, ← smul_sub, chain_vecNorm_smul, abs_of_pos hη, ← mul_add]
    exact mul_le_mul_of_nonneg_left hwFit hη.le
  have ho : cubeOscillation W l ψ.toH1Function.toFun ≤ η * (C_f * p * vecNorm ξ) :=
    hψosc.trans_le (mul_le_mul_of_nonneg_left hwOsc hη.le)
  have hp : 0 ≤ p := Real.rpow_nonneg three_pos.le _
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hscale : l - r = L + J := by dsimp only [l, r]; omega
  have hread := hRead l r (by dsimp only [l, r]; omega) up ell ψ.toH1Function h c ξ
    (η • matVecMul D ξ) hell hmin hharm
  rw [hscale, ← hεeq] at hread
  change _ ≤ _ + Cr * (affineExcessScaled (l + 2) U up.toFun + _) + (Cr + 15 * R) * (ε * α) at hread
  have hdα : dj * α = affineExcessScaled (l + 2) U up.toFun := div_mul_cancel₀ _ hα.ne'
  have hd₀ : 0 ≤ dj := div_nonneg
    (mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)) hα.le
  have hcoef : Cr + 15 * R ≤ CJ := by dsimp only [CJ]; linarith only [mul_nonneg hCe.le (by positivity : 0 ≤ 1 + G + B₀)]
  have heψ (z : ℝ) (hz : 0 ≤ z) :
      η * (C_f * z * vecNorm ξ) ≤ ((5 / 4 : ℝ) * Q * C_f) * (X * z * α) := by
    calc
      _ ≤ (Q * X) * (C_f * z * ((5 / 4 : ℝ) * α)) :=
        mul_le_mul hηX (mul_le_mul_of_nonneg_left hξ (mul_nonneg hCf.le hz))
          (mul_nonneg (mul_nonneg hCf.le hz) (vecNorm_nonneg _)) (mul_nonneg hQ.le hX)
      _ = _ := by ring
  refine hread.trans ((add_le_add (add_le_add (hfit.trans (heψ q hq))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ho.trans (heψ p hp))) hCr.le))
      (mul_le_mul_of_nonneg_right hcoef (mul_nonneg hε hα.le))).trans ?_)
  rw [← hdα]
  have hCdj : Cr ≤ C := by dsimp only [C]; nlinarith only [hQ', mul_nonneg hCr.le hQ']
  have hCp : Cr * Q' ≤ C := by dsimp only [C]; nlinarith only [hCr.le, hQ']
  have hCq : Q' ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hCr.le hQ', hCr.le]
  have hdp := mul_le_mul_of_nonneg_right hCdj (mul_nonneg hd₀ hα.le)
  have hpp := mul_le_mul_of_nonneg_right hCp (mul_nonneg (mul_nonneg hX hp) hα.le)
  have hqq := mul_le_mul_of_nonneg_right hCq (mul_nonneg (mul_nonneg hX hq) hα.le)
  change Q' * (X * q * α) + Cr * (dj * α + Q' * (X * p * α)) + CJ * (ε * α) ≤ _
  calc
    _ = Cr * (dj * α) + Cr * Q' * (X * p * α) + Q' * (X * q * α) + CJ * (ε * α) := by ring
    _ ≤ C * (dj * α) + C * (X * p * α) + C * (X * q * α) + CJ * (ε * α) :=
      add_le_add (add_le_add (add_le_add hdp hpp) hqq) le_rfl
    _ = _ := by ring

end QuenchedIntermittency.Separation
