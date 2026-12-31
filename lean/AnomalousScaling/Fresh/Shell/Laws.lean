module

public import AnomalousScaling.Fresh.Shell.Stationary
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Shell.Dilation
import AnomalousScaling.Prelim.Shell.ScaleLaw

/-!
# The laws of the stationary one-shell matrix

AZ Lemma 6.1(c), `06-fresh.tex:53`, `71` and `73`: the law of `Ψ_k(x)` does not depend on `x`,
and `Ψ_k(0)` has the law of `3^{γk} Ψ_0(0)` and of `R Ψ_k(0) Rᵗ` for `R ∈ O(d)`. The identity
`tr Ψ_k(0) = 0` is `ae_trace_oneShellStationary`.
-/

public section

open MeasureTheory Filter Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ}

private theorem isConvexDomain_oneShellBall (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpenBoundedConvexDomain (euclideanBall x ρ) := by
  refine ⟨(isDomain_oneShellBall x hρ).1, ?_, convex_euclideanBall x ρ⟩
  obtain ⟨C, hC⟩ := (isDomain_oneShellBall x hρ).2.1.exists_norm_le
  exact ⟨max C 1, lt_max_of_lt_right one_pos,
    fun y hy i ↦ (norm_le_pi_norm y i).trans ((hC y hy).trans (le_max_left _ _))⟩

private theorem oneShell_mulVec_conj (A B C : Mat d) (ξ : Vec d) :
    matVecMul (A * B * C) ξ = matVecMul A (matVecMul B (matVecMul C ξ)) := by
  change (A * B * C).mulVec ξ = A.mulVec (B.mulVec (C.mulVec ξ))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

variable [NeZero d]

/-- The solution map commutes with rigid motions. -/
theorem oneShellMatrix_shellPull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) {U V : Set (Vec d)} (hUc : IsOpenBoundedConvexDomain U)
    (hVc : IsOpenBoundedConvexDomain V) (hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hC : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (j : ShellField d) {x : Vec d}
    (hx : x ∈ V) :
    oneShellMatrix hC (shellPull R y j) x =
      matTranspose R * oneShellMatrix hU j (matVecMul R (x + y)) * R := by
  refine Matrix.ext_of_mulVec_single fun m ↦ ?_
  generalize (Pi.single m 1 : Vec d) = ξ
  have hmp := measurePreserving_cubeMotion hR y hV
  let g := hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j (matVecMul R ξ))
  let g' := hilbertVectorL2ToVectorL2 (oneShellForcing hC.2.1 (shellPull R y j) ξ)
  have hg : g =ᵐ[volume.restrict U] fun z ↦ matVecMul (j z) (matVecMul R ξ) := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j (matVecMul R ξ)),
      coeFn_oneShellForcing hU.2.1 j (matVecMul R ξ)] with z h1 h2
    simp only [g, h1, h2, HilbertVec.toVec_ofVec]
  have hg' : g' =ᵐ[volume.restrict V] fun z ↦ matVecMul (shellPull R y j z) ξ := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2
        (oneShellForcing hC.2.1 (shellPull R y j) ξ),
      coeFn_oneShellForcing hC.2.1 (shellPull R y j) ξ] with z h1 h2
    simp only [g', h1, h2, HilbertVec.toVec_ofVec]
  have hgg : ∀ᵐ z ∂volume.restrict V, g' z = rigidPullVec R y g z := by
    filter_upwards [hg', hmp.quasiMeasurePreserving.ae hg] with z h1 h2
    rw [h1, rigidPullVec, h2, shellPull_apply]
    exact oneShell_mulVec_conj (matTranspose R) _ R ξ
  have h1 : rigidPull R y (fun _ ↦ (1 : Mat d)) = fun _ ↦ 1 := by
    funext z
    rw [rigidPull, Matrix.mul_one, orthogonal_transpose_mul hR]
  have ha' : IsUniformlyElliptic V (rigidPull R y fun _ ↦ 1) := by
    rw [h1]
    exact isUniformlyElliptic_one V
  have h := (solution_rigidPull hR y hUc hVc hV hU hC (isUniformlyElliptic_one U) ha' 0 g g'
    hgg).2
  rw [show matVecMul (matTranspose R) 0 = 0 from Matrix.mulVec_zero _] at h
  have hgrad (b : CoeffField d) (hb : IsUniformlyElliptic V b) (e : b = fun _ ↦ 1) :
      solutionGrad V hC b hb 0 g' =ᵐ[volume.restrict V]
        fun z ↦ (oneShellGrad hC (shellPull R y j) ξ z).toVec := by
    subst e
    exact solutionGrad_oneShell_ae hC hb _ _ _ hg'
  have hae : (fun z ↦ matVecMul (matTranspose R) (matVecMul
        (oneShellMatrix hU j (matVecMul R (z + y))) (matVecMul R ξ))) =ᵐ[volume.restrict V]
      fun z ↦ (oneShellGrad hC (shellPull R y j) ξ z).toVec := by
    filter_upwards [h, hgrad _ ha' h1,
      hmp.quasiMeasurePreserving.ae (solutionGrad_oneShell_ae hU (isUniformlyElliptic_one U) j
        (matVecMul R ξ) g hg),
      hmp.quasiMeasurePreserving.ae (oneShellMatrix_mulVec_ae hU j (matVecMul R ξ))]
      with z e1 e2 e3 e4
    rw [← e2, e1, e3, e4]
  have hcont : ContinuousOn (fun z ↦ matVecMul (matTranspose R) (matVecMul
      (oneShellMatrix hU j (matVecMul R (z + y))) (matVecMul R ξ))) V := by
    refine (Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn
      ((continuousOn_oneShellMatrix_mulVec hU j (matVecMul R ξ)).comp
        (Continuous.matrix_mulVec continuous_const
          (continuous_id.add continuous_const)).continuousOn fun z hz ↦ ?_)
    rw [hV] at hz
    exact hz
  refine (oneShellMatrix_mulVec_eqOn hC (shellPull R y j) ξ hcont hae hx).trans ?_
  exact (oneShell_mulVec_conj (matTranspose R) _ R ξ).symm

omit [NeZero d] in
private theorem oneShellBall_preimage {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (ρ : ℝ) :
    euclideanBall 0 ρ = (fun z ↦ matVecMul R (z + y)) ⁻¹' euclideanBall (matVecMul R y) ρ := by
  ext z
  have h : vecNormSq (matVecMul R z) = vecNormSq z := by
    change R.mulVec z ⬝ᵥ R.mulVec z = z ⬝ᵥ z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      show R.transpose * R = 1 from orthogonal_transpose_mul hR, Matrix.one_mulVec]
  change vecNormSq (z - 0) < ρ ^ 2 ↔ vecNormSq (matVecMul R (z + y) - matVecMul R y) < ρ ^ 2
  rw [show matVecMul R (z + y) = matVecMul R z + matVecMul R y from Matrix.mulVec_add R z y,
    add_sub_cancel_right, sub_zero, h]

private theorem oneShellBallSeq_shellPull_one (x : Vec d) (j : ShellField d) (n : ℕ) :
    oneShellBallSeq 0 (shellPull 1 x j) n = oneShellBallSeq x j n := by
  have hr : (0 : ℝ) < 3 ^ n := by positivity
  have hx : matVecMul (1 : Mat d) x = x := Matrix.one_mulVec x
  have hV := oneShellBall_preimage (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) x (3 ^ n)
  rw [hx] at hV
  have h := oneShellMatrix_shellPull (one_mem _) x (isConvexDomain_oneShellBall x hr)
    (isConvexDomain_oneShellBall 0 hr) hV (isDomain_oneShellBall x hr)
    (isDomain_oneShellBall 0 hr) j (center_mem_euclideanBall 0 hr)
  rw [show matVecMul (1 : Mat d) (0 + x) = x by rw [zero_add, hx],
    show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one] at h
  exact h

private theorem oneShellBallSeq_shellPull_transpose {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (j : ShellField d) (n : ℕ) :
    oneShellBallSeq 0 (shellPull (matTranspose R) 0 j) n =
      R * oneShellBallSeq 0 j n * matTranspose R := by
  have hr : (0 : ℝ) < 3 ^ n := by positivity
  have hR' := orthogonal_transpose_mem hR
  have h0 : matVecMul (matTranspose R) (0 : Vec d) = 0 := Matrix.mulVec_zero _
  have hV := oneShellBall_preimage hR' 0 (3 ^ n)
  rw [h0] at hV
  have h := oneShellMatrix_shellPull hR' 0 (isConvexDomain_oneShellBall 0 hr)
    (isConvexDomain_oneShellBall 0 hr) hV (isDomain_oneShellBall 0 hr)
    (isDomain_oneShellBall 0 hr) j (center_mem_euclideanBall 0 hr)
  rw [add_zero, h0, show matTranspose (matTranspose R) = R from
    Matrix.transpose_transpose R] at h
  exact h

/-- Dilation of the one-shell matrix of a centred ball: the matrix of `j` in the ball of radius
`ρ' = r ρ` is `a` times that of the rescaled shell `a⁻¹ j(r ·)` in the ball of radius `ρ`. -/
theorem oneShellMatrix_ball_dilation {a r ρ ρ' : ℝ} (ha : a ≠ 0) (hr : 0 < r) (j : ShellField d)
    (hn : 0 < ρ) (hm : 0 < ρ') (hmn : ρ' = r * ρ) :
    oneShellMatrix (isDomain_oneShellBall (0 : Vec d) hm) j 0 =
      a • oneShellMatrix (isDomain_oneShellBall (0 : Vec d) hn) (ShellField.rescale a⁻¹ r j) 0 := by
  set U := euclideanBall (0 : Vec d) ρ with hUdef
  set V := euclideanBall (0 : Vec d) ρ' with hVdef
  set j' := ShellField.rescale a⁻¹ r j
  have hVU : V = r • U := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    change vecNormSq (z - 0) < ρ' ^ 2 ↔ vecNormSq (r⁻¹ • z - 0) < ρ ^ 2
    have h : vecNormSq (r⁻¹ • z) = (r⁻¹) ^ 2 * vecNormSq z := by
      change (r⁻¹ • z) ⬝ᵥ (r⁻¹ • z) = (r⁻¹) ^ 2 * (z ⬝ᵥ z)
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [sub_zero, sub_zero, h, hmn, mul_pow, inv_pow, inv_mul_lt_iff₀ (pow_pos hr 2)]
  have hUd := isDomain_oneShellBall (0 : Vec d) hn
  have hVd := isDomain_oneShellBall (0 : Vec d) hm
  have h0U : (0 : Vec d) ∈ U := center_mem_euclideanBall 0 hn
  change oneShellMatrix hVd j 0 = a • oneShellMatrix hUd j' 0
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  generalize (Pi.single i 1 : Vec d) = ξ
  have hmaps : Set.MapsTo (fun z : Vec d ↦ r • z) U V := fun z hz ↦ by
    rw [hVU]
    exact Set.smul_mem_smul_set hz
  have hq : Measure.QuasiMeasurePreserving (fun z : Vec d ↦ r • z)
      (volume.restrict U) (volume.restrict V) := by
    refine Measure.QuasiMeasurePreserving.restrict ⟨measurable_const_smul r, ?_⟩ hmaps
    rw [Measure.map_addHaar_smul volume hr.ne']
    exact Measure.smul_absolutelyContinuous
  let fU := hilbertVectorL2ToVectorL2 (oneShellForcing hUd.2.1 j' ξ)
  let fV := hilbertVectorL2ToVectorL2 (oneShellForcing hVd.2.1 j ξ)
  have hfU : fU =ᵐ[volume.restrict U] fun z ↦ matVecMul (j' z) ξ := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hUd.2.1 j' ξ),
      coeFn_oneShellForcing hUd.2.1 j' ξ] with z h1 h2
    simp only [fU, h1, h2, HilbertVec.toVec_ofVec]
  have hfV : fV =ᵐ[volume.restrict V] fun z ↦ matVecMul (j z) ξ := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hVd.2.1 j ξ),
      coeFn_oneShellForcing hVd.2.1 j ξ] with z h1 h2
    simp only [fV, h1, h2, HilbertVec.toVec_ofVec]
  have hf : ∀ᵐ z ∂volume.restrict U, fU z = a⁻¹ • fV (r • z) := by
    filter_upwards [hfU, hq.ae hfV] with z h1 h2
    rw [h1, h2]
    exact Matrix.smul_mulVec a⁻¹ (j (r • z)) ξ
  have hD := AnomalousScaling.Prelim.Shell.solutionGrad_id_dilation hr a⁻¹ hVU
    (isConvexDomain_oneShellBall 0 hn) (isConvexDomain_oneShellBall 0 hm) hUd hVd
    (isUniformlyElliptic_one U) (isUniformlyElliptic_one V) fU fV hf
  have hae : (fun z ↦ a⁻¹ • matVecMul (oneShellMatrix hVd j (r • z)) ξ) =ᵐ[volume.restrict U]
      fun z ↦ (oneShellGrad hUd j' ξ z).toVec := by
    filter_upwards [hD, solutionGrad_oneShell_ae hUd (isUniformlyElliptic_one U) j' ξ fU hfU,
      hq.ae (solutionGrad_oneShell_ae hVd (isUniformlyElliptic_one V) j ξ fV hfV),
      hq.ae (oneShellMatrix_mulVec_ae hVd j ξ)] with z e1 e2 e3 e4
    rw [← e2, e1, e3, e4]
  have hcont : ContinuousOn (fun z ↦ a⁻¹ • matVecMul (oneShellMatrix hVd j (r • z)) ξ) U :=
    ((continuousOn_oneShellMatrix_mulVec hVd j ξ).comp
      (continuous_const_smul r).continuousOn hmaps).const_smul a⁻¹
  have h := oneShellMatrix_mulVec_eqOn hUd j' ξ hcont hae h0U
  simp only [smul_zero] at h
  rw [Matrix.smul_mulVec]
  exact ((eq_inv_smul_iff₀ ha).1 h).symm

/-- `Ψ(x)` of `j` is `Ψ(0)` of `j(x + ·)`. -/
private theorem oneShellBallSeq_dilation {a r : ℝ} (ha : a ≠ 0) (hr : 0 < r) (j : ShellField d)
    {m n : ℕ} (hmn : (3 : ℝ) ^ m = r * 3 ^ n) :
    oneShellBallSeq 0 j m = a • oneShellBallSeq 0 (ShellField.rescale a⁻¹ r j) n :=
  oneShellMatrix_ball_dilation ha hr j (by positivity) (by positivity) hmn

private theorem oneShellStationary_shellPull_one (x : Vec d) (j : ShellField d) :
    oneShellStationary x j = oneShellStationary 0 (shellPull 1 x j) := by
  simp only [oneShellStationary, oneShellBallSeq_shellPull_one]

theorem measurable_oneShellStationary_eval (x : Vec d) (k : ℤ) :
    Measurable fun ω : ℤ → ShellField d ↦ oneShellStationary x (ω k) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦
    (measurable_oneShellStationary_apply x i m).comp (ShellField.measurable_shellCoordinate k)

/-- AZ Lemma 6.1(c): the law of `Ψ_k(x)` does not depend on `x`. -/
theorem map_oneShellStationary_translate (M : ABKModel d) (hR : IsRotationInvariant M) (k : ℤ)
    (x : Vec d) :
    M.P.toMeasure.map (fun ω ↦ oneShellStationary x (ω k)) =
      M.P.toMeasure.map (fun ω ↦ oneShellStationary 0 (ω k)) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  rw [show (fun ω : ℤ → ShellField d ↦ oneShellStationary x (ω k)) =
      (fun ω : ℤ → ShellField d ↦ oneShellStationary 0 (ω k)) ∘ envPull 1 x from
      funext fun ω ↦ oneShellStationary_shellPull_one x (ω k),
    ← Measure.map_map (measurable_oneShellStationary_eval 0 k) (measurable_envPull 1 x),
    map_envPull M hR h1 x]

/-- AZ Lemma 6.1(c): `Ψ_k(0)` has the law of `R Ψ_k(0) Rᵗ`. -/
theorem map_oneShellStationary_conj (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (hI : IsRotationInvariant M) (k : ℤ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    M.P.toMeasure.map (fun ω ↦ oneShellStationary 0 (ω k)) =
      M.P.toMeasure.map (fun ω ↦ R * oneShellStationary 0 (ω k) * matTranspose R) := by
  have hR' := orthogonal_transpose_mem hR
  have hae : (fun ω : ℤ → ShellField d ↦ R * oneShellStationary 0 (ω k) * matTranspose R)
      =ᵐ[M.P.toMeasure]
        (fun ω : ℤ → ShellField d ↦ oneShellStationary 0 (ω k)) ∘ envPull (matTranspose R) 0 := by
    filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM k (0 : Vec d)] with ω hω
    have hc : Continuous fun A : Mat d ↦ R * A * matTranspose R :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have h := (hc.tendsto _).comp hω
    refine Matrix.ext fun i m ↦ ?_
    refine (Tendsto.limUnder_eq ?_).symm
    refine (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) m).congr fun n ↦ ?_
    change _ = oneShellBallSeq 0 (shellPull (matTranspose R) 0 (ω k)) n i m
    rw [oneShellBallSeq_shellPull_transpose hR]
    rfl
  rw [Measure.map_congr hae,
    ← Measure.map_map (measurable_oneShellStationary_eval 0 k) (measurable_envPull _ _),
    map_envPull M hI hR' 0]

/-- AZ Lemma 6.1(c): `Ψ_k(0)` has the law of `3^{γk} Ψ_0(0)`. -/
theorem map_oneShellStationary_scale (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (k : ℤ) :
    M.P.toMeasure.map (fun ω ↦ oneShellStationary (0 : Vec d) (ω k)) =
      M.P.toMeasure.map
        (fun ω ↦ (3 : ℝ) ^ (γ * (k : ℝ)) • oneShellStationary (0 : Vec d) (ω 0)) := by
  set a := (3 : ℝ) ^ (γ * (k : ℝ)) with hadef
  have ha : a ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hr : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
  set T : ShellField d → ShellField d := ShellField.rescale a⁻¹ ((3 : ℝ) ^ k) with hT
  have hTm : Measurable T := (ShellField.continuous_rescale _ _).measurable
  let S (j : ShellField d) : Mat d := a • oneShellStationary 0 j
  have hSm : Measurable S := (Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦
    measurable_oneShellStationary_apply 0 i m).const_smul a
  have hae : (fun ω : ℤ → ShellField d ↦ oneShellStationary (0 : Vec d) (ω k))
      =ᵐ[M.P.toMeasure] S ∘ fun ω ↦ T (ω k) := by
    filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM k (0 : Vec d)] with ω hω
    let f (n : ℕ) : ℕ := ((n : ℤ) + k).toNat
    have hf : Tendsto f atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + k.natAbs, fun n hn ↦ by
        change b ≤ ((n : ℤ) + k).toNat
        omega⟩
    have hseq : ∀ᶠ n in atTop,
        oneShellBallSeq 0 (ω k) (f n) = a • oneShellBallSeq 0 (T (ω k)) n := by
      filter_upwards [eventually_ge_atTop k.natAbs] with n hn
      refine oneShellBallSeq_dilation ha hr (ω k) ?_
      have h : (f n : ℤ) = k + n := by
        change ((((n : ℤ) + k).toNat : ℕ) : ℤ) = k + n
        omega
      rw [← zpow_natCast, h, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
    have h : Tendsto (fun n ↦ oneShellBallSeq 0 (T (ω k)) n) atTop
        (𝓝 (a⁻¹ • oneShellStationary 0 (ω k))) := by
      refine ((hω.comp hf).const_smul a⁻¹).congr' ?_
      filter_upwards [hseq] with n hn
      rw [Function.comp_apply, hn, inv_smul_smul₀ ha]
    have hS : oneShellStationary 0 (T (ω k)) = a⁻¹ • oneShellStationary 0 (ω k) :=
      Matrix.ext fun i m ↦ (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) m).limUnder_eq
    change _ = a • oneShellStationary 0 (T (ω k))
    rw [hS, smul_inv_smul₀ ha]
  have hlaw : M.P.toMeasure.map (fun ω ↦ T (ω k)) = M.P.toMeasure.map (fun ω ↦ ω 0) := by
    rw [hT, hadef, ← hM.1]
    exact AnomalousScaling.Prelim.Shell.map_normalizedShell_eq_zero M k
  have hTk : Measurable fun ω : ℤ → ShellField d ↦ T (ω k) :=
    hTm.comp (ShellField.measurable_shellCoordinate k)
  rw [Measure.map_congr hae, ← Measure.map_map hSm hTk, hlaw,
    Measure.map_map hSm (ShellField.measurable_shellCoordinate 0)]
  rfl

end AnomalousScaling.Fresh
