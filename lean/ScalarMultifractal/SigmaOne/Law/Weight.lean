module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Spectra.Flow
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Frozen.identDistrib_leftBrownian
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Pair
import MatrixChaos.Spectra.Brownian.Frame
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Tree.Cascade2.Increments
import Mathlib.Analysis.MeanInequalitiesPow
import ScalarMultifractal.QR.Pointwise.Algebra

/-! # Weighted entries of the triangular factor (Lemma 9.4)

Source: `sections/09-thin.tex:56`. For `X = U R`, `λ = log diag R` and `0 < r ≤ 1`, the functions
`e^{φ · λ(X)} |R_{pq}|^r` are invariant under left multiplication by orthogonal matrices and
submultiplicative as a matrix, because `R(B X) = R(B U) R(X)`. So a weighted column bound at time
`u` propagates along the left Brownian motion on `SL(d)`. This replaces the conditioning on the
successive factors `R^{(i)}` in the source. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ}

/-- `e^{φ · λ(X)} |R_{pq}|^r` for `X = U R` invertible, `λ = log diag R`; zero if `det X = 0`. -/
@[expose] noncomputable def tiltEntry (φ : Fin d → ℝ) (r : ℝ) (p q : Fin d)
    (X : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  if h : X.det ≠ 0 then ENNReal.ofReal (Real.exp (φ ⬝ᵥ qrLog X h)) *
    ENNReal.ofReal |((qrFrame X h)ᵀ * X) p q| ^ r else 0

theorem tiltEntry_of_det_ne_zero (φ : Fin d → ℝ) (r : ℝ) (p q : Fin d)
    {X : Matrix (Fin d) (Fin d) ℝ} (h : X.det ≠ 0) :
    tiltEntry φ r p q X = ENNReal.ofReal (Real.exp (φ ⬝ᵥ qrLog X h)) *
      ENNReal.ofReal |((qrFrame X h)ᵀ * X) p q| ^ r := dite_eq_left h

theorem measurable_tiltEntry (φ : Fin d → ℝ) (r : ℝ) (p q : Fin d) :
    Measurable (tiltEntry φ r p q) := by
  have hs : MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | M.det ≠ 0} :=
    (continuous_id.matrix_det.measurable (measurableSet_singleton (0 : ℝ))).compl
  refine Measurable.dite (s := {M : Matrix (Fin d) (Fin d) ℝ | M.det ≠ 0})
    (f := fun M => ENNReal.ofReal (Real.exp (φ ⬝ᵥ qrLog M.1 M.2)) *
      ENNReal.ofReal |((qrFrame M.1 M.2)ᵀ * M.1) p q| ^ r) ?_ measurable_const hs
  have h1 := measurable_qrLog (α := {M : Matrix (Fin d) (Fin d) ℝ | M.det ≠ 0})
    measurable_subtype_coe fun M => M.2
  have h2 := measurable_qrFrame (α := {M : Matrix (Fin d) (Fin d) ℝ | M.det ≠ 0})
    measurable_subtype_coe fun M => M.2
  have h3 : Measurable fun M : {M : Matrix (Fin d) (Fin d) ℝ | M.det ≠ 0} =>
      φ ⬝ᵥ qrLog M.1 M.2 :=
    Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp h1).const_mul _
  have h4 : Measurable fun M : {M : Matrix (Fin d) (Fin d) ℝ | M.det ≠ 0} =>
      ((qrFrame M.1 M.2)ᵀ * M.1) p q := by
    simp only [Matrix.mul_apply, transpose_apply]
    exact Finset.measurable_fun_sum _ fun i _ =>
      h2.eval_matrix.mul measurable_subtype_coe.eval_matrix
  exact (Real.measurable_exp.comp h3).ennreal_ofReal.mul
    ((continuous_abs.measurable.comp h4).ennreal_ofReal.pow_const r)

/-- Left multiplication by an orthogonal matrix does not change the triangular factor. -/
theorem tiltEntry_orthogonal_mul (φ : Fin d → ℝ) (r : ℝ) (p q : Fin d)
    {Q X : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (hX : X.det ≠ 0) :
    tiltEntry φ r p q (Q * X) = tiltEntry φ r p q X := by
  have hQ0 : Q.det ≠ 0 := (UnitaryGroup.det_isUnit ⟨Q, hQ⟩).ne_zero
  have hQX : (Q * X).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hQ0 hX
  obtain ⟨hXe, hR, hr⟩ := qrFrame_transpose_mul_spec X hX
  have hO := qrFrame_mem_orthogonalGroup X hX
  have he : Q * X = Q * qrFrame X hX * ((qrFrame X hX)ᵀ * X) := by
    rw [Matrix.mul_assoc, ← hXe]
  have hY (Y : Matrix (Fin d) (Fin d) ℝ) (h : Y.det ≠ 0)
      (hYe : Y = Q * qrFrame X hX * ((qrFrame X hX)ᵀ * X)) :
      qrFrame Y h = Q * qrFrame X hX := by
    subst hYe
    exact QR.Pointwise.qrFrame_mul_eq (mul_mem hQ hO) hR (fun i => by rw [hr]; exact Real.exp_pos _) h
  have hm : (Q * qrFrame X hX)ᵀ * (Q * X) = (qrFrame X hX)ᵀ * X := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
      (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.one_mul]
  rw [tiltEntry_of_det_ne_zero _ _ _ _ hQX, tiltEntry_of_det_ne_zero _ _ _ _ hX,
    qrLog_orthogonal_mul hQ hX hQX, hY _ hQX he, hm]

/-- Submultiplicativity: the matrix of the weighted entries of `B X` is at most the product of those
of `B U` and of `X`, `U` the frame of `X`. -/
theorem tiltEntry_mul_le (φ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (p q : Fin d)
    {B X : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (hX : X.det ≠ 0) :
    tiltEntry φ r p q (B * X) ≤
      ∑ m, tiltEntry φ r p m (B * qrFrame X hX) * tiltEntry φ r m q X := by
  have hU0 : (qrFrame X hX).det ≠ 0 :=
    (UnitaryGroup.det_isUnit ⟨_, qrFrame_mem_orthogonalGroup X hX⟩).ne_zero
  have hBX : (B * X).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hB hX
  have hBU : (B * qrFrame X hX).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hB hU0
  have hsum (f : Fin d → ℝ) :
      ENNReal.ofReal |∑ m, f m| ^ r ≤ ∑ m, ENNReal.ofReal |f m| ^ r := by
    refine (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal
      (Finset.abs_sum_le_sum_abs f Finset.univ)).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _)) hr.le).trans ?_
    exact Finset.le_sum_of_subadditive (fun x : ℝ≥0∞ => x ^ r) (ENNReal.zero_rpow_of_pos hr).le
      (fun x y => ENNReal.rpow_add_le_add_rpow x y hr.le hr1) _ _
  rw [tiltEntry_of_det_ne_zero _ _ _ _ hBX, QR.Pointwise.qrFactor_mul B X hX hBX hBU,
    Matrix.mul_apply, show qrLog (B * X) hBX = qrLog (B * qrFrame X hX) hBU + qrLog X hX from
      qrLog_mul B X hB hX, dotProduct_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (mul_le_mul_right (hsum _) _).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tiltEntry_of_det_ne_zero _ _ _ _ hBU, tiltEntry_of_det_ne_zero _ _ _ _ hX, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- A left Brownian motion on `SL(d)` is almost surely invertible at a fixed time. -/
theorem ae_det_leftBrownian_ne_zero (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2)) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, (leftBrownian hH 1 u ω).det ≠ 0 := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact Cascade2.ae_det_ne_zero_of_identDistrib_leftBrownian hd hH 1
    (IdentDistrib.refl (leftBrownian hH 1 u).measurable.aemeasurable)

/-- The law of the weighted entries of `V_u O` depends neither on the driver of the left Brownian
motion `V` nor on the orthogonal matrix `O`. -/
theorem lintegral_tiltEntry_leftBrownian_mul (hd : 2 ≤ d) {H' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : IsSlBrownian P H (1 / 2) (1 / 2)) (hH' : IsSlBrownian P H' (1 / 2) (1 / 2))
    (φ : Fin d → ℝ) (r : ℝ) (p q : Fin d)
    {O : Matrix (Fin d) (Fin d) ℝ} (hO : O ∈ orthogonalGroup (Fin d) ℝ) (u : ℝ≥0) :
    ∫⁻ ω, tiltEntry φ r p q (leftBrownian hH 1 u ω * O) ∂P =
      ∫⁻ ω, tiltEntry φ r p q (leftBrownian hH' 1 u ω) ∂P := by
  have hOt : Oᵀ ∈ orthogonalGroup (Fin d) ℝ := transpose_mem_unitaryGroup_iff.mpr hO
  have hid : IdentDistrib (leftBrownian (hH.conj hd hOt) 1 u) (leftBrownian hH' 1 u) P P :=
    (identDistrib_leftBrownian (hH.conj hd hOt) hH' 1 fun _ : Fin 1 => u).comp
      (measurable_pi_apply 0)
  refine Eq.trans ?_ (hid.comp (measurable_tiltEntry φ r p q)).lintegral_eq
  refine lintegral_congr_ae ?_
  filter_upwards [leftBrownian_conj_ae hd hH 1 u hOt, ae_det_leftBrownian_ne_zero hd hH u]
    with ω h h0
  have h1 : (leftBrownian hH 1 u ω * O).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero h0 (UnitaryGroup.det_isUnit ⟨O, hO⟩).ne_zero
  rw [Function.comp_apply, ← h, transpose_transpose, Matrix.mul_assoc,
    tiltEntry_orthogonal_mul φ r p q hOt h1]

/-- Propagation of a weighted column bound: if `∑_p c_p E[a_{pm}(V_u)] ≤ B c_m` for every column `m`
of the weighted entries `a`, then
`∑_{p,q} c_p E[a_{pq}(V_{t+u})] ≤ B ∑_{p,q} c_p E[a_{pq}(V_t)]`. -/
theorem sum_lintegral_tiltEntry_add_le (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (φ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (c : Fin d → ℝ≥0∞) {B : ℝ≥0∞} (u : ℝ≥0)
    (hB : ∀ m, ∑ p, c p * ∫⁻ ω, tiltEntry φ r p m (leftBrownian hH 1 u ω) ∂P ≤ B * c m)
    (t : ℝ≥0) :
    ∑ p, ∑ q, c p * ∫⁻ ω, tiltEntry φ r p q (leftBrownian hH 1 (t + u) ω) ∂P ≤
      B * ∑ p, ∑ q, c p * ∫⁻ ω, tiltEntry φ r p q (leftBrownian hH 1 t ω) ∂P := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let T (X : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ := ∑ p, ∑ q, c p * tiltEntry φ r p q X
  have hT : Measurable T := Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _
    fun q _ => (measurable_tiltEntry φ r p q).const_mul _
  have hte {f : Ω → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) (p q : Fin d) :
      Measurable fun ω => tiltEntry φ r p q (f ω) := (measurable_tiltEntry φ r p q).comp hf
  have hTint {f : Ω → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) :
      ∫⁻ ω, T (f ω) ∂P = ∑ p, ∑ q, c p * ∫⁻ ω, tiltEntry φ r p q (f ω) ∂P := by
    simp only [T]
    rw [lintegral_finsetSum _ fun p _ => Finset.measurable_fun_sum _ fun q _ =>
      (hte hf p q).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lintegral_finsetSum _ fun q _ => (hte hf p q).const_mul _]
    exact Finset.sum_congr rfl fun q _ => lintegral_const_mul _ (hte hf p q)
  rw [← hTint (leftBrownian hH 1 (t + u)).measurable, ← hTint (leftBrownian hH 1 t).measurable]
  let W := leftBrownian (hH.shift t) 1 u
  have hWm : Measurable W := (leftBrownian (hH.shift t) 1 u).measurable
  have hVm : Measurable (leftBrownian hH 1 t) := (leftBrownian hH 1 t).measurable
  have hW0 := ae_det_leftBrownian_ne_zero hd (hH.shift t) u
  have hmulr (v : Matrix (Fin d) (Fin d) ℝ) : Measurable fun ω => W ω * v :=
    (continuous_id.matrix_mul continuous_const).measurable.comp hWm
  have hfix (v : Matrix (Fin d) (Fin d) ℝ) (hv : v.det ≠ 0) :
      ∫⁻ ω, T (W ω * v) ∂P ≤ B * T v := by
    have hU := qrFrame_mem_orthogonalGroup v hv
    rw [hTint (hmulr v)]
    have hpq (p q : Fin d) : ∫⁻ ω, tiltEntry φ r p q (W ω * v) ∂P ≤
        ∑ m, (∫⁻ ω, tiltEntry φ r p m (leftBrownian hH 1 u ω) ∂P) * tiltEntry φ r m q v := by
      refine (lintegral_mono_ae (hW0.mono fun ω h => tiltEntry_mul_le φ hr hr1 p q h hv)).trans_eq
        ?_
      rw [lintegral_finsetSum _ fun m _ =>
        (hte (hmulr _) p m).mul_const _]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [lintegral_mul_const _ (hte (hmulr _) p m),
        lintegral_tiltEntry_leftBrownian_mul hd (hH.shift t) hH φ r p m hU u]
    calc ∑ p, ∑ q, c p * ∫⁻ ω, tiltEntry φ r p q (W ω * v) ∂P
        ≤ ∑ p, ∑ q, c p * ∑ m, (∫⁻ ω, tiltEntry φ r p m (leftBrownian hH 1 u ω) ∂P) *
            tiltEntry φ r m q v :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => mul_le_mul_right (hpq p q) _
      _ = ∑ m, ∑ q, (∑ p, c p * ∫⁻ ω, tiltEntry φ r p m (leftBrownian hH 1 u ω) ∂P) *
            tiltEntry φ r m q v := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm_cycle]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ ≤ ∑ m, ∑ q, B * c m * tiltEntry φ r m q v :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun q _ => mul_le_mul_left (hB m) _
      _ = B * T v := by simp only [T, Finset.mul_sum, mul_assoc]
  have hind : IndepFun W (leftBrownian hH 1 t) P := by
    have h := (leftBrownian_restart hH 1 u t).2
    refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right h
      (measurable_leftBrownian_augmentedFiltration hH 1 t).comap_le) ?_)
    exact le_iSup (fun u => MeasurableSpace.comap (leftBrownian (hH.shift t) 1 u) inferInstance) u
  have hmul : Measurable fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      T (x.2 * x.1) := hT.comp (continuous_snd.matrix_mul continuous_fst).measurable
  calc ∫⁻ ω, T (leftBrownian hH 1 (t + u) ω) ∂P
      = ∫⁻ ω, T (W ω * leftBrownian hH 1 t ω) ∂P :=
        lintegral_congr_ae ((leftBrownian_restart hH 1 u t).1.fun_comp T)
    _ = ∫⁻ x, T (x.2 * x.1) ∂((P.map (leftBrownian hH 1 t)).prod (P.map W)) := by
        rw [← hind.symm.map_prod_eq_prod_map_map hVm.aemeasurable hWm.aemeasurable,
          lintegral_map hmul (hVm.prodMk hWm)]
    _ = ∫⁻ ω, ∫⁻ ω', T (W ω' * leftBrownian hH 1 t ω) ∂P ∂P := by
        rw [lintegral_prod _ hmul.aemeasurable, lintegral_map hmul.lintegral_prod_right' hVm]
        refine lintegral_congr fun ω => ?_
        exact lintegral_map (hT.comp (continuous_id.matrix_mul continuous_const).measurable) hWm
    _ ≤ ∫⁻ ω, B * T (leftBrownian hH 1 t ω) ∂P :=
        lintegral_mono_ae ((ae_det_leftBrownian_ne_zero hd hH t).mono fun ω h => hfix _ h)
    _ = B * ∫⁻ ω, T (leftBrownian hH 1 t ω) ∂P := lintegral_const_mul _ (hT.comp hVm)

end ScalarMultifractal.SigmaOne.Law
