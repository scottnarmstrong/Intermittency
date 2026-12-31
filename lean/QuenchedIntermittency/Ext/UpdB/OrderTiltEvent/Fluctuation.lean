module

public import AnomalousScaling.Frozen.Defs.completion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.FluctuationSolution
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Root.Defs.Sigma
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Local

/-! # The fluctuation event of a block

Section 11, Step 6c, (e.ord6.fluc). For a block of shells `b < k ≤ l`, outside an event of small
tilted probability which observes only these shells on `□_l`, all Dirichlet solutions with the
centred shells as forcing have small oscillation on `□_l` and small slope and excess on `□_v`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.TwoLevel
open QuenchedIntermittency.OrderTilt

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} [NeZero d]

/-- The set on which the block `(b, l]` observes the shell `k`. -/
@[expose] def blockRead (d : ℕ) (b l k : ℤ) : Set (Vec d) :=
  {x | b < k ∧ k ≤ l ∧ ‖x‖ ≤ 3 ^ l / 2}

/-- The column `a` of the fluctuation of the block `(b, l]` is large on `□_n`. -/
@[expose] def columnEvent (b l n : ℤ) (m : ℤ → ShellField d) (t : ℝ) (a : Fin d) :
    Set (ℤ → ShellField d) :=
  {ω | t < Real.sqrt (volumeAverage (cube (0 : Vec d) n) fun x ↦
    vecNormSq (matVecMul (blockFluctuation l (Finset.Ioc b l) m ω x) (Pi.single a 1)))}

/-- One of the columns of the fluctuation is large on `□_l` or on `□_v`. -/
@[expose] def fluctuationEvent (b l v : ℤ) (m : ℤ → ShellField d) (t : ℝ) :
    Set (ℤ → ShellField d) :=
  ⋃ a : Fin d, columnEvent b l l m t a ∪ columnEvent b l v m t a

/-- The one-shell matrix of a random shell is jointly measurable, for every `σ`-algebra for which the
values of the shell on `U` are measurable. -/
theorem measurable_oneShellMatrix_random {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ShellField d} (hg : ∀ y ∈ U, Measurable fun w ↦ g w y) (i j : Fin d) :
    Measurable (Function.uncurry fun (x : Vec d) (w : Ω) ↦ oneShellMatrix hU (g w) x i j) := by
  refine measurable_uncurry_of_continuousOn hU.1.measurableSet
    (fun w ↦ continuousOn_oneShellMatrix_apply hU (g w) i j) (fun x hx ↦ ?_) fun x hx w ↦ ?_
  · have h := measurable_oneShellMatrix_of_values hU hx i j
      (MeasurableSpace.map g inferInstance) fun y hy S hS ↦ hg y hy hS
    exact fun S hS ↦ h hS
  · have hz : oneShellMatrix hU (g w) x = 0 :=
      (Classical.choose_spec (existsUnique_oneShellMatrix hU (g w))).1.1 x hx
    rw [hz]
    rfl

omit [NeZero d] in
/-- The averaged square of a column of a random matrix field is measurable. -/
theorem measurable_average_column {Ω : Type*} [MeasurableSpace Ω] {B : Vec d → Ω → Mat d}
    (hB : ∀ i j, Measurable (Function.uncurry fun x w ↦ B x w i j)) (ξ : Vec d) (D : Set (Vec d)) :
    Measurable fun w ↦ volumeAverage D fun x ↦ vecNormSq (matVecMul (B x w) ξ) := by
  have h (i : Fin d) : Measurable fun p : Vec d × Ω ↦ ∑ j, B p.1 p.2 i j * ξ j :=
    Finset.measurable_fun_sum _ fun j _ ↦ (hB i j).mul_const _
  have hsq : Measurable fun p : Vec d × Ω ↦
      ∑ i, (∑ j, B p.1 p.2 i j * ξ j) * ∑ j, B p.1 p.2 i j * ξ j :=
    Finset.measurable_fun_sum _ fun i _ ↦ (h i).mul (h i)
  exact (hsq.stronglyMeasurable.integral_prod_left' (μ := volume.restrict D)).measurable.const_mul _

private theorem measurable_average_random {Ω : Type*} [MeasurableSpace Ω] {b l : ℤ}
    {g : Ω → ℤ → ShellField d}
    (hg : ∀ k ∈ Finset.Ioc b l, ∀ y ∈ cube (0 : Vec d) l, Measurable fun w ↦ g w k y)
    (m : ℤ → ShellField d) (ξ : Vec d) (D : Set (Vec d)) :
    Measurable fun w ↦ volumeAverage D fun x ↦
      vecNormSq (matVecMul (blockFluctuation l (Finset.Ioc b l) m (g w) x) ξ) := by
  have hU := cube_isDomain (0 : Vec d) l
  refine measurable_average_column (B := fun x w ↦ blockFluctuation l (Finset.Ioc b l) m (g w) x)
    (fun i j ↦ ?_) ξ D
  have h : (Function.uncurry fun (x : Vec d) (w : Ω) ↦
      blockFluctuation l (Finset.Ioc b l) m (g w) x i j) = fun p ↦ ∑ k ∈ Finset.Ioc b l,
        (oneShellMatrix hU (g p.2 k) p.1 i j - oneShellMatrix hU (m k) p.1 i j) := by
    funext p
    simp only [Function.uncurry, blockFluctuation, Matrix.sum_apply, Matrix.sub_apply]
  rw [h]
  refine Finset.measurable_fun_sum _ fun k hk ↦ Measurable.sub
    (measurable_oneShellMatrix_random hU (g := fun w ↦ g w k) (hg k hk) i j) ?_
  exact measurable_oneShellMatrix_random hU (Ω := Ω) (g := fun _ ↦ m k)
    (fun _ _ ↦ measurable_const) i j

/-- The averaged square of a column is a function of the shells of the block on `□_l`. -/
theorem measurable_average_blockFluctuation (b l : ℤ) (m : ℤ → ShellField d) (ξ : Vec d)
    (D : Set (Vec d)) :
    Measurable[shellObs (blockRead d b l)] fun ω : ℤ → ShellField d ↦ volumeAverage D fun x ↦
      vecNormSq (matVecMul (blockFluctuation l (Finset.Ioc b l) m ω x) ξ) := by
  refine @measurable_average_random d _ (ℤ → ShellField d) (shellObs (blockRead d b l)) b l
    (fun ω ↦ ω) (fun k hk y hy ↦ ?_) m ξ D
  have h := mem_cube_iff_norm_sub_lt.1 hy
  rw [sub_zero] at h
  have hy' : y ∈ blockRead d b l k :=
    ⟨(Finset.mem_Ioc.1 hk).1, (Finset.mem_Ioc.1 hk).2, by linarith only [h]⟩
  exact ((measurable_eval_shellValues hy').comp
    (comap_measurable fun ω : ℤ → ShellField d ↦ ω k)).mono (comap_le_shellObs _ k) le_rfl

theorem measurableSet_fluctuationEvent (b l v : ℤ) (m : ℤ → ShellField d) (t : ℝ) :
    MeasurableSet[shellObs (blockRead d b l)] (fluctuationEvent b l v m t) := by
  let : MeasurableSpace (ℤ → ShellField d) := shellObs (blockRead d b l)
  have h (n : ℤ) (a : Fin d) : MeasurableSet (columnEvent b l n m t a) :=
    measurableSet_lt measurable_const (measurable_average_blockFluctuation b l m _ _).sqrt
  exact MeasurableSet.iUnion fun a ↦ (h l a).union (h v a)

/-- **The fluctuation event** (e.ord6.fluc). Let `m_k` be the mean of the shell `k` under the tilted
law. For a block of `N = l - b` shells with `3^{γN} ≤ 2` and `log (4d/η) ≤ 2N` there is an event of
tilted probability at most `η`, which observes the shells of the block on `□_l`, outside which the
solutions `ψ` of `-σ̄_b Δψ = ∇·(∑ (ω_k - m_k) ξ)` satisfy
`M(□_l; ψ) + |∇ℓ(ψ, □_v)| + E(ψ, □_v) ≤ C (N log (4d/η))^{1/2} √γ |ξ|`. -/
theorem exists_fluctuationEvent (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (K₁ : ℝ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ → ∀ m : ℤ → ShellField d,
      let Q := shellTilt M cstar r x₀ I K
      (∀ k x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) Q ∧
        m k x i j = ∫ ω, ω k x i j ∂Q) →
      ∀ (b l v : ℤ) (_hbl : b < l) (hv : v ≤ l), (3 : ℝ) ^ (γ * ((l : ℝ) - b)) ≤ 2 →
      ∀ η ∈ Set.Ioc (0 : ℝ) 1, Real.log (4 * d / η) ≤ 2 * ((l : ℝ) - b) →
      ∃ F : Set (ℤ → ShellField d), MeasurableSet F ∧
        MeasurableSet[completion M.P.toMeasure (shellObs (blockRead d b l))] F ∧ Q.real F ≤ η ∧
        ∀ ω ∉ F, ∀ (ξ : Vec d) (ψ : H10Function (cube (0 : Vec d) l)),
          IsDivFormWeakSolutionOn (fun _ ↦ (sigmaBar M b : ℝ) • (1 : Mat d)) (cube (0 : Vec d) l)
            ψ.toH1Function (fun x ↦ matVecMul (∑ k ∈ Finset.Ioc b l, (ω k x - m k x)) ξ) →
          let u := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) v).1
            (chainA_cube_subset (0 : Vec d) hv)
          cubeOscillation (cube (0 : Vec d) l) l ψ.toH1Function.toFun +
            vecNorm (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
              (u.memL2.toLp u.toFun)) +
            affineExcessScaled v (cube (0 : Vec d) v) u.toFun ≤
              C * Real.sqrt (((l : ℝ) - b) * Real.log (4 * d / η)) * Real.sqrt γ * vecNorm ξ := by
  obtain ⟨C₁, hC₁, htail⟩ := exists_blockFluctuation_tail d cstar hcstar K₁
  obtain ⟨C₂, hC₂, hdet⟩ := exists_fluctuation_solution_le d
  obtain ⟨_, γ₀, _, hγ₀, hsig⟩ := Root.sigmaBar_root_bounds d hcstar
  refine ⟨C₂ * (2 * (2 * (Real.sqrt cstar)⁻¹) * (C₁ * Real.sqrt 8)) + 1, γ₀, by positivity, hγ₀, ?_⟩
  intro M γ hM hγ r x₀ I K hK m Q hm b l v hbl hv hblock η hη hlog
  have hprob : IsProbabilityMeasure Q := (shellTilt_spec cstar hcstar M hM r x₀ I K).1
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hN : 0 < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith only [this]
  have hcard : ((Finset.Ioc b l).card : ℝ) = (l : ℝ) - b := by
    rw [Int.card_Ioc]
    have h : (((l - b).toNat : ℤ) : ℝ) = ((l - b : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h
    exact h
  set N : ℝ := (l : ℝ) - b with hNdef
  set Λ := Real.log (4 * d / η) with hΛ
  have hΛ0 : 0 < Λ := by
    refine Real.log_pos ((lt_div_iff₀ hη.1).2 ?_)
    linarith only [hd, hη.2]
  set σ : ℝ := C₁ * (3 : ℝ) ^ (γ * (l : ℝ)) with hσ
  have hσ0 : 0 < σ := by positivity
  set t : ℝ := σ * Real.sqrt (8 * N * Λ) with ht
  have ht0 : 0 < t := by positivity
  have hcube (n : ℤ) : MeasurableSet (cube (0 : Vec d) n) ∧ volume (cube (0 : Vec d) n) ≠ 0 :=
    ⟨(cube_isDomain (0 : Vec d) n).1.measurableSet,
      ((cube_isDomain (0 : Vec d) n).1.measure_pos _ (cube_isDomain (0 : Vec d) n).2.2).ne'⟩
  have hF := measurableSet_fluctuationEvent b l v m t
  have hs (a : Fin d) : vecNorm (Pi.single a 1 : Vec d) ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 ?_
    rw [vecNorm_sq_eq_vecNormSq]
    exact (vecNormSq_basisVec a).le
  have hsq : Real.sqrt (8 * N * Λ) ^ 2 = 8 * N * Λ := Real.sq_sqrt (by positivity)
  refine ⟨fluctuationEvent b l v m t, shellObs_le _ _ hF, le_sup_left (a := shellObs _) _ hF, ?_, ?_⟩
  · have hone (a : Fin d) (n : ℤ) (hn : n ≤ l) : Q.real (columnEvent b l n m t a) ≤ η / (2 * d) := by
      have h := htail M γ hM r x₀ I K hK m hm b l _ (hcube n).1 (chainA_cube_subset (0 : Vec d) hn)
        (hcube n).2 (Pi.single a 1) (hs a) t ht0 (by
          rw [hcard, ht, mul_comm σ]
          refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hσ0.le
          nlinarith only [mul_le_mul_of_nonneg_left hlog hN.le])
      refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hη.1.le (by positivity)) (h.trans_eq ?_)
      rw [hcard, ht, mul_pow, hsq]
      have h1 : -(σ ^ 2 * (8 * N * Λ)) / (8 * N * σ ^ 2) = -Λ := by
        field_simp
      have h2 : (0 : ℝ) < 4 * d / η := div_pos (by positivity) hη.1
      rw [h1, Real.exp_neg, hΛ, Real.exp_log h2]
      congr 1
      field_simp
      norm_num
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_card_nsmul _ _ (η / d) fun a _ ↦ ?_).trans_eq ?_)
    · refine (measureReal_union_le _ _).trans ((add_le_add (hone a l le_rfl) (hone a v hv)).trans_eq ?_)
      field_simp
      norm_num
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  · intro ω hω ξ ψ hψ u
    have hσb : 0 < (sigmaBar M b : ℝ) := (Annealed.sigmaBar M b).2
    have h := hdet l v hv (Finset.Ioc b l) m ω _ t hσb ht0.le (fun a D hD ↦ by
      by_contra hlt
      rw [not_le] at hlt
      rcases hD with rfl | rfl
      · exact hω (Set.mem_iUnion.2 ⟨a, .inl hlt⟩)
      · exact hω (Set.mem_iUnion.2 ⟨a, .inr hlt⟩)) ξ ψ hψ
    refine h.trans ?_
    have h1 := (hsig M hM.2.1 (hM.1.trans_le hγ) b b le_rfl).1
    rw [hM.1] at h1
    have h2 : (3 : ℝ) ^ (γ * (l : ℝ)) = (3 : ℝ) ^ (γ * (b : ℝ)) * (3 : ℝ) ^ (γ * N) := by
      rw [← Real.rpow_add (by norm_num), hNdef]
      congr 1
      ring
    have h3 : (sigmaBar M b : ℝ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
        2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ * 2 := by
      rw [h2, ← mul_assoc]
      exact mul_le_mul h1 hblock (by positivity) (by positivity)
    have h4 : (sigmaBar M b : ℝ)⁻¹ * t ≤ 2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ * 2 *
        (C₁ * (Real.sqrt 8 * Real.sqrt (N * Λ))) := by
      rw [ht, hσ, mul_assoc 8, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      calc _ = (sigmaBar M b : ℝ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) *
            (C₁ * (Real.sqrt 8 * Real.sqrt (N * Λ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hξ := vecNorm_nonneg ξ
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hξ) hC₂).trans ?_
    have h5 : 0 ≤ Real.sqrt (N * Λ) * Real.sqrt γ * vecNorm ξ := by positivity
    linarith only [h5]

end QuenchedIntermittency.OrderTiltEvent
