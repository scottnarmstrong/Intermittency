module

public import SpontaneousStochasticity.Depth.Sublevel
import SpontaneousStochasticity.CutoffRegularity.Translation
import Algsuperdiff.Section4.Provider.ExcessDecay.TranslationTransport
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Pointwise translation covariance of the least local depth -/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open CutoffRegularity Holdercut Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open SpontaneousStochasticity.Classical

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem translateSet_depthCube (y v : Vec d) (r : ℝ) :
    translateSet v (openCube y r) = openCube (y + v) r := by
  rw [← CoarseObservables.localCutoff_translate_openCube]
  ext x
  exact ⟨fun ⟨z, hz, he⟩ => ⟨z, hz, he.symm⟩, fun ⟨z, hz, he⟩ => ⟨z, hz, he.symm⟩⟩

private theorem depthCube_add_mem {y v x : Vec d} {r : ℝ} :
    x + v ∈ openCube (y + v) r ↔ x ∈ openCube y r := by
  rw [← translateSet_depthCube, mem_translateSet_iff_sub_mem, add_sub_cancel_right]

private def depthCubeEquiv (y v : Vec d) (r : ℝ) :
    openCube y r ≃ openCube (y + v) r where
  toFun x := ⟨x.1 + v, (depthCube_add_mem (v := v)).mpr x.2⟩
  invFun x := ⟨x.1 - v, (depthCube_add_mem (v := v)).mp (by simpa only [sub_add_cancel] using x.2)⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv x := Subtype.ext (sub_add_cancel _ _)

private theorem depth_dataSeminorm_add (y v : Vec d) (r : ℝ) (g : Vec d → Vec d) :
    holdercutDataSeminorm (openCube y r) (fun x => g (x + v)) =
      holdercutDataSeminorm (openCube (y + v) r) g := by
  have hd (x z : Vec d) : euclideanDist (x + v) (z + v) = euclideanDist x z := by
    rw [euclideanDist, euclideanDist, add_sub_add_right_eq_sub]
  refine le_antisymm ?_ ?_
  · simp only [holdercutDataSeminorm, iSup_le_iff]
    intro x hx z hz hne
    rw [← hd x z]
    exact le_iSup_of_le (x + v) (le_iSup_of_le (depthCube_add_mem.mpr hx)
      (le_iSup_of_le (z + v) (le_iSup_of_le (depthCube_add_mem.mpr hz)
        (le_iSup_of_le (fun he => hne (add_right_cancel he)) le_rfl))))
  · simp only [holdercutDataSeminorm, iSup_le_iff]
    intro x hx z hz hne
    have hx₀ : x - v ∈ openCube y r :=
      (depthCube_add_mem (v := v)).mp (by simpa only [sub_add_cancel] using hx)
    have hz₀ : z - v ∈ openCube y r :=
      (depthCube_add_mem (v := v)).mp (by simpa only [sub_add_cancel] using hz)
    have hne₀ : x - v ≠ z - v := fun he => hne (sub_left_injective he)
    have hh := hd (x - v) (z - v)
    rw [sub_add_cancel, sub_add_cancel] at hh
    rw [hh]
    refine le_iSup_of_le (x - v) (le_iSup_of_le hx₀
      (le_iSup_of_le (z - v) (le_iSup_of_le hz₀ (le_iSup_of_le hne₀ ?_))))
    rw [sub_add_cancel, sub_add_cancel]

private theorem depth_norm_add (y v : Vec d) (r : ℝ) (f : Vec d → ℝ) :
    normalizedL2On (openCube (y + v) r) f =
      normalizedL2On (openCube y r) (fun x => f (x + v)) := by
  rw [← translateSet_depthCube, normalizedL2On, normalizedL2On,
    Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]

private theorem depth_datum_add (j : ℤ) (y v : Vec d) (s : ℝ)
    (u : Vec d → ℝ) (g : Vec d → Vec d) :
    holdercutEstimateDatum j (y + v) s u g =
      holdercutEstimateDatum j y s (fun x => u (x + v)) (fun x => g (x + v)) := by
  unfold holdercutEstimateDatum normalizedCubeOscillation
  dsimp only
  rw [depth_norm_add, depth_dataSeminorm_add, ← translateSet_depthCube y v (3 ^ j),
    Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]

private theorem depth_weak_cast {U V : Set (Vec d)} (e : U = V)
    {a : CoeffField d} {u : H1Function U} {g : Vec d → Vec d}
    (hu : IsDivFormWeakSolutionOn a U u g) : IsDivFormWeakSolutionOn a V (castH1 e u) g := by
  subst e
  exact hu

private theorem depth_admissible_translate (j m : ℤ) (y v : Vec d) (ω : ShellSequence d)
    (nu s alpha Creg : ℝ) (N : ℕ) :
    let Q := openCube y (3 ^ j)
    let Q' := openCube (y + v) (3 ^ j)
    letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
    letI : CompactSpace (closure Q') := isCompact_iff_compactSpace.1
      (localDepth_isCompact_closure j (y + v))
    LocalDepthAdmissible j y nu s alpha Creg
      (CoarseObservables.localCutoff Q m (ShellField.translateSequence v ω)) N →
    LocalDepthAdmissible j (y + v) nu s alpha Creg (CoarseObservables.localCutoff Q' m ω) N := by
  classical
  intro Q Q' hadm sign g hg u hu
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
  let : CompactSpace (closure Q') := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j (y + v))
  have hQe : translateSet v Q = Q' := translateSet_depthCube y v _
  let u₀ := H1Function.untranslate v (castH1 hQe.symm u)
  have he (x : Vec d) : u₀.toFun x = u.toFun (x + v) := by
    simp only [u₀, H1Function.untranslate_toFun, castH1_toFun]
  have hgrad (x : Vec d) : u₀.grad x = u.grad (x + v) := by
    simp only [u₀, H1Function.untranslate_grad, castH1_grad]
  have hcut (x : Q) :
      CoarseObservables.localCutoff Q' m ω ⟨x.1 + v, subset_closure ((depthCube_add_mem (v := v)).mpr x.2)⟩ =
        CoarseObservables.localCutoff Q m (ShellField.translateSequence v ω) ⟨x, subset_closure x.2⟩ := by
    have e : (fun x => x + v) '' Q = Q' := CoarseObservables.localCutoff_translate_openCube y v _
    have htransport (W : Set (Vec d)) (hW : (fun x => x + v) '' Q = W)
        [CompactSpace (closure W)] (hxW : x.1 + v ∈ closure W) :
        CoarseObservables.localCutoff W m ω ⟨x.1 + v, hxW⟩ =
          CoarseObservables.localCutoff Q m (ShellField.translateSequence v ω)
            ⟨x, subset_closure x.2⟩ := by
      subst W
      exact CoarseObservables.localCutoff_translate Q v m ω ⟨x, subset_closure x.2⟩
    exact htransport Q' e _

  have hw := isDivFormWeakSolutionOn_untranslate v (depth_weak_cast hQe.symm hu)
  have hu₀ : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) +
      if hx : x ∈ Q then
        if sign then CoarseObservables.localCutoff Q m (ShellField.translateSequence v ω)
          ⟨x, subset_closure hx⟩ else
          -CoarseObservables.localCutoff Q m (ShellField.translateSequence v ω) ⟨x, subset_closure hx⟩
      else 0) Q u₀ (fun x => g (x + v)) := by
    intro φ
    rw [← hw φ]
    apply setIntegral_congr_fun
    · change MeasurableSet (openCube y (3 ^ j))
      rw [openCube_eq_supBall _ (by positivity)]
      exact Metric.isOpen_ball.measurableSet
    · intro x hx
      have hx' : x + v ∈ openCube (y + v) (3 ^ j) := (depthCube_add_mem (v := v)).mpr hx
      dsimp only
      rw [dite_eq_left hx, dite_eq_left hx', hcut ⟨x, hx⟩]
  have hg₀ : holdercutDataSeminorm Q (fun x => g (x + v)) < ⊤ :=
    (depth_dataSeminorm_add y v _ g).trans_lt hg
  obtain ⟨⟨f, hfae, hf⟩, henergy⟩ := hadm sign _ hg₀ u₀ hu₀
  constructor
  · refine ⟨fun x => f (x - v), ?_, ?_⟩
    · have hpush := (measurePreserving_subRight_restrict_translateSet v
        (openCube y (3 ^ (j - 1)))).quasiMeasurePreserving.ae hfae
      change ∀ᵐ x ∂volume.restrict (openCube (y + v) (3 ^ (j - 1))), f (x - v) = u.toFun x
      rw [translateSet_depthCube y v (3 ^ (j - 1))] at hpush
      exact hpush.mono fun x hx => by
        change f (x - v) = u₀.toFun (x - v) at hx
        rw [he, sub_add_cancel] at hx
        exact hx
    · intro x hx z hz
      have hx₀ : x - v ∈ openCube y (3 ^ (j - 1)) :=
        (depthCube_add_mem (v := v)).mp (by simpa only [sub_add_cancel] using hx)
      have hz₀ : z - v ∈ openCube y (3 ^ (j - 1)) :=
        (depthCube_add_mem (v := v)).mp (by simpa only [sub_add_cancel] using hz)
      have hh := hf (x - v) hx₀ (z - v) hz₀
      have hfun : u₀.toFun = fun w => u.toFun (w + v) := funext he
      simp only [hfun, ← depth_datum_add, euclideanDist, sub_sub_sub_cancel_right] at hh
      exact hh
  · intro x hx n hn
    have hx₀ : x - v ∈ openCube y (3 ^ (j - 1)) :=
      (depthCube_add_mem (v := v)).mp (by simpa only [sub_add_cancel] using hx)
    have hh := henergy (x - v) hx₀ n hn
    change _ ≤ _ at hh
    simp only [hgrad, depth_dataSeminorm_add] at hh
    let F (z : Vec d) := Real.sqrt (vecNormSq (u.grad z))
    rw [← depth_norm_add (x - v) v (3 ^ n) F, sub_add_cancel,
      ← depth_norm_add y v (3 ^ j) F] at hh
    exact hh

private theorem depth_summable_translate (j m : ℤ) (y v : Vec d) (ω : ShellSequence d) :
    (Summable (fun l : ℕ => ⨆ x : openCube y (3 ^ j),
      matrixOperatorNorm (ShellField.translateSequence v ω (m - (l : ℤ)) x.1))) ↔
    (Summable (fun l : ℕ => ⨆ x : openCube (y + v) (3 ^ j),
      matrixOperatorNorm (ω (m - (l : ℤ)) x.1))) := by
  have he (l : ℕ) :
      (⨆ x : openCube y (3 ^ j),
        matrixOperatorNorm (ShellField.translateSequence v ω (m - (l : ℤ)) x.1)) =
      (⨆ x : openCube (y + v) (3 ^ j), matrixOperatorNorm (ω (m - (l : ℤ)) x.1)) := by
    let F (x : openCube (y + v) (3 ^ j)) := matrixOperatorNorm (ω (m - (l : ℤ)) x.1)
    let e := depthCubeEquiv y v (3 ^ j)
    change (⨆ x, F (e x)) = ⨆ z, F z
    unfold iSup
    rw [show (range fun x => F (e x)) = range F from e.surjective.range_comp F]
  simp only [he]

private theorem depth_translate_back (v : Vec d) (ω : ShellSequence d) :
    ShellField.translateSequence (-v) (ShellField.translateSequence v ω) = ω := by
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, neg_add_cancel_right]

private theorem depth_sublevel_translate (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {alpha Creg : ℝ} (hα : alpha ≤ 1) (hC : 0 ≤ Creg)
    (j m : ℤ) (y v : Vec d) (ω : ShellSequence d) (N : ℕ)
    (h : localCutoffDepth hP nu alpha Creg j m y (ShellField.translateSequence v ω) ≤ (N : ℕ∞)) :
    localCutoffDepth hP nu alpha Creg j m (y + v) ω ≤ (N : ℕ∞) := by
  obtain ⟨hs, hN, hadm⟩ := (localCutoffDepth_le_coe_iff hP nu alpha Creg j m y _ N hα hC).mp h
  exact (localCutoffDepth_le_coe_iff hP nu alpha Creg j m (y + v) ω N hα hC).mpr
    ⟨(depth_summable_translate j m y v ω).mp hs, hN, depth_admissible_translate j m y v ω
      nu (effectiveDiffusivity P hP j nu) alpha Creg N hadm⟩

/-- Translation covariance holds at each sample, including infinite depths. -/
theorem localCutoffDepth_translate (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {alpha Creg : ℝ} (hα : alpha ≤ 1) (hC : 0 ≤ Creg)
    (j m : ℤ) (y v : Vec d) (ω : ShellSequence d) :
    localCutoffDepth hP nu alpha Creg j m (y + v) ω =
      localCutoffDepth hP nu alpha Creg j m y (ShellField.translateSequence v ω) := by
  have h (N : ℕ∞) :
      localCutoffDepth hP nu alpha Creg j m (y + v) ω ≤ N ↔
      localCutoffDepth hP nu alpha Creg j m y (ShellField.translateSequence v ω) ≤ N := by
    induction N using ENat.recTopCoe with
    | top => simp only [le_top]
    | coe N =>
      refine ⟨fun h => ?_, depth_sublevel_translate hP nu hα hC j m y v ω N⟩
      have ht := depth_sublevel_translate hP nu hα hC j m (y + v) (-v)
        (ShellField.translateSequence v ω) N
      rw [depth_translate_back, add_neg_cancel_right] at ht
      exact ht h
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end SpontaneousStochasticity.Depth
