module

public import IntermittentField.Signed.Mollify.Pairing
public import IntermittentField.Signed.Mollify.Div
import IntermittentField.Signed.Mollify.Rep
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# Functionals on `H^s` fields with compact support in `O`, and the mollified pairing

`sections/07-inviscid.tex:219-225`. `SgdrAdm s O f` says `f ∈ H^s(ℝ^d)` has compact support in `O`. A
functional `T` that is linear and `H^s`-bounded on this class is `SgmolBounded` (`sgdr_bounded`), and then
`⟨T, S_ε φ_ε⟩ → ⟨T, φ⟩` (`sgdr_tendsto`), without the density clause `happ` of `sgmol_pairing_tendsto`
(`sgdr_happ`: mollify `φ` and use the bound).
-/

public section

namespace IntermittentField

open MeasureTheory Metric Filter Topology SpontaneousStochasticity Homogenization

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `f ∈ H^s(ℝ^d)` with compact support in `O`. -/
@[expose] def SgdrAdm (s : ℝ) (O : Set E) (f : E → ℝ) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ O ∧ ∃ C, HasSobolevNormLE s (fun y : Vec d ↦ f (WithLp.toLp 2 y)) C

/-- Test functions are in the class. -/
theorem SgdrAdm.of_test {s : ℝ} {O : Set E} {f : E → ℝ} (hf : f ∈ SgmolTest O) : SgdrAdm s O f :=
  ⟨hf.2.1, hf.2.2, _, sgmol_hasSobolevNormLE_J s hf.1 hf.2.1⟩

/-- The class is closed under real-linear combinations. -/
theorem SgdrAdm.comb {s : ℝ} {O : Set E} {f g : E → ℝ} (hf : SgdrAdm s O f) (hg : SgdrAdm s O g) (a b : ℝ) :
    SgdrAdm s O (a • f + b • g) := by
  refine ⟨HasCompactSupport.add (hf.1.smul_left (f := fun _ ↦ a)) (hg.1.smul_left (f := fun _ ↦ b)),
    (tsupport_add _ _).trans (Set.union_subset ?_ ?_), ?_⟩
  · exact (tsupport_smul_subset_right (fun _ : E ↦ a) f).trans hf.2.1
  · exact (tsupport_smul_subset_right (fun _ : E ↦ b) g).trans hg.2.1
  · obtain ⟨A, hA⟩ := hf.2.2
    obtain ⟨B, hB⟩ := hg.2.2
    exact ⟨_, by simpa using ivreg_hasSobolevNormLE_lin a b hA hB⟩

/-- A linear `H^s`-bounded functional on the class is `SgmolBounded`. -/
theorem sgdr_bounded {s : ℝ} {O : Set E} {T : (E → ℝ) → ℝ}
    (hlin : ∀ f g, SgdrAdm s O f → SgdrAdm s O g → ∀ a b : ℝ, T (a • f + b • g) = a * T f + b * T g)
    (hbd : ∃ C, ∀ f, SgdrAdm s O f → ∀ B, HasSobolevNormLE s (fun y : Vec d ↦ f (WithLp.toLp 2 y)) B →
      |T f| ≤ C * B) : SgmolBounded s O T :=
  ⟨fun f hf g hg a b ↦ hlin f g (.of_test hf) (.of_test hg) a b,
    hbd.imp fun _ h f hf _ hB ↦ h f (.of_test hf) _ hB⟩

/-- **Density clause**: for `φ` continuous in the class, test functions `S_ε φ` approximate `φ` in `H^s`
and `T (S_ε φ) → T φ`. -/
theorem sgdr_happ {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hnn : ∀ x, 0 ≤ ρ x) (hint : ∫ x, ρ x = 1)
    (hsupp : tsupport ρ ⊆ ball 0 1) {s : ℝ} {O : Set E} (hO : IsOpen O) {T : (E → ℝ) → ℝ}
    (hlin : ∀ f g, SgdrAdm s O f → SgdrAdm s O g → ∀ a b : ℝ, T (a • f + b • g) = a * T f + b * T g)
    (hbd : ∃ C, ∀ f, SgdrAdm s O f → ∀ B, HasSobolevNormLE s (fun y : Vec d ↦ f (WithLp.toLp 2 y)) B →
      |T f| ≤ C * B) {φ : E → ℝ} (hφc : Continuous φ) (hφ : SgdrAdm s O φ) :
    ∀ δ > 0, ∃ ψ ∈ SgmolTest O,
      HasSobolevNormLE s (fun y : Vec d ↦ ψ (WithLp.toLp 2 y) - φ (WithLp.toLp 2 y)) δ ∧ |T ψ - T φ| ≤ δ := by
  intro δ hδ
  obtain ⟨C, hC⟩ := hbd
  set K := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hδ' : 0 < δ / (K + 1) := by positivity
  obtain ⟨r, hr, hrO⟩ := hφ.1.isCompact.exists_thickening_subset_open hO hφ.2.1
  obtain ⟨B, hB⟩ := hφ.2.2
  have h1 := sgmol_tendsto hρ hnn hint hsupp s hB hδ'
  obtain ⟨ε, hε1, hε2⟩ := (h1.and (Ioo_mem_nhdsGT hr)).exists
  have hε : 0 < ε := hε2.1
  have hmem : sgmolS ρ ε φ ∈ SgmolTest O :=
    sgmolS_mem hρ hsupp hε hφc hφ.1 fun x hx ↦
      (ball_subset_thickening hx ε).trans ((thickening_mono hε2.2.le _).trans hrO)
  refine ⟨sgmolS ρ ε φ, hmem, ivreg_hasSobolevNormLE_le hε1 (div_le_self hδ.le (by linarith)), ?_⟩
  have hadm := (SgdrAdm.of_test (s := s) hmem).comb hφ 1 (-1)
  have hfun : (fun y : Vec d ↦ ((1 : ℝ) • sgmolS ρ ε φ + (-1 : ℝ) • φ) (WithLp.toLp 2 y)) =
      fun y ↦ sgmolS ρ ε φ (WithLp.toLp 2 y) - φ (WithLp.toLp 2 y) := by
    funext y; simp [sub_eq_add_neg]
  have hb := hC _ hadm (δ / (K + 1)) (hfun ▸ hε1)
  rw [hlin _ _ (.of_test hmem) hφ 1 (-1)] at hb
  have : |T (sgmolS ρ ε φ) - T φ| ≤ K * (δ / (K + 1)) := by
    simpa [sub_eq_add_neg] using hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ'.le)
  refine this.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- **`⟨T, S_ε φ_ε⟩ → ⟨T, φ⟩`** (07:225) for a linear `H^s`-bounded functional on the fields in `H^s` with
compact support in `O`, when `φ_ε → φ` in `H^s`. -/
theorem sgdr_tendsto {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hnn : ∀ x, 0 ≤ ρ x) (hint : ∫ x, ρ x = 1)
    (hsupp : tsupport ρ ⊆ ball 0 1) {s : ℝ} {O : Set E} (hO : IsOpen O) {T : (E → ℝ) → ℝ}
    (hlin : ∀ f g, SgdrAdm s O f → SgdrAdm s O g → ∀ a b : ℝ, T (a • f + b • g) = a * T f + b * T g)
    (hbd : ∃ C, ∀ f, SgdrAdm s O f → ∀ B, HasSobolevNormLE s (fun y : Vec d ↦ f (WithLp.toLp 2 y)) B →
      |T f| ≤ C * B) {φ : E → ℝ} (hφc : Continuous φ) (hφ : SgdrAdm s O φ) (φ' : ℝ → E → ℝ)
    (hφ' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (φ' ε) ∧ HasCompactSupport (φ' ε) ∧
      ∀ x ∈ tsupport (φ' ε), ball x ε ⊆ O)
    (hconv : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      HasSobolevNormLE s (fun y : Vec d ↦ φ' ε (WithLp.toLp 2 y) - φ (WithLp.toLp 2 y)) δ) :
    Tendsto (fun ε ↦ T (sgmolS ρ ε (φ' ε))) (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) :=
  sgmol_pairing_tendsto hρ hnn hint hsupp hO (sgdr_bounded hlin hbd) φ'
    (sgdr_happ hρ hnn hint hsupp hO hlin hbd hφc hφ) hφ' hconv

end IntermittentField
