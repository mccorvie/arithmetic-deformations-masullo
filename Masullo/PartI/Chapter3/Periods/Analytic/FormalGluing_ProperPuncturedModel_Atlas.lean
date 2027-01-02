module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedModel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedModel_Diagram
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing

/-!
# The framed cover and the punctured cochains of its intersections

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Use the affine model charts
themselves to base change the cover. Tuples may have repetitions, and the
affine charts used to test restriction may further refine their intersection.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants ProperPunctured
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
attribute [local instance] AffineCris.cochainSigns

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ))))

local notation "Oₚ" => 𝒪[ℂ_[p.val]]
local notation "η" => sp (Subring.subtype Oₚ)
local notation "G" => Limits.pullback (structureMap d g) η
local notation "Sm" => smoothZ.FullSubcategory
local notation "c" => cyclo d
local notation "raw(" A ")" =>
  Oₚ ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (A : Sm))

section Atlas
local notation "π" => pullback.fst g (ProperBetaBMS57.base d)

/-- Scalar extension of a smooth affine open to the integral model. -/
@[expose] def openChart (s : Smooth g) {V : Z.Opens} (h : IsAffineOpen V) :=
  modelChart g d (A := integralRing g s h) h.fromSpec

theorem openChart_range (s : Smooth g) {V : Z.Opens} (h : IsAffineOpen V) :
    Set.range (openChart d g s h) = π ⁻¹' (V : Set Z) :=
  (@modelChart_range _ _ g _ _ d (integralRing g s h) h.fromSpec h.isOpenImmersion_fromSpec).trans
    (congrArg (Set.preimage π) h.range_fromSpec)

/-- The base change of the original finite affine family. -/
@[expose] def baseCover (s : Smooth g) (W : FiniteAffines Z) : Scheme.OpenCover.{0} (Limits.pullback g (ProperBetaBMS57.base d)) :=
  Scheme.Cover.mkOfCovers W.ι _ (fun i ↦ openChart d g s (W.affine i))
    (fun x ↦ by
      obtain ⟨i, hi⟩ := W.covers (π x)
      exact ⟨i, (show x ∈ Set.range (openChart d g s (W.affine i)) by
        rw [openChart_range]; exact hi)⟩)
    (fun i ↦ @modelChart_open _ _ g _ _ d (integralRing g s (W.affine i))
      (W.affine i).fromSpec (W.affine i).isOpenImmersion_fromSpec)

instance finiteBaseCover (s : Smooth g) (W : FiniteAffines Z) : Finite (baseCover d g s W).I₀ := W.finite

instance affineBaseCover (s : Smooth g) (W : FiniteAffines Z) (i : (baseCover d g s W).I₀) :
    IsAffine ((baseCover d g s W).X i) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (Oₚ ⊗[ℤ] Γ(Z, W.opens i)))))

variable (W : FiniteAffines Z) {a : SimplexCategory} (t : Fin (a.len + 1) → W.ι)

/-- The nonempty set of labels occurring in a tuple. -/
@[expose] def labels : W.intersections := ⟨Set.range t, Set.range_nonempty _⟩

/-- The full ordered intersection is the base change of the corresponding meet. -/
theorem ordered_range (s : Smooth g) (W : FiniteAffines Z)
    {a : SimplexCategory} (t : Fin (a.len + 1) → W.ι) :
    Set.range (openChart d g s (W.affine_meet (labels W t))) =
      (intersection (baseCover d g s W) (n := a) t : Set _) := by
  rw [openChart_range]
  unfold ProperPunctured.intersection
  rw [TopologicalSpace.Opens.coe_iInf]
  ext x
  rw [Set.mem_preimage, Set.mem_iInter]
  have e (i : Fin (a.len + 1)) :
      x ∈ Set.range (openChart d g s (W.affine (t i))) ↔ π x ∈ W.opens (t i) :=
    Set.ext_iff.mp (openChart_range d g s (W.affine (t i))) x
  refine Iff.trans ?_ (forall_congr' e).symm
  constructor
  · exact fun hx i ↦ W.meet_le (labels W t) (Set.mem_range_self i) hx
  · intro hx
    rw [FiniteAffines.meet, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    rintro ⟨_, i, rfl⟩
    exact hx i

variable [IsProper g]

/-- The same choice of framed opens that covers the completed rigid space. -/
def framedFamily (s : Smooth g) : FiniteAffines Z := (framed_atlas g d s).choose

theorem framedFamily_frames (s : Smooth g) (i : (framedFamily d g s).ι) :
    Nonempty (VerySmallFrame Γ(Z, (framedFamily d g s).opens i)) :=
  (framed_atlas g d s).choose_spec.1 i

theorem framedFamily_covers (s : Smooth g) (x : (model d g s).rigid.obj) :
    ∃ i, x ∈ Set.range (completedChart g d
      (A := integralRing g s ((framedFamily d g s).affine i))
      ((framedFamily d g s).affine i).fromSpec s).hom.base :=
  (framed_atlas g d s).choose_spec.2 x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Specialization of the comparison to
the base change of the framed atlas. -/
@[expose] def framedComparison (s : Smooth g) (k n : ℕ) :
    (etaleFunctor G n).obj (coefficients p k) ≅ AddCommGrpCat.uliftFunctor.{2,1}.obj
      ((completedTotal p.val (p.val ^ k)
        (chartRings (baseCover d g s (framedFamily d g s)))).homology (n + 1)) :=
  comparison d g k (baseCover d g s (framedFamily d g s)) n

end Atlas

section Chart
variable {A : Sm} (j : Spec A.obj ⟶ Z)

private theorem point_over (A : Sm) :
    sp (fibrePoint c A) ≫ (chartOpen c A).generic =
      Spec.map ((toPunctured p.val).app (CommRingCat.of (raw(A)))) := by
  let R := CommRingCat.of (raw(A))
  let u := (unit p.val).app R
  have w : (toPunctured p.val).app R = u ≫ (toAway p.val).app ((LiftConstants.completion p.val).obj R) :=
    ((toAway p.val).naturality u).symm
  let l := @algebraMap (raw(A)) (Period.coordinates c A).D _ _ (Period.coordinates c A).integral
  have he : (chartOpen c A).generic = sp l := Category.comp_id _
  refine (congrArg (sp (fibrePoint c A) ≫ ·) he).trans ?_
  refine (sp_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (congrArg Spec.map w.symm))
  exact CommRingCat.hom_ext (RingHom.ext (fibrePoint_apply c A))

/-- The affinoid point followed by the algebraic chart is exactly the leg
of the punctured diagram over the integral chart. -/
theorem chart_over :
    (sp (fibrePoint c A) ≫ genericChart g d j) ≫ pullback.fst (structureMap d g) η =
      Spec.map ((toPunctured p.val).app (CommRingCat.of (raw(A)))) ≫ modelChart g d j := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (sp (fibrePoint c A) ≫ ·) (genericChart_fst g d j)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ modelChart g d j) (point_over d A))

variable [IsProper g] (U : Scheme.OpenCover.{0} (Limits.pullback g (ProperBetaBMS57.base d)))
  [Finite U.I₀] [∀ i, IsAffine (U.X i)]
  {a : SimplexCategory} (t : Fin (a.len + 1) → U.I₀)

/-- The cochain map to any smooth chart lying over an ordered intersection. -/
@[expose] def chartRestriction (hv : Set.range (modelChart g d j) ⊆ (intersection U t : Set _)) (k : ℕ) :
    (sections (p.val ^ k)).obj (op G) ⟶
      (sections (p.val ^ k)).obj (op (Spec (CommRingCat.of (fibreTest c A).R))) :=
  (augmentation p.val (p.val ^ k) (chartAug U (structureMap d g)) (genericSquare d g)).app a ≫
    (etale (p.val ^ k)).map ((punctured p.val).map (projection U t (modelChart g d j) hv))

/-- The identification holds before taking cohomology. -/
theorem chartRestriction_eq (hv : Set.range (modelChart g d j) ⊆ (intersection U t : Set _))
    (k : ℕ) :
    chartRestriction d g j U t hv k =
      (sections (p.val ^ k)).map (sp (fibrePoint c A) ≫ genericChart g d j).op :=
  restrict_tuple p.val U (structureMap d g) t (modelChart g d j) hv (genericSquare d g)
    (p.val ^ k) _ (chart_over d g j)

end Chart
end Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel
