module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Affine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Presheaf
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_TwistAdams

/-!
# Hodge–Tate classes on the induced formal étale charts

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17346–17385). Let `X` be smooth over `A/I` and let
`U_p^(1)` be the formal étale chart of the Adams pullback induced by an affine étale chart `U` of
`X`. The cohomology of the derived sections of the Hodge–Tate sheaf complex on `U_p^(1)` is
identified with the classes of the Adams diagonal of a presentation of `U`, hence with the sections
of the twisted continuous forms on `U_p^(1)`. All identifications respect restriction.

These are statements about the presheaf `U ↦ Hʲ(RΓ(U_p^(1), -))` on charts induced from `X`. They
do not describe the cohomology sheaves of the complex, and it is not claimed that the induced charts
generate the étale topology of the Adams pullback.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open SiteSquare CechCochains Masullo.Foundations.PrismaticSite.SectionModels
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The presheaf `V ↦ Hʲ(RΓ(V, K))` for the Hodge–Tate
complex `K` of the Adams pullback, on all of its formal étale charts. -/
@[expose] def chartCohomology (j : ℕ) :
    (FormalEt (adamsOver p N f))ᵒᵖ ⥤ ModuleCat.{u + 1} C :=
  sectionCohomology (adamsOver p N f) C (adamsHodgeTateSheaf p N f) j

section Charts

/-- The structure map of the coordinate ring of an affine étale chart. -/
theorem chartRing_spec (U : X.AffineEtale) :
    Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) (chartRing f U))) = chartHom U ≫ f :=
  Spec.map_preimage _

theorem chartRingMap_over {U V : X.AffineEtale} (r : U ⟶ V) :
    Spec.map (CommRingCat.ofHom (chartRingMap f r).toRingHom) ≫ chartHom V ≫ f =
      chartHom U ≫ f :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (chartSpec_hom r))

/-- The map of formal charts induced by a map of étale charts covers the map of spectra. -/
theorem adamsCharts_covers {U V : X.AffineEtale} (r : U ⟶ V) :
    Covers N p (Spec.map (CommRingCat.ofHom (chartRingMap f r).toRingHom))
      ((adamsCharts p N f).map r).left := by
  let := adamsAlgebra p N
  exact fun n => completionHom_proj (completedBP p N) (g := chartHom V ≫ f) (q := chartHom U ≫ f)
    (chartSpec r) (chartRingMap_over f r) n

end Charts

section Chart

variable {U : X.AffineEtale} (M : Presentation N p (chartRing f U))

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The derived sections of the Hodge–Tate complex on
the induced chart `U_p^(1)`, computed by the quotient cochains of the Adams diagonal of a presentation
of `U`. -/
@[expose] def chartComplex [Smooth f] :
    (chartSections (adamsOver p N f) C ((adamsCharts p N f).obj U)).obj
      (adamsHodgeTateSheaf p N f) ≅ real (cech (M.D.algebras ⋙ cartierFibre J)) :=
  (adamsHodgeTateEval p N f ((adamsCharts p N f).obj U)).symm ≪≫
    reducedDiagonal M (chartRing_spec f U)

/-- The identification is compatible with the reduced comparison from prismatic cohomology. -/
theorem chartComplex_comparison [Smooth f] :
    reducedComparison (adamsOver p N f) (Ideal.Quotient.mk (Prism.ideal (PrismCat.prism Q)))
        ((adamsCharts p N f).obj U) ≫ (chartComplex p N f M).hom =
      (reducedDiagonal M (chartRing_spec f U)).hom :=
  (adamsHodgeTateEval p N f ((adamsCharts p N f).obj U)).hom_inv_id_assoc _

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The canonical map from the prismatic cohomology of
`U_p^(1)` to the derived sections of the Hodge–Tate complex is, on the marked Adams diagonal, the
termwise quotient modulo `J`. -/
theorem chartComplex_unit [Smooth f] :
    (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).adjunction.unit.app
        (RGammaDelta (completedBP p N) ((adamsCharts p N f).obj U).obj) ≫
      (ModuleCat.restrictScalars.{u + 1} (Ideal.Quotient.mk J)).mapDerivedCategory.map
        (reducedComparison (adamsOver p N f) (Ideal.Quotient.mk (Prism.ideal (PrismCat.prism Q)))
          ((adamsCharts p N f).obj U) ≫ (chartComplex p N f M).hom) =
    (diagonalSections M (chartRing_spec f U)).hom ≫
      act (CechCochains.res (Ideal.Quotient.mk J)) (reduceMap J M.D.algebras) :=
  (congrArg (fun k => _ ≫ (ModuleCat.restrictScalars.{u + 1}
    (Ideal.Quotient.mk J)).mapDerivedCategory.map k) (chartComplex_comparison p N f M)).trans
      (reducedDiagonal_unit M (chartRing_spec f U))

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The cohomology in degree `j` of the derived sections
of the Hodge–Tate complex on the induced chart `U_p^(1)` is the module of classes of a presentation
of `U`. -/
@[expose] def chartClasses [Smooth f] (j : ℕ) :
    (chartCohomology p N f j).obj (op ((adamsCharts p N f).obj U)) ≅
      (ModuleCat.uliftFunctor.{u + 1, u} C).obj (M.classes j) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).mapIso
      (adamsHodgeTateEval p N f ((adamsCharts p N f).obj U)).symm ≪≫
    affineClasses M (chartRing_spec f U) j

/-- The identification of cohomology is induced by the identification of complexes. -/
theorem chartClasses_hom [Smooth f] (j : ℕ) : (chartClasses p N f M j).hom =
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map (chartComplex p N f M).hom ≫
      (liftedHomology ((affineCochains (CompletedBase G p ⧸ J)).obj
        (M.D.algebras ⋙ cartierFibre J)) j).hom :=
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)
  let e := (adamsHodgeTateEval p N f ((adamsCharts p N f).obj U)).inv
  (congrArg (H.map e ≫ ·) (affineClasses_hom M (chartRing_spec f U) j)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (H.map_comp _ _).symm))

private theorem transport_square {D E : Type*} [Category* D] [Category* E] (H : D ⥤ E)
    {a a' b b' : D} (e : a ≅ b) (e' : a' ≅ b') {k : a ⟶ a'} {m : b ⟶ b'} {x x' : E}
    {c : H.obj a ⟶ x} {c' : H.obj a' ⟶ x'} {n : x ⟶ x'} (h : e.hom ≫ m = k ≫ e'.hom)
    (h' : H.map k ≫ c' = c ≫ n) :
    H.map m ≫ H.map e'.inv ≫ c' = (H.map e.inv ≫ c) ≫ n := by
  have h₁ : m ≫ e'.inv = e.inv ≫ k := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← H.map_comp, h₁, H.map_comp, Category.assoc, h', Category.assoc]

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The identification with classes respects the actual
restriction of derived sections between the induced charts, for presentations chosen independently
on the two charts. -/
theorem chartClasses_restrict [Smooth f] {V : X.AffineEtale} (r : U ⟶ V)
    (M' : Presentation N p (chartRing f V)) (j : ℕ) :
    (chartCohomology p N f j).map ((adamsCharts p N f).map r).op ≫ (chartClasses p N f M j).hom =
      (chartClasses p N f M' j).hom ≫
        (ModuleCat.uliftFunctor.{u + 1, u} C).map (M'.map M (chartRingMap f r) j) :=
  transport_square (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ))
    (adamsHodgeTateEval p N f ((adamsCharts p N f).obj V))
    (adamsHodgeTateEval p N f ((adamsCharts p N f).obj U))
    (reducedComparison_natural (adamsOver p N f)
      (Ideal.Quotient.mk (Prism.ideal (PrismCat.prism Q))) ((adamsCharts p N f).map r))
    (affineClasses_restrict M' M (chartRing_spec f V) (chartRing_spec f U) (chartRingMap f r)
      (chartRingMap_over f r) (adamsCharts_covers p N f r) j)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. Independence of the presentation of a chart. -/
theorem chartClasses_change [Smooth f] (M' : Presentation N p (chartRing f U)) (j : ℕ) :
    (chartClasses p N f M' j).hom = (chartClasses p N f M j).hom ≫
      (ModuleCat.uliftFunctor.{u + 1, u} C).map (M.map M' (AlgHom.id _ _) j) :=
  (congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map
    (adamsHodgeTateEval p N f ((adamsCharts p N f).obj U)).inv ≫ ·)
      (affineClasses_change M (chartRing_spec f U) M' j)).trans (Category.assoc _ _ _).symm

end Chart

section Presheaf

variable (M : (U : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj U)) (j : ℕ)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. On the charts induced from `X`, the presheaf of
cohomology of derived sections of the Hodge–Tate complex is the presheaf of classes of any choice of
presentations. -/
@[expose] def chartClassesIso [Smooth f] : (adamsCharts p N f).op ⋙ chartCohomology p N f j ≅
    classPresheaf (chartRings f) M j ⋙ ModuleCat.uliftFunctor.{u + 1, u} C :=
  NatIso.ofComponents (fun U => chartClasses p N f (U := U.unop) (M U) j)
    (fun {U V} r => chartClasses_restrict p N f (M V) r.unop (M U) j)

theorem chartClassesIso_app [Smooth f] (U : X.AffineEtaleᵒᵖ) :
    (chartClassesIso p N f M j).hom.app U =
    (chartClasses p N f (U := U.unop) (M U) j).hom := by rfl

/-- Independence of the presentations, on the whole presheaf. -/
theorem chartClassesIso_change [Smooth f]
    (M' : ∀ U : X.AffineEtaleᵒᵖ, Presentation N p ((chartRings f).obj U)) :
    chartClassesIso p N f M' j = chartClassesIso p N f M j ≪≫
      Functor.isoWhiskerRight (changePresentation (chartRings f) M M' j)
        (ModuleCat.uliftFunctor.{u + 1, u} C) := by
  refine Iso.ext (NatTrans.ext (funext fun U => ?_))
  refine (chartClasses_change p N f (U := U.unop) (M U) (M' U) j).trans ?_
  exact congrArg (fun k => (chartClasses p N f (U := U.unop) (M U) j).hom ≫
    (ModuleCat.uliftFunctor.{u + 1, u} C).map k)
      (changePresentation_app (chartRings f) M M' j U).symm

/-- Paper: Complete Theorem II.3.8.3.1, p. 209, Equation (2:eq:p-ht-forms) on induced charts. The
sections of `Ω̂ʲ{-j}` on `U_p^(1)` are the cohomology in degree `j` of the derived sections of the
Hodge–Tate complex on `U_p^(1)`, compatibly with restriction between the charts induced from `X`.

Scope: this is a statement on presheaves of induced charts. The printed theorem concerns the
cohomology sheaves of the complex. -/
@[expose] def chartFormsIso [Smooth f] :
    (adamsCharts p N f).op ⋙ (twistedOmega (adamsOver p N f) j 0).obj ≅
    (adamsCharts p N f).op ⋙ chartCohomology p N f j :=
  (adamsTwistedFormsIso p N f j).symm ≪≫
    Functor.isoWhiskerRight (comparisonIso (chartRings f) M j)
      (ModuleCat.uliftFunctor.{u + 1, u} C) ≪≫ (chartClassesIso p N f M j).symm

private theorem cancel_outer {D : Type*} [Category* D] {a b c d : D} (x : a ≅ b) (y : a ≅ c)
    (t : d ≅ c) : x.hom ≫ (x.symm ≪≫ y ≪≫ t.symm).hom ≫ t.hom = y.hom := by
  simp

/-- On each chart the comparison is determined by the affine Hodge–Tate comparison and the
identification of cohomology with classes. -/
theorem chartFormsIso_app [Smooth f] (U : X.AffineEtaleᵒᵖ) :
    (adamsTwistedFormsIso p N f j).hom.app U ≫ (chartFormsIso p N f M j).hom.app U ≫
        (chartClasses p N f (U := U.unop) (M U) j).hom =
      (ModuleCat.uliftFunctor.{u + 1, u} C).map ((M U).iso j).hom := by
  exact (NatTrans.congr_app (cancel_outer (adamsTwistedFormsIso p N f j)
    (Functor.isoWhiskerRight (comparisonIso (chartRings f) M j)
      (ModuleCat.uliftFunctor.{u + 1, u} C)) (chartClassesIso p N f M j)) U).trans
    (congrArg (ModuleCat.uliftFunctor.{u + 1, u} C).map
      (comparisonIso_hom_app (chartRings f) M j U))

private theorem cancel_choices {D : Type*} [Category* D] {a b b' c : D} (x : a ≅ b) (y : a ≅ b')
    (t : c ≅ b) (t' : c ≅ b') (h : t' = t ≪≫ x.symm ≪≫ y) : x ≪≫ t.symm = y ≪≫ t'.symm := by
  subst h
  ext
  simp

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The comparison with twisted forms does not depend on
the presentations of the charts. -/
theorem chartFormsIso_independent [Smooth f]
    (M' : ∀ U : X.AffineEtaleᵒᵖ, Presentation N p ((chartRings f).obj U)) :
    chartFormsIso p N f M j = chartFormsIso p N f M' j := by
  refine congrArg ((adamsTwistedFormsIso p N f j).symm ≪≫ ·) (cancel_choices _ _ _ _ ?_)
  refine (chartClassesIso_change p N f M j M').trans
    (congrArg (chartClassesIso p N f M j ≪≫ ·) ?_)
  exact Iso.ext (CategoryTheory.Functor.whiskerRight_comp _ _ _)

end Presheaf

section Choice

/-- A presentation of every affine étale chart, by a finite set of generators and an Adams
diagonal, chosen independently on each chart. -/
def chartPresentation [Smooth f] (U : X.AffineEtaleᵒᵖ) : Presentation N p ((chartRings f).obj U) :=
  letI : Algebra.Smooth (A ⧸ G.I) ((chartRings f).obj U) := chartRing_smooth f U.unop
  let h := Algebra.FiniteType.out (R := A ⧸ G.I) (A := (chartRings f).obj U)
  let V := (chart_exists N (chartRing_smooth f U.unop) h.choose h.choose_spec).choose
  let e := (resolutions_exist N V p).choose_spec
  ⟨V, e.choose, e.choose_spec.2⟩

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The comparison of twisted forms with the cohomology
of derived sections on induced charts, with no choice of presentations left in the statement. -/
@[expose] def chartHodgeTate [Smooth f] (j : ℕ) :
    (adamsCharts p N f).op ⋙ (twistedOmega (adamsOver p N f) j 0).obj ≅
      (adamsCharts p N f).op ⋙ chartCohomology p N f j :=
  chartFormsIso p N f (chartPresentation p N f) j

/-- The canonical comparison is the one given by any presentations of the charts. -/
theorem chartHodgeTate_eq [Smooth f]
    (M : ∀ U : X.AffineEtaleᵒᵖ, Presentation N p ((chartRings f).obj U))
    (j : ℕ) : chartHodgeTate p N f j = chartFormsIso p N f M j :=
  chartFormsIso_independent p N f (chartPresentation p N f) j M

end Choice

end Masullo.ADIV.PrimeComparison.HodgeTateChart
