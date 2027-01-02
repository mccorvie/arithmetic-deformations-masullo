module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Transition
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Sheaf

/-!
# From Hodge–Tate classes on charts to the cohomology sheaves

Complete, Theorem II.3.8.3.1 and Proposition II.3.8.3.2, pp. 209–210 (TeX 17346–17423). On the full
formal étale site of the Adams pullback, the cohomology sheaf `Hʲ` of the Hodge–Tate complex is the
sheafification of `V ↦ Hʲ(RΓ(V, -))`. The same holds for the reductions modulo `I ^ n`. On the
formal charts `U_p^(1)` induced by affine étale charts `U` of `X`, the comparison of
`HodgeTateChartClasses` gives a natural map from the twisted continuous forms to `Hʲ`.

These results do not prove the printed theorem. The map from forms is constructed on induced charts
only, it is not shown to be an isomorphism onto the sections of `Hʲ`, and it is not claimed that the
induced charts generate the étale topology of the Adams pullback.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
attribute [local instance] HasDerivedCategory.standard

universe u

section Thickened

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P) (n j : ℕ)

local notation "Bn" => PrismCat.carrier (ObjectProperty.FullSubcategory.obj P) ⧸
  Prism.ideal (PrismCat.prism (ObjectProperty.FullSubcategory.obj P)) ^ n

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The cohomology sheaf of the reduction modulo `I ^ n`
is the sheafification of the cohomology of its derived sections. -/
@[expose] def thickenedSheafifiedCohomology :
    (presheafToSheaf (JEt X) (ModuleCat.{u + 1} Bn)).obj
        (sectionCohomology X Bn (thickenedSheaf X n) j) ≅
      (DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} Bn)) (j : ℤ)).obj
        (thickenedSheaf X n) :=
  sheafifiedCohomology X Bn (thickenedSheaf X n) j

/-- The canonical map to the cohomology sheaf of the reduction modulo `I ^ n`, on all charts. -/
@[expose] def thickenedToCohomologySheaf :
    sectionCohomology X Bn (thickenedSheaf X n) j ⟶
      ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} Bn)) (j : ℤ)).obj
        (thickenedSheaf X n)).obj :=
  toCohomologySheaf X Bn (thickenedSheaf X n) j

theorem thickenedToCohomologySheaf_transpose :
    ((sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} Bn)).homEquiv _ _).symm
      (thickenedToCohomologySheaf X n j) = (thickenedSheafifiedCohomology X n j).hom :=
  toCohomologySheaf_transpose X Bn (thickenedSheaf X n) j

/-- On every chart `V`, the transition from the reduction modulo `I ^ n` to the Hodge–Tate complex,
taken with scalars `B / I ^ n`, is computed on classes by its effect on derived sections. -/
theorem thickenedToCohomologySheaf_transition (hn : n ≠ 0) (V : FormalEt X) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Bn) (j : ℤ)).map
        ((chartSections X Bn V).map (thickenedSheafToHodgeTate X hn)) ≫
          (toCohomologySheaf X Bn _ j).app (op V) =
      (thickenedToCohomologySheaf X n j).app (op V) ≫
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} Bn)) (j : ℤ)).map
          (thickenedSheafToHodgeTate X hn)).hom.app (op V) :=
  toCohomologySheaf_natural_app X Bn (thickenedSheafToHodgeTate X hn) j V

end Thickened

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (j : ℕ)

local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

section Adams

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The cohomology sheaf `Hʲ` of the Hodge–Tate complex
on the full formal étale site of the Adams pullback. -/
@[expose] def adamsCohomologySheaf : Sheaf (JEt (adamsOver p N f)) (ModuleCat.{u + 1} C) :=
  (DerivedCategory.homologyFunctor (Sheaf (JEt (adamsOver p N f)) (ModuleCat.{u + 1} C))
    (j : ℤ)).obj (adamsHodgeTateSheaf p N f)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The cohomology sheaf `Hʲ` of the Hodge–Tate complex
is the sheafification of `V ↦ Hʲ(RΓ(V, -))` on all formal étale charts. -/
@[expose] def adamsSheafifiedCohomology :
    (presheafToSheaf (JEt (adamsOver p N f)) (ModuleCat.{u + 1} C)).obj
        (chartCohomology p N f j) ≅ adamsCohomologySheaf p N f j :=
  sheafifiedCohomology (adamsOver p N f) C (adamsHodgeTateSheaf p N f) j

/-- The canonical map from the cohomology of derived sections of the Hodge–Tate complex to its
cohomology sheaf, on all formal étale charts of the Adams pullback. -/
@[expose] def adamsToCohomologySheaf :
    chartCohomology p N f j ⟶ (adamsCohomologySheaf p N f j).obj :=
  toCohomologySheaf (adamsOver p N f) C (adamsHodgeTateSheaf p N f) j

theorem adamsToCohomologySheaf_transpose :
    ((sheafificationAdjunction (JEt (adamsOver p N f)) (ModuleCat.{u + 1} C)).homEquiv _ _).symm
      (adamsToCohomologySheaf p N f j) = (adamsSheafifiedCohomology p N f j).hom :=
  toCohomologySheaf_transpose (adamsOver p N f) C (adamsHodgeTateSheaf p N f) j

end Adams

section Reindex

variable {D₁ D₂ E : Type*} [Category* D₁] [Category* D₂] [Category* E] (F : D₁ ⥤ D₂)
  {R R' R'' : D₂ᵒᵖ ⥤ E}

private theorem reindexed_app (σ : F.op ⋙ R ⟶ F.op ⋙ R') (t : R' ⟶ R'') (U : D₁ᵒᵖ) :
    (σ ≫ Functor.whiskerLeft F.op t).app U = σ.app U ≫ t.app (F.op.obj U) := by rfl

private theorem reindexed_naturality (σ : F.op ⋙ R ⟶ F.op ⋙ R') {U V : D₁} (r : U ⟶ V) :
    R.map (F.map r).op ≫ σ.app (op U) = σ.app (op V) ≫ R'.map (F.map r).op :=
  σ.naturality r.op

end Reindex

section Induced

variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.3.1, p. 209, Equation (2:eq:p-ht-forms). The natural map from the
twisted continuous forms to the cohomology sheaf of the Hodge–Tate complex, on the charts `U_p^(1)`
induced by affine étale charts `U` of `X`.

Scope: this is a map of presheaves on the affine étale charts of `X`. Its extension to all formal
étale charts of the Adams pullback, and its invertibility, are not asserted. -/
@[expose] def formsToCohomologySheaf :
    (adamsCharts p N f).op ⋙ (twistedOmega (adamsOver p N f) j 0).obj ⟶
      (adamsCharts p N f).op ⋙ (adamsCohomologySheaf p N f j).obj :=
  (chartHodgeTate p N f j).hom ≫
    Functor.whiskerLeft (adamsCharts p N f).op (adamsToCohomologySheaf p N f j)

theorem formsToCohomologySheaf_app (U : X.AffineEtaleᵒᵖ) :
    (formsToCohomologySheaf p N f j).app U = (chartHodgeTate p N f j).hom.app U ≫
      (adamsToCohomologySheaf p N f j).app ((adamsCharts p N f).op.obj U) :=
  reindexed_app (adamsCharts p N f) (chartHodgeTate p N f j).hom (adamsToCohomologySheaf p N f j) U

/-- The map from twisted forms respects restriction between induced charts. -/
theorem formsToCohomologySheaf_restrict {U V : X.AffineEtale} (r : U ⟶ V) :
    (twistedOmega (adamsOver p N f) j 0).obj.map ((adamsCharts p N f).map r).op ≫
        (formsToCohomologySheaf p N f j).app (op U) =
      (formsToCohomologySheaf p N f j).app (op V) ≫
        (adamsCohomologySheaf p N f j).obj.map ((adamsCharts p N f).map r).op :=
  reindexed_naturality (adamsCharts p N f) (formsToCohomologySheaf p N f j) r

private theorem insert_classes {D : Type*} [Category* D] {a b c d e : D} {x : a ⟶ b} {y : b ⟶ c}
    {t : c ≅ d} {z : a ⟶ d} (h : x ≫ y ≫ t.hom = z) (q : c ⟶ e) : x ≫ y ≫ q = z ≫ t.inv ≫ q := by
  simp only [← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. On each induced chart `U_p^(1)` and for any
presentations of the charts, the map from twisted forms sends a form to its affine Hodge–Tate class,
read as a class of derived sections, and then to the cohomology sheaf. -/
theorem formsToCohomologySheaf_formula
    (M : (U : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj U)) (U : X.AffineEtaleᵒᵖ) :
    (adamsTwistedFormsIso p N f j).hom.app U ≫ (formsToCohomologySheaf p N f j).app U =
      (ModuleCat.uliftFunctor.{u + 1, u} C).map ((M U).iso j).hom ≫
        (chartClasses p N f (U := U.unop) (M U) j).inv ≫
          (adamsToCohomologySheaf p N f j).app ((adamsCharts p N f).op.obj U) := by
  have e : (formsToCohomologySheaf p N f j).app U = (chartFormsIso p N f M j).hom.app U ≫
      (adamsToCohomologySheaf p N f j).app ((adamsCharts p N f).op.obj U) :=
    (formsToCohomologySheaf_app p N f j U).trans
      (congrArg (fun k => k.hom.app U ≫ _) (chartHodgeTate_eq p N f M j))
  exact (congrArg (_ ≫ ·) e).trans (insert_classes (chartFormsIso_app p N f M j U) _)

end Induced

end Masullo.ADIV.PrimeComparison.HodgeTateChart
