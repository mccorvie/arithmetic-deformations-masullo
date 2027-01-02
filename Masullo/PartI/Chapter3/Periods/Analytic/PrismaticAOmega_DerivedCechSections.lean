module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers

/-!
# Čech descent for the derived sections on the principal basis

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BS §17; BMS §§5 and 9 (Proposition 9.14). Let `F` be a
very small frame of the smooth algebra `E`. We choose one bounded below complex of injective sheaves
representing the completed period complex on the pro-étale site of `affineGeneric c E`. Its sections over
the Čech powers of the localized Kummer towers form a cosimplicial complex of presheaves on the principal
formal opens, with all restriction maps and all simplicial operators. The augmentation from the sections
over the opens `|f| = 1` into the total complex is a quasi-isomorphism. Hence `principalSections` is
represented by the total complex.

* `periodComplex_bounded`, `periodModel`: the resolution.
* `openComplex`, `cechComplexes`, `cechComplexesAugmentation`: the augmented cosimplicial complex.
* `cechDiagramComplex`: the same sections over the product of the principal opens and the simplex
  category.
* `openComplexIso`, `cechComplexesIso`, `cechComplexes_cone`: in the derived category the augmented
  cosimplicial complex is the cone `cechSectionsCone` at every simplex.
* `cechCovering`: the covering at every principal open, including the empty one.
* `openToTotal_quasiIso`, `cechDescentIso`: descent.
* `cechCovering_fibre`: the Čech powers are the fibre powers of the covering.

Scope: this is only the descent side of `SeparatedModel.map`. No map from the sections of the presheaf
`𝔸_inf` to the resolution is constructed, and no almost statement modulo `p` is proved.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial TauCeti TauCeti.AdicSpace Huber
open TopologicalSpace DerivedCategory Stacks.DerivedFunctor Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric DerivedCech
open ProperPullback
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "JX" => ProEtale.analyticTopology (affineGeneric c E) hX
local notation "Kₓ" => analyticPeriodComplex c (affineGenericScalars c E) hX

section Resolution

/-- Paper: BMS Definition 5.4(vi). The completed period complex of the affine generic fibre, with
coefficients written as in `principalSections`. This is `analyticPeriodComplex`. -/
@[expose] def periodObject : DerivedCategory (Sheaf JX (ModuleCat.{1} A)) := Kₓ

/-- Paper: BMS Definition 5.4(vi). The completed period complex is bounded below. It is the right
derived limit of a bounded below tower. -/
theorem periodComplex_bounded : TStructure.t.plus (periodObject c E) := by
  change TStructure.t.plus (Kₓ)
  have := completeTowerInjectives JX (ULift.{1} (Ainf c))
  have := towerLimitAdditive (M := Sheaf JX (ModuleCat.{1} (ULift.{1} (Ainf c))))
  rw [analyticPeriodComplex_eq, completeDerived_eq]
  exact ObjectProperty.FullSubcategory.property _

/-- Paper: BMS Definition 5.4(vi). One bounded below complex of injective sheaves which represents the
completed period complex of the affine generic fibre. -/
def periodModel : InjectiveModel (periodObject c E) :=
  (exists_injectiveModel _ (periodComplex_bounded c E)).some

/-- The sections of the resolution over the opens `|f| = 1`, for all principal formal opens. -/
@[expose] def openComplex : CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  complexSections (periodModel c E).presheaves (chosenProDiagram c E)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The sections of the resolution over the opens
`|f| = 1` represent `principalSections`. -/
def openComplexIso : DerivedCategory.Q.obj (openComplex c E) ≅ principalSections c (smoothModel c E) :=
  (periodModel c E).sectionsIso (chosenProDiagram c E) ≪≫
    principalSectionsIso c (equation c) (equation_open c)

end Resolution

variable {E} (F : VerySmallFrame E.obj)

section Diagram

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The cosimplicial complex of
presheaves on the principal formal opens given by the sections of the resolution over the Čech powers. It
is formed before passage to the derived category. -/
@[expose] def cechComplexes :
    CosimplicialObject (CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :=
  nerveSections (periodModel c E).presheaves (cechPower c F)

/-- The augmentation of the cosimplicial complex by the sections over the opens `|f| = 1`. -/
@[expose] def cechComplexesAugmentation :
    (Functor.const SimplexCategory).obj (openComplex c E) ⟶ cechComplexes c F :=
  nerveAugmentation (periodModel c E).presheaves (powerAugmentation c F) (powerAugmentation_map c F)

/-- The sections of the same resolution over the full diagram of Čech powers, on the product of the
principal formal opens and the simplex category. -/
@[expose] def cechDiagramComplex :
    CochainComplex ((BasisOpens 𝓑 × SimplexCategoryᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  complexSections (periodModel c E).presheaves (cechDiagram c F)

/-- The sections over the full diagram represent the derived sections over the full diagram. -/
def cechDiagramComplexIso : DerivedCategory.Q.obj (cechDiagramComplex c F) ≅
    sectionsOver JX A (cechDiagram c F) (Kₓ) :=
  (periodModel c E).sectionsIso (cechDiagram c F)

/-- The values of the cosimplicial complex are those of the complex over the full diagram. -/
theorem cechDiagramComplex_obj (b : BasisOpens 𝓑) (n : SimplexCategory) (i : ℤ) :
    ((cechDiagramComplex c F).X i).obj (op (b, op n)) =
      (((cechComplexes c F).obj n).X i).obj (op b) := rfl

/-- The sections of the resolution over the Čech power with `n + 1` factors represent the derived
sections over this power. -/
def cechComplexesIsoAt (n : SimplexCategory) : DerivedCategory.Q.obj ((cechComplexes c F).obj n) ≅
    PrincipalOpens.diagramSections c ((cechPower c F).obj (op n)) :=
  (periodModel c E).sectionsIso ((cechPower c F).obj (op n))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. In the derived category the cosimplicial complex is
the cosimplicial object `cechSectionsDiagram`, with all simplicial operators. -/
def cechComplexesIso : cechComplexes c F ⋙ DerivedCategory.Q ≅ cechSectionsDiagram c F :=
  NatIso.ofComponents (cechComplexesIsoAt c F) fun σ =>
    (periodModel c E).sectionsIso_natural ((cechPower c F).map σ.op)

theorem cechComplexesIso_app (n : SimplexCategory) :
    (cechComplexesIso c F).hom.app n = (cechComplexesIsoAt c F n).hom := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. At every simplex the augmentation of the cosimplicial
complex represents the map `cechSections` from `principalSections`. -/
theorem cechComplexes_cone (n : SimplexCategory) :
    DerivedCategory.Q.map ((cechComplexesAugmentation c F).app n) ≫ (cechComplexesIsoAt c F n).hom =
      (openComplexIso c E).hom ≫ cechSections c F n := by
  refine ((periodModel c E).sectionsIso_natural (powerAugmentation c F (op n))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (((periodModel c E).sectionsIso (chosenProDiagram c E)).hom ≫ ·) ?_
  exact (Iso.hom_inv_id_assoc (principalSectionsIso c (equation c) (equation_open c)) _).symm

end Diagram

section Covering

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. At every principal formal open the
Čech powers are the powers of the covering `overToOpen` of the open `|f| = 1`. There is no condition on
the open, so the empty open is included. -/
@[expose] def cechCovering : CechCovering JX (chosenProDiagram c E) (cechPower c F) where
  cover b := overObject c F (equation c b)
  toBase b := overToOpen c F (equation c b)
  covers b := overToOpen_mem c F (equation c b)
  proj b n := cechProj c F (equation c b) n
  nerve b :=
    { power := cechProj_power c F (equation c b)
      map := fun σ t => (cechMap_proj c F le_rfl σ.toOrderHom t).trans
        ((congrArg (_ ≫ ·) (overRestrict_id c F _)).trans (Category.comp_id _)) }
  unique _ _ a b := proOpen_unique c a b

/-- The Čech powers are the iterated fibre products of the covering over the open `|f| = 1`, and the
structure map is the augmentation of the Čech diagram. -/
theorem cechCovering_fibre (b : BasisOpens 𝓑) (n : SimplexCategoryᵒᵖ) :
    IsFibrePower ((cechCovering c F).toBase b) n.unop.len ((powerAugmentation c F n).app b) :=
  cechToOpen_fibre c F (equation c b) n.unop.len

/-- Paper: BMS §5 and Proposition 9.14. The augmentation from the sections over the opens `|f| = 1` into
the total complex of the cosimplicial complex of sections over the Čech powers. -/
@[expose] def openToTotal : openComplex c E ⟶ cechTotal.obj (cechComplexes c F) :=
  cechAugment (cechComplexesAugmentation c F)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. The augmentation into
the total complex is a quasi-isomorphism of complexes of presheaves on all principal formal opens. -/
theorem openToTotal_quasiIso : QuasiIso (openToTotal c F) :=
  descent_quasiIso (cechCovering c F) (powerAugmentation c F) (powerAugmentation_map c F)
    (periodModel c E).complex (periodModel c E).bound (periodModel c E).bounded
      (periodModel c E).injective

end Covering

section Inverse

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Čech descent:
`principalSections` is represented by the total complex of the sections over the Čech powers. -/
def cechDescentIso : principalSections c (smoothModel c E) ≅
    DerivedCategory.Q.obj (cechTotal.obj (cechComplexes c F)) :=
  have := openToTotal_quasiIso c F
  (openComplexIso c E).symm ≪≫ asIso (DerivedCategory.Q.map (openToTotal c F))

/-- The descent isomorphism is the augmentation into the total complex, on the sections of the
resolution over the opens `|f| = 1`. -/
theorem cechDescentIso_hom : (cechDescentIso c F).hom =
    (openComplexIso c E).inv ≫ DerivedCategory.Q.map (openToTotal c F) := by rfl

end Inverse

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
