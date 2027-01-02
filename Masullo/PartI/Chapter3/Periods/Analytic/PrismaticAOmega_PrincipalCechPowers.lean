module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Twist
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Cochains

/-!
# The Čech powers of the localized Kummer towers over the principal basis

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BS §17; BMS §§5 and 9. Let `F` be a very small frame
of the smooth algebra `E`. This file collects the Čech powers of `overObjects c F` over the opens
`|f| = 1`, for all principal formal opens of `𝒪_C ⊗ E`, and maps `principalSections` to the derived
sections over them.

The leaves of the file are:

* `_Augmentation`: the augmentation `overAugmentation` and the map `towerSections`.
* `_Category`, `_Powers`: the fibre powers and the diagram `cechDiagram` over the product of the
  principal opens and the simplex category.
* `_Frame`: `cechDiagram_square`, the comparison with the Čech powers of the fixed frame.
* `_Twist`: the Kummer action and the maps `cechPoint` given by tuples.
* `_Split`, `_Stage`, `_Level`, `_Sections`: the finite levels and the integral sections.
* `_Tables`, `_Values`: completion, tilt and Witt vectors.
* `_Cochains`: the Čech complex of `𝔸_inf` and the continuous cochains of the Kummer group.

Here we add the derived sections:

* `cechSections`: restriction from `principalSections` to the Čech power with `n + 1` factors.
* `cechSectionsDiagram`, `cechSectionsCone`: compatibility with all simplicial operators.
* `cechSections_zero`: in degree zero this is `towerSections`.
* `towerSections_twist`: the Kummer action is trivial on the image of `principalSections`.

Scope: the maps point from `principalSections` to the sections over the Čech powers. The file does
not compare the sections of the presheaf `𝔸_inf` with the derived sections of the completed period
complex. It proves no vanishing and no descent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber TopologicalSpace
open DerivedCategory Stacks.DerivedFunctor Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "JX" => ProEtale.analyticTopology (affineGeneric c E) hX
local notation "Kₓ" => analyticPeriodComplex c (affineGenericScalars c E) hX

/-- Restriction of `principalSections` along an augmented diagram is compatible with every map of
diagrams, since maps to the opens are unique. -/
theorem sectionsAugmentation_restrict {T T' : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX}
    (u : T' ⟶ T) (r : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (equation c b)))
    (r' : ∀ b, T'.obj b ⟶ (ν_X _ hX).obj (openObject c (equation c b))) :
    sectionsAugmentation c (equation c) (equation_open c) T r ≫ sectionsRestrict JX A u Kₓ =
      sectionsAugmentation c (equation c) (equation_open c) T' r' := by
  have e : u ≫ basisAugmentation c (equation c) (equation_open c) T r =
      basisAugmentation c (equation c) (equation_open c) T' r' :=
    NatTrans.ext (funext fun _ => proOpen_unique c _ _)
  refine (Category.assoc _ _ _).trans (congrArg ((principalSectionsIso c _ _).inv ≫ ·) ?_)
  exact (sectionsRestrict_comp JX A _ u Kₓ).symm.trans (congrArg (sectionsRestrict JX A · Kₓ) e)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Restriction of
`principalSections` to the Čech powers of the localized Kummer towers. -/
@[expose] def cechSections (n : SimplexCategory) : principalSections c (smoothModel c E) ⟶
    PrincipalOpens.diagramSections c ((cechPower c F).obj (op n)) :=
  sectionsAugmentation c (equation c) (equation_open c) _
    fun b => cechToOpen c F (equation c b) n.len

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The derived sections over the Čech powers, with
all simplicial operators. -/
@[expose] def cechSectionsDiagram :
    CosimplicialObject (DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A)) where
  obj n := PrincipalOpens.diagramSections c ((cechPower c F).obj (op n))
  map σ := sectionsRestrict JX A ((cechPower c F).map σ.op) Kₓ
  map_id n := (congrArg (sectionsRestrict JX A · Kₓ) ((cechPower c F).map_id (op n))).trans
    (sectionsRestrict_id JX A _ Kₓ)
  map_comp σ τ := (congrArg (sectionsRestrict JX A · Kₓ)
    ((cechPower c F).map_comp τ.op σ.op)).trans (sectionsRestrict_comp JX A _ _ Kₓ)

/-- The restrictions to the Čech powers commute with the simplicial operators. -/
theorem cechSections_map {n m : SimplexCategory} (σ : n ⟶ m) :
    cechSections c F n ≫ (cechSectionsDiagram c F).map σ = cechSections c F m :=
  sectionsAugmentation_restrict c ((cechPower c F).map σ.op) _ _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The map from
`principalSections` to the cosimplicial object of derived sections over the Čech powers. -/
@[expose] def cechSectionsCone : (Functor.const SimplexCategory).obj
    (principalSections c (smoothModel c E)) ⟶ cechSectionsDiagram c F where
  app n := cechSections c F n
  naturality _ _ σ := (Category.id_comp _).trans (cechSections_map c F σ).symm

theorem cechSectionsCone_app (n : SimplexCategory) :
    (cechSectionsCone c F).app n = cechSections c F n := rfl

/-- In degree zero the restriction is `towerSections`. -/
theorem cechSections_zero : towerSections c F ≫
    sectionsRestrict JX A (cechPower_zero c F).hom Kₓ = cechSections c F (SimplexCategory.mk 0) :=
  sectionsAugmentation_restrict c (cechPower_zero c F).hom _ _

/-- The Kummer action on the localized towers fixes the image of `principalSections`. -/
theorem towerSections_twist (t : gamma q F.d O) : towerSections c F ≫
    sectionsRestrict JX A (overObjectsTwist c F t) Kₓ = towerSections c F :=
  sectionsAugmentation_restrict c (overObjectsTwist c F t) _ _

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
