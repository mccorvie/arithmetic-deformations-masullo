module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections

/-!
# Maps to the derived sections on the principal basis from cosimplicial complexes

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §§5 and 9 (Proposition 9.14). Čech descent represents
`principalSections` by a total complex. So a map of cosimplicial complexes of presheaves to
`cechComplexes` gives a map to `principalSections` in the derived category. This is the form in which the
field `map` of `SeparatedModel` is to be constructed.

* `cechDescentInverse`: the inverse of the descent isomorphism.
* `cechModelMap`, `cechModelMap_augment`, `cechModelMap_naturality`: maps to `principalSections`.
* `cechModelMap_comparison`: on a cosimplicial complex which is itself augmented the map is the expected one.
* `cechDescentIso_zero`: in cosimplicial degree zero descent gives the map `cechSections`.
* `openToTotal_value`: descent at every principal open.
* `emptyOpen_covering`, `openComplex_empty`, `cechComplexes_empty`: over an empty principal open the
  complexes of sections are zero.

Scope: no cosimplicial complex mapping to `cechComplexes` is constructed here.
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
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "JX" => ProEtale.analyticTopology (affineGeneric c E) hX

section Maps

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The map from the total complex
of the sections over the Čech powers to `principalSections` given by descent. -/
def cechDescentInverse : DerivedCategory.Q.obj (cechTotal.obj (cechComplexes c F)) ⟶
    principalSections c (smoothModel c E) := (cechDescentIso c F).inv

instance cechDescentInverse_isIso : IsIso (cechDescentInverse c F) :=
  inferInstanceAs (IsIso (cechDescentIso c F).inv)

/-- The inverse map is characterized by its composite with the augmentation. -/
theorem cechDescentInverse_augment :
    DerivedCategory.Q.map (openToTotal c F) ≫ cechDescentInverse c F = (openComplexIso c E).hom := by
  refine (Iso.comp_inv_eq _).mpr ?_
  rw [cechDescentIso_hom, Iso.hom_inv_id_assoc]

/-- Paper: BMS Proposition 9.14. The map to `principalSections` given by a map of cosimplicial complexes
of presheaves to the sections over the Čech powers. -/
def cechModelMap
    {X : CosimplicialObject (CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ)}
    (g : X ⟶ cechComplexes c F) :
    DerivedCategory.Q.obj (cechTotal.obj X) ⟶ principalSections c (smoothModel c E) :=
  DerivedCategory.Q.map (cechTotal.map g) ≫ cechDescentInverse c F

theorem cechModelMap_eq
    {X : CosimplicialObject (CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ)}
    (g : X ⟶ cechComplexes c F) :
    cechModelMap c F g = DerivedCategory.Q.map (cechTotal.map g) ≫ cechDescentInverse c F := by rfl

theorem cechModelMap_naturality
    {X Y : CosimplicialObject (CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ)}
    (f : Y ⟶ X) (g : X ⟶ cechComplexes c F) :
    DerivedCategory.Q.map (cechTotal.map f) ≫ cechModelMap c F g = cechModelMap c F (f ≫ g) := by
  rw [cechModelMap_eq, cechModelMap_eq, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]

/-- The map is an isomorphism if and only if the map of total complexes is a quasi-isomorphism. -/
theorem cechModelMap_isIso_iff
    {X : CosimplicialObject (CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ)}
    (g : X ⟶ cechComplexes c F) :
    IsIso (cechModelMap c F g) ↔ QuasiIso (cechTotal.map g) := by
  rw [cechModelMap_eq, isIso_comp_right_iff, DerivedCategory.isIso_Q_map_iff_quasiIso]

/-- If a complex `K` augments `X` compatibly with a map from `K` to the sections over the opens
`|f| = 1`, then on `K` the map `cechModelMap` is this map. -/
theorem cechModelMap_augment
    {X : CosimplicialObject (CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ)}
    {K : CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ}
    (a : (Functor.const SimplexCategory).obj K ⟶ X) (g : X ⟶ cechComplexes c F)
    (φ : K ⟶ openComplex c E)
    (h : a ≫ g = (Functor.const SimplexCategory).map φ ≫ cechComplexesAugmentation c F) :
    DerivedCategory.Q.map (cechAugment a) ≫ cechModelMap c F g =
      DerivedCategory.Q.map φ ≫ (openComplexIso c E).hom := by
  rw [cechModelMap_eq, ← Category.assoc, ← Functor.map_comp, cechAugment_naturality a _ φ g h,
    Functor.map_comp, Category.assoc]
  exact congrArg (DerivedCategory.Q.map φ ≫ ·) (cechDescentInverse_augment c F)

/-- A map `f` from a complex of presheaves `N` on the pro-étale site to the resolution gives compatible
maps of sections. The map on the total complex of the sections of `N` over the Čech powers extends the map
on the sections of `N` over the opens `|f| = 1`. -/
theorem cechModelMap_comparison
    (N : CochainComplex ((AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ)
    (f : N ⟶ (periodModel c E).presheaves) :
    DerivedCategory.Q.map (nerveToTotal N (powerAugmentation c F) (powerAugmentation_map c F)) ≫
        cechModelMap c F (nerveSectionsMap (cechPower c F) f) =
      DerivedCategory.Q.map (complexSectionsMap f (chosenProDiagram c E)) ≫
        (openComplexIso c E).hom :=
  cechModelMap_augment c F _ _ _ (NatTrans.ext (funext fun n =>
    (complexRestrict_map f (powerAugmentation c F (op n))).symm))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The descent isomorphism followed by the projection to
cosimplicial degree zero is the map `cechSections` in degree zero. -/
theorem cechDescentIso_zero :
    (cechDescentIso c F).hom ≫ DerivedCategory.Q.map (cechProjection (cechComplexes c F)) ≫
      (cechComplexesIsoAt c F ⦋0⦌).hom = cechSections c F ⦋0⦌ := by
  rw [cechDescentIso_hom, Category.assoc, Iso.inv_comp_eq, ← Category.assoc, ← Functor.map_comp]
  exact (congrArg (fun φ => DerivedCategory.Q.map φ ≫ (cechComplexesIsoAt c F ⦋0⦌).hom)
    (cechAugment_projection (cechComplexesAugmentation c F))).trans (cechComplexes_cone c F ⦋0⦌)

end Maps

section Values

/-- Paper: BMS §5 and Proposition 9.14. The augmentation is a quasi-isomorphism of complexes of modules
at every principal formal open, including the empty one. -/
theorem openToTotal_value (b : BasisOpens 𝓑) :
    QuasiIso ((((evaluation (BasisOpens 𝓑)ᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapHomologicalComplex
      (.up ℤ)).map (openToTotal c F)) := by
  have := openToTotal_quasiIso c F
  infer_instance

end Values

section Empty

/-- If the principal formal open is empty then the empty sieve covers the open `|f| = 1`. -/
theorem emptyOpen_covering (b : BasisOpens 𝓑) (h : b.open = ⊥) :
    (⊥ : Sieve ((chosenProDiagram c E).obj b)) ∈ JX ((chosenProDiagram c E).obj b) := by
  have he := openFibre_isEmpty c ((equation_open c b).trans h)
  have hc : (⊥ : Presieve ((chosenProDiagram c E).obj b)) ∈
      families (arrows (ProEtale.analyticData _ hX)) (proPoints (ProEtale.analyticData _ hX))
        ((chosenProDiagram c E).obj b) :=
    (mem_families _ _).mpr ⟨fun _ _ hf => False.elim hf, fun x =>
      (he.false ((νPoints (ProEtale.analyticData _ hX)).hom.app _ x)).elim⟩
  refine GrothendieckTopology.superset_covering _ ?_ (covers _ hc)
  rintro _ _ ⟨_, _, _, hf, _⟩
  exact False.elim hf

/-- All sections of the resolution vanish on every object over an empty open `|f| = 1`. -/
private theorem value_zero (b : BasisOpens 𝓑) (h : b.open = ⊥)
    {U : AnalyticProEtale (affineGeneric c E) hX} (u : U ⟶ (chosenProDiagram c E).obj b) (i : ℤ) :
    IsZero (((periodModel c E).presheaves.X i).obj (op U)) := by
  have hU : (⊥ : Sieve U) ∈ JX U := by
    have := GrothendieckTopology.pullback_stable _ u (emptyOpen_covering c b h)
    rwa [Sieve.pullback_bot] at this
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  exact ((periodModel c E).complex.X i).property.hom_ext ⟨⊥, hU⟩ _ _ fun a => False.elim a.hf

/-- Over an empty principal formal open the complex `openComplex` is zero in every degree. -/
theorem openComplex_empty (b : BasisOpens 𝓑) (h : b.open = ⊥) (i : ℤ) :
    IsZero (((openComplex c E).X i).obj (op b)) := value_zero c b h (𝟙 _) i

/-- Over an empty principal formal open the sections over all Čech powers are zero. -/
theorem cechComplexes_empty (b : BasisOpens 𝓑) (h : b.open = ⊥) (n : SimplexCategory) (i : ℤ) :
    IsZero ((((cechComplexes c F).obj n).X i).obj (op b)) :=
  value_zero c b h ((powerAugmentation c F (op n)).app b) i

end Empty

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
