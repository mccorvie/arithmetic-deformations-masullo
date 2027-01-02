module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback_Imports

/-!
# Direct images, derived completion and linear maps for formal AΩ

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definitions 5.4(vi) and 9.1.

The derived comparison along the two paths through the square of sites is
obtained by evaluating the derived units on K-injectives. The completion
comparison uses an exact inverse image and a morphism of towers before
applying the bounded below derived limit. Linearization respects composition
of maps of ring sheaves over the fixed period ring.

For décalage, first commute the diagram construction with reindexing.
The adjunctions for derived sheafification and inverse image then give a
natural comparison in the direction of BMS, Lemma on flat change of topos.
Invertibility of this last comparison remains open.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification AnalyticEtale
open Stacks.DerivedFunctor
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
open AlgebraicGeometry (Scheme Spec)

local instance pullbackModuleGrothendieck {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Type 1) [CommRing A] :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

section Linearization

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A : Type 1} [CommRing A] {F G H : Sheaf J CommRingCat.{1}}
    (a : (Functor.const Cᵒᵖ).obj (CommRingCat.of A) ⟶ F.obj)
    (b : (Functor.const Cᵒᵖ).obj (CommRingCat.of A) ⟶ G.obj)
    (d : (Functor.const Cᵒᵖ).obj (CommRingCat.of A) ⟶ H.obj)

/-- The module sheaf underlying a ring sheaf with a fixed scalar map. -/
@[expose] def scalarModule : Sheaf J (ModuleCat.{1} A) where
  obj := (algebraSheaf F a).obj ⋙ forget₂ (CommAlgCat A) (AlgCat A) ⋙
    forget₂ (AlgCat A) (ModuleCat A)
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat A))).mpr
    exact (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mp F.property

/-- Linearize a map of ring sheaves with compatible structure maps. -/
def scalarModuleMap (t : F ⟶ G) (h : a ≫ t.hom = b) :
    scalarModule a ⟶ scalarModule b where
  hom :=
    { app := fun X => by
        letI : Algebra A (F.obj.obj X) := (a.app X).hom.toAlgebra
        letI : Algebra A (G.obj.obj X) := (b.app X).hom.toAlgebra
        let u : F.obj.obj X →ₐ[A] G.obj.obj X :=
          { (t.hom.app X).hom with
            commutes' := fun x => RingHom.congr_fun
              (congrArg CommRingCat.Hom.hom (NatTrans.congr_app h X)) x }
        exact ModuleCat.ofHom u.toLinearMap
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro x
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (t.hom.naturality f)) x }

theorem scalarModuleMap_apply (t : F ⟶ G) (h : a ≫ t.hom = b) (X : Cᵒᵖ)
    (x : F.obj.obj X) : ((scalarModuleMap a b t h).hom.app X).hom x = (t.hom.app X).hom x := by
  rfl

theorem scalarModuleMap_id :
    scalarModuleMap a a (𝟙 F) (Category.comp_id a) = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  exact ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem scalarModuleMap_comp (t : F ⟶ G) (s : G ⟶ H)
    (h : a ≫ t.hom = b) (k : b ≫ s.hom = d) :
    scalarModuleMap a d (t ≫ s) (by
      change a ≫ t.hom ≫ s.hom = d
      rw [← Category.assoc, h, k]) =
      scalarModuleMap a b t h ≫ scalarModuleMap b d s k := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  exact ConcreteCategory.hom_ext _ _ fun _ => rfl

end Linearization

section FormalModule

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)

local notation "JD" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "U" f:max h:max => proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
  (ModelCover.map D E Side.formal f h) (rigid_analytic E) (rigid_analytic D)

/-- The Witt module on the generic fibre, before derived completion. -/
@[expose] def formalPeriodModule : Sheaf JD (ModuleCat.{1} (ULift.{1} (Ainf c))) :=
  analyticPeriodModule c (Specialization.scalars D) (rigid_analytic D)

theorem formalPeriodComplex_eq :
    formalPeriodComplex c D = completeDerived JD (ULift.{1} (Ainf c)) l.val (formalPeriodModule c D) :=
  analyticPeriodComplex_eq c (Specialization.scalars D) (rigid_analytic D)

/-- The structure morphism defining the scalar action on the formal period module. -/
@[expose] def formalWittBase :
    (Functor.const (AnalyticProEtale D.rigid (rigid_analytic D))ᵒᵖ).obj
      (CommRingCat.of (ULift.{1} (Ainf c))) ⟶
      (analyticWitt (rigid_analytic D) l.val).obj :=
  letI := finiteLimits (rigid_analytic D)
  wittBase (ProEtale.analyticData D.rigid (rigid_analytic D)) ((toAdic D.rigid).op ⋙ adicPlus)
    c (analyticScalars c (Specialization.scalars D) (rigid_analytic D))

/-- The cartesian projection of an analytic chart preserves integral scalars. -/
theorem chartScalars_change [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z) (hf : f ≫ q = p)
    (V : AnalyticEtale E.rigid) :
    let m : D.rigid ⟶ E.rigid := D.map E .formal f hf
    (adicPlus.map (proj m (rigid_analytic D) V).op).hom.comp
      ((adicPlus.map V.π.op).hom.comp (Specialization.scalars E)) =
    (adicPlus.map (changeObj m (rigid_analytic D) V).π.op).hom.comp (Specialization.scalars D) := by
  intro m
  have h : (adicPlus.map m.op).hom.comp (Specialization.scalars E) = Specialization.scalars D :=
    Specialization.scalars_natural D E f hf
  rw [← h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    (changeSquare m (rigid_analytic D) V).w]

/-- Linearization of a base-compatible map of period rings. -/
@[expose] def formalPeriodModuleMap [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z) (hf : f ≫ q = p)
    [(U f hf).IsContinuous JE JD]
    (t : analyticWitt (rigid_analytic E) l.val ⟶
      ((U f hf).sheafPushforwardContinuous CommRingCat.{1} JE JD).obj
        (analyticWitt (rigid_analytic D) l.val))
    (h : formalWittBase c E ≫ t.hom =
      Functor.whiskerLeft (U f hf).op (formalWittBase c D)) :
    formalPeriodModule c E ⟶
      ((U f hf).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} (Ainf c))) JE JD).obj
        (formalPeriodModule c D) :=
  scalarModuleMap (formalWittBase c E)
    (G := ((U f hf).sheafPushforwardContinuous CommRingCat.{1} JE JD).obj
      (analyticWitt (rigid_analytic D) l.val))
    (Functor.whiskerLeft (U f hf).op (formalWittBase c D)) t h

end FormalModule

section Towers

variable {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N]
    (F : M ⥤ N) [F.Additive] (p : ℕ) {X : M} {Y : N}

local notation "W" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ M N) F

private def powersMap (a : F.obj X ⟶ Y) :
    (W).obj (pPowerTower p X) ⟶ pPowerTower p Y where
  app _ := a
  naturality i j f := by
    change F.map (p ^ (i.unop - j.unop) • 𝟙 X) ≫ a = a ≫ (p ^ (i.unop - j.unop) • 𝟙 Y)
    rw [Functor.map_nsmul, F.map_id, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, Category.comp_id]

private def degreeZeroMap (a : F.obj X ⟶ Y) :
    (W).obj ((Functor.const ℕᵒᵖ).obj X) ⟶ (Functor.const ℕᵒᵖ).obj Y where
  app _ := a
  naturality i j f := by
    change F.map (𝟙 X) ≫ a = a ≫ 𝟙 Y
    rw [F.map_id, Category.id_comp, Category.comp_id]

private theorem powersSquare (a : F.obj X ⟶ Y) :
    (W).map (pPowerDifferential p X) ≫ degreeZeroMap F a =
      powersMap F p a ≫ pPowerDifferential p Y := by
  apply NatTrans.ext
  funext i
  change F.map (p ^ i.unop • 𝟙 X) ≫ a = a ≫ (p ^ i.unop • 𝟙 Y)
  rw [Functor.map_nsmul, F.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, Category.comp_id]

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (L : C ⥤ D) [L.Additive]

private def twoTermMap {X₁ X₂ : C} {Y₁ Y₂ : D} (d : X₁ ⟶ X₂) (d' : Y₁ ⟶ Y₂)
    (u : L.obj X₁ ⟶ Y₁) (v : L.obj X₂ ⟶ Y₂) (h : L.map d ≫ v = u ≫ d') :
    (L.mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.mappingCone ((CochainComplex.singleFunctor C 0).map d)) ⟶
      CochainComplex.mappingCone ((CochainComplex.singleFunctor D 0).map d') := by
  let s := CochainComplex.singleFunctor D 0
  let e := (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom
  refine (CochainComplex.mappingCone.mapHomologicalComplexIso _ L).hom ≫
    CochainComplex.mappingCone.map _ _ (e.app X₁ ≫ s.map u) (e.app X₂ ≫ s.map v) ?_
  have he : (L.mapHomologicalComplex (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map d) ≫
      e.app X₂ = e.app X₁ ≫ s.map (L.map d) := e.naturality d
  rw [← Category.assoc, he, Category.assoc, ← s.map_comp, h, s.map_comp, Category.assoc]

end

/-- Map the entire two-term tower under an additive functor, with its
p-power transition maps in degree −1 and identity transitions in degree zero. -/
def mapPKoszulTower (a : F.obj X ⟶ Y) :
    (W).mapCochainComplexPlus.obj (pKoszulTower p X) ⟶ pKoszulTower p Y :=
  ObjectProperty.homMk (twoTermMap W (pPowerDifferential p X) (pPowerDifferential p Y)
    (powersMap F p a) (degreeZeroMap F a) (powersSquare F p a))

/-- The cone comparison is induced by the given coefficient map in both degrees. -/
theorem mapPKoszulTower_eq (a : F.obj X ⟶ Y) :
    mapPKoszulTower F p a = (by
      let u : (W).obj (pPowerTower p X) ⟶ pPowerTower p Y :=
        ⟨fun _ => a, by
          intro i j _
          change F.map (p ^ (i.unop - j.unop) • 𝟙 X) ≫ a = a ≫ (p ^ (i.unop - j.unop) • 𝟙 Y)
          rw [Functor.map_nsmul, F.map_id, Preadditive.nsmul_comp, Category.id_comp,
            Preadditive.comp_nsmul, Category.comp_id]⟩
      let v : (W).obj ((Functor.const ℕᵒᵖ).obj X) ⟶ (Functor.const ℕᵒᵖ).obj Y :=
        ⟨fun _ => a, by
          intro i j _
          change F.map (𝟙 X) ≫ a = a ≫ 𝟙 Y
          rw [F.map_id, Category.id_comp, Category.comp_id]⟩
      have h : (W).map (pPowerDifferential p X) ≫ v = u ≫ pPowerDifferential p Y := by
        apply NatTrans.ext
        funext i
        change F.map (p ^ i.unop • 𝟙 X) ≫ a = a ≫ (p ^ i.unop • 𝟙 Y)
        rw [Functor.map_nsmul, F.map_id, Preadditive.nsmul_comp, Category.id_comp,
          Preadditive.comp_nsmul, Category.comp_id]
      let s := CochainComplex.singleFunctor (ℕᵒᵖ ⥤ N) 0
      let e := (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom
      refine ObjectProperty.homMk ((CochainComplex.mappingCone.mapHomologicalComplexIso _ W).hom ≫
        CochainComplex.mappingCone.map _ _ (e.app _ ≫ s.map u) (e.app _ ≫ s.map v) ?_)
      have he := e.naturality (pPowerDifferential p X)
      dsimp only [Functor.comp_map] at he
      erw [← Category.assoc, he, Category.assoc, ← s.map_comp, h, s.map_comp, Category.assoc]) := by
  rfl

end Towers

section DerivedLimits

variable {M N P Q : Type*} [Category* M] [Category* N] [Category* P] [Category* Q]
    [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
    [EnoughInjectives M] [EnoughInjectives P]

private def boundedSquare (F : M ⥤ N) (G : P ⥤ Q) (U : M ⥤ P) (V : N ⥤ Q)
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G) :
    F.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus ⟶
      U.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus := by
  refine Functor.rightDerivedDesc (L := DerivedCategory.Plus.Qh)
    (F.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus)
    (Functor.whiskerRight F.rightDerivedFunctorPlusUnith V.mapDerivedCategoryPlus)
    (HomotopyCategory.Plus.quasiIso M) _ ?_
  exact (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft F.mapHomotopyCategoryPlus V.mapDerivedCategoryPlusFactorsh.hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom
      DerivedCategory.Plus.Qh ≫
    Functor.whiskerRight (NatTrans.mapHomotopyCategoryPlus e) DerivedCategory.Plus.Qh ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ G))).inv
      DerivedCategory.Plus.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft U.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight U.mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

end DerivedLimits

section Completion

variable {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
    (F : M ⥤ N) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "W" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ M N) F

private def towerComparison : lim ⋙ F ⟶ W ⋙ lim where
  app T := limit.post T F
  naturality _ _ a := limit.map_post a F

local instance towerLimitAdditive : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Derived p-completion by the bounded below derived limit of the
two-term reductions, included into the unbounded derived category. -/
@[expose] def koszulCompletion (p : ℕ) (X : M) : DerivedCategory M :=
  DerivedCategory.Plus.ι.obj
    (lim.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (pKoszulTower p X)))

/-- An exact functor has a comparison into the derived inverse limit
of the transformed tower. The functor need not preserve products. -/
def koszulCompletionChange (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    F.mapDerivedCategory.obj (koszulCompletion p X) ⟶ koszulCompletion p Y := by
  have : PreservesFiniteLimits W :=
    ⟨fun I _ _ => preservesLimitsOfShape_of_evaluation _ I fun i =>
      inferInstanceAs (PreservesLimitsOfShape I ((evaluation ℕᵒᵖ M).obj i ⋙ F))⟩
  have : PreservesFiniteColimits W :=
    ⟨fun I _ _ => preservesColimitsOfShape_of_evaluation _ I fun i =>
      inferInstanceAs (PreservesColimitsOfShape I ((evaluation ℕᵒᵖ M).obj i ⋙ F))⟩
  let T := pKoszulTower p X
  let b := boundedSquare lim lim W F (towerComparison F)
  let h :
    (W).mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Q.obj T) ⟶
      DerivedCategory.Plus.Q.obj ((W).mapCochainComplexPlus.obj T) :=
    ObjectProperty.homMk ((W).mapDerivedCategoryFactors.hom.app T.obj)
  exact DerivedCategory.Plus.ι.map (b.app (DerivedCategory.Plus.Q.obj T) ≫
    lim.rightDerivedFunctorPlus.map (h ≫ DerivedCategory.Plus.Q.map (mapPKoszulTower F p a)))

/-- Formula for the completion comparison through the right derived limit. -/
theorem koszulCompletionChange_eq (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    koszulCompletionChange F p a = (by
      have : PreservesFiniteLimits W :=
        ⟨fun I _ _ => preservesLimitsOfShape_of_evaluation _ I fun i =>
          inferInstanceAs (PreservesLimitsOfShape I ((evaluation ℕᵒᵖ M).obj i ⋙ F))⟩
      have : PreservesFiniteColimits W :=
        ⟨fun I _ _ => preservesColimitsOfShape_of_evaluation _ I fun i =>
          inferInstanceAs (PreservesColimitsOfShape I ((evaluation ℕᵒᵖ M).obj i ⋙ F))⟩
      let e : lim ⋙ F ⟶ W ⋙ lim := ⟨fun T => limit.post T F, fun _ _ f => limit.map_post f F⟩
      let square (U : (ℕᵒᵖ ⥤ M) ⥤ (ℕᵒᵖ ⥤ N)) [U.Additive] [PreservesFiniteLimits U]
          [PreservesFiniteColimits U] (V : M ⥤ N) [V.Additive] [PreservesFiniteLimits V]
          [PreservesFiniteColimits V] (e : lim ⋙ V ⟶ U ⋙ lim) :
          lim.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus ⟶
            U.mapDerivedCategoryPlus ⋙ lim.rightDerivedFunctorPlus := by
        let F := (lim : (ℕᵒᵖ ⥤ M) ⥤ M)
        let G := (lim : (ℕᵒᵖ ⥤ N) ⥤ N)
        refine Functor.rightDerivedDesc (L := DerivedCategory.Plus.Qh)
          (F.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus)
          (Functor.whiskerRight F.rightDerivedFunctorPlusUnith V.mapDerivedCategoryPlus)
          (HomotopyCategory.Plus.quasiIso (ℕᵒᵖ ⥤ M)) _ ?_
        exact (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft F.mapHomotopyCategoryPlus V.mapDerivedCategoryPlusFactorsh.hom ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom
            DerivedCategory.Plus.Qh ≫
          Functor.whiskerRight (NatTrans.mapHomotopyCategoryPlus e) DerivedCategory.Plus.Qh ≫
          Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ G))).inv
            DerivedCategory.Plus.Qh ≫
          (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft U.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight U.mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlus ≫
          (Functor.associator _ _ _).hom
      let b := square W F e
      let T := pKoszulTower p X
      let h :
        (W).mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Q.obj T) ⟶
          DerivedCategory.Plus.Q.obj ((W).mapCochainComplexPlus.obj T) :=
        ObjectProperty.homMk ((W).mapDerivedCategoryFactors.hom.app T.obj)
      exact DerivedCategory.Plus.ι.map (b.app (DerivedCategory.Plus.Q.obj T) ≫
        lim.rightDerivedFunctorPlus.map (h ≫ DerivedCategory.Plus.Q.map (mapPKoszulTower F p a)))) := by
  rfl

end Completion

section

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
  [IsGrothendieckAbelian.{1} N]

private def exactLeftAdjunction (L : M ⥤ N) (R : N ⥤ M) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R) :
    L.mapDerivedCategory ⊣ totalRightDerived R := by
  let H := homotopyMap R
  let V := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso N (ComplexShape.up ℤ)
  let α := L.mapDerivedCategoryFactorsh
  let β := H.totalRightDerivedUnit DerivedCategory.Qh W
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
  have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
    Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp H _
  exact (a.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).derived V W α.hom β

end

section CompletionPush

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A]
    (u : C ⥤ B) [u.IsContinuous J K]

local instance completeTowerInjectives :
    EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) := by
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} A)) := has_smallest_products_of_hasProducts
  exact Masullo.ADIV.CoefficientReduction.enoughDiagrams

/-- Apply derived completion to a map into a direct image by taking its
adjoint, comparing derived limits and taking the derived adjoint. -/
def koszulCompletionPush (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    {M : Sheaf J (ModuleCat.{1} A)} {N : Sheaf K (ModuleCat.{1} A)}
    (a : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj N) :
    koszulCompletion p M ⟶ (derivedPush J K A u).obj (koszulCompletion p N) := by
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  exact ((exactLeftAdjunction _ _ adj).homEquiv _ _)
    (koszulCompletionChange _ p ((adj.homEquiv _ _).symm a))

/-- Formula for completion of an arrow into a direct image, using the derived adjunction. -/
theorem koszulCompletionPush_eq (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    {M : Sheaf J (ModuleCat.{1} A)} {N : Sheaf K (ModuleCat.{1} A)}
    (a : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj N) :
    koszulCompletionPush J K A u p a = (by
      let derive {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
          [IsGrothendieckAbelian.{1} N] (L : M ⥤ N) (R : N ⥤ M) [L.Additive] [R.Additive]
          [PreservesFiniteLimits L] [PreservesFiniteColimits L] (b : L ⊣ R) :
          L.mapDerivedCategory ⊣ totalRightDerived R := by
        let H := homotopyMap R
        let V := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
        let W := HomotopyCategory.quasiIso N (ComplexShape.up ℤ)
        let α := L.mapDerivedCategoryFactorsh
        let β := H.totalRightDerivedUnit DerivedCategory.Qh W
        have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
          Functor.isLeftDerivedFunctor_of_inverts _ _ α
        have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
            ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
          Functor.isLeftDerivedFunctor_of_inverts _ _
            ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
        have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
            (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
          Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp H _
        exact (b.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).derived V W α.hom β
      let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
      have := adj.isLeftAdjoint
      have := adj.left_adjoint_additive
      exact ((derive _ _ adj).homEquiv _ _)
        (koszulCompletionChange _ p ((adj.homEquiv _ _).symm a))) := by
  rfl

end CompletionPush

section Composition

variable {M N P : Type*} [Category* M] [Category* N] [Category* P]
    [Abelian M] [Abelian N] [Abelian P]
    [IsGrothendieckAbelian.{1} M] [IsGrothendieckAbelian.{1} N]
    (F : M ⥤ N) (G : N ⥤ P) (H : M ⥤ P) [F.Additive] [G.Additive] [H.Additive]
    (e : F ⋙ G ≅ H)

private def compositeUnit :
    homotopyMap H ⟶ DerivedCategory.Qh ⋙ (totalRightDerived F ⋙ totalRightDerived G) :=
  let α := (homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso M (.up ℤ))
  let β := (homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso N (.up ℤ))
  Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).inv DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (F.mapHomotopyCategory (.up ℤ)) β ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight α (totalRightDerived G) ≫ (Functor.associator _ _ _).hom

/-- Compare deriving a composite with composing unbounded right derived functors.
The comparison itself needs no acyclicity hypothesis. -/
def derivedComposite :
    totalRightDerived H ⟶ totalRightDerived F ⋙ totalRightDerived G :=
  Functor.rightDerivedDesc _ ((homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso M (.up ℤ))) (HomotopyCategory.quasiIso M (.up ℤ))
    _ (compositeUnit F G H e)

/-- The defining equation of the derived composition map on homotopy
categories, before cancelling the derived unit on K-injectives. -/
theorem derivedComposite_unit :
    (homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso M (.up ℤ)) ≫
      Functor.whiskerLeft DerivedCategory.Qh (derivedComposite F G H e) =
      (Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).inv
        DerivedCategory.Qh ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (F.mapHomotopyCategory (.up ℤ))
          ((homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso N (.up ℤ))) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso M (.up ℤ))) (totalRightDerived G) ≫
        (Functor.associator _ _ _).hom) := by
  unfold derivedComposite
  rw [Functor.rightDerived_fac]
  rfl

/-- If the first functor carries K-injectives to K-injectives, the comparison
is invertible, as can be checked on the units at such complexes. -/
theorem derivedComposite_isIso
    (hF : ∀ I : CochainComplex M ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    IsIso (derivedComposite F G H e) := by
  unfold derivedComposite
  apply (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).mp
  apply Stacks.Cohomology.Localization.rightDerived_of_kInjectives
  intro I hI
  have := hF I hI
  have := isIso_totalRightDerivedUnit_app_of_isKInjective F I
  have : IsIso (((homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso N (.up ℤ))).app
        ((F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient M (.up ℤ)).obj I))) :=
    isIso_totalRightDerivedUnit_app_of_isKInjective G ((F.mapHomologicalComplex (.up ℤ)).obj I)
  dsimp only [compositeUnit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

end Composition

section Sites

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (L : GrothendieckTopology T)
    (A : Type 1) [CommRing A]

variable (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T) [u.IsContinuous J K] [v.IsContinuous K L]
    [w.IsContinuous J L] (e : u ⋙ v ≅ w)

/-- The comparison for a triangle of continuous functors, on unbounded
complexes of module sheaves. -/
@[expose] def derivedPushComparison :
    derivedPush J L A w ⟶ derivedPush K L A v ⋙ derivedPush J K A u :=
  derivedComposite _ _ _ (Functor.sheafPushforwardContinuousComp' e (ModuleCat.{1} A) J K L)

/-- Exactness of inverse image along the second site functor suffices
for the comparison to be invertible. -/
theorem derivedPushComparison_isIso
    [PreservesFiniteLimits (v.sheafPullback (ModuleCat.{1} A) K L)] :
    IsIso (derivedPushComparison J K L A u v w e) := by
  apply derivedComposite_isIso
  intro I hI
  let adj := v.sheafAdjunctionContinuous (ModuleCat.{1} A) K L
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ adj I

/-- A representably flat second site functor yields the derived
composition isomorphism. -/
@[expose] def derivedPushTriangle [RepresentablyFlat v] :
    derivedPush J L A w ≅ derivedPush K L A v ⋙ derivedPush J K A u :=
  have := inverseImageLex K L A v
  @asIso _ _ _ _ _ (derivedPushComparison_isIso J K L A u v w e)

end Sites

section Formal

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])} (A : Type 1) [CommRing A]
    (D : ModelCover p) (E : ModelCover q) [AlgebraicGeometry.IsSeparated p]
    [AlgebraicGeometry.IsProper q]

local notation "JD" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "U" f:max h:max => proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
  (ModelCover.map D E Side.formal f h) (rigid_analytic E) (rigid_analytic D)

/-- Direct image along the composite on formal opens. Continuity on the
whole pro-étale site is unnecessary here. -/
@[expose] def RνComposite (f : Y ⟶ Z) (hf : f ≫ q = p) :
    DerivedCategory (Sheaf JD (ModuleCat.{1} A)) ⥤
      DerivedCategory (Sheaf (formalZariski q) (ModuleCat.{1} A)) :=
  have := formalCompositeContinuous D E f hf
  derivedPush (formalZariski q) JD A (ν_formal E ⋙ U f hf)

/-- The derived direct image along the composite is computed by first
pushing onto the source formal model, then along its map to the target. -/
def RνCompositeIso (f : Y ⟶ Z) (hf : f ≫ q = p) :
    RνComposite A D E f hf ≅
      RνFormal A D ⋙ derivedPush (formalZariski q) (formalZariski p) A (formalOpenMap f hf) :=
  have := formalCompositeContinuous D E f hf
  derivedPushTriangle (formalZariski q) (formalZariski p) JD A (formalOpenMap f hf)
    (ν_formal D) _ (νFormalChange D E f hf).symm

/-- Comparison with the other order of derived direct images, for
continuous base change on pro-étale objects. -/
@[expose] def RνFormalChange (f : Y ⟶ Z) (hf : f ≫ q = p) [(U f hf).IsContinuous JE JD] :
    RνFormal A D ⋙ derivedPush (formalZariski q) (formalZariski p) A (formalOpenMap f hf) ⟶
      derivedPush JE JD A (U f hf) ⋙ RνFormal A E :=
  have := formalCompositeContinuous D E f hf
  (RνCompositeIso A D E f hf).inv ≫
    derivedPushComparison (formalZariski q) JE JD A (ν_formal E) (U f hf) _ (Iso.refl _)

/-- The derived square is invertible if the inverse image on pro-étale
module sheaves is exact. -/
theorem RνFormalChange_isIso (f : Y ⟶ Z) (hf : f ≫ q = p) [(U f hf).IsContinuous JE JD]
    [PreservesFiniteLimits ((U f hf).sheafPullback (ModuleCat.{1} A) JE JD)] :
    IsIso (RνFormalChange A D E f hf) := by
  have := formalCompositeContinuous D E f hf
  have h := derivedPushComparison_isIso (formalZariski q) JE JD A (ν_formal E)
    (U f hf) _ (Iso.refl _)
  exact IsIso.comp_isIso' (Iso.isIso_inv (RνCompositeIso A D E f hf)) h

/-- The square of derived direct images for a morphism of formal models. -/
@[expose] def RνFormalChangeIso (f : Y ⟶ Z) (hf : f ≫ q = p) [(U f hf).IsContinuous JE JD]
    [PreservesFiniteLimits ((U f hf).sheafPullback (ModuleCat.{1} A) JE JD)] :
    RνFormal A D ⋙ derivedPush (formalZariski q) (formalZariski p) A (formalOpenMap f hf) ≅
      derivedPush JE JD A (U f hf) ⋙ RνFormal A E :=
  @asIso _ _ _ _ _ (RνFormalChange_isIso A D E f hf)

/-- Take the adjoint of a map on the composite direct image. -/
def formalPullOfComposite (f : Y ⟶ Z) (hf : f ≫ q = p)
    {M : DerivedCategory (Sheaf JE (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf JD (ModuleCat.{1} A))}
    (a : (RνFormal A E).obj M ⟶ (RνComposite A D E f hf).obj N) :
    (formalPull A f hf).obj ((RνFormal A E).obj M) ⟶ (RνFormal A D).obj N :=
  ((formalPullAdjunction A f hf).homEquiv _ _).symm
    (a ≫ (RνCompositeIso A D E f hf).hom.app N)

/-- Pull back a direct image on the formal site using a morphism of
complexes into the derived pushforward on pro-étale sites. -/
def formalPullOfDerivedPush (f : Y ⟶ Z) (hf : f ≫ q = p) [(U f hf).IsContinuous JE JD]
    [PreservesFiniteLimits ((U f hf).sheafPullback (ModuleCat.{1} A) JE JD)]
    {M : DerivedCategory (Sheaf JE (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf JD (ModuleCat.{1} A))}
    (a : M ⟶ (derivedPush JE JD A (U f hf)).obj N) :
    (formalPull A f hf).obj ((RνFormal A E).obj M) ⟶ (RνFormal A D).obj N :=
  ((formalPullAdjunction A f hf).homEquiv _ _).symm
    ((RνFormal A E).map a ≫ (RνFormalChangeIso A D E f hf).inv.app N)

/-- The transpose is characterized by the original map on pro-étale complexes
pushed along the target projection, after passing around the derived square. -/
theorem formalPullOfDerivedPush_adj (f : Y ⟶ Z) (hf : f ≫ q = p) [(U f hf).IsContinuous JE JD]
    [PreservesFiniteLimits ((U f hf).sheafPullback (ModuleCat.{1} A) JE JD)]
    {M : DerivedCategory (Sheaf JE (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf JD (ModuleCat.{1} A))}
    (a : M ⟶ (derivedPush JE JD A (U f hf)).obj N) :
    (formalPullAdjunction A f hf).homEquiv _ _ (formalPullOfDerivedPush A D E f hf a) ≫
      (RνFormalChange A D E f hf).app N = (RνFormal A E).map a := by
  change _ ≫ (RνFormalChangeIso A D E f hf).hom.app N = _
  rw [formalPullOfDerivedPush, Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

end Formal

section Pullback

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A]

/-- Recover the degreewise description of the project's inverse image
by uniqueness of the left adjoint to the derived direct image. -/
def derivedPullExactIso (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u] :
    have := inverseImageLex J K A u
    have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
      Functor.additive_of_preserves_binary_products _
    derivedPull J K A u ≅ (u.sheafPullback (ModuleCat.{1} A) J K).mapDerivedCategory :=
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  (siteAdjunction J K A u).leftAdjointUniq
    (exactLeftAdjunction _ _ (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K))

/-- The identity site map induces the identity on the unbounded derived category. -/
def derivedPullId :
    derivedPull J J A (𝟭 C) ≅ 𝟭 _ :=
  (siteAdjunction J J A (𝟭 C)).leftAdjointUniq
    ((exactLeftAdjunction (𝟭 (Sheaf J (ModuleCat.{1} A))) _ Adjunction.id).ofNatIsoLeft
      (Functor.mapDerivedCategoryIdIso _))

end Pullback

section FormalLaws

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])} {r : W ⟶ Spec (CommRingCat.of 𝒪[K])}
    (A : Type 1) [CommRing A]

/-- Unit comparison for the inverse image on formal models. -/
def formalPullId (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) :
    formalPull A (𝟙 Y) (Category.id_comp p) ≅ 𝟭 _ :=
  derivedPullId (formalZariski p) A

/-- Identify the formal identity comparison with the site identity comparison. -/
theorem formalPullId_eq (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) :
    formalPullId A p = derivedPullId (formalZariski p) A := by rfl

/-- Composition comparison for the inverse image on formal models,
adjoint to the comparison of derived pushforwards. -/
@[expose] def formalPullComp (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q) :
    formalPull A (f ≫ g) (show (f ≫ g) ≫ r = p by rw [Category.assoc, hg, hf]) ≅
      formalPull A g hg ⋙ formalPull A f hf := by
  let h : (f ≫ g) ≫ r = p := by rw [Category.assoc, hg, hf]
  let e := derivedPushTriangle (formalZariski r) (formalZariski q) (formalZariski p) A
    (formalOpenMap g hg) (formalOpenMap f hf) (formalOpenMap (f ≫ g) h) (Iso.refl _)
  exact ((formalPullAdjunction A (f ≫ g) h).ofNatIsoRight e).leftAdjointUniq
    ((formalPullAdjunction A g hg).comp (formalPullAdjunction A f hf))

end FormalLaws

section Decalage

variable {S T : Type 1} [SmallCategory S] [SmallCategory T] (A : Type 1) [CommRing A]
    (x : A) (u : T ⥤ S)

/-- Reindexing the diagram of complexes commutes with the reduced free
resolution and the divided differential, including all restriction maps. -/
def etaDiagramReindex :
    etaDiagram S x ⋙
      ((Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u).mapHomologicalComplex (.up ℤ) ≅
      ((Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u).mapHomologicalComplex (.up ℤ) ⋙
        etaDiagram T x :=
  Iso.refl _

/-- On a diagram of modules, reindexing commutes with derived décalage.
The comparison is induced by the identity on the complexes of sections. -/
def derivedEtaReindex :
    derivedEtaDiagram S x ⋙
      ((Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u).mapDerivedCategory ⋙
        derivedEtaDiagram T x := by
  let α := Localization.fac _ (etaDiagram_inverts S x) DerivedCategory.Q
  let β := Localization.fac _ (etaDiagram_inverts T x) DerivedCategory.Q
  let R := (Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u
  let F := derivedEtaDiagram S x ⋙ R.mapDerivedCategory
  let G := R.mapDerivedCategory ⋙ derivedEtaDiagram T x
  refine Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ))
    (DerivedCategory.Q ⋙ F) (DerivedCategory.Q ⋙ G) F G ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight α R.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ R.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaDiagramReindex A x u) DerivedCategory.Q ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ β.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight R.mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _

/-- Reindexing on the derived category is lifted from the identity on complexes. -/
theorem derivedEtaReindex_eq :
    derivedEtaReindex A x u = (by
      let α := Localization.fac _ (etaDiagram_inverts S x) DerivedCategory.Q
      let β := Localization.fac _ (etaDiagram_inverts T x) DerivedCategory.Q
      let R := (Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u
      let F := derivedEtaDiagram S x ⋙ R.mapDerivedCategory
      let G := R.mapDerivedCategory ⋙ derivedEtaDiagram T x
      let e : etaDiagram S x ⋙ R.mapHomologicalComplex (.up ℤ) ≅
          R.mapHomologicalComplex (.up ℤ) ⋙ etaDiagram T x := Iso.refl _
      refine Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ))
        (DerivedCategory.Q ⋙ F) (DerivedCategory.Q ⋙ G) F G ?_
      exact (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight α R.mapDerivedCategory ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ R.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e DerivedCategory.Q ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ β.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight R.mapDerivedCategoryFactors.symm _ ≪≫
        Functor.associator _ _ _) := by
  rfl

end Decalage

section

open Stacks.Cohomology.SiteCohomologyPresheaf

variable {M N P : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P]
    [Abelian M] [Abelian N] [Abelian P] [IsGrothendieckAbelian.{1} M]

private def derivedPostExact (F : M ⥤ N) (V : N ⥤ P)
    [F.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    totalRightDerived (F ⋙ V) ≅ totalRightDerived F ⋙ V.mapDerivedCategory := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  refine Functor.rightDerivedNatIso _ _
    ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso M (.up ℤ)))
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    (HomotopyCategory.quasiIso M (.up ℤ)) ?_
  exact Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
    (.up ℤ)).symm DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm

end

section Presheaves

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K]
    [RepresentablyFlat u]

/-- The derived diagrams of sections of a direct image are obtained
by reindexing the derived diagrams of sections on the source. -/
def sectionsReindex :
    derivedPush J K A u ⋙ totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ≅
      totalRightDerived (sheafToPresheaf K (ModuleCat.{1} A)) ⋙
        ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory := by
  let U := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let R := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op
  let T := sheafToPresheaf K (ModuleCat.{1} A)
  let S := sheafToPresheaf J (ModuleCat.{1} A)
  let e : U ⋙ S ≅ T ⋙ R := Iso.refl _
  have := inverseImageLex J K A u
  let a := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := a.isLeftAdjoint
  have := a.left_adjoint_additive
  have := derivedComposite_isIso U S (T ⋙ R) e fun I hI =>
    CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ a I
  exact (asIso (derivedComposite U S (T ⋙ R) e)).symm ≪≫ derivedPostExact T R

/-- Derived sheafification is left adjoint to the diagram of derived sections. -/
def derivedSheafificationAdj :
    (presheafToSheaf J (ModuleCat.{1} A)).mapDerivedCategory ⊣
      totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) := by
  exact exactLeftAdjunction _ _ (sheafificationAdjunction J (ModuleCat.{1} A))

/-- The adjunction for derived sheafification uses the exact left adjoint. -/
theorem derivedSheafificationAdj_eq :
    derivedSheafificationAdj J A = (by
      let derive {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
          [IsGrothendieckAbelian.{1} N] (L : M ⥤ N) (R : N ⥤ M) [L.Additive] [R.Additive]
          [PreservesFiniteLimits L] [PreservesFiniteColimits L] (b : L ⊣ R) :
          L.mapDerivedCategory ⊣ totalRightDerived R := by
        let H := homotopyMap R
        let V := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
        let W := HomotopyCategory.quasiIso N (ComplexShape.up ℤ)
        let α := L.mapDerivedCategoryFactorsh
        let β := H.totalRightDerivedUnit DerivedCategory.Qh W
        have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
          Functor.isLeftDerivedFunctor_of_inverts _ _ α
        have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
            ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
          Functor.isLeftDerivedFunctor_of_inverts _ _
            ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
        have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
            (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
          Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp H _
        exact (b.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).derived V W α.hom β
      exact derive _ _ (sheafificationAdjunction J (ModuleCat.{1} A))) := by
  rfl

/-- Reindexing of derived sections is the composite of derived functors followed by the
comparison of an exact functor with right derived functors. -/
theorem sectionsReindex_eq :
    sectionsReindex J K A u = (by
      let post {M N P : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P]
          [Abelian M] [Abelian N] [Abelian P] [IsGrothendieckAbelian.{1} M]
          (F : M ⥤ N) (V : N ⥤ P) [F.Additive] [V.Additive]
          [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
          totalRightDerived (F ⋙ V) ≅ totalRightDerived F ⋙ V.mapDerivedCategory := by
        have := Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp
          (homotopyMap F) V.mapDerivedCategory
        refine Functor.rightDerivedNatIso _ _
          ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso M (.up ℤ)))
          (Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit
            (homotopyMap F) V.mapDerivedCategory)
          (HomotopyCategory.quasiIso M (.up ℤ)) ?_
        exact Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
          (.up ℤ)).symm DerivedCategory.Qh ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
          (Functor.associator _ _ _).symm
      let U := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
      let R := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op
      let T := sheafToPresheaf K (ModuleCat.{1} A)
      let S := sheafToPresheaf J (ModuleCat.{1} A)
      let e : U ⋙ S ≅ T ⋙ R := Iso.refl _
      have := inverseImageLex J K A u
      let a := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
      have := a.isLeftAdjoint
      have := a.left_adjoint_additive
      have := derivedComposite_isIso U S (T ⋙ R) e fun I hI =>
        CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ a I
      exact (asIso (derivedComposite U S (T ⋙ R) e)).symm ≪≫ post T R) := by
  rfl

end Presheaves

section

variable {M N P Q : Type*} [Category* M] [Category* N] [Category* P] [Category* Q]

private def pasteComparison {F : M ⥤ N} {G : N ⥤ P} {H : M ⥤ Q}
    {I : Q ⥤ P} {X : Type*} [Category* X] {Y : Type*} [Category* Y]
    {J : P ⥤ X} {K : Q ⥤ Y} {L : Y ⥤ X}
    (a : F ⋙ G ≅ H ⋙ I) (b : I ⋙ J ≅ K ⋙ L) :
    F ⋙ G ⋙ J ≅ (H ⋙ K) ⋙ L :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a J ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft H b ≪≫
    (Functor.associator _ _ _).symm

end

section PresheafEta

variable (C : Type 1) [Category.{0} C] (A : Type 1) [CommRing A] (x : A)

/-- The middle three factors of sheaf décalage. They apply diagram
décalage to the presheaf of complexes, with the indexing universe adjusted. -/
@[expose] def presheafEta :
    DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A) :=
  ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} A)).obj
    AsSmall.down).mapDerivedCategory ⋙
  derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) x ⋙
  ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} A)).obj
    AsSmall.up).mapDerivedCategory

variable {C} {B : Type 1} [Category.{0} B]

/-- Reindexing commutes with the presheaf part of décalage. -/
def presheafEtaReindex (u : C ⥤ B) :
    ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory ⋙
      presheafEta C A x ≅
      presheafEta B A x ⋙
        ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory := by
  let D := AsSmall.{1} Cᵒᵖ
  let E := AsSmall.{1} Bᵒᵖ
  let v : D ⥤ E := AsSmall.down ⋙ u.op ⋙ AsSmall.up
  let R := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op
  let S := (Functor.whiskeringLeft D E (ModuleCat.{1} A)).obj v
  let i := (Functor.whiskeringLeft D Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let j := (Functor.whiskeringLeft E Bᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ D (ModuleCat.{1} A)).obj AsSmall.up
  let s := (Functor.whiskeringLeft Bᵒᵖ E (ModuleCat.{1} A)).obj AsSmall.up
  let a : R.mapDerivedCategory ⋙ i.mapDerivedCategory ≅
      j.mapDerivedCategory ⋙ S.mapDerivedCategory :=
    (Functor.mapDerivedCategoryCompIso R i).trans (Functor.mapDerivedCategoryCompIso j S).symm
  let b : S.mapDerivedCategory ⋙ r.mapDerivedCategory ≅
      s.mapDerivedCategory ⋙ R.mapDerivedCategory :=
    (Functor.mapDerivedCategoryCompIso S r).trans (Functor.mapDerivedCategoryCompIso s R).symm
  exact pasteComparison a (pasteComparison (derivedEtaReindex A x v).symm b)

/-- Formula for reindexing through the two changes of indexing universe. -/
theorem presheafEtaReindex_eq (u : C ⥤ B) :
    presheafEtaReindex A x u = (by
      let D := AsSmall.{1} Cᵒᵖ
      let E := AsSmall.{1} Bᵒᵖ
      let v : D ⥤ E := AsSmall.down ⋙ u.op ⋙ AsSmall.up
      let R := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op
      let S := (Functor.whiskeringLeft D E (ModuleCat.{1} A)).obj v
      let i := (Functor.whiskeringLeft D Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
      let j := (Functor.whiskeringLeft E Bᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
      let r := (Functor.whiskeringLeft Cᵒᵖ D (ModuleCat.{1} A)).obj AsSmall.up
      let s := (Functor.whiskeringLeft Bᵒᵖ E (ModuleCat.{1} A)).obj AsSmall.up
      let a : R.mapDerivedCategory ⋙ i.mapDerivedCategory ≅
          j.mapDerivedCategory ⋙ S.mapDerivedCategory :=
        (Functor.mapDerivedCategoryCompIso R i).trans (Functor.mapDerivedCategoryCompIso j S).symm
      let b : S.mapDerivedCategory ⋙ r.mapDerivedCategory ≅
          s.mapDerivedCategory ⋙ R.mapDerivedCategory :=
        (Functor.mapDerivedCategoryCompIso S r).trans (Functor.mapDerivedCategoryCompIso s R).symm
      let b' := (derivedEtaReindex A x v).symm
      let d := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b' r.mapDerivedCategory ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫
        (Functor.associator _ _ _).symm
      exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ d ≪≫
        (Functor.associator _ _ _).symm) := by
  rfl

end PresheafEta

section DecalageChange

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B)
    [u.IsContinuous J K] [RepresentablyFlat u]

/-- Sheafification of the décalage of the derived sections diagram. -/
@[expose] def sheafifiedEta :
    DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤ DerivedCategory (Sheaf J (ModuleCat.{1} A)) :=
  totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ⋙
    presheafEta C A x ⋙ (presheafToSheaf J (ModuleCat.{1} A)).mapDerivedCategory

/-- Reindex sections and take the mate of their comparison under
derived sheafification. This direction only gives a morphism. -/
def sheafifiedEtaPush :
    derivedPush J K A u ⋙ sheafifiedEta J A x ⟶
      sheafifiedEta K A x ⋙ derivedPush J K A u := by
  let U := derivedPush J K A u
  let F := (presheafToSheaf J (ModuleCat.{1} A)).mapDerivedCategory
  let G := (presheafToSheaf K (ModuleCat.{1} A)).mapDerivedCategory
  let T := totalRightDerived (sheafToPresheaf K (ModuleCat.{1} A))
  let R := ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory
  let a := sectionsReindex J K A u
  let b := presheafEtaReindex A x u
  let d : R ⋙ F ⟶ G ⋙ U :=
    (mateEquiv (G := R) (H := U) (derivedSheafificationAdj K A)
      (derivedSheafificationAdj J A)).symm a.inv
  exact Functor.whiskerRight (pasteComparison a b).hom F ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (T ⋙ presheafEta B A x) d ≫
    (Functor.associator _ _ _).inv

/-- Inverse-image comparison for sheafified diagram décalage, obtained
from the direct-image comparison by the site's derived adjunction. -/
def sheafifiedEtaPull :
    sheafifiedEta J A x ⋙ derivedPull J K A u ⟶
      derivedPull J K A u ⋙ sheafifiedEta K A x :=
  (mateEquiv (G := sheafifiedEta J A x) (H := sheafifiedEta K A x)
    (siteAdjunction J K A u) (siteAdjunction J K A u)).symm (sheafifiedEtaPush J K A x u)

/-- For any coefficient map on an inverse image, the adjoint of its
décalage is the décalage of the adjoint followed by the comparison. -/
theorem sheafifiedEtaPull_transpose
    {M : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : (derivedPull J K A u).obj M ⟶ N) :
    (siteAdjunction J K A u).homEquiv _ _
      ((sheafifiedEtaPull J K A x u).app M ≫ (sheafifiedEta K A x).map f) =
      (sheafifiedEta J A x).map ((siteAdjunction J K A u).homEquiv _ _ f) ≫
        (sheafifiedEtaPush J K A x u).app N := by
  let a := siteAdjunction J K A u
  have h := unit_mateEquiv_symm (G := sheafifiedEta J A x) (H := sheafifiedEta K A x)
    a a (sheafifiedEtaPush J K A x u) M
  have h' := (sheafifiedEtaPush J K A x u).naturality f
  simp only [Functor.comp_map] at h'
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    Category.assoc, h', ← Category.assoc, ← Category.assoc ((sheafifiedEta J A x).map _)]
  exact congrArg (fun y => y ≫ (derivedPush J K A u).map ((sheafifiedEta K A x).map f)) h.symm

/-- Compute the comparison in the direct image direction on a single object. -/
theorem sheafifiedEtaPush_app (N : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    let U := derivedPush J K A u
    let F := (presheafToSheaf J (ModuleCat.{1} A)).mapDerivedCategory
    let T := totalRightDerived (sheafToPresheaf K (ModuleCat.{1} A))
    let R := ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory
    let a := sectionsReindex J K A u
    let b := presheafEtaReindex A x u
    let d := (mateEquiv (G := R) (H := U) (derivedSheafificationAdj K A)
      (derivedSheafificationAdj J A)).symm a.inv
    (sheafifiedEtaPush J K A x u).app N =
      F.map ((presheafEta C A x).map (a.hom.app N) ≫ b.hom.app (T.obj N)) ≫
        d.app ((presheafEta B A x).obj (T.obj N)) := by
  intro U F T R a b d
  change F.map (𝟙 _ ≫ (presheafEta C A x).map (a.hom.app N) ≫
    𝟙 _ ≫ b.hom.app (T.obj N) ≫ 𝟙 _) ≫ 𝟙 _ ≫
    d.app ((presheafEta B A x).obj (T.obj N)) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end DecalageChange

section KoszulNaturality

section

variable {M : Type*} [Category* M] [Abelian M]

/-- Functoriality of the p-power tower `pPowerTower p` in the coefficient object. -/
@[expose] def pPowerTowerMap (p : ℕ) {X X' : M} (f : X ⟶ X') :
    pPowerTower p X ⟶ pPowerTower p X' where
  app _ := f
  naturality i j _ := by
    change (p ^ (i.unop - j.unop) • 𝟙 X) ≫ f = f ≫ (p ^ (i.unop - j.unop) • 𝟙 X')
    rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]

private theorem pPowerDifferential_natural (p : ℕ) {X X' : M} (f : X ⟶ X') :
    pPowerDifferential p X ≫ (Functor.const ℕᵒᵖ).map f =
      pPowerTowerMap p f ≫ pPowerDifferential p X' := by
  apply NatTrans.ext
  funext i
  change (p ^ i.unop • 𝟙 X) ≫ f = f ≫ (p ^ i.unop • 𝟙 X')
  rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]

/-- Functoriality of the two-term Koszul tower `pKoszulTower p` in the coefficient object. -/
@[expose] def pKoszulTowerMap (p : ℕ) {X X' : M} (f : X ⟶ X') :
    pKoszulTower p X ⟶ pKoszulTower p X' :=
  ObjectProperty.homMk
    (CochainComplex.mappingCone.map _ _
      ((CochainComplex.singleFunctor _ 0).map (pPowerTowerMap p f))
      ((CochainComplex.singleFunctor _ 0).map ((Functor.const ℕᵒᵖ).map f))
      (by rw [← Functor.map_comp, ← Functor.map_comp, pPowerDifferential_natural]))

end

section

variable {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N]

private theorem mapHomologicalComplexIso_natural (L : M ⥤ N) [L.Additive]
    {X₁ X₂ Y₁ Y₂ : CochainComplex M ℤ} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (L.mapHomologicalComplex (.up ℤ)).map (CochainComplex.mappingCone.map φ₁ φ₂ a b comm) ≫
        (CochainComplex.mappingCone.mapHomologicalComplexIso φ₂ L).hom =
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ₁ L).hom ≫
        CochainComplex.mappingCone.map _ _
          ((L.mapHomologicalComplex (.up ℤ)).map a)
          ((L.mapHomologicalComplex (.up ℤ)).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) := by
  rw [← cancel_epi (CochainComplex.mappingCone.mapHomologicalComplexIso φ₁ L).inv]
  simp only [Iso.inv_hom_id_assoc]
  ext n
  rw [CochainComplex.mappingCone.ext_from_iff _ (n + 1) n rfl]
  simp only [HomologicalComplex.comp_f, Category.assoc,
    CochainComplex.mappingCone.mapHomologicalComplexIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, HomologicalComplex.Hom.isoOfComponents_inv_f,
    CochainComplex.mappingCone.mapHomologicalComplexXIso_eq _ L n (n + 1) rfl,
    CochainComplex.mappingCone.mapHomologicalComplexXIso'_hom,
    CochainComplex.mappingCone.mapHomologicalComplexXIso'_inv,
    Functor.mapHomologicalComplex_map_f, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.ext_to_iff _ n (n + 1) rfl]
  constructor <;> constructor <;>
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      CochainComplex.mappingCone.inl_v_fst_v_assoc, CochainComplex.mappingCone.inr_f_fst_v_assoc,
      CochainComplex.mappingCone.inl_v_snd_v_assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc,
      CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v,
      CochainComplex.mappingCone.inl_v_snd_v, CochainComplex.mappingCone.inr_f_snd_v,
      CochainComplex.mappingCone.inl_v_desc_f_assoc, CochainComplex.mappingCone.inr_f_desc_f_assoc,
      CochainComplex.mappingCone.inl_v_desc_f, CochainComplex.mappingCone.inr_f_desc_f,
      CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_X,
      Category.id_comp, Category.comp_id, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add,
      ← L.map_comp, L.map_zero]

private theorem mapPKoszulTower_natural (F : M ⥤ N) [F.Additive] (p : ℕ)
    {X X' : M} {Y Y' : N} (f : X ⟶ X') (g : Y ⟶ Y')
    (a : F.obj X ⟶ Y) (a' : F.obj X' ⟶ Y') (h : F.map f ≫ a' = a ≫ g) :
    let W := (Functor.whiskeringRight ℕᵒᵖ M N).obj F
    W.mapCochainComplexPlus.map (pKoszulTowerMap p f) ≫ mapPKoszulTower F p a' =
      mapPKoszulTower F p a ≫ pKoszulTowerMap p g := by
  intro W
  apply ObjectProperty.hom_ext
  have hpf : (CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X) ≫
      (CochainComplex.singleFunctor _ 0).map ((Functor.const ℕᵒᵖ).map f) =
      (CochainComplex.singleFunctor _ 0).map (pPowerTowerMap p f) ≫
        (CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X') := by
    rw [← Functor.map_comp, ← Functor.map_comp, pPowerDifferential_natural]
  have hpg : (CochainComplex.singleFunctor _ 0).map (pPowerDifferential p Y) ≫
      (CochainComplex.singleFunctor _ 0).map ((Functor.const ℕᵒᵖ).map g) =
      (CochainComplex.singleFunctor _ 0).map (pPowerTowerMap p g) ≫
        (CochainComplex.singleFunctor _ 0).map (pPowerDifferential p Y') := by
    rw [← Functor.map_comp, ← Functor.map_comp, pPowerDifferential_natural]
  have hta : ((W.mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X))) ≫
      ((HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app
          ((Functor.const ℕᵒᵖ).obj X) ≫
        (CochainComplex.singleFunctor _ 0).map (degreeZeroMap F a)) =
      ((HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app (pPowerTower p X) ≫
        (CochainComplex.singleFunctor _ 0).map (powersMap F p a)) ≫
      (CochainComplex.singleFunctor _ 0).map (pPowerDifferential p Y) := by
    have he : (W.mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X)) ≫
        (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app
          ((Functor.const ℕᵒᵖ).obj X) =
      (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app (pPowerTower p X) ≫
        (CochainComplex.singleFunctor _ 0).map (W.map (pPowerDifferential p X)) :=
      (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.naturality
        (pPowerDifferential p X)
    rw [← Category.assoc, he, Category.assoc, ← Functor.map_comp, powersSquare, Functor.map_comp,
      Category.assoc]
  have hta' : ((W.mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X'))) ≫
      ((HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app
          ((Functor.const ℕᵒᵖ).obj X') ≫
        (CochainComplex.singleFunctor _ 0).map (degreeZeroMap F a')) =
      ((HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app (pPowerTower p X') ≫
        (CochainComplex.singleFunctor _ 0).map (powersMap F p a')) ≫
      (CochainComplex.singleFunctor _ 0).map (pPowerDifferential p Y') := by
    have he : (W.mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X')) ≫
        (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app
          ((Functor.const ℕᵒᵖ).obj X') =
      (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app (pPowerTower p X') ≫
        (CochainComplex.singleFunctor _ 0).map (W.map (pPowerDifferential p X')) :=
      (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.naturality
        (pPowerDifferential p X')
    rw [← Category.assoc, he, Category.assoc, ← Functor.map_comp, powersSquare, Functor.map_comp,
      Category.assoc]
  change (W.mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.mappingCone.map _ _
          ((CochainComplex.singleFunctor _ 0).map (pPowerTowerMap p f))
          ((CochainComplex.singleFunctor _ 0).map ((Functor.const ℕᵒᵖ).map f)) hpf) ≫
      ((CochainComplex.mappingCone.mapHomologicalComplexIso _ W).hom ≫
        CochainComplex.mappingCone.map _ _ _ _ hta') =
    ((CochainComplex.mappingCone.mapHomologicalComplexIso _ W).hom ≫
        CochainComplex.mappingCone.map _ _ _ _ hta) ≫
      CochainComplex.mappingCone.map _ _
        ((CochainComplex.singleFunctor _ 0).map (pPowerTowerMap p g))
        ((CochainComplex.singleFunctor _ 0).map ((Functor.const ℕᵒᵖ).map g)) hpg
  rw [← Category.assoc, mapHomologicalComplexIso_natural, Category.assoc, Category.assoc,
    ← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 1
  congr 1
  · let e := (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom
    have hn : (W.mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.singleFunctor _ 0).map (pPowerTowerMap p f)) ≫
        e.app (pPowerTower p X') =
      e.app (pPowerTower p X) ≫ (CochainComplex.singleFunctor _ 0).map (W.map (pPowerTowerMap p f)) :=
      e.naturality (pPowerTowerMap p f)
    rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    apply NatTrans.ext
    funext i
    exact h
  · let e := (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom
    have hn : (W.mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.singleFunctor _ 0).map ((Functor.const ℕᵒᵖ).map f)) ≫
        e.app ((Functor.const ℕᵒᵖ).obj X') =
      e.app ((Functor.const ℕᵒᵖ).obj X) ≫
        (CochainComplex.singleFunctor _ 0).map (W.map ((Functor.const ℕᵒᵖ).map f)) :=
      e.naturality ((Functor.const ℕᵒᵖ).map f)
    rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    apply NatTrans.ext
    funext i
    exact h

/-- Functoriality of derived p-completion `koszulCompletion p` in the coefficient object. -/
@[expose] def koszulCompletionMap [HasLimitsOfShape ℕᵒᵖ M] [EnoughInjectives (ℕᵒᵖ ⥤ M)]
    (p : ℕ) {X X' : M} (f : X ⟶ X') :
    koszulCompletion p X ⟶ koszulCompletion p X' :=
  letI : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
  DerivedCategory.Plus.ι.map
    (lim.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (pKoszulTowerMap p f)))

/-- Naturality of `koszulCompletionChange` under compatible morphisms of coefficients. -/
theorem koszulCompletionChange_natural
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
    (F : M ⥤ N) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (p : ℕ) {X X' : M} {Y Y' : N} (f : X ⟶ X') (g : Y ⟶ Y')
    (a : F.obj X ⟶ Y) (a' : F.obj X' ⟶ Y') (h : F.map f ≫ a' = a ≫ g) :
    F.mapDerivedCategory.map (koszulCompletionMap p f) ≫ koszulCompletionChange F p a' =
      koszulCompletionChange F p a ≫ koszulCompletionMap p g := by
  have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
  have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
  let W := (Functor.whiskeringRight ℕᵒᵖ M N).obj F
  have : PreservesFiniteLimits W :=
    ⟨fun I _ _ => preservesLimitsOfShape_of_evaluation _ I fun i =>
      inferInstanceAs (PreservesLimitsOfShape I ((evaluation ℕᵒᵖ M).obj i ⋙ F))⟩
  have : PreservesFiniteColimits W :=
    ⟨fun I _ _ => preservesColimitsOfShape_of_evaluation _ I fun i =>
      inferInstanceAs (PreservesColimitsOfShape I ((evaluation ℕᵒᵖ M).obj i ⋙ F))⟩
  let b := boundedSquare lim lim W F (towerComparison F)
  let hX : W.mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Q.obj (pKoszulTower p X)) ⟶
      DerivedCategory.Plus.Q.obj (W.mapCochainComplexPlus.obj (pKoszulTower p X)) :=
    ObjectProperty.homMk (W.mapDerivedCategoryFactors.hom.app (pKoszulTower p X).obj)
  let hX' : W.mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Q.obj (pKoszulTower p X')) ⟶
      DerivedCategory.Plus.Q.obj (W.mapCochainComplexPlus.obj (pKoszulTower p X')) :=
    ObjectProperty.homMk (W.mapDerivedCategoryFactors.hom.app (pKoszulTower p X').obj)
  change DerivedCategory.Plus.ι.map (F.mapDerivedCategoryPlus.map
        (lim.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (pKoszulTowerMap p f)))) ≫
      DerivedCategory.Plus.ι.map (b.app (DerivedCategory.Plus.Q.obj (pKoszulTower p X')) ≫
        lim.rightDerivedFunctorPlus.map (hX' ≫ DerivedCategory.Plus.Q.map (mapPKoszulTower F p a'))) =
    DerivedCategory.Plus.ι.map (b.app (DerivedCategory.Plus.Q.obj (pKoszulTower p X)) ≫
        lim.rightDerivedFunctorPlus.map (hX ≫ DerivedCategory.Plus.Q.map (mapPKoszulTower F p a))) ≫
      DerivedCategory.Plus.ι.map
        (lim.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (pKoszulTowerMap p g)))
  rw [← DerivedCategory.Plus.ι.map_comp, ← DerivedCategory.Plus.ι.map_comp]
  congr 1
  have hb := b.naturality (DerivedCategory.Plus.Q.map (pKoszulTowerMap p f))
  dsimp only [Functor.comp_map] at hb
  rw [← Category.assoc, hb, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  have hfac : W.mapDerivedCategoryPlus.map (DerivedCategory.Plus.Q.map (pKoszulTowerMap p f)) ≫
      hX' =
    hX ≫ DerivedCategory.Plus.Q.map (W.mapCochainComplexPlus.map (pKoszulTowerMap p f)) := by
    apply ObjectProperty.hom_ext
    exact W.mapDerivedCategoryFactors.hom.naturality (pKoszulTowerMap p f).hom
  rw [← Category.assoc, hfac, Category.assoc, ← DerivedCategory.Plus.Q.map_comp,
    mapPKoszulTower_natural F p f g a a' h, DerivedCategory.Plus.Q.map_comp, Category.assoc]

end

section

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A]
    (u : C ⥤ B) [u.IsContinuous J K]

/-- Naturality of `koszulCompletionPush` under morphisms intertwining direct-image pullback maps. -/
theorem koszulCompletionPush_natural (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    {M M' : Sheaf J (ModuleCat.{1} A)} {N N' : Sheaf K (ModuleCat.{1} A)}
    (f : M ⟶ M') (g : N ⟶ N')
    (a : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj N)
    (a' : M' ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj N')
    (h : f ≫ a' = a ≫ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).map g) :
    haveI := completeTowerInjectives J A
    haveI := completeTowerInjectives K A
    koszulCompletionMap p f ≫ koszulCompletionPush J K A u p a' =
      koszulCompletionPush J K A u p a ≫ (derivedPush J K A u).map (koszulCompletionMap p g) := by
  have := completeTowerInjectives J A
  have := completeTowerInjectives K A
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  have hadj : (u.sheafPullback (ModuleCat.{1} A) J K).map f ≫ (adj.homEquiv _ _).symm a' =
      (adj.homEquiv _ _).symm a ≫ g := by
    rw [← adj.homEquiv_naturality_left_symm, h, adj.homEquiv_naturality_right_symm]
  change koszulCompletionMap p f ≫
      ((exactLeftAdjunction _ _ adj).homEquiv _ _)
        (koszulCompletionChange _ p ((adj.homEquiv _ _).symm a')) =
    ((exactLeftAdjunction _ _ adj).homEquiv _ _)
      (koszulCompletionChange _ p ((adj.homEquiv _ _).symm a)) ≫
      (totalRightDerived (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).map
        (koszulCompletionMap p g)
  rw [← (exactLeftAdjunction _ _ adj).homEquiv_naturality_left,
    koszulCompletionChange_natural _ p f g _ _ hadj,
    (exactLeftAdjunction _ _ adj).homEquiv_naturality_right]

end

end KoszulNaturality

end Masullo.Foundations.PrismaticSite.AOmega
