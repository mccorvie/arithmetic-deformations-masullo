module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Site
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Mathlib.Algebra.Homology.Functor

/-!
# Derived direct image and décalage on the formal Zariski site

BMS1 Definition 9.1, p. 69. Work on the whole diagram of formal opens
throughout. The functor on complexes for décalage uses the reduced free
resolution of Appendix A. Its descent to the derived category is by
objectwise preservation of quasi-isomorphisms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite Masullo.ADI.Scholze
open Masullo.Foundations.ChartSite
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard

section DirectImage

variable {S Z : Type 1} [SmallCategory S] [SmallCategory Z]
  (J : GrothendieckTopology S) (A : Type 1) [CommRing A]
  (P : Z → ObjectProperty Sᵒᵖ) (hP : ∀ ⦃U V : Z⦄, (U ⟶ V) → P U ≤ P V)

/-- Compatible sections on the tests lying above each open. -/
@[expose] def openFamilies (M : Sheaf J (ModuleCat.{1} A)) :
    Zᵒᵖ ⥤ ModuleCat.{1} A where
  obj U := limit ((P U.unop).ι ⋙ M.obj)
  map f := limit.pre _ (ObjectProperty.ιOfLE (hP f.unop))
  map_id U := by
    exact (limit.pre_id ((P U.unop).ι ⋙ M.obj)).trans (lim.map_id _)
  map_comp f g := (limit.pre_pre _ (ObjectProperty.ιOfLE (hP f.unop))
    (ObjectProperty.ιOfLE (hP g.unop))).symm

/-- The restriction maps between opens are taken before deriving. -/
@[expose] def openSections : Sheaf J (ModuleCat.{1} A) ⥤ Zᵒᵖ ⥤ ModuleCat.{1} A where
  obj := openFamilies J A P hP
  map v :=
    { app := fun U => lim.map (Functor.whiskerLeft (P U.unop).ι v.hom)
      naturality := by
        intro U V f
        let i := ObjectProperty.ιOfLE (hP f.unop)
        have e := familyMap_naturality (b := (P U.unop).ι) (a := (P V.unop).ι) v.hom i rfl
        simp only [familyMap, eqToHom_refl, Category.comp_id] at e
        exact e }
  map_id M := NatTrans.ext (funext fun U => lim.map_id ((P U.unop).ι ⋙ M.obj))
  map_comp f g := NatTrans.ext (funext fun U => lim.map_comp
    (Functor.whiskerLeft (P U.unop).ι f.hom) (Functor.whiskerLeft (P U.unop).ι g.hom))

instance instOpenSectionsAdditive : (openSections J A P hP).Additive where
  map_add {_ _} f g := NatTrans.ext (funext fun U => lim.map_add
    (f := Functor.whiskerLeft (P U.unop).ι f.hom) (g := Functor.whiskerLeft (P U.unop).ι g.hom))

end DirectImage

section Decalage
open DerivedCategory

variable (S : Type 1) [SmallCategory S] {A : Type 1} [CommRing A]

/-- Turn a strict diagram of complexes back into a complex of diagrams. -/
@[expose] def assembleComplex :
    (S ⥤ CochainComplex (ModuleCat.{1} A) ℤ) ⥤ CochainComplex (S ⥤ ModuleCat.{1} A) ℤ where
  obj F :=
    { X := fun i => F ⋙ HomologicalComplex.eval _ _ i
      d := fun i j => { app := fun s => (F.obj s).d i j,
                         naturality := fun _ _ f => (F.map f).comm i j }
      shape := fun i j h => NatTrans.ext (funext fun s => (F.obj s).shape i j h)
      d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun s => (F.obj s).d_comp_d i j k) }
  map f :=
    { f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
      comm' := fun i j _ => NatTrans.ext (funext fun s => (f.app s).comm i j) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Resolve and apply η simultaneously on all opens, preserving restrictions. -/
@[expose] def etaDiagram (x : A) :
    CochainComplex (S ⥤ ModuleCat.{1} A) ℤ ⥤ CochainComplex (S ⥤ ModuleCat.{1} A) ℤ :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight _ _ _).obj (leta x) ⋙ assembleComplex S

theorem etaDiagram_inverts (x : A) :
    (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ)).IsInvertedBy
      (etaDiagram S x ⋙ Q) := by
  intro K L f hf
  apply (isIso_Q_map_iff_quasiIso _ _).mpr
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro s
  exact gbcC_leta_quasiIso x _ ((HomologicalComplex.quasiIso_iff_evaluation f).mp hf s)

/-- Objectwise derived décalage on the derived category of presheaves. -/
@[expose] def derivedEtaDiagram (x : A) :
    DerivedCategory (S ⥤ ModuleCat.{1} A) ⥤ DerivedCategory (S ⥤ ModuleCat.{1} A) :=
  Localization.lift _ (etaDiagram_inverts S x) Q

/-- Décalage on sheaves. Use derived sections on the opens, followed by
the diagram construction and exact sheafification. -/
@[expose] def sheafEta (J : GrothendieckTopology S) (x : A) :
    DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤ DerivedCategory (Sheaf J (ModuleCat.{1} A)) :=
  (sheafToPresheaf J _).rightDerivedFunctor ⋙ derivedEtaDiagram _ x ⋙
    (presheafToSheaf J _).mapDerivedCategory

end Decalage

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (R : smoothZ.FullSubcategory)
local notation "B" => (Functor.obj (qTarget (QBase.period c)) R : CommAlgCat (QBase.V (QBase.period c)))
local notation "Y₀" => PrimeSpectrum (B ⧸ Ideal.span {(p.val : B)})
local notation "PTest" => ObjectProperty.FullSubcategory (perfectoidTowers c R)

/-- Specialization over U. Every point of the special fibre of the
integral model of the test must land in U. -/
@[expose] def aboveOpen (U : AsSmall.{1} (TopologicalSpace.Opens Y₀)) :
    ObjectProperty (AsSmall.{1} PTestᵒᵖ)ᵒᵖ := fun X =>
  let T := (AsSmall.down.obj X.unop).unop.obj
  let r := Ideal.quotientMap (Ideal.span {(p.val : T.T)}) T.point.toRingHom
    (preserves_p p.val T.point)
  ∀ y, PrimeSpectrum.comap r y ∈ AsSmall.down.obj U

theorem aboveOpen_mono {U V : AsSmall.{1} (TopologicalSpace.Opens Y₀)} (f : U ⟶ V) :
    aboveOpen c R U ≤ aboveOpen c R V :=
  fun _ hx y => leOfHom (AsSmall.down.map f) (hx y)

/-- Paper: BMS1 Definition 9.1, p. 69. Compute Rν_* by deriving compatible
families on all tests over a formal open, then sheafifying exactly. -/
@[expose] def Rnu :
    DerivedCategory (Sheaf (JPro c R) (ModuleCat.{1} (ULift.{1} (Ainf c)))) ⥤
      DerivedCategory (Sheaf (JZar c R) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  (openSections (JPro c R) (ULift.{1} (Ainf c)) (aboveOpen c R)
    (fun _ _ f => aboveOpen_mono c R f)).rightDerivedFunctor ⋙
      (presheafToSheaf (JZar c R) _).mapDerivedCategory

/-- Paper: BMS1 Definition 9.1, p. 69. The décalage parameter [ε] − 1. -/
@[expose] def letaMu :
    DerivedCategory (Sheaf (JZar c R) (ModuleCat.{1} (ULift.{1} (Ainf c)))) ⥤
      DerivedCategory (Sheaf (JZar c R) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  sheafEta _ _ (ULift.up ((QBase.period c).q - (1 : (QBase.period c).P.obj.carrier)) : ULift.{1} (Ainf c))

/-- Paper: BMS1 Definition 9.1, p. 69. The complex on the small formal
Zariski site, with derived p-completed pro-étale coefficients. -/
@[expose] def bmsAOmega :
    DerivedCategory (Sheaf (JZar c R) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  (letaMu c R).obj ((Rnu c R).obj (AinfComplex c R))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Derived Zariski sections
of the décalage, with scalars returned to the original Witt ring. -/
@[expose] def bmsSectionsObj : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  ((globalSections (ULift.{1} (Ainf c)) (JZar c R)).rightDerivedFunctor ⋙
    (ModuleCat.restrictScalars.{1}
      (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).obj (bmsAOmega c R)

end Masullo.Foundations.PrismaticSite
