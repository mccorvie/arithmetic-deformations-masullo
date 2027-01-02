module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Classes
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-! # The pullback of étale hypercohomology on the small étale sites

Complete, Part II, §II.3.1.3, p. 176. The maps of the functor `X ↦ ℍ^d(X_ét, 𝒞_{H_A,D})` are computed
on the small étale sites. There are injective resolutions `𝒞_{H_A,D} ⟶ P_X` on the affine étale
charts of every smooth scheme `X` of finite type, and for every `f : Y ⟶ X` a pullback `P_X ⟶ P_Y`
along `f`, which extends on charts the maps `C_D(R) ⟶ C_D(R')` of the algebra maps `R ⟶ R'` over `f`. The
map on `ℍ^d` is the map induced on the cohomology of global sections.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory Masullo.ADIV
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.PartII.Chapter2 (globalSections derivedGlobalSections)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Chase

variable {T : Type*} [Category* T]

private theorem paste_squares {P₀ P₁ P₂ P₃ Q₀ Q₁ Q₂ Q₃ : T} {d₀ : P₀ ⟶ Q₀} {d₁ : P₁ ⟶ Q₁}
    {d₂ : P₂ ⟶ Q₂} {d₃ : P₃ ⟶ Q₃} {a : P₀ ⟶ P₁} {a' : Q₀ ⟶ Q₁} {b : P₁ ⟶ P₂} {b' : Q₁ ⟶ Q₂}
    {c : P₂ ⟶ P₃} {c' : Q₂ ⟶ Q₃} (h₁ : d₀ ≫ a' = a ≫ d₁) (h₂ : b ≫ d₂ = d₁ ≫ b')
    (h₃ : d₂ ≫ c' = c ≫ d₃) : (a ≫ b ≫ c) ≫ d₃ = d₀ ≫ a' ≫ b' ≫ c' := by
  have h₄ : d₀ ≫ a' ≫ b' ≫ c' = a ≫ (d₁ ≫ b') ≫ c' := by
    rw [← Category.assoc d₀, h₁]
    simp only [Category.assoc]
  rw [h₄, ← h₂]
  simp only [Category.assoc, h₃]

private theorem paste_iso {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : T} {h : X₁ ⟶ X₂} {h' : Y₁ ⟶ Y₂}
    {c : X₃ ⟶ X₂} {c' : Y₃ ⟶ Y₂} [icX : IsIso c] [icY : IsIso c']
    {s : X₃ ⟶ X₄} {s' : Y₃ ⟶ Y₄} {f₁ : X₁ ⟶ Y₁}
    {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃} {f₄ : X₄ ⟶ Y₄} (h₁ : f₁ ≫ h' = h ≫ f₂) (h₂ : f₃ ≫ c' = c ≫ f₂)
    (h₃ : s ≫ f₄ = f₃ ≫ s') : (h ≫ inv c ≫ s) ≫ f₄ = f₁ ≫ h' ≫ inv c' ≫ s' := by
  have h₄ : inv c ≫ f₃ = f₂ ≫ inv c' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h₂, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [Category.assoc, h₃]
  rw [← Category.assoc (inv c), h₄, ← Category.assoc f₁, h₁]
  simp only [Category.assoc]

private theorem resolution_chase {A B C D E F : T} {a : A ⟶ B} {b : B ⟶ C}
    {c : C ⟶ D} [IsIso c] {p : A ⟶ E} {q : F ⟶ E} [iq : IsIso q] {r : F ⟶ C}
    {u : B ⟶ D} {v : E ⟶ D} (hb : b ≫ c = u) (ha : a ≫ u = p ≫ v)
    (hq : q ≫ v = r ≫ c) : a ≫ b = p ≫ inv q ≫ r := by
  apply (cancel_mono c).mp
  rw [Category.assoc, hb, ha, Category.assoc, Category.assoc, ← hq, IsIso.inv_hom_id_assoc]

end Chase

section Resolution

variable {k : Type} [CommRing k] {C : Type 1} [Category.{0} C]
  (ι : C ⥤ (smoothOver k).FullSubcategory) (R : Type) [CommRing R]

local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology k
local notation "j" X:arg => Scheme.AffineEtale.topology
  (Comma.left (ObjectProperty.FullSubcategory.obj (Functor.obj ι X)))
local notation "Γ" X:arg => globalSections R (j X)
local notation "ρ" X:arg => restrictSheaf (Functor.obj ι X) R

variable (I : CochainComplex.Plus (Sheaf (smoothTopology k) (ModuleCat.{0} R)))

/-- Paper: Complete §II.3.1.3, p. 176. Pullback along `f : Y ⟶ X` of the global sections on the small
étale sites of a complex of sheaves on all smooth schemes. -/
@[expose] def globalPull {X Y : C} (f : Y ⟶ X) :
    (Γ X).mapCochainComplexPlus.obj ((ρ X).mapCochainComplexPlus.obj I) ⟶
      (Γ Y).mapCochainComplexPlus.obj ((ρ Y).mapCochainComplexPlus.obj I) :=
  ObjectProperty.homMk
    { f := fun m => (sectionsAtIso (ι.obj X) R).inv.app (I.obj.X m) ≫
        (I.obj.X m).obj.map (ι.map f).op ≫ (sectionsAtIso (ι.obj Y) R).hom.app (I.obj.X m)
      comm' := fun m m' _ => by
        have h₁ := (sectionsAtIso (ι.obj X) R).inv.naturality (I.obj.d m m')
        have h₂ := (I.obj.d m m').hom.naturality (ι.map f).op
        have h₃ := (sectionsAtIso (ι.obj Y) R).hom.naturality (I.obj.d m m')
        exact paste_squares h₁ h₂ h₃ }

private theorem acyclic_restrict (X : C) (S : Sheaf J V) (hS : Injective S) :
    (Γ X).rightAcyclic ((ρ X).obj S) := by
  have := (ρ X).injective_obj_of_injective hS
  exact Functor.rightAcyclic_of_injective _ _

private def sectionsSquare (X : C) :
    ((evaluation _ V).obj (op X)).mapCochainComplexPlus.obj
        ((diagramSections ι R).mapCochainComplexPlus.obj I) ⟶
      (Γ X).mapCochainComplexPlus.obj ((ρ X).mapCochainComplexPlus.obj I) :=
  squareMap (diagramSections ι R) (Γ X) (ρ X) ((evaluation _ V).obj (op X))
    (sectionsAtIso (ι.obj X) R) I

/-- Paper: Complete §II.3.1.3, p. 176. Restricted to the small étale site of `X`, the class of a
cocycle of sections over `X` is the class of its restriction. -/
private theorem classMap_restrict (X : C) (d : ℕ) :
    (classMap (diagramSections ι R) I d).app (op X) ≫
      (hypercohomologyAt ι R X d (exactPlusIso (ρ X) I)).hom =
    (((((diagramSections ι R).mapCochainComplexPlus.obj I).obj.sc (d : ℤ)).mapHomologyIso
        ((evaluation _ V).obj (op X))).inv ≫
      HomologicalComplex.homologyMap (sectionsSquare ι R I X).hom (d : ℤ)) ≫
        classMap (Γ X) ((ρ X).mapCochainComplexPlus.obj I) d := by
  have h := classMap_square (diagramSections ι R) (Γ X) (ρ X) ((evaluation _ V).obj (op X))
    (sectionsAtIso (ι.obj X) R) (acyclic_restrict ι R X) I d
  refine Eq.trans ?_ (h.trans (Category.assoc _ _ _).symm)
  refine congrArg (fun z => (classMap (diagramSections ι R) I d).app (op X) ≫ z) ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun z => _ ≫ z) ((Plus.homologyFunctor V d).map_comp _ _).symm

private theorem sectionsSquare_homology {X Y : C} (f : Y ⟶ X) (d : ℤ) :
    ((((diagramSections ι R).mapCochainComplexPlus.obj I).obj.sc d).mapHomologyIso
        ((evaluation _ V).obj (op X))).inv ≫
      HomologicalComplex.homologyMap (sectionsSquare ι R I X).hom d ≫
        HomologicalComplex.homologyMap (globalPull ι R I f).hom d =
    (((diagramSections ι R).mapCochainComplexPlus.obj I).obj.homology d).map f.op ≫
      ((((diagramSections ι R).mapCochainComplexPlus.obj I).obj.sc d).mapHomologyIso
        ((evaluation _ V).obj (op Y))).inv ≫
      HomologicalComplex.homologyMap (sectionsSquare ι R I Y).hom d := by
  let S := ((diagramSections ι R).mapCochainComplexPlus.obj I).obj
  let t := (NatTrans.mapHomologicalComplex ((evaluation _ V).map f.op) (.up ℤ)).app S
  have h₁ : (sectionsSquare ι R I X).hom ≫ (globalPull ι R I f).hom =
      t ≫ (sectionsSquare ι R I Y).hom := by
    apply HomologicalComplex.hom_ext
    intro m
    exact Iso.hom_inv_id_app_assoc (sectionsAtIso (ι.obj X) R) (I.obj.X m) _
  have h₂ : HomologicalComplex.homologyMap t d ≫
      ((S.sc d).mapHomologyIso ((evaluation _ V).obj (op Y))).hom =
      ((S.sc d).mapHomologyIso ((evaluation _ V).obj (op X))).hom ≫ (S.homology d).map f.op := by
    have h : ShortComplex.homologyMap ((S.sc d).mapNatTrans ((evaluation _ V).map f.op)) ≫
        ((S.sc d).mapHomologyIso ((evaluation _ V).obj (op Y))).hom =
        ((S.sc d).mapHomologyIso ((evaluation _ V).obj (op X))).hom ≫
          ((evaluation _ V).map f.op).app (S.sc d).homology := by
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    exact h
  have h₃ := (HomologicalComplex.homologyMap_comp _ _ d).symm.trans
    ((congrArg (fun z => HomologicalComplex.homologyMap z d) h₁).trans
      (HomologicalComplex.homologyMap_comp _ _ d))
  rw [Iso.inv_comp_eq]
  refine h₃.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun z => z ≫ _) h₂)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun z => HomologicalComplex.homologyMap t d ≫ z)
    (Iso.hom_inv_id_assoc _ _).symm

section Square

variable {I} {K : CochainComplex.Plus (Sheaf (smoothTopology k) (ModuleCat.{0} R))} (w : K ⟶ I)

/-- Paper: Complete §II.3.1.3, p. 176. The restriction to the small étale site of `X` of a resolution
on all smooth schemes. -/
@[expose] def restrictResolution (X : C) {L : CochainComplex.Plus (Sheaf (j X) V)}
    (g : (ρ X).mapCochainComplexPlus.obj K ≅ L) : L ⟶ (ρ X).mapCochainComplexPlus.obj I :=
  g.inv ≫ (ρ X).mapCochainComplexPlus.map w

/-- Paper: Complete §II.3.1.3, p. 176. The restriction of a resolution is a resolution. -/
theorem restrictResolution_quasiIso (hw : QuasiIso w.hom) (X : C)
    {L : CochainComplex.Plus (Sheaf (j X) V)}
    (g : (ρ X).mapCochainComplexPlus.obj K ≅ L) :
    QuasiIso (restrictResolution ι R w X g).hom := by
  have h₁ : QuasiIso (((ρ X).mapHomologicalComplex (.up ℤ)).map w.hom) := inferInstance
  have h₂ : IsIso g.inv.hom := ((CochainComplex.Plus.ι _).mapIso g).isIso_inv
  exact quasiIso_comp g.inv.hom (((ρ X).mapHomologicalComplex (.up ℤ)).map w.hom)

/-- Paper: Complete §II.3.1.3, p. 176. The restriction of an injective resolution has injective
terms. -/
theorem restrictResolution_injective (hI : ∀ m, Injective (I.obj.X m)) (X : C) (m : ℤ) :
    Injective (((ρ X).mapCochainComplexPlus.obj I).obj.X m) := by
  have := hI m
  exact (ρ X).injective_obj_of_injective this

private theorem hypercohomologyAt_resolution (X : C) {L : CochainComplex.Plus (Sheaf (j X) V)}
    (g : (ρ X).mapCochainComplexPlus.obj K ≅ L) (d : ℕ) :
    (hypercohomologyAt ι R X d (exactPlusIso (ρ X) K ≪≫ Plus.Q.mapIso g)).hom ≫
      (Plus.homologyFunctor V d).map ((Γ X).rightDerivedFunctorPlus.map
        (Plus.Q.map (restrictResolution ι R w X g))) =
    ((hypercohomology ι R d).map (Plus.Q.map w)).app (op X) ≫
      (hypercohomologyAt ι R X d (exactPlusIso (ρ X) I)).hom := by
  let H := derivedGlobalSections R (j X) ⋙ Plus.homologyFunctor V (d : ℤ)
  let α := hypercohomologyIso ι R X d
  have h : (exactPlusIso (ρ X) K ≪≫ Plus.Q.mapIso g).hom ≫
      Plus.Q.map (restrictResolution ι R w X g) =
      (ρ X).mapDerivedCategoryPlus.map (Plus.Q.map w) ≫ (exactPlusIso (ρ X) I).hom := by
    rw [exactPlusIso_naturality, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
      ← Plus.Q.map_comp, restrictResolution, g.hom_inv_id_assoc]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z => α.hom.app (Plus.Q.obj K) ≫ z)
    ((H.map_comp _ _).symm.trans ((congrArg H.map h).trans (H.map_comp _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (fun z => z ≫ H.map (exactPlusIso (ρ X) I).hom)
    (α.hom.naturality (Plus.Q.map w)).symm).trans (Category.assoc _ _ _)

private theorem classMap_app_isIso (hI : ∀ m, Injective (I.obj.X m)) (X : C) (d : ℕ) :
    IsIso ((classMap (diagramSections ι R) I d).app (op X)) := by
  have hc := classMap_isIso (diagramSections ι R) I hI d
  exact NatIso.isIso_app_of_isIso (classMap (diagramSections ι R) I d) (op X)

private theorem resolutionClass_eq (hw : QuasiIso w.hom) (hI : ∀ m, Injective (I.obj.X m))
    (X : C) {L : CochainComplex.Plus (Sheaf (j X) V)}
    (g : (ρ X).mapCochainComplexPlus.obj K ≅ L) (d : ℕ) :
    (hypercohomologyAt ι R X d (exactPlusIso (ρ X) K ≪≫ Plus.Q.mapIso g)).hom ≫
      (resolutionClass (Γ X) (restrictResolution ι R w X g) (restrictResolution_quasiIso ι R w hw X g)
        (restrictResolution_injective ι R hI X) d).hom =
    ((hypercohomology ι R d).map (Plus.Q.map w)).app (op X) ≫
      @inv _ _ _ _ ((classMap (diagramSections ι R) I d).app (op X))
        (classMap_app_isIso ι R hI X d) ≫
      (((((diagramSections ι R).mapCochainComplexPlus.obj I).obj.sc (d : ℤ)).mapHomologyIso
        ((evaluation _ V).obj (op X))).inv ≫
      HomologicalComplex.homologyMap (sectionsSquare ι R I X).hom (d : ℤ)) := by
  have hc := classMap_app_isIso ι R hI X d
  have hX := classMap_isIso (Γ X) ((ρ X).mapCochainComplexPlus.obj I)
    (restrictResolution_injective ι R hI X) d
  exact resolution_chase (iq := hc) (resolutionClass_classMap (Γ X) (restrictResolution ι R w X g)
    (restrictResolution_quasiIso ι R w hw X g) (restrictResolution_injective ι R hI X) d)
    (hypercohomologyAt_resolution ι R w X g d) (classMap_restrict ι R I X d)

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of hypercohomology along `f : Y ⟶ X` is the pullback of
global sections of restricted injective resolutions. -/
theorem hypercohomology_globalPull (hw : QuasiIso w.hom) (hI : ∀ m, Injective (I.obj.X m))
    {X Y : C} (f : Y ⟶ X)
    {L : CochainComplex.Plus (Sheaf (j X) V)} (g : (ρ X).mapCochainComplexPlus.obj K ≅ L)
    {L' : CochainComplex.Plus (Sheaf (j Y) V)} (g' : (ρ Y).mapCochainComplexPlus.obj K ≅ L')
    (d : ℕ) :
    ((hypercohomologyAt ι R X d (exactPlusIso (ρ X) K ≪≫ Plus.Q.mapIso g)).hom ≫
      (resolutionClass (Γ X) (restrictResolution ι R w X g) (restrictResolution_quasiIso ι R w hw X g)
        (restrictResolution_injective ι R hI X) d).hom) ≫
      HomologicalComplex.homologyMap (globalPull ι R I f).hom (d : ℤ) =
    ((hypercohomology ι R d).obj (Plus.Q.obj K)).map f.op ≫
      (hypercohomologyAt ι R Y d (exactPlusIso (ρ Y) K ≪≫ Plus.Q.mapIso g')).hom ≫
        (resolutionClass (Γ Y) (restrictResolution ι R w Y g')
          (restrictResolution_quasiIso ι R w hw Y g') (restrictResolution_injective ι R hI Y) d).hom := by
  have hX := classMap_app_isIso ι R hI X d
  have hY := classMap_app_isIso ι R hI Y d
  rw [resolutionClass_eq ι R w hw hI, resolutionClass_eq ι R w hw hI]
  exact paste_iso (icX := hX) (icY := hY)
    (((hypercohomology ι R d).map (Plus.Q.map w)).naturality f.op)
    ((classMap (diagramSections ι R) I d).naturality f.op)
    ((Category.assoc _ _ _).trans (sectionsSquare_homology ι R I f d))

end Square

end Resolution

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
