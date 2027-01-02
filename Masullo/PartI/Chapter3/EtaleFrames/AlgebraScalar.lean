module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Flat
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import StacksFrontier.Homology.HomComplex.RHom.ChangeOfRingsTransposeLocalization

/-!
# Derived scalar extension and its underlying map

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.

* `extend φ` acts on commutative algebras and `modules φ` on their underlying
  complexes, with `extend_underlying` a strict equality.
* `underlyingIso φ` reads the latter in the ordinary derived category.
* `unit φ` is the extension map after restriction of scalars.
  Its computation on a complex is given by the chain adjunction.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory TauCeti SSet SSet.HomotopyCategory DerivedCategory
open CochainComplex.DerivedExtensionScalars
open CAlgEndpoint AlgebraTotalization DiscreteResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard modAdditive

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "D" T:max => DerivedCategory (ModuleCat T : Type 1)
local notation "W" => HomologicalComplex.quasiIso (ModuleCat R : Type 1) (ComplexShape.up ℤ)
local notation "U" T:max => algebraToDerived (CommRingCat.of T)
local notation "V" T:max => oneToDerived (CommRingCat.of T)
/-- The Stacks model in the module universe of the operator construction. -/
@[expose] def derived : TotalDerivedExtensionScalars.{0,0,0} φ :=
  totalDerivedExtensionScalars.{0,0,0} φ

local notation "L" => derived φ
local notation "Res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars φ)
local notation "P" => diagram (toSingleton R)
local notation "H" => mapHomotopyCategory (modules φ)
local notation "A" => mapHomotopyCategory (extend φ)


/-- Read the coherent operator comparison on K-flat inputs. -/
@[expose] def flatDiagram :
    diagram (onSingleton R) ⋙ H ≅ flat φ ⋙ diagram (onSingleton S) :=
  (eqToIso (diagram_post _ _)).symm ≪≫
    diagramIso (CoherentNormalization.singleton_exists φ).choose
      (CoherentNormalization.singleton_exists φ).choose_spec.1 ≪≫
    eqToIso (diagram_pre _ _)

/-- The map from the derived tensor to the literal tensor complex of a
K-flat input is the comparison of the total left derived functor. -/
@[expose] def flatTensor :
    (flatCochains R).ι ⋙ Q ⋙ (L).functor ≅ flat φ ⋙ (flatCochains S).ι ⋙ Q := by
  let a := Functor.whiskerLeft (flatCochains R).ι (L).comparison
  have (X : Flat R) : IsIso (a.app X) := (L).comparison_isIso_of_kFlat X.obj X.property
  exact @asIso _ _ _ _ a (NatIso.isIso_of_isIso_app a)

theorem flatTensor_hom (X : Flat R) :
    (flatTensor φ).hom.app X = (L).comparison.app X.obj := rfl

/-- Compatibility on K-flats before extending the comparison by localization. -/
@[expose] def flatIso :
    diagram (onSingleton R) ⋙ V R ⋙ (L).functor ≅ diagram (onSingleton R) ⋙ H ⋙ V S :=
  Functor.isoWhiskerRight (onSingletonIso (CommRingCat.of R) (TotalLoc.endpoint R).2)
      (L).functor ≪≫ flatTensor φ ≪≫
    Functor.isoWhiskerLeft (flat φ)
      (onSingletonIso (CommRingCat.of S) (TotalLoc.endpoint S).2).symm ≪≫
    Functor.isoWhiskerRight (flatDiagram φ).symm (V S)

/-- The entire natural comparison evaluated using the specified flat replacement. -/
@[expose] def complexIso :
    P ⋙ V R ⋙ (L).functor ≅ P ⋙ H ⋙ V S :=
  Functor.isoWhiskerRight (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2) (L).functor ≪≫
    Functor.isoWhiskerRight (CoherentNormalization.replaceIso R).symm (L).functor ≪≫
      Functor.isoWhiskerLeft (flatReplacement R) (flatTensor φ) ≪≫
        (CoherentNormalization.resolvedIso φ).symm

/-- The singleton functor is the total left derived extension on unbounded modules. -/
@[expose] def moduleIso : V R ⋙ (L).functor ≅ H ⋙ V S :=
  letI := singleton_localization R (TotalLoc.endpoint R).2
  (Localization.fullyFaithfulWhiskeringLeft P W (D S)).preimageIso
    (X := V R ⋙ (L).functor) (Y := H ⋙ V S) (complexIso φ)

theorem moduleIso_on_complex (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    (moduleIso φ).hom.app ((P).obj K) = (complexIso φ).hom.app K := by
  have := singleton_localization R (TotalLoc.endpoint R).2
  exact NatTrans.congr_app ((Localization.fullyFaithfulWhiskeringLeft P W (D S)).map_preimage
    (X := V R ⋙ (L).functor) (Y := H ⋙ V S) (complexIso φ).hom) K

theorem forget_square :
    mapHomotopyCategory (TotalLoc.underlying R) ⋙ H =
      A ⋙ mapHomotopyCategory (TotalLoc.underlying S) := by
  have := (TotalLoc.derivedAlgebras R).property
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · cases x with | mk x =>
    exact congrArg (fun g => HomotopyCategory.mk (g.app (.op ⦋0⦌) x)) (extend_underlying φ).symm
  · cases x with | mk x =>
    cases y with | mk y =>
    obtain ⟨e, rfl⟩ := homMk_surjective (x := x) (y := y) f
    have h := SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((e.map (TotalLoc.underlying R)).map (modules φ)).toTruncated
      ((e.map (extend φ)).map (TotalLoc.underlying S)).toTruncated (by
        change (TotalLoc.underlying R ≫ modules φ).app _ e.edge =
          (extend φ ≫ TotalLoc.underlying S).app _ e.edge
        rw [extend_underlying])
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
    exact h

/-- Natural identification on the homotopy category of coherent algebras. -/
@[expose] def underlyingIso : U R ⋙ (L).functor ≅ A ⋙ U S :=
  Functor.isoWhiskerLeft (mapHomotopyCategory (TotalLoc.underlying R)) (moduleIso φ) ≪≫
    Functor.isoWhiskerRight (eqToIso (forget_square φ)) (V S)

/-- The map into the underlying complex of the extended algebra, over the old base. -/
@[expose] def unit : U R ⟶ A ⋙ U S ⋙ Res :=
  Functor.whiskerLeft (U R) (L).adjunction.unit ≫ Functor.whiskerRight (underlyingIso φ).hom Res

theorem unit_adjoint (X : (TotalLoc.derivedAlgebras R).obj.HomotopyCategory) :
    (L).adjunction.homEquiv _ _ ((underlyingIso φ).hom.app X) = (unit φ).app X :=
  (L).adjunction.homEquiv_unit _ _ _

theorem comparison_adjoint (X : CochainComplex (ModuleCat.{0} R) ℤ)
    (Y : CochainComplex (ModuleCat.{0} S) ℤ)
    (g : ((ModuleCat.extendScalars.{0,0,0} φ).mapHomologicalComplex (.up ℤ)).obj X ⟶ Y) :
    (L).adjunction.homEquiv _ _ ((L).comparison.app X ≫ Q.map g) =
      Q.map (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} φ).mapHomologicalComplex (.up ℤ)).homEquiv
        _ _ g) ≫ (ModuleCat.restrictScalars.{0} φ).mapDerivedCategoryFactors.inv.app Y :=
  @derivedExtensionScalarsAdjunction_homEquiv_Q_map.{0,0,0}
    R S _ _ φ _ _ (L).functor (L).comparison (L).isLeftDerived X Y g

end Masullo.Complete.EInfinity.AlgebraScalar
