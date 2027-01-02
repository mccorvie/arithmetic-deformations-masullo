module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Descent

/-!
# A single comparison on all complexes

Paper: Complete II.3.8.2.1, p. 208. Work first in the homotopy category
of the functor quasicategory. On the source use the chosen K-flat
replacement, and on the target use the counit on the extended resolution.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "ι" T:max => ObjectProperty.ι (flatCochains T)
local notation "V" T:max => oneToDerived (CommRingCat.of T)
local notation "U" T:max => TotalLoc.underlying T
local notation "s" T:max => onSingleton T
local notation "Q" T:max => toSingleton T
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)
local notation "m" => AlgebraScalar.modules φ
local notation "FR" => flatReplacement R
local notation "FS" => (FR) ⋙ flat φ

/-- The comparison on the chosen replacement of the source. -/
@[expose] def liftSource :
    Edge pt(Q R ≫ m) pt(nerveMap (FS) ≫ s S) :=
  ((singleton_exists φ).choose.map ((pre (nerveMap (FR))).app _)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _)

theorem liftSource_equiv : (liftSource φ).IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).mpr ((singleton_exists φ).choose_spec.1.map _)

/-- The counit at the extended K-flat resolution. -/
@[expose] def liftTarget :
    Edge pt(nerveMap ((FS) ⋙ ι S) ≫ Q S) pt(nerveMap (FS) ≫ s S) :=
  mapTransformation (s S) (Functor.whiskerLeft (FS) (flatCounit (CommRingCat.of S)))

theorem liftTarget_equiv : (liftTarget φ).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton S
  refine mapTransformation_equivalence _ _ fun X => ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
    (isEquivalence_flatCounit (CommRingCat.of S) ((FS).obj X))
  rfl

/-- The two legs use the same extended K-flat complex. -/
@[expose] def resolved :
    H(Q R ≫ m) ≅ H(nerveMap ((FS) ⋙ ι S) ≫ Q S) :=
  @asIso _ _ _ _ (homMk (liftSource φ)) (liftSource_equiv φ).isIso_homotopyCategoryHomMk ≪≫
    (@asIso _ _ _ _ (homMk (liftTarget φ)) (liftTarget_equiv φ).isIso_homotopyCategoryHomMk).symm

/-- Read this same coherent comparison in the derived category. -/
@[expose] def resolvedIso :
    diagram (Q R) ⋙ mapHomotopyCategory (m) ⋙ V S ≅ ((FS) ⋙ ι S) ⋙ DerivedCategory.Q :=
  have := TotalLoc.quasicategory_singleton S
  let i := @asIso _ _ _ _ (diagramMap (liftSource φ)) (isIso_diagramMap _ (liftSource_equiv φ))
  let j := @asIso _ _ _ _ (diagramMap (liftTarget φ)) (isIso_diagramMap _ (liftTarget_equiv φ))
  Functor.isoWhiskerRight (i ≪≫ j.symm ≪≫ eqToIso (diagram_pre _ _)) (V S) ≪≫
    Functor.isoWhiskerLeft ((FS) ⋙ ι S) (CAlgEndpoint.singletonIso S (TotalLoc.endpoint S).2)

/-- The coherent arrow into the ordinary tensor of arbitrary complexes. -/
@[expose] def onComplexes : H(Q R ≫ m) ⟶ H(nerveMap (E) ≫ Q S) :=
  (resolved φ).hom ≫ M (Q S) (Functor.whiskerRight (flatAugmentation R) (E))

/-- The derived isomorphism from the functorial replacement to the input. -/
@[expose] def replaceIso (T : Type) [CommRing T] :
    (flatReplacement T ⋙ ι T) ⋙ DerivedCategory.Q ≅ DerivedCategory.Q :=
  let a := Functor.whiskerRight (flatAugmentation T) DerivedCategory.Q
  have (X : Ch T) : IsIso (a.app X) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (flatAugmentation_quasiIso T X)
  @asIso _ _ _ _ a (NatIso.isIso_of_isIso_app a)

end Masullo.Complete.EInfinity.CoherentNormalization
