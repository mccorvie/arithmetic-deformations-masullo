module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeLift
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# Scalar extension in the two module universes

Paper: Complete II.3.8.2.1, p. 208. Compare the two left adjoints using
the canonical exchange for restriction. Whenever the larger tensor admits
a small presentation the mate is invertible. No choice of presentation
enters the definition of the map.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory TauCeti SSet SSet.HomotopyCategory
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.SmallModel
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.AlgebraScalar
open Masullo.Complete.EInfinity.AlgebraTotalization
open CochainComplex.DerivedExtensionScalars MarkedDescent.Fibre.Transpose
attribute [local instance] HasDerivedCategory.standard

section Mate

variable {C D E V : Type*} [Category* C] [Category* D] [Category* E] [Category* V]
  {L : C ⥤ D} {U : D ⥤ C} {F : E ⥤ V} {G : V ⥤ E}
  {P : C ⥤ E} {T : D ⥤ V} (a : L ⊣ U) (b : F ⊣ G) (e : U ⋙ P ≅ T ⋙ G)

private def mate (X : C) : F.obj (P.obj X) ⟶ T.obj (L.obj X) :=
  (b.homEquiv _ _).symm (P.map (a.unit.app X) ≫ e.hom.app _)

private theorem adjoint (X : C) {Y : D} (f : L.obj X ⟶ Y) :
    b.homEquiv _ _ (mate a b e X ≫ T.map f) =
      P.map (a.homEquiv _ _ f) ≫ e.hom.app Y := by
  rw [b.homEquiv_naturality_right, mate, Equiv.apply_symm_apply, a.homEquiv_unit, P.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (P.map (a.unit.app X) ≫ ·) (e.hom.naturality f).symm

private theorem mate_natural {X Y : C} (i : X ⟶ Y) :
    F.map (P.map i) ≫ mate a b e Y = mate a b e X ≫ T.map (L.map i) := by
  apply (b.homEquiv _ _).injective
  erw [adjoint, b.homEquiv_naturality_left, mate, Equiv.apply_symm_apply, a.homEquiv_unit,
    ← a.unit.naturality, Functor.id_map, P.map_comp, Category.assoc]
  rfl

private theorem mate_iso (p : P.FullyFaithful) (t : T.FullyFaithful) (X : C) {Y : D}
    (i : F.obj (P.obj X) ≅ T.obj Y) : IsIso (mate a b e X) := by
  let m := mate a b e X
  have bij (Z : D) : Function.Bijective (fun f : L.obj X ⟶ Z => m ≫ T.map f) := by
    let w := (a.homEquiv X Z).trans ((p.homEquiv).trans
      (((e.app Z).homToEquiv).trans (b.homEquiv (P.obj X) (T.obj Z)).symm))
    suffices h : (fun f : L.obj X ⟶ Z => m ≫ T.map f) = w from h ▸ w.bijective
    funext f
    exact (b.homEquiv _ _).eq_symm_apply.mpr (adjoint a b e X f)
  obtain ⟨f, hf⟩ := (bij Y).surjective i.hom
  change m ≫ T.map f = i.hom at hf
  refine ⟨T.map f ≫ i.inv, by rw [← Category.assoc, hf, i.hom_inv_id], ?_⟩
  let g := T.map f ≫ i.inv ≫ m
  have h : t.preimage g = 𝟙 _ := by
    apply (bij (L.obj X)).injective
    dsimp only
    rw [t.map_preimage, T.map_id, Category.comp_id]
    dsimp only [g]
    rw [← Category.assoc, hf, Iso.hom_inv_id_assoc]
  rw [Category.assoc]
  exact (t.map_preimage g).symm.trans ((congrArg T.map h).trans (T.map_id _))

end Mate

variable {R S : Type} [CommRing R] [CommRing S] (q : R →+* S)
local notation "L" => derived q
local notation "D" T:max => DerivedCategory (ModuleCat T : Type 1)
local notation "U" T:max => algebraToDerived (CommRingCat.of T)
local notation "E" => mapHomotopyCategory (extend q)

/-- Comparison with extension performed after increasing the universe. -/
def raised : raise R ⋙ (totalDerivedExtensionScalars.{0,0,1} q).functor ⟶ (L).functor ⋙ raise S where
  app := mate (L).adjunction (totalDerivedExtensionScalars.{0,0,1} q).adjunction (exchange q)
  naturality _ _ := mate_natural (L).adjunction (totalDerivedExtensionScalars.{0,0,1} q).adjunction (exchange q)

theorem raised_adjoint (X : D R) {Y : D S} (f : (L).functor.obj X ⟶ Y) :
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _ ((raised q).app X ≫ (raise S).map f) =
      (raise R).map ((L).adjunction.homEquiv _ _ f) ≫ (exchange q).hom.app Y :=
  adjoint (L).adjunction (totalDerivedExtensionScalars.{0,0,1} q).adjunction (exchange q) X f

theorem raised_app (X : D R) :
    (raised q).app X = ((totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _).symm
      ((raise R).map ((L).adjunction.unit.app X) ≫ (exchange q).hom.app _) := by rfl

theorem raised_isIso (X : D R) {Y : D S} (i : (totalDerivedExtensionScalars.{0,0,1} q).functor.obj ((raise R).obj X) ≅
    (raise S).obj Y) : IsIso ((raised q).app X) :=
  mate_iso (L).adjunction (totalDerivedExtensionScalars.{0,0,1} q).adjunction (exchange q) (raiseFullyFaithful R)
    (raiseFullyFaithful S) X i

/-- The canonical map from the raised derived tensor to the underlying
complex of the genuine extension of the algebra. -/
@[expose] def tensor :
    U R ⋙ raise R ⋙ (totalDerivedExtensionScalars.{0,0,1} q).functor ⟶ E ⋙ U S ⋙ raise S :=
  Functor.whiskerLeft (U R) (raised q) ≫ Functor.whiskerRight (underlyingIso q).hom (raise S)

theorem tensor_adjoint (X : (TotalLoc.derivedAlgebras R).obj.HomotopyCategory) :
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _ ((tensor q).app X) =
      (raise R).map ((AlgebraScalar.unit q).app X) ≫ (exchange q).hom.app _ := by
  rw [← unit_adjoint]
  exact raised_adjoint q _ ((underlyingIso q).hom.app X)

theorem tensor_isIso (X : (TotalLoc.derivedAlgebras R).obj.HomotopyCategory) {Y : D S}
    (i : (totalDerivedExtensionScalars.{0,0,1} q).functor.obj ((raise R).obj ((U R).obj X)) ≅ (raise S).obj Y) :
    IsIso ((tensor q).app X) := by
  have := raised_isIso q _ i
  change IsIso ((raised q).app ((U R).obj X) ≫ (raise S).map ((underlyingIso q).hom.app X))
  infer_instance

end Masullo.ADIV.PrimeComparison.CrystallineExtended
