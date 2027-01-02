module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFlatAlgebra_Restriction
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Strings
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Evaluation on a diagram of pointed tests

Paper: Complete Theorem II.3.8.2.1, p. 208. Keep the replacement in the
universe of the site. A transformation of test diagrams changes both the
string and the coefficient at its last vertex.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra

open CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard instCocontinuous_of_bs_3_12

universe u

section Strings

variable {R : Type u} [CommRing R] {I J : Type (u+1)} [SmallCategory I] [SmallCategory J]
  (E : J ⥤ CommAlgCat.{u} R) (v : I ⥤ J)

/-- Restrict to strings in the raised index category. -/
@[expose] def restrictStrings : replacement E ⟶ replacement (v ⋙ E) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ v)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Apply the maps of coefficients at the last vertices. -/
@[expose] def coefficients {D F : I ⥤ CommAlgCat.{u} R} (t : D ⟶ F) :
    replacement D ⟶ replacement F where
  app a := CommAlgCat.ofHom (AlgHom.pi fun s =>
    (t.app (s.obj (Fin.last a.len))).hom.comp (Pi.evalAlgHom R _ s))
  naturality _ _ θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    exact ConcreteCategory.congr_hom (t.naturality (s.map (homOfLE
      (Fin.le_last (θ.toOrderHom (Fin.last _)))))) (x (θ.toOrderHom.toFunctor ⋙ s))

end Strings

section Lift

open AlgebraicTopology Masullo.ADIV.StringCobar Masullo.ADIV.FibreEval

-- Roos cochains use the same universe for the index, modules and scalars.
-- Lift the rings, then lower scalars and remove the lift at the last vertex.
variable {R : Type u} [CommRing R] {I J : Type (u+1)} [SmallCategory I] [SmallCategory J]
  (E : J ⥤ CommAlgCat.{u} R)

private def lifted : J ⥤ ModuleCat.{u+1} (ULift.{u+1} R) :=
  E ⋙ forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙
    forget₂ _ (ModuleCat.{u} R) ⋙ ModuleCat.uliftFunctor.{u+1,u} R ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := R)).toRingHom

local notation "alt" => alternatingCofaceMapComplex (ModuleCat R)

private def liftCochains : replacement E ⋙ modules R ≅ Masullo.Roos.cosimp (lifted E) ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := R)).symm.toRingHom :=
  let A := replacement E ⋙ modules R
  let B := Masullo.Roos.cosimp (lifted E) ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := R)).symm.toRingHom
  NatIso.ofComponents (fun a =>
    { hom := @ModuleCat.ofHom R _ (A.obj a) (B.obj a)
        (A.obj a).isAddCommGroup (A.obj a).isModule (B.obj a).isAddCommGroup (B.obj a).isModule
        { toFun := fun x s => ULift.up (x s)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      inv := @ModuleCat.ofHom R _ (B.obj a) (A.obj a)
        (B.obj a).isAddCommGroup (B.obj a).isModule (A.obj a).isAddCommGroup (A.obj a).isModule
        { toFun := fun x s => (x s).down
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) })
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private def liftComplex :
    (alt).obj (replacement E ⋙ modules R) ≅
      ((ModuleCat.restrictScalars.{u+1}
        (ULift.ringEquiv.{u,u+1} (R := R)).symm.toRingHom).mapHomologicalComplex (.up ℕ)).obj
          (Masullo.Roos.complexFunctor.obj (lifted E)) :=
  (alt).mapIso (liftCochains E) ≪≫
    cofaceIso (ModuleCat.restrictScalars.{u+1}
      (ULift.ringEquiv.{u,u+1} (R := R)).symm.toRingHom) (Masullo.Roos.cosimp (lifted E))

/-- Transport the string homotopy for a natural transformation through
the comparison with the lifted Roos complexes. -/
theorem restrictStrings_total {v w : I ⥤ J} (η : v ⟶ w) :
    (total R).map (restrictStrings E v ≫ coefficients (Functor.whiskerRight η E)) =
      (total R).map (restrictStrings E w) := by
  let L := ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := R)).symm.toRingHom
  obtain ⟨h⟩ := pullComplex_homotopy (lifted E) η
  let H := ((L.mapHomotopy h).compLeft (liftComplex E).hom).compRight (liftComplex (w ⋙ E)).inv
  refine DerivedCategory.Q_map_eq_of_homotopy _ (Homotopy.extend
    (Homotopy.trans (Homotopy.ofEq ?_) (H.trans (Homotopy.ofEq ?_))) ComplexShape.embeddingUpNat)
  all_goals
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

end Lift

section Evaluation

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} {Y : PadicFormalTarget P}
  {I : Type u} [SmallCategory I] (V : I ⥤ (Site P Y)ᵒᵖ)

/-- Lower an index raised to the site universe. -/
@[expose] def indexDown (J : Type u) [SmallCategory J] : AsSmall.{u+1} J ⥤ J := AsSmall.down

local notation "d" => indexDown I
local notation "A" => P.obj.carrier
local notation "E" => deltaRings P Y

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluate the flat site algebra
on all strings in a diagram of points. -/
@[expose] def evaluateTests : replacement E ⟶ replacement (d ⋙ V ⋙ E) :=
  restrictStrings E (d ⋙ V)

theorem evaluateTests_apply (a : SimplexCategory) (x : (replacement E).obj a)
    (s : Fin (a.len + 1) ⥤ AsSmall.{u+1} I) :
    ((evaluateTests V).app a).hom x s = x (s ⋙ d ⋙ V) := rfl

/-- Evaluation out of the prismatic sections. -/
@[expose] def evaluateDelta :
    RGammaDelta P Y ⟶ (total A).obj (replacement (d ⋙ V ⋙ E)) :=
  (toDelta P Y).inv ≫ (total A).map (evaluateTests V)

theorem toDelta_evaluateDelta :
    (toDelta P Y).hom ≫ evaluateDelta V = (total A).map (evaluateTests V) :=
  Iso.hom_inv_id_assoc _ _

variable (a : P ⟶ Q) (X : PadicFormalTarget P) {Z : PadicFormalTarget Q}
  (e : bc a X ≅ Z) (D : I ⥤ (Site Q (bc a X))ᵒᵖ)

local notation "W" => d ⋙ D ⋙ changeTestsSite a X
local notation "ρ" => a.hom.toRingHom

/-- Regard the values of the changed tests as algebras over the original
prism. Their structure maps are composites with the base prism map. -/
@[expose] def changeValues :
    replacement (W ⋙ deltaRings P X) ⟶
      replacement (d ⋙ D ⋙ (siteMap e.hom).op ⋙ deltaRings Q Z) ⋙ restrictAlgebras ρ where
  app b := ConcreteCategory.ofHom (C := CommAlgCat A)
    { toFun := fun x s => x s
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => funext fun s => Prism.Hom.comp_apply
        ((toUnder Q (bc a X)).obj (D.obj ((d).obj (s.obj (Fin.last b.len))))).hom.hom a.hom r }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The inverse twist cancels the twist on the points. This equality uses
only the isomorphism of targets, before any homotopy of testing functors. -/
theorem changePull_evaluate :
    changePull a X e.inv ≫
        Functor.whiskerRight (evaluateTests (D ⋙ (siteMap e.hom).op)) (restrictAlgebras ρ) =
      restrictStrings (deltaRings P X) W ≫ changeValues a X e D := by
  apply NatTrans.ext; funext b
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
  have h : (siteMap e.hom).op ⋙ (siteMap e.inv).op = 𝟭 _ :=
    congrArg Functor.op (by rw [← siteMap_comp, e.hom_inv_id, siteMap_id] :
      siteMap e.hom ⋙ siteMap e.inv = 𝟭 _)
  have hx : ∀ t r : Fin (b.len+1) ⥤ (Site P X)ᵒᵖ, t = r → HEq (x t) (x r) := by
    rintro t _ rfl
    rfl
  let t := s ⋙ d ⋙ D
  have he := congrArg (fun F => (t ⋙ F) ⋙ changeTestsSite a X) h
  have hv := hx _ _ he
  exact eq_of_heq hv

end Evaluation

end Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra
