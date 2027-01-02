module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFamilies
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalSections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFibration
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCone

/-!
# Restricting the generic cochain comparison

Complete II.3.8.4.1, p. 211. In degree zero the inverse of the collected
single complex is the inverse extension isomorphism on every test. The
comparison uses all locally constant functions, including on disconnected
or empty spectra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.ADIV.Interpolation.NearbyCycles.Descent
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough pushAdditive

universe u

local notation "Z" => ComplexShape.up ℤ

open GenericZero LiftConstants

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R) {e : P.obj.carrier}

local notation "U" => Functor.op (pullPerfect g)
local notation:max "J" A:arg => LiftConstants.testTopology p A
local notation:max "Δ" A:arg => ResidueFibre.sheafSequence p A e

local notation:max "seq" T:arg => integralSequence p T e
local notation "E" => ComplexShape.embeddingUpNat
local notation "pre" => Functor.obj (Functor.whiskeringLeft _ _ AddCommGrpCat) (Functor.op U)

section Lift

private theorem test_eq (he : P.obj.prism.ideal = Ideal.span {e})
    (X : (Reflection.tests p S).FullSubcategory) :
    Sharp.test he ((pullPerfect g).obj X) = Sharp.test he X := by
  rw [Sharp.test_def, Sharp.test_def]
  rfl

/-- Changing the marking preserves the actual lift of every locally constant function. -/
theorem lift_eq (he : P.obj.prism.ideal = Ideal.span {e})
    (X : (Reflection.tests p S).FullSubcategory) :
    (genericLift he).app ((pullPerfect g).obj X) = (genericLift he).app X := by
  rw [genericLift_app, genericLift_app, Sharp.integralZero_inv_app, Sharp.integralZero_inv_app]
  have h : (Sharp.onTests he (ULift.{u+1} (ZMod 0))).hom.app ((pullPerfect g).obj X) =
      (Sharp.onTests he (ULift.{u+1} (ZMod 0))).hom.app X := by
    have h₀ : Sharp.atTest he (ULift.{u+1} (ZMod 0)) ((pullPerfect g).obj X) =
        Sharp.atTest he (ULift.{u+1} (ZMod 0)) X :=
      congrArg (fun m => PrismTilt.constantsEquiv
        (PrismTilt.clopensOfMultiplicativeEquiv (Sharp.Model.idem m) (Sharp.Model.generic m)
          (Sharp.Model.idem_apply m))
        (ULift.{u+1} (ZMod 0))) (test_eq g he X)
    exact congrArg (fun i => AddCommGrpCat.ofHom i.toAddEquiv.toAddMonoidHom) h₀
  rw [h]
  rfl

variable (R) in
/-- The degree-zero comparison before sheafification. -/
@[expose] def liftTerm (he : P.obj.prism.ideal = Ideal.span {e}) :
    (seq R).X₁ ⟶ (presheaves p R).X 0 :=
  (singleObjXSelf Z 0 (seq R).X₁).inv ≫ (collectSingle (seq R).X₁).inv.f 0 ≫
    (collectMap (Functor.whiskerLeft (unopUnop _) (genericLift (p := p) (R := R) he))).f 0

private theorem liftTerm_app (he : P.obj.prism.ideal = Ideal.span {e})
    (X : (Reflection.tests p R).FullSubcategory) :
    (liftTerm R he).app (op (op X)) =
      (((single₀ _).obj ((seq R).X₁.obj (op (op X)))).extendXIso E
        (i := 0) (i' := 0) rfl).inv ≫ (extendMap ((genericLift he).app X) E).f 0 := by
  erw [Iso.eq_inv_comp, ← collectSingle_zero (seq R).X₁ (op (op X))]
  let i := Hom.isoApp (collectSingle (seq R).X₁) 0 ≪≫ singleObjXSelf Z 0 (seq R).X₁
  let t := (collectMap (Functor.whiskerLeft (unopUnop _) (genericLift (p := p) (R := R) he))).f 0
  exact NatTrans.congr_app (show i.hom ≫ (i.inv ≫ t) = t from i.hom_inv_id_assoc t) (op (op X))

theorem liftTerm_change (he : P.obj.prism.ideal = Ideal.span {e}) :
    (pre).map (liftTerm R he) = liftTerm S he := by
  apply NatTrans.ext
  funext X
  refine (liftTerm_app (R := R) he ((pullPerfect g).obj X.unop.unop)).trans ?_
  rw [lift_eq g he]
  exact (liftTerm_app he X.unop.unop).symm

theorem comparison_zero (he : P.obj.prism.ideal = Ideal.span {e}) :
    (GenericZero.comparison (p := p) (R := R) he).hom.f 0 =
      (singleObjXSelf Z 0 (Δ R).X₁).hom ≫ (presheafToSheaf (J R) AddCommGrpCat.{u+1}).map (liftTerm R he) := by
  let f := (collectMap (Functor.whiskerLeft (unopUnop _) (genericLift (p := p) (R := R) he)))
  change ((sourceIso p R e).inv ≫ ((presheafToSheaf (J R) AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map f).f 0 = _
  apply (cancel_epi ((sourceIso p R e).hom.f 0)).mp
  erw [← comp_f, Iso.hom_inv_id_assoc, sourceIso_hom, comp_f,
    singleMapHomologicalComplex_hom_app_self, assoc, assoc, Iso.inv_hom_id_assoc,
    liftTerm, ← Functor.map_comp, Iso.hom_inv_id_assoc,
    Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f, ← Functor.map_comp]
  let c := Hom.isoApp (collectSingle (seq R).X₁) 0
  exact congrArg (presheafToSheaf (J R) AddCommGrpCat.{u+1}).map (c.hom_inv_id_assoc (f.f 0)).symm

end Lift

variable [(pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]
    [(pullPerfect g).op.IsCocontinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]

/-- Sheafify the literal identification of the two generic diagrams degree by degree. -/
@[expose] def genericMap : (reindex g).obj (model p R) ⟶ model p S :=
  ObjectProperty.homMk
    { f := fun i => (sheafifyIso.{u+1} U (J S) (J R)).hom.app ((presheaves p R).X i)
      comm' := fun i j _ => ((sheafifyIso.{u+1} U (J S) (J R)).hom.naturality
        ((presheaves p R).d i j)).symm }

theorem genericMap_under (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (i : ℤ) :
    ((genericMap g).hom.f i).hom = (formalGenericModelIso hp g).inv.f i := by
  let T := (presheaves p R).X i
  let c := (sheafToPresheaf (J S) AddCommGrpCat.{u+1}).mapIso ((sheafifyIso.{u+1} U (J S) (J R)).app T).symm
  have h : c.hom = (formalGenericModelIso hp g).hom.f i :=
    (formalGenericModelIso_apply hp g i c.hom).mpr (sheafifyIso_inv_unit.{u+1} U (J S) (J R) T)
  exact congrArg Iso.inv (Iso.ext h : c = Hom.isoApp (formalGenericModelIso hp g) i)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
