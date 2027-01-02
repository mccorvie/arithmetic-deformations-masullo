module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_FirstArrow

/-!
# Restriction of completed diagrams of algebras

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Let `v : 𝒟 ⥤ 𝒞` be a functor, and let
`ρ : v ⋙ T ⟶ T'` be a map of diagrams of `A`-algebras. It extends to the completed diagrams over
the base `B` (`jointPull`), and hence to the cosimplicial replacements (`replacementPull`). The
completion maps and the comparison with string cochains commute with these maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory StringCobar CompletedSupplements PrimeComparison UncompletedSiteCompletion
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open Masullo.PartII.Chapter2 (algebraModule)

universe u

attribute [local instance] HasDerivedCategory.standard

section Replacement
variable {S : Type u} [CommRing S] {I I' : Type (u + 1)} [Category.{u} I] [Category.{u} I']
  {D : I ⥤ CommAlgCat.{u} S} {D' : I' ⥤ CommAlgCat.{u} S}

/-- Restriction of cosimplicial replacements: restrict the string, then apply the map of algebras
at its last vertex. -/
@[expose] def replacementPull (v : I' ⥤ I) (ρ : v ⋙ D ⟶ D') : replacement D ⟶ replacement D' where
  app a := CommAlgCat.ofHom (AlgHom.pi fun s =>
    (ρ.app (s.obj (Fin.last a.len))).hom.comp (Pi.evalAlgHom S _ (s ⋙ v)))
  naturality a a' θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    exact ConcreteCategory.congr_hom (ρ.naturality (s.map (homOfLE
      (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))) (x ((θ.toOrderHom.toFunctor ⋙ s) ⋙ v))

theorem replacementPull_apply (v : I' ⥤ I) (ρ : v ⋙ D ⟶ D') (a : SimplexCategory)
    (x : (replacement D).obj a) (s : Fin (a.len + 1) ⥤ I') :
    ((replacementPull v ρ).app a).hom x s =
      (ρ.app (s.obj (Fin.last a.len))).hom (x (s ⋙ v)) := by rfl

end Replacement

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {C E : Type (u + 1)}
  [Category.{u} C] [Category.{u} E] (v : E ⥤ C) {T : C ⥤ CommAlgCat.{u} A}
  {T' : E ⥤ CommAlgCat.{u} A} (ρ : v ⋙ T ⟶ T') (N : AllOrders.Normalized G) (p : Nat.Primes)
  (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A
local notation "φ" => algebraMap A Â
local notation "ψ" => toCompletedBase J.prism p
local notation "W" => projectionLift A
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "St" => stringTotal A

/-- The completed map of rings at an object. -/
def jointPullRing (i : E) : jointRing G T p (v.obj i) →+* jointRing G T' p i :=
  jointRingMap (T := v ⋙ T) (T' := T') N p (ρ.app i)

theorem jointPullRing_apply (i : E) (x : T.obj (v.obj i)) :
    jointPullRing v ρ N p i (jointUnit G T p (v.obj i) x) =
      jointUnit G T' p i ((ρ.app i).hom x) :=
  jointRingMap_apply (T := v ⋙ T) (T' := T') N p (ρ.app i) x

/-- The completed map at an object is the only extension of the original map of rings. -/
theorem jointPullRing_unique (i : E) (t : jointRing G T p (v.obj i) →+* jointRing G T' p i)
    (h : ∀ x : T.obj (v.obj i), t (jointUnit G T p (v.obj i) x) =
      jointUnit G T' p i ((ρ.app i).hom x)) : t = jointPullRing v ρ N p i :=
  (jointMap_exists (T := v ⋙ T) (T' := T') N p (ρ.app i)).unique (RingHom.ext h)
    (jointRingMap_unit (T := v ⋙ T) (T' := T') N p (ρ.app i))

theorem jointPullRing_scalars (i : E) :
    (jointPullRing v ρ N p i).comp (jointScalars T N p J (v.obj i)) = jointScalars T' N p J i := by
  refine (jointScalars_exists T' N p J i).unique ?_ (jointScalars_base T' N p J i)
  refine RingHom.ext fun x => ?_
  refine (congrArg (jointPullRing v ρ N p i) (jointScalars_apply T N p J (v.obj i) x)).trans ?_
  exact (jointPullRing_apply v ρ N p i _).trans
    (congrArg (jointUnit G T' p i) ((ρ.app i).hom.commutes x))

theorem jointPullRing_natural {i j : E} (g : i ⟶ j) :
    (jointPullRing v ρ N p j).comp (jointRingMap N p (T.map (v.map g))) =
      (jointRingMap N p (T'.map g)).comp (jointPullRing v ρ N p i) := by
  refine (jointMap_exists (T := v ⋙ T) (T' := T') N p
    (show (v ⋙ T).obj i ⟶ T'.obj j from T.map (v.map g) ≫ ρ.app j)).unique
      (RingHom.ext fun x => ?_) (RingHom.ext fun x => ?_)
  · exact (congrArg (jointPullRing v ρ N p j) (jointRingMap_apply N p (T.map (v.map g)) x)).trans
      (jointPullRing_apply v ρ N p j _)
  · refine (congrArg (jointRingMap N p (T'.map g)) (jointPullRing_apply v ρ N p i x)).trans ?_
    refine (jointRingMap_apply N p (T'.map g) _).trans ?_
    exact congrArg (jointUnit G T' p j) (ConcreteCategory.congr_hom (ρ.naturality g) x).symm

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Restriction of the completed diagrams
of algebras over the completed base. -/
@[expose] def jointPull : v ⋙ jointRings T N p J ⟶ jointRings T' N p J where
  app i :=
    letI := jointRingAlgebra T N p J (v.obj i)
    letI := jointRingAlgebra T' N p J i
    CommAlgCat.ofHom { jointPullRing v ρ N p i with
      commutes' := RingHom.congr_fun (jointPullRing_scalars v ρ N p J i) }
  naturality _ _ g := CommAlgCat.hom_ext (AlgHom.ext
    (RingHom.congr_fun (jointPullRing_natural v ρ N p g)))

theorem jointPull_apply (i : E) (x : jointRing G T p (v.obj i)) :
    ((jointPull v ρ N p J).app i).hom x = jointPullRing v ρ N p i x := by rfl

/-- Restriction on underlying modules over the adic completion of the original base. -/
@[expose] def jointAdicPull : v ⋙ algebraModules ψ (jointRings T N p J) ⟶
    algebraModules ψ (jointRings T' N p J) :=
  Functor.whiskerRight (jointPull v ρ N p J)
    ((modules B ⋙ ModuleCat.uliftFunctor.{u + 1, u} B) ⋙ ModuleCat.restrictScalars ψ)

/-- Restriction on underlying modules over the original base. -/
@[expose] def jointModulesPull : v ⋙ jointModules T N p J ⟶ jointModules T' N p J :=
  Functor.whiskerRight (jointAdicPull v ρ N p J) (ModuleCat.restrictScalars φ)

/-- The completion maps commute with restriction. -/
theorem jointModuleUnit_pull :
    Functor.whiskerLeft v (jointModuleUnit T N p J) ≫ jointModulesPull v ρ N p J =
      Functor.whiskerRight ρ (algebraModule A ⋙ W) ≫ jointModuleUnit T' N p J := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨y, rfl⟩ := ULift.up_surjective x
  refine (congrArg ((jointModulesPull v ρ N p J).app i).hom
    (jointModuleUnit_apply T N p J (v.obj i) y)).trans ?_
  exact (congrArg ULift.up (jointPullRing_apply v ρ N p i y)).trans
    (jointModuleUnit_apply T' N p J i ((ρ.app i).hom y)).symm

variable (T) in
/-- The underlying complex of the replacement of a completed diagram, in the original scalars. -/
@[expose] def jointStrings : (St).obj (chartStrings (jointModules T N p J)) ≅
    (V).obj ((Rs).obj ((TC).obj (replacement (jointRings T N p J)))) :=
  restrictedStrings φ (algebraModules ψ (jointRings T N p J)) ≪≫
    (V).mapIso (algebraTotal ψ (jointRings T N p J))

private theorem paste_strings {D D' : Type*} [Category* D] [Category* D'] (F : D ⥤ D') {X X' : D'}
    {Y Y' Z Z' : D} (a : X ⟶ F.obj Y) (b : Y ⟶ Z) (c : Z ⟶ Z') (a' : X' ⟶ F.obj Y') (b' : Y' ⟶ Z')
    (s : X ⟶ X') (t : Y ⟶ Y') (h₁ : a ≫ F.map t = s ≫ a') (h₂ : b ≫ c = t ≫ b') :
    (a ≫ F.map b) ≫ F.map c = s ≫ a' ≫ F.map b' := by
  rw [Category.assoc, ← F.map_comp, h₂, F.map_comp, reassoc_of% h₁]

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). The comparison with string cochains
carries the restriction of cosimplicial algebras to the restriction of strings. -/
theorem jointStrings_pull :
    (jointStrings T N p J).hom ≫
        (V).map ((Rs).map ((TC).map (replacementPull v (jointPull v ρ N p J)))) =
      (St).map (stringPull v (jointModulesPull v ρ N p J)) ≫ (jointStrings T' N p J).hom :=
  paste_strings (V) _ _ _ _ _ _ _ (restrictedStrings_pull φ v (jointAdicPull v ρ N p J))
    (algebraTotal_pull ψ v (replacementPull v (jointPull v ρ N p J)) (jointAdicPull v ρ N p J)
      fun _ _ _ => rfl)

/-- The completion of string cochains commutes with restriction, with values in the underlying
complexes of the cosimplicial algebras. -/
theorem jointCompletion_pull :
    ((St).map (stringMap (jointModuleUnit T N p J)) ≫ (jointStrings T N p J).hom) ≫
        (V).map ((Rs).map ((TC).map (replacementPull v (jointPull v ρ N p J)))) =
      (St).map (stringPull v (Functor.whiskerRight ρ (algebraModule A ⋙ W))) ≫
        (St).map (stringMap (jointModuleUnit T' N p J)) ≫ (jointStrings T' N p J).hom := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (jointStrings_pull v ρ N p J)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _) (stringMap_pull v _ _ _ _ (jointModuleUnit_pull v ρ N p J))

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
