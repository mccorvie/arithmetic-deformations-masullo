module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Projections

/-!
# The Milnor isomorphism with the actual projection maps

Resolve once in the category of towers. Naturality of the units of
the right derived functors transports both the transition maps and
the projections to the injective representative.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus
open Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers

section

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]

private theorem resolution (X : DerivedCategory.Plus C) :
    ∃ I : CochainComplex.Plus (InjectiveObject C),
      Nonempty (Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I) ≅ X) := by
  have : (Q (C := C)).EssSurj := Localization.essSurj _ (CochainComplex.Plus.quasiIso C)
  let K := Q.objPreimage X
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism C).RightResolution K))
  have : IsIso (Q.map r.w) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ r.hw
  exact ⟨r.X₁, ⟨(asIso (Q.map r.w)).symm ≪≫ Q.objObjPreimageIso X⟩⟩

variable {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)
local notation "H(" i ")" => DerivedCategory.homologyFunctor M i

variable {X : DerivedCategory.Plus C} {I : CochainComplex.Plus (InjectiveObject C)}
local notation "K" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapCochainComplexPlus (InjectiveObject.ι C)) I

private def compute (F : C ⥤ M) [F.Additive] (e : Q.obj K ≅ X) (i : ℤ) :
    (H(i)).obj (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj (K).obj)) ≅
      (H(i)).obj (ι.obj (F.rightDerivedFunctorPlus.obj X)) :=
  (ι ⋙ H(i)).mapIso
    (asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso e)

private theorem compute_natural {F G : C ⥤ M} [F.Additive] [G.Additive] (a : F ⟶ G)
    (e : Q.obj K ≅ X) (i : ℤ) :
    (compute F e i).hom ≫ (ι ⋙ H(i)).map (a.rightDerivedFunctorPlus.app X) =
      (H(i)).map (DerivedCategory.Q.map ((a.mapHomologicalComplex (.up ℤ)).app (K).obj)) ≫
        (compute G e i).hom := by
  have he :
      (F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map e.hom) ≫
        a.rightDerivedFunctorPlus.app X =
      Q.map (a.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app K ≫ G.rightDerivedFunctorPlus.map e.hom := by
    rw [Category.assoc, a.rightDerivedFunctorPlus.naturality, ← Category.assoc,
      NatTrans.rightDerivedFunctorPlus_fac_app, Category.assoc]
  exact ((ι ⋙ H(i)).map_comp _ _).symm.trans
    ((congrArg (ι ⋙ H(i)).map he).trans ((ι ⋙ H(i)).map_comp _ _))

end

section Towers

variable {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)
local notation "H(" i ")" => DerivedCategory.homologyFunctor M i
local notation "D" => (ℕᵒᵖ ⥤ M)
local notation "E(" k ")" => CategoryTheory.Functor.obj (evaluation ℕᵒᵖ M) (op k)
local notation "L" => (lim : D ⥤ M)

local instance additiveLimResolution : (L).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The finite projections determine a class uniquely and admit every
compatible family if the preceding groups are finite. -/
theorem derivedProject_lift (X : DerivedCategory.Plus D) (i : ℤ)
    (h : ∀ k : ℕ, Finite ((ι ⋙ H(i-1)).obj ((E(k)).rightDerivedFunctorPlus.obj X)))
    (y : ∀ k : ℕ, (ι ⋙ H(i)).obj ((E(k)).rightDerivedFunctorPlus.obj X))
    (hy : ∀ k, (ι ⋙ H(i)).map ((transition A k).rightDerivedFunctorPlus.app X)
      (y (k+1)) = y k) :
    ∃! x : (ι ⋙ H(i)).obj ((RlimModules A).obj X), ∀ n : ℕ,
      (ι ⋙ H(i)).map ((derivedProject A n).app X) x = y n := by
  obtain ⟨I,⟨e⟩⟩ := resolution X
  let K := (InjectiveObject.ι D).mapCochainComplexPlus.obj I
  have hK (j : ℤ) : Injective ((K).obj.X j) := (I.obj.X j).property
  let a (k : ℕ) := compute (E(k)) e i
  let z (k : ℕ) := (a k).inv (y k)
  have hz (k : ℕ) : (a k).hom (z k) = y k := by
    unfold z
    rw [ ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
      ConcreteCategory.id_apply]
  have hf (k : ℕ) : Finite ((H(i-1)).obj (DerivedCategory.Q.obj ((K).obj.asFunctor.obj (op k)))) :=
    @Finite.of_equiv _ _ (h k) (compute (E(k)) e (i-1)).toLinearEquiv.symm.toEquiv
  have ht (k : ℕ) :
      (H(i)).map (DerivedCategory.Q.map ((K).obj.asFunctor.map (homOfLE (Nat.le_succ k)).op))
          (z (k+1)) = z k := by
    apply (ConcreteCategory.bijective_of_isIso (a k).hom).injective
    refine (ConcreteCategory.congr_hom (compute_natural (transition A k) e i).symm (z (k+1))).trans ?_
    change (ι ⋙ H(i)).map ((transition A k).rightDerivedFunctorPlus.app X)
      ((a (k+1)).hom (z (k+1))) = _
    rw [hz, hz, hy]
  obtain ⟨x,hx,hu⟩ := injectiveTowerLift (K).obj hK i hf z ht
  let b := compute L e i
  have hp (n : ℕ) (w : (H(i)).obj (DerivedCategory.Q.obj (projectionsCone (K).obj).pt)) :
      (ι ⋙ H(i)).map ((derivedProject A n).app X) (b.hom w) =
        (a n).hom ((H(i)).map
          (DerivedCategory.Q.map ((projectionsCone (K).obj).π.app (op n))) w) :=
    ConcreteCategory.congr_hom (compute_natural (project A n) e i) w
  refine ⟨b.hom x, fun n => (hp n x).trans ((congrArg (a n).hom (hx n)).trans (hz n)), ?_⟩
  intro w hw
  obtain ⟨w,rfl⟩ := (ConcreteCategory.bijective_of_isIso b.hom).surjective w
  apply congrArg b.hom
  refine hu w fun n => ?_
  apply (ConcreteCategory.bijective_of_isIso (a n).hom).injective
  exact (hp n w).symm.trans ((hw n).trans (hz n).symm)

end Towers

end Masullo.Complete.BettiLattices.ProperBetaBMS57
