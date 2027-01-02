module

public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Sections
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-! A single resolution computes the global and all finite crystalline sections. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

universe u

open CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard products
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance derivedFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "B" => site p γ g
local notation "T" n => finiteSite p γ g n

attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat

section

variable {A A' : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A']

private def mapResolution (U : A ⥤ A') [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] (hU : ∀ N, Injective N → Injective (U.obj N))
    {M : A} (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj M)) :
    CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A' 0).obj (U.obj M)) where
  cocomplex := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cocomplex
  boundedBelow := (U.mapCochainComplexPlus.obj ⟨I.cocomplex, I.boundedBelow⟩).property
  injective n := hU _ (I.injective n)
  ι := ((U.mapCochainComplexSingleFunctor 0).app M).inv ≫
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι

private def resolutionIso [EnoughInjectives A] {R : Type u} [CommRing R]
    (U : A ⥤ ModuleCat.{u+1} R) [U.Additive] (r : D →+* R)
    (M : A) (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj M)) :
    (ModuleCat.restrictScalars r).mapDerivedCategory.obj
        (Plus.ι.obj (U.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj M))) ≅
      Q.obj (((U ⋙ ModuleCat.restrictScalars r).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cocomplex) :=
  (ModuleCat.restrictScalars r).mapDerivedCategory.mapIso
    (U.rightDerivedFunctorPlusInjectiveResolutionIso M I) ≪≫
      (ModuleCat.restrictScalars r).mapDerivedCategoryFactors.app
        ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cocomplex)

end

open Stacks.SheafOfModules (uliftUnit)

/-- An injective resolution of the lifted structure sheaf on the full small site. -/
def resolution : CochainComplex.InjectiveResolution
    ((CochainComplex.singleFunctor (ModuleSheaf B) 0).obj (uliftUnit.{u+1} (structureSheaf B))) :=
  (CochainComplex.exists_injectiveResolution_isStrictlyGE 0
    ((CochainComplex.singleFunctor (ModuleSheaf B) 0).obj (uliftUnit.{u+1} (structureSheaf B)))).choose

local notation "I" => resolution p γ g
local notation "O" => crystallineSections p γ g (Ideal.mem_span_singleton_self _)

/-- The target of ADIV (5.3.1) computed on the chosen resolution. -/
def baseIso : O ≅ Q.obj (((sections p γ g).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (I).cocomplex) :=
  resolutionIso (baseModuleGlobalSections B) (scalars p γ g)
    (uliftUnit.{u+1} (structureSheaf B)) I

/-- Paper: Complete §II.3.8.2. The finite crystalline term at exponent `n+1`
on the ordinary fibre, with the lifted unit and scalars restricted back to the base. -/
@[expose] def level (n : ℕ) : DerivedCategory (ModuleCat.{u+1} D) :=
  (ModuleCat.restrictScalars (finiteScalars p γ g n)).mapDerivedCategory.obj
    (Plus.ι.obj ((derivedModuleGlobalSections (T n)).obj (uliftUnit.{u+1} (structureSheaf (T n)))))

/-- The same finite crystalline complex with coefficients in the quotient ring
itself, before restriction of scalars to the original base. -/
@[expose] def quotientLevel (n : ℕ) : DerivedCategory (ModuleCat.{u+1} (D ⧸ P ^ (n+1))) :=
  let ρ := (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P ^ (n+1)))).inv.hom
  (ModuleCat.restrictScalars ρ).mapDerivedCategory.obj
    (Plus.ι.obj ((derivedModuleGlobalSections (T n)).obj (uliftUnit.{u+1} (structureSheaf (T n)))))

section

private def restrictComp {R S : Type u} [CommRing R] [CommRing S]
    (f : D →+* R) (a : R →+* S) (b : D →+* S) (h : b = a.comp f)
    (K : DerivedCategory (ModuleCat.{u+1} S)) :
    (ModuleCat.restrictScalars b).mapDerivedCategory.obj K ≅
      (ModuleCat.restrictScalars f).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars a).mapDerivedCategory.obj K) :=
  let F := ModuleCat.restrictScalars.{u+1} a
  let G := ModuleCat.restrictScalars.{u+1} f
  let H := ModuleCat.restrictScalars.{u+1} b
  let L := Q.objPreimage K
  let e := Q.objObjPreimageIso K
  let r : H ≅ F ⋙ G := ModuleCat.restrictScalarsComp' f a b h
  H.mapDerivedCategory.mapIso e.symm ≪≫ H.mapDerivedCategoryFactors.app L ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex r (ComplexShape.up ℤ)).app L) ≪≫
    ((F ⋙ G).mapDerivedCategoryFactors.app L).symm ≪≫
    (F ⋙ G).mapDerivedCategory.mapIso e ≪≫
    ((Functor.mapDerivedCategoryCompIso F G).app K).symm

end

/-- Restricting the finite derived sections from the quotient to the base
recovers exactly the terms used in the Milnor triangle. -/
def levelIso (n : ℕ) : level p γ g n ≅
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (P ^ (n+1)))).mapDerivedCategory.obj
      (quotientLevel p γ g n) :=
  restrictComp (Ideal.Quotient.mk (P ^ (n+1)))
    (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P ^ (n+1)))).inv.hom
    (finiteScalars p γ g n) (finiteScalars_eq p γ g n)
    (Plus.ι.obj ((derivedModuleGlobalSections (T n)).obj (uliftUnit.{u+1} (structureSheaf (T n)))))

private def finiteResolution (n : ℕ) : CochainComplex.InjectiveResolution
    ((CochainComplex.singleFunctor (ModuleSheaf (T n)) 0).obj
      (uliftUnit.{u+1} (structureSheaf (T n)))) :=
  have := (exact_restrict p γ g n).1
  have := (exact_restrict p γ g n).2
  mapResolution (restrict p γ g n) (fun N _ => injective_finite p γ g n N) I

/-- Computation of the actual finite derived sections by the restricted resolution. -/
def finiteIso (n : ℕ) : level p γ g n ≅ Q.obj (((levelSections p γ g n).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (I).cocomplex) :=
  resolutionIso (baseModuleGlobalSections (T n)) (finiteScalars p γ g n)
    (uliftUnit.{u+1} (structureSheaf (T n))) (finiteResolution p γ g n)

local notation "H" => restrictions p γ g (CochainComplex.InjectiveResolution.cocomplex I)
  (CochainComplex.InjectiveResolution.injective I)

/-- The map induced by restricting global sections to level `n+1`. -/
@[expose] def leg (n : ℕ) : O ⟶ level p γ g n :=
  (baseIso p γ g).hom ≫ Q.map (projection p γ g (I).cocomplex n) ≫ (finiteIso p γ g n).inv

/-- Successive restriction, evaluated degreewise on global lifts in the resolution.
Its value on each thickening is given by `step_evaluate`. -/
@[expose] def transition (n : ℕ) : level p γ g (n+1) ⟶ level p γ g n :=
  (finiteIso p γ g (n+1)).hom ≫ Q.map ((H).step n) ≫ (finiteIso p γ g n).inv

/-- The derived restriction maps agree with successive restriction. -/
theorem leg_transition (n : ℕ) : leg p γ g (n+1) ≫ transition p γ g n = leg p γ g n := by
  simp only [leg, transition, Category.assoc, Iso.inv_hom_id_assoc, ← Q.map_comp_assoc,
    Restrictions.comp_step]

/-- Paper: Complete §II.3.8.2. The tower of finite crystalline sections for positive
exponents indexed from zero. All arrows are linear over the original base. -/
@[expose] def tower : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} D) :=
  Functor.ofOpSequence (transition p γ g)

/-- The transition of the tower is restriction from precision `n+2` to `n+1`. -/
theorem tower_step (n : ℕ) :
    (tower p γ g).map (homOfLE (Nat.le_succ n)).op = transition p γ g n :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

/-- A Milnor triangle in the derived category of modules with the actual projections
from the global small crystalline site. -/
theorem milnor :
    ∃ δ, Triangle.mk (Pi.lift (leg p γ g))
      (Pi.lift fun n => Pi.π (level p γ g) n - Pi.π (level p γ g) (n+1) ≫
        transition p γ g n) δ ∈ distTriang (DerivedCategory (ModuleCat.{u+1} D)) :=
  (H).triangle (baseIso p γ g) (finiteIso p γ g)

/-- Paper: Complete §II.3.8.2. The small-site definition in `crystallineSections` computes
the derived inverse limit in the paper (Complete II.3.8.2.2). -/
theorem crystallineSections_isDerivedLimit (hp : (p.val : D) ∈ P) :
    IsDerivedLimit (tower p γ g) (crystallineSections p γ g hp) := by
  obtain ⟨δ, hδ⟩ := milnor p γ g
  refine ⟨Pi.lift (leg p γ g), δ, ?_⟩
  simp only [tower_step]
  exact hδ

section

variable {A A' : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A']

/-- Termwise transport of an injective resolution by an exact functor preserving injectives. -/
@[expose] def transportResolution (U : A ⥤ A') [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] (hU : ∀ N, Injective N → Injective (U.obj N))
    {M : A} (I₀ : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj M)) :
    CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A' 0).obj (U.obj M)) where
  cocomplex := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj I₀.cocomplex
  boundedBelow := (U.mapCochainComplexPlus.obj ⟨I₀.cocomplex, I₀.boundedBelow⟩).property
  injective n := hU _ (I₀.injective n)
  ι := ((U.mapCochainComplexSingleFunctor 0).app M).inv ≫
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).map I₀.ι

end

/-- The injective resolution induced by restriction of the common resolution. -/
@[expose] def restrictedResolution (n : ℕ) : CochainComplex.InjectiveResolution
    ((CochainComplex.singleFunctor (ModuleSheaf (T n)) 0).obj
      (uliftUnit.{u+1} (structureSheaf (T n)))) :=
  have := (exact_restrict p γ g n).1
  have := (exact_restrict p γ g n).2
  transportResolution (restrict p γ g n) (fun N _ => injective_finite p γ g n N) I

section

open Stacks.DerivedCategoryComparisons

/-- Restriction of scalars as the composite of two derived restrictions. -/
@[expose] def scalarRestrictionIso {R S : Type u} [CommRing R] [CommRing S]
    (f : D →+* R) (a : R →+* S) (b : D →+* S) (h : b = a.comp f) :
    (ModuleCat.restrictScalars.{u+1} b).mapDerivedCategory ≅
      (ModuleCat.restrictScalars a).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars f).mapDerivedCategory :=
  mapDerivedCategoryIsoOfNatIso _ _ (ModuleCat.restrictScalarsComp' f a b h) ≪≫
    (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars a)
      (ModuleCat.restrictScalars f)).symm

private theorem restrictComp_eq {R S : Type u} [CommRing R] [CommRing S]
    (f : D →+* R) (a : R →+* S) (b : D →+* S) (h : b = a.comp f)
    (K : DerivedCategory (ModuleCat.{u+1} S)) :
    restrictComp f a b h K =
      (mapDerivedCategoryIsoOfNatIso _ _
        (ModuleCat.restrictScalarsComp' f a b h) ≪≫
          (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars a)
            (ModuleCat.restrictScalars f)).symm).app K := by
  let F := ModuleCat.restrictScalars.{u+1} a
  let G := ModuleCat.restrictScalars.{u+1} f
  let H₀ := ModuleCat.restrictScalars.{u+1} b
  let e := Q.objObjPreimageIso K
  let r : H₀ ≅ F ⋙ G := ModuleCat.restrictScalarsComp' f a b h
  let t := mapDerivedCategoryIsoOfNatIso _ _ r
  have eq : t.hom.app K = H₀.mapDerivedCategory.map e.inv ≫
      t.hom.app (Q.obj (Q.objPreimage K)) ≫ (F ⋙ G).mapDerivedCategory.map e.hom := by
    rw [← Category.assoc, t.hom.naturality, Category.assoc, ← Functor.map_comp,
      e.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  dsimp only [t] at eq
  rw [mapDerivedCategoryIsoOfNatIso_hom_app_Q] at eq
  apply Iso.ext
  simp only [restrictComp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom, NatTrans.comp_app]
  erw [eq]
  simp only [Category.assoc]
  rfl


end

section

variable (n : ℕ)
local notation "q" => Ideal.Quotient.mk (P ^ (n+1))
local notation "a" => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P ^ (n+1)))))
local notation "b" => finiteScalars p γ g n
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
local notation "U" => baseModuleGlobalSections (T n)
local notation "J" => restrictedResolution p γ g n

/-- The level identification is the natural comparison of derived scalar restrictions. -/
theorem levelIso_eq :
    levelIso p γ g n =
      (scalarRestrictionIso q a b (finiteScalars_eq p γ g n)).app
            (Plus.ι.obj ((derivedModuleGlobalSections (T n)).obj (uliftUnit.{u+1} (structureSheaf (T n))))) :=
  restrictComp_eq q a b (finiteScalars_eq p γ g n) _

/-- Compute the inverse of the finite comparison before applying the quotient
scalar restriction. -/
theorem finiteIso_inv :
    (finiteIso p γ g n).inv =
      (ModuleCat.restrictScalars b).mapDerivedCategoryFactors.inv.app
        (((U).mapHomologicalComplex (ComplexShape.up ℤ)).obj (J).cocomplex) ≫
      (ModuleCat.restrictScalars b).mapDerivedCategory.map
        ((U).rightDerivedFunctorPlusInjectiveResolutionIso (uliftUnit.{u+1} (structureSheaf (T n))) J).inv := by
  rfl

end

/-- The comparison with the chosen small resolution, before changing resolutions. -/
theorem baseIso_def :
    baseIso p γ g =
      (ModuleCat.restrictScalars (scalars p γ g)).mapDerivedCategory.mapIso
        ((baseModuleGlobalSections B).rightDerivedFunctorPlusInjectiveResolutionIso
          (uliftUnit.{u+1} (structureSheaf B)) I) ≪≫
      (ModuleCat.restrictScalars (scalars p γ g)).mapDerivedCategoryFactors.app
        (((baseModuleGlobalSections B).mapHomologicalComplex (.up ℤ)).obj (I).cocomplex) := by
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower
