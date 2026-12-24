module

public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodFlatCompleteness
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Commute
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Fibre
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Bounded
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Imports

/-!
# Inverting μ on the formal projection

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104, and BMS, Theorem 14.3(iv).
The comparison is natural in every bounded below pro-étale complex.
The analytic site has large modules, so both sides use scalar extension
in this universe. The last construction records the defining equations
needed to identify the explicit formulas with the analytic API.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Analytification ProEtale DerivedCategory
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {X : Type} [TopologicalSpace X] [NoetherianSpace X]
  {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "J" => liftedTopology X

/-- Paper: BMS, Theorem 14.3(iv). Invert the parameter on global sections
and remove the décalage on the entire bounded below category. -/
def decalageSections :
    Plus.ι ⋙ sheafDecalage J x ⋙ globalSections J R ⋙ localizeModules x S ≅
      Plus.ι ⋙ globalSections J R ⋙ localizeModules x S := by
  let L := TStructure.t.plus.lift (Plus.ι ⋙ sheafDecalage J x)
    (fun K => sheafBound J x K.obj K.property)
  exact Functor.isoWhiskerLeft L (commute x S) ≪≫
    Functor.isoWhiskerLeft Plus.ι
      (Functor.isoWhiskerRight (sheafIso J x S) (globalSections J S)) ≪≫
    (commute x S).symm

/-- Evaluation of the comparison on a bounded below sheaf complex. -/
theorem decalageSections_hom_app (M : Plus (Sheaf J (ModuleCat.{1} R)))
    (h : TStructure.t.plus ((sheafDecalage J x).obj M.obj)) :
    (decalageSections (X := X) x S).hom.app M =
      (commute x S).hom.app ⟨(sheafDecalage J x).obj M.obj, h⟩ ≫
        (globalSections J S).map ((sheafIso J x S).hom.app M.obj) ≫
        (commute x S).inv.app M := by
  rfl

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  (D : ModelCover p) [AlgebraicGeometry.IsSeparated p]

local notation "Z" => formalZariski p
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)

private theorem pushBound (A : Type 1) [CommRing A]
    (M : DerivedCategory (Sheaf T (ModuleCat.{1} A))) (h : TStructure.t.plus M) :
    TStructure.t.plus ((RνFormal A D).obj M) := by
  have : IsGrothendieckAbelian.{1} (Sheaf T (ModuleCat.{1} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T _
  exact rightBound ((ν_formal D).sheafPushforwardContinuous (ModuleCat.{1} A) Z T) M h

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103, after (I.3.5.3.5).
The comparison for arbitrary bounded below coefficients on the generic
fibre. It also applies when the model is empty. -/
def formalComparison [NoetherianSpace (formalSpace p)] :
    Plus.ι ⋙ RνFormal R D ⋙ sheafDecalage Z x ⋙ globalSections Z R ⋙ localizeModules x S ≅
      Plus.ι ⋙ globalSections T R ⋙ localizeModules x S := by
  let L := TStructure.t.plus.lift (Plus.ι ⋙ RνFormal R D)
    (fun M => pushBound D R M.obj M.property)
  exact Functor.isoWhiskerLeft L (decalageSections (X := formalSpace p) x S) ≪≫
    Functor.isoWhiskerLeft Plus.ι
      (Functor.isoWhiskerRight (formalPushSections R D) (localizeModules x S))

end

section

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {R : Type 1} [CommRing R]

/-- The countable tower category has enough injectives. -/
theorem enoughTowers (A : Type 1) [CommRing A] :
    EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) := by
  have : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} A)) := has_smallest_products_of_hasProducts
  exact Masullo.ADIV.CoefficientReduction.enoughDiagrams

/-- Paper: BMS Definition 5.4(vi). Retain the bounded below object
in the construction of the derived completion. -/
@[expose] def completed (n : ℕ) (M : Sheaf J (ModuleCat.{1} R)) :
    Plus (Sheaf J (ModuleCat.{1} R)) := by
  have : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} R)) := has_smallest_products_of_hasProducts
  let : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} R)) :=
    enoughTowers J R
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} R)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact lim.rightDerivedFunctorPlus.obj (Plus.Q.obj (pKoszulTower n M))

end

section

variable {A : Type} [CommRing A] (x : ULift.{1} A)

/-- Localization on large modules over the original ring. Restore the
lift of the coefficients used internally on the analytic site. -/
@[expose] def invertMu :
    DerivedCategory (ModuleCat.{1} A) ⥤ DerivedCategory (ModuleCat.{1} (Localization.Away x)) :=
  (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).toRingHom).mapDerivedCategory ⋙
    localizeModules x (Localization.Away x)

private def undoRestriction :
    (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory ⋙
      invertMu x ≅ localizeModules x (Localization.Away x) := by
  let e : ModuleCat.{1} A ≌ ModuleCat.{1} (ULift.{1} A) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  let U := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).symm.toRingHom
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).toRingHom
  exact Functor.isoWhiskerRight
    (Functor.mapDerivedCategoryCompIso U V ≪≫ derivedIso (U ⋙ V) (𝟭 _) e.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _) (localizeModules x (Localization.Away x))

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
  [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
  [AlgebraicGeometry.QuasiCompact p]

local notation "Z" => formalZariski p
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "R" => ULift (Ainf c)
local notation "W" => Localization.Away (periodMu c)

/-- Paper: BMS Definition 5.4(vi). The bounded below period complex
on the generic fibre, retaining the derived limit construction. -/
@[expose] def completedPeriod : Plus (Sheaf T (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  completed T l.val (analyticPeriodModule c (Specialization.scalars D) (rigid_analytic D))

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. Specialization of the
natural comparison to the completed Witt sheaf, using the defining
formulas of all three derived constructions. -/
def periodComparison :
    (localizeModules (periodMu c) W).obj
      ((globalSections Z R).obj ((sheafDecalage Z (periodMu c)).obj
        ((RνFormal R D).obj (completedPeriod c D).obj))) ≅
    (localizeModules (periodMu c) W).obj ((globalSections T R).obj (completedPeriod c D).obj) := by
  have := formalNoetherian c p
  exact (formalComparison (periodMu c) W D).app (completedPeriod c D)

/-- Transfer to the named analytic constructions given their defining
equations. These definitions have no exported unfolding lemmas. -/
def formalSectionsComparison
    (hη : Lη Z R (periodMu c) = sheafDecalage Z (periodMu c))
    (hZ : RΓ Z R = globalSections Z R)
    (hT : RΓ T R = globalSections T R)
    (hK : formalPeriodComplex c D = (completedPeriod c D).obj) :
    (invertMu (periodMu c)).obj (formalSections c D) ≅
      (localizeModules (periodMu c) W).obj ((RΓ T R).obj (formalPeriodComplex c D)) := by
  refine (undoRestriction (periodMu c)).app ((RΓ Z R).obj (AΩ_formal c D)) ≪≫ ?_
  unfold AΩ_formal
  rw [hη, hZ, hT, hK]
  exact periodComparison c D

end

section

variable {A B : Type} {A' B' : Type 1} [CommRing A] [CommRing B]
  [CommRing A'] [CommRing B']

private def transportExtension (f : A →+* B) (g : A' →+* B') (u : A ≃+* A')
    (v : B ≃+* B') (h : ∀ a, v (f a) = g (u a)) :
    ModuleCat.restrictScalars.{1} u.symm.toRingHom ⋙ ModuleCat.extendScalars.{1,1,1} g ⋙
      ModuleCat.restrictScalars.{1} v.toRingHom ≅ ModuleCat.extendScalars.{0,0,1} f := by
  let U : ModuleCat.{1} A ≌ ModuleCat.{1} A' :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv u.symm
  let V : ModuleCat.{1} B' ≌ ModuleCat.{1} B :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv v
  let adj := U.toAdjunction.comp
    ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} g).comp V.toAdjunction)
  have he : f = (v.symm.toRingHom.comp g).comp u.toRingHom := by
    ext a
    exact (v.symm_apply_apply _).symm.trans (congrArg v.symm (h a))
  let e := ModuleCat.restrictScalarsComp'.{1} u.toRingHom _ f he ≪≫
    Functor.isoWhiskerRight (ModuleCat.restrictScalarsComp.{1} g v.symm.toRingHom)
      (ModuleCat.restrictScalars u.toRingHom)
  exact (adj.ofNatIsoRight e.symm).leftAdjointUniq
    (ModuleCat.extendRestrictScalarsAdj.{1,0,0} f)

end

section

open Masullo.Complete.BettiLattices

variable {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)

/-- Use the given period data over ℂₚ, retaining its specified roots of unity. -/
@[expose] def cyclo : Cyclo l where
  C := ℂ_[l.val]
  nonunit := d.nonunit
  adic := d.adic
  ε := d.ε
  roots := d.hε

/-- The change in coefficient universes does not change the localized ring
up to the canonical ring equivalence. -/
def localizationEquiv {A : Type} [CommRing A] (x : A) :
    Localization.Away x ≃+* Localization.Away (ULift.up.{1} x) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x)
    (T := Submonoid.powers (ULift.up.{1} x)) _ _ ULift.ringEquiv.symm
    (Submonoid.map_powers _ _)

/-- Localization with the original source and target rings on modules
in the universe of formal sections. -/
@[expose] def invertMuLarge :
    DerivedCategory (ModuleCat.{1} d.W) ⥤ DerivedCategory (ModuleCat.{1} (Localization.Away d.μ)) :=
  invertMu (ULift.up d.μ) ⋙
    (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory

/-- The large localization functor applies ordinary scalar extension
along the same ring map as the small localization on complexes. -/
def invertMuLargeFactors :
    Q ⋙ invertMuLarge d ≅
      (ModuleCat.extendScalars.{0,0,1} (algebraMap d.W (Localization.Away d.μ))).mapHomologicalComplex
        (.up ℤ) ⋙ Q := by
  let u : d.W ≃+* ULift.{1} d.W := ULift.ringEquiv.symm
  let v := localizationEquiv d.μ
  let f := algebraMap d.W (Localization.Away d.μ)
  let g := algebraMap (ULift.{1} d.W) (Localization.Away (ULift.up.{1} d.μ))
  let U := ModuleCat.restrictScalars.{1} u.symm.toRingHom
  let V := ModuleCat.restrictScalars.{1} v.toRingHom
  let G := ModuleCat.extendScalars.{1,1,1} g
  have := localizationLex (ULift.up.{1} d.μ) (Localization.Away (ULift.up.{1} d.μ))
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} g).isLeftAdjoint
  let e := transportExtension f g u v (fun a => IsLocalization.ringEquivOfRingEquiv_eq
    (M := Submonoid.powers d.μ) (T := Submonoid.powers (ULift.up.{1} d.μ))
    (j := u) (Submonoid.map_powers _ _) a)
  exact Functor.isoWhiskerRight U.mapDerivedCategoryFactors
      (G.mapDerivedCategory ⋙ V.mapDerivedCategory) ≪≫
    Functor.isoWhiskerLeft (U.mapHomologicalComplex (.up ℤ))
      (Functor.isoWhiskerRight G.mapDerivedCategoryFactors V.mapDerivedCategory) ≪≫
    Functor.isoWhiskerLeft
      (U.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ))
      V.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) Q

variable [PeriodPair (cyclo d)]

/-- Both constructions invert exactly the same element. -/
theorem periodMu_eq : periodMu (cyclo d) = ULift.up d.μ := by rfl

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])} (D : ModelCover p)
  [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
  [AlgebraicGeometry.QuasiCompact p]

local notation "Z" => formalZariski p
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "LiftW" => ULift (Ainf (cyclo d))

/-- Return the global sections of the pro-étale complex to the same
unlifted coefficient ring as formal sections. -/
@[expose] def genericSections : DerivedCategory (ModuleCat.{1} d.W) :=
  (RΓ T LiftW ⋙ (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := d.W)).symm.toRingHom).mapDerivedCategory).obj
      (formalPeriodComplex (cyclo d) D)

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. The comparison over the
original localized Witt ring, given the defining equations of the analytic
constructions. Both sides have coefficients in large modules. -/
def comparisonAtPeriodData
    (hη : Lη Z LiftW (periodMu (cyclo d)) = sheafDecalage Z (periodMu (cyclo d)))
    (hZ : RΓ Z LiftW = globalSections Z LiftW)
    (hT : RΓ T LiftW = globalSections T LiftW)
    (hK : formalPeriodComplex (cyclo d) D = (completedPeriod (cyclo d) D).obj) :
    (invertMuLarge d).obj (formalSections (cyclo d) D) ≅
      (invertMuLarge d).obj (genericSections d D) := by
  let e := formalSectionsComparison (cyclo d) D hη hZ hT hK
  let f := (undoRestriction (periodMu (cyclo d))).app
    ((RΓ T LiftW).obj (formalPeriodComplex (cyclo d) D))
  exact (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory.mapIso
    (e ≪≫ f.symm)

end

section

private theorem undoRestriction_inv_app {A : Type} [CommRing A] (x : ULift.{1} A)
    (K : DerivedCategory (ModuleCat.{1} (ULift.{1} A))) :
    ((undoRestriction x).app K).inv =
      (localizeModules x (Localization.Away x)).map
        ((Functor.mapDerivedCategoryCompIso
            (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).symm.toRingHom)
            (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).toRingHom) ≪≫
          Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (ULift.{1} A))).inv.app K) := by
  let U := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).symm.toRingHom
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).toRingHom
  let eqv : ModuleCat.{1} A ≌ ModuleCat.{1} (ULift.{1} A) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  have he : derivedIso (U ⋙ V) (𝟭 _) eqv.counitIso =
      Iso.refl (𝟭 (ModuleCat.{1} (ULift.{1} A))).mapDerivedCategory := by
    apply derivedIso_eq_refl
    intro M
    rfl
  dsimp only [undoRestriction, Iso.app_inv, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app]
  erw [he, Iso.refl_trans]
  rfl

/-- `comparisonAtPeriodData` cancels the universe-lift restriction via `mapDerivedCategoryCompIso`
and `mapDerivedCategoryIdIso`. -/
theorem comparisonAtPeriodData_eq {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime]
    (d : Masullo.Complete.BettiLattices.PeriodData N l) [PeriodPair (cyclo d)]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])} (D : ModelCover p)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (hη : Lη (formalZariski p) (ULift (Ainf (cyclo d))) (periodMu (cyclo d)) =
      sheafDecalage (formalZariski p) (periodMu (cyclo d)))
    (hZ : RΓ (formalZariski p) (ULift (Ainf (cyclo d))) =
      globalSections (formalZariski p) (ULift (Ainf (cyclo d))))
    (hT : RΓ (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf (cyclo d))) =
      globalSections (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf (cyclo d))))
    (hK : formalPeriodComplex (cyclo d) D = (completedPeriod (cyclo d) D).obj) :
    (comparisonAtPeriodData d D hη hZ hT hK).hom =
      (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory.map
        ((formalSectionsComparison (cyclo d) D hη hZ hT hK).hom ≫
          (localizeModules (periodMu (cyclo d)) (Localization.Away (periodMu (cyclo d)))).map
            ((Functor.mapDerivedCategoryCompIso
                (ModuleCat.restrictScalars.{1}
                  (ULift.ringEquiv (R := Ainf (cyclo d))).symm.toRingHom)
                (ModuleCat.restrictScalars.{1}
                  (ULift.ringEquiv (R := Ainf (cyclo d))).toRingHom) ≪≫
              Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (ULift (Ainf (cyclo d))))).inv.app
                ((RΓ (ProEtale.analyticTopology D.rigid (rigid_analytic D))
                  (ULift (Ainf (cyclo d)))).obj (formalPeriodComplex (cyclo d) D)))) := by
  unfold comparisonAtPeriodData
  dsimp only [Functor.mapIso_hom]
  congr 1
  exact congrArg ((formalSectionsComparison (cyclo d) D hη hZ hT hK).hom ≫ ·)
    (undoRestriction_inv_app (periodMu (cyclo d)) _)

/-- `localizationEquiv` intertwines the canonical algebra maps into the away localizations. -/
theorem localizationEquiv_algebraMap {A : Type} [CommRing A] (x : A) (a : A) :
    localizationEquiv x (algebraMap A (Localization.Away x) a) =
      algebraMap (ULift.{1} A) (Localization.Away (ULift.up.{1} x)) (ULift.up a) := by
  unfold localizationEquiv
  exact IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers x)
    (T := Submonoid.powers (ULift.up.{1} x)) (j := ULift.ringEquiv.symm)
    (Submonoid.map_powers _ _) a

end

section
variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
  [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
  [AlgebraicGeometry.QuasiCompact p]

local notation "Z" => formalZariski p
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "R₁" => ULift (Ainf c)
local notation "W" => Localization.Away (periodMu c)

/-- The sections comparison is given by the localized décalage
comparison and the direct image comparison on the completed object. -/
theorem formalSectionsComparison_decalage
    (hη : Lη Z R₁ (periodMu c) = sheafDecalage Z (periodMu c))
    (hZ : RΓ Z R₁ = globalSections Z R₁)
    (hT : RΓ T R₁ = globalSections T R₁)
    (hK : formalPeriodComplex c D = (completedPeriod c D).obj)
    (hb : TStructure.t.plus ((RνFormal R₁ D).obj (completedPeriod c D).obj)) :
    let e : ModuleCat.{1} (Ainf c) ≌ ModuleCat.{1} (ULift.{1} (Ainf c)) :=
      ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
    let U := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := Ainf c)).symm.toRingHom
    let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := Ainf c)).toRingHom
    let L := localizeModules (periodMu c) W
    let a := Functor.isoWhiskerRight
      (Functor.mapDerivedCategoryCompIso U V ≪≫ derivedIso (U ⋙ V) (𝟭 _) e.counitIso ≪≫
        Functor.mapDerivedCategoryIdIso _) L
    formalSectionsComparison c D hη hZ hT hK =
      a.app ((RΓ Z R₁).obj (AΩ_formal c D)) ≪≫ (by
        unfold AΩ_formal
        rw [hη, hZ, hT, hK]
        have := formalNoetherian c p
        exact (decalageSections (X := formalSpace p) (periodMu c) W).app ⟨_, hb⟩ ≪≫
          L.mapIso ((formalPushSections R₁ D).app (completedPeriod c D).obj)) := by
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
