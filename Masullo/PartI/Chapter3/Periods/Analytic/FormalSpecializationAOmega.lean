module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Coefficients
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Scalars
import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Imports

/-!
# AΩ on the formal Zariski site

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definitions 5.4 and 9.1.
The formal projection is a composite of site functors. Its unbounded
direct image is applied to the derived p-completion on the pro-étale site
before applying décalage on the formal model.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification
open Stacks.DerivedFunctor
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open AlgebraicGeometry (Scheme Spec)
open TopologicalSpace

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])}

variable (A : Type 1) [CommRing A] (D : ModelCover p) [AlgebraicGeometry.IsSeparated p]

/-- Exact derived inverse image on the formal Zariski sites. -/
@[expose] def formalPull (f : Y ⟶ Z) (hf : f ≫ q = p) :
    DerivedCategory (Sheaf (formalZariski q) (ModuleCat.{1} A)) ⥤
      DerivedCategory (Sheaf (formalZariski p) (ModuleCat.{1} A)) :=
  derivedPull (formalZariski q) (formalZariski p) A (formalOpenMap f hf)

/-- The adjunction for inverse image along the morphism of formal models. -/
def formalPullAdjunction (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalPull A f hf ⊣ derivedPush (formalZariski q) (formalZariski p) A (formalOpenMap f hf) :=
  siteAdjunction (formalZariski q) (formalZariski p) A (formalOpenMap f hf)

/-- Pullback of sections with values in the inverse image complex. -/
def formalPullSections (f : Y ⟶ Z) (hf : f ≫ q = p) :
    RΓ (formalZariski q) A ⟶ formalPull A f hf ⋙ RΓ (formalZariski p) A :=
  pullSections (formalZariski q) (formalZariski p) A (formalOpenMap f hf)

/-- Compare the formal adjunction with that of the underlying site map. -/
theorem formalPullAdjunction_eq (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalPullAdjunction A f hf =
      siteAdjunction (formalZariski q) (formalZariski p) A (formalOpenMap f hf) := by rfl

/-- Compute the map to sections of the inverse image on formal opens. -/
theorem formalPullSections_eq (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalPullSections A f hf =
      pullSections (formalZariski q) (formalZariski p) A (formalOpenMap f hf) := by rfl

local notation "J" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)

/-- Unbounded derived direct image along the formal projection. -/
@[expose] def RνFormal : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf (formalZariski p) (ModuleCat.{1} A)) :=
  derivedPush (formalZariski p) J A (ν_formal D)

/-- The projection on complexes of abelian sheaves. -/
@[expose] def RνFormalAb : DerivedCategory (Sheaf J AddCommGrpCat.{1}) ⥤
    DerivedCategory (Sheaf (formalZariski p) AddCommGrpCat.{1}) :=
  abelianPush (formalZariski p) J (ν_formal D)

/-- Formal direct image commutes with restriction to abelian groups
when the coefficient ring is flat over ℤ. -/
def RνFormalIso [Module.Flat ℤ A] :
    RνFormal A D ⋙ forgetDerived (formalZariski p) A ≅
      forgetDerived J A ⋙ RνFormalAb D :=
  @asIso _ _ _ _ _ (forgetComparison_isIso (formalZariski p) J A (ν_formal D))

/-- The exact inverse image on modules is left adjoint to formal direct image. -/
def νFormalAdjunction :
    derivedPull (formalZariski p) J A (ν_formal D) ⊣ RνFormal A D :=
  siteAdjunction (formalZariski p) J A (ν_formal D)

end

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)

/-- Over the cyclotomic base the closed fibre used for formal opens has
exactly the support of the reduction modulo the chosen prime. -/
theorem formalFibre_iff (p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])) (y : Y) :
    (∀ a : 𝒪[c.C], IsTopologicallyNilpotent (a : c.C) → a ∈ (p y).asIdeal) ↔
      (l.val : 𝒪[c.C]) ∈ (p y).asIdeal := by
  have h := Period.pseudo c
  constructor
  · intro hy
    apply hy
    rw [Subring.coe_natCast]
    exact h.isTopologicallyNilpotent
  · intro hy a ha
    unfold IsTopologicallyNilpotent at ha
    obtain ⟨n, hn⟩ := (ha.norm.eventually (gt_mem_nhds (show ‖(0 : c.C)‖ < ‖(l.val : c.C)‖ by
      rw [norm_zero]
      exact norm_pos_iff.mpr h.isUnit.ne_zero))).exists
    apply (p y).isPrime.mem_of_pow_mem n
    apply (p y).asIdeal.mem_of_dvd _ hy
    rw [Valued.integer.dvd_iff_norm_le, Subring.coe_natCast, Subring.coe_pow]
    exact le_of_lt hn

/-- The formal topological space is homeomorphic to the locus where p vanishes. -/
def formalFibreHomeo (p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])) :
    formalSpace p ≃ₜ {y : Y | (l.val : 𝒪[c.C]) ∈ (p y).asIdeal} :=
  Homeomorph.setCongr
    (s := {y : Y | ∀ a : 𝒪[c.C], IsTopologicallyNilpotent (a : c.C) → a ∈ (p y).asIdeal})
    (t := {y : Y | (l.val : 𝒪[c.C]) ∈ (p y).asIdeal}) (Set.ext (formalFibre_iff c p))

local notation "J" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)

/-- Paper: BMS Definition 5.4(vi). The derived p-completed period sheaf on
the actual generic fibre, with scalars from the glued structural morphism. -/
@[expose] def formalPeriodComplex :
    DerivedCategory (Sheaf J (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  analyticPeriodComplex c (Specialization.scalars D) (rigid_analytic D)

/-- The regularity test on ordinary Witt sections is unconditional for
a formal model over the valuation ring of the cyclotomic field. -/
theorem formalPeriodModule_regular (V : (AnalyticProEtale D.rigid (rigid_analytic D))ᵒᵖ) :
    Function.Injective (fun x : (analyticPeriodModule c (Specialization.scalars D)
      (rigid_analytic D)).obj.obj V => periodMu c • x) := by
  refine analyticPeriodModule_regular c _ _ (fun U => ?_) V
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[l.val] c.C).injective
  exact Specialization.scalar_unit (U.π ≫ Specialization.rigidBase D) l.val
    (Nat.cast_ne_zero.mpr l.property.ne_zero)

variable [AlgebraicGeometry.IsSeparated p]

/-- The comparison isomorphism at the actual period complex, before décalage. -/
def formalPeriodComparison :
    (forgetDerived (formalZariski p) (ULift.{1} (Ainf c))).obj
        ((RνFormal _ D).obj (formalPeriodComplex c D)) ≅
      (RνFormalAb D).obj
        ((forgetDerived J (ULift.{1} (Ainf c))).obj (formalPeriodComplex c D)) :=
  have := periodFlatInt c
  (RνFormalIso (ULift.{1} (Ainf c)) D).app (formalPeriodComplex c D)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, BMS Definition 9.1.
The décalage is taken on the formal Zariski site after the full direct image. -/
@[expose] def AΩ_formal :
    DerivedCategory (Sheaf (formalZariski p) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  (Lη (formalZariski p) (ULift.{1} (Ainf c)) (periodMu c)).obj
    ((RνFormal _ D).obj (formalPeriodComplex c D))

/-- Derived global sections, with scalars returned to the original Witt ring. -/
@[expose] def formalSections : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (RΓ (formalZariski p) (ULift.{1} (Ainf c)) ⋙
    (ModuleCat.restrictScalars.{1}
      (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).obj (AΩ_formal c D)

/-- First part of geometric pullback on cohomology. The target still has
coefficients in the inverse image of the source complex. -/
def formalSectionsToInverseImage [AlgebraicGeometry.IsSeparated q]
    (f : Y ⟶ Z) (hf : f ≫ q = p) : formalSections c E ⟶
      (RΓ (formalZariski p) (ULift.{1} (Ainf c)) ⋙
        (ModuleCat.restrictScalars.{1}
          (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).obj
            ((formalPull _ f hf).obj (AΩ_formal c E)) :=
  (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory.map
      ((formalPullSections _ f hf).app (AΩ_formal c E))

/-- Evaluate the comparison on the complex of formal periods. -/
theorem formalSectionsToInverseImage_eq [AlgebraicGeometry.IsSeparated q]
    (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalSectionsToInverseImage c E f hf =
      (ModuleCat.restrictScalars.{1}
        (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory.map
          ((formalPullSections _ f hf).app (AΩ_formal c E)) := by rfl

end Masullo.Foundations.PrismaticSite.AOmega
