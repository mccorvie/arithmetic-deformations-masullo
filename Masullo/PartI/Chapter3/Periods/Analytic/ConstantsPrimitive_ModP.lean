module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_General
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Invert
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Complete
import Mathlib.RingTheory.WittVector.Complete

/-!
# Reducing the primitive comparison to characteristic p

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the actual cone of the comparison and the Koszul reduction of that cone.
The argument works without a torsion-freeness hypothesis on cohomology.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open TauCeti ModMuBypass
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard

section Cone

open CochainComplex

universe u
variable {A : Type u} [CommRing A]

private theorem shift_complete {p : A} {X : DerivedCategory (ModuleCat.{u} A)}
    (hc : completeCohomology p X) : completeCohomology p (X⟦(1 : ℤ)⟧) := by
  intro i
  exact (hc (i+1)).of_linearEquiv
    (((homologyFunctor (ModuleCat.{u} A) 0).shiftIso (1 : ℤ) i (i+1)
      (add_comm _ _)).app X).symm.toLinearEquiv

/-- The derived p-completeness of the two terms passes to a comparison cone. -/
theorem comparison_cone_complete {p : A} (T : Triangle (DerivedCategory (ModuleCat.{u} A)))
    (ht : T ∈ distTriang _) (h₁ : completeCohomology p T.obj₁)
    (h₂ : completeCohomology p T.obj₂) : completeCohomology p T.obj₃ :=
  complete_fibre T.rotate.rotate (rot_of_distTriang _ (rot_of_distTriang T ht))
    (shift_complete h₁) (shift_complete h₂)

/-- Paper: BMS Theorem 5.7, p. 47. A derived p-complete cone that is almost zero
after derived reduction modulo p has cohomology killed by the full Witt ideal. -/
theorem witt_vanish_of_koszul {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [CharP R p] [PerfectRing R p] (f : WittVector p R →+* A)
    (Z : DerivedCategory (ModuleCat.{u} A)) (hc : completeCohomology (p : A) Z)
    (ha : ∀ i : ℤ, ∀ x : R, ¬ IsUnit x →
      ∀ m : (homologyFunctor (ModuleCat.{u} A) i).obj ((koszulMod (p : A)).obj Z),
        f (WittVector.teichmuller p x) • m = 0)
    (i : ℤ) (x : WittVector p R) (hx : ∀ n, ¬ IsUnit (x.coeff n))
    (m : (homologyFunctor (ModuleCat.{u} A) i).obj Z) : f x • m = 0 := by
  refine witt_vanish_of_mod_p f (hc i) ?_ x hx m
  intro y hy n
  obtain ⟨s,t,ht⟩ := koszulMod_triangle (p : A) Z
  have he := (ShortComplex.moduleCat_exact_iff _).mp (HomologySequence.exact₂ _ ht i)
  obtain ⟨w,hw⟩ := he (f (WittVector.teichmuller p y) • n)
    ((map_smul ((homologyFunctor (ModuleCat.{u} A) i).map s).hom _ n).trans (ha i y hy _))
  refine ⟨w, ?_⟩
  change (homologyFunctor (ModuleCat.{u} A) i).map ((p : A) • 𝟙 Z) w = _ at hw
  rw [Nat.cast_smul_eq_nsmul A, Functor.map_nsmul, CategoryTheory.Functor.map_id] at hw
  rw [Nat.cast_smul_eq_nsmul A]
  exact hw.symm

end Cone

/-! ### The actual comparison morphism -/

open CochainComplex ProEtale ConstantsArrow Analytification AnalyticSite AnalyticEtale InvertMu
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "V" => PreTilt 𝒪[c.C] l.val
local notation "Rₚ" => (ULift ℤ_[l.val] : Type 1)

/-- Paper: BMS Theorem 5.7, p. 47. Almost vanishing for the reduction modulo p
of the cone of the actual constants map. -/
@[expose] def PrimitiveConeModP : Prop :=
  ∃ (Z : DerivedCategory (ModuleCat.{1} A))
    (g : (RΓ T A).obj (formalPeriodComplex c D) ⟶ Z)
    (h : Z ⟶ ((extendConstants c).obj (etaleLimit c D))⟦(1 : ℤ)⟧),
    Triangle.mk (canonicalArrow c D) g h ∈ distTriang _ ∧
    ∀ i : ℤ, ∀ x : V, ¬ IsUnit x →
      ∀ m : (homologyFunctor (ModuleCat.{1} A) i).obj ((koszulMod (l.val : A)).obj Z),
        (show A from ULift.up (WittVector.teichmuller l.val x)) • m = 0

/-- Paper: BMS Theorem 5.7, p. 47. The primitive comparison on the derived
reduction of the cone suffices when the source is derived p-complete. -/
theorem wittAnnihilation_of_primitive
    (hs : completeCohomology (l.val : A) ((extendConstants c).obj (etaleLimit c D)))
    (ha : PrimitiveConeModP c D) : WittAnnihilation c D := by
  obtain ⟨Z,g,h,ht,hp⟩ := ha
  refine ⟨Z,g,h,ht,?_⟩
  have hc : completeCohomology (l.val : A) Z :=
    comparison_cone_complete _ ht hs (formalPeriodSections_complete c D)
  intro i x hx m
  exact witt_vanish_of_koszul (show WittVector l.val V →+* A from
    (ULift.ringEquiv (R := WittVector l.val V)).symm.toRingHom) Z hc hp i x.down hx m

/-- The period ring is derived p-complete in the universe of the proper comparison. -/
theorem lifted_period_complete : IsDerivedComplete (Ideal.span {(l.val : A)}) A := by
  have hc : IsDerivedComplete (Ideal.span {(l.val : WittVector l.val V)}) (WittVector l.val V) :=
    IsDerivedComplete.of_isAdicComplete
  exact lift_complete _ hc

/-- Paper: BMS Theorem 5.7, p. 47. Finite generation before extension
of scalars implies derived completeness of the source. -/
theorem constants_source_complete
    (hfin : ∀ i : ℤ, Module.Finite Rₚ ((homologyFunctor (ModuleCat.{1} Rₚ) i).obj (etaleLimit c D))) :
    completeCohomology (l.val : A) ((extendConstants c).obj (etaleLimit c D)) := by
  intro i
  let : IsNoetherianRing Rₚ := isNoetherianRing_of_ringEquiv ℤ_[l.val] ULift.ringEquiv.symm
  let := hfin i
  have hc := extend_finite_complete (liftedScalars c) _ (lifted_period_complete c)
    ((homologyFunctor (ModuleCat.{1} Rₚ) i).obj (etaleLimit c D))
  exact hc.of_linearEquiv ((extendConstantsHomology c i).app (etaleLimit c D)).symm.toLinearEquiv

/-- Paper: BMS Theorem 5.7, p. 47. Integral Witt annihilation for the named
arrow follows from finite generation of analytic cohomology and the
primitive comparison after reduction modulo p. -/
theorem wittAnnihilation_of_finite_primitive
    (hfin : ∀ i : ℤ, Module.Finite Rₚ ((homologyFunctor (ModuleCat.{1} Rₚ) i).obj (etaleLimit c D)))
    (ha : PrimitiveConeModP c D) : WittAnnihilation c D :=
  wittAnnihilation_of_primitive c D (constants_source_complete c D hfin) ha

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
