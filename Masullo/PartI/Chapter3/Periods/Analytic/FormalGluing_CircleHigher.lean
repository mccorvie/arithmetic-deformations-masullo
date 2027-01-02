module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_DegreeOne
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Fibre

/-!
# The comparison for the circle in degree one

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The files imported here prove the
comparison square between a scheme and an affinoid, in all degrees (`fibreComparison_square`,
`fibreComparison_chart_square`), and they determine the comparison map of an affinoid in degree one
for finite coefficients. It is injective, and its image consists of the classes killed by a finite
étale algebra. Here we specialize to the circle and the closed disc, with coefficients `ℤ/pᵏ`.

The comparison in degree one is an isomorphism exactly if each class on the site `AnalyticEtale` is
killed by a finite étale algebra over the ring. We do not prove this property. It follows from two
statements (`killedByAlgebra_of_finite`): each class is killed by a finite étale covering space,
where finite étale is a local condition on the adic spectrum, and each finite étale space over the
adic spectrum is given by a finite étale algebra. The second is the gluing of finite étale algebras
along rational coverings.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta IntegralEtale
open AlgebraicGeometry (Scheme Spec Etale)
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Finite
variable (D : Test)

/-- The finite étale spaces over the adic spectrum are given by finite étale algebras. The condition
to be finite étale is local on the adic spectrum. -/
@[expose] def FiniteEtaleAlgebraic : Prop :=
  ∀ V : AnalyticEtale D.space, AdicSpace.IsFiniteEtale V.π →
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra D.R S) (_ : Module.Finite D.R S)
      (_ : Algebra.Etale D.R S) (M : FiniteModel D S), Nonempty (M.etaleSpace ≅ V)

/-- The class is killed by a finite étale space which covers the adic spectrum. -/
@[expose] def KilledByFinite {D : Test} {A : Ab₁}
    (x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology D.space) Ab₁).obj A) 1) : Prop :=
  ∃ V : AnalyticEtale D.space, AdicSpace.IsFiniteEtale V.π ∧ Function.Surjective V.π.hom.base ∧
    KilledAt x V

variable {D}

/-- A finite étale algebra covers the spectrum if its étale space covers the adic spectrum. -/
theorem algebra_surjective {S : Type} [CommRing S] [Algebra D.R S] [Module.Finite D.R S]
    [Algebra.Etale D.R S] (M : FiniteModel D S) (h : Function.Surjective M.π.hom.base) :
    Function.Surjective (sp (algebraMap D.R S)) := by
  have he := algebra_etale D S
  have hf : AlgebraicGeometry.IsFinite (sp (algebraMap D.R S)) :=
    (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let O := Set.range (sp (algebraMap D.R S))
  have hO : IsClopen O :=
    ⟨(sp (algebraMap D.R S)).isClosedMap.isClosed_range,
      (sp (algebraMap D.R S)).isOpenMap.isOpen_range⟩
  by_contra hn
  obtain ⟨y, hy⟩ := not_forall.mp hn
  obtain ⟨x, hx⟩ := support_hits D Oᶜ hO.compl ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := h x
  refine hx ⟨sp M.iso.toRingHom (supportPoint M.W z), ?_⟩
  rw [← supportPoint_map, ← M.comm, sp_comp, Scheme.Hom.comp_apply]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. A class killed by a finite étale
space is killed by a finite étale algebra, if the finite étale spaces are given by algebras. -/
theorem killedByAlgebra_of_finite (h : FiniteEtaleAlgebraic D) {A : Ab₁}
    (x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology D.space) Ab₁).obj A) 1)
    (hx : KilledByFinite x) : KilledByAlgebra D x := by
  obtain ⟨V, hV, hs, hk⟩ := hx
  obtain ⟨S, _, _, _, _, M, ⟨e⟩⟩ := h V hV
  refine ⟨S, _, _, ‹_›, ‹_›, M, algebra_surjective M fun y ↦ ?_, hk.map e.hom⟩
  obtain ⟨z, rfl⟩ := hs y
  refine ⟨((AnalyticEtale.toAdic D.space).map e.inv).hom.base z, ?_⟩
  exact congrArg (fun k : _ ⟶ D.space ↦ k.hom.base z) (AnalyticEtale.w e.inv)

end Finite

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (A : smoothZ.FullSubcategory)

private theorem comparison_eq (B : Ab₁) : ⇑((fibreComparison c A 1).app B) =
    ⇑(affinoidMap (fibreTest c A) (fibreTest_uniformizer c A) 1 B) :=
  funext fun x ↦ (congrArg (fun k ↦ k.app B x) (fibreComparison_def c A 1)).trans
    (affinoidComparison_apply (fibreTest c A) (fibreTest_uniformizer c A) 1 B x)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison over the affine
generic fibre of a smooth integral algebra is injective in degree one for finite coefficients. -/
theorem fibreComparison_one_mono (B : Ab₁) [Finite B] :
    Mono ((fibreComparison c A 1).app B) := by
  refine (AddCommGrpCat.mono_iff_injective _).mpr ?_
  exact (congrArg Function.Injective (comparison_eq c A B)).mpr
    (affinoidMap_one_injective (fibreTest_uniformizer c A) B)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison over the affine
generic fibre in degree one is an isomorphism for a finite group of coefficients exactly if each
class on the site `AnalyticEtale` is killed by a finite étale algebra. -/
theorem fibreComparison_one_isIso_iff (B : Ab₁) [Finite B] :
    IsIso ((fibreComparison c A 1).app B) ↔
      ∀ x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology (fibreTest c A).space)
        Ab₁).obj B) 1,
        KilledByAlgebra (fibreTest c A) x :=
  (ConcreteCategory.isIso_iff_bijective _).trans
    ((iff_of_eq (congrArg Function.Bijective (comparison_eq c A B))).trans
      (affinoidMap_one_bijective_iff (fibreTest_uniformizer c A) B))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The torsion étale cochains in degree two compute the
analytic cohomology in degree one exactly if each class is killed by a finite étale algebra. -/
theorem cochainComparison_one_bijective_iff (m : ℕ) [NeZero m] :
    Function.Bijective (cochainComparison c A m 1) ↔
      ∀ x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology (fibreTest c A).space)
        Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))) 1, KilledByAlgebra (fibreTest c A) x :=
  (cochainComparison_bijective_iff c A m 1).trans (fibreComparison_one_isIso_iff c A _)

section Torsion
variable (k : ℕ)

private instance power_neZero : NeZero (p.val ^ k) := ⟨pow_ne_zero k p.property.ne_zero⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. For the circle, with ring
`𝒪⟨T, T⁻¹⟩[1/p]`, the comparison in degree one with coefficients `ℤ/pᵏ` is injective. -/
theorem circle_comparison_one_mono :
    Mono ((fibreComparison c circleRing 1).app
      (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) :=
  fibreComparison_one_mono c circleRing _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. For the circle the comparison in
degree one with coefficients `ℤ/pᵏ` is an isomorphism exactly if each class on the site
`AnalyticEtale` is killed by a finite étale algebra over `𝒪⟨T, T⁻¹⟩[1/p]`. -/
theorem circle_comparison_one_iff :
    IsIso ((fibreComparison c circleRing 1).app (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) ↔
      ∀ x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology (fibreTest c circleRing).space)
        Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) 1,
          KilledByAlgebra (fibreTest c circleRing) x :=
  fibreComparison_one_isIso_iff c circleRing _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The criterion for the circle, for the torsion étale
cochains. -/
theorem circle_cochains_one_iff :
    Function.Bijective (cochainComparison c circleRing (p.val ^ k) 1) ↔
      ∀ x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology (fibreTest c circleRing).space)
        Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) 1,
          KilledByAlgebra (fibreTest c circleRing) x :=
  cochainComparison_one_bijective_iff c circleRing (p.val ^ k)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. For the closed unit disc, with
ring `𝒪⟨T⟩[1/p]`, the comparison in degree one with coefficients `ℤ/pᵏ` is injective. -/
theorem disc_comparison_one_mono :
    Mono ((fibreComparison c discRing 1).app
      (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) :=
  fibreComparison_one_mono c discRing _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. For the closed unit disc the
comparison in degree one with coefficients `ℤ/pᵏ` is an isomorphism exactly if each class on the
site `AnalyticEtale` is killed by a finite étale algebra over `𝒪⟨T⟩[1/p]`. -/
theorem disc_comparison_one_iff :
    IsIso ((fibreComparison c discRing 1).app (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) ↔
      ∀ x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology (fibreTest c discRing).space)
        Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) 1,
          KilledByAlgebra (fibreTest c discRing) x :=
  fibreComparison_one_isIso_iff c discRing _

end Torsion

end Masullo.Complete.BettiLattices.FormalGluing
