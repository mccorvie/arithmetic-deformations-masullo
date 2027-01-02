module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Model
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FirstCohomologyKilling.FiniteEtaleCover

/-!
# Classes in degree one of étale cohomology and finite étale algebras

Paper: Complete Theorem I.3.5.3.2, p. 103. A class of degree one in the étale cohomology of an
affine scheme with finite constant coefficients is killed by a finite étale algebra which covers the
spectrum. We state this for the site joining the étale sites of the spectrum and of the adic
spectrum.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale IsFinite Surjective)
open Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped AlgebraicGeometry
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Scheme
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-- A section of the quotient of a sheaf by a finite constant sheaf lifts over a finite étale
surjective scheme. -/
theorem scheme_lift {X : Scheme.{0}} {A : Ab₁} [Finite A] {P Q : Sheaf X.smallEtaleTopology Ab₁}
    {f : (constantSheaf X.smallEtaleTopology Ab₁).obj A ⟶ P} {g : P ⟶ Q} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    (c : (constantSheaf X.smallEtaleTopology Ab₁).obj ℤ₁ ⟶ Q) :
    ∃ V : X.Etale, IsFinite V.hom ∧ Surjective V.hom ∧
      ∃ s : P.obj.obj (op V), g.hom.app (op V) s = valueAt c V := by
  obtain ⟨V, hV, hV', h⟩ := exists_finite_etale_surjective_mapExactFunctor_eq_zero A
    ((Ext.mk₀ c).comp hS.extClass (zero_add 1))
  have : Etale V.hom := V.prop
  obtain ⟨s, hs⟩ := exists_lift_of_mapExactFunctor_etaleRestriction_eq_zero hS c V
    ((mapExactFunctor_etaleAbelianInverseImage_eq_zero_iff_etaleRestriction V.hom _).mp h)
  refine ⟨V, hV, hV', s, hs.trans ?_⟩
  refine Eq.trans ?_ (valueAt_map c ((etaleSiteTerminalIsTerminal X).from V))
  rw [valueAt_def]

end Scheme

section Algebra
attribute [local instance] HasExt.standard

variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

/-- Every finite étale surjective scheme over the spectrum of a ring is the spectrum of an
algebra. -/
private theorem algebra_of_scheme (R : Type) [CommRing R]
    (V : (Spec (CommRingCat.of R)).Etale) (h : IsFinite V.hom) (h' : Surjective V.hom) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Module.Finite R S)
      (_ : Algebra.Etale R S), Function.Surjective (sp (algebraMap R S)) ∧
        ∃ j : Spec (CommRingCat.of S) ⟶ V.left, j ≫ V.hom = sp (algebraMap R S) := by
  let v : V.left ⟶ Spec (CommRingCat.of R) := V.hom
  have : IsFinite v := h
  have : Surjective v := h'
  have : AlgebraicGeometry.IsAffine V.left := AlgebraicGeometry.isAffine_of_isAffineHom v
  have : Etale v := V.prop
  let j : Spec Γ(V.left, ⊤) ⟶ V.left := V.left.isoSpec.inv
  obtain ⟨r, hr⟩ := AlgebraicGeometry.Spec.map_surjective (j ≫ v)
  let := r.hom.toAlgebra
  have hf : IsFinite (Spec.map r) := by rw [hr]; infer_instance
  have he : Etale (Spec.map r) := by rw [hr]; infer_instance
  have hs : Surjective (Spec.map r) := by rw [hr]; infer_instance
  refine ⟨Γ(V.left, ⊤), inferInstance, inferInstance, ?_, ?_, hs.surj, j, hr.symm⟩
  · exact RingHom.finite_algebraMap.mp ((AlgebraicGeometry.IsFinite.SpecMap_iff r).mp hf)
  · exact RingHom.etale_algebraMap.mp
      ((AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale.{0})).mp he)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A class of degree one on the joined site with finite
constant coefficients is killed by a finite étale algebra which covers the spectrum. -/
theorem algebra_kills (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (y : Sheaf.H.{2} ((constantSheaf (affinoidSite D hp) Ab₁).obj A) 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra D.R S) (_ : Module.Finite D.R S)
      (_ : Algebra.Etale D.R S), Function.Surjective (sp (algebraMap D.R S)) ∧
        KilledAt y ((Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)).obj
          (algebraEtale D S)) := by
  obtain ⟨q, rfl⟩ := boundary_surjective (embedding_exact _) (embedding_injective _) y
  let J := (Spec (CommRingCat.of D.R)).smallEtaleTopology
  let i := Bridge.inSecond (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
  obtain ⟨w, hT⟩ := restricted_exact (J := J) (i := i) (A := A)
    (embedding_exact ((constantSheaf (affinoidSite D hp) Ab₁).obj A))
  obtain ⟨V, hV, hV', s, hs⟩ := scheme_lift hT (restrictValue J (affinoidSite D hp) i q)
  obtain ⟨S, _, _, _, _, h, j, hj⟩ := algebra_of_scheme D.R V hV hV'
  refine ⟨S, _, _, ‹_›, ‹_›, h, ?_⟩
  have hk : KilledAt (boundary (embedding_exact _) q) (i.obj V) :=
    (killedAt_def _ _).mpr ⟨q, rfl, s, hs.trans (valueAt_restrict J (affinoidSite D hp) i q V)⟩
  exact hk.map (i.map (MorphismProperty.Over.homMk j hj trivial))

end Algebra

end Masullo.Complete.BettiLattices.FormalGluing
