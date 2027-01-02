module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent_Space
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent_Limit
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# The comparison isomorphism on affine charts with a very small frame

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 §3 and Theorem 9.3. Let `E` be a smooth algebra over `ℤ`
with a very small frame `F`. Let `U∞` be the object `frameObject c F` of the pro-étale site of the affine generic fibre,
the limit of the Kummer tower of the frame, and let `B∞⁺` be the completed union of the integral Kummer tower.

* `frameAlpha`: the comparison map `α∞ : H^n(Spec B∞⁺[1/p], ℤ/r) ⟶ H^n(U∞, ℤ/r)`, with its values on the levels.
* `frameLevel_bijective`: if `α∞` is an isomorphism in all degrees, the comparison map of every level is bijective in
  every degree.
* `emptyFibre_isIso`: if the ring of the generic fibre is zero, `fibreComparison` is an isomorphism in all degrees, for
  all coefficients.
* `frameFibre_isIso`: `fibreComparison c E` is an isomorphism in every degree, if `α∞` is an isomorphism in all degrees
  whenever the ring of the generic fibre is not zero.

Scope: the statement that `α∞` is an isomorphism is a hypothesis. It is not proved here. The charts are the affine
generic fibres of smooth algebras over `ℤ` with a very small frame. They can be disconnected or empty.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti TauCeti.Huber
open AlgebraicGeometry (Scheme Spec Etale)
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
open Masullo.Complete.BettiLattices.ProperBeta KummerCircle AnalyticCircleIso
open scoped NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit
  Cyclo.adic

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

section Empty

/-- On a site on which every object has the empty covering all cohomology groups vanish. -/
theorem cohomology_subsingleton {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (h : ∀ X : C, (⊥ : Sieve X) ∈ J X) (P : Sheaf J Ab₁) (n : ℕ) : Subsingleton (Sheaf.H.{2} P n) := by
  have h₀ : 𝟙 P = 0 := Sheaf.hom_ext (NatTrans.ext (funext fun X ↦ AddCommGrpCat.ext fun _ ↦
    res_separated P (h X.unop) fun _ _ hf ↦ hf.elim))
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have e : x = Ext.comp x (Ext.mk₀ (𝟙 P)) (add_zero n) := (Ext.comp_mk₀_id x).symm
  rw [e, h₀, Ext.mk₀_zero, Ext.comp_zero]

/-- The adic spectrum of the zero ring has no points. -/
theorem space_isEmpty (D : Test) [Subsingleton D.R] : IsEmpty D.space.obj := by
  refine (AdicSpace.ofPairHomeomorph D.pair D.sheaf).toEquiv.isEmpty_congr.mpr (Set.isEmpty_coe_sort.mpr ?_)
  exact (ValuationSpectrum.spa_eq_empty_iff_subsingleton _ D.pair.isRingOfIntegralElements).mpr inferInstance

private theorem etale_bot (R : CommRingCat.{0}) [Subsingleton R] (X : (Spec R).Etale) :
    (⊥ : Sieve X) ∈ (Spec R).smallEtaleTopology X :=
  (Scheme.mem_smallEtaleTopology_iff _).mpr fun x ↦ (IsEmpty.false (α := PrimeSpectrum R) (X.hom x)).elim

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. **The empty chart.** If the ring of the affinoid is zero, the comparison map
is bijective in every degree and for all coefficients. Both groups are zero. -/
theorem emptyAffinoid_bijective (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] [Subsingleton D.R] {p : ℕ}
    (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁) : Function.Bijective (affinoidMap D hp n A) := by
  have hD := space_isEmpty D
  have : Subsingleton (CommRingCat.of D.R) := inferInstanceAs (Subsingleton D.R)
  have h₁ := cohomology_subsingleton (Spec (CommRingCat.of D.R)).smallEtaleTopology (etale_bot _)
    ((constantSheaf _ Ab₁).obj A) n
  have h₂ := cohomology_subsingleton (AnalyticEtale.topology D.space)
    (fun U ↦ (AnalyticEtale.mem_topology (test_noetherian D)).mpr fun x ↦ (hD.false (U.π.hom.base x)).elim)
    ((constantSheaf _ Ab₁).obj A) n
  exact ⟨fun _ _ _ ↦ h₁.elim _ _, fun _ ↦ ⟨0, h₂.elim _ _⟩⟩

end Empty

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c] (E : smoothZ.FullSubcategory)

/-- The comparison map of the affine generic fibre, on classes. -/
theorem fibreComparison_apply (n : ℕ) (A : Ab₁) : ⇑((fibreComparison c E n).app A) =
    affinoidMap (fibreTest c E) (fibreTest_uniformizer c E) n A := funext fun x ↦
  (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreComparison_def c E n) A) x).trans
    (affinoidComparison_apply (fibreTest c E) _ n A x)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. **The empty chart.** If the ring of the affine generic fibre is zero, the
comparison map is an isomorphism in every degree. There is no hypothesis on a limit object. -/
theorem emptyFibre_isIso (h : Subsingleton (fibreTest c E).R) (n : ℕ) : IsIso (fibreComparison c E n) := by
  have (A : Ab₁) : IsIso ((fibreComparison c E n).app A) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (fibreComparison_apply c E n A ▸
      emptyAffinoid_bijective (fibreTest c E) (fibreTest_uniformizer c E) n A)
  exact NatIso.isIso_of_isIso_app _

variable {E} (F : VerySmallFrame E.obj)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The comparison map in the limit** of the Kummer tower
of a very small frame: the map from the étale cohomology of the spectrum of `B∞⁺[1/p]` to the cohomology of the
pro-étale object `frameObject c F`, with coefficients `ℤ/r`. -/
def frameAlpha (r : ℕ) [NeZero r] (n : ℕ) :
    (affineEtale r n).obj (frameCocone c F).pt ⟶ (frameSpaces c F).limitCohomology r n :=
  (frameSpaces c F).alpha (fibreTest_uniformizer c E) r n (frameCocone c F) (frameEtaleColimit c F r n).some

/-- On classes of a level the comparison map in the limit is the comparison map of the level, followed by the pullback
to the limit. -/
theorem frameAlpha_level (r : ℕ) [NeZero r] (n m : ℕ) (x : (affineEtale r n).obj ((frameRings c F).obj m)) :
    frameAlpha c F r n ((affineEtale r n).map ((frameCocone c F).ι.app m) x) =
      (frameSpaces c F).levelToPro (fibreTest_uniformizer c E) m n (Zm r) x :=
  (frameSpaces c F).alpha_level _ r n _ _ m x

/-- The comparison map in the limit is the only map with the values of `frameAlpha_level` on the levels. -/
theorem frameAlpha_unique (r : ℕ) [NeZero r] (n : ℕ)
    (f : (affineEtale r n).obj (frameCocone c F).pt ⟶ (frameSpaces c F).limitCohomology r n)
    (h : ∀ (m : ℕ) (x : (affineEtale r n).obj ((frameRings c F).obj m)),
      f ((affineEtale r n).map ((frameCocone c F).ι.app m) x) =
        (frameSpaces c F).levelToPro (fibreTest_uniformizer c E) m n (Zm r) x) : f = frameAlpha c F r n :=
  (frameSpaces c F).alpha_unique _ r n _ _ f h

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3. **Descent to the levels.** If the
comparison map in the limit is an isomorphism in every degree, the comparison map from the étale cohomology of the
spectrum of `Kₘ` to the cohomology of its étale space is bijective for every level `m` and every degree `n`. -/
theorem frameLevel_bijective (r : ℕ) [NeZero r] (h : ∀ n, IsIso (frameAlpha c F r n)) (m n : ℕ) :
    Function.Bijective (levelMap (fibreTest c E) ((frameAlgebras c F).model m) (fibreTest_uniformizer c E) n (Zm r)) :=
  (frameSpaces c F).levelMap_bijective_of_galois (fibreTest_uniformizer c E) (frameAlgebras_isGalois c F _) r
    (frameCocone c F) (fun n ↦ (frameEtaleColimit c F r n).some) (fun n ↦
      have : IsIso (frameAlpha c F r n) := h n
      ConcreteCategory.bijective_of_isIso (frameAlpha c F r n)) m n

/-- The level zero of the Kummer tower is the ring of the affine generic fibre. -/
theorem frameLevel_zero : Function.Bijective (algebraMap (fibreTest c E).R ((frameAlgebras c F).level 0)) := by
  have : NeZero (p.val ^ 0) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := frameAction c F 0
  have := frameAction_comm c F 0
  obtain ⟨h₁, h₂, _⟩ := Algebra.isFiniteEtaleTorsor_iff.mp (frameLevel_torsor c F 0)
  refine ⟨(faithfulSMul_iff_algebraMap_injective _ _).mp h₁, fun y ↦ h₂.isInvariant y fun g ↦ ?_⟩
  have hg : g = 1 := funext fun i ↦ Subtype.ext (((pow_one _).symm.trans
    (congrArg ((g i).val ^ ·) (pow_zero p.val).symm)).trans ((mem_rootsOfUnity _ _).mp (g i).property))
  rw [hg, one_smul]

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 §3 and Theorem 9.3. **The comparison isomorphism on an
affine chart with a very small frame.** Suppose that the comparison map in the limit `frameAlpha` of the Kummer tower is
an isomorphism in every degree if the ring of the affine generic fibre is not zero. Then the comparison map from the
étale cohomology of the spectrum of this ring to the cohomology of the analytic étale site, with coefficients `ℤ/r`, is
an isomorphism in every degree. On the empty chart nothing is assumed. -/
theorem frameFibre_isIso (r : ℕ) [NeZero r]
    (h : Nontrivial (fibreTest c E).R → ∀ n, IsIso (frameAlpha c F r n)) (n : ℕ) :
    IsIso ((fibreComparison c E n).app (Zm r)) := by
  obtain h₀ | h₀ := subsingleton_or_nontrivial (fibreTest c E).R
  · have := emptyFibre_isIso c E h₀ n
    infer_instance
  · exact (ConcreteCategory.isIso_iff_bijective _).mpr (fibreComparison_apply c E n (Zm r) ▸
      affinoidMap_bijective_of_level (fibreTest c E) ((frameAlgebras c F).model 0) (fibreTest_uniformizer c E)
        (frameLevel_zero c F) r n (frameLevel_bijective c F r (h h₀) 0 n))

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
