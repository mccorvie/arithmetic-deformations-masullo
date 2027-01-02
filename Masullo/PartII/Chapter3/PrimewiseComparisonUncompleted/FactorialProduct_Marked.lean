module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Diagram
import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# The marked comparison respects the completed base

Paper: Complete II.3.7.1.1–2, pp. 201–203. Recover the comparison on
scalars from linearity of the site comparison over A and extend by
completion. The comparison itself remains the original geometric map.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "L" => ℭ × SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "G₀(" i "," r ")" => N.factorialLevel k
  (Masullo.PartII.Chapter2.Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) r
local notation "T(" i ")" => FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p
local notation "W" => projectionLift A
local notation "D" => Functor.curry.obj (levelModules f N k)
local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A


local notation "R" => rings f N k
local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "Y(" i ")" => (Functor.obj R i : CommAlgCat A)
local notation "joint(" i ")" => Ideal.map (algebraMap A Y(i)) base

local notation "Z(" i ")" => completedRing f N k p i
local notation "ι(" i ")" => completionUnit f N k p i
local notation "K(" i ")" => Ideal.map ι(i) joint(i)
local notation "α" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)
local notation "β(" i ")" => RingHom.comp ι(i) (algebraMap A Y(i))

local notation "T₀" => M.test ⋙ PrismTest.rings (J.structureMap f) J.normalization p
local notation "V(" i ")" => PrismTest.ring (Functor.obj M.test i)
local notation "target(" i ")" => RingHom.comp (algebraMap B V(i)) α
local notation "support(" i ")" => Ideal.map target(i) base


variable [Smooth f]

/-- Ring identification realizing the original comparison on every section. -/
def markedEquiv (i : L) : Z(i) ≃+* V(i) :=
  (comparison f N k p J M i).choose

theorem markedEquiv_unit (i : L) (x : Y(i)) :
    ((jointMap f N k p J M).app i).hom
      (ULift.up (((underlying f N k).hom.app i).hom x)) =
      ULift.up (markedEquiv f N k p J M i (ι(i) x)) :=
  (comparison f N k p J M i).choose_spec x

local notation "φ(" i ")" => markedEquiv f N k p J M i

theorem markedEquiv_smul (i : L) (a : A) (x : Y(i)) :
    φ(i) (ι(i) (a • x)) = α a • φ(i) (ι(i) x) := by
  let u := (underlying f N k).hom.app i
  let v := (jointMap f N k p J M).app i
  have hu : ULift.up (u.hom (a • x)) = a • (ULift.up (u.hom x) : (origDiagram f N k).obj i) :=
    congrArg ULift.up (map_smul u.hom a x)
  have h := congrArg v.hom hu
  have hv := v.hom.map_smul a (ULift.up (u.hom x))
  have h := h.trans hv
  exact congrArg ULift.down (((markedEquiv_unit f N k p J M i (a • x)).symm.trans h).trans
    (congrArg (a • ·) (markedEquiv_unit f N k p J M i x)))

theorem markedEquiv_base (i : L) : φ(i).toRingHom.comp β(i) = target(i) := by
  apply RingHom.ext
  intro a
  have h := markedEquiv_smul f N k p J M i a 1
  rw [Algebra.smul_def, mul_one, Algebra.smul_def, map_one, map_one, mul_one] at h
  exact h

theorem marked_complete (i : L) : IsAdicComplete support(i) V(i) := by
  rw [← markedEquiv_base f N k p J M i, ← Ideal.map_map, base_image]
  exact (IsAdicComplete.congr_ringEquiv K(i) φ(i)).mpr (complete_joint f N k p i)

theorem markedEquiv_scalars (i : L) :
    φ(i).toRingHom.comp (scalars f N k p J i) = algebraMap B V(i) := by
  have := marked_complete f N k p J M i
  refine (base_extension N p J (le_refl support(i))).unique ?_ rfl
  rw [RingHom.comp_assoc, scalars_base, markedEquiv_base]

/-- The ring identification is over the completed base. -/
def markedAlgEquiv (i : L) : Z(i) ≃ₐ[B] V(i) :=
  { φ(i) with
    map_smul' := fun b x => by
      have he : φ(i) (algebraMap B Z(i) b) = algebraMap B V(i) b :=
        RingHom.congr_fun (markedEquiv_scalars f N k p J M i) b
      change φ(i) (b • x) = b • φ(i) x
      rw [Algebra.smul_def, map_mul, he, Algebra.smul_def] }

theorem markedAlgEquiv_apply (i : L) (x : Z(i)) :
    markedAlgEquiv f N k p J M i x = φ(i) x := (rfl)

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
