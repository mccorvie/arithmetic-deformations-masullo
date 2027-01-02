module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Edges

/-!
# Tensor coordinates under a change of roots

Paper: Complete I.3.5.3.1, p. 102. A reindexing on the finite tensor algebras projects all
edge variables and changes their values by the same map of generic rings.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale PiTensorProduct
open TauCeti Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" r:max => gamma q r O
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "K'" n:max => Kn(q, c, b, V, n)
local notation "R" => GenericRing q A

attribute [local instance] edgeAlgebra

local notation "Cₙ" k:max n:max => (⨂[R] _ : Fin (k+1), K n)
local notation "Dₙ" k:max n:max => (⨂[R] _ : Fin (k+1), K' n)

variable (r : TowerMap c b U V)

theorem atK_over (n : ℕ) :
    (r.atK n).comp (localMap q R (K n) (base c b U n)) =
      localMap q R (K' n) (base c b V n) := by
  apply generic_ext q
  intro a
  rw [RingHom.comp_apply, localMap_apply, TowerMap.atK_apply, r.over, localMap_apply]

/-- The map on tensors obtained by changing the roots at every vertex. -/
def tensorMap (k n : ℕ) : Cₙ k n →ₐ[R] Dₙ k n :=
  let a : K n →ₐ[R] K' n :=
    { r.atK n with commutes' := fun x => DFunLike.congr_fun (atK_over c b U V r n) x }
  productMapTC fun i => (singleAlgHom i).comp a

theorem tensorMap_single (k n : ℕ) (i : Fin (k+1)) (x : K n) :
    tensorMap c b U V r k n (singleAlgHom i x) = singleAlgHom i (r.atK n x) := by
  delta tensorMap
  rw [productMap_singleAlgHomTC]
  rfl

variable (j : Fin d → Fin e)

theorem partial_project {k : ℕ} (g : Fin k → G e) (i : Fin (k+1)) :
    project c j (Fin.partialProd g i) = Fin.partialProd (project c j ∘ g) i := by
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, Fin.partialProd_zero, map_one]
  | succ i hi => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, hi]; rfl

theorem tensorPoint_reindex (hj : ∀ i, V (j i) = U i) (k n : ℕ) (g : Fin k → G e) (x : Cₙ k n) :
    tensorPoint c b V n g (tensorMap c b U V (EnlargedKummer.reindex c b U V j hj) k n x) =
      (EnlargedKummer.reindex c b U V j hj).generic (tensorPoint c b U n (project c j ∘ g) x) := by
  let f := (tensorPoint c b V n g).comp (tensorMap c b U V (EnlargedKummer.reindex c b U V j hj) k n).toRingHom
  let t := (EnlargedKummer.reindex c b U V j hj).generic.comp (tensorPoint c b U n (project c j ∘ g))
  suffices f = t from DFunLike.congr_fun this x
  refine tensorPoint_ext fun i y => ?_
  change tensorPoint c b V n g (tensorMap c b U V (EnlargedKummer.reindex c b U V j hj) k n (singleAlgHom i y)) =
    (EnlargedKummer.reindex c b U V j hj).generic (tensorPoint c b U n (project c j ∘ g) (singleAlgHom i y))
  rw [tensorMap_single, tensorPoint_single, tensorPoint_single, ← TowerMap.generic_intoK,
    genericAction_reindex, partial_project]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
