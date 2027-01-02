module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Cones
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyTransport

/-!
# Transport over the whole family

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Equivalences on the level diagrams give equivalences between the coherent limit objects, natural in all parameters.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits

attribute [local instance] CategoryTheory.uliftCategory

variable {J : Type} [Category.{0} J]
variable {A B : Type 1} [Category.{0} A] [Category.{0} B]

open SSet Opposite CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

variable {U : A ⥤ B} {V : A ⥤ J ⥤ B}
  (t : U ⋙ Functor.const J ⟶ V) {X : SSet.{1}} (p : nerve B ⟶ X)

local notation "K" => (ULift J : Type 1)
local notation "D" => (ULift.downFunctor : K ⥤ J)

variable [Quasicategory X]

/-- Paired simplices of two diagrams with small hom sets. -/
@[expose] def paired (A B : Type 1) [Category.{0} A] [Category.{0} B] :
    nerve A ⊗ nerve B ⟶ nerve (A × B) where
  app _ := ↾fun x => Functor.prod' x.1 x.2
  naturality _ _ _ := rfl

theorem on_levels {F G : A ⥤ J ⥤ B} (a : F ⟶ G)
    (ha : ∀ x j, ((nerve.edgeMk ((a.app x).app j)).map p).IsEquivalence) :
    Alike (families (F ⋙ (Functor.whiskeringLeft _ _ _).obj D) p)
      (families (G ⋙ (Functor.whiskeringLeft _ _ _).obj D) p) := by
  let b := (Functor.whiskeringLeft K J B).obj D
  let w := Functor.uncurry.map (Functor.whiskerRight a b)
  have h := alike_of_transformation w p fun x => by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (ha x.1 x.2.down)
    rfl
  exact (h.pre (paired A K)).curried

theorem transport_apex {B' : Type 1} [Category.{0} B'] {F : A ⥤ K ⥤ B'}
    {q : nerve B' ⟶ X} {d : join Δ[0] (nerve K) ⟶ (ihom (nerve A)).obj X}
    (hd : join.inr _ _ ≫ d = families F q) (hd' : IsLimitCone d)
    (hc : ∀ a : A, IsLimitCone (cones t p ≫ evalAt (nerveEquiv.symm a) X))
    (h : Alike (families (V ⋙ (Functor.whiskeringLeft _ _ _).obj D) p) (families F q)) :
    Alike (nerveMap U ≫ p) (apexFunctor d) := by
  rw [← cones_over t p] at h
  obtain ⟨e, he, he', hw⟩ := transport_family hc h
  obtain ⟨f, hf, -⟩ := exists_apexFunctor_equivalence he hd (isLimitCone_of_evalAt he') hd'
  rw [cones_apex] at hw
  exact hw.trans (alike_iff_exists.mpr ⟨f,hf⟩)

end Masullo.Complete.EInfinity.OperatorOrdinal
