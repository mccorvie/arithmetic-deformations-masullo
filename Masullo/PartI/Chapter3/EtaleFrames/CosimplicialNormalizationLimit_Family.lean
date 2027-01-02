module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Pointwise

/-!
# Families of cosimplicial discrete commutative algebras

Paper: Complete I.1.6.4.3, p. 46 and I.1.6.3.1, p. 43.
Let `G` be a functor from a category `C` to cosimplicial commutative algebras over `R`. The
coherent cosimplicial diagrams attached to its values form a diagram of coherent functors on the
nerve of `C`. This diagram has a limit, which is a coherent functor from the nerve of `C` to
commutative algebras. At every object `s` its underlying cone is the cone of normalized cochains
of `G.obj s`. No flatness condition is made.
-/

public section
noncomputable section

open CategoryTheory TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace Masullo.Complete.EInfinity.DiscreteResolution

open CAlgEndpoint SectionLimit Holim HomologicalComplex
open Masullo.Foundations.ChartSite

attribute [local instance] uliftCategory

variable (R : CommRingCat.{0}) {C : Type 1} [Category.{1} C]
  (G : C ⥤ SimplexCategory ⥤ CommAlgCat.{0} R)

/-- The strings of algebras given by a string of the parameter category and a string of
simplices. -/
@[expose] def familyStrings : nerve C ⊗ nerve (ULift.{1} SimplexCategory) ⟶
    nerve (CommAlgCat.{0} R) where
  app Δ := TypeCat.ofHom fun x ↦
    Functor.prod' (show ComposableArrows C Δ.unop.len from x.1)
      (show ComposableArrows (ULift.{1} SimplexCategory) Δ.unop.len from x.2) ⋙
        Functor.uncurry.obj (G ⋙ (Functor.whiskeringLeft _ _ _).obj deltaIndex)
  naturality _ _ _ := rfl

/-- The coherent functor of two variables attached to a family of cosimplicial algebras. -/
@[expose] def familyValues : nerve C ⊗ nerve (ULift.{1} SimplexCategory) ⟶
    (TotalLoc.derivedAlgebras R).obj := familyStrings R G ≫ toCAlg R

theorem lift_const_familyStrings (s : (nerve C) _⦋0⦌) :
    lift (SSet.const s) (𝟙 _) ≫ familyStrings R G =
      nerveMap (deltaIndex ⋙ G.obj (nerveEquiv s)) := by
  ext Δ κ
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : G.map ((show ComposableArrows C 0 from s).map (𝟙 0)) = 𝟙 _ :=
    (congrArg G.map ((show ComposableArrows C 0 from s).map_id 0)).trans (G.map_id _)
  exact (congrArg (fun t ↦ NatTrans.app t _ ≫ _) h).trans (Category.id_comp _)

/-- The coherent cosimplicial diagram of functors on the nerve of `C` attached to a family of
cosimplicial algebras. -/
@[expose] def familyDiagram : nerve (ULift.{1} SimplexCategory) ⟶
    (ihom (nerve C)).obj (TotalLoc.derivedAlgebras R).obj := curry (familyValues R G)

/-- The value of the diagram of a family at an object is the diagram of the value. -/
theorem familyDiagram_evalAt (s : (nerve C) _⦋0⦌) :
    familyDiagram R G ≫ evalAt s _ = cosimplicialDiagram R (G.obj (nerveEquiv s)) := by
  rw [familyDiagram, curry_evalAt, familyValues, cosimplicialDiagram, ← Category.assoc,
    lift_const_familyStrings]

/-- Paper: Complete I.1.6.4.3, p. 46 and I.1.6.3.1, p. 43. **The limit of a family of cosimplicial
discrete commutative algebras.** The cosimplicial diagram of a functor `G` from `C` to cosimplicial
commutative algebras has a limit cone in the coherent functors on the nerve of `C`, and the cone of
underlying objects is a limit cone in the coherent functors to the derived category. Its value at
every object `s` is a limit cone of coherent algebras, whose underlying cone is a limit cone, with
the normalized cochains of `G.obj s` as cone point and their projection as leg at `⦋0⦌`. -/
theorem exists_isLimitCone_familyDiagram :
    ∃ (c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
        (ihom (nerve C)).obj (TotalLoc.derivedAlgebras R).obj)
      (hc : join.inr _ _ ≫ c = familyDiagram R G),
      IsLimitCone c ∧ IsLimitCone (c ≫ (ihom (nerve C)).map (TotalLoc.underlying R)) ∧
        ∀ s : (nerve C) _⦋0⦌, IsLimitCone (c ≫ evalAt s _) ∧
        IsLimitCone ((c ≫ evalAt s _) ≫ TotalLoc.underlying R) ∧
          IsCochainCone R (G.obj (nerveEquiv s)) ((c ≫ evalAt s _) ≫ TotalLoc.underlying R)
            (by rw [← Category.assoc, ← Category.assoc, hc, familyDiagram_evalAt]) := by
  have := (TotalLoc.derivedAlgebras R).property
  obtain ⟨c, hc, hl, h⟩ := exists_isLimitCone_of_evalAt_vertex (familyDiagram R G) fun s ↦ by
    obtain ⟨e, he, hle, -⟩ := exists_isLimitCone_cosimplicialDiagram R (G.obj (nerveEquiv s))
    exact ⟨e, he.trans (familyDiagram_evalAt R G s).symm, hle⟩
  have hu (s : (nerve C) _⦋0⦌) := isLimitCone_underlying R (G.obj (nerveEquiv s)) (h s)
    (by rw [← Category.assoc, hc, familyDiagram_evalAt])
  have := TotalLoc.quasicategory_singleton R
  refine ⟨c, hc, hl, isLimitCone_of_evalAt_vertex fun s ↦ ?_, fun s ↦
    ⟨h s, hu s, isCochainCone_of_isLimitCone R _ (hu s) _⟩⟩
  rw [Category.assoc, map_evalAt, ← Category.assoc]
  exact hu s

end Masullo.Complete.EInfinity.DiscreteResolution
