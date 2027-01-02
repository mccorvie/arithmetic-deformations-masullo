module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Coefficients
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Unit

/-!
# The comparison as a natural isomorphism on charts with nerves

Complete, Theorem II.3.8.4.1, p. 211. A map of models over `X` always lifts to a map of nerves, and
the restriction it induces in the derived category does not depend on the lift. Hence the fibres of
`1 - ψ` on the alternating complexes form a functor on models with nerves, and `chartComparison` is
an isomorphism of functors.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyTotal NearbyCech
open TauCeti

section Lifts

variable {C : Type (u + 1)} [SmallCategory C] {N : SimplexCategory ⥤ C}

/-- A nerve maps to every cosimplicial object. -/
theorem nonempty_nerveMap (hN : IsNerve N) (G : SimplexCategory ⥤ C) : Nonempty (N ⟶ G) := by
  obtain ⟨a⟩ := hN.weak (G.obj ⦋0⦌)
  choose g hg hu using fun n => hN.glue n (G.obj n) fun i => a ≫ G.map (vertex n i)
  refine ⟨{ app := g, naturality := fun m n θ => ?_ }⟩
  obtain ⟨t, -, ht⟩ := hN.glue m (G.obj n) fun i => a ≫ G.map (vertex n (θ.toOrderHom i))
  refine (ht _ fun i => ?_).trans (ht _ fun i => ?_).symm
  · rw [← Category.assoc, ← N.map_comp, vertex_comp, hg]
  · rw [← Category.assoc, hg, Category.assoc, ← G.map_comp, vertex_comp]

end Lifts

section Transport

variable {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) (o : C → D)
  (m : ∀ {V W : C}, (V ⟶ W) → (o V ⟶ o W)) (e : ∀ V, G.obj V ≅ o V)

/-- Maps which correspond to the maps of a functor under given isomorphisms form a functor. -/
@[expose] def transportFunctor
    (h : ∀ {V W : C} (f : V ⟶ W), G.map f ≫ (e W).hom = (e V).hom ≫ m f) : C ⥤ D where
  obj := o
  map := m
  map_id V := by
    rw [← cancel_epi (e V).hom, ← h, G.map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    rw [← cancel_epi (e _).hom, ← h, G.map_comp, Category.assoc, h g, ← Category.assoc, h f,
      Category.assoc]

end Transport

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

section Independence

variable {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V)
  {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
  {N' : SimplexCategory ⥤ (Site P (ULift.down V').left)ᵒᵖ}

/-- In the derived category, restriction between charts with nerves depends only on the map of
models. -/
theorem cechFibreRestriction_independent (hp : DeltaRing.IsPerfect p P.obj.carrier) (hN : IsNerve N)
    (hN' : IsNerve N') (α β : N ⟶ N' ⋙ (siteMap f.down.left).op) (r : ℕ+) :
    DerivedCategory.Q.map (cechFibreRestriction P X f α r) =
      DerivedCategory.Q.map (cechFibreRestriction P X f β r) := by
  rw [← cancel_epi (chartComparison P X hp V hN r).hom, ← chartComparison_natural P X f α hp hN hN' r,
    ← chartComparison_natural P X f β hp hN hN' r]

end Independence

/-- A model over `X` together with a nerve of its tests. -/
structure NerveChart where
  /-- The model over `X`. -/
  model : AsSmall.{u+1} (Over X)
  /-- The nerve of its tests. -/
  nerve : SimplexCategory ⥤ (Site P (ULift.down model).left)ᵒᵖ
  /-- The nerve condition. -/
  isNerve : IsNerve nerve

/-- Maps of charts are maps of the underlying models. -/
instance instNerveChartCategory : Category (NerveChart P X) :=
  inferInstanceAs (Category (InducedCategory (AsSmall.{u+1} (Over X)) NerveChart.model))

/-- The underlying model of a chart. -/
@[expose] def chartModels : NerveChart P X ⥤ AsSmall.{u+1} (Over X) := inducedFunctor _

/-- The values of the presheaf of fixed points, as a functor to the derived category. -/
@[expose] def presheafValues (r : ℕ+) :
    (AsSmall.{u+1} (Over X))ᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{u+1} where
  obj V := DerivedCategory.Q.obj (presheafValue P X V.unop r)
  map f := DerivedCategory.Q.map (presheafRestriction P X f.unop r)
  map_id V := by
    refine Eq.trans (congrArg DerivedCategory.Q.map ?_) (DerivedCategory.Q.map_id _)
    exact HomologicalComplex.hom_ext _ _ fun n => ((fixedPresheaf P X r).X n).map_id V
  map_comp f g := by
    refine Eq.trans (congrArg DerivedCategory.Q.map ?_) (DerivedCategory.Q.map_comp _ _)
    exact HomologicalComplex.hom_ext _ _ fun n => ((fixedPresheaf P X r).X n).map_comp f g

/-- A lift of a map of models to the nerves. -/
@[expose] def nerveLift {V V' : NerveChart P X} (f : V' ⟶ V) :
    V.nerve ⟶ V'.nerve ⋙ (siteMap ((chartModels P X).map f).down.left).op :=
  (nonempty_nerveMap V.isNerve _).some

/-- The comparison commutes with the chosen lifts of maps of models. -/
theorem chartComparison_lift (hp : DeltaRing.IsPerfect p P.obj.carrier) (r : ℕ+)
    {V W : (NerveChart P X)ᵒᵖ} (f : V ⟶ W) :
    ((chartModels P X).op ⋙ presheafValues P X r).map f ≫
        (chartComparison P X hp W.unop.model W.unop.isNerve r).hom =
      (chartComparison P X hp V.unop.model V.unop.isNerve r).hom ≫
        DerivedCategory.Q.map (cechFibreRestriction P X ((chartModels P X).map f.unop)
          (nerveLift P X f.unop) r) :=
  chartComparison_natural P X ((chartModels P X).map f.unop) (nerveLift P X f.unop) hp
    V.unop.isNerve W.unop.isNerve r

/-- The fibres of `1 - ψ` on the alternating complexes of all charts with nerves, as a functor to
the derived category. -/
@[expose] def cechValues (hp : DeltaRing.IsPerfect p P.obj.carrier) (r : ℕ+) :
    (NerveChart P X)ᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{u+1} :=
  transportFunctor ((chartModels P X).op ⋙ presheafValues P X r)
    (fun V => DerivedCategory.Q.obj (cechFibre P X V.unop.model V.unop.nerve r))
    (fun f => DerivedCategory.Q.map (cechFibreRestriction P X ((chartModels P X).map f.unop)
      (nerveLift P X f.unop) r))
    (fun V => chartComparison P X hp V.unop.model V.unop.isNerve r)
    (fun f => chartComparison_lift P X hp r f)

/-- Every lift of a map of models to the nerves computes the maps of `cechValues`. -/
theorem cechValues_map (hp : DeltaRing.IsPerfect p P.obj.carrier) (r : ℕ+) {V W : (NerveChart P X)ᵒᵖ}
    (f : V ⟶ W) (α : V.unop.nerve ⟶ W.unop.nerve ⋙ (siteMap ((chartModels P X).map f.unop).down.left).op) :
    (cechValues P X hp r).map f =
      DerivedCategory.Q.map (cechFibreRestriction P X ((chartModels P X).map f.unop) α r) :=
  cechFibreRestriction_independent P X ((chartModels P X).map f.unop) hp V.unop.isNerve W.unop.isNerve
    _ α r

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The value of the sheaf-level fixed points is
isomorphic to the fibre of `1 - ψ` on the alternating complexes, as functors on all models over `X`
with a nerve. -/
@[expose] def chartComparisonNat (hp : DeltaRing.IsPerfect p P.obj.carrier) (r : ℕ+) :
    (chartModels P X).op ⋙ presheafValues P X r ≅ cechValues P X hp r :=
  NatIso.ofComponents (fun V => chartComparison P X hp V.unop.model V.unop.isNerve r) fun f =>
    chartComparison_lift P X hp r f

end Masullo.Foundations.PrismaticSite.NearbyRoof
