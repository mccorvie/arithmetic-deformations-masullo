module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsTarget

/-!
# The comparison of the cohomology of the site with the marked cochains

Complete, Theorem II.3.7.1.2, pp. 202–203. The derived extension of scalars `A → Â` of the
cohomology of the site maps to the marked cochains `K_p` by the map `chartMap`, which on strings of
charts is the joint completion at every last vertex. The map is an equivalence modulo `I` and `p`
(`chartMap_fibre`), its finite reductions are the canonical projections of the site
(`chartMap_vertex`), and it commutes with étale restriction (`chartMap_restrict`).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper StringCobar
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section
open Pretriangulated TauCeti

private theorem csc_change {A : Type u} [CommRing A] {W X Y Z : DerivedCategory (ModuleCat.{u+1} A)}
    (e : W ≅ X) (d : Y ≅ Z) {s : X ⟶ Y} {b p : A} (hs : ClosedFibreIso b p s) :
    ClosedFibreIso b p (e.hom ≫ s ≫ d.hom) := by
  obtain ⟨Q, v, w, h, h'⟩ := hs
  refine ⟨Q, d.inv ≫ v, w ≫ e.inv⟦(1 : ℤ)⟧', ?_, h'⟩
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ e d.symm (Iso.refl _) ?_ ?_ ?_)
  all_goals simp

end

section Map

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "M(" f ")" => markedCharts f N k p J
local notation "Orig(" f ")" => Functor.obj (raise Â) (Functor.obj (derivedBaseChange (algebraMap A Â))
  (Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)))
local notation "L(" f ")" => Functor.obj (restrictBase J.prism p) (KpB f N k p J)

include N in
/-- The completed base is flat over the base. -/
theorem completedBase_flat : (algebraMap A Â).Flat := by
  have := N.noetherian
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The map from the cohomology of the site to
its derived extension of scalars is universal among maps to complexes over the completed base, in
the universe above. -/
theorem scalarUnit_universal : UniversalMap (restrictAdicRaised G) (scalarUnit f N k) :=
  universalMap_raise (algebraMap A Â) (completedBase_flat N) _ (UniversalMap.unit _ _)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). Cochains on strings of charts with values in
the marked rings are the underlying complex of `K_p`, over the original base. -/
@[expose] def markedValue [Smooth f] : (stringTotal A).obj (chartStrings (markedModules f N k p J M(f))) ≅
    (restrictAdicRaised G).obj L(f) :=
  restrictedStrings (algebraMap A Â) (markedAdic f N k p J M(f)) ≪≫
    (restrictAdicRaised G).mapIso (markedTotal f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map from the cohomology of the site to the
marked cochains which on strings of charts is the joint completion at every last vertex. -/
theorem chartMap_exists [Smooth f] : ∃ t : Orig(f) ⟶ L(f),
    scalarUnit f N k ≫ (restrictAdicRaised G).map t = (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J M(f))) ≫ (markedValue f N k p J).hom ∧
      ∃ e : Orig(f) ≅ (stringTotal Â).obj
          (chartStrings (origDiagram f N k) ⋙ ModuleCat.extendScalars.{u, u, u + 1} (algebraMap A Â)),
        t = e.hom ≫ (stringTotal Â).map (jointMapAdic f N k p J M(f)) ≫ (markedTotal f N k p J).hom :=
  exists_stringMap (algebraMap A Â) (completedBase_flat N) (D := markedAdic f N k p J M(f))
    (jointMap f N k p J M(f)) (scalarUnit f N k) (scalarUnit_universal f N k) (siteStrings f N k)
    (markedTotal f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map `chartMap_exists`. -/
def chartMap [Smooth f] : Orig(f) ⟶ L(f) := (chartMap_exists f N k p J).choose

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map `chartMap` is the one which on strings
of charts is the joint completion at every last vertex. -/
theorem chartMap_unit [Smooth f] : scalarUnit f N k ≫ (restrictAdicRaised G).map (chartMap f N k p J) =
    (siteStrings f N k).hom ≫ (stringTotal A).map (stringMap (jointMap f N k p J M(f))) ≫
      (markedValue f N k p J).hom :=
  (chartMap_exists f N k p J).choose_spec.1

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map `chartMap` is an equivalence modulo
`I` and `p`. -/
theorem chartMap_fibre [Smooth f] : ClosedFibreIso (algebraMap A Â (UncompletedSiteCompletion.generator N))
    (p.val : Â) (chartMap f N k p J) := by
  obtain ⟨e, he⟩ := (chartMap_exists f N k p J).choose_spec.2
  exact cast (congrArg (ClosedFibreIso _ _) he.symm)
    (csc_change e (markedTotal f N k p J) (jointMapAdic_fibre f N k p J M(f)))

private theorem csc_natural {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C)
    {S S' O O' Z Z' : C} {X X' E E' : D} (x : S ⟶ V.obj X) (x' : S' ⟶ V.obj X') (t : X ⟶ E)
    (t' : X' ⟶ E') (σ : S ⟶ O) (σ' : S' ⟶ O') (j : O ⟶ Z) (j' : O' ⟶ Z') (w : Z ⟶ V.obj E)
    (w' : Z' ⟶ V.obj E') (r : S ⟶ S') (q : X ⟶ X') (r₁ : O ⟶ O') (r₂ : Z ⟶ Z') (r₃ : E ⟶ E')
    (h : x ≫ V.map t = σ ≫ j ≫ w) (h' : x' ≫ V.map t' = σ' ≫ j' ≫ w')
    (h₀ : x ≫ V.map q = r ≫ x') (h₁ : σ ≫ r₁ = r ≫ σ') (h₂ : j ≫ r₂ = r₁ ≫ j')
    (h₃ : w ≫ V.map r₃ = r₂ ≫ w') : x ≫ V.map (t ≫ r₃) = x ≫ V.map (q ≫ t') := by
  rw [V.map_comp, V.map_comp, reassoc_of% h, h₃, reassoc_of% h₂, reassoc_of% h₁, reassoc_of% h₀, h']

private theorem csc_square {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C) {Z Z' : C}
    {T T' E E' : D} (r : Z ⟶ V.obj T) (r' : Z' ⟶ V.obj T') (m : T ⟶ E) (m' : T' ⟶ E') (q : E ⟶ E')
    (s : T ⟶ T') (z : Z ⟶ Z') (y : V.obj E ⟶ V.obj E') (h : m ≫ q = s ≫ m')
    (h' : r ≫ V.map s = z ≫ r') (hy : V.map q = y := by rfl) :
    (r ≫ V.map m) ≫ y = z ≫ r' ≫ V.map m' := by
  rw [← hy, Category.assoc, ← V.map_comp, h, V.map_comp, reassoc_of% h']

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The comparison `markedValue` commutes with
étale restriction. -/
theorem markedValue_restrict [Smooth f] :
    let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
    let r := (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose
    (markedValue f N k p J).hom ≫ (restrictAdicRaised G).map ((restrictBase J.prism p).map
        ((total (CompletedBase J.prism p)).map r)) =
      (stringTotal A).map (stringPull ((restrictChart π f).prod (𝟭 SimplexCategory))
        (markedRestriction π f N k p J M(f) M(π ≫ f))) ≫ (markedValue (π ≫ f) N k p J).hom := by
  intro ρ r
  have h := markedTotal_restrict π f N k p J
  have h' := restrictedStrings_pull (algebraMap A Â) (D := markedAdic f N k p J M(f))
    (D' := markedAdic (π ≫ f) N k p J M(π ≫ f)) ((restrictChart π f).prod (𝟭 SimplexCategory))
    (markedAdicRestriction π f N k p J M(f) M(π ≫ f))
  exact csc_square (restrictAdicRaised G) _ _ _ _ _ _ _ _ h h'

private theorem csc_vertex {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C) {Z W : C}
    {T E F : D} (r : Z ⟶ V.obj T) (m : T ⟶ E) (c : E ⟶ F) (v : T ⟶ F) (s : V.obj F ⟶ W) (z : Z ⟶ W)
    (h : m ≫ c = v) (h' : r ≫ V.map v ≫ s = z) : (r ≫ V.map m) ≫ V.map c ≫ s = z := by
  rw [Category.assoc, ← V.map_comp_assoc, h, h']

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The comparison `markedValue` commutes with
the projections to the marked rings. -/
theorem markedValue_vertex [Smooth f] (i : Masullo.PartII.Chapter2.Chart f × SimplexCategory) :
    (markedValue f N k p J).hom ≫ (restrictAdicRaised G).map
        ((restrictBase J.prism p).map (chartValue f N k p J i) ≫
          ((ModuleCat.restrictScalars.{u + 1}
            (toCompletedBase J.prism p)).mapDerivedCategorySingleFunctor 0).hom.app _) ≫
      ((ModuleCat.restrictScalars.{u + 1} (algebraMap A Â)).mapDerivedCategorySingleFunctor
        0).hom.app _ = stringVertex (markedModules f N k p J M(f)) i :=
  csc_vertex (restrictAdicRaised G) _ _ _ _ _ _ (markedTotal_vertex f N k p J i)
    (restrictedStrings_vertex (algebraMap A Â) (D := markedAdic f N k p J M(f)) i)

private theorem csc_finite {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C)
    {S O Z P P' Q W : C} {X E F : D} (x : S ⟶ V.obj X) (t : X ⟶ E) (σ : S ⟶ O) (j : O ⟶ Z)
    (w : Z ⟶ V.obj E) (c : E ⟶ F) (s : V.obj F ⟶ P) (d : P ⟶ Q) (z : Z ⟶ P) (o : O ⟶ W) (l : W ⟶ P')
    (q : P' ⟶ Q) (r : S ⟶ P') (h : x ≫ V.map t = σ ≫ j ≫ w) (h₁ : w ≫ V.map c ≫ s = z)
    (h₂ : j ≫ z ≫ d = o ≫ l ≫ q) (h₃ : σ ≫ o ≫ l = r) :
    x ≫ V.map (t ≫ c) ≫ s ≫ d = r ≫ q := by
  rw [V.map_comp, Category.assoc, reassoc_of% h, reassoc_of% h₁, h₂, ← h₃]
  simp only [Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. At every chart, simplicial degree and joint
precision `m`, the composite of `chartMap` with the reduction of the marked ring is the canonical
projection of the cohomology of the site to the factorial order `(m + 1) p` followed by reduction. -/
theorem chartMap_vertex [Smooth f] (i : Masullo.PartII.Chapter2.Chart f × SimplexCategory) (m : ℕ) :
    let a := chartReduction f N k p J M(f) i m
    scalarUnit f N k ≫ (restrictAdicRaised G).map (chartMap f N k p J ≫
        (restrictBase J.prism p).map (chartValue f N k p J i) ≫
          ((ModuleCat.restrictScalars.{u + 1}
            (toCompletedBase J.prism p)).mapDerivedCategorySingleFunctor 0).hom.app _) ≫
      ((ModuleCat.restrictScalars.{u + 1} (algebraMap A Â)).mapDerivedCategorySingleFunctor
        0).hom.app _ ≫ (DerivedCategory.singleFunctor _ 0).map a.d =
      raisedProjection f N k (i, OrderDual.toDual (chartOrder p m)) ≫
        (DerivedCategory.singleFunctor _ 0).map a.q :=
  csc_finite (restrictAdicRaised G) _ _ _ _ _ _ _ _ _ _ _ _ _ (chartMap_unit f N k p J)
    (markedValue_vertex f N k p J i) (jointMap_vertex f N k p J M(f) i m)
    (siteStrings_vertex f N k i (chartOrder p m))

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map `chartMap` commutes with étale
restriction. -/
theorem chartMap_restrict [Smooth f] :
    let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
    let r := (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose
    chartMap f N k p J ≫ (restrictBase J.prism p).map ((total (CompletedBase J.prism p)).map r) =
      (raise Â).map ((derivedBaseChange (algebraMap A Â)).map
        (DerivedCategory.Plus.ι.map (siteRestriction π f N k))) ≫ chartMap (π ≫ f) N k p J := by
  intro ρ r
  refine (scalarUnit_universal f N k).ext ?_
  exact csc_natural (restrictAdicRaised G) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (chartMap_unit f N k p J) (chartMap_unit (π ≫ f) N k p J) (scalarUnit_restrict π f N k)
    (siteStrings_restrict π f N k)
    (stringMap_pull _ _ _ _ _ (jointMap_restrict π f N k p J M(f) M(π ≫ f)))
    (markedValue_restrict π f N k p J)

end Map

end Masullo.ADIV.PrimewiseComparisonUncompleted
