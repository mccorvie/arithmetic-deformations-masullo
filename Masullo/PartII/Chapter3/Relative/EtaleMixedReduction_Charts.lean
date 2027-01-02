module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction

/-!
# The reduction for one fibre chart

Complete, Part II, proof of Theorem II.3.5.2.2, p. 189: "derived reduction commutes [...] with
totalization in `b`". For one fibre chart `(W, Q)` the natural map

`Tot_b D^{a,b}_{U,V;W,Q} ⊗ᴸ_A A₀ → Tot_b lim_r L/(r! H^{[r]})`

is an isomorphism (`chartComparison_isIso`). It is natural for the restriction of `W` and the
enlargement of `Q` (`chartComparison_naturality`), and comes from the same map of diagrams as
`reductionComparison`. No choice is made for the single charts.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2

universe u v

attribute [local instance] HasDerivedCategory.standard

section Generic

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S] {ρ : R →+* S}

/-- The map `scalarQ` is natural in both complexes. -/
theorem scalarQ_naturality {K K' : CochainComplex (ModuleCat.{u} R) ℤ}
    {L L' : CochainComplex (ModuleCat.{u} S) ℤ}
    (s : K ⟶ ((ModuleCat.restrictScalars.{u} ρ).mapHomologicalComplex (.up ℤ)).obj L)
    (s' : K' ⟶ ((ModuleCat.restrictScalars.{u} ρ).mapHomologicalComplex (.up ℤ)).obj L')
    (u : K ⟶ K') (v : L ⟶ L')
    (h : u ≫ s' = s ≫ ((ModuleCat.restrictScalars.{u} ρ).mapHomologicalComplex (.up ℤ)).map v) :
    DerivedCategory.Q.map u ≫ scalarQ ρ s' = scalarQ ρ s ≫
      (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategory.map (DerivedCategory.Q.map v) := by
  have n := (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryFactors.inv.naturality v
  have h' := congrArg DerivedCategory.Q.map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  unfold scalarQ
  rw [← Category.assoc, h', Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) n

/-- A map of complexes which satisfies `ReducesModulo` gives a derived reduction. -/
theorem ReducesModulo.isDerivedReduction {α : A →+* R} {I : Ideal A}
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {L : CochainComplex (ModuleCat.{u} S) ℤ}
    (c : K ⟶ ((ModuleCat.restrictScalars.{u} ρ).mapHomologicalComplex (.up ℤ)).obj L)
    (h : ReducesModulo α I c) : IsDerivedReduction α I ρ (scalarQ ρ c) :=
  ⟨K, L, c, Iso.refl _, Iso.refl _, (Category.id_comp _).trans ((congrArg (_ ≫ ·)
    (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm, h⟩

variable {K : Type v} [Category.{u} K]
variable {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {L' : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)}

/-- The value at one index of a map over `ρ` of complexes of diagrams. -/
@[expose] def evaluateChange (s : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ρ K).mapCochainComplexPlus.obj L') (W : K) :
    L.obj.asFunctor.obj W ⟶ ((ModuleCat.restrictScalars.{u} ρ).mapHomologicalComplex (.up ℤ)).obj
      (L'.obj.asFunctor.obj W) where
  f n := (s.hom.f n).app W
  comm' i j h := NatTrans.congr_app (s.hom.comm' i j h) W

variable (s : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
  (restrictDiagram ρ K).mapCochainComplexPlus.obj L')

/-- The map `evaluateChange` is natural in the index. -/
theorem evaluateChange_naturality {W W' : K} (h : W ⟶ W') :
    L.obj.asFunctor.map h ≫ evaluateChange s W' = evaluateChange s W ≫
      ((ModuleCat.restrictScalars.{u} ρ).mapHomologicalComplex (.up ℤ)).map
        (L'.obj.asFunctor.map h) :=
  HomologicalComplex.hom_ext _ _ fun n => (s.hom.f n).naturality h

/-- If a map of complexes of diagrams satisfies `ReducesModulo`, so do its values. -/
theorem evaluateChange_reducesModulo {α : A →+* R} {I : Ideal A} (h : ReducesModulo α I s.hom)
    (W : K) : ReducesModulo α I (evaluateChange s W) :=
  h.map ((evaluation K (ModuleCat.{u} R)).obj W) α (fun _ _ => rfl)
    (fun _ => inferInstance) (fun _ _ _ => inferInstance)

end Generic

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable {C : Chart g} (a : SimplexCategory) (W : Chart (fibreStructure f C))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The totalization `Tot_b D^{a,b}_{U,V;W,Q}` of one
fibre chart. -/
@[expose] def chartTotalization : CochainComplex (ModuleCat.{u} (baseRing N k C a)) ℤ :=
  (relativeTotalization f N k C a).obj.asFunctor.obj W

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The totalization `Tot_b lim_r L/(r! H^{[r]})` of one
fibre chart. -/
@[expose] def specialChartTotalization : CochainComplex (ModuleCat.{u} (specialRing f C a)) ℤ :=
  (specialTotalization f C a).obj.asFunctor.obj W

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of diagrams of totalizations given by the
reduction of the rings at all orders. -/
@[expose] def totalizationReduction :
    (pullDiagram (𝟭 _) (baseRing N k C a)).mapCochainComplexPlus.obj (relativeTotalization f N k C a) ⟶
      (restrictDiagram (specialRingMap f N k C a).hom.toRingHom
        (Chart (fibreStructure f C))).mapCochainComplexPlus.obj (specialTotalization f C a) :=
  ((specialReduction g f N k).change C a).cochains

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The reduction of the totalization of one fibre chart,
over `D_c → D̂`. -/
@[expose] def chartReduction : chartTotalization f N k a W ⟶
    ((ModuleCat.restrictScalars.{u} (specialRingMap f N k C a).hom.toRingHom).mapHomologicalComplex
      (.up ℤ)).obj (specialChartTotalization f a W) :=
  evaluateChange (totalizationReduction f N k a) W

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The natural map
`Tot_b D^{a,b}_{U,V;W,Q} ⊗ᴸ_A A₀ → Tot_b lim_r L/(r! H^{[r]})` for one fibre chart `(W, Q)`. -/
@[expose] def chartComparison :
    (totalDerivedExtensionScalars.{u, u, 0} (Ideal.Quotient.mk G.I)).functor.obj
        ((ModuleCat.restrictScalars.{u} (algebraMap A (baseRing N k C a))).mapDerivedCategory.obj
          (DerivedCategory.Q.obj (chartTotalization f N k a W))) ⟶
      (ModuleCat.restrictScalars.{u} (specialScalars f C a)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj (specialChartTotalization f a W)) :=
  squareTranspose _ _ _ _ (specialRingMap_scalars f N k C a) (scalarQ _ (chartReduction f N k a W))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Derived reduction commutes with totalization in `b`, for
every fibre chart `(W, Q)`. -/
theorem chartComparison_isIso (hG : G.IsICrystalline) : IsIso (chartComparison f N k a W) := by
  refine IsDerivedReduction.isIso_squareTranspose _ Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact (evaluateChange_reducesModulo (totalizationReduction f N k a)
    (totalization_reducesModulo f N k C a hG) W).isDerivedReduction

variable {W} {W' : Chart (fibreStructure f C)}

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The comparison for one chart is natural for the
restriction of `W` and the enlargement of `Q`. -/
theorem chartComparison_naturality (h : W ⟶ W') :
    (totalDerivedExtensionScalars.{u, u, 0} (Ideal.Quotient.mk G.I)).functor.map
        ((ModuleCat.restrictScalars.{u} (algebraMap A (baseRing N k C a))).mapDerivedCategory.map
          (DerivedCategory.Q.map ((relativeTotalization f N k C a).obj.asFunctor.map h))) ≫
        chartComparison f N k a W' =
      chartComparison f N k a W ≫
        (ModuleCat.restrictScalars.{u} (specialScalars f C a)).mapDerivedCategory.map
          (DerivedCategory.Q.map ((specialTotalization f C a).obj.asFunctor.map h)) :=
  squareTranspose_naturality _ _ _ _ _ _ _ _ _ (scalarQ_naturality _ _ _ _
    (evaluateChange_naturality (totalizationReduction f N k a) h))

end Masullo.PartII.Chapter3.EtaleMixed
