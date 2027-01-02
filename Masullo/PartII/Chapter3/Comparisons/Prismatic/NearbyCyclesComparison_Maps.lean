module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Criterion

/-!
# The two sheaf-level maps of the nearby cycles comparison

Complete, Theorem II.3.8.4.1, pp. 211–212; BS, arXiv:1905.08229v4, Theorem 9.1. There are two
different maps, on two different sites.

* `analyticUnit` lives on the analytic étale site. It starts at the constant sheaf `ℤ/pʳ` and ends
  at the analytic realization of the fixed points, which is taken after derived arc descent.
* `fixedDescent` lives on the formal étale site. It starts at the sheafified fixed points and ends
  at the derived direct image of their analytic realization.

For each we give a necessary and sufficient local criterion on a dense family of charts of its own
site. The prism is an arbitrary bounded prism in these statements. In particular `p` may be nonzero
in the residue ring, and nothing is deduced from the vanishing in the crystalline case.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti NearbyCriterion
attribute [local instance] HasDerivedCategory.standard

universe u

private theorem isIso_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) (hf : IsIso (F.map f)) (hg : IsIso (F.map g)) : IsIso (F.map (f ≫ g)) := by
  rw [F.map_comp]
  infer_instance

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- The unit of derived arc descent on complexes of presheaves of formal models. -/
@[expose] def arcUnit : 𝟭 _ ⟶ arcSections X :=
  (derivedReflection (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})).unit

/-- The unit of the derived adjunction between analytic pullback and sections on generic fibres. -/
@[expose] def genericUnit :
    𝟭 _ ⟶ (analyticPull X).mapDerivedCategory ⋙ (genericSections X).rightDerivedFunctor :=
  (derivedReflection (genericAdj X)).unit

/-- Derived arc descent inverts a map exactly when its arc sheafification is invertible. -/
theorem arcSections_isIso_iff {K K' : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})}
    (f : K ⟶ K') : IsIso ((arcSections X).map f) ↔
      IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map f) := by
  let a := sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1}
  let b := derivedReflection a
  have hc (Y) : IsIso (b.counit.app Y) := derivedReflection_counit a Y
  have hc' : IsIso b.counit := NatIso.isIso_of_isIso_app _
  let R := (sheafToPresheaf (nearbyArc X) AddCommGrpCat.{u+1}).rightDerivedFunctor
  let L := (presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory
  have hR : R.FullyFaithful := b.fullyFaithfulROfIsIsoCounit
  constructor
  · intro h
    have : IsIso (R.map (L.map f)) := h
    exact hR.isIso_of_isIso_map (L.map f)
  · intro h
    exact (Functor.map_isIso R (L.map f) : IsIso (R.map (L.map f)))

/-- The local form of an isomorphism after analytic pullback. The charts are evaluated through
their plus rings, considered as formal models over `X`. -/
theorem analyticPull_isIso_iff {S : AdicEt (eta X) → Prop} (hS : IsDense (JAdic (eta X)) S)
    {K K' : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})} (f : K ⟶ K') :
    IsIso ((analyticPull X).mapDerivedCategory.map f) ↔
      ∀ n : ℤ, LocallyBijectiveOn (JAdic (eta X)) S (Functor.whiskerLeft
        (adicModel X ⋙ AsSmall.up).op ((DerivedCategory.homologyFunctor _ n).map f)) := by
  rw [exact_map_isIso_iff]
  exact forall_congr' fun n => sheafify_isIso_iff hS _

/-- The local form of an isomorphism after restriction to formal étale charts. -/
theorem formalSheaf_isIso_iff {S : FormalEt X → Prop} (hS : IsDense (JEt X) S)
    {K K' : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})} (f : K ⟶ K') :
    IsIso ((formalSheaf X).mapDerivedCategory.map f) ↔
      ∀ n : ℤ, LocallyBijectiveOn (JEt X) S (Functor.whiskerLeft (formalModel X).op
        ((DerivedCategory.homologyFunctor _ n).map f)) := by
  rw [exact_map_isIso_iff]
  exact forall_congr' fun n => sheafify_isIso_iff hS _

section Unit

variable (P) (X : PadicFormalTarget P)

/-- The map of complexes of presheaves on formal models which induces the analytic unit: first
the constant section, then derived arc descent. -/
@[expose] def analyticPremap (r : ℕ+) :
    (DerivedCategory.singleFunctor _ 0).obj
        ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ r.val)))) ⟶
      (arcSections X).obj (DerivedCategory.Q.obj (fixedPresheaf P X r)) :=
  fixedUnit P X r ≫ (arcUnit X).app _

/-- The two orders of the constant section and arc descent agree. -/
theorem analyticPremap_eq (r : ℕ+) :
    analyticPremap P X r = (arcUnit X).app _ ≫ (arcSections X).map (fixedUnit P X r) :=
  (arcUnit X).naturality (fixedUnit P X r)

/-- The analytic unit is the analytic pullback of the map above, up to the canonical description
of the constant sheaf. -/
theorem analyticUnit_eq (r : ℕ+) :
    analyticUnit P X r =
      ((analyticPull X).mapDerivedCategorySingleFunctor 0).inv.app _ ≫
        (analyticPull X).mapDerivedCategory.map (analyticPremap P X r) := by
  rw [analyticPremap_eq, Functor.map_comp]
  rfl

theorem analyticUnit_isIso_iff_premap (r : ℕ+) : IsIso (analyticUnit P X r) ↔
    IsIso ((analyticPull X).mapDerivedCategory.map (analyticPremap P X r)) := by
  rw [analyticUnit_eq]
  exact isIso_comp_left_iff
    (((analyticPull X).mapDerivedCategorySingleFunctor 0).symm.app _).hom _

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Local criterion for the map (a), from the constant
sheaf to the analytic realization. It is tested on a dense family of affinoid charts, in all
degrees, on the presheaves obtained after derived arc descent. -/
theorem analyticUnit_isIso_iff {S : AdicEt (eta X) → Prop} (hS : IsDense (JAdic (eta X)) S)
    (r : ℕ+) : IsIso (analyticUnit P X r) ↔
      ∀ n : ℤ, LocallyBijectiveOn (JAdic (eta X)) S (Functor.whiskerLeft
        (adicModel X ⋙ AsSmall.up).op
          ((DerivedCategory.homologyFunctor _ n).map (analyticPremap P X r))) :=
  (analyticUnit_isIso_iff_premap P X r).trans (analyticPull_isIso_iff X hS _)

/-- The two independent parts of map (a). The first concerns constant coefficients alone: their
derived arc descent does not change the analytic étale sheaf. The second concerns the fixed points
after arc sheafification, where one may test on perfectoid models. -/
theorem analyticUnit_isIso_of (r : ℕ+)
    (hc : IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
      ((DerivedCategory.singleFunctor _ 0).obj
        ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ r.val))))))))
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r))) : IsIso (analyticUnit P X r) := by
  have := (arcSections_isIso_iff X _).mpr hf
  rw [analyticUnit_isIso_iff_premap, analyticPremap_eq, Functor.map_comp]
  infer_instance

/-- Given the calculation of the fixed points on the arc site, map (a) is invertible exactly when
the constants satisfy the arc comparison. -/
theorem analyticUnit_isIso_iff_constants (r : ℕ+)
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r))) : IsIso (analyticUnit P X r) ↔
      IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
        ((DerivedCategory.singleFunctor _ 0).obj
          ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ r.val))))))) := by
  have := (arcSections_isIso_iff X _).mpr hf
  rw [analyticUnit_isIso_iff_premap, analyticPremap_eq, Functor.map_comp]
  exact isIso_comp_right_iff _ _

/-- The second part of map (a), tested on a dense family of models for the arc topology. -/
theorem arc_fixedUnit_isIso_iff {S : AsSmall.{u+1} (Over X) → Prop} (hS : IsDense (nearbyArc X) S)
    (r : ℕ+) :
    IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r)) ↔ ∀ n : ℤ, LocallyBijectiveOn (nearbyArc X) S
        ((DerivedCategory.homologyFunctor _ n).map (fixedUnit P X r)) :=
  derived_sheafify_isIso_iff hS _

end Unit

section Descent

variable (P) (X : PadicFormalTarget P)

/-- The map of complexes of presheaves on formal models which induces the restriction map. -/
@[expose] def descentPremap (K : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})) :
    K ⟶ (genericSections X).rightDerivedFunctor.obj ((analyticRealization X).obj K) :=
  (arcUnit X).app K ≫ (genericUnit X).app ((arcSections X).obj K)

theorem nearbyRestriction_eq (K : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})) :
    (nearbyRestriction X).app K = (formalSheaf X).mapDerivedCategory.map (descentPremap P X K) := by
  rfl

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Local criterion for the map (b), from the fixed
points to the direct image of their analytic realization. It is tested on a dense family of
formal étale charts, where the target is computed by derived sections on the generic fibre. -/
theorem fixedDescent_isIso_iff {S : FormalEt X → Prop} (hS : IsDense (JEt X) S)
    (hs : SmoothPadic P X) (r : ℕ+) (o : P.obj.prism.Orientation) :
    IsIso (fixedDescent P X hs r o) ↔
      ∀ n : ℤ, LocallyBijectiveOn (JEt X) S (Functor.whiskerLeft (formalModel X).op
        ((DerivedCategory.homologyFunctor _ n).map
          (descentPremap P X (DerivedCategory.Q.obj (fixedPresheaf P X r))))) :=
  formalSheaf_isIso_iff X hS _

/-- The two parts of map (b): arc descent of the fixed points on formal étale charts, and the
comparison of arc sections with the derived sections on the generic fibre. -/
theorem fixedDescent_isIso_of (hs : SmoothPadic P X) (r : ℕ+) (o : P.obj.prism.Orientation)
    (ha : IsIso ((formalSheaf X).mapDerivedCategory.map
      ((arcUnit X).app (DerivedCategory.Q.obj (fixedPresheaf P X r)))))
    (hg : IsIso ((formalSheaf X).mapDerivedCategory.map ((genericUnit X).app
      ((arcSections X).obj (DerivedCategory.Q.obj (fixedPresheaf P X r)))))) :
    IsIso (fixedDescent P X hs r o) := by
  exact isIso_map_comp (formalSheaf X).mapDerivedCategory ((arcUnit X).app _)
    ((genericUnit X).app _) ha hg

/-- The square relating the two maps. Starting from the constant section on formal étale charts,
one may first enter the fixed points and then restrict, or restrict the constants and then apply
the direct image of the realization of the constant section. -/
theorem fixedUnit_descent (hs : SmoothPadic P X) (r : ℕ+) (o : P.obj.prism.Orientation) :
    (formalSheaf X).mapDerivedCategory.map (fixedUnit P X r) ≫ fixedDescent P X hs r o =
      (nearbyRestriction X).app _ ≫
        (RmuStar X).map ((analyticRealization X).map (fixedUnit P X r)) :=
  (nearbyRestriction X).naturality (fixedUnit P X r)

end Descent

section Comparison

variable (P)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For every perfect target, in any characteristic, the
comparison of nearby cycles with the fixed points is an isomorphism exactly when the direct image
of map (a) is one. The descent of map (b) is a hypothesis. -/
theorem bsNearbyMap_isIso_iff (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (X : PadicFormalTarget P) (hs : SmoothPadic P X)
    (r : ℕ+) [IsIso (fixedDescent P X hs r o)] :
    IsIso (bsNearbyMap P hp hR o X hs r) ↔ IsIso ((RmuStar X).map (analyticUnit P X r)) := by
  rw [← bsNearbyMap_descend P hp hR o X hs r]
  exact (isIso_comp_right_iff _ _).symm

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The comparison of sheaves follows from local
bijectivity of the two maps, each tested on charts of its own site. The perfect prism is arbitrary. -/
theorem bsNearbyMap_isIso_of_charts (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (X : PadicFormalTarget P) (hs : SmoothPadic P X) (r : ℕ+)
    {S : AdicEt (eta X) → Prop} (hS : IsDense (JAdic (eta X)) S)
    {S' : FormalEt X → Prop} (hS' : IsDense (JEt X) S')
    (ha : ∀ n : ℤ, LocallyBijectiveOn (JAdic (eta X)) S (Functor.whiskerLeft
      (adicModel X ⋙ AsSmall.up).op
        ((DerivedCategory.homologyFunctor _ n).map (analyticPremap P X r))))
    (hb : ∀ n : ℤ, LocallyBijectiveOn (JEt X) S' (Functor.whiskerLeft (formalModel X).op
      ((DerivedCategory.homologyFunctor _ n).map
        (descentPremap P X (DerivedCategory.Q.obj (fixedPresheaf P X r)))))) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) := by
  have h := (fixedDescent_isIso_iff P X hS' hs r o).mpr hb
  have := (analyticUnit_isIso_iff P X hS r).mpr ha
  exact ⟨h, (bsNearbyMap_isIso_iff P hp hR o X hs r).mpr inferInstance⟩

end Comparison

end Masullo.Foundations.PrismaticSite
