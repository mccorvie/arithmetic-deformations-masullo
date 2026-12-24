module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Diagrams
public import StacksFrontier.Homology.DerivedComplete.CechReflection
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
# Generic tools for the coherent Taylor–period comparison

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104. Four general facts
used to assemble the coherent comparison on a simultaneous labelled system.

* A functor on a partial order is determined by its values on strict
  inequalities, once these compose. This avoids identity lemmas for
  substitutions.
* A morphism in the derived category of diagrams is an isomorphism as soon
  as each derived evaluation is one.
* Along a flat ring map the valuewise derived extension of scalars of
  diagrams is computed on the complexes themselves.
* A valuewise derived functor which commutes with derived evaluation
  detects isomorphisms after evaluation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

/-! ### Functors on a partial order from strict inequalities -/

section Strict

variable {I : Type*} [PartialOrder I] {C : Type*} [Category* C]
  (X : I → C) (m : ∀ {i j : I}, (i ⟶ j) → (X i ⟶ X j))

open Classical in
/-- Use the given map on strict inequalities and the identity on the diagonal. -/
@[expose] def strictMap {i j : I} (f : i ⟶ j) : X i ⟶ X j :=
  if h : i = j then eqToHom (congrArg X h) else m f

theorem strictMap_self {i : I} (f : i ⟶ i) : strictMap X m f = 𝟙 _ := by
  rw [strictMap, dite_eq_left_of_eq_true (eq_true rfl), eqToHom_refl]

theorem strictMap_of_ne {i j : I} (f : i ⟶ j) (h : i ≠ j) : strictMap X m f = m f := by
  rw [strictMap, dite_eq_right_of_eq_false (eq_false h)]

variable {X m} in
private theorem ne_of_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (hij : i ≠ j) : i ≠ k := by
  rintro rfl
  exact hij (le_antisymm (leOfHom f) (leOfHom g))

/-- A functor on a partial order with prescribed maps on strict inequalities. -/
@[expose] def ofStrict
    (hm : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), i ≠ j → j ≠ k → m (f ≫ g) = m f ≫ m g) :
    I ⥤ C where
  obj := X
  map := strictMap X m
  map_id i := strictMap_self X m (𝟙 i)
  map_comp {i j k} f g := by
    by_cases hij : i = j
    · subst hij
      rw [Subsingleton.elim f (𝟙 i), Category.id_comp, strictMap_self, Category.id_comp]
    by_cases hjk : j = k
    · subst hjk
      rw [Subsingleton.elim g (𝟙 j), Category.comp_id, strictMap_self, Category.comp_id]
    rw [strictMap_of_ne X m _ (ne_of_comp f g hij), strictMap_of_ne X m _ hij,
      strictMap_of_ne X m _ hjk]
    exact hm f g hij hjk

theorem ofStrict_obj
    (hm : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), i ≠ j → j ≠ k → m (f ≫ g) = m f ≫ m g)
    (i : I) : (ofStrict X m hm).obj i = X i := rfl

theorem ofStrict_map_of_ne
    (hm : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), i ≠ j → j ≠ k → m (f ≫ g) = m f ≫ m g)
    {i j : I} (f : i ⟶ j) (h : i ≠ j) :
    (ofStrict X m hm).map f = m f :=
  strictMap_of_ne X m f h

variable {D : Type*} [Category* D]

/-- A transformation out of a composite with a strict diagram, from the
squares on strict inequalities. -/
@[expose] def ofStrictCompHom
    (hm : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), i ≠ j → j ≠ k → m (f ≫ g) = m f ≫ m g)
    (G : C ⥤ D) {F : I ⥤ D} (a : ∀ i, G.obj (X i) ⟶ F.obj i)
    (ha : ∀ {i j : I} (f : i ⟶ j), i ≠ j → G.map (m f) ≫ a j = a i ≫ F.map f) :
    ofStrict X m hm ⋙ G ⟶ F where
  app := a
  naturality {i j} f := by
    change G.map (strictMap X m f) ≫ a j = a i ≫ F.map f
    by_cases hij : i = j
    · subst hij
      rw [strictMap_self, Subsingleton.elim f (𝟙 i), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [strictMap_of_ne X m f hij]
    exact ha f hij

theorem ofStrictCompHom_app
    (hm : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), i ≠ j → j ≠ k → m (f ≫ g) = m f ≫ m g)
    (G : C ⥤ D) {F : I ⥤ D} (a : ∀ i, G.obj (X i) ⟶ F.obj i)
    (ha : ∀ {i j : I} (f : i ⟶ j), i ≠ j → G.map (m f) ≫ a j = a i ≫ F.map f) (i : I) :
    (ofStrictCompHom X m hm G a ha).app i = a i := rfl

end Strict

/-! ### Detecting isomorphisms after evaluation -/

section Conservative

variable {I : Type*} [Category* I] {C : Type*} [Category* C] [Abelian C]
  [HasDerivedCategory C] [HasDerivedCategory (I ⥤ C)]

private theorem exists_arrowIso {K L : DerivedCategory (I ⥤ C)} (φ : K ⟶ L) :
    ∃ (X Y : CochainComplex (I ⥤ C) ℤ) (g : X ⟶ Y), Nonempty (Arrow.mk φ ≅ Arrow.mk (Q.map g)) := by
  let a := Qh.mapArrow.objPreimage (Arrow.mk φ)
  let e : Qh.mapArrow.obj a ≅ Arrow.mk φ := Qh.mapArrow.objObjPreimageIso (Arrow.mk φ)
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).map_surjective a.hom
  refine ⟨a.left.as, a.right.as, g, ⟨e.symm ≪≫ ?_⟩⟩
  refine Arrow.isoMk ((quotientCompQhIso (I ⥤ C)).app a.left.as)
    ((quotientCompQhIso (I ⥤ C)).app a.right.as) ?_
  have h := (quotientCompQhIso (I ⥤ C)).hom.naturality g
  dsimp only [Functor.comp_map] at h
  rw [hg] at h
  exact h.symm

/-- A morphism of the derived category of diagrams is an isomorphism once
every derived evaluation of it is. -/
theorem isIso_of_evaluation {K L : DerivedCategory (I ⥤ C)} (φ : K ⟶ L)
    (h : ∀ i, IsIso (((evaluation I C).obj i).mapDerivedCategory.map φ)) : IsIso φ := by
  obtain ⟨X, Y, g, ⟨e⟩⟩ := exists_arrowIso φ
  have key : IsIso (Q.map g) := by
    rw [isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    rw [← isIso_Q_map_iff_quasiIso]
    have hi := h i
    have e' := ((evaluation I C).obj i).mapDerivedCategory.mapArrow.mapIso e
    have hφ : IsIso (((evaluation I C).obj i).mapDerivedCategory.map (Q.map g)) :=
      ((MorphismProperty.isomorphisms _).arrow_iso_iff e').1 hi
    exact (NatIso.isIso_map_iff
      (((evaluation I C).obj i).mapDerivedCategoryFactors) g).1 hφ
  exact ((MorphismProperty.isomorphisms _).arrow_iso_iff e).2 key

end Conservative

/-! ### Valuewise functors commuting with derived evaluation -/

section Commuting

variable {I : Type*} [Category* I] {C : Type*} [Category* C] [Abelian C]
  [HasDerivedCategory C] [HasDerivedCategory (I ⥤ C)]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [HasDerivedCategory (I ⥤ D)]
  {F : DerivedCategory (I ⥤ C) ⥤ DerivedCategory (I ⥤ D)}
  {G : DerivedCategory C ⥤ DerivedCategory D}

/-- An identification of a diagram functor with a valuewise functor after
derived evaluation gives one at every index. -/
def evalCommute (e : F ⋙ derivedEval I D ≅ derivedEval I C ⋙ (Functor.whiskeringRight I _ _).obj G)
    (i : I) :
    F ⋙ ((evaluation I D).obj i).mapDerivedCategory ≅
      ((evaluation I C).obj i).mapDerivedCategory ⋙ G :=
  Functor.isoWhiskerLeft F (derivedEvalApp D i).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e ((evaluation I (DerivedCategory D)).obj i) ≪≫
    (Functor.associator _ _ _) ≪≫
    (Functor.isoWhiskerLeft (derivedEval I C) (Iso.refl _) :
      derivedEval I C ⋙ (Functor.whiskeringRight I _ _).obj G ⋙
          (evaluation I (DerivedCategory D)).obj i ≅
        derivedEval I C ⋙ (evaluation I (DerivedCategory C)).obj i ⋙ G) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedEvalApp C i) G

/-- Isomorphisms after applying such a functor are detected on the values. -/
theorem isIso_map_of_evaluation
    (e : F ⋙ derivedEval I D ≅ derivedEval I C ⋙ (Functor.whiskeringRight I _ _).obj G)
    {K L : DerivedCategory (I ⥤ C)} (φ : K ⟶ L)
    (h : ∀ i, IsIso (G.map (((evaluation I C).obj i).mapDerivedCategory.map φ))) :
    IsIso (F.map φ) := by
  apply isIso_of_evaluation
  intro i
  exact (NatIso.isIso_map_iff (evalCommute e i) φ).2 (h i)

/-- Component formula of `evalCommute` (additive, task 2486). -/
theorem evalCommute_hom_app
    (e : F ⋙ derivedEval I D ≅ derivedEval I C ⋙ (Functor.whiskeringRight I _ _).obj G)
    (i : I) (K : DerivedCategory (I ⥤ C)) :
    (evalCommute e i).hom.app K =
      (derivedEvalApp D i).inv.app (F.obj K) ≫ (e.hom.app K).app i ≫
        G.map ((derivedEvalApp C i).hom.app K) := by
  simp only [evalCommute, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
  erw [Category.id_comp]
  rfl

end Commuting

/-! ### Flat extension of scalars of diagrams -/

section Flat

open CochainComplex.DerivedExtensionScalars

variable (I : Type) [SmallCategory I] {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)

private theorem extendHomotopy_inverts (hg : g.Flat) :
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).IsInvertedBy
      (extendHomotopy I g) := by
  intro X Y s hs
  have : QuasiIso s.out :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s.out).1 (by
      rwa [HomotopyCategory.quotient_map_out s])
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : PreservesFiniteLimits (extendValues I g) :=
    inferInstanceAs (PreservesFiniteLimits
      ((Functor.whiskeringRight I _ _).obj (ModuleCat.extendScalars.{0,0,0} g)))
  have : PreservesFiniteColimits (extendValues I g) :=
    inferInstanceAs (PreservesFiniteColimits
      ((Functor.whiskeringRight I _ _).obj (ModuleCat.extendScalars.{0,0,0} g)))
  have h : QuasiIso (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).map s.out) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ (extendValues I g)
  change IsIso (DerivedCategory.Qh.map ((extendValues I g).mapHomotopyCategory _ |>.map s))
  apply (DerivedCategory.isIso_Qh_map_iff _).2
  rw [← HomotopyCategory.quotient_map_out s, Functor.mapHomotopyCategory_map]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 h

/-- Along a flat map the comparison of the valuewise derived extension with
the valuewise extension is invertible on every complex of diagrams. -/
theorem extendDiagramCounit_isIso_of_flat (hg : g.Flat)
    (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    IsIso ((extendDiagramCounit I g).app X) := by
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    (W := HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (extendDiagram I g)
    (extendDiagramCounit I g) (extendHomotopy_inverts I g hg)
  infer_instance

/-- Paper: Complete I.3.5.3.1, p. 102 (flat coefficient change). Along a flat
map the valuewise derived extension of scalars of a complex of diagrams is the
valuewise extension of the complex itself. -/
def extendDiagramFlatIso (hg : g.Flat) :
    DerivedCategory.Q ⋙ extendDiagram I g ≅
      (extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _).symm (extendDiagram I g) ≪≫
    Functor.associator _ _ _ ≪≫
    @asIso _ _ _ _ (Functor.whiskerLeft (HomotopyCategory.quotient _ _) (extendDiagramCounit I g))
      (by
        have : ∀ X, IsIso ((Functor.whiskerLeft (HomotopyCategory.quotient _ _)
            (extendDiagramCounit I g)).app X) := fun X =>
          extendDiagramCounit_isIso_of_flat I g hg _
        exact NatIso.isIso_of_isIso_app _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((extendValues I g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)) DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso _)

/-- Component formula of `extendDiagramFlatIso` (additive, task 2486). -/
theorem extendDiagramFlatIso_hom_app (hg : g.Flat) (X : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    (extendDiagramFlatIso I g hg).hom.app X =
      (extendDiagram I g).map ((DerivedCategory.quotientCompQhIso _).inv.app X) ≫
        (extendDiagramCounit I g).app ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map
          (((extendValues I g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app X) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) := by
  dsimp only [extendDiagramFlatIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, asIso_hom]
  refine congrArg (_ ≫ ·) ?_
  erw [Category.id_comp]
  refine congrArg (_ ≫ ·) ?_
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app]
  erw [Category.id_comp, Category.id_comp]
  rfl

end Flat

/-! ### Additivity of extension of scalars -/

section Scalars

/-- Extension of scalars is additive, being a left adjoint. -/
instance taylorLabels_extendScalars_additive {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) : (ModuleCat.extendScalars.{0,0,0} g).Additive := by
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{0,0,0} g) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

end Scalars

/-! ### Collected complexes and valuewise functors -/

section Collect

variable {J : Type*} [Category* J] {V : Type*} [Category* V] [Abelian V]
  [HasDerivedCategory V] [HasDerivedCategory (J ⥤ V)]
  {V' : Type*} [Category* V'] [Abelian V'] (G : V ⥤ V') [G.Additive]

/-- Collecting commutes with valuewise application of a functor. -/
def collectWhiskerIso (F : J ⥤ CochainComplex V ℤ) :
    (((Functor.whiskeringRight J V V').obj G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (collectQ.obj F) ≅ collectQ.obj (F ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ => by
    simp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    rfl)

/-- Extending nonnegative complexes by zero commutes with applying a functor. -/
def extendCommIso :
    ComplexShape.embeddingUpNat.extendFunctor V ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙ ComplexShape.embeddingUpNat.extendFunctor V' :=
  NatIso.ofComponents (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso
    G K ComplexShape.embeddingUpNat).symm)
    (fun u => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality
      G _ u ComplexShape.embeddingUpNat)

/-- Component formula of `extendCommIso` (additive, task 2486). -/
theorem extendCommIso_hom_app (K : CochainComplex V ℕ) :
    (extendCommIso G).hom.app K =
      (HomologicalComplex.mapHomologicalComplexExtendIso G K ComplexShape.embeddingUpNat).inv := by
  rfl

/-- Derived evaluation of collected complexes, as a transformation in the strict diagram. -/
def collectQEvalNat (i : J) :
    collectQ ⋙ Q ⋙ ((evaluation J V).obj i).mapDerivedCategory ≅
      (evaluation J (CochainComplex V ℤ)).obj i ⋙ Q :=
  NatIso.ofComponents (fun F => collectQEval F i) (fun {F F'} a => by
    have h := (((evaluation J V).obj i).mapDerivedCategoryFactors).hom.naturality (collectQ.map a)
    exact h)

end Collect

/-! ### Pointwise derived completion -/

section Completion

open DerivedCompletion

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The completion unit is invertible on derived complete objects. -/
theorem derivedCompletionUnit_isIso (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) :
    IsIso ((derivedCompletionUnit A f).app E) := by
  obtain ⟨hc, hu⟩ := derivedCompletion_isReflection A f
  obtain ⟨g, hg⟩ := (hu E E hE).2 (𝟙 E)
  refine ⟨g, hg, (hu E _ (hc E)).1 ?_⟩
  change (derivedCompletionUnit A f).app E ≫ g ≫ (derivedCompletionUnit A f).app E =
    (derivedCompletionUnit A f).app E ≫ 𝟙 _
  rw [reassoc_of% hg, Category.comp_id]

/-- A map which the completion unit factors through an isomorphism onto
its target becomes invertible after derived completion. -/
theorem isIso_completion_map {K L : DerivedCategory (ModuleCat.{0} A)} (g : K ⟶ L)
    (e : (derivedCompletionFunctor A f).obj K ≅ L)
    (he : (derivedCompletionUnit A f).app K ≫ e.hom = g) :
    IsIso ((derivedCompletionFunctor A f).map g) := by
  obtain ⟨hc, hu⟩ := derivedCompletion_isReflection A f
  have hL : IsDerivedComplete (Ideal.span (Set.range f)) L :=
    DerivedCompleteRecurrence.isDerivedComplete_of_iso e (hc K)
  have := derivedCompletionUnit_isIso A f L hL
  have h : (derivedCompletionFunctor A f).map g = e.hom ≫ (derivedCompletionUnit A f).app L := by
    apply (hu K _ (hc L)).1
    change (derivedCompletionUnit A f).app K ≫ _ = (derivedCompletionUnit A f).app K ≫ _
    rw [← (derivedCompletionUnit A f).naturality g, reassoc_of% he]
    rfl
  rw [h]
  infer_instance

end Completion

/-! ### Units for valuewise completion of diagrams -/

section Unit

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

/-- A natural map from every coherent diagram to its valuewise derived
completion, invertible on diagrams whose values are derived complete.

Batch 399 defines `completeDiagram` by localization of a chain-level model
and provides no such map; this structure records exactly the missing datum.
-/
structure CompletionUnit (I : Type) [SmallCategory I] (A : Type) [CommRing A] {r : ℕ}
    (f : Fin r → A) where
  /-- The unit. -/
  unit : 𝟭 (DerivedCategory (I ⥤ ModuleCat.{0} A)) ⟶ completeDiagram I A f
  /-- It is invertible on valuewise derived complete diagrams. -/
  isIso_unit : ∀ K : DerivedCategory (I ⥤ ModuleCat.{0} A),
    (∀ i, IsDerivedComplete (Ideal.span (Set.range f))
      (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K)) → IsIso (unit.app K)

end Unit

end Masullo.Foundations.PrismaticSite.CoherentChange
