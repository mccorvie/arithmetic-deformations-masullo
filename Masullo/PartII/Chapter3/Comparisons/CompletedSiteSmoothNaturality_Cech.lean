module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Precision

/-!
# Restriction of the Čech–Alexander diagrams along functors of tests

Paper: Complete Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.4, pp. 205–206. Let `D` be a diagram
of rings on `(C × Δ) × ℕ+ᵒᵈ`. A functor `v : C' ⥤ C` and an identification `D ∘ v ≅ D'` give a map
from the restriction of the diagram of complexes `cechDiagram D` to `cechDiagram D'`. It is
determined by its values in the rings `D'(c, [a], r)`, it is an isomorphism, and it is functorial.
For the presentations of smooth `A₀`-algebras this compares the complexes `beforeCompletion` with
the diagrams `cechDiagram` of the tests.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "upN" => ComplexShape.embeddingUpNat

section Cochains

variable {A : Type u} [CommRing A] {C C' : Type*} [Category* C] [Category* C'] (v : C' ⥤ C)
  {E : C ⥤ CosimplicialObject (ModuleCat.{u} A)} {E' : C' ⥤ CosimplicialObject (ModuleCat.{u} A)}

/-- A map from the restriction of a diagram of cosimplicial modules along `v` induces a map from the
restriction of the normalized cochains. -/
@[expose] def cochainsPull (η : v ⋙ E ⟶ E') :
    (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v).mapHomologicalComplex (.up ℕ)).obj
      (normalizedCochains E) ⟶ normalizedCochains E' where
  f a :=
    { app := fun c => ModuleCat.ofHom (((η.app c).app (.mk a)).hom.restrict
        (normMap_mem (η.app c) a))
      naturality := fun c c' g => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) (.mk a)) x.val)) }
  comm' := by
    rintro a _ rfl
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ?_))
    refine (normalizedCochains_d E' c a ⟨((η.app c).app (.mk a)).hom x.val,
      normMap_mem (η.app c) a x.val x.property⟩).trans ?_
    exact (normMap_cofaceSum (η.app c) a x.val).symm.trans
      (congrArg ((η.app c).app (.mk (a + 1))).hom (normalizedCochains_d E (v.obj c) a x).symm)

/-- An isomorphism of cosimplicial diagrams induces an isomorphism on normalized cochains. -/
theorem cochainsPull_isIso (η : v ⋙ E ⟶ E') (hη : IsIso η) : IsIso (cochainsPull v η) := by
  have (a : ℕ) : IsIso ((cochainsPull v η).f a) := by
    have (c : C') : IsIso (((cochainsPull v η).f a).app c) := by
      have hi := ConcreteCategory.congr_hom (congrArg (fun t => t.app (.mk a))
        (IsIso.hom_inv_id (η.app c)))
      have hi' := ConcreteCategory.congr_hom (congrArg (fun t => t.app (.mk a))
        (IsIso.inv_hom_id (η.app c)))
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
      · exact (hi x.val).symm.trans ((congrArg ((inv (η.app c)).app (.mk a)).hom
          (congrArg Subtype.val hxy)).trans (hi y.val))
      · exact ⟨⟨_, normMap_mem (inv (η.app c)) a y.val y.property⟩, Subtype.ext (hi' y.val)⟩
    exact NatIso.isIso_of_isIso_app _
  exact HomologicalComplex.Hom.isIso_of_components _

end Cochains

section Extension

variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E] (V : B ⥤ E) [V.Additive]

/-- A map from the values of an additive functor on a complex in nonnegative degrees, for the
complexes extended by zero to all degrees. -/
@[expose] def extendPull {K : CochainComplex B ℕ} {L : CochainComplex E ℕ}
    (φ : (V.mapHomologicalComplex (.up ℕ)).obj K ⟶ L) :
    V.mapCochainComplexPlus.obj (⟨K.extend upN, 0, inferInstance⟩ : CochainComplex.Plus B) ⟶
      (⟨L.extend upN, 0, inferInstance⟩ : CochainComplex.Plus E) :=
  ObjectProperty.homMk ((HomologicalComplex.mapHomologicalComplexExtendIso V K upN).inv ≫
    HomologicalComplex.extendMap φ upN)

/-- The components of `extendPull` in nonnegative degrees. -/
theorem extendPull_f {K : CochainComplex B ℕ} {L : CochainComplex E ℕ}
    (φ : (V.mapHomologicalComplex (.up ℕ)).obj K ⟶ L) (n : ℕ) :
    (extendPull V φ).hom.f (n : ℤ) ≫ (L.extendXIso upN (i := n) rfl).hom =
      V.map (K.extendXIso upN (i := n) rfl).hom ≫ φ.f n := by
  have h : (upN).f n = (n : ℤ) := rfl
  have he : V.map (K.extendXIso upN h).inv =
      (((V.mapHomologicalComplex _).obj K).extendXIso upN h).inv ≫
        (HomologicalComplex.mapHomologicalComplexExtendIso V K upN).hom.f (n : ℤ) := by
    rw [HomologicalComplex.mapHomologicalComplexExtendIso_hom_f V K upN h, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (V.map (K.extendXIso upN h).inv), ← V.map_comp_assoc, Iso.inv_hom_id, V.map_id,
    Category.id_comp, he]
  change _ ≫ ((HomologicalComplex.mapHomologicalComplexExtendIso V K upN).inv ≫
      HomologicalComplex.extendMap φ upN).f (n : ℤ) ≫ _ = _
  rw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f φ upN h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id, HomologicalComplex.id_f, Category.id_comp,
    Iso.inv_hom_id_assoc]

/-- If the map in nonnegative degrees is an isomorphism, so is its extension. -/
theorem extendPull_isIso {K : CochainComplex B ℕ} {L : CochainComplex E ℕ}
    (φ : (V.mapHomologicalComplex (.up ℕ)).obj K ⟶ L) (hφ : IsIso φ) :
    IsIso (extendPull V φ) := by
  have h : IsIso (HomologicalComplex.extendMap φ upN) :=
    inferInstanceAs (IsIso (((upN).extendFunctor _).map φ))
  have : IsIso ((CochainComplex.Plus.ι _).map (extendPull V φ)) :=
    IsIso.comp_isIso' (Iso.isIso_inv _) h
  exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι _)

end Extension

section Diagrams

variable {A : Type u} [CommRing A]
  {C C' C'' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] [Category.{u} C'']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

/-- A map into the complex `cechDiagram D` is determined by its values in the rings
`D(c, [a], r)`. -/
theorem cech_hom_ext {K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)}
    {s t : K ⟶ ChartSite.cechDiagram D}
    (h : ∀ (c : C) (a : ℕ) (r : ℕ+ᵒᵈ), (s.hom.f a).app c ≫ ChartSite.projectDegree D c a r =
      (t.hom.f a).app c ≫ ChartSite.projectDegree D c a r) : s = t := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    NatTrans.ext (funext fun c => ?_))
  by_cases hi : ∃ n : ℕ, (upN).f n = i
  · obtain ⟨n, rfl⟩ := hi
    let N := ChartSite.normalizedCochains (ChartSite.completedLevels D)
    let e := (N.extendXIso upN (i := n) rfl).app c
    refine (cancel_mono e.hom).mp (ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_))
    refine Concrete.limit_ext
      ((Functor.curry.obj (ChartSite.levelModules D)).obj (c, .mk n)) _ _ fun r => ?_
    exact ConcreteCategory.congr_hom (h c n r) x
  · have hz : IsZero ((ChartSite.cechDiagram D).obj.X i) :=
      HomologicalComplex.isZero_extend_X _ upN i fun n hn => hi ⟨n, hn⟩
    exact (((evaluation _ (ModuleCat.{u} A)).obj c).map_isZero hz).eq_of_tgt _ _

variable (v : C' ⥤ C) (α : testIndex v ⋙ D ≅ D')

/-- The map of cosimplicial modules `lim_r D(v(c), [•], r) ⟶ lim_r D'(c, [•], r)`. -/
@[expose] def completedPull :
    v ⋙ ChartSite.completedLevels D ⟶ ChartSite.completedLevels D' :=
  curryReindex v (Functor.curry.obj (ChartSite.levelModules D) ⋙ lim) ≫
    Functor.curry.map (Functor.whiskerRight
      (curryReindex (v.prod (𝟭 SimplexCategory)) (ChartSite.levelModules D) ≫
        Functor.curry.map (levelsReindex (testIndex v) α)) lim)

/-- The values of `completedPull` in the rings of the diagram. -/
theorem completedPull_π (c : C') (a : SimplexCategory) (r : ℕ+ᵒᵈ) :
    ((completedPull v α).app c).app a ≫
        limit.π ((Functor.curry.obj (ChartSite.levelModules D')).obj (c, a)) r =
      limit.π ((Functor.curry.obj (ChartSite.levelModules D)).obj (v.obj c, a)) r ≫
        (levelsReindex (testIndex v) α).app ((c, a), r) := by
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((limMap_π _ r).trans ?_)
  exact congrArg (_ ≫ ·) (Category.id_comp _)

private theorem curryReindex_isIso {L L' P E : Type*} [Category* L] [Category* L'] [Category* P]
    [Category* E] (w : L' ⥤ L) (M : L × P ⥤ E) : IsIso (curryReindex w M) := by
  have (i : L') : IsIso ((curryReindex w M).app i) := by
    have (r : P) : IsIso (((curryReindex w M).app i).app r) :=
      inferInstanceAs (IsIso (𝟙 (M.obj (w.obj i, r))))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The map `completedPull` is an isomorphism. -/
theorem completedPull_isIso : IsIso (completedPull v α) := by
  have h₁ := levelsReindex_isIso (v.prod (𝟭 SimplexCategory)) α
  have h₂ : IsIso (levelsReindex (testIndex v) α) := h₁
  have h₃ := curryReindex_isIso (v.prod (𝟭 SimplexCategory)) (ChartSite.levelModules D)
  have h₄ := curryReindex_isIso v (Functor.curry.obj (ChartSite.levelModules D) ⋙ lim)
  have h₅ : IsIso (curryReindex (v.prod (𝟭 SimplexCategory)) (ChartSite.levelModules D) ≫
      Functor.curry.map (levelsReindex (testIndex v) α)) := IsIso.comp_isIso' h₃
    (Functor.curry.mapIso (@asIso _ _ _ _ _ h₂)).isIso_hom
  have h₆ := Functor.isIso_whiskerRight
    (curryReindex (v.prod (𝟭 SimplexCategory)) (ChartSite.levelModules D) ≫
      Functor.curry.map (levelsReindex (testIndex v) α)) (lim : (ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ _)
  exact IsIso.comp_isIso' h₄ (Functor.map_isIso Functor.curry _)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The restriction of the diagram of complexes
`cechDiagram D` along `v`, compared with the one of `D' ≅ D ∘ v`. -/
@[expose] def cechPull : (reindex A v).mapCochainComplexPlus.obj (ChartSite.cechDiagram D) ⟶
    ChartSite.cechDiagram D' :=
  extendPull (reindex A v) (cochainsPull v (completedPull v α))

/-- The map `cechPull` is an isomorphism. -/
theorem cechPull_isIso : IsIso (cechPull v α) :=
  extendPull_isIso _ _ (cochainsPull_isIso v _ (completedPull_isIso v α))

/-- Characterizing lemma for `cechPull`: in every normalized degree and at every precision it is the
identification of the rings. -/
theorem cechPull_projectDegree (c : C') (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((cechPull v α).hom.f a).app c ≫ ChartSite.projectDegree D' c a r =
      ChartSite.projectDegree D (v.obj c) a r ≫
        (levelsReindex (testIndex v) α).app ((c, .mk a), r) := by
  have h := NatTrans.congr_app (extendPull_f (reindex A v)
    (cochainsPull v (completedPull v α)) a) c
  have hπ := completedPull_π v α c (.mk a) r
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hx := congrArg Subtype.val (ConcreteCategory.congr_hom h x)
  refine (congrArg (limit.π ((Functor.curry.obj (ChartSite.levelModules D')).obj
    (c, .mk a)) r).hom hx).trans ?_
  exact ConcreteCategory.congr_hom hπ _

/-- The maps `cechPull` compose. The identifications of the rings are compared on modules. -/
theorem cechPull_comp {D'' : (C'' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A} (w : C'' ⥤ C')
    (β : testIndex w ⋙ D' ≅ D'') (γ : testIndex (w ⋙ v) ⋙ D ≅ D'')
    (h : ∀ i, (levelsReindex (testIndex (w ⋙ v)) γ).app i =
      (levelsReindex (testIndex v) α).app ((testIndex w).obj i) ≫
        (levelsReindex (testIndex w) β).app i) :
    (reindex A w).mapCochainComplexPlus.map (cechPull v α) ≫ cechPull w β =
      cechPull (w ⋙ v) γ := by
  refine cech_hom_ext fun c a r => ?_
  refine Eq.trans ?_ (cechPull_projectDegree (w ⋙ v) γ c a r).symm
  have h₁ := cechPull_projectDegree w β c a r
  have h₂ := cechPull_projectDegree v α (w.obj c) a r
  refine (Category.assoc (((cechPull v α).hom.f a).app (w.obj c)) _ _).trans ?_
  refine (congrArg (_ ≫ ·) h₁).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h ((c, .mk a), r)).symm)

end Diagrams

/-! ### The complexes of the presentations of smooth algebras -/

section Presentations

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- The modules `lim_r B^a_{V,r}` computed in algebras and in modules, for all presentations. -/
@[expose] def presentationLimits : Presentation.completedAlgebras N k ⋙ cosimplicialModule ⟶
    ChartSite.completedLevels (Presentation.levels N k) :=
  Functor.curry.map (Functor.whiskerLeft (Functor.curry.obj (Presentation.levels N k))
    (limitComparison (J := ℕ+ᵒᵈ) (algebraModule A)))

/-- Limits of algebras are computed on the underlying modules. -/
theorem presentationLimits_isIso : IsIso (presentationLimits N k) := by
  have := preservesLimitsOfSize_shrink.{0, u, 0, u} (algebraModule.{u, u} A)
  have : IsIso (limitComparison (J := ℕ+ᵒᵈ) (algebraModule.{u, u} A)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun K =>
      have : PreservesLimit K (algebraModule.{u, u} A) := inferInstance
      inferInstanceAs (IsIso (limit.post K (algebraModule.{u, u} A)))
  exact inferInstanceAs (IsIso (Functor.curry.map
    (Functor.whiskerLeft (Functor.curry.obj (Presentation.levels N k))
      (limitComparison (J := ℕ+ᵒᵈ) (algebraModule A)))))

/-- The projection of the normalized cochains in degree `a` of a presentation `(R, V)` to the ring
`B^a_{V,r}`. -/
@[expose] def presentationDegree (V : Presentation (A ⧸ G.I)) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((beforeCompletion N k).obj.X (a : ℤ)).obj V ⟶
      (ChartSite.levelModules (Presentation.levels N k)).obj ((V, .mk a), r) :=
  ((presentationCochains N k).extendXIso upN (i := a) rfl).hom.app V ≫
    ModuleCat.ofHom (Submodule.subtype _) ≫ (algebraModule A).map
      (limit.π ((Functor.curry.obj (Presentation.levels N k)).obj (V, .mk a)) r)

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  (F : C ⥤ Presentation (A ⧸ G.I)) (v : C' ⥤ C)

/-- The normalized cochains of the presentations `F(c)`, computed in modules. -/
@[expose] def testLimitsPull : F ⋙ Presentation.completedAlgebras N k ⋙ cosimplicialModule ⟶
    ChartSite.completedLevels (testLevels F N k) :=
  Functor.whiskerLeft F (presentationLimits N k) ≫
    completedPull (D := Presentation.levels N k) (D' := testLevels F N k) F (Iso.refl _)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The complexes `C_{H_A,V}(R)` of the presentations
`F(c) = (R, V)` are the diagram of complexes of the rings `B^a_{V,r}`. -/
@[expose] def testCech : (reindex A F).mapCochainComplexPlus.obj (beforeCompletion N k) ⟶
    ChartSite.cechDiagram (testLevels F N k) :=
  extendPull (reindex A F) (cochainsPull F (testLimitsPull N k F))

/-- The map `testCech` is an isomorphism. -/
theorem testCech_isIso : IsIso (testCech N k F) := by
  have := presentationLimits_isIso N k
  have h : IsIso (Functor.whiskerLeft F (presentationLimits N k)) := inferInstance
  exact extendPull_isIso _ _ (cochainsPull_isIso F _ (IsIso.comp_isIso' h
    (completedPull_isIso (D := Presentation.levels N k) (D' := testLevels F N k) F (Iso.refl _))))

/-- Characterizing lemma for `testCech`: it does not change the values in the rings
`B^a_{V,r}`. -/
theorem testCech_projectDegree (c : C) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((testCech N k F).hom.f a).app c ≫ ChartSite.projectDegree (testLevels F N k) c a r =
      presentationDegree N k (F.obj c) a r := by
  have h := NatTrans.congr_app (extendPull_f (reindex A F)
    (cochainsPull F (testLimitsPull N k F)) a) c
  have h₁ := completedPull_π (D := Presentation.levels N k) (D' := testLevels F N k) F
    (Iso.refl _) c (.mk a) r
  have h₂ : ((presentationLimits N k).app (F.obj c)).app (.mk a) ≫
      limit.π ((Functor.curry.obj (ChartSite.levelModules (Presentation.levels N k))).obj
        (F.obj c, .mk a)) r = (algebraModule A).map
          (limit.π ((Functor.curry.obj (Presentation.levels N k)).obj (F.obj c, .mk a)) r) :=
    limit.post_π _ _ r
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hx := congrArg Subtype.val (ConcreteCategory.congr_hom h x)
  refine (congrArg (limit.π ((Functor.curry.obj (ChartSite.levelModules (testLevels F N k))).obj
    (c, .mk a)) r).hom hx).trans ?_
  exact (ConcreteCategory.congr_hom h₁ _).trans (ConcreteCategory.congr_hom h₂ _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The identifications `testCech` commute with
restriction along every functor of tests. -/
theorem testCech_reindex :
    (reindex A v).mapCochainComplexPlus.map (testCech N k F) ≫
        cechPull v (testLevelsReindex F v N k) = testCech N k (v ⋙ F) := by
  refine cech_hom_ext fun c a r => ?_
  refine Eq.trans ?_ (testCech_projectDegree N k (v ⋙ F) c a r).symm
  have h₁ := cechPull_projectDegree v (testLevelsReindex F v N k) c a r
  have h₂ := testCech_projectDegree N k F (v.obj c) a r
  refine (Category.assoc (((testCech N k F).hom.f a).app (v.obj c)) _ _).trans ?_
  refine (congrArg (_ ≫ ·) h₁).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact Category.comp_id _

end Presentations

end Masullo.ADIV.CompletedEtaleComparison
