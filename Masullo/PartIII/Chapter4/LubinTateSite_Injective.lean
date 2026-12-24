module

public import Masullo.PartIII.Chapter4.LubinTateSite_Charts
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestExact
import Masullo.PartIII.Chapter4.LubinTateSite_Injective_Imports

/-! Complete Proposition III.4.2.2.2, pp. 314–315. On the small étale site
the augmentation is to the representable of the given chart. We adapt the
boundary, Yoneda and coefficient arguments of Part I, EtaleDescent.Affine
(SmoothNerve, HyperYoneda and HyperEdge), to this relative augmentation. -/

noncomputable section
namespace Masullo.ADIII.LubinTateCharts

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented Masullo.ADII.Descent
open Masullo.ADII.Descent.EtaleNerve (freeAbelianYonedaIso freeAbelianYonedaIso_naturality)
open scoped Simplicial

variable {Y : Scheme.{0}} {X : Y.AffineEtale} {T : SiteTest X} (U : Realization T)
local notation "base" => Functor.obj (Scheme.AffineEtale.Spec Y) X
local notation "upN" => ComplexShape.up ℕ

private def levels : SimplicialObject Y.Etale where
  obj a := MorphismProperty.Over.mk ⊤ (U.aug.app a ≫ X.hom)
    (@Etale.etale_comp _ _ _ _ _ (U.etale a.unop.len) X.prop)
  map {a b} f := MorphismProperty.Over.homMk ((T.U ⋙ charts Y).map f)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom)
      ((U.aug.naturality f).trans (Category.comp_id _))))
  map_id a := MorphismProperty.Over.Hom.ext ((T.U ⋙ charts Y).map_id a)
  map_comp f g := MorphismProperty.Over.Hom.ext ((T.U ⋙ charts Y).map_comp f g)

private def project (a : SimplexCategoryᵒᵖ) : (levels U).obj a ⟶ base :=
  MorphismProperty.Over.homMk (U.aug.app a) rfl

private theorem projects {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    (levels U).map f ≫ project U b = project U a :=
  MorphismProperty.Over.Hom.ext ((U.aug.naturality f).trans (Category.comp_id _))

private def nerve : SimplicialObject (Y.Etaleᵒᵖ ⥤ Type) := levels U ⋙ yoneda

private def augmentation : nerve U ⟶ (SimplicialObject.const _).obj (yoneda.obj base) where
  app a := yoneda.map (project U a)
  naturality _ _ f := (yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map (projects U f)).trans (Category.comp_id _).symm)

private def augmented : SimplicialObject.Augmented (Y.Etaleᵒᵖ ⥤ Type) :=
  ⟨nerve U, yoneda.obj base, augmentation U⟩

section Lifts

private def forgetBase (A : Y.Etale) :
    (nerve U).flip.obj (op A) ⟶ T.U ⋙ charts Y ⋙ coyoneda.obj (op A.left) where
  app a := ↾fun (f : A ⟶ (levels U).obj a) ↦ f.left
  naturality _ _ _ := rfl

private def overBase (A : Y.Etale) {n : ℕ}
    (s : Δ[n] ⟶ T.U ⋙ charts Y ⋙ coyoneda.obj (op A.left))
    (x : A ⟶ base) (hs : s ≫ Functor.whiskerRight U.aug (coyoneda.obj (op A.left)) =
      SSet.const x.left) : Δ[n] ⟶ (nerve U).flip.obj (op A) where
  app a := ↾fun y ↦ (MorphismProperty.Over.homMk (s.app a y)
    (by
      have h : (s.app a y) ≫ U.aug.app a = x.left ≫ 𝟙 _ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hs a) y
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.hom) (h.trans (Category.comp_id _))).trans x.w)) :
          A ⟶ (levels U).obj a)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro y
    apply MorphismProperty.Over.Hom.ext
    exact ConcreteCategory.congr_hom (s.naturality f) y

private theorem fillerAt (A : Y.Etale) (n : ℕ) (b : (∂Δ[n] : SSet) ⟶ (nerve U).flip.obj (op A))
    (x : A ⟶ base) (hx : b ≫ (augmentation U).flipApp (op A) = SSet.const x) (t : A.left) :
    ∃ (B : Y.Etale) (f : B ⟶ A), Etale f.left ∧ t ∈ Set.range f.left ∧
      ∃ s : Δ[n] ⟶ (nerve U).flip.obj (op B), ∂Δ[n].ι ≫ s = b ≫ (nerve U).flip.map f.op ∧
        s ≫ (augmentation U).flipApp (op B) = SSet.const (f ≫ x) := by
  have he : (b ≫ forgetBase U A) ≫ Functor.whiskerRight U.aug (coyoneda.obj (op A.left)) =
      SSet.const x.left := by
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have e : (show A ⟶ (levels U).obj a from b.app a y) ≫ project U a = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hx a) y
    exact (congrArg (fun g : A ⟶ base ↦ g.left) e).trans (Category.comp_id _).symm
  obtain ⟨W, q, hq, ht, s, hb, hs⟩ := U.matching _ n _ x.left he t
  let B : Y.Etale := Scheme.Etale.mk (q ≫ A.hom)
  let f : B ⟶ A := MorphismProperty.Over.homMk q rfl
  refine ⟨B, f, hq, ht, overBase U B s (f ≫ x) hs, ?_, ?_⟩
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    apply MorphismProperty.Over.Hom.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hb a) y
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    apply MorphismProperty.Over.Hom.ext
    have h : (s.app a y) ≫ U.aug.app a = (q ≫ x.left) ≫ 𝟙 _ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs a) y
    exact h.trans (Category.comp_id _)

private theorem covers {A : Y.Etale} {S : Sieve A}
    (h : ∀ t : A.left, ∃ (B : Y.Etale) (f : B ⟶ A), S f ∧ Etale f.left ∧ t ∈ Set.range f.left) :
    S ∈ Y.smallEtaleTopology A := by
  have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
    (inferInstance : MorphismProperty.IsMultiplicative (@Etale.{0})).toIsStableUnderComposition
  rw [show Y.smallEtaleTopology = Pretopology.toGrothendieck (C := Y.Etale) Y.smallEtalePretopology
    from Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y le_rfl]
  apply (Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) A _).2
  intro t
  obtain ⟨B, f, hf, he, b, hb⟩ := h t
  exact ⟨B, f, b, hf, he, hb⟩

end Lifts

section LowDegrees

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. Every map from a chart to the base
lifts étale locally to the disjoint union in degree zero. -/
private theorem augmentation_isLocallySurjective :
    Presheaf.IsLocallySurjective Y.smallEtaleTopology ((augmentation U).app (op ⦋0⦌)) := by
  constructor
  intro T x
  apply covers
  intro t
  have b : (∂Δ[0] : SSet) ⟶ (nerve U).flip.obj (op T) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot.to _
  obtain ⟨B, f, hf, ht, s, _, hs⟩ := fillerAt U T 0 b x SSet.boundary.hom_ext₀ t
  refine ⟨B, f, ⟨SSet.yonedaEquiv s, ?_⟩, hf, ht⟩
  have h := congrArg SSet.yonedaEquiv hs
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact h

/-- Each simplex of the boundary of the interval lies in a single vertex. -/
private theorem endpoint_eq {a : SimplexCategoryᵒᵖ} (z : (∂Δ[1] : SSet).obj a)
    (i j : Fin (a.unop.len + 1)) :
    z.val.down.toOrderHom i = z.val.down.toOrderHom j := by
  have : ⦋1⦌.len = 1 := rfl
  by_contra h
  apply z.property
  intro k
  by_cases hk : z.val.down.toOrderHom i = k
  · exact ⟨i, hk⟩
  · exact ⟨j, show z.val.down.toOrderHom j = k by omega⟩

/-- The two endpoints, in the order of the face maps. -/
private theorem exists_interval_boundary {A : SSet} (x y : A _⦋0⦌) :
    ∃ b : (∂Δ[1] : SSet) ⟶ A,
      SSet.boundary.ι (n := 0) 0 ≫ b = SSet.const x ∧
      SSet.boundary.ι (n := 0) 1 ≫ b = SSet.const y := by
  let b : (∂Δ[1] : SSet) ⟶ A :=
    { app := fun a => ↾fun z =>
        A.map (a.unop.const ⦋0⦌ 0).op (if z.val.down.toOrderHom 0 = 0 then y else x)
      naturality := by
        intro a c f
        apply ConcreteCategory.hom_ext
        intro z
        change A.map (c.unop.const ⦋0⦌ 0).op
            (if z.val.down.toOrderHom (f.unop.toOrderHom 0) = 0 then y else x) =
          A.map f (A.map (a.unop.const ⦋0⦌ 0).op (if z.val.down.toOrderHom 0 = 0 then y else x))
        rw [endpoint_eq z (f.unop.toOrderHom 0) 0, ← CategoryTheory.comp_apply, ← Functor.map_comp]
        rfl }
  exact ⟨b, SSet.yonedaEquiv.injective rfl, SSet.yonedaEquiv.injective rfl⟩

/-- For a pair of vertices over the same base map, the interval boundary
is relative to that map. A relative filler then gives both prescribed faces. -/
private theorem edgeAt (T : Y.Etale) (x y : ((nerve U).obj (op ⦋0⦌)).obj (op T))
    (hxy : ((augmentation U).app (op ⦋0⦌)).app (op T) x =
      ((augmentation U).app (op ⦋0⦌)).app (op T) y) (t : T.left) :
    ∃ (B : Y.Etale) (f : B ⟶ T), Etale f.left ∧ t ∈ Set.range f.left ∧
      ∃ e : ((nerve U).obj (op ⦋1⦌)).obj (op B),
        ((nerve U).δ (n := 0) 0).app (op B) e = ((nerve U).obj (op ⦋0⦌)).map f.op x ∧
        ((nerve U).δ (n := 0) 1).app (op B) e = ((nerve U).obj (op ⦋0⦌)).map f.op y := by
  obtain ⟨b, h₀, h₁⟩ := exists_interval_boundary (A := (nerve U).flip.obj (op T)) x y
  let a := (augmentation U).flipApp (op T)
  have hx : b ≫ a = SSet.const (a.app (op ⦋0⦌) x) := by
    apply SSet.boundary.hom_ext
    intro i
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hi i with rfl | rfl
    · rw [← Category.assoc, h₀, SSet.const_comp, SSet.comp_const]
    · rw [← Category.assoc, h₁, SSet.const_comp, SSet.comp_const]
      exact congrArg SSet.const hxy.symm
  obtain ⟨B, f, hf, ht, s, hs, _⟩ := fillerAt U T 1 b _ hx t
  refine ⟨B, f, hf, ht, SSet.yonedaEquiv s, ?_⟩
  have face (i : Fin 2) (z : ((nerve U).flip.obj (op T)) _⦋0⦌)
      (hz : SSet.boundary.ι (n := 0) i ≫ b = SSet.const z) :
      SimplicialObject.δ ((nerve U).flip.obj (op B)) (n := 0) i (SSet.yonedaEquiv s) =
        ((nerve U).flip.map f.op).app (op ⦋0⦌) z := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, hs,
      ← Category.assoc, hz, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact ⟨face 0 x h₀, face 1 y h₁⟩

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. The two faces of an edge locally cover
the fibre product of vertices over the restricted representable of `X`. -/
private theorem edgesToFiberProduct_isLocallySurjective :
    Presheaf.IsLocallySurjective Y.smallEtaleTopology (edgesToFiberProduct (augmented U)) := by
  constructor
  intro T z
  let a := (augmentation U).app (op ⦋0⦌)
  have hxy : a.app (op T) ((pullback.fst a a).app (op T) z) =
      a.app (op T) ((pullback.snd a a).app (op T) z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := a) (g := a)) _) z
  apply covers
  intro t
  obtain ⟨B, f, hf, ht, e, h₀, h₁⟩ := edgeAt U T _ _ hxy t
  let e' : ((augmented U).left.obj (op ⦋1⦌)).obj (op B) := e
  refine ⟨B, f, ⟨e', ?_⟩, hf, ht⟩
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_right]
  apply pullback.hom_ext
  · rw [Category.assoc, edgesToFiberProduct, pullback.lift_fst, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply]
    exact congrArg yonedaEquiv.symm h₀
  · rw [Category.assoc, edgesToFiberProduct, pullback.lift_snd, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply]
    exact congrArg yonedaEquiv.symm h₁

end LowDegrees

/-- Two faces of a simplex of dimension at least two meet. Evaluating on
their common face shows that all faces have the same value in a constant
simplicial set. -/
private theorem constant_on_boundary {Y : Type} (n : ℕ)
    (b : (∂Δ[n + 1 + 1] : SSet) ⟶ (SimplicialObject.const (Type)).obj Y) :
    ∃ y : Y, b = SSet.const y := by
  refine ⟨SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ b), SSet.boundary.hom_ext ?_⟩
  intro i
  rw [SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have h : SSet.stdSimplex.δ (0 : Fin (n + 2)) ≫ SSet.boundary.ι i.succ =
        SSet.stdSimplex.δ i ≫ SSet.boundary.ι 0 := by
      apply (cancel_mono ∂Δ[n + 1 + 1].ι).mp
      rw [Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      exact SSet.stdSimplex.δ_comp_δ (Fin.zero_le i)
    have e := congrArg (fun f => SSet.yonedaEquiv (f ≫ b)) h
    rw [Category.assoc, Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp,
      SSet.stdSimplex.yonedaEquiv_δ_comp] at e
    exact e

private theorem matchingMap_isLocallySurjective :
    ∀ n : ℕ, 1 ≤ n → Presheaf.IsLocallySurjective Y.smallEtaleTopology
      (((SimplicialObject.coskAdj n).unit.app (nerve U)).app (op ⦋n + 1⦌)) := by
  rintro (_ | n) hn
  · exact False.elim (Nat.not_succ_le_zero 0 hn)
  apply (Matching.isLocallySurjective_iff _ _ _).mpr
  intro A b
  obtain ⟨x, hx⟩ := constant_on_boundary (Y := A ⟶ base) n
    (b ≫ (augmentation U).flipApp (op A))
  apply covers
  intro t
  obtain ⟨B, f, hf, ht, s, hs, _⟩ := fillerAt U A _ b x hx t
  exact ⟨B, f, ⟨s, hs⟩, hf, ht⟩

private theorem quasiIso_eps (I : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}) [Injective I] :
    QuasiIso (freeAbelianSheafEpsNat Y.smallEtaleTopology (augmented U) I) :=
  SimplicialObject.Augmented.quasiIso_freeAbelianSheafEpsNat Y.smallEtaleTopology (augmented U)
    (augmentation_isLocallySurjective U) (edgesToFiberProduct_isLocallySurjective U)
    (matchingMap_isLocallySurjective U) I

section Yoneda

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{0}]

/-- Precomposition with the alternating face sum gives the alternating coface sum.
The passage to the opposite category preserves the integer coefficients. -/
private theorem yonedaIso_d (D : SimplicialObject C) (F : Sheaf J AddCommGrpCat.{0}) (n : ℕ) :
    (freeAbelianYonedaIso J (D _⦋n⦌)).hom.app F ≫
        AddCommGrpCat.uliftFunctor.{1, 0}.map
          (((alternatingCofaceMapComplex _).obj (D.rightOp ⋙ F.obj)).d n (n + 1)) =
      (preadditiveYoneda.obj F).map
        (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj (D ⋙ yoneda)).d
          (n + 1) n).op ≫ (freeAbelianYonedaIso J (D _⦋n + 1⦌)).hom.app F := by
  have hd : ((alternatingCofaceMapComplex _).obj (D.rightOp ⋙ F.obj)).d n (n + 1) =
      AlternatingCofaceMapComplex.objD (D.rightOp ⋙ F.obj) n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (D.rightOp ⋙ F.obj)) n
  rw [hd]
  simp only [SimplicialObject.freeAbelianSheafComplexFunctor, Functor.comp_obj,
    alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
    AlternatingCofaceMapComplex.objD, op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul]
  erw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact congrArg (fun f => (-1 : ℤ) ^ i.val • f)
    (freeAbelianYonedaIso_naturality J (D.δ i) F).symm

end Yoneda

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. Alternating cochains obtained by evaluating an
abelian étale sheaf on the realized levels of the hypercover. -/
private def levelCochains :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⥤ CochainComplex AddCommGrpCat.{1} ℕ :=
  sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⋙
    (Functor.whiskeringLeft _ _ _).obj (levels U).rightOp ⋙
    alternatingCofaceMapComplex _ ⋙
    AddCommGrpCat.uliftFunctor.{1, 0}.mapHomologicalComplex (ComplexShape.up ℕ)

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. The Hom complex of the free abelian sheaves
of the represented nerve is naturally isomorphic to the complex of sections. -/
private def freeAbelianSheafHomCxIso :
    freeAbelianSheafHomCx Y.smallEtaleTopology (augmented U) ≅ levelCochains U :=
  NatIso.ofComponents
    (fun F => HomologicalComplex.Hom.isoOfComponents
      (fun n => (freeAbelianYonedaIso Y.smallEtaleTopology ((levels U) _⦋n⦌)).app F)
      (fun i j hij => by
        obtain rfl : i + 1 = j := hij
        exact yonedaIso_d Y.smallEtaleTopology (levels U) F i))
    (fun {F G} f => HomologicalComplex.hom_ext _ _ fun n =>
      (freeAbelianYonedaIso Y.smallEtaleTopology ((levels U) _⦋n⦌)).hom.naturality f)


private def freeAbelianSheafSectionsIso :
    freeAbelianSheafSections Y.smallEtaleTopology (augmented U) ≅
      sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⋙
        (evaluation Y.Etaleᵒᵖ AddCommGrpCat.{0}).obj (op base) ⋙
          AddCommGrpCat.uliftFunctor.{1, 0} :=
  freeAbelianYonedaIso Y.smallEtaleTopology base

private def levelZeroToBase : (levels U) _⦋0⦌ ⟶ base := project U _

section Eps
variable (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0})

/-- Under Yoneda the map into zeroth cochains is restriction along the augmentation. -/
private theorem freeAbelianSheafEpsZero_restriction :
    freeAbelianSheafEpsZero Y.smallEtaleTopology (augmented U) F ≫
        ((freeAbelianSheafHomCxIso U).hom.app F).f 0 =
      (freeAbelianSheafSectionsIso U).hom.app F ≫
        AddCommGrpCat.uliftFunctor.{1, 0}.map (F.obj.map (levelZeroToBase U).op) :=
  freeAbelianYonedaIso_naturality _ (levelZeroToBase U) F

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. In degree zero the Stacks augmentation of
cochain complexes is restriction from the base to the zeroth level, after
identifying degree zero of the single complex with its coefficient group. -/
private theorem freeAbelianSheafEpsNat_restriction :
    (freeAbelianSheafEpsNat Y.smallEtaleTopology (augmented U) F).f 0 ≫
        ((freeAbelianSheafHomCxIso U).hom.app F).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        ((freeAbelianSheafSections Y.smallEtaleTopology (augmented U)).obj F)).hom ≫
        (freeAbelianSheafSectionsIso U).hom.app F ≫
          AddCommGrpCat.uliftFunctor.{1, 0}.map (F.obj.map (levelZeroToBase U).op) := by
  rw [freeAbelianSheafEpsNat, HomologicalComplex.mkHomFromSingle_f, Category.assoc,
    freeAbelianSheafEpsZero_restriction]
  rfl

end Eps

section Sections

variable (A : Type*) [Category* A] [Abelian A]

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. The ordinary alternating cochain complex of
sections on the represented levels, in the original coefficient category. -/
private def sectionCochains : Sheaf Y.smallEtaleTopology A ⥤ CochainComplex A ℕ :=
  sheafToPresheaf Y.smallEtaleTopology A ⋙
    (Functor.whiskeringLeft _ _ _).obj (levels U).rightOp ⋙
    alternatingCofaceMapComplex A

variable {A}

/-- A coefficient morphism acts by its components on the levels. -/
private theorem sectionCochains_map_f {F G : Sheaf Y.smallEtaleTopology A} (a : F ⟶ G) (n : ℕ) :
    ((sectionCochains U A).map a).f n = a.hom.app (op ((levels U) _⦋n⦌)) := rfl

open Preadditive in
private theorem closed_of_cofaces (D : CosimplicialObject A)
    {M : A} (a : M ⟶ D.obj ⦋0⦌) (b : M ⟶ D.obj ⦋1⦌)
    (e : ∀ i : Fin 2, a ≫ D.map (SimplexCategory.δ i) = b) :
    a ≫ ((alternatingCofaceMapComplex A).obj D).d 0 1 = 0 := by
  erw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d D 0,
    AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [CosimplicialObject.δ, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul]
  erw [comp_add, comp_neg, e 0, e 1, add_neg_cancel]

private theorem restriction_closed (F : Sheaf Y.smallEtaleTopology A) :
    F.obj.map (levelZeroToBase U).op ≫ ((sectionCochains U A).obj F).d 0 1 = 0 := by
  refine closed_of_cofaces ((levels U).rightOp ⋙ F.obj) (F.obj.map (levelZeroToBase U).op)
    (F.obj.map (project U (op ⦋1⦌)).op) (fun i ↦ ?_)
  exact (F.obj.map_comp _ _).symm.trans (congrArg (fun k ↦ F.obj.map k.op)
    (projects U (SimplexCategory.δ i).op))

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. The augmentation from ordinary sections over
the given étale chart to the cochains of the hypercover. -/
private def sectionAugmentation (F : Sheaf Y.smallEtaleTopology A) :
    (CochainComplex.single₀ A).obj (F.obj.obj (op base)) ⟶
      (sectionCochains U A).obj F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨F.obj.map (levelZeroToBase U).op, restriction_closed U F⟩

/-- In degree zero the augmentation is restriction along the original structure map. -/
private theorem sectionAugmentation_f_zero (F : Sheaf Y.smallEtaleTopology A) :
    (sectionAugmentation U F).f 0 = F.obj.map (levelZeroToBase U).op :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- Change of coefficients commutes with the augmentation. -/
private theorem sectionAugmentation_naturality {F G : Sheaf Y.smallEtaleTopology A} (a : F ⟶ G) :
    (CochainComplex.single₀ A).map (a.hom.app (op base)) ≫
      sectionAugmentation U G = sectionAugmentation U F ≫ (sectionCochains U A).map a := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    sectionAugmentation_f_zero, sectionAugmentation_f_zero, sectionCochains_map_f]
  exact (a.hom.naturality (levelZeroToBase U).op).symm

/-- The augmentation as a natural transformation in the sheaf. -/
private def sectionAugmentationNat (A : Type*) [Category* A] [Abelian A] :
    sheafToPresheaf Y.smallEtaleTopology A ⋙
      (evaluation _ _).obj (op base) ⋙ CochainComplex.single₀ A ⟶
    sectionCochains U A where
  app F := sectionAugmentation U F
  naturality _ _ a := sectionAugmentation_naturality U a

end Sections

section Comparison


private theorem single_map_inv_zero {A D : Type*} [Category* A] [Category* D]
    [Abelian A] [Abelian D] (G : A ⥤ D) [G.Additive] (M : A) :
    ((HomologicalComplex.singleMapHomologicalComplex G upN 0).inv.app M).f 0 = 𝟙 (G.obj M) :=
  rfl

/-- The comparison with the Hom complex carries its augmentation to the
ordinary cochain map, after lifting the small groups of sections. -/
private theorem freeAbelianSheafEpsNat_sectionAugmentation
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}) :
    freeAbelianSheafEpsNat Y.smallEtaleTopology (augmented U) F ≫
        (freeAbelianSheafHomCxIso U).hom.app F =
      (CochainComplex.single₀ _).map ((freeAbelianSheafSectionsIso U).hom.app F) ≫
        (HomologicalComplex.singleMapHomologicalComplex
          AddCommGrpCat.uliftFunctor.{1, 0} upN 0).inv.app
          (F.obj.obj (op base)) ≫
          (AddCommGrpCat.uliftFunctor.{1, 0}.mapHomologicalComplex upN).map
            (sectionAugmentation U F) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, freeAbelianSheafEpsNat_restriction, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero, single_map_inv_zero,
    Functor.mapHomologicalComplex_map_f, sectionAugmentation_f_zero,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom]
  erw [Category.id_comp]

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. The augmentation for an injective abelian
sheaf is a quasi-isomorphism in the original universe of sections. -/
private theorem quasiIso_sectionAugmentation_ab (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0})
    [Injective F] : QuasiIso (sectionAugmentation U F) := by
  have := quasiIso_eps U F
  have h : QuasiIso (freeAbelianSheafEpsNat Y.smallEtaleTopology (augmented U) F ≫
      (freeAbelianSheafHomCxIso U).hom.app F) := by infer_instance
  erw [freeAbelianSheafEpsNat_sectionAugmentation, quasiIso_iff_comp_left,
    quasiIso_iff_comp_left] at h
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    AddCommGrpCat.uliftFunctor.{1, 0}).mp h

end Comparison

section Transfer

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{0}]

/-- Sheafification preserves monomorphisms, as does the left adjoint to
evaluation, which takes coproducts indexed by the small hom sets. -/
private theorem injective_sections (I : Sheaf J AddCommGrpCat.{0}) [Injective I]
    (T : Cᵒᵖ) : Injective (I.obj.obj T) := by
  have h : Injective I.obj :=
    (sheafificationAdjunction J AddCommGrpCat.{0}).map_injective I inferInstance
  have : (evaluationLeftAdjoint AddCommGrpCat.{0} T).PreservesMonomorphisms := by
    constructor
    intro A B f hf
    have (Y : Cᵒᵖ) : Mono (((evaluationLeftAdjoint AddCommGrpCat.{0} T).map f).app Y) := by
      let D := Discrete (T ⟶ Y)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := AddCommGrpCat.{0})).map g))
    exact NatTrans.mono_of_mono_app _
  exact (evaluationAdjunctionRight _ T).map_injective I.obj h

variable {A : Type*} [Category* A] [Abelian A]

/-- Compare with the trivial injective resolution. The resulting homotopy
equivalence survives application of any additive functor. -/
private theorem map_resolution {M : AddCommGrpCat.{0}} [Injective M]
    {K : CochainComplex AddCommGrpCat.{0} ℕ}
    (f : (CochainComplex.single₀ _).obj M ⟶ K) (hf : QuasiIso f)
    (hK : ∀ n, Injective (K.X n)) (G : AddCommGrpCat.{0} ⥤ A) [G.Additive] :
    QuasiIso ((G.mapHomologicalComplex upN).map f) := by
  let I : InjectiveResolution M := { cocomplex := K, ι := f, quasiIso := hf, injective := hK }
  have e := InjectiveResolution.homotopyEquiv_hom_ι (InjectiveResolution.self M) I
  erw [InjectiveResolution.self_ι, Category.id_comp] at e
  change QuasiIso ((G.mapHomologicalComplex upN).map I.ι)
  rw [← e]
  exact (G.mapHomotopyEquiv ((InjectiveResolution.self M).homotopyEquiv I)).quasiIso_hom

/-- The adjoint of the embedding into an injective abelian sheaf is monic
because the left adjoint is faithful. Injectivity of `F` then gives a splitting. -/
private theorem retract_coinduced [EnoughInjectives (Sheaf J AddCommGrpCat.{0})]
    {L : A ⥤ AddCommGrpCat.{0}} {G : AddCommGrpCat.{0} ⥤ A} (adj : L ⊣ G)
    [L.Faithful] [J.HasSheafCompose L] [J.HasSheafCompose G]
    (F : Sheaf J A) [Injective F] :
    ∃ I : Sheaf J AddCommGrpCat.{0}, Injective I ∧
      Nonempty (Retract F ((sheafCompose J G).obj I)) := by
  let P := (sheafCompose J L).obj F
  let I := Injective.under P
  let t : F.obj ⋙ L ⟶ I.obj := (Injective.ι P).hom
  have : Mono t := inferInstanceAs (Mono ((sheafToPresheaf J _).map (Injective.ι P)))
  let u : F ⟶ (sheafCompose J G).obj I :=
    ⟨(adj.whiskerRight Cᵒᵖ).homEquiv F.obj I.obj t⟩
  have : Mono u := by
    apply (sheafToPresheaf J A).mono_of_mono_map
    exact inferInstanceAs (Mono ((adj.whiskerRight Cᵒᵖ).homEquiv F.obj I.obj t))
  exact ⟨I, inferInstance, ⟨⟨u, Injective.factorThru (𝟙 F) u, Injective.comp_factorThru _ _⟩⟩⟩

end Transfer

section Postcompose

variable {A : Type*} [Category* A] [Abelian A] (G : AddCommGrpCat.{0} ⥤ A) [G.Additive]

variable (I : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0})
    [Y.smallEtaleTopology.HasSheafCompose G]

/-- Coextension commutes with alternating cochains by additivity. The components
of the comparison are identities, so it preserves the restriction map. -/
private def sectionCochainsIso :
    (G.mapHomologicalComplex upN).obj ((sectionCochains U AddCommGrpCat.{0}).obj I) ≅
      (sectionCochains U A).obj ((sheafCompose Y.smallEtaleTopology G).obj I) :=
  (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso G).app
    ((levels U).rightOp ⋙ I.obj)

private theorem sectionAugmentation_compose :
    sectionAugmentation U ((sheafCompose Y.smallEtaleTopology G).obj I) =
      (HomologicalComplex.singleMapHomologicalComplex G upN 0).inv.app
          (I.obj.obj (op base)) ≫
        (G.mapHomologicalComplex upN).map (sectionAugmentation U I) ≫
          (sectionCochainsIso U G I).hom := by
  apply HomologicalComplex.from_single_hom_ext
  rw [sectionAugmentation_f_zero, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    single_map_inv_zero, Functor.mapHomologicalComplex_map_f, sectionAugmentation_f_zero]
  change G.map (I.obj.map (levelZeroToBase U).op) =
    𝟙 _ ≫ G.map (I.obj.map (levelZeroToBase U).op) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem quasiIso_sectionAugmentation_compose [Injective I] :
    QuasiIso (sectionAugmentation U ((sheafCompose Y.smallEtaleTopology G).obj I)) := by
  have := injective_sections I (op base)
  have h := map_resolution (sectionAugmentation U I) (quasiIso_sectionAugmentation_ab U I)
    (fun n => injective_sections I (op ((levels U) _⦋n⦌))) G
  erw [sectionAugmentation_compose, quasiIso_iff_comp_left, quasiIso_iff_comp_right]
  exact h

end Postcompose

section Modules

private theorem quasiIso_of_adjunction {A : Type*} [Category* A] [Abelian A]
    {L : A ⥤ AddCommGrpCat.{0}} {G : AddCommGrpCat.{0} ⥤ A} (adj : L ⊣ G)
    [L.Faithful] [Y.smallEtaleTopology.HasSheafCompose L]
    [Y.smallEtaleTopology.HasSheafCompose G]
    (F : Sheaf Y.smallEtaleTopology A) [Injective F] :
    QuasiIso (sectionAugmentation U F) := by
  obtain ⟨I, hI, ⟨r⟩⟩ := retract_coinduced adj F
  have := adj.isRightAdjoint
  have := Functor.additive_of_preserves_binary_products G
  have : QuasiIso ((sectionAugmentationNat U A).app ((sheafCompose Y.smallEtaleTopology G).obj I)) :=
    quasiIso_sectionAugmentation_compose U G I
  exact quasiIso_of_retractArrow ((sectionAugmentationNat U A).retractArrowApp r)

variable {B : Type} [CommRing B]

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. For any small commutative coefficient ring,
the augmentation from sections over the base to ordinary alternating cochains
on the represented hypercover is a quasi-isomorphism on injective sheaves. -/
private theorem quasiIso_sectionAugmentation
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} B)) [Injective F] :
    QuasiIso (sectionAugmentation U F) := by
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{0} (algebraMap ℤ B)).comp
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.toAdjunction
  exact quasiIso_of_adjunction U adj F

end Modules

section Rows

variable {B : Type} [CommRing B]
local notation "Mod" => (ModuleCat B : Type 1)
local notation "ev" => HomologicalComplex.eval Mod upN
attribute [local instance] cochainProducts

private def summand (a : SimplexCategoryᵒᵖ) (i : (T.U.obj a).I) :
    (Scheme.AffineEtale.Spec Y).obj ((T.U.obj a).obj i) ⟶ (levels U).obj a :=
  MorphismProperty.Over.homMk (Sigma.ι (fun j ↦ Scheme.Spec.obj ((T.U.obj a).obj j).left) i)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ X.hom) (U.projection a.unop i)).trans (T.π a.unop i).w))

private def summandColimit (a : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk ((levels U).obj a).left (fun i ↦ (summand U a i).left)) :=
  coproductIsCoproduct (fun j ↦ Scheme.Spec.obj ((T.U.obj a).obj j).left)

private def componentIso (F : Sheaf Y.smallEtaleTopology Mod) :
    (levels U).rightOp ⋙ F.obj ≅
      (FormalCoproduct.cosimplicialObjectFunctor T.U).obj ((Scheme.AffineEtale.Spec Y).op ⋙ F.obj) :=
  NatIso.ofComponents
    (fun p ↦ etaleCoproductSectionsIso F (summand U (op p)) (summandColimit U (op p))) (by
      intro p q θ
      refine etaleCoproductSectionsIso_naturality F (summand U (op q)) (summandColimit U (op q))
        (summand U (op p)) (summandColimit U (op p)) (T.U.map θ.op).f
        (fun i ↦ (Scheme.AffineEtale.Spec Y).map ((T.U.map θ.op).φ i)) ((levels U).map θ.op) ?_
      intro i
      apply MorphismProperty.Over.Hom.ext
      exact Sigma.ι_comp_desc _ _)

private def rowIso (K : CochainComplex (Y.AffineEtaleᵒᵖ ⥤ Mod) ℕ) (q : ℕ) :
    (additiveBicomplex (T.levels K)).flip.X q ≅
      (FormalCoproduct.cochainComplexFunctor T.U).obj (K.X q) :=
  (Stacks.CechPushforward.cochainComplexFunctorCompMapHomologicalComplexIso
    (ev q) T.U).app (sectionDiagram K)

private theorem row_projection (K : CochainComplex (Y.AffineEtaleᵒᵖ ⥤ Mod) ℕ)
    (q : ℕ) (i : (T.U.obj (op ⦋0⦌)).I) :
    (rowAugmentation (T.augmentation K) q).f 0 ≫
        (rowIso (T := T) K q).hom.f 0 ≫
          Pi.π (fun j ↦ (K.X q).obj (op ((T.U.obj (op ⦋0⦌)).obj j))) i =
      (K.X q).map (T.π ⦋0⦌ i).op := by
  have e : (rowIso (T := T) K q).hom.f 0 =
      piComparison (ev q) (fun j ↦ evalAt K ((T.U.obj (op ⦋0⦌)).obj j)) := Category.id_comp _
  erw [rowAugmentation_f_zero, e, piComparison_comp_π]
  exact ((ev q).map_comp ((T.augmentation K).app ⦋0⦌)
    (Pi.π (fun j ↦ evalAt K ((T.U.obj (op ⦋0⦌)).obj j)) i)).symm.trans
      (congrArg (ev q).map (T.augmentation_π K ⦋0⦌ i))

/-- Paper: Complete Proposition III.4.2.2.2, pp. 314–315. On an affine
étale hypercover of a chart, the row associated to any single injective
coefficient computes its sections over the chart. -/
public theorem injective_row (D : Realization T)
    (I : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
    (q : ℕ) (hq : Injective (I.X q)) :
    let res := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{0} B) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y).op
    QuasiIso (rowAugmentation (T.augmentation ((res.mapHomologicalComplex upN).obj I)) q) := by
  intro res
  let K := (res.mapHomologicalComplex upN).obj I
  let a := rowAugmentation (T.augmentation K) q
  let F := I.X q
  let e : (sectionCochains D Mod).obj F ≅ (FormalCoproduct.cochainComplexFunctor T.U).obj (K.X q) :=
    (alternatingCofaceMapComplex Mod).mapIso (componentIso D F)
  have he : a ≫ (rowIso (T := T) K q).hom = sectionAugmentation D F ≫ e.hom := by
    apply HomologicalComplex.from_single_hom_ext
    change a.f 0 ≫ (rowIso (T := T) K q).hom.f 0 = (sectionAugmentation D F).f 0 ≫ e.hom.f 0
    rw [sectionAugmentation_f_zero]
    refine Pi.hom_ext (f := fun j ↦ (K.X q).obj (op ((T.U.obj (op ⦋0⦌)).obj j))) _ _ fun i ↦ ?_
    have hι : e.hom.f 0 ≫ Pi.π (fun j ↦ (K.X q).obj (op ((T.U.obj (op ⦋0⦌)).obj j))) i =
        F.obj.map (summand D (op ⦋0⦌) i).op :=
      etaleCoproductSectionsIso_hom_π F _ (summandColimit D _) i
    refine (Category.assoc _ _ _).trans ((row_projection K q i).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (F.obj.map (levelZeroToBase D).op ≫ ·) hι.symm)
    refine Eq.trans ?_ (F.obj.map_comp (levelZeroToBase D).op (summand D (op ⦋0⦌) i).op)
    exact congrArg (fun f : (Scheme.AffineEtale.Spec Y).obj ((T.U.obj (op ⦋0⦌)).obj i) ⟶ base ↦ F.obj.map f.op)
      (MorphismProperty.Over.Hom.ext (D.projection ⦋0⦌ i).symm :
        (Scheme.AffineEtale.Spec Y).map (T.π ⦋0⦌ i) = summand D (op ⦋0⦌) i ≫ levelZeroToBase D)
  erw [← quasiIso_iff_comp_right _ (rowIso (T := T) K q).hom, he, quasiIso_iff_comp_right]
  exact quasiIso_sectionAugmentation D F

end Rows
end Masullo.ADIII.LubinTateCharts
