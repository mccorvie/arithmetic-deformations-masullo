module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsMap
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsUnit_Imports

/-!
# The unit class under the chart comparison

Complete, Theorem II.3.7.1.2, pp. 202–203. The unit class of the cohomology of the site extends to
a class `extendedUnit` of its derived extension of scalars to the completed base. The map `chartMap`
carries it to the unit of `K_p` (`chartMap_one`). Both classes are compared at the vertices of the
cochains on strings of charts, where they are given by the element `1`.
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.PrimewiseComparisonUncompleted CompletedSupplements
attribute [local instance] HasDerivedCategory.standard

universe u

section Square

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
  {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄}
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]

private theorem csu_hom {C : Type*} [Category* C] {X Y Z : C} (e : X ≅ Y) (a : X ⟶ Z) (b : Y ⟶ Z)
    (h : e.inv ≫ a = b) : e.hom ≫ b = a := by rw [← h, Iso.hom_inv_id_assoc]

omit [Abelian C₂] [Abelian C₃] [Abelian C₄] in
private theorem csu_zero (R : C₂ ⥤ C₄) (B : C₃ ⥤ C₄) {X₀ Z : C₄} {T₁ T₂ : C₂} {L₁ L₂ : C₃}
    {t : T₁ ⟶ T₂} {t' : T₂ ⟶ T₁} (l : L₁ ⟶ L₂) (l' : L₂ ⟶ L₁) (h : t ≫ t' = 𝟙 _)
    (h' : l ≫ l' = 𝟙 _) (a : X₀ ⟶ B.obj L₁) (r : X₀ ⟶ R.obj T₁) (e : R.obj T₁ ⟶ B.obj L₁)
    (n : r ≫ e = a) {z : B.obj L₁ ⟶ Z} : a ≫ B.map l ≫ B.map l' ≫ z =
      r ≫ R.map t ≫ R.map t' ≫ e ≫ z := by
  rw [← B.map_comp_assoc, h', B.map_id, Category.id_comp, ← R.map_comp_assoc, h, R.map_id,
    Category.id_comp, reassoc_of% n]

private theorem csu_complex (e : T ⋙ R ≅ L ⋙ B) (X : C₁) :
    (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app ((single C₁ (.up ℤ) 0).obj X) ≫
      (B.mapHomologicalComplex (.up ℤ)).map
        ((singleMapHomologicalComplex L (.up ℤ) 0).hom.app X) ≫
        (singleMapHomologicalComplex B (.up ℤ) 0).hom.app (L.obj X) =
    (R.mapHomologicalComplex (.up ℤ)).map ((singleMapHomologicalComplex T (.up ℤ) 0).hom.app X) ≫
      (singleMapHomologicalComplex R (.up ℤ) 0).hom.app (T.obj X) ≫
        (single C₄ (.up ℤ) 0).map (e.hom.app X) := by
  apply to_single_hom_ext
  have n := e.hom.naturality (singleObjXSelf (.up ℤ) 0 X).hom
  simp only [Functor.comp_map] at n
  simp only [comp_f, singleMapHomologicalComplex_hom_app_self, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, single_map_f_self, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact csu_zero R B _ _ (Iso.inv_hom_id _) (Iso.inv_hom_id _) _ _ _ n

private theorem csu_square {K₂ K₃ K₄ D₂ D₃ D₄ : Type*} [Category* K₂]
    [Category* K₃] [Category* K₄] [Category* D₂] [Category* D₃] [Category* D₄]
    (Q₂ : K₂ ⥤ D₂) (Q₃ : K₃ ⥤ D₃) (Q₄ : K₄ ⥤ D₄) (R : D₂ ⥤ D₄) (B : D₃ ⥤ D₄) (R' : K₂ ⥤ K₄)
    (B' : K₃ ⥤ K₄) (iR : Q₂ ⋙ R ⟶ R' ⋙ Q₄) (iB : B' ⋙ Q₄ ⟶ Q₃ ⋙ B)
    {T₀ : D₂} {T₁ T₂ : K₂} {L₀ : D₃} {L₁ L₂ : K₃} {Z : K₄} (tf : T₀ ⟶ Q₂.obj T₁) (tm : T₁ ⟶ T₂)
    (ts : T₀ ⟶ Q₂.obj T₂) (ht : tf ≫ Q₂.map tm = ts) (lf : Q₃.obj L₁ ⟶ L₀) (lm : L₁ ⟶ L₂)
    (ls : L₀ ⟶ Q₃.obj L₂) (hl : lf ≫ ls = Q₃.map lm) (e : R'.obj T₁ ⟶ B'.obj L₁)
    (sB : B.obj (Q₃.obj L₂) ⟶ Q₄.obj Z) (bm : B'.obj L₂ ⟶ Z) (hB : iB.app L₂ ≫ sB = Q₄.map bm)
    {Y : K₄} (sR : R.obj (Q₂.obj T₂) ⟶ Q₄.obj Y) (rm : R'.obj T₂ ⟶ Y)
    (hR : iR.app T₂ ≫ Q₄.map rm = sR) (g : Y ⟶ Z)
    (h : e ≫ B'.map lm ≫ bm = R'.map tm ≫ rm ≫ g)
    (q : R.obj T₀ ⟶ B.obj L₀) (hq : q = R.map tf ≫ iR.app T₁ ≫ Q₄.map e ≫ iB.app L₁ ≫ B.map lf) :
    q ≫ B.map ls ≫ sB = R.map ts ≫ sR ≫ Q₄.map g := by
  have n₁ := iR.naturality tm
  have n₂ := iB.naturality lm
  simp only [Functor.comp_map] at n₁ n₂
  rw [hq, ← ht, ← hR]
  simp only [Category.assoc, ← B.map_comp_assoc, hl, R.map_comp]
  rw [reassoc_of% n₁, ← reassoc_of% n₂, hB, ← Q₄.map_comp, ← Q₄.map_comp, ← Q₄.map_comp,
    ← Q₄.map_comp, h]

/-- A square of exact functors on objects placed in degree zero. -/
theorem square_single (e : T ⋙ R ≅ L ⋙ B) (X : C₁) :
    (Functor.mapDerivedCategorySquareIso e).hom.app ((DerivedCategory.singleFunctor C₁ 0).obj X) ≫
        B.mapDerivedCategory.map ((L.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
          (B.mapDerivedCategorySingleFunctor 0).hom.app (L.obj X) =
      R.mapDerivedCategory.map ((T.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (R.mapDerivedCategorySingleFunctor 0).hom.app (T.obj X) ≫
          (DerivedCategory.singleFunctor C₄ 0).map (e.hom.app X) := by
  have hl := L.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app X
  have hB := B.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app (L.obj X)
  have ht := csu_hom (T.mapDerivedCategoryFactors.app ((single C₁ (.up ℤ) 0).obj X)) _ _
    (T.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app X)
  have hR := csu_hom (R.mapDerivedCategoryFactors.app ((single C₂ (.up ℤ) 0).obj (T.obj X))) _ _
    (R.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app (T.obj X))
  exact csu_square DerivedCategory.Q DerivedCategory.Q DerivedCategory.Q R.mapDerivedCategory
    B.mapDerivedCategory (R.mapHomologicalComplex (.up ℤ)) (B.mapHomologicalComplex (.up ℤ))
    R.mapDerivedCategoryFactors.hom B.mapDerivedCategoryFactors.inv _ _ _ ht _ _ _ hl _ _ _ hB _ _
    hR _ (csu_complex e X) _
    (Functor.mapDerivedCategorySquareIso_hom_app_Q e ((single C₁ (.up ℤ) 0).obj X))

end Square

section Base

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]

variable (A S) in
/-- The structure map `A → S` as a map of `A`-modules. -/
@[expose] def baseOne : ModuleCat.of A A ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap A S)).obj (ModuleCat.of S S) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} (algebraMap A S)).obj (ModuleCat.of S S))
    { toFun := algebraMap A S
      map_add' := map_add (algebraMap A S)
      map_smul' := map_mul (algebraMap A S) }

variable (A S) in
/-- The structure map `A → S` in degree zero of the derived category. -/
@[expose] def baseClass : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap A S)).mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S)) :=
  (DerivedCategory.singleFunctor _ 0).map (baseOne A S) ≫
    ((ModuleCat.restrictScalars.{u} (algebraMap A S)).mapDerivedCategorySingleFunctor 0).inv.app _

/-- A map from `S` in degree zero is determined by the image of `1`. -/
theorem baseClass_universal (h : (algebraMap A S).Flat) :
    UniversalMap (ModuleCat.restrictScalars.{u} (algebraMap A S)).mapDerivedCategory
      (baseClass A S) :=
  universalMap_single (algebraMap A S) h _ (universalMap_one S)

variable (A S) in
/-- The structure map `A → S` in degree zero, in the next universe. -/
@[expose] def raisedBaseClass : (raise A).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A A)) ⟶
    (ModuleCat.restrictScalars.{u + 1} (algebraMap A S)).mapDerivedCategory.obj ((raise S).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S))) :=
  (raise A).map (baseClass A S) ≫ (restrictRaise (algebraMap A S)).hom.app _

/-- A map from the lift of `S` in degree zero is determined by the image of `1`. -/
theorem raisedBaseClass_universal (h : (algebraMap A S).Flat) :
    UniversalMap (ModuleCat.restrictScalars.{u + 1} (algebraMap A S)).mapDerivedCategory
      (raisedBaseClass A S) :=
  universalMap_raise (algebraMap A S) h _ (baseClass_universal h)

private theorem csu_base {C D : Type*} [Category* C] [Category* D] (W : C ⥤ D) {X Y Z : C} {P P' Q E F : D}
    (a : X ⟶ Y) (i : Z ⟶ Y) (i' : Y ⟶ Z) (hi : i' ≫ i = 𝟙 _) (r : W.obj Z ⟶ P) (v : P ⟶ P') (s : P' ⟶ E)
    (w : W.obj X ⟶ Q) (w' : W.obj Y ⟶ F) (a' : Q ⟶ F) (e : F ⟶ E) (h : W.map a ≫ w' = w ≫ a')
    (hr : r ≫ v ≫ s = W.map i ≫ w' ≫ e) :
    (W.map (a ≫ i') ≫ r) ≫ v ≫ s = w ≫ a' ≫ e := by
  rw [Category.assoc, hr, ← W.map_comp_assoc, Category.assoc, hi, Category.comp_id, reassoc_of% h]

/-- The lifted structure map, read in degree zero of the next universe. -/
theorem raisedBaseClass_single : raisedBaseClass A S ≫
      (ModuleCat.restrictScalars.{u + 1} (algebraMap A S)).mapDerivedCategory.map
        (((ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategorySingleFunctor 0).hom.app _) ≫
      ((ModuleCat.restrictScalars.{u + 1} (algebraMap A S)).mapDerivedCategorySingleFunctor 0).hom.app _ =
    ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map ((ModuleCat.uliftFunctor.{u + 1, u} A).map (baseOne A S)) ≫
        (DerivedCategory.singleFunctor _ 0).map ((liftRestrict (algebraMap A S)).hom.app _) :=
  csu_base (raise A) _ _ _
    (((ModuleCat.restrictScalars.{u} (algebraMap A S)).mapDerivedCategorySingleFunctor
      0).inv_hom_id_app _) _ _ _ _ _ _ _
    (((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.naturality
      (baseOne A S))
    (square_single (liftRestrict (algebraMap A S)) (ModuleCat.of S S))

/-- Two classes in degree zero of a complex of cochains on strings which send `1` to elements with
the same values at all the vertices are equal. -/
theorem raisedClass_ext {L : Type (u + 1)} [Category.{u} L] {G : L ⥤ ModuleCat.{u + 1} A}
    {E : DerivedCategory (ModuleCat.{u + 1} A)} (w : (stringTotal A).obj (chartStrings G) ≅ E)
    {a b : (raise A).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A A)) ⟶ E}
    (h : ∀ i, ∃ g g' : (ModuleCat.uliftFunctor.{u + 1, u} A).obj (ModuleCat.of A A) ⟶ G.obj i,
      a ≫ w.inv ≫ stringVertex G i =
        ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map g ∧
      b ≫ w.inv ≫ stringVertex G i =
        ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map g' ∧
      g.hom (ULift.up (1 : A)) = g'.hom (ULift.up (1 : A))) : a = b := by
  let e := ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).app
    (ModuleCat.of A A)
  have hp : Projective ((ModuleCat.uliftFunctor.{u + 1, u} A).obj (ModuleCat.of A A)) := by
    have : Module.Free A (ULift.{u + 1} A) := Module.Free.of_equiv ULift.moduleEquiv.symm
    exact ModuleCat.projective_of_categoryTheory_projective _
  refine (cancel_epi e.inv).mp ((cancel_mono w.inv).mp (stringTotal_hom_ext fun i => ?_))
  obtain ⟨g, g', hg, hg', he⟩ := h i
  have hgg : g = g' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hx : x = x.down • (ULift.up (1 : A) : ULift.{u + 1} A) := ULift.ext (mul_one _).symm
    rw [hx]
    exact (map_smul g.hom x.down _).trans ((congrArg (x.down • ·) he).trans
      (map_smul g'.hom x.down _).symm)
  subst hgg
  have hc (c : (raise A).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A A)) ⟶ E) : ((e.inv ≫ c) ≫ w.inv) ≫ stringVertex G i =
      e.inv ≫ c ≫ w.inv ≫ stringVertex G i :=
    (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  exact (hc a).trans ((congrArg (e.inv ≫ ·) (hg.trans hg'.symm)).trans (hc b).symm)

end Base

end Masullo.ADIV.StringCobar

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper StringCobar
attribute [local instance] HasDerivedCategory.standard

universe u

section Algebra

variable {S B : Type u} [CommRing S] [CommRing B] (ψ : S →+* B)
  {L : Type (u + 1)} [Category.{u} L] (T : L ⥤ CommAlgCat.{u} B)

/-- The structure map of an algebra in a diagram, in the next universe. -/
@[expose] def algebraUnit (i : L) : (ModuleCat.uliftFunctor.{u + 1, u} B).obj (ModuleCat.of B B) ⟶
    (modules B ⋙ ModuleCat.uliftFunctor.{u + 1, u} B).obj (T.obj i) :=
  scalarCochain (replacement T) ≫ algebraVertex T i

/-- The value of the unit at a vertex. -/
theorem totalUnit_vertex (i : L) : totalUnit (replacement T) ≫
    totalProjection (replacement T) (algebraVertex T i) =
      (DerivedCategory.singleFunctor _ 0).map (algebraUnit T i) :=
  class_projection _ (scalarCochain_d (replacement T)) (algebraVertex T i)

end Algebra

section Unit

private theorem csd_lift {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] (W : C ⥤ C') (W' : D ⥤ D') (V : D ⥤ C) (V' : D' ⥤ C') (r : V ⋙ W ⟶ W' ⋙ V')
    {X Z : C} {Y E : D} (x : X ⟶ V.obj Y) (a : Y ⟶ E) (c : X ⟶ Z) (z : Z ⟶ V.obj E)
    (h : x ≫ V.map a = c ≫ z) :
    (W.map x ≫ r.app Y) ≫ V'.map (W'.map a) = W.map c ≫ W.map z ≫ r.app E := by
  have n := r.naturality a
  simp only [Functor.comp_map] at n
  rw [Category.assoc, ← n, ← W.map_comp_assoc, h, W.map_comp, Category.assoc]

private theorem csd_level {C D : Type*} [Category* C] [Category* D] (W : C ⥤ D) {X K P : C}
    {S T Q R : D} (c : X ⟶ K) (σ : W.obj K ⟶ T) (v : T ⟶ Q) (i : S ⟶ W.obj X) (g : S ⟶ Q) (q : Q ⟶ R)
    (gq : S ⟶ R) (r : K ⟶ P) (j : W.obj P ⟶ R) (l : X ⟶ P) (m : S ⟶ R) {i' : W.obj X ⟶ S}
    (hi : i ≫ i' = 𝟙 _) (hg : g = i ≫ W.map c ≫ σ ≫ v) (hq : gq = g ≫ q)
    (h : σ ≫ v ≫ q = W.map r ≫ j) (hl : c ≫ r = l) (hm : W.map l ≫ j = i' ≫ m) : gq = m := by
  rw [hq, hg]
  simp only [Category.assoc]
  rw [h, ← W.map_comp_assoc, hl, hm, reassoc_of% hi]

private theorem csd_left {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C) {B K O Z P Q T : C}
    {Y X E : D} (x : B ⟶ V.obj Y) (a : Y ⟶ X) (t : X ⟶ E) (c : B ⟶ K) (y : K ⟶ V.obj X) (σ : K ⟶ O)
    (j : O ⟶ Z) (w : Z ≅ V.obj E) (v : Z ⟶ P) (v' : O ⟶ Q) (j' : Q ⟶ P) (e : B ⟶ T) (g : T ⟶ Q)
    (gj : T ⟶ P) (h : x ≫ V.map a = c ≫ y) (h₁ : y ≫ V.map t = σ ≫ j ≫ w.hom)
    (h₂ : j ≫ v = v' ≫ j') (h₃ : c ≫ σ ≫ v' = e ≫ g) (h₄ : gj = g ≫ j') :
    (x ≫ V.map (a ≫ t)) ≫ w.inv ≫ v = e ≫ gj := by
  rw [V.map_comp, reassoc_of% h, h₁, h₄]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h₂, reassoc_of% h₃]

private theorem csd_right {C D E : Type*} [Category* C] [Category* D] [Category* E] (R : E ⥤ D)
    (V : D ⥤ C) {B Z P T T₁ T₂ : C} {Y Y₁ Y₂ X₃ : D} {F₀ F F₁ : E} (x : B ⟶ V.obj Y)
    (w' : Y ⟶ Y₁) (b : Y₁ ⟶ Y₂) (r' : Y₂ ⟶ R.obj F₀) (tU : F₀ ⟶ F) (cv : F ⟶ F₁) (r₀ : R.obj F₁ ⟶ X₃)
    (w : Z ≅ V.obj (R.obj F)) (v : Z ⟶ P) (v₀ : V.obj X₃ ⟶ P) (u : F₀ ⟶ F₁) (r'' : R.obj F₀ ⟶ Y₂)
    (u' : Y₂ ⟶ X₃) (n : Y₁ ⟶ X₃) (v₁ : V.obj Y₁ ⟶ T₂) (n' : T₂ ⟶ P) (e : B ⟶ T) (o : T ⟶ T₁)
    {l : T₁ ⟶ T₂} {gg : T ⟶ P} (hr : r' ≫ r'' = 𝟙 _) (hu : tU ≫ cv = u) (hn : R.map u ≫ r₀ = r'' ≫ u')
    (hn' : n = b ≫ u') (hv : w.hom ≫ V.map (R.map cv ≫ r₀) ≫ v₀ = v) (hv₀ : V.map n ≫ v₀ = v₁ ≫ n')
    (hx : x ≫ V.map w' ≫ v₁ = e ≫ o ≫ l) (hg : gg = o ≫ l ≫ n') :
    (x ≫ V.map ((w' ≫ b ≫ r') ≫ R.map tU)) ≫ w.inv ≫ v = e ≫ gg := by
  have h : ((w' ≫ b ≫ r') ≫ R.map tU) ≫ R.map cv ≫ r₀ = w' ≫ n := by
    simp only [Category.assoc]
    rw [← R.map_comp_assoc, hu, hn, reassoc_of% hr, hn']
  rw [← hv, Category.assoc, Iso.inv_hom_id_assoc, ← V.map_comp_assoc, h, V.map_comp, Category.assoc,
    hv₀, reassoc_of% hx, hg]

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "M(" f ")" => markedCharts f N k p J
local notation "Site(" f ")" => Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)
local notation "Ext" => derivedBaseChange (algebraMap A Â)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit class of the cohomology of the
site, as a class in degree zero. -/
@[expose] def siteUnit : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
    Site(f) :=
  (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).hom.app (ModuleCat.of A A) ≫
    DerivedCategory.Plus.ι.map (chartUnitClass (levelFunctor f N k))

/-- The projections of the unit class of the site are the structure maps. -/
theorem siteUnit_projection (i : Index f) : siteUnit f N k ≫ siteProjection f N k i =
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (ModuleCat.ofHom
      (Y := (levelModules f N k).obj i) (Algebra.linearMap A ((levelFunctor f N k).obj i))) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (siteProjection_unit f N k i)).trans
    (Iso.hom_inv_id_app_assoc _ _ _))

/-- The unit class of the derived extension of scalars exists. -/
theorem extendedUnit_exists : ∃ a : (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj
      (ModuleCat.of Â Â) ⟶ (Ext).obj Site(f),
    baseClass A Â ≫ (restrictAdic G).map a = siteUnit f N k ≫
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (algebraMap A Â)).adjunction.unit.app _ :=
  (baseClass_universal (completedBase_flat N)).exists _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit class of the derived extension of
scalars of the cohomology of the site: the `Â`-linear extension of the unit class of the site. -/
def extendedUnit : (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj
    (ModuleCat.of Â Â) ⟶ (Ext).obj Site(f) := (extendedUnit_exists f N k).choose

/-- The restriction of `extendedUnit` to the original base is the unit class of the site. -/
theorem extendedUnit_def : baseClass A Â ≫ (restrictAdic G).map (extendedUnit f N k) =
    siteUnit f N k ≫ (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (algebraMap A Â)).adjunction.unit.app _ :=
  (extendedUnit_exists f N k).choose_spec

/-- The lift of `extendedUnit` restricts to the lift of the unit class of the site. -/
theorem raisedUnit_def : raisedBaseClass A Â ≫ (restrictAdicRaised G).map
      ((raise Â).map (extendedUnit f N k)) = (raise A).map (siteUnit f N k) ≫ scalarUnit f N k :=
  csd_lift (raise A) (raise Â) (restrictAdic G) (restrictAdicRaised G)
    (restrictRaise (algebraMap A Â)).hom _ _ _ _ (extendedUnit_def f N k)

/-- The unit class of the site at a vertex of the cochains on strings. -/
theorem siteStrings_unit (i : Masullo.PartII.Chapter2.Chart f × SimplexCategory) :
    ∃ g : (ModuleCat.uliftFunctor.{u + 1, u} A).obj (ModuleCat.of A A) ⟶ (origDiagram f N k).obj i,
      (raise A).map (siteUnit f N k) ≫ (siteStrings f N k).hom ≫ stringVertex (origDiagram f N k) i =
        ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map g ∧
      ∀ r : ℕ+, (limit.π ((Functor.curry.obj (levelModules f N k)).obj i) (OrderDual.toDual r)).hom
        (g.hom (ULift.up (1 : A))).down = (1 : i.1.Level N k i.2.len r) := by
  let W := ModuleCat.uliftFunctor.{u + 1, u} A
  let e := (W.mapDerivedCategorySingleFunctor 0).app (ModuleCat.of A A)
  obtain ⟨g, hg⟩ := (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map_surjective
    (e.inv ≫ (raise A).map (siteUnit f N k) ≫ (siteStrings f N k).hom ≫
      stringVertex (origDiagram f N k) i)
  refine ⟨g, (Iso.inv_comp_eq e).mp hg.symm, fun r => ?_⟩
  let q := limit.π ((Functor.curry.obj (levelModules f N k)).obj i) (OrderDual.toDual r)
  let l := ModuleCat.ofHom (Y := (levelModules f N k).obj (i, OrderDual.toDual r))
    (Algebra.linearMap A ((levelFunctor f N k).obj (i, OrderDual.toDual r)))
  have h : g ≫ W.map q = W.map l := by
    refine (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map_injective ?_
    exact csd_level (raise A) _ _ _ _ _ _ _ _ _ _ _ e.inv_hom_id hg (Functor.map_comp _ _ _)
      (siteStrings_vertex f N k i r) (siteUnit_projection f N k (i, OrderDual.toDual r))
      ((W.mapDerivedCategorySingleFunctor 0).hom.naturality l)
  have h₁ := congrArg ULift.down (ConcreteCategory.congr_hom h (ULift.up (1 : A)))
  exact h₁.trans (map_one (algebraMap A ((levelFunctor f N k).obj (i, OrderDual.toDual r))))

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map `chartMap` carries the unit class of the
site to the unit of `K_p`. -/
theorem chartMap_one [Smooth f] : (raise Â).map (extendedUnit f N k) ≫ chartMap f N k p J =
    degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
      (restrictBase J.prism p).map (totalUnit (KpAlgebra f N k p J)) := by
  refine (raisedBaseClass_universal (completedBase_flat N)).ext ?_
  refine raisedClass_ext (markedValue f N k p J) fun i => ?_
  obtain ⟨g, hg, hr⟩ := siteStrings_unit f N k i
  let j := (jointMap f N k p J M(f)).app i
  let W := ModuleCat.uliftFunctor.{u + 1, u} A
  let W' := ModuleCat.uliftFunctor.{u + 1, u} Â
  let V₀ := ModuleCat.restrictScalars.{u + 1} (algebraMap A Â)
  let R₀ := ModuleCat.restrictScalars.{u + 1} (toCompletedBase J.prism p)
  let T := (M(f)).test ⋙ PrismTest.rings (J.structureMap f) J.normalization p
  let n := W'.map (baseUnitMap J.prism p) ≫ R₀.map (algebraUnit T i)
  let g' : W.obj (ModuleCat.of A A) ⟶ (markedModules f N k p J M(f)).obj i :=
    W.map (baseOne A Â) ≫ (liftRestrict (algebraMap A Â)).hom.app _ ≫ V₀.map n
  refine ⟨g ≫ j, g', csd_left (restrictAdicRaised G) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (raisedUnit_def f N k) (chartMap_unit f N k p J) (stringMap_vertex (jointMap f N k p J M(f)) i)
    hg (Functor.map_comp _ _ _), ?_, ?_⟩
  · let s₀ := DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0
    exact csd_right (restrictBase J.prism p) (restrictAdicRaised G) _ _ _ _ _ _ _
      (markedValue f N k p J) _ _ _ _ _ _ _ _ _ _
      ((R₀.mapDerivedCategorySingleFunctor 0).inv_hom_id_app _) (totalUnit_vertex T i)
      ((R₀.mapDerivedCategorySingleFunctor 0).hom.naturality (algebraUnit T i))
      ((DerivedCategory.singleFunctor (ModuleCat.{u + 1} Â) 0).map_comp
        (W'.map (baseUnitMap J.prism p)) (R₀.map (algebraUnit T i))) (markedValue_vertex f N k p J i)
      ((V₀.mapDerivedCategorySingleFunctor 0).hom.naturality n)
      (raisedBaseClass_single (A := A) (S := Â))
      ((s₀.map_comp _ _).trans (congrArg (_ ≫ ·) (s₀.map_comp _ _)))
  · have h₁ := jointMap_one f N k p J M(f) i (g.hom (ULift.up (1 : A))) hr
    refine h₁.trans (congrArg ULift.up ?_)
    let ψ := (algebraMap (CompletedBase J.prism p) (T.obj i)).comp
      ((toCompletedBase J.prism p).comp (algebraMap A Â))
    exact (map_one ψ).symm

end Unit

end Masullo.ADIV.PrimewiseComparisonUncompleted
