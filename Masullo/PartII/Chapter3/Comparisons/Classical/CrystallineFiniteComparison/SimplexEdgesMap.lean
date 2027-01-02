module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexEdges
public import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Algebra.Homology.MapTotalComplex
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Change of coefficients for the two strict edges. In particular this
compares small modules with their images under universe enlargement. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "N" => ComplexShape.up ℕ
local notation "E" => ComplexShape.embeddingUpNat
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H N
local notation:max "mz" H:arg => Functor.mapHomologicalComplex H (ComplexShape.up ℤ)

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive]

/-- The two extension comparisons have opposite orientations. -/
theorem extend_exchange (K : CochainComplex A ℕ) :
    (mapExtendIso F K E).inv = (mapHomologicalComplexExtendIso F K E).hom := by
  rw [← cancel_epi (mapExtendIso F K E).hom, Iso.hom_inv_id]
  ext k : 1
  rw [comp_f, mapExtendIso_hom_f, id_f]
  change 𝟙 (F.obj (extend.X K ((E).r k))) =
    (mapExtendXIso F K ((E).r k)).hom ≫ (extendMapXIso F K ((E).r k)).hom
  cases (E).r k with
  | none => exact (F.map_isZero (extend.isZero_X K rfl)).eq_of_src _ _
  | some i => erw [mapExtendXIso_hom_some, Category.id_comp]; rfl

variable {I : Type*} [Category* I]
local notation "P" => I × SimplexCategory
local notation:max "W" J:arg => Functor.obj (Functor.whiskeringRight J _ _) F
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ A)
  (CategoryTheory.Prod.fst I SimplexCategory)

/-- Postcomposition exchanges with the alternating coface complex. -/
@[expose] def altIso :
    (W P) ⋙ alt ≅ alt ⋙ mc (W I) :=
  Functor.isoWhiskerLeft (Functor.curry ⋙ Functor.flipping.functor)
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso (W I)).symm

theorem altIso_f (D : P ⥤ A) (n : ℕ) : ((altIso F).hom.app D).f n = 𝟙 _ := rfl

section
private theorem fibre_finite (n : ℕ) :
    Finite ↥(ComplexShape.π N N N ⁻¹' {n}) := by
  let S := ↥(ComplexShape.π N N N ⁻¹' {n})
  have h (x : S) : x.val.1 + x.val.2 = n := x.property
  refine Finite.of_injective (fun x : S => (⟨x.val.1, by have := h x; omega⟩ : Fin (n+1))) ?_
  intro x y e
  have he : x.val.1 = y.val.1 := congrArg Fin.val e
  exact Subtype.ext (Prod.ext he (by have := h x; have := h y; omega))

theorem preserve_fibre [PreservesFiniteColimits F] (n : ℕ) :
    PreservesColimitsOfShape (Discrete ↥(ComplexShape.π N N N ⁻¹' {n})) F := by
  have := fibre_finite n
  let := Fintype.ofFinite (↥(ComplexShape.π N N N ⁻¹' {n}))
  infer_instance
end

variable [HasCountableCoproducts (I ⥤ A)] [HasCountableCoproducts (I ⥤ B)]
    [PreservesFiniteColimits F]

section
theorem whisker_finite : PreservesFiniteColimits (W I) := by
  apply preservesFiniteColimits_of_evaluation
  intro i
  exact comp_preservesFiniteColimits ((evaluation I A).obj i) F

attribute [local instance] whisker_finite

/-- Compare the total of the raised bicomplex to the raised total.
Only the finite coproducts on individual antidiagonals are used. -/
@[expose] def totalIso (V : CochainComplex (P ⥤ A) ℕ) :
    L.obj ((mc (W P)).obj V) ≅ (mc (W I)).obj (L.obj V) :=
  letI := preserve_fibre (W I)
  (totalFunctor _ N N N).mapIso ((NatIso.mapHomologicalComplex (altIso F) N).app V) ≪≫
    TotalMap.totalIso (c₁₂ := N) (W I) (bicomplex V)

theorem ι_totalIso (V : CochainComplex (P ⥤ A) ℕ)
    (q n k : ℕ) (h : q + n = k) :
    (bicomplex ((mc (W P)).obj V)).ιTotal N q n k h ≫ (totalIso F V).hom.f k =
      (W I).map ((bicomplex V).ιTotal N q n k h) := by
  let t : bicomplex ((mc (W P)).obj V) ≅ TotalMap.mapBicomplex (W I) (bicomplex V) :=
    (NatIso.mapHomologicalComplex (altIso F) N).app V
  change _ ≫ (total.map t.hom N ≫ TotalMap.totalMap (W I) (bicomplex V)).f k = _
  erw [comp_f, ← Category.assoc, ιTotal_map]
  have he : (t.hom.f q).f n = 𝟙 _ := rfl
  erw [he, Category.id_comp]
  exact TotalMap.ι_totalMapf (c₁₂ := N) (W I) (bicomplex V) k q n h

end

variable {V T : CochainComplex (I × SimplexCategory ⥤ A) ℕ}
    {D : I × SimplexCategory ⥤ A} {X : CochainComplex (I ⥤ A) ℕ}

theorem totalIso_natural (f : V ⟶ T) :
    L.map ((mc (W P)).map f) ≫ (totalIso F T).hom =
      (totalIso F V).hom ≫ (mc (W I)).map (L.map f) := by
  ext k : 1
  refine total.hom_ext N (fun q n h => ?_)
  erw [comp_f, comp_f, ← Category.assoc, ι_L_map, Category.assoc, ι_totalIso,
    ← Category.assoc, ι_totalIso, Functor.mapHomologicalComplex_map_f,
    ← Functor.map_comp, ι_L_map, Functor.map_comp]
  rfl

/-- The canonical transport of an augmentation to the new coefficients. -/
@[expose] def mapAug (e : (CochainComplex.single₀ _).obj D ⟶ V) :
    (CochainComplex.single₀ _).obj ((W P).obj D) ⟶ (mc (W P)).obj V :=
  (singleMapHomologicalComplex (W P) N 0).inv.app D ≫ (mc (W P)).map e

theorem mapAug_zero (e : (CochainComplex.single₀ _).obj D ⟶ V) :
    (mapAug F e).f 0 = (W P).map (e.f 0) := by
  dsimp only [mapAug]
  erw [comp_f, singleMapHomologicalComplex_inv_app_self, Category.assoc,
    Functor.mapHomologicalComplex_map_f]
  simp

theorem j_totalIso (e : (CochainComplex.single₀ _).obj D ⟶ V) :
    j (mapAug F e) ≫ (totalIso F V).hom =
      (altIso F).hom.app D ≫ (mc (W I)).map (j e) := by
  ext n : 1
  rw [comp_f, comp_f]
  erw [j_f, Category.assoc, ι_totalIso, mapAug_zero,
    altIso_f, Category.id_comp, Functor.mapHomologicalComplex_map_f, j_f, Functor.map_comp]
  rfl

/-- Strict cones transport termwise. -/
@[expose] def mapCone (s : (mc pull).obj X ⟶ V) :
    (mc ((Functor.whiskeringLeft _ _ B).obj (CategoryTheory.Prod.fst I SimplexCategory))).obj
      ((mc (W I)).obj X) ⟶ (mc (W P)).obj V := (mc (W P)).map s

theorem a_totalIso (s : (mc pull).obj X ⟶ V) :
    a (mapCone F s) ≫ (totalIso F V).hom = (mc (W I)).map (a s) := by
  ext q : 1
  erw [comp_f, a_f, Category.assoc, ι_totalIso, Functor.mapHomologicalComplex_map_f _ N (a s),
    a_f, Functor.map_comp]
  rfl

/-- The integer comparison ends in the diagram raised after extension. -/
@[expose] def totalIsoInt (V : CochainComplex (P ⥤ A) ℕ) :
    (L.obj ((mc (W P)).obj V)).extend E ≅ (mz (W I)).obj ((L.obj V).extend E) :=
  ((E).extendFunctor _).mapIso (totalIso F V) ≪≫ mapHomologicalComplexExtendIso (W I) (L.obj V) E

@[expose] def altIsoInt (D : P ⥤ A) :
    (alt.obj ((W P).obj D)).extend E ≅ (mz (W I)).obj ((alt.obj D).extend E) :=
  ((E).extendFunctor _).mapIso ((altIso F).app D) ≪≫ mapHomologicalComplexExtendIso (W I) (alt.obj D) E

section
private theorem exchange_square {X Y : CochainComplex A ℕ} {X₁ Y₁ : CochainComplex B ℕ}
    (f : X ⟶ Y) (g : X₁ ⟶ Y₁) (x : X₁ ⟶ (mc F).obj X) (y : Y₁ ⟶ (mc F).obj Y)
    (h : g ≫ y = x ≫ (mc F).map f) :
    extendMap g E ≫ extendMap y E ≫ (mapHomologicalComplexExtendIso F Y E).hom =
      (extendMap x E ≫ (mapHomologicalComplexExtendIso F X E).hom) ≫ (mz F).map (extendMap f E) := by
  rw [← cancel_mono (mapHomologicalComplexExtendIso F Y E).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Category.assoc, mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc, Iso.hom_inv_id_assoc, ← extendMap_comp, ← extendMap_comp, h]
end

attribute [local instance] whisker_finite

theorem jInt_totalIso (e : (CochainComplex.single₀ _).obj D ⟶ V) :
    jInt (mapAug F e) ≫ (totalIsoInt F V).hom =
      (altIsoInt F D).hom ≫ (mz (W I)).map (jInt e) :=
  exchange_square (W I) _ _ _ _ (j_totalIso F e)

theorem aInt_totalIso (s : (mc pull).obj X ⟶ V) :
    aInt (mapCone F s) ≫ (totalIsoInt F V).hom =
      (mapHomologicalComplexExtendIso (W I) X E).hom ≫ (mz (W I)).map (aInt s) := by
  have h := exchange_square (W I) (a s) (a (mapCone F s)) (𝟙 _) (totalIso F V).hom
    (by rw [Category.id_comp, a_totalIso])
  rw [extendMap_id, Category.id_comp] at h
  exact h

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges
