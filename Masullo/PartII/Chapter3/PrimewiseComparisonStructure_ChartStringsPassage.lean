module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsExact
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsPassage_Imports

/-!
# The derived limit over all indices as cochains on strings

Complete, Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.2, p. 202 (setup). For a diagram `M` on
`I × ℕ+ᵒᵈ` with surjective transition maps in the precision, the derived limit of `M`, lifted to the
next universe, is the complex of cochains on strings in `I` with values in the limits over the
precision (`precisionStrings`, `precisionStrings_isIso`). The comparison is compatible with the
projections to all the indices (`precisionStrings_point`) and with restriction
(`precisionStrings_reindex`).
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] ChartSite.instHasLimitsModule ChartSite.instGrothendieckDiagram
  ChartSite.instLimAdditive

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F
local notation "[" X "]₀" => ChartSite.inDegreeZero X

variable {A : Type u} [CommRing A]

variable (A) in
/-- The exact lift to the next universe on bounded below derived categories. -/
@[expose] def raisePlus :
    DerivedCategory.Plus (ModuleCat.{u} A) ⥤ DerivedCategory.Plus (ModuleCat.{u + 1} A) :=
  (ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategoryPlus

section Comparison

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]
  [EssentiallySmall.{u} (I × ℕ+ᵒᵈ)] (M : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)

variable (A I) in
/-- The limit over all indices, in the next universe. -/
@[expose] def raisedLimit : (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u + 1} A :=
  lim ⋙ ModuleCat.uliftFunctor.{u + 1, u} A

/-- The limit in the next universe is additive. -/
instance raisedLimit_additive : (raisedLimit A I).Additive :=
  inferInstanceAs ((lim : (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ _) ⋙
    ModuleCat.uliftFunctor.{u + 1, u} A).Additive

variable (A I) in
/-- The comparison of the two lifts of the derived limit. -/
@[expose] def raiseArrow : Q ⋙ R(raisedLimit A I) ⟶
    Q ⋙ ChartSite.derivedLimit A (I × ℕ+ᵒᵈ) ⋙ raisePlus A :=
  derivedLift lim (ModuleCat.uliftFunctor.{u + 1, u} A)

/-- The comparison of the two lifts of the derived limit is an isomorphism. -/
theorem raiseArrow_isIso (K : CochainComplex.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)) :
    IsIso ((raiseArrow A I).app K) :=
  derivedLift_isIso lim (ModuleCat.uliftFunctor.{u + 1, u} A) K

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The passage from the derived limit over all the
indices to the derived limit over `I` of the limits over the precision. -/
@[expose] def precisionPassage (hM : SurjectivePrecision M) : R(raisedLimit A I).obj (Q.obj [M]₀) ⟶
    R((lim : (I ⥤ ModuleCat.{u + 1} A) ⥤ _)).obj (Q.obj [(precisionLimit A I).obj M]₀) :=
  comparisonAlong (raisedLimit A I) (precisionLimit A I) lim (iteratedLimit A I) [M]₀
      (precisionLimit_unit_isIso M hM) ≫
    R((lim : (I ⥤ ModuleCat.{u + 1} A) ⥤ _)).map
      (Q.map (zeroMap (precisionLimit A I) (𝟙 ((precisionLimit A I).obj M))))

/-- The passage to the iterated limit is an isomorphism. -/
theorem precisionPassage_isIso (hM : SurjectivePrecision M) : IsIso (precisionPassage M hM) := by
  have h₀ : @IsIso _ _ (raisedLimit A I) _ (iteratedLimit A I) := iteratedLimit_isIso
  have h₁ := comparisonAlong_isIso (raisedLimit A I) (precisionLimit A I) lim (iteratedLimit A I)
    precisionLimit_injective [M]₀ (precisionLimit_unit_isIso M hM)
  have h₂ := zeroMap_isIso (precisionLimit A I) (𝟙 ((precisionLimit A I).obj M)) inferInstance
  exact IsIso.comp_isIso' h₁ (Functor.map_isIso _ _)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived limit over all the indices, in the next
universe, is the complex of cochains on strings with values in the limits over the precision. -/
@[expose] def precisionStrings (hM : SurjectivePrecision M) :
    (raisePlus A).obj ((ChartSite.derivedLimit A (I × ℕ+ᵒᵈ)).obj (Q.obj [M]₀)) ⟶
      Q.obj (stringPlus ((precisionLimit A I).obj M)) :=
  @inv _ _ _ _ _ (raiseArrow_isIso [M]₀) ≫ precisionPassage M hM ≫
    stringArrow ((precisionLimit A I).obj M)

/-- The comparison with cochains on strings is an isomorphism. -/
theorem precisionStrings_isIso (hM : SurjectivePrecision M) : IsIso (precisionStrings M hM) := by
  have h₁ := raiseArrow_isIso [M]₀
  have h₂ := precisionPassage_isIso M hM
  have h₃ := stringArrow_isIso ((precisionLimit A I).obj M)
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h₂ h₃)

end Comparison

/-! ### Pasting -/

section Paste
variable {C : Type*} [Category* C]

private theorem csm_value_paste {E : Type*} [Category* E] (V : E ⥤ C) {X₀ X₁ X₂ : E}
    {Y₀ Y₁ Y₂ Z₀ : C} (z : X₀ ⟶ X₁) (x : X₁ ⟶ X₂) (p : X₀ ⟶ X₂) (y : V.obj X₁ ⟶ Y₀)
    (z' : Y₀ ⟶ Y₁) (x' : Y₁ ⟶ Y₂) (x'' : Y₀ ⟶ V.obj X₂) (w : V.obj X₂ ⟶ Y₂) (q : V.obj X₀ ⟶ Z₀)
    (t : Z₀ ⟶ Y₁) (c : Z₀ ⟶ Y₂) (h₁ : z ≫ x = p ≫ 𝟙 _) (h₂ : y ≫ x'' = V.map x ≫ 𝟙 _)
    (h₃ : z' ≫ x' = x'' ≫ w) (h₄ : t ≫ x' = c ≫ 𝟙 _) (n : V.map p ≫ w = q ≫ c) :
    (V.map z ≫ y ≫ z') ≫ x' = (q ≫ t) ≫ x' := by
  rw [Category.comp_id] at h₁ h₂ h₄
  rw [Category.assoc, Category.assoc, Category.assoc, h₃, h₄, ← n, reassoc_of% h₂, ← h₁,
    V.map_comp, Category.assoc]

private theorem csm_point_paste {T Γ L L₁ S V₁ V₂ Z Z₁ F WF : C} (θ : Γ ⟶ T) (hθ : IsIso θ)
    (c : Γ ⟶ L) (z : L ⟶ L₁) (s : L₁ ⟶ S) (p : S ⟶ V₁) (d : L₁ ⟶ V₂) (y : V₂ ⟶ V₁) (w : V₁ ⟶ Z)
    (d' : L ⟶ Z₁) (z' : Z₁ ⟶ V₂) (w' : Z₁ ⟶ F) (q : F ⟶ Z) (a : Γ ⟶ F) (x : F ⟶ WF) (x' : WF ⟶ F)
    (l : T ⟶ WF) (h₁ : θ ≫ l = a ≫ x) (h₂ : c ≫ d' ≫ w' = a) (h₃ : s ≫ p = d ≫ y)
    (h₄ : z ≫ d = d' ≫ z') (h₅ : z' ≫ y ≫ w = w' ≫ q) (h₆ : x ≫ x' = 𝟙 _) :
    (inv θ ≫ (c ≫ z) ≫ s) ≫ p ≫ w = l ≫ x' ≫ q := by
  rw [← cancel_epi θ, reassoc_of% h₁, reassoc_of% h₆, ← h₂]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [reassoc_of% h₃, reassoc_of% h₄, h₅]

private theorem csm_sections_paste {T T' L L₁ L' V V' F : C} (ρ : T ⟶ L) (l : L ⟶ L₁)
    (k : L₁ ⟶ L') (π' : L' ⟶ V') (q' : V' ⟶ F) (π₁ : L₁ ⟶ V) (π : L ⟶ V) (e : V ⟶ V')
    (q : V ⟶ F) (t : T ⟶ F) (s : T ⟶ T') (ρ' : T' ⟶ L') (t' : T' ⟶ F) (h₁ : l ≫ π₁ = π)
    (h₂ : k ≫ π' = π₁ ≫ e) (h₃ : e ≫ q' = q) (h₄ : ρ ≫ π ≫ q = t) (h₅ : ρ' ≫ π' ≫ q' = t')
    (h₆ : s ≫ t' = t) : ((ρ ≫ l ≫ k) ≫ π') ≫ q' = ((s ≫ ρ') ≫ π') ≫ q' := by
  simp only [Category.assoc]
  rw [h₅, h₆, reassoc_of% h₂, h₃, reassoc_of% h₁, h₄]

private theorem csm_reindex_paste {T T₁ T' Γ Γ₁ Γ' L L₁ L' S S' : C} (θ : Γ ⟶ T)
    (hθ : IsIso θ) (θ₁ : Γ₁ ⟶ T₁) (θ' : Γ' ⟶ T') (hθ' : IsIso θ') (p : T ⟶ T₁) (q : T₁ ⟶ T')
    (δ : Γ ⟶ Γ₁) (δ' : Γ₁ ⟶ Γ') (c : Γ ⟶ L) (s : L ⟶ S) (c' : Γ' ⟶ L') (s' : L' ⟶ S')
    (ε : L ⟶ L₁) (ε' : L₁ ⟶ L') (t : S ⟶ S') (h₁ : θ ≫ p = δ ≫ θ₁) (h₂ : θ₁ ≫ q = δ' ≫ θ')
    (h₃ : c ≫ ε ≫ ε' = (δ ≫ δ') ≫ c') (h₄ : (ε ≫ ε') ≫ s' = s ≫ t) :
    (p ≫ q) ≫ inv θ' ≫ c' ≫ s' = (inv θ ≫ c ≫ s) ≫ t := by
  rw [← cancel_epi θ, Category.assoc, reassoc_of% h₁, reassoc_of% h₂, IsIso.hom_inv_id_assoc]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← h₄, ← reassoc_of% h₃]
  simp only [Category.assoc]

end Paste

/-! ### The value at a vertex -/

section Vertex

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]
  [EssentiallySmall.{u} (I × ℕ+ᵒᵈ)] (M : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
  (i : I) (r : ℕ+ᵒᵈ)

variable (A) in
/-- The value of a diagram at an index, in the next universe. -/
@[expose] def raisedValue : (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u + 1} A :=
  valueAt A (I × ℕ+ᵒᵈ) (i, r) ⋙ ModuleCat.uliftFunctor.{u + 1, u} A

/-- The value at an index is additive. -/
instance raisedValue_additive : (raisedValue A i r).Additive :=
  inferInstanceAs (valueAt A (I × ℕ+ᵒᵈ) (i, r) ⋙ ModuleCat.uliftFunctor.{u + 1, u} A).Additive

/-- The value at an index preserves finite limits. -/
instance raisedValue_limits : PreservesFiniteLimits (raisedValue A i r) :=
  inferInstanceAs (PreservesFiniteLimits
    (valueAt A (I × ℕ+ᵒᵈ) (i, r) ⋙ ModuleCat.uliftFunctor.{u + 1, u} A))

/-- The value at an index preserves finite colimits. -/
instance raisedValue_colimits : PreservesFiniteColimits (raisedValue A i r) :=
  inferInstanceAs (PreservesFiniteColimits
    (valueAt A (I × ℕ+ᵒᵈ) (i, r) ⋙ ModuleCat.uliftFunctor.{u + 1, u} A))

/-- The projection of the limit over the precision to the precision `r`. -/
@[expose] def precisionValue : precisionLimit A I ⋙ vertexValue A i ⟶ raisedValue A i r where
  app X := (projectionLift A).map (limit.π ((Functor.curry.obj X).obj i) r)
  naturality _ _ f := ((projectionLift A).map_comp _ _).symm.trans ((congrArg (projectionLift A).map
    (limMap_π ((Functor.curry.map f).app i) r)).trans ((projectionLift A).map_comp _ _))

/-- A map of modules, in degree zero. -/
@[expose] def zeroHom {X Y : ModuleCat.{u + 1} A} (f : X ⟶ Y) : [X]₀ ⟶ [Y]₀ :=
  ObjectProperty.homMk ((HomologicalComplex.single _ (.up ℤ) 0).map f)

private theorem csm_zero {X Y : ModuleCat.{u + 1} A} (f : X ⟶ Y) :
    (zeroHom f).hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ f := by
  refine (congrArg (· ≫ _) (HomologicalComplex.single_map_f_self (.up ℤ) 0 f)).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem csm_value_zero : (vertexValue A i).mapCochainComplexPlus.map
      (zeroMap (precisionLimit A I) (𝟙 ((precisionLimit A I).obj M))) ≫
    zeroMap (vertexValue A i) (X := (precisionLimit A I).obj M) (𝟙 _) ≫
      zeroHom ((precisionValue i r).app M) =
    (precisionValue i r).mapCochainComplexPlus.app [M]₀ ≫ zeroMap (raisedValue A i r) (𝟙 _) := by
  refine to_inDegreeZero_ext ?_
  let P := precisionLimit A I
  have h₁ := zeroMap_zero P (𝟙 (P.obj M))
  have h₂ := zeroMap_zero (vertexValue A i) (X := P.obj M) (𝟙 _)
  have h₃ := csm_zero ((precisionValue i r).app M)
  have h₄ := zeroMap_zero (raisedValue A i r) (X := M) (𝟙 _)
  have n := (precisionValue i r).naturality (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom
  exact csm_value_paste (vertexValue A i) _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ n

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The value of cochains on strings at the constant
string at `i` and the precision `r` is the derived projection to the index `(i, r)`. -/
theorem precisionStrings_point (hM : SurjectivePrecision M) :
    precisionStrings M hM ≫ Q.map (stringPoint ((precisionLimit A I).obj M) i ≫
      zeroHom ((precisionValue i r).app M)) =
    (raisePlus A).map ((limitProjection A (i, r)).app [M]₀) ≫
      (exactFactor (ModuleCat.uliftFunctor.{u + 1, u} A)).inv.app
        ((valueAt A (I × ℕ+ᵒᵈ) (i, r)).mapCochainComplexPlus.obj [M]₀) ≫
          Q.map (zeroMap (raisedValue A i r) (X := M) (𝟙 _)) := by
  let P := precisionLimit A I
  let W := ModuleCat.uliftFunctor.{u + 1, u} A
  let s : raisedLimit A I ⟶ raisedValue A i r := Functor.whiskerRight (limitValue A (i, r)) W
  let z := zeroMap P (𝟙 (P.obj M))
  have h₁ := derivedLift_value lim W (valueAt A (I × ℕ+ᵒᵈ) (i, r)) (limitValue A (i, r))
    (limitProjection A (i, r)) (NatTrans.congr_app (limitProjection_fac A (i, r))) [M]₀
  have h₂ := comparisonAlong_value (raisedLimit A I) P lim (iteratedLimit A I) (vertexValue A i)
    (raisedValue A i r) (vertexLimit A i) s (precisionValue i r) (fun X => iteratedLimit_π X i r)
    [M]₀ (precisionLimit_unit_isIso M hM)
  have h₃ := stringArrow_point (P.obj M) i
  have h₄ : R((lim : (I ⥤ ModuleCat.{u + 1} A) ⥤ _)).map (Q.map z) ≫
      (derivedPoint A i).app [P.obj M]₀ = (derivedPoint A i).app (P.mapCochainComplexPlus.obj [M]₀) ≫
        Q.map ((vertexValue A i).mapCochainComplexPlus.map z) := (derivedPoint A i).naturality z
  have h₅ := congrArg Q.map (csm_value_zero M i r)
  rw [Q.map_comp, Q.map_comp, Q.map_comp] at h₅
  have h₆ := (exactFactor W).hom_inv_id_app ((valueAt A (I × ℕ+ᵒᵈ) (i, r)).mapCochainComplexPlus.obj [M]₀)
  rw [Q.map_comp]
  exact csm_point_paste _ (raiseArrow_isIso [M]₀) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆

end Vertex

/-! ### Restriction -/

section Restriction

variable {I I' : Type (u + 1)} [Category.{u} I] [Category.{u} I'] [EssentiallySmall.{u} I]
  [EssentiallySmall.{u} I'] [EssentiallySmall.{u} (I × ℕ+ᵒᵈ)] [EssentiallySmall.{u} (I' × ℕ+ᵒᵈ)]
  {M : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A} {M' : I' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A}
  (v : I' ⥤ I)
  (m : (reindex A (v.prod (𝟭 ℕ+ᵒᵈ))).obj M ⟶ M')

/-- Maps to a limit over the precision are determined by their components. -/
theorem precisionLimit_ext {X : ModuleCat.{u + 1} A} {F : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A}
    {f g : X ⟶ (projectionLift A).obj (limit F)}
    (h : ∀ r, f ≫ (projectionLift A).map (limit.π F r) = g ≫ (projectionLift A).map (limit.π F r)) :
    f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
  refine Concrete.limit_ext F _ _ fun r => ?_
  exact congrArg ULift.down (ConcreteCategory.congr_hom (h r) x)

/-- The identity maps from the diagram at `v i` to the restricted diagram at `i`. -/
@[expose] def precisionUnit (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (i : I') :
    (Functor.curry.obj X).obj (v.obj i) ⟶
      (Functor.curry.obj ((reindex A (v.prod (𝟭 ℕ+ᵒᵈ))).obj X)).obj i where
  app r := 𝟙 (X.obj (v.obj i, r))
  naturality r r' g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg (fun t => X.map (X := (v.obj i, r)) (Y := (v.obj i, r')) (t, g))
      (v.map_id i).symm

private theorem csm_limMap {F G H K : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A} {α : F ⟶ G} {β : G ⟶ K}
    {α' : F ⟶ H} {β' : H ⟶ K} (h : ∀ r, α.app r ≫ β.app r = α'.app r ≫ β'.app r) :
    (projectionLift A).map (limMap α) ≫ (projectionLift A).map (limMap β) =
      (projectionLift A).map (limMap α') ≫ (projectionLift A).map (limMap β') := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (limit.hom_ext fun r => ?_)
  simp only [Category.assoc, limMap_π, limMap_π_assoc, h]

/-- The limit over the precision of a restricted diagram. -/
@[expose] def precisionReindex : precisionLimit A I ⋙ pullDiagrams A v ⟶
    reindex A (v.prod (𝟭 ℕ+ᵒᵈ)) ⋙ precisionLimit A I' where
  app X :=
    { app := fun i => (projectionLift A).map (limMap (precisionUnit v X i))
      naturality := fun i j g => by
        exact csm_limMap (α := (Functor.curry.obj X).map (v.map g))
          (β := precisionUnit v X j) (α' := precisionUnit v X i)
          (β' := (Functor.curry.obj ((reindex A (v.prod (𝟭 ℕ+ᵒᵈ))).obj X)).map g)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  naturality X Y f := by
    refine NatTrans.ext (funext fun i => ?_)
    exact csm_limMap (α := (Functor.curry.map f).app (v.obj i)) (β := precisionUnit v Y i)
      (α' := precisionUnit v X i)
      (β' := (Functor.curry.map ((reindex A (v.prod (𝟭 ℕ+ᵒᵈ))).map f)).app i)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- The components of `precisionReindex`. -/
theorem precisionReindex_π (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (i : I') (r : ℕ+ᵒᵈ) :
    ((precisionReindex v).app X).app i ≫ (projectionLift A).map (limit.π ((Functor.curry.obj
      ((reindex A (v.prod (𝟭 ℕ+ᵒᵈ))).obj X)).obj i) r) =
        (projectionLift A).map (limit.π ((Functor.curry.obj X).obj (v.obj i)) r) :=
  ((projectionLift A).map_comp _ _).symm.trans (congrArg (projectionLift A).map
    ((limMap_π _ _).trans (Category.comp_id _)))

private theorem csm_sections (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) :
    (iteratedLimit A I).app X ≫ (limitPull v).app ((precisionLimit A I).obj X) ≫
        lim.map ((precisionReindex v).app X) =
      (Functor.whiskerRight (limitRestriction (V := ModuleCat.{u} A) (v.prod (𝟭 ℕ+ᵒᵈ)))
        (ModuleCat.uliftFunctor.{u + 1, u} A)).app X ≫
          (iteratedLimit A I').app ((reindex A (v.prod (𝟭 ℕ+ᵒᵈ))).obj X) := by
  refine limit.hom_ext fun i => precisionLimit_ext fun r => ?_
  let U := v.prod (𝟭 ℕ+ᵒᵈ)
  let G := (precisionLimit A I).obj X
  let G' := (precisionLimit A I').obj ((reindex A U).obj X)
  have h₁ : (limitPull v).app G ≫ limit.π (v ⋙ G) i = limit.π G (v.obj i) := limit.pre_π G v i
  have h₂ : lim.map ((precisionReindex v).app X) ≫ limit.π G' i =
      limit.π (v ⋙ G) i ≫ ((precisionReindex v).app X).app i := limit.map_π _ _
  have h₃ := precisionReindex_π v X i r
  have h₄ := iteratedLimit_π X (v.obj i) r
  have h₅ := iteratedLimit_π ((reindex A U).obj X) i r
  have h₆ : (projectionLift A).map (limit.pre X U) ≫
      (projectionLift A).map (limit.π ((reindex A U).obj X) (i, r)) =
        (projectionLift A).map (limit.π X (v.obj i, r)) :=
    ((projectionLift A).map_comp _ _).symm.trans
      (congrArg (projectionLift A).map (limit.pre_π X U (i, r)))
  exact csm_sections_paste _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The comparison with cochains on strings
commutes with restriction along `v`. -/
theorem precisionStrings_reindex (hM : SurjectivePrecision M) (hM' : SurjectivePrecision M')
    (hm : IsIso m)
    (a : v ⋙ (precisionLimit A I).obj M ⟶ (precisionLimit A I').obj M')
    (ha : ∀ i r, a.app i ≫ (projectionLift A).map (limit.π ((Functor.curry.obj M').obj i) r) =
      (projectionLift A).map (limit.π ((Functor.curry.obj M).obj (v.obj i)) r) ≫
        (projectionLift A).map (m.app (i, r))) :
    (raisePlus A).map ((limitPullback A (v.prod (𝟭 ℕ+ᵒᵈ))).app [M]₀ ≫
        (ChartSite.derivedLimit A (I' × ℕ+ᵒᵈ)).map
          (Q.map (zeroMap (reindex A (v.prod (𝟭 ℕ+ᵒᵈ))) m))) ≫ precisionStrings M' hM' =
      precisionStrings M hM ≫ Q.map (stringPullPlus v a) := by
  let U := v.prod (𝟭 ℕ+ᵒᵈ)
  let P := precisionLimit A I
  let P' := precisionLimit A I'
  let W := ModuleCat.uliftFunctor.{u + 1, u} A
  let s : raisedLimit A I ⟶ reindex A U ⋙ raisedLimit A I' :=
    Functor.whiskerRight (limitRestriction (V := ModuleCat.{u} A) U) W
  let δ := derivedChange (raisedLimit A I) (raisedLimit A I') (reindex A U) s
  have h₁ := derivedLift_change lim W lim (reindex A U) (limitRestriction (V := ModuleCat.{u} A) U)
    (limitPullback A U) (NatTrans.congr_app (limitPullback_fac A U)) [M]₀
  have h₂ := ((raiseArrow A I').naturality (zeroMap (reindex A U) m)).symm
  have h₀ : (pullDiagrams A v).map (𝟙 (P.obj M)) ≫ a =
      (precisionReindex v).app M ≫ P'.map m ≫ 𝟙 (P'.obj M') := by
    refine NatTrans.ext (funext fun i => precisionLimit_ext fun r => ?_)
    have n := (precisionValue i r).naturality m
    refine (congrArg (· ≫ _) (Category.id_comp (a.app i))).trans ((ha i r).trans ?_)
    refine Eq.trans ?_ (congrArg (fun t => (((precisionReindex v).app M).app i ≫ t) ≫ _)
      (Category.comp_id ((P'.map m).app i))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) n).symm
    exact (congrArg (· ≫ _) (precisionReindex_π v M i r)).symm.trans (Category.assoc _ _ _)
  have h₃ := comparisonAlong_zero_square (raisedLimit A I) P lim (iteratedLimit A I)
    (raisedLimit A I') P' lim (iteratedLimit A I') (reindex A U) (pullDiagrams A v) s (limitPull v)
    (precisionReindex v) (csm_sections v) δ (derivedChange_fac _ _ _ s) (derivedPull v)
    (derivedChange_fac _ _ _ (limitPull v)) (𝟙 (P.obj M)) a m hm (𝟙 (P'.obj M')) h₀
    (precisionLimit_unit_isIso M hM) (precisionLimit_unit_isIso M' hM')
    (exact_inverts (reindex A U) _ (exists_injectiveModel _).choose_spec.choose_spec)
  have h₄ := stringArrow_pull v a
  refine (congrArg (· ≫ _) ((raisePlus A).map_comp _ _)).trans ?_
  exact csm_reindex_paste _ (raiseArrow_isIso [M]₀) _ _ (raiseArrow_isIso [M']₀) _ _ _ _ _ _ _ _ _ _ _
    h₁ h₂ h₃ h₄

end Restriction

end Masullo.ADIV.StringCobar
