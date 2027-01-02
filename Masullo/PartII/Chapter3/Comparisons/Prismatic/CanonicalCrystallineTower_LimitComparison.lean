module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Augmentation
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Algebra.Homology.DerivedCategory.Products

/-!
# The value of a limit is the derived limit of the values

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `a : X ⟶ T` be a map from a constant diagram to a tower such that `0 → X → ∏ Tₙ → ∏ Tₙ → 0` is
exact. Let `F` be an additive functor which preserves limits of towers. Then `augmentation F a K I`
is an isomorphism. If `F` also preserves injective objects and countable products, we compose it
with `towerLimitIso` and get one isomorphism `derivedLimitComparison` from `F K` to the derived
limit of the object `towerValuePlus F I` of the derived category of towers.

The isomorphism is defined by the resolutions alone. It is natural in `a`, and its composite with
the projection to the level `n` is the canonical map induced by `X ⟶ T.obj n`, for any resolution
of `T.obj n`. Milnor triangles are used only to prove that it is invertible.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open Opposite Marked

variable {E A : Type*} [Category* E] [Abelian E] [Category* A] [Abelian A]
  (F : E ⥤ A) [F.Additive]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "lw" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ E A) F
local notation "limT" => (lim : (ℕᵒᵖ ⥤ A) ⥤ A)
local notation:max "ev" j:arg => Functor.obj (evaluation ℕᵒᵖ E) j

section Terms

variable [EnoughInjectives E] [HasProductsOfShape ℕ E] [F.PreservesInjectiveObjects]
  [HasProductsOfShape ℕ A] [PreservesLimitsOfShape (Discrete ℕ) F]

/-- The strict complex of towers has injective terms. -/
theorem towerComplex_injective {T : ℕᵒᵖ ⥤ E} (I : InjectiveResolution T) (q : ℤ) :
    Injective ((towerComplex F I).X q) := by
  have : HasProductsOfShape ℕᵒᵖ A :=
    hasLimitsOfShape_of_equivalence (Discrete.equivalence equivToOpposite)
  have : HasProductsOfShape ℕᵒᵖ E :=
    hasLimitsOfShape_of_equivalence (Discrete.equivalence equivToOpposite)
  have : PreservesLimitsOfShape (Discrete ℕᵒᵖ) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence equivToOpposite) F
  have := levelwise_preservesInjective (J := ℕᵒᵖ) F
  exact (lw).injective_obj (I.cochainComplex.X q)

end Terms

section Invertible

variable [HasProductsOfShape ℕ E] {X : E} {T : ℕᵒᵖ ⥤ E} (a : (Functor.const ℕᵒᵖ).obj X ⟶ T)

/-- The difference map of a tower kills the image of a constant diagram. -/
theorem constant_zero : Pi.lift (fun n : ℕ => a.app (op n)) ≫
    milnorMap (fun n => T.obj (op n)) (fun n => T.map (stepDown n)) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, milnorMap_π, Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    zero_comp, sub_eq_zero]
  exact (Category.id_comp _).symm.trans (a.naturality (stepDown n))

-- Two maps from an object of degree zero to the first term of a Milnor triangle with terms in
-- nonnegative degrees agree when they agree after the projections.
private theorem milnor_unique [HasDerivedCategory E] [HasProductsOfShape ℕ (DerivedCategory E)]
    {V : ℕ → DerivedCategory E} (t : ∀ n, V (n+1) ⟶ V n) {L M : DerivedCategory E}
    (b : ∀ n, M ⟶ V n) {δ} (h : Triangle.mk (Pi.lift b) (milnorMap V t) δ ∈
      distTriang (DerivedCategory E)) [L.IsLE 0] [∀ n, (V n).IsGE 0] {u v : L ⟶ M}
    (huv : ∀ n, u ≫ b n = v ≫ b n) : u = v := by
  rw [← sub_eq_zero]
  have hw : (u - v) ≫ Pi.lift b = 0 := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.sub_comp, huv, sub_self, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ h ((shiftFunctor _ (1 : ℤ)).map (u - v)) (by
    exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ hw).trans (Functor.map_zero _ _ _)))
  have hg0 : g = 0 := by
    apply Pi.hom_ext
    intro n
    have := TStructure.t.isLE_shift L 0 1 (-1)
    rw [zero_comp]
    exact TStructure.t.zero_of_isLE_of_isGE (g ≫ Pi.π V n) (-1) 0 (by lia) inferInstance
      inferInstance
  rw [hg0, zero_comp] at hg
  exact (shiftFunctor (DerivedCategory E) (1 : ℤ)).map_injective (hg.trans
    (Functor.map_zero _ _ _).symm)

private theorem resolution_isLE [HasDerivedCategory E] (K : InjectiveResolution X) :
    (resolved (𝟭 E) K).IsLE 0 :=
  TStructure.t.isLE_of_iso (asIso (Q.map K.ι')) 0

private theorem resolution_isGE [HasDerivedCategory E] (K : InjectiveResolution X) :
    (resolved (𝟭 E) K).IsGE 0 :=
  inferInstanceAs ((Q.obj K.cochainComplex).IsGE 0)

variable [HasExactLimitsOfShape (Discrete ℕ) E] [HasLimitsOfShape ℕᵒᵖ E]

private theorem augmentation_isIso_identity [HasDerivedCategory E]
    (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (K : InjectiveResolution X) (I : InjectiveResolution T) :
    IsIso (augmentation (𝟭 E) a K I) := by
  have : HasProductsOfShape ℕ (DerivedCategory E) :=
    Stacks.DerivedProducts.hasProductsOfShape_nat
  have := CochainComplex.isKInjective_of_injective K.cochainComplex 0
  have (n : ℕ) := CochainComplex.isKInjective_of_injective
    (levelResolution (op n) I).cochainComplex 0
  obtain ⟨_, h₁⟩ := resolved_milnor (𝟭 E) (fun n => T.map (stepDown n)) (fun n => a.app (op n))
    (constant_zero a) hS K.ι' (fun n => (levelResolution (op n) I).ι')
    (fun n => (extension (a.app (op n)) K (levelResolution (op n) I)).hom')
    (fun n => (imageTrans ((evaluation ℕᵒᵖ E).map (stepDown n)) I).hom')
    (fun n => (extension (a.app (op n)) K (levelResolution (op n) I)).ι'_comp_hom')
    (fun n => by exact (imageTrans ((evaluation ℕᵒᵖ E).map (stepDown n)) I).ι'_comp_hom')
  have (q : ℤ) : Injective ((towerComplex (𝟭 E) I).X q) :=
    inferInstanceAs (Injective (I.cochainComplex.X q))
  let r (n : ℕ) : Q.obj (levelComplex (towerComplex (𝟭 E) I) n) ≅
      resolved (𝟭 E) (levelResolution (op n) I) :=
    Q.mapIso ((mc (𝟭 E)).mapIso (imageComplexIso (ev (op n)) I))
  let t (n : ℕ) : resolved (𝟭 E) (levelResolution (op (n+1)) I) ⟶
      resolved (𝟭 E) (levelResolution (op n) I) :=
    Q.map ((mc (𝟭 E)).map (imageTrans ((evaluation ℕᵒᵖ E).map (stepDown n)) I).hom')
  let b (n : ℕ) := Q.map (limitLevel (towerComplex (𝟭 E) I) n) ≫ (r n).hom
  obtain ⟨_, h₂⟩ := milnor_transport _ t _ b (Iso.refl _) r
    (fun n => (Category.id_comp _).symm)
    (fun n => by
      have h := congrArg (fun t => Q.map ((mc (𝟭 E)).map t))
        (imageComplexIso_trans ((evaluation ℕᵒᵖ E).map (stepDown n)) I)
      simp only [Functor.map_comp] at h
      exact h)
    (injective_milnor (towerComplex (𝟭 E) I))
  have := resolution_isLE K
  have (n : ℕ) := resolution_isGE (levelResolution (op n) I)
  obtain ⟨e, he⟩ := milnor_compare t t _ b (fun n => Iso.refl _)
    (fun n => (Category.comp_id _).trans (Category.id_comp _).symm) ⟨_, h₁⟩ ⟨_, h₂⟩
  have h : augmentation (𝟭 E) a K I = e.hom := milnor_unique t b h₂ fun n =>
    (augmentation_level (𝟭 E) a K I n).trans ((Category.comp_id _).symm.trans (he n).symm)
  rw [h]
  exact e.isIso_hom

/-- If `X` is the limit of `T` and the difference map of `T` is surjective, then the canonical map
to the limit of the strict tower of values is an isomorphism. -/
theorem augmentation_isIso [HasLimitsOfShape ℕᵒᵖ A] [HasDerivedCategory A]
    [PreservesLimitsOfShape ℕᵒᵖ F] (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (K : InjectiveResolution X) (I : InjectiveResolution T) :
    IsIso (augmentation F a K I) :=
  letI := HasDerivedCategory.standard E
  augmentation_isIso_of_identity F a K I (augmentation_isIso_identity a hS K I)

end Invertible

section Bounded

variable [HasDerivedCategory (ℕᵒᵖ ⥤ A)]

/-- The strict complex of towers as a bounded below complex. -/
@[expose] def towerPlus {T : ℕᵒᵖ ⥤ E} (I : InjectiveResolution T) :
    CochainComplex.Plus (ℕᵒᵖ ⥤ A) :=
  ⟨towerComplex F I, 0, by unfold towerComplex; infer_instance⟩

/-- The object `towerValue F I` in the bounded below derived category of towers. -/
@[expose] def towerValuePlus {T : ℕᵒᵖ ⥤ E} (I : InjectiveResolution T) :
    DerivedCategory.Plus (ℕᵒᵖ ⥤ A) :=
  Plus.Q.obj (towerPlus F I)

/-- The underlying object of `towerValuePlus` is `towerValue`. -/
theorem towerValuePlus_eq {T : ℕᵒᵖ ⥤ E} (I : InjectiveResolution T) :
    Plus.ι.obj (towerValuePlus F I) = towerValue F I := rfl

/-- The map of bounded below objects induced by a map of towers. -/
@[expose] def towerValuePlusMap {T T' : ℕᵒᵖ ⥤ E} (g : T ⟶ T') (I : InjectiveResolution T)
    (I' : InjectiveResolution T') : towerValuePlus F I ⟶ towerValuePlus F I' :=
  Plus.ι.preimage (towerValueMap F g I I')

/-- The underlying map is the canonical map `towerValueMap`. -/
theorem towerValuePlusMap_eq {T T' : ℕᵒᵖ ⥤ E} (g : T ⟶ T') (I : InjectiveResolution T)
    (I' : InjectiveResolution T') :
    Plus.ι.map (towerValuePlusMap F g I I') = towerValueMap F g I I' :=
  Plus.ι.map_preimage _

/-- The isomorphism of bounded below objects induced by an isomorphism of towers. -/
@[expose] def towerValuePlusIso {T T' : ℕᵒᵖ ⥤ E} (e : T ≅ T') (I : InjectiveResolution T)
    (I' : InjectiveResolution T') : towerValuePlus F I ≅ towerValuePlus F I' :=
  Plus.ι.preimageIso (towerValueIso F e I I')

/-- The underlying isomorphism is the canonical isomorphism `towerValueIso`. -/
theorem towerValuePlusIso_eq {T T' : ℕᵒᵖ ⥤ E} (e : T ≅ T') (I : InjectiveResolution T)
    (I' : InjectiveResolution T') :
    (towerValuePlusIso F e I I').hom = towerValuePlusMap F e.hom I I' := rfl

end Bounded

section Derived

variable [HasDerivedCategory (ℕᵒᵖ ⥤ A)] [HasDerivedCategory A]
  [EnoughInjectives (ℕᵒᵖ ⥤ A)] [EnoughInjectives E] [HasLimitsOfShape ℕᵒᵖ A]
  [HasLimitsOfShape ℕᵒᵖ E] [HasProductsOfShape ℕ E] [HasExactLimitsOfShape (Discrete ℕ) E]
  [HasProductsOfShape ℕ A] [F.PreservesInjectiveObjects]
  [PreservesLimitsOfShape (Discrete ℕ) F] [PreservesLimitsOfShape ℕᵒᵖ F]
  {X : E} {T : ℕᵒᵖ ⥤ E} (a : (Functor.const ℕᵒᵖ).obj X ⟶ T)

private def strictLimitIso (I : InjectiveResolution T) :
    Q.obj ((mc (limT)).obj (towerComplex F I)) ≅
      Plus.ι.obj ((towerLimit A).obj (towerValuePlus F I)) :=
  have (q : ℤ) : Injective ((towerPlus F I).obj.X q) := towerComplex_injective F I q
  towerLimitIso (towerPlus F I)

/-- If `X` is the limit of `T` and the difference map of `T` is surjective, then the value of `F`
on `X` is the derived limit of the values of `F` on `T`. The isomorphism is determined by `a`. -/
def derivedLimitComparison (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (K : InjectiveResolution X) (I : InjectiveResolution T) :
    resolved F K ≅ Plus.ι.obj ((towerLimit A).obj (towerValuePlus F I)) :=
  letI := augmentation_isIso F a hS K I
  asIso (augmentation F a K I) ≪≫ strictLimitIso F I

private theorem paste_leg {C : Type*} [Category* C] {x l m v v' w z : C} {f : x ⟶ l} {e : l ⟶ m}
    {g : m ⟶ v} {i : v ⟶ v'} {j : v' ⟶ w} {k : w ⟶ z} {c : l ⟶ v'} {d : x ⟶ w} {r : x ⟶ z}
    (h : e ≫ g ≫ i = c) (h' : f ≫ c ≫ j = d) (h'' : d ≫ k = r) :
    (f ≫ e) ≫ g ≫ i ≫ j ≫ k = r := by
  subst h h' h''
  simp only [Category.assoc]

/-- The comparison followed by the projection to the level `n` is the canonical map induced by
`X ⟶ T.obj n`. The resolution `K'` of `T.obj n` is arbitrary. -/
theorem derivedLimitComparison_level
    (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (K : InjectiveResolution X) (I : InjectiveResolution T) (n : ℕ)
    (K' : InjectiveResolution (T.obj (op n))) :
    (derivedLimitComparison F a hS K I).hom ≫ towerLimitLeg (op n) (towerValuePlus F I) ≫
        (towerValueLevelIso F (op n) I K').hom = resolvedMap F (a.app (op n)) K K' :=
  paste_leg (towerLimitLeg_unit (op n) (towerPlus F I)) (augmentation_level F a K I n)
    ((resolvedMap_comp F _ _ _ _ _).trans
      (congrArg (fun t => resolvedMap F t K K') (Category.comp_id _)))

private theorem paste_natural {C : Type*} [Category* C] {x x' l l' m m' : C} {f : x ⟶ l}
    {e : l ⟶ m} {t : m ⟶ m'} {c : l ⟶ l'} {e' : l' ⟶ m'} {g : x ⟶ x'} {f' : x' ⟶ l'}
    (h : c ≫ e' = e ≫ t) (h' : f ≫ c = g ≫ f') : (f ≫ e) ≫ t = g ≫ f' ≫ e' := by
  rw [Category.assoc, ← h, ← Category.assoc, h', Category.assoc]

/-- The comparison is natural in the constant diagram and in the tower. -/
theorem derivedLimitComparison_natural {X' : E} {T' : ℕᵒᵖ ⥤ E}
    (a' : (Functor.const ℕᵒᵖ).obj X' ⟶ T')
    (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (hS' : (ShortComplex.mk _ _ (constant_zero a')).ShortExact)
    (g : X ⟶ X') (t : T ⟶ T') (h : a ≫ t = (Functor.const ℕᵒᵖ).map g ≫ a')
    (K : InjectiveResolution X) (I : InjectiveResolution T)
    (K' : InjectiveResolution X') (I' : InjectiveResolution T') :
    (derivedLimitComparison F a hS K I).hom ≫
        Plus.ι.map ((towerLimit A).map (towerValuePlusMap F t I I')) =
      resolvedMap F g K K' ≫ (derivedLimitComparison F a' hS' K' I').hom := by
  let u : towerPlus F I ⟶ towerPlus F I' :=
    ObjectProperty.homMk ((mc (lw)).map (extension t I I').hom')
  have hu : Plus.Q.map u = towerValuePlusMap F t I I' :=
    Plus.ι.map_injective (towerValuePlusMap_eq F t I I').symm
  have (q : ℤ) : Injective ((towerPlus F I).obj.X q) := towerComplex_injective F I q
  have (q : ℤ) : Injective ((towerPlus F I').obj.X q) := towerComplex_injective F I' q
  rw [← hu]
  exact paste_natural (towerLimitIso_naturality u) (augmentation_natural F a a' g t h K I K' I')

end Derived

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
