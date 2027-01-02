module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalChange

/-! Complete II.3.8.4.1, p. 211. The unit section of the completed fibre. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery Generic AlgebraicTopology LiftConstants
attribute [local instance] AffineCris.cochainSigns ResidueFibre.enough

open scoped Simplicial
/-- Constant integral sections. -/
@[expose] def integers : AddCommGrpCat.{u+1} := AddCommGrpCat.of (ULift.{u+1} ℤ)

section
local notation "U" => Coherent.upper ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
variable (X : CosimplicialObject CommRingCat.{u})

/-- The additive map sending the generator to the multiplicative identity. -/
@[expose] def one (A : CommRingCat.{u}) : integers.{u} ⟶ (U).obj A :=
  AddCommGrpCat.ofHom (ULift.ringEquiv.symm.toRingHom.toAddMonoidHom.comp
    ((Int.castRingHom A).toAddMonoidHom.comp ULift.ringEquiv.toRingHom.toAddMonoidHom))

theorem one_value (A : CommRingCat.{u}) :
    one A (ULift.up (1 : ℤ)) = ULift.up (1 : A) := congrArg ULift.up (Int.cast_one (R := A))

theorem one_natural {A B : CommRingCat.{u}} (f : A ⟶ B) :
    one A ≫ (U).map f = one B :=
  ConcreteCategory.hom_ext _ _ fun x ↦ congrArg ULift.up (map_intCast f.hom x.down)

local notation "L" => CategoryTheory.Functor.obj (alternatingCofaceMapComplex _) (X ⋙ (U))

private theorem cycle : one (X.obj ⦋0⦌) ≫ (L).d 0 1 = 0 := by
  have hd : (L).d 0 1 = AlternatingCofaceMapComplex.objD (X ⋙ (U)) 0 :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (X ⋙ (U))) 0
  rw [hd]
  unfold AlternatingCofaceMapComplex.objD CosimplicialObject.δ
  rw [Fin.sum_univ_two]
  erw [Preadditive.comp_add]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
  erw [Preadditive.comp_neg, one_natural (X.map (SimplexCategory.δ (0 : Fin 2))),
    one_natural (X.map (SimplexCategory.δ (1 : Fin 2))), add_neg_cancel]

/-- The actual degree-zero Laurent cocycle. -/
def cocycle : (single₀ _).obj integers.{u} ⟶ (L) :=
  (fromSingle₀Equiv _ _).symm ⟨_, cycle X⟩

theorem cocycle_zero : (cocycle X).f 0 = one (X.obj ⦋0⦌) :=
  fromSingle₀Equiv_symm_apply_f_zero _ _

variable {X} {Y : CosimplicialObject CommRingCat.{u}}
theorem cocycle_map (f : X ⟶ Y) :
    cocycle X ≫ (alternatingCofaceMapComplex _).map (Functor.whiskerRight f (U)) = cocycle Y := by
  apply from_single_hom_ext
  erw [comp_f, cocycle_zero, cocycle_zero]
  exact one_natural (f.app ⦋0⦌)
end

/-- The source of the integral fixed section, before reduction. -/
@[expose] def scalar : DerivedCategory AddCommGrpCat.{u+1} :=
  Q.obj (((single₀ _).obj integers.{u}).extend ComplexShape.embeddingUpNat)

private def trivialSection :
    scalar.{u} ⟶ FixedRecovery.fixed (𝟙 ((single₀ _).obj integers.{u})) :=
  Q.map (mappingCocone.lift _ (𝟙 _) 0 (by
    rw [extendMap_id, sub_self]
    simp))

section
variable {K L : CochainComplex AddCommGrpCat.{u+1} ℕ}
    {a : K ⟶ K} {b : L ⟶ L}
    {x : (single₀ _).obj integers.{u} ⟶ K} {y : (single₀ _).obj integers.{u} ⟶ L}

/-- Pass a degree-zero fixed cocycle into the shifted cone using zero homotopy. -/
def sectionOf (h : x ≫ a = x) : scalar.{u} ⟶ FixedRecovery.fixed a :=
  trivialSection ≫ induced (show 𝟙 _ ≫ x = x ≫ a from (id_comp x).trans h.symm)

theorem sectionOf_map (h : x ≫ a = x) (k : y ≫ b = y)
    {f : K ⟶ L} (hf : a ≫ f = f ≫ b) (hw : x ≫ f = y) :
    sectionOf h ≫ induced hf = sectionOf k := by
  unfold sectionOf
  rw [assoc]
  exact congrArg (trivialSection ≫ ·) (induced_comp _ _ _ hw)
end

/-- The section of a strict fixed cocycle is represented by its extension
by zero, with zero null-homotopy in the Frobenius fibre. -/
theorem sectionOf_eq {K : CochainComplex AddCommGrpCat.{u+1} ℕ} {a : K ⟶ K}
    {x : (single₀ _).obj integers.{u} ⟶ K} (h : x ≫ a = x) :
    sectionOf h = Q.map (ResidueFibre.into (ShortComplex.mk
      (extendMap x ComplexShape.embeddingUpNat) (𝟙 _ - extendMap a ComplexShape.embeddingUpNat)
      (by rw [Preadditive.comp_sub, comp_id, ← extendMap_comp, h, sub_self]))) := by
  let E := ComplexShape.embeddingUpNat
  let S := ShortComplex.mk (𝟙 _) (𝟙 _ - extendMap (𝟙 ((single₀ _).obj integers.{u})) E)
    (by rw [extendMap_id, sub_self, comp_zero])
  let T := ShortComplex.mk (extendMap x E) (𝟙 _ - extendMap a E)
    (by rw [Preadditive.comp_sub, comp_id, ← extendMap_comp, h, sub_self])
  have e : extendMap (𝟙 _) E ≫ extendMap x E = extendMap x E ≫ extendMap a E := by
    rw [extendMap_id, id_comp, ← extendMap_comp, h]
  let f : S ⟶ T := ShortComplex.homMk (𝟙 _) (extendMap x E) (extendMap x E)
    rfl (FiniteFixed.sub_comm _ _ _ e).symm
  have k := ResidueFibre.into_natural f
  erw [id_comp] at k
  exact (Q.map_comp _ _).symm.trans (congrArg Q.map k)

/-- The section of an invariant integer cocycle is induced from the
identity using the trivial homotopy. -/
theorem sectionOf_trivial_eq {K : CochainComplex AddCommGrpCat.{u+1} ℕ} {a : K ⟶ K}
    {x : (single₀ _).obj integers.{u} ⟶ K} (h : x ≫ a = x) :
    sectionOf h = Q.map (mappingCocone.lift
      (𝟙 _ - extendMap (𝟙 ((single₀ _).obj integers.{u})) ComplexShape.embeddingUpNat)
      (𝟙 _) 0 (by rw [extendMap_id, sub_self]; simp)) ≫
      induced (show 𝟙 _ ≫ x = x ≫ a from (id_comp x).trans h.symm) := by
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
