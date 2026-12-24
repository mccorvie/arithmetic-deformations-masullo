module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShuffle
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Mixed totalization of simplicial cochain complexes

The comparison follows the summand calculation of `SimplicialModuleShuffleTotal`.
The horizontal index is a natural number, contributing its negative to the
total cochain degree. Direct sums along the diagonals can be infinite.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂
  AlgebraicTopology

namespace Masullo.Complete.EInfinity.Mixed
open SimplicialShuffle
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "c" => ComplexShape.up ℤ
local notation "horiz" => ComplexShape.down ℕ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "Ch" E:max => CochainComplex E ℤ
local notation "T" X:max => HomologicalComplex₂.total (HomologicalComplex.extend X dn) c
local notation "Bic" E:max => HomologicalComplex₂ E horiz c

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [MonoidalClosed C]

scoped instance cochainCoproducts : HasCoproducts.{0} (Ch C) := ⟨fun _ => inferInstance⟩

section Koszul


theorem hexagon (X Y Z : CochainComplex C ℤ) :
    (α_ X Y Z).hom ≫ (tensorBraiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((tensorBraiding X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (tensorBraiding X Z).hom) := by
  ext n : 1
  apply mapBifunctor₁₂.hom_ext
  intro p q r e
  change p+q+r = n at e
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p+q) n rfl e]
  simp only [comp_f, Category.assoc]
  erw [ι_ι_associator_hom_assoc X Y Z p q r (p+q) (q+r) n rfl rfl e (by omega),
    ιTensorObj_tensorBraiding_hom_f_assoc, ComplexShape.σ_up_ℤ, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Preadditive.comp_zsmul,
    BraidedCategory.braiding_naturality_right_assoc,
    ι_ι_associator_hom Y Z X q r p (q+r) (p+r) n rfl (by omega) (by omega) (by omega)]
  erw [ι_whiskerRight_assoc, ← comp_whiskerRight_assoc, ιTensorObj_tensorBraiding_hom_f,
    ComplexShape.σ_up_ℤ, Units.smul_def, zsmul_whiskerRight, Preadditive.zsmul_comp,
    comp_whiskerRight, Category.assoc,
    ι_ι_associator_hom_assoc Y X Z q p r (p+q) (p+r) n (by omega) rfl (by omega) (by omega),
    ι_whiskerLeft, ← whiskerLeft_comp_assoc, ιTensorObj_tensorBraiding_hom_f,
    ComplexShape.σ_up_ℤ, Units.smul_def, whiskerLeft_zsmul]
  simp only [whiskerLeft_comp, Category.assoc, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    smul_smul, mul_add, Int.negOnePow_add, Units.val_mul, BraidedCategory.hexagon_forward_assoc]
  rfl

theorem hexagon' (X Y Z : CochainComplex C ℤ) :
    (α_ X Y Z).inv ≫ (tensorBraiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (tensorBraiding Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((tensorBraiding X Z).hom ▷ Y) := by
  apply (Iso.inv_eq_inv
    ((α_ X Y Z).symm ≪≫ tensorBraiding (X ⊗ Y) Z ≪≫ (α_ Z X Y).symm)
    (whiskerLeftIso X (tensorBraiding Y Z) ≪≫ (α_ X Z Y).symm ≪≫
      whiskerRightIso (tensorBraiding X Z) Y)).1
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    tensorBraiding_inv, Category.assoc]
  exact hexagon Z X Y

/-- The signed braiding on unbounded cochain complexes over symmetric coefficients. -/
scoped instance cochainSymmetric : SymmetricCategory (CochainComplex C ℤ) where
  braiding X Y := tensorBraiding X Y
  braiding_naturality_right X _ _ f := tensorBraiding_hom_naturality (𝟙 X) f
  braiding_naturality_left f Z := tensorBraiding_hom_naturality f (𝟙 Z)
  hexagon_forward := hexagon
  hexagon_reverse := hexagon'
  symmetry X Y := tensorBraiding_hom_comp_tensorBraiding_hom X Y

@[reassoc]
theorem ι_braiding (X Y : CochainComplex C ℤ) (p q n : ℤ) (h : p+q = n) :
    ιTensorObj X Y p q n h ≫ (β_ X Y).hom.f n =
      ((p*q).negOnePow : ℤ) • ((β_ (X.X p) (Y.X q)).hom ≫ ιTensorObj Y X q p n (by omega)) := by
  erw [ιTensorObj_tensorBraiding_hom_f, ComplexShape.σ_up_ℤ, Units.smul_def]

end Koszul
variable (X Y : Bic C)

/-- The inclusion from a Moore row of the mixed bicomplex. -/
@[expose] def incl (p : ℕ) (q i : ℤ) (a : q-p = i) :
    (X.X p).X q ⟶ (T X).X i :=
  (X.extendXIso dn (ComplexShape.embeddingDownNat_f p)).inv.f q ≫
    ιTotal (X.extend dn) c (-↑p) q i (show -(p:ℤ)+q = i by omega)

@[reassoc]
theorem incl_map {X Y : Bic C} (f : X ⟶ Y) (p : ℕ) (q i : ℤ) (a : q-p = i) :
    incl X p q i a ≫ (total.map (extendMap f dn) c).f i =
      (f.f p).f q ≫ incl Y p q i a := by
  have h : (X.extendXIso dn (ComplexShape.embeddingDownNat_f p)).inv ≫
      (extendMap f dn).f (-↑p) =
      f.f p ≫ (Y.extendXIso dn (ComplexShape.embeddingDownNat_f p)).inv := by
    rw [extendMap_f f dn (ComplexShape.embeddingDownNat_f p), Iso.inv_hom_id_assoc]
  have hq := congrArg (fun u ↦ HomologicalComplex.Hom.f u q) h
  simp only [comp_f] at hq
  rw [incl, incl, Category.assoc, ιTotal_map, ← Category.assoc, hq, Category.assoc]

section Summands

variable {M : C} {i : ℤ}

private def desc (f : ∀ p q (_ : q-(p:ℕ) = i), (X.X p).X q ⟶ M) : (T X).X i ⟶ M :=
  totalDesc (X.extend dn) fun j q (e : j+q = i) =>
    if h : j ≤ 0 then
      (X.extendXIso dn (i := (-j).toNat) (i' := j)
        (by rw [ComplexShape.embeddingDownNat_f]; omega)).hom.f q ≫
        f _ q (by omega)
    else 0

private theorem incl_desc (f : ∀ p q (_ : q-(p:ℕ) = i), (X.X p).X q ⟶ M)
    (p : ℕ) (q : ℤ) (a : q-p = i) :
    incl X p q i a ≫ desc X f = f p q a := by
  have aux (j : ℤ) (h : j ≤ 0) (e : j+q = i) (m : ℕ) (hm : (-j).toNat = m) :
      ιTotal (X.extend dn) c j q i e ≫ desc X f =
        (X.extendXIso dn (i := m) (i' := j)
          (by rw [ComplexShape.embeddingDownNat_f]; omega)).hom.f q ≫ f m q (by omega) := by
    subst m
    rw [desc, ι_totalDesc, dite_eq_left h]
  rw [incl, Category.assoc, aux _ (by omega) _ p (by omega), ← Category.assoc,
    ← comp_f, Iso.inv_hom_id, id_f, Category.id_comp]

variable {X} in
theorem incl_ext {f g : (T X).X i ⟶ M} (h : ∀ p q a, incl X p q i a ≫ f =
    incl X p q i a ≫ g) : f = g := by
  refine total.hom_ext c fun j q (a : j+q = i) => ?_
  by_cases hj : j ≤ 0
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, j = -↑p := ⟨(-j).toNat, by omega⟩
    have u := h p q (by omega)
    rw [incl, Category.assoc, Category.assoc] at u
    exact (cancel_epi _).mp u
  · exact ((HomologicalComplex.eval C c q).map_isZero
      (X.isZero_extend_X dn j (by intro p; rw [ComplexShape.embeddingDownNat_f]; omega))).eq_of_src _ _

private def cofan (i : ℤ) :
    IsColimit (Cofan.mk ((T X).X i)
      (fun a : {a : ℕ × ℤ // a.2 - a.1 = i} => incl X a.val.1 a.val.2 i a.property)) := by
  refine Cofan.IsColimit.mk _ (fun s => desc X fun p q a => s.inj ⟨(p,q),a⟩) ?_ ?_
  · intro s a
    exact incl_desc X (fun p q a => s.inj ⟨(p,q),a⟩) _ _ a.property
  · intro s m h
    exact incl_ext fun p q a => (h ⟨(p,q),a⟩).trans
      (incl_desc X (fun p q a => s.inj ⟨(p,q),a⟩) p q a).symm

private def mappedCofan (F : C ⥤ C) [PreservesColimitsOfSize.{0,0} F] (i : ℤ) :
    IsColimit (Cofan.mk (F.obj ((T X).X i))
      (fun a : {a : ℕ × ℤ // a.2 - a.1 = i} =>
        F.map (incl X a.val.1 a.val.2 i a.property))) := by
  exact isColimitCofanMkObjOfIsColimit F _ _ (cofan X i)

variable {X Y} {j : ℤ}

theorem mapped_ext (F : C ⥤ C) [PreservesColimitsOfSize.{0,0} F] {f g : F.obj ((T X).X i) ⟶ M}
    (h : ∀ p q (e : q-(p:ℕ) = i), F.map (incl X p q i e) ≫ f =
      F.map (incl X p q i e) ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (mappedCofan X F i) _ _ fun a => h _ _ a.property

private def mappedDesc (F : C ⥤ C) [PreservesColimitsOfSize.{0,0} F]
    (f : ∀ p q (_ : q-(p:ℕ) = i), F.obj ((X.X p).X q) ⟶ M) : F.obj ((T X).X i) ⟶ M :=
  Cofan.IsColimit.desc (mappedCofan X F i) fun a => f _ _ a.property

private theorem ι_mappedDesc (F : C ⥤ C) [PreservesColimitsOfSize.{0,0} F]
    (f : ∀ p q (_ : q-(p:ℕ) = i), F.obj ((X.X p).X q) ⟶ M) (p : ℕ) (q : ℤ) (e : q-(p:ℕ) = i) :
    F.map (incl X p q i e) ≫ mappedDesc (X := X) F f = f p q e :=
  Cofan.IsColimit.fac (mappedCofan X F i) (fun a => f _ _ a.property) ⟨(p, q), e⟩

theorem pair_ext {f g : (T X).X i ⊗ (T Y).X j ⟶ M}
    (h : ∀ p q r s (e : q-(p:ℕ) = i) (d : s-(r:ℕ) = j),
      (incl X p q i e ⊗ₘ incl Y r s j d) ≫ f =
      (incl X p q i e ⊗ₘ incl Y r s j d) ≫ g) : f = g := by
  refine mapped_ext (X := X) (i := i) (tensorRight ((T Y).X j)) fun p q e => ?_
  refine mapped_ext (X := Y) (i := j) (tensorLeft ((X.X p).X q)) fun r s d => ?_
  simpa only [tensorHom_def', Category.assoc] using! h p q r s e d

private def pairDesc
    (f : ∀ p q r s (_ : q-(p:ℕ) = i) (_ : s-(r:ℕ) = j), (X.X p).X q ⊗ (Y.X r).X s ⟶ M) :
    (T X).X i ⊗ (T Y).X j ⟶ M :=
  mappedDesc (X := X) (tensorRight _) fun p q e =>
    mappedDesc (X := Y) (tensorLeft _) fun r s d => f p q r s e d

private theorem ι_pairDesc
    (f : ∀ p q r s (_ : q-(p:ℕ) = i) (_ : s-(r:ℕ) = j), (X.X p).X q ⊗ (Y.X r).X s ⟶ M)
    (p : ℕ) (q : ℤ) (r : ℕ) (s : ℤ) (e : q-(p:ℕ) = i) (d : s-(r:ℕ) = j) :
    (incl X p q i e ⊗ₘ incl Y r s j d) ≫ pairDesc (X := X) (Y := Y) f =
      f p q r s e d := by
  rw [tensorHom_def', Category.assoc, pairDesc]
  erw [ι_mappedDesc (X := X) (tensorRight ((T Y).X j)) _ p q e,
    ι_mappedDesc (X := Y) (tensorLeft ((X.X p).X q)) _ r s d]

end Summands

/-- The summand of the tensor of totals with bidegrees `(p,q)` and `(r,s)`. -/
@[expose] def src (p : ℕ) (q : ℤ) (r : ℕ) (s i j n : ℤ) (a : q-(p:ℕ) = i) (b : s-(r:ℕ) = j) (e : i+j = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T X ⊗ T Y).X n :=
  (incl X p q i a ⊗ₘ incl Y r s j b) ≫ ιTensorObj (T X) (T Y) i j n e

/-- The same summand of the total of the tensor. -/
@[expose] def dst (p : ℕ) (q : ℤ) (r : ℕ) (s : ℤ) (i : ℕ) (j n : ℤ) (a : p+r = i) (b : q+s = j) (e : j-i = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  ιTensorObj (X.X p) (Y.X r) q s j b ≫ (ιTensorObj X Y p r i a).f j ≫
    incl (X ⊗ Y) i j n e

variable {X Y} in
theorem src_ext {n : ℤ} {M : C} {f g : (T X ⊗ T Y).X n ⟶ M}
    (h : ∀ (p : ℕ) (q : ℤ) (r : ℕ) (s i j : ℤ) (a : q-(p:ℕ) = i) (b : s-(r:ℕ) = j) (e : i+j = n),
      src X Y p q r s i j n a b e ≫ f = src X Y p q r s i j n a b e ≫ g) : f = g := by
  refine mapBifunctor.hom_ext fun i j e => pair_ext fun p q r s a b => ?_
  simpa only [src, Category.assoc] using h p q r s i j a b e

private def comparisonX (n : ℤ) : (T X ⊗ T Y).X n ⟶ (T (X ⊗ Y)).X n :=
  mapBifunctorDesc fun i j (e : i+j = n) =>
    pairDesc (X := X) (Y := Y) (i := i) (j := j) fun p q r s a b =>
      ((q*r).negOnePow : ℤ) • dst X Y p q r s (p+r) (q+s) n rfl rfl (by omega)

@[reassoc]
private theorem src_comparisonX (p : ℕ) (q : ℤ) (r : ℕ) (s i j n : ℤ) (a : q-(p:ℕ) = i) (b : s-(r:ℕ) = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ comparisonX X Y n =
      ((q*r).negOnePow : ℤ) • dst X Y p q r s (p+r) (q+s) n rfl rfl (by omega) := by
  rw [src, Category.assoc, comparisonX, ι_mapBifunctorDesc, ι_pairDesc]


section Differential

local notation "hor" X:max => D₁ (HomologicalComplex.extend X dn) c
local notation "ver" X:max => D₂ (HomologicalComplex.extend X dn) c
local notation "sg" x:max => (Int.negOnePow x : ℤ)

private theorem horizontal (p : ℕ) (q i : ℤ) (a : q-↑(p+1) = i) :
    incl X (p+1) q i a ≫ (hor X) i (i+1) =
      (X.d (p+1) p).f q ≫ incl X p q (i+1) (by omega) := by
  rw [incl, Category.assoc, ι_D₁, d₁_eq _ c
    (show (c).Rel (-↑(p+1)) (-↑p) by change -↑(p+1:ℕ) + (1:ℤ) = -↑p; omega)
    q (i+1) (show -↑p+q = i+1 by omega), extend_d_eq X dn
      (ComplexShape.embeddingDownNat_f (p+1)) (ComplexShape.embeddingDownNat_f p)]
  rw [show ComplexShape.ε₁ c c c (-↑(p+1:ℕ),q) = 1 from rfl, one_smul,
    ← Category.assoc, ← comp_f, Iso.inv_hom_id_assoc, comp_f, Category.assoc, incl]

private theorem horizontal_zero (q i : ℤ) (a : q-↑(0:ℕ) = i) :
    incl X 0 q i a ≫ (hor X) i (i+1) = 0 := by
  rw [incl, Category.assoc, ι_D₁, d₁_eq _ c
    (show (c).Rel (-↑(0:ℕ)) 1 by rfl) q (i+1) (show 1+q = i+1 by omega),
    extend_d_from_eq_zero X dn _ _ 0 (ComplexShape.embeddingDownNat_f 0) (by simp),
    zero_f_apply, zero_comp, smul_zero, comp_zero]

private theorem vertical (p : ℕ) (q i : ℤ) (a : q-p = i) :
    incl X p q i a ≫ (ver X) i (i+1) =
      sg (p:ℤ) • ((X.X p).d q (q+1) ≫ incl X p (q+1) (i+1) (by omega)) := by
  rw [incl, Category.assoc, ι_D₂, d₂_eq _ c _ (show (c).Rel q (q+1) by rfl)
    (i+1) (show -↑p+(q+1) = i+1 by omega), Units.smul_def, Preadditive.comp_zsmul,
    Hom.comm_assoc, incl]
  change sg (-↑p) • _ = _
  rw [Int.negOnePow_neg]

private theorem diff (p : ℕ) (q i : ℤ) (a : q-p = i) :
    incl X p q i a ≫ (T X).d i (i+1) =
      incl X p q i a ≫ (hor X) i (i+1) + incl X p q i a ≫ (ver X) i (i+1) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add]

-- Four terms in the differential of the unsigned target inclusion.
private def dP (p : ℕ) (q : ℤ) (r : ℕ) (s n : ℤ) (h : q-p+(s-r)+1 = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  if hp : p = 0 then 0 else
    ((X.d p (p-1)).f q ▷ (Y.X r).X s) ≫
      dst X Y (p-1) q r s _ _ n rfl rfl (by omega)

private def dQ (p : ℕ) (q : ℤ) (r : ℕ) (s n : ℤ) (h : q-p+(s-r)+1 = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  sg ((p:ℤ)+r) • (((X.X p).d q (q+1) ▷ (Y.X r).X s) ≫
      dst X Y p (q+1) r s _ _ n rfl rfl (by omega))

private def dR (p : ℕ) (q : ℤ) (r : ℕ) (s n : ℤ) (h : q-p+(s-r)+1 = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  if hr : r = 0 then 0 else
    (-1 : ℤ)^p • (((X.X p).X q ◁ (Y.d r (r-1)).f s) ≫
      dst X Y p q (r-1) s _ _ n rfl rfl (by omega))

private def dS (p : ℕ) (q : ℤ) (r : ℕ) (s n : ℤ) (h : q-p+(s-r)+1 = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  sg ((p:ℤ)+r) • sg q • (((X.X p).X q ◁ (Y.X r).d s (s+1)) ≫
      dst X Y p q r (s+1) _ _ n rfl rfl (by omega))


private lemma signQ (p q r : ℤ) :
    sg p * sg ((q+1)*r) = sg (q*r) * sg (p+r) := by
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
    show p+(q+1)*r = q*r+(p+r) by ring]

private lemma signR (p : ℕ) (q r : ℤ) :
    sg (q-p) * sg (q*r) = sg (q*(r+1)) * (-1 : ℤ)^p := by
  rw [← Int.coe_negOnePow_natCast, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Int.negOnePow_add, show q-↑p+q*r = q*(r+1)-↑p by ring, Int.negOnePow_sub,
    Int.negOnePow_add]

private lemma signS (p q r : ℤ) :
    sg (q-p) * (sg r * sg (q*r)) = sg (q*r) * (sg (p+r) * sg q) := by
  simp only [Int.negOnePow_sub, Int.negOnePow_add, Units.val_mul]
  ac_rfl

private lemma srcFirst (p : ℕ) (q : ℤ) (r : ℕ) (s i j n : ℤ)
    (a : q-p = i) (b : s-r = j) (e : i+j = n) :
    ((incl X p q i a ≫ (T X).d i (i+1)) ⊗ₘ incl Y r s j b) ≫
      ιTensorObj (T X) (T Y) (i+1) j (n+1) (by omega) ≫ comparisonX X Y (n+1) =
    sg (q*r) • (dP X Y p q r s (n+1) (by omega) + dQ X Y p q r s (n+1) (by omega)) := by
  rw [diff, MonoidalPreadditive.add_tensor, Preadditive.add_comp, smul_add]
  congr 1
  · cases p with
    | zero => simp [horizontal_zero, dP]
    | succ p =>
      rw [horizontal, ← whiskerRight_comp_tensorHom_assoc, ← Category.assoc (incl X _ _ _ _ ⊗ₘ _),
        ← src, src_comparisonX, Preadditive.comp_zsmul]
      simp only [dP, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one]
  · rw [vertical, zsmul_tensorHom, Preadditive.zsmul_comp,
      ← whiskerRight_comp_tensorHom_assoc, ← Category.assoc (incl X _ _ _ _ ⊗ₘ _),
      ← src, src_comparisonX, Preadditive.comp_zsmul, dQ, smul_smul, smul_smul, signQ]

private lemma srcSecond (p : ℕ) (q : ℤ) (r : ℕ) (s i j n : ℤ)
    (a : q-p = i) (b : s-r = j) (e : i+j = n) :
    sg i • ((incl X p q i a ⊗ₘ (incl Y r s j b ≫ (T Y).d j (j+1))) ≫
      ιTensorObj (T X) (T Y) i (j+1) (n+1) (by omega) ≫ comparisonX X Y (n+1)) =
    sg (q*r) • (dR X Y p q r s (n+1) (by omega) + dS X Y p q r s (n+1) (by omega)) := by
  subst i
  rw [diff, MonoidalPreadditive.tensor_add, Preadditive.add_comp, smul_add, smul_add]
  congr 1
  · cases r with
    | zero => simp [horizontal_zero, dR]
    | succ r =>
      rw [horizontal, ← whiskerLeft_comp_tensorHom_assoc, ← Category.assoc (incl X _ _ _ _ ⊗ₘ _),
        ← src, src_comparisonX, Preadditive.comp_zsmul]
      simp only [dR, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, smul_smul,
        Nat.cast_succ, signR]
  · rw [vertical, tensorHom_zsmul, Preadditive.zsmul_comp, ← whiskerLeft_comp_tensorHom_assoc,
      ← Category.assoc (incl X _ _ _ _ ⊗ₘ _), ← src, src_comparisonX, Preadditive.comp_zsmul,
      dS, smul_smul (sg (r:ℤ)), smul_smul (sg ((p:ℤ)+r)), smul_smul, smul_smul, signS]

private lemma dstP (p : ℕ) (q : ℤ) (r i : ℕ) (s j n : ℤ) (a : p+r = i+1) (b : q+s = j) (e : j-i = n) :
    ιTensorObj (X.X p) (Y.X r) q s j b ≫
      (ιTensorObj X Y p r (i+1) a ≫
        mapBifunctor.D₁ X Y (curriedTensor (Ch C)) horiz (i+1) i).f j ≫
      incl (X ⊗ Y) i j n e = dP X Y p q r s n (by omega) := by
  cases p with
  | zero =>
    obtain rfl : r = i+1 := by omega
    rw [ChainComplex.ιTensorObj_D₁_zero, zero_f_apply, zero_comp, comp_zero]
    simp [dP]
  | succ p =>
    rw [ChainComplex.ιTensorObj_D₁_succ, comp_f, Category.assoc, ι_whiskerRight_assoc]
    obtain rfl : i = p+r := by omega
    subst j
    simp only [dP, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, dst]

private lemma dstR (p : ℕ) (q : ℤ) (r i : ℕ) (s j n : ℤ) (a : p+r = i+1) (b : q+s = j) (e : j-i = n) :
    ιTensorObj (X.X p) (Y.X r) q s j b ≫
      (ιTensorObj X Y p r (i+1) a ≫
        mapBifunctor.D₂ X Y (curriedTensor (Ch C)) horiz (i+1) i).f j ≫
      incl (X ⊗ Y) i j n e = dR X Y p q r s n (by omega) := by
  cases r with
  | zero =>
    obtain rfl : p = i+1 := by omega
    rw [ChainComplex.ιTensorObj_D₂_zero, zero_f_apply, zero_comp, comp_zero]
    simp [dR]
  | succ r =>
    rw [ChainComplex.ιTensorObj_D₂_succ, zsmul_f_apply, comp_f, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc, ι_whiskerLeft_assoc]
    obtain rfl : i = p+r := by omega
    subst j
    simp only [dR, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, dst]


private lemma dstD₁ (p : ℕ) (q : ℤ) (r i : ℕ) (s j n : ℤ)
    (a : p+r = i) (b : q+s = j) (e : j-i = n) :
    dst X Y p q r s i j n a b e ≫ (hor (X ⊗ Y)) n (n+1) =
      dP X Y p q r s (n+1) (by omega) + dR X Y p q r s (n+1) (by omega) := by
  rw [dst, Category.assoc, Category.assoc]
  cases i with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : r = 0 := by omega
    rw [horizontal_zero]
    simp [dP, dR]
  | succ i =>
    have u : (X ⊗ Y).d (i+1) i =
        mapBifunctor.D₁ X Y (curriedTensor (Ch C)) horiz (i+1) i +
        mapBifunctor.D₂ X Y (curriedTensor (Ch C)) horiz (i+1) i :=
      mapBifunctor.d_eq _ _ _ _ _ _
    rw [horizontal, ← Category.assoc ((ιTensorObj X Y _ _ _ _).f _), ← comp_f, u,
      Preadditive.comp_add, add_f_apply, Preadditive.add_comp,
      Preadditive.comp_add, dstP, dstR]

private lemma dst_shift (p : ℕ) (q : ℤ) (r : ℕ) (s j n : ℤ) (b : q+s = j) (e : j-↑(p+r) = n) :
    dst X Y p q r s _ j n rfl b e = dst X Y p q r s _ _ n rfl rfl (by omega) := by
  subst j; rfl

private lemma dstD₂ (p : ℕ) (q : ℤ) (r : ℕ) (s n : ℤ) (e : q+s-↑(p+r) = n) :
    dst X Y p q r s _ _ n rfl rfl e ≫ (ver (X ⊗ Y)) n (n+1) =
      dQ X Y p q r s (n+1) (by omega) + dS X Y p q r s (n+1) (by omega) := by
  erw [dst, Category.assoc, Category.assoc, vertical, Preadditive.comp_zsmul,
    (ιTensorObj X Y p r _ rfl).comm_assoc, Preadditive.comp_zsmul,
    ιTensorObj_tensor_d_assoc, Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp,
    Category.assoc, Category.assoc, smul_add,
    show Int.negOnePow ↑(p+r) = Int.negOnePow ((p:ℤ)+r) by rw [Nat.cast_add], dQ, dS,
    ← dst, ← dst, dst_shift, dst_shift X Y p q r (s+1) (q+s+1)]

private lemma comparison_comm (n : ℤ) :
    comparisonX X Y n ≫ (T (X ⊗ Y)).d n (n+1) =
      (T X ⊗ T Y).d n (n+1) ≫ comparisonX X Y (n+1) := by
  refine src_ext fun p q r s i j a b e => ?_
  rw [src_comparisonX_assoc, Preadditive.zsmul_comp, HomologicalComplex₂.total_d,
    Preadditive.comp_add, dstD₁, dstD₂, src, Category.assoc, ιTensorObj_tensor_d_assoc,
    Preadditive.add_comp, Preadditive.comp_add, Units.smul_def, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.assoc, Category.assoc,
    tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerLeft_assoc,
    srcFirst X Y p q r s i j n a b e, srcSecond X Y p q r s i j n a b e, ← smul_add, add_add_add_comm]

end Differential

/-- The signed comparison for the direct-sum total, with no boundedness
condition on the vertical degrees. -/
def comparison : T X ⊗ T Y ⟶ T (X ⊗ Y) where
  f := comparisonX X Y
  comm' := by rintro n _ rfl; exact comparison_comm X Y n

/-- Paper: RS Proposition 2.17, p. 9. The first vertical degree crosses
the simplicial degree of the second input. -/
@[reassoc]
theorem src_comparison (p : ℕ) (q : ℤ) (r : ℕ) (s i j n : ℤ)
    (a : q-p = i) (b : s-r = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ (comparison X Y).f n =
      ((q*r).negOnePow : ℤ) • dst X Y p q r s (p+r) (q+s) n rfl rfl (by omega) :=
  src_comparisonX X Y p q r s i j n a b e

end Masullo.Complete.EInfinity.Mixed
