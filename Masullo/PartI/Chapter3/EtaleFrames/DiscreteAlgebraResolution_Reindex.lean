module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Normalization
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Mix
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Pure

/-!
# Nonpositive reindexing as a lax symmetric monoidal functor

Paper: Complete I.1.6.4.3, p. 46. Chains in homological degree `n` are placed
in cohomological degree `-n`. The parity of the degree is unchanged, so the
Koszul signs of the two tensor products agree on every summand. The tensor
comparison below is therefore the inclusion of summands with no extra sign.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.DiscreteResolution

open CategoryTheory Limits MonoidalCategory HomologicalComplex InjectionBar SimplicialShuffle
open BarrattEccles
open scoped TensorProduct Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}
local notation "down" => ComplexShape.embeddingDownNat
local notation "Neg" => Functor.obj (reindex R)

section Tensorator
variable (C D : ChainComplex (ModuleCat.{0} R) ℕ)

private def coord {i : ℤ} {n : ℕ} (h : -(n : ℤ) = i) : (Neg C).X i ≅ C.X n :=
  C.extendXIso down h

private theorem positive {i : ℤ} (h : 0 < i) : IsZero ((Neg C).X i) :=
  C.isZero_extend_X down i (fun n ↦ by rw [ComplexShape.embeddingDownNat_f]; omega)

private theorem coord_d {i j : ℤ} {n m : ℕ} (h : -(n : ℤ) = i) (k : -(m : ℤ) = j) :
    (Neg C).d i j = (coord C h).hom ≫ C.d n m ≫ (coord C k).inv :=
  extend_d_eq C down h k

private def piece (p q n : ℤ) (e : p + q = n) :
    (Neg C).X p ⊗ (Neg D).X q ⟶ (Neg (C ⊗ D)).X n :=
  if h : p ≤ 0 ∧ q ≤ 0 then
    ((coord C (n := p.natAbs) (by omega)).hom ⊗ₘ (coord D (n := q.natAbs) (by omega)).hom) ≫
      ιTensorObj C D p.natAbs q.natAbs n.natAbs (by omega) ≫
        (coord (C ⊗ D) (n := n.natAbs) (by omega)).inv
  else 0

private theorem piece_eq {p q n : ℤ} (e : p + q = n) {a b m : ℕ} (ha : -(a : ℤ) = p)
    (hb : -(b : ℤ) = q) (hm : -(m : ℤ) = n) (h : a + b = m) :
    piece C D p q n e = ((coord C ha).hom ⊗ₘ (coord D hb).hom) ≫
      ιTensorObj C D a b m h ≫ (coord (C ⊗ D) hm).inv := by
  obtain rfl : a = p.natAbs := by omega
  obtain rfl : b = q.natAbs := by omega
  obtain rfl : m = n.natAbs := by omega
  exact dite_eq_left ⟨by omega, by omega⟩

private def tensorX (n : ℤ) : (Neg C ⊗ Neg D).X n ⟶ (Neg (C ⊗ D)).X n :=
  mapBifunctorDesc fun p q (e : p + q = n) ↦ piece C D p q n e

@[reassoc]
private theorem ι_tensorX (p q n : ℤ) (e : p + q = n) :
    ιTensorObj (Neg C) (Neg D) p q n e ≫ tensorX C D n = piece C D p q n e :=
  ι_mapBifunctorDesc _ _ _ _

private theorem negOne (a : ℕ) : (((-(a : ℤ)).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ)^a := by
  rw [Int.negOnePow_neg, Int.negOnePow_def, zpow_natCast]
  norm_cast

private theorem left_d {p p' q : ℤ} {a b : ℕ} (ha : -((a+1 : ℕ) : ℤ) = p) (ha' : -(a : ℤ) = p')
    (hb : -(b : ℤ) = q) {Z : ModuleCat.{0} R} (f : C.X a ⊗ D.X b ⟶ Z) :
    ((Neg C).d p p' ▷ (Neg D).X q) ≫ ((coord C ha').hom ⊗ₘ (coord D hb).hom) ≫ f =
      ((coord C ha).hom ⊗ₘ (coord D hb).hom) ≫ (C.d (a+1) a ▷ D.X b) ≫ f := by
  rw [coord_d C ha ha', ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, Category.comp_id]

private theorem right_d {p q q' : ℤ} {a b : ℕ} (ha : -(a : ℤ) = p) (hb : -((b+1 : ℕ) : ℤ) = q)
    (hb' : -(b : ℤ) = q') {Z : ModuleCat.{0} R} (f : C.X a ⊗ D.X b ⟶ Z) :
    ((Neg C).X p ◁ (Neg D).d q q') ≫ ((coord C ha).hom ⊗ₘ (coord D hb').hom) ≫ f =
      ((coord C ha).hom ⊗ₘ (coord D hb).hom) ≫ (C.X a ◁ D.d (b+1) b) ≫ f := by
  rw [coord_d D hb hb', ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, Category.comp_id]

private theorem piece_d {p q n p' q' n' : ℤ} (e : p + q = n) (hp : p + 1 = p') (hq : q + 1 = q')
    (hn : n + 1 = n') {a b m : ℕ} (ha : -(a : ℤ) = p) (hb : -(b : ℤ) = q)
    (hm : -((m+1 : ℕ) : ℤ) = n) :
    piece C D p q n e ≫ (Neg (C ⊗ D)).d n n' =
      ((Neg C).d p p' ▷ (Neg D).X q) ≫ piece C D p' q n' (by omega) +
        p.negOnePow • ((Neg C).X p ◁ (Neg D).d q q') ≫ piece C D p q' n' (by omega) := by
  have h : a + b = m + 1 := by omega
  have hm' : -(m : ℤ) = n' := by omega
  have hs : ((p.negOnePow : ℤˣ) : ℤ) = (-1 : ℤ)^a := by rw [← ha, negOne]
  have hd : (C ⊗ D).d (m+1) m = mapBifunctor.D₁ _ _ (curriedTensor _) (.down ℕ) (m+1) m +
      mapBifunctor.D₂ _ _ (curriedTensor _) (.down ℕ) (m+1) m := mapBifunctor.d_eq _ _ _ _ _ _
  rw [piece_eq C D e ha hb hm h, coord_d (C ⊗ D) hm hm', Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, hd, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    Units.smul_def, hs]
  subst ha
  rcases a with _ | a <;> rcases b with _ | b
  · omega
  · obtain rfl : m = b := by omega
    rw [(positive C (by omega : 0 < p')).eq_of_tgt ((Neg C).d _ p') 0,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_add,
      ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero, zero_add,
      ChainComplex.ιTensorObj_D₂_succ_assoc,
      piece_eq C D _ rfl (by omega : -(m : ℤ) = q') hm' (by omega), right_d C D rfl hb]
    erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  · obtain rfl : m = a := by omega
    rw [(positive D (by omega : 0 < q')).eq_of_tgt ((Neg D).d _ q') 0,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, zsmul_zero, add_zero,
      ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero, add_zero,
      ChainComplex.ιTensorObj_D₁_succ_assoc,
      piece_eq C D _ (by omega : -(m : ℤ) = p') hb hm' (by omega), left_d C D rfl _ hb]
  · rw [ChainComplex.ιTensorObj_D₁_succ_assoc, ChainComplex.ιTensorObj_D₂_succ_assoc,
      piece_eq C D _ (by omega : -(a : ℤ) = p') hb hm' (by omega), left_d C D rfl _ hb,
      piece_eq C D _ rfl (by omega : -(b : ℤ) = q') hm' (by omega), right_d C D rfl hb]
    erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]

private theorem tensorX_comm (n : ℤ) :
    tensorX C D n ≫ (Neg (C ⊗ D)).d n (n+1) =
      (Neg C ⊗ Neg D).d n (n+1) ≫ tensorX C D (n+1) := by
  refine mapBifunctor.hom_ext fun p q (e : p + q = n) ↦ ?_
  by_cases hp : 0 < p
  · exact ((tensorRight _).map_isZero (positive C hp)).eq_of_src _ _
  by_cases hq : 0 < q
  · exact ((tensorLeft _).map_isZero (positive D hq)).eq_of_src _ _
  by_cases hn : n = 0
  · exact (positive (C ⊗ D) (by omega)).eq_of_tgt _ _
  rw [ι_tensorX_assoc, ιTensorObj_tensor_d_assoc, Preadditive.add_comp, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, ι_tensorX, ι_tensorX,
    piece_d C D e rfl rfl rfl (a := p.natAbs) (b := q.natAbs) (m := n.natAbs - 1) (by omega)
      (by omega) (by omega), Units.smul_def]

/-- Comparison of the two tensor products. On the summand of homological
bidegree `(a, b)` it is the inclusion of the same summand. -/
def tensorator : Neg C ⊗ Neg D ⟶ Neg (C ⊗ D) where
  f := tensorX C D
  comm' := by rintro n _ rfl; exact tensorX_comm C D n

end Tensorator

section Elements
open Homogeneous (map pair signed)
open ShuffleCut.ChainTensor (oneH)

variable {C C' D D' F : ChainComplex (ModuleCat.{0} R) ℕ}

/-- The homogeneous element of degree `-n` given by a chain of degree `n`. -/
@[expose] def neg (x : Homogeneous (R := R) C) : Element (Neg C) :=
  ⟨-(x.deg : ℤ), (atNeg C x.deg).inv x.val⟩

theorem neg_deg (x : Homogeneous (R := R) C) : (neg x).deg = -(x.deg : ℤ) := by rfl

/-- Every cochain of nonpositive degree comes from a chain. -/
theorem neg_generates : Element.Generates (fun x : Homogeneous (R := R) C ↦ neg x) := by
  intro M f g h n
  by_cases hn : 0 < n
  · exact (positive C hn).eq_of_src _ _
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = -(a : ℤ) := ⟨n.natAbs, by omega⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : (atNeg C a).inv ((atNeg C a).hom x) = x := (atNeg C a).hom_inv_id_apply x
  have := h ⟨a, (atNeg C a).hom x⟩
  change f (-(a : ℤ)) ((atNeg C a).inv ((atNeg C a).hom x)) =
    g (-(a : ℤ)) ((atNeg C a).inv ((atNeg C a).hom x)) at this
  rwa [hx] at this

theorem neg_map (f : C ⟶ D) (x : Homogeneous (R := R) C) :
    (neg x).map ((reindex R).map f) = neg (map f x) := by
  have h : (atNeg C x.deg).inv ≫ ((reindex R).map f).f (-↑x.deg) =
      f.f x.deg ≫ (atNeg D x.deg).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, atNeg_natural]
  exact congrArg (Element.mk (-(x.deg : ℤ))) (ConcreteCategory.congr_hom h x.val)

private theorem neg_eq (x : Homogeneous (R := R) C) {n : ℤ} (h : -(x.deg : ℤ) = n) :
    neg x = ⟨n, (coord C h).inv x.val⟩ := by subst n; rfl

theorem neg_pair (x : Homogeneous (R := R) C) (y : Homogeneous (R := R) D) :
    ((neg x).pair (neg y)).map (tensorator C D) = neg (pair x y) := by
  have hn : -((x.deg + y.deg : ℕ) : ℤ) = -(x.deg : ℤ) + -(y.deg : ℤ) := by omega
  rw [neg_eq (pair x y) hn]
  refine congrArg (Element.mk (-(x.deg : ℤ) + -(y.deg : ℤ))) ?_
  have h : ((coord C rfl).inv ⊗ₘ (coord D rfl).inv) ≫
      ιTensorObj (Neg C) (Neg D) (-(x.deg : ℤ)) (-(y.deg : ℤ)) _ rfl ≫ (tensorator C D).f _ =
      ιTensorObj C D x.deg y.deg _ rfl ≫ (coord (C ⊗ D) hn).inv := by
    erw [ι_tensorX, piece_eq C D rfl rfl rfl hn rfl, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  exact ConcreteCategory.congr_hom h (x.val ⊗ₜ[R] y.val)

private theorem pow_sign {A : ModuleCat.{0} R} (a : ℕ) (x : A) :
    ((-1 : ℤ)^a) • x = (-1 : R)^a • x := by
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem neg_signed (a : ℕ) (x : Homogeneous (R := R) C) :
    neg (signed a x) = (neg x).sign (a : ℤ).negOnePow := by
  refine congrArg (Element.mk (-(x.deg : ℤ))) ?_
  have h : (((a : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ)^a := by
    rw [Int.negOnePow_def, zpow_natCast]
    norm_cast
  exact (map_smul (atNeg C x.deg).inv.hom _ x.val).trans
    ((pow_sign a _).symm.trans (congrArg (· • (atNeg C x.deg).inv x.val) h.symm))

private theorem element_right
    {X : CochainComplex (ModuleCat.{0} R) ℤ} (x : Element X) :
    (x.pair (Element.one R)).map (ρ_ X).hom = x := by
  rw [Element.pair_eq x (Element.one R) (add_zero x.deg)]
  exact congrArg (Element.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f X x.deg))
      (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

private theorem chain_assoc (x : Homogeneous (R := R) C) (y : Homogeneous (R := R) D)
    (z : Homogeneous (R := R) F) :
    map (α_ C D F).hom (pair (pair x y) z) = pair x (pair y z) := by
  rw [ShuffleCut.ChainTensor.pair_eq x (pair y z) (Nat.add_assoc x.deg y.deg z.deg).symm]
  exact congrArg (Homogeneous.mk (x.deg+y.deg+z.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_ι_associator_hom C D F x.deg y.deg z.deg _ _ _
      rfl rfl rfl (Nat.add_assoc _ _ _).symm)) ((x.val ⊗ₜ[R] y.val) ⊗ₜ[R] z.val))

private theorem chain_swap (x : Homogeneous (R := R) C) (y : Homogeneous (R := R) D) :
    map (β_ C D).hom (pair x y) = signed (x.deg*y.deg) (pair y x) := by
  rw [ShuffleCut.ChainTensor.pair_eq y x (Nat.add_comm y.deg x.deg)]
  apply congrArg (Homogeneous.mk (x.deg+y.deg))
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (SimplicialShuffle.ι_braiding C D x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val)).trans ?_
  exact pow_sign (A := (D ⊗ C).X (x.deg+y.deg)) (x.deg*y.deg)
    (ιTensorObj D C _ _ _ (Nat.add_comm y.deg x.deg) (y.val ⊗ₜ[R] x.val))

theorem tensorator_natural (f : C ⟶ C') (g : D ⟶ D') :
    ((reindex R).map f ⊗ₘ (reindex R).map g) ≫ tensorator C' D' =
      tensorator C D ≫ (reindex R).map (f ⊗ₘ g) := by
  apply (neg_generates.pair neg_generates).ext
  rintro ⟨x, y⟩
  rw [Element.map_comp, Element.tensor, neg_map, neg_map, neg_pair, Element.map_comp, neg_pair,
    neg_map, ShuffleCut.ChainTensor.map_tensor]

theorem tensorator_assoc :
    (tensorator C D ⊗ₘ 𝟙 (Neg F)) ≫ tensorator (C ⊗ D) F ≫ (reindex R).map (α_ C D F).hom =
      (α_ (Neg C) (Neg D) (Neg F)).hom ≫ (𝟙 (Neg C) ⊗ₘ tensorator D F) ≫
        tensorator C (D ⊗ F) := by
  apply ((neg_generates.pair neg_generates).pair neg_generates).ext
  rintro ⟨⟨x, y⟩, z⟩
  rw [Element.map_comp, Element.tensor, neg_pair, Element.map_id, Element.map_comp, neg_pair,
    neg_map, chain_assoc, Element.map_comp, Element.map_assoc, Element.map_comp, Element.tensor,
    Element.map_id, neg_pair, neg_pair]

variable (R) in
/-- The two units agree: both are the scalars in degree zero. -/
def unitor :
    𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ Neg (𝟙_ (ChainComplex (ModuleCat.{0} R) ℕ)) :=
  (extendSingleIso down (𝟙_ (ModuleCat.{0} R)) 0 0 rfl).inv

theorem unitor_one : (Element.one R).map (unitor R) =
    neg (R := R) (C := 𝟙_ (ChainComplex (ModuleCat.{0} R) ℕ)) (oneH R) := by
  refine congrArg (Element.mk 0) ?_
  change (extendSingleIso down (𝟙_ (ModuleCat.{0} R)) 0 0 rfl).inv.f 0 (1 : R) = _
  rw [extendSingleIso]
  dsimp only
  rw [mkHomFromSingle_f]
  rfl

theorem unitor_left : (λ_ (Neg C)).hom =
    (unitor R ⊗ₘ 𝟙 (Neg C)) ≫ tensorator (𝟙_ (ChainComplex (ModuleCat.{0} R) ℕ)) C ≫
       (reindex R).map (λ_ C).hom := by
  apply ((Element.Generates.unit R).pair neg_generates).ext
  rintro ⟨_, x⟩
  rw [Element.map_left, Element.map_comp, Element.tensor, unitor_one, Element.map_id,
    Element.map_comp, neg_pair, neg_map, ShuffleCut.ChainTensor.map_left]

theorem unitor_right : (ρ_ (Neg C)).hom =
    (𝟙 (Neg C) ⊗ₘ unitor R) ≫ tensorator C (𝟙_ (ChainComplex (ModuleCat.{0} R) ℕ)) ≫
       (reindex R).map (ρ_ C).hom := by
  apply (neg_generates.pair (Element.Generates.unit R)).ext
  rintro ⟨x, _⟩
  rw [Element.map_comp, Element.tensor, unitor_one, Element.map_id,
    Element.map_comp, neg_pair, neg_map, ShuffleCut.ChainTensor.map_right, element_right]

theorem tensorator_symmetry :
    (β_ (Neg C) (Neg D)).hom ≫ tensorator D C =
      tensorator C D ≫ (reindex R).map (β_ C D).hom := by
  apply (neg_generates.pair neg_generates).ext
  rintro ⟨x, y⟩
  rw [Element.map_comp, Element.map_swap, Element.map_sign, neg_pair, Element.map_comp, neg_pair,
    neg_map, chain_swap, neg_signed, neg_deg, neg_deg, neg_mul_neg, Nat.cast_mul]

end Elements

variable (R)

/-- Reindexing is lax symmetric monoidal for the Koszul signs on both sides. -/
@[expose, instance_reducible] def reindexLax : (reindex R).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (unitor R) tensorator
    tensorator_natural (fun _ _ _ ↦ tensorator_assoc) (fun _ ↦ unitor_left)
    (fun _ ↦ unitor_right)
  braided _ _ := tensorator_symmetry.symm


end Masullo.Complete.EInfinity.DiscreteResolution
