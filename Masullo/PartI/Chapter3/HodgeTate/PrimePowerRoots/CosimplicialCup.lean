module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Cochains
public import StacksFrontier.Homology.Tor.DerivedTensor
public import StacksFrontier.Homology.Tor.BaseChangeTensorIso
public import Mathlib.RingTheory.TensorProduct.Maps
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup_Imports

/-!
# Alexander–Whitney products on cosimplicial algebras

Complete, Theorem I.3.1.4.1, pp. 79–80, and Proposition I.3.1.5.1, pp. 81–82.
The alternating cochains have a strictly associative unital multiplication. To
pass to the derived category we resolve both inputs. The output is always
the original complex, with no flatness requirement on its terms.
-/

public section
noncomputable section

namespace Masullo.ADII.Hab.PrimePower.CosimplicialCup

open CategoryTheory MonoidalCategory HomologicalComplex
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup
open CochainComplex.DerivedTensor DerivedCategory
open scoped Simplicial TensorProduct

universe u
variable {R : Type u} [CommRing R]

local notation "upN" => ComplexShape.embeddingUpNat
local notation "upZ" => ComplexShape.up ℤ

/-- Alternating cochains, extended by zero in negative degrees. -/
@[expose] def A (B : SimplexCategory ⥤ CommAlgCat.{u} R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((affineCochains R).obj B).extend upN

/-- The map of alternating complexes induced by a map of diagrams. -/
@[expose] def Amap {B B' : SimplexCategory ⥤ CommAlgCat.{u} R} (f : B ⟶ B') : A B ⟶ A B' :=
  extendMap ((affineCochains R).map f) upN

/-- Place an element of the algebra of n-simplices in cochain degree n. -/
@[expose] def cochain (B : SimplexCategory ⥤ CommAlgCat.{u} R) (n : ℕ) : B.obj ⦋n⦌ ≃ₗ[R] (A B).X n :=
  (((affineCochains R).obj B).extendXIso upN
    (ComplexShape.embeddingUpNat_f n)).symm.toLinearEquiv

section Representatives

variable (B : SimplexCategory ⥤ CommAlgCat.{u} R)

theorem d_cochain (n : ℕ) (x : B.obj ⦋n⦌) :
    (A B).d n (↑(n+1 : ℕ) : ℤ) (cochain B n x) =
      cochain B (n+1) (diagonalDifferential B n x) := by
  have h := affineCochains_d_apply B n x
  let K := (affineCochains R).obj B
  change (K.extend upN).d _ _ ((K.extendXIso upN (ComplexShape.embeddingUpNat_f n)).inv x) = _
  erw [← ModuleCat.comp_apply, extend_d_eq _ upN (ComplexShape.embeddingUpNat_f n)
    (ComplexShape.embeddingUpNat_f (n+1)), Iso.inv_hom_id_assoc, ModuleCat.comp_apply]
  exact congrArg (cochain B (n+1)) h

theorem Amap_cochain {B' : SimplexCategory ⥤ CommAlgCat.{u} R} (f : B ⟶ B') (n : ℕ) (x : B.obj ⦋n⦌) :
    (Amap f).f n (cochain B n x) = cochain B' n ((f.app ⦋n⦌).hom x) := by
  let K := (affineCochains R).obj B
  change (extendMap ((affineCochains R).map f) upN).f _ ((K.extendXIso upN (ComplexShape.embeddingUpNat_f n)).inv x) = _
  erw [← ModuleCat.comp_apply, extendMap_f _ upN (ComplexShape.embeddingUpNat_f n),
    Iso.inv_hom_id_assoc]
  rfl

private theorem neg_zero (i : ℕ) (x : (A B).X (Int.negSucc i)) : x = 0 := by
  have : Subsingleton ((A B).X (Int.negSucc i)) := ModuleCat.isZero_iff_subsingleton.mp
    (((affineCochains R).obj B).isZero_extend_X upN _ (fun j => by
      rw [ComplexShape.embeddingUpNat_f]
      omega))
  exact Subsingleton.elim _ _

end Representatives

/-- Inclusion of a homogeneous pure tensor in a total complex. -/
@[expose] def pureTensor (K L : CochainComplex (ModuleCat.{u} R) ℤ) {i j n : ℤ}
    (h : i + j = n) (x : K.X i) (y : L.X j) : (K ⊗ L).X n :=
  ιTensorObj K L i j n h (x ⊗ₜ[R] y)

section Total

variable {K L M K' L' : CochainComplex (ModuleCat.{u} R) ℤ} {i j n : ℤ}

private theorem pure_map (f : K ⟶ K') (g : L ⟶ L') (h : i+j = n)
    (x : K.X i) (y : L.X j) :
    (f ⊗ₘ g).f n (pureTensor K L h x y) = pureTensor K' L' h (f.f i x) (g.f j y) := by
  have e := ι_mapBifunctorMap f g (curriedTensor (ModuleCat.{u} R)) upZ i j n h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[R] y)

private theorem pure_d (K L : CochainComplex (ModuleCat.{u} R) ℤ) (h : i+j = n) (x : K.X i) (y : L.X j) :
    (K ⊗ L).d n (n+1) (pureTensor K L h x y) =
      pureTensor K L (by omega : i+1+j = n+1) (K.d i (i+1) x) y +
      (i.negOnePow : ℤ) • pureTensor K L (by omega : i+(j+1) = n+1) x (L.d j (j+1) y) := by
  have e : ιMapBifunctor K L (curriedTensor (ModuleCat.{u} R)) upZ i j n h ≫
      (mapBifunctor K L (curriedTensor (ModuleCat.{u} R)) upZ).d n (n+1) =
      (K.d i (i+1) ▷ L.X j) ≫ ιTensorObj K L (i+1) j (n+1) (by omega) +
      (i.negOnePow : ℤ) • ((K.X i ◁ L.d j (j+1)) ≫ ιTensorObj K L i (j+1) (n+1) (by omega)) := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ _ _ (show (upZ).Rel i (i+1) from rfl) _ _
        (show i+1+j = n+1 by omega),
      mapBifunctor.d₂_eq _ _ _ _ _ (show (upZ).Rel j (j+1) from rfl) _
        (show i+(j+1) = n+1 by omega)]
    rw [show ComplexShape.ε₁ upZ upZ upZ (i,j) = 1 from rfl, one_smul, Units.smul_def]
    rfl
  have v := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[R] y)
  rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at v
  exact v

end Total

section Pairing

variable (B : SimplexCategory ⥤ CommAlgCat.{u} R)

private def component (i j : ℕ) :
    (A B).X i ⊗ (A B).X j ⟶ (A B).X (↑(i+j : ℕ) : ℤ) :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun x y => cochain B (i+j) (aw B (rfl : i+j = i+j)
      ((cochain B i).symm x) ((cochain B j).symm y)))
    (by intros; rw [map_add, aw_add_left, map_add])
    (by intros; rw [map_smul, aw_smul_left, map_smul])
    (by intros; rw [map_add, aw_add_right, map_add])
    (by intros; rw [map_smul, aw_smul_right, map_smul])

private def componentZ (i j n : ℤ) (h : i+j = n) :
    (A B).X i ⊗ (A B).X j ⟶ (A B).X n := by
  subst n
  cases i with
  | negSucc _ => exact 0
  | ofNat i =>
    cases j with
    | negSucc _ => exact 0
    | ofNat j => exact component B i j

private def awF (n : ℤ) : (A B ⊗ A B).X n ⟶ (A B).X n :=
  mapBifunctorDesc (K₁ := A B) (K₂ := A B) (F := curriedTensor (ModuleCat.{u} R))
    (c := upZ) (fun i j h => componentZ B i j n h)

private theorem awF_pure {i j n : ℕ} (h : i+j = n) (x : B.obj ⦋i⦌) (y : B.obj ⦋j⦌) :
    awF B n (pureTensor (A B) (A B) (by omega : (i : ℤ)+j = n)
      (cochain B i x) (cochain B j y)) = cochain B n (aw B h x y) := by
  subst n
  have e := ι_mapBifunctorDesc (K₁ := A B) (K₂ := A B) (F := curriedTensor (ModuleCat.{u} R))
    (c := upZ) (fun a b h => componentZ B a b (↑(i+j : ℕ)) h) i j
      (show (i : ℤ) + j = ↑(i+j : ℕ) by omega)
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e)
    ((cochain B i x) ⊗ₜ[R] (cochain B j y))).trans ?_
  change cochain B (i+j) (aw B rfl ((cochain B i).symm (cochain B i x))
    ((cochain B j).symm (cochain B j y))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private theorem ext₂ {n : ℤ} {M : ModuleCat.{u} R} {f g : (A B ⊗ A B).X n ⟶ M}
    (h : ∀ (i j : ℕ) (h : (i : ℤ)+j = n) (x : B.obj ⦋i⦌) (y : B.obj ⦋j⦌),
      f (pureTensor (A B) (A B) h (cochain B i x) (cochain B j y)) =
      g (pureTensor (A B) (A B) h (cochain B i x) (cochain B j y))) : f = g := by
  apply mapBifunctor.hom_ext (K₁ := A B) (K₂ := A B) (F := curriedTensor (ModuleCat.{u} R)) (c := upZ)
  intro i j hij
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  cases i with
  | negSucc i => rw [neg_zero B i x, TensorProduct.zero_tmul, map_zero, map_zero]
  | ofNat i =>
    cases j with
    | negSucc j => rw [neg_zero B j y, TensorProduct.tmul_zero, map_zero, map_zero]
    | ofNat j =>
      obtain ⟨x, rfl⟩ := (cochain B i).surjective x
      obtain ⟨y, rfl⟩ := (cochain B j).surjective y
      exact h i j hij x y

private theorem awF_comm (n m : ℤ) (hn : (upZ).Rel n m) :
    awF B n ≫ (A B).d n m = (A B ⊗ A B).d n m ≫ awF B m := by
  change n + 1 = m at hn
  subst m
  apply ext₂ B
  intro i j hij x y
  rw [← Nat.cast_add] at hij
  subst hij
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [awF_pure B rfl, pure_d]
  have hd (k : ℕ) (x : B.obj ⦋k⦌) :
      (A B).d k (k+1) (cochain B k x) = cochain B (k+1) (diagonalDifferential B k x) :=
    d_cochain B k x
  erw [hd, hd, hd, Int.coe_negOnePow_natCast, map_add, map_zsmul]
  erw [awF_pure B (by omega : i+1+j = i+j+1), awF_pure B (by omega : i+(j+1) = i+j+1),
    aw_leibniz, map_add, map_zsmul]

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. The Alexander–Whitney multiplication
of alternating complexes uses the front and back intervals sharing vertex i. -/
def awMap : A B ⊗ A B ⟶ A B where
  f := awF B
  comm' := awF_comm B

/-- Evaluation on the summand of bidegree (i,j). -/
theorem awMap_pure {i j n : ℕ} (h : i+j = n) (x : B.obj ⦋i⦌) (y : B.obj ⦋j⦌) :
    (awMap B).f n (pureTensor (A B) (A B) (by omega : (i : ℤ)+j = n)
      (cochain B i x) (cochain B j y)) = cochain B n (aw B h x y) :=
  awF_pure B h x y

variable {B} in
/-- Naturality of the cochain product. -/
theorem awMap_map {B' : SimplexCategory ⥤ CommAlgCat.{u} R} (f : B ⟶ B') :
    awMap B ≫ Amap f = (Amap f ⊗ₘ Amap f) ≫ awMap B' := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ext₂ B
  intro i j hij x y
  rw [← Nat.cast_add] at hij
  subst hij
  rw [comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, pure_map]
  erw [awMap_pure B rfl, Amap_cochain, Amap_cochain, Amap_cochain,
    awMap_pure B' rfl, aw_natural]

end Pairing

section Associativity

private theorem pure_assoc (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (i j k : ℤ)
    (x : K.X i) (y : L.X j) (z : M.X k) :
    (α_ K L M).hom.f (i+j+k) (pureTensor (K ⊗ L) M rfl (pureTensor K L rfl x y) z) =
    pureTensor K (L ⊗ M) (add_assoc i j k).symm x (pureTensor L M rfl y z) := by
  let T := curriedTensor (ModuleCat.{u} R)
  have e := ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso (ModuleCat.{u} R)) K L M upZ upZ upZ
    i j k (i+j+k) rfl
  erw [mapBifunctor₁₂.ι_eq T T K L M upZ upZ i j k (i+j) _ rfl rfl,
    mapBifunctor₂₃.ι_eq T T K L M upZ upZ upZ i j k (j+k) _ rfl (add_assoc i j k).symm] at e
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) ((x ⊗ₜ[R] y) ⊗ₜ[R] z)

private theorem ext₃ (B : SimplexCategory ⥤ CommAlgCat.{u} R) {M : CochainComplex (ModuleCat.{u} R) ℤ}
    {f g : (A B ⊗ A B) ⊗ A B ⟶ M}
    (h : ∀ (i j k : ℕ) (x : B.obj ⦋i⦌) (y : B.obj ⦋j⦌) (z : B.obj ⦋k⦌),
      let t := pureTensor (A B ⊗ A B) (A B) rfl
        (pureTensor (A B) (A B) rfl (cochain B i x) (cochain B j y)) (cochain B k z)
      f.f (i+j+k) t = g.f (i+j+k) t) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor₁₂.hom_ext (F₁₂ := curriedTensor (ModuleCat.{u} R)) (G := curriedTensor (ModuleCat.{u} R))
    (K₁ := A B) (K₂ := A B) (K₃ := A B) (c₁₂ := upZ) (c₄ := upZ)
  intro i j k he
  change i+j+k = n at he
  subst n
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  cases i with
  | negSucc i =>
    rw [neg_zero B i x, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero]
  | ofNat i =>
    cases j with
    | negSucc j =>
      rw [neg_zero B j y, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
    | ofNat j =>
      cases k with
      | negSucc k => rw [neg_zero B k z, TensorProduct.tmul_zero, map_zero, map_zero]
      | ofNat k =>
        obtain ⟨x, rfl⟩ := (cochain B i).surjective x
        obtain ⟨y, rfl⟩ := (cochain B j).surjective y
        obtain ⟨z, rfl⟩ := (cochain B k).surjective z
        exact h i j k x y z

/-- The two subdivisions into three consecutive intervals agree. -/
theorem awMap_assoc (B : SimplexCategory ⥤ CommAlgCat.{u} R) :
    (awMap B ⊗ₘ 𝟙 (A B)) ≫ awMap B =
    (α_ (A B) (A B) (A B)).hom ≫ (𝟙 (A B) ⊗ₘ awMap B) ≫ awMap B := by
  apply ext₃ B
  intro i j k x y z
  dsimp only
  rw [comp_f, comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, pure_assoc, pure_map, pure_map, id_f, id_f,
    ModuleCat.id_apply, ModuleCat.id_apply]
  erw [awMap_pure B (rfl : i+j = i+j), awMap_pure B (rfl : j+k = j+k),
    awMap_pure B (rfl : i+j+k = i+j+k), awMap_pure B (add_assoc i j k).symm,
    aw_assoc B rfl (rfl : j+k = j+k) rfl]

end Associativity

section Unit

variable (B : SimplexCategory ⥤ CommAlgCat.{u} R)

private def unitZero : ModuleCat.of R R ⟶ (A B).X 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (cochain B 0 1))

private theorem unitZero_closed (m : ℤ) (hm : (upZ).Rel 0 m) :
    unitZero B ≫ (A B).d 0 m = 0 := by
  change 0 + 1 = m at hm
  subst m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (A B).d 0 1 (r • cochain B 0 1) = 0
  have hd : diagonalDifferential B 0 1 = 0 := by
    rw [diagonalDifferential_apply, Fin.sum_univ_two, map_one, map_one]
    simp
  rw [map_smul]
  erw [d_cochain B 0, hd, map_zero, smul_zero]

/-- The degree-zero unit, a cocycle because both cofaces preserve one. -/
def awUnit : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ A B :=
  mkHomFromSingle (unitZero B) (unitZero_closed B)

local notation "e₀" => singleObjXSelf upZ 0 (ModuleCat.of R R)

theorem awUnit_apply (r : R) :
    (awUnit B).f 0 ((e₀).inv r) = r • cochain B 0 1 := by
  change (mkHomFromSingle (unitZero B) (unitZero_closed B)).f 0 ((e₀).inv r) = _
  rw [← ModuleCat.comp_apply, mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  rfl

variable {B} in
theorem awUnit_map {B' : SimplexCategory ⥤ CommAlgCat.{u} R} (f : B ⟶ B') : awUnit B ≫ Amap f = awUnit B' := by
  apply from_single_hom_ext (j := (0 : ℤ)) (A := ModuleCat.of R R)
  apply (cancel_epi (e₀).inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ((e₀).inv ≫ (awUnit B ≫ Amap f).f 0) r = ((e₀).inv ≫ (awUnit B').f 0) r
  rw [comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    awUnit_apply, awUnit_apply, map_smul]
  erw [Amap_cochain B f 0, map_one]

private theorem pure_left (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (x : K.X n) :
    (λ_ K).inv.f n x = pureTensor (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) K (zero_add n) ((e₀).inv (1 : R)) x := by
  have e := leftUnitor'_inv K n
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

private theorem pure_right (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (x : K.X n) :
    (ρ_ K).inv.f n x = pureTensor K (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) (add_zero n) x ((e₀).inv (1 : R)) := by
  have e := rightUnitor'_inv K n
  have v := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x
  exact v

private theorem ext₁ {M : CochainComplex (ModuleCat.{u} R) ℤ} {f g : A B ⟶ M}
    (h : ∀ (i : ℕ) (x : B.obj ⦋i⦌), f.f i (cochain B i x) = g.f i (cochain B i x)) :
    f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  cases n with
  | negSucc i => rw [neg_zero B i x, map_zero, map_zero]
  | ofNat i =>
    obtain ⟨x, rfl⟩ := (cochain B i).surjective x
    exact h i x

private theorem full_interval (n : ℕ) (h : 0+n ≤ n) :
    SimplexCategory.subinterval 0 n h = 𝟙 ⦋n⦌ := by
  ext x : 3
  rfl

theorem awMap_left_unit :
    (awUnit B ⊗ₘ 𝟙 (A B)) ≫ awMap B = (λ_ (A B)).hom := by
  apply (cancel_epi (λ_ (A B)).inv).mp
  rw [Iso.inv_hom_id]
  apply ext₁ B
  intro i x
  rw [comp_f, comp_f, id_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.id_apply, pure_left, pure_map, id_f, ModuleCat.id_apply, awUnit_apply, one_smul]
  erw [awMap_pure B (zero_add i)]
  rw [aw, map_one, one_mul, full_interval, B.map_id]
  rfl

theorem awMap_right_unit :
    (𝟙 (A B) ⊗ₘ awUnit B) ≫ awMap B = (ρ_ (A B)).hom := by
  apply (cancel_epi (ρ_ (A B)).inv).mp
  rw [Iso.inv_hom_id]
  apply ext₁ B
  intro i x
  rw [comp_f, comp_f, id_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.id_apply, pure_right, pure_map, id_f, ModuleCat.id_apply, awUnit_apply, one_smul]
  erw [awMap_pure B (add_zero i)]
  rw [aw, map_one, mul_one, full_interval, B.map_id]
  rfl

end Unit

/-! ### The canonical map from derived tensor to ordinary tensor

The comparison supplied by the derived tensor product is specified on K-flat
pairs. Its extension to arbitrary complexes is characterized by precomposition
with *any* two maps from K-flat complexes.
-/

section Derived

variable [HasDerivedCategory (ModuleCat.{u} R)]
local notation "T" => canonicalDerivedTensorProduct R
local notation "D" => DObj R
local notation "dt(" X "," Y ")" => Functor.obj (Functor.obj (DerivedTensorProduct.tensor T) X) Y

/-- The action of the canonical derived tensor bifunctor on a pair of arrows. -/
@[expose] def tensorMap {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    dt(X,Y) ⟶ dt(X',Y') :=
  ((T).tensor.map f).app Y ≫ ((T).tensor.obj X').map g

section Comparison

variable {X X' X'' Y Y' Y'' : DerivedCategory (ModuleCat.{u} R)}

@[reassoc]
theorem tensorMap_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') := by
  exact ((Functor.uncurry.obj (T).tensor).map_comp (X := (X, Y)) (Y := (X', Y'))
    (Z := (X'', Y'')) (f, g) (f', g')).symm

theorem tensorMap_id (X Y : D) : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  rw [tensorMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

instance isIso_tensorMap (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso (tensorMap f g) := by
  rw [tensorMap]
  infer_instance

open CochainComplex.KFlatBifunctor

variable {K L K' L' P P' N N' : CochainComplex (ModuleCat.{u} R) ℤ}

omit [HasDerivedCategory (ModuleCat.{u} R)] in
private theorem resolution (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (p : P ⟶ K), P.KFlat ∧ QuasiIso p := by
  obtain ⟨P, p, hp, -, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  exact ⟨P, p, hp, hq⟩

local notation "H" => HomotopyCategory.quotient (ModuleCat R) upZ

private theorem tensor_congr {f f' : K ⟶ K'} {g g' : L ⟶ L'}
    (hf : (H).map f = (H).map f') (hg : (H).map g = (H).map g') :
    Q.map (f ⊗ₘ g) = Q.map (f' ⊗ₘ g') := by
  apply DerivedCategory.Q_map_eq_of_homotopy
  exact (mapBifunctorMapHomotopy₁ (HomotopyCategory.homotopyOfEq _ _ hf) g
    (curriedTensor (ModuleCat.{u} R)) upZ).trans
      (mapBifunctorMapHomotopy₂ f' (HomotopyCategory.homotopyOfEq _ _ hg)
        (curriedTensor (ModuleCat.{u} R)) upZ)

private theorem flat_naturality (a : P ⟶ P') (b : N ⟶ N')
    (hP : P.KFlat) (hP' : P'.KFlat) (hN : N.KFlat) (hN' : N'.KFlat) :
    tensorMap (Q.map a) (Q.map b) ≫ ((T).comparison P' N' hP' hN').hom =
      ((T).comparison P N hP hN).hom ≫ Q.map (a ⊗ₘ b) := by
  rw [tensorMap, Category.assoc]
  exact (T).comparison_naturality a b hP hP' hN hN'

/-- Resolve the inputs separately and follow the comparison by the tensor
of the two augmentation maps. -/
@[expose] def comparisonOfResolutions (p : P ⟶ K) (q : N ⟶ L)
    (hP : P.KFlat) (hN : N.KFlat) [QuasiIso p] [QuasiIso q] :
    dt(Q.obj K,Q.obj L) ⟶ Q.obj (K ⊗ L) :=
  inv (tensorMap (Q.map p) (Q.map q)) ≫
    ((T).comparison P N hP hN).hom ≫ Q.map (p ⊗ₘ q)

/-- Refine the two squares separately in the homotopy category, where tensoring
preserves the equalities. No quasi-isomorphism of ordinary tensor products is needed. -/
private theorem comparisonOfResolutions_spec (p : P ⟶ K) (q : N ⟶ L)
    (hP : P.KFlat) (hN : N.KFlat) [QuasiIso p] [QuasiIso q]
    (a : P' ⟶ K) (b : N' ⟶ L) (hP' : P'.KFlat) (hN' : N'.KFlat) :
    tensorMap (Q.map a) (Q.map b) ≫ comparisonOfResolutions p q hP hN =
      ((T).comparison P' N' hP' hN').hom ≫ Q.map (a ⊗ₘ b) := by
  obtain ⟨U, s, u, hU, hs, hu⟩ :=
    exists_kFlat_refinement (curriedTensor (ModuleCat.{u} R)) resolution a p inferInstance
  obtain ⟨V, t, v, hV, ht, hv⟩ :=
    exists_kFlat_refinement (curriedTensor (ModuleCat.{u} R)) resolution b q inferInstance
  have h₁ : U.KFlat := hU
  have h₂ : V.KFlat := hV
  apply (cancel_epi (tensorMap (Q.map s) (Q.map t))).mp
  rw [tensorMap_comp_assoc, ← Q.map_comp, ← Q.map_comp,
    Q_map_eq_of_quotient_map_eq hu, Q_map_eq_of_quotient_map_eq hv, Q.map_comp, Q.map_comp,
    ← tensorMap_comp, Category.assoc, comparisonOfResolutions, IsIso.hom_inv_id_assoc,
    reassoc_of% flat_naturality u v h₁ hP h₂ hN,
    reassoc_of% flat_naturality s t h₁ hP' h₂ hN',
    ← Q.map_comp, ← Q.map_comp, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    tensor_congr hu hv]

/-- Canonical comparison, without a flatness assumption on K or L. -/
def tensorComparison (K L : CochainComplex (ModuleCat.{u} R) ℤ) : dt(Q.obj K,Q.obj L) ⟶ Q.obj (K ⊗ L) := by
  choose P p hP hp using (resolution (R := R))
  exact comparisonOfResolutions (p K) (p L) (hP K) (hP L)

/-- Evaluation after precomposing with any pair of maps from K-flat complexes.
The maps themselves need not be quasi-isomorphisms. -/
@[reassoc]
theorem tensorComparison_spec (a : P ⟶ K) (b : N ⟶ L) (hP : P.KFlat) (hN : N.KFlat) :
    tensorMap (Q.map a) (Q.map b) ≫ tensorComparison K L =
      ((T).comparison P N hP hN).hom ≫ Q.map (a ⊗ₘ b) := by
  unfold tensorComparison
  have := (resolution K).choose_spec.choose_spec.2
  have := (resolution L).choose_spec.choose_spec.2
  apply comparisonOfResolutions_spec

theorem tensorComparison_eq (p : P ⟶ K) (q : N ⟶ L)
    (hP : P.KFlat) (hN : N.KFlat) [QuasiIso p] [QuasiIso q] :
    tensorComparison K L = comparisonOfResolutions p q hP hN := by
  apply (cancel_epi (tensorMap (Q.map p) (Q.map q))).mp
  rw [tensorComparison_spec p q hP hN, comparisonOfResolutions, IsIso.hom_inv_id_assoc]

@[reassoc]
theorem tensorComparison_naturality (f : K ⟶ K') (g : L ⟶ L') :
    tensorMap (Q.map f) (Q.map g) ≫ tensorComparison K' L' =
      tensorComparison K L ≫ Q.map (f ⊗ₘ g) := by
  obtain ⟨P, p, hP, hp⟩ := resolution K
  obtain ⟨N, q, hN, hq⟩ := resolution L
  apply (cancel_epi (tensorMap (Q.map p) (Q.map q))).mp
  rw [tensorMap_comp_assoc, ← Q.map_comp, ← Q.map_comp,
    tensorComparison_spec (p ≫ f) (q ≫ g) hP hN, tensorComparison_spec_assoc p q hP hN,
    ← Q.map_comp, tensorHom_comp_tensorHom]

end Comparison

section Coherence

variable {K L M P N U : CochainComplex (ModuleCat.{u} R) ℤ}

private theorem map_left_comp {X X' X'' Y Y' : D} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') :
    tensorMap (f ≫ f') g = tensorMap f (𝟙 Y) ≫ tensorMap f' g := by
  rw [tensorMap_comp, Category.id_comp]

private theorem map_right_comp {X X' Y Y' Y'' : D} (f : X ⟶ X') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorMap f (g ≫ g') = tensorMap (𝟙 X) g ≫ tensorMap f g' := by
  rw [tensorMap_comp, Category.id_comp]

private theorem compare_left (p : P ⟶ K) (q : N ⟶ L) (r : U ⟶ M)
    (hP : P.KFlat) (hN : N.KFlat) (hU : U.KFlat) :
    tensorMap (tensorMap (Q.map p) (Q.map q)) (Q.map r) ≫
        tensorMap (tensorComparison K L) (𝟙 (Q.obj M)) ≫ tensorComparison (K ⊗ L) M =
      tensorMap ((T).comparison P N hP hN).hom (𝟙 (Q.obj U)) ≫
        ((T).comparison (P ⊗ N) U (CochainComplex.KFlat.tensor R P N hP hN) hU).hom ≫
        Q.map ((p ⊗ₘ q) ⊗ₘ r) := by
  rw [tensorMap_comp_assoc, Category.comp_id, tensorComparison_spec p q hP hN,
    map_left_comp, Category.assoc,
    tensorComparison_spec (p ⊗ₘ q) r (CochainComplex.KFlat.tensor R P N hP hN) hU]

private theorem compare_right (p : P ⟶ K) (q : N ⟶ L) (r : U ⟶ M)
    (hP : P.KFlat) (hN : N.KFlat) (hU : U.KFlat) :
    tensorMap (Q.map p) (tensorMap (Q.map q) (Q.map r)) ≫
        tensorMap (𝟙 (Q.obj K)) (tensorComparison L M) ≫ tensorComparison K (L ⊗ M) =
      tensorMap (𝟙 (Q.obj P)) ((T).comparison N U hN hU).hom ≫
        ((T).comparison P (N ⊗ U) hP (CochainComplex.KFlat.tensor R N U hN hU)).hom ≫
        Q.map (p ⊗ₘ (q ⊗ₘ r)) := by
  rw [tensorMap_comp_assoc, Category.comp_id, tensorComparison_spec q r hN hU,
    map_right_comp, Category.assoc,
    tensorComparison_spec p (q ⊗ₘ r) hP (CochainComplex.KFlat.tensor R N U hN hU)]

@[reassoc]
private theorem assoc_natural {X X' Y Y' Z Z' : D} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorMap (tensorMap f g) h ≫ (derivedAssociatorIso T X' Y' Z').hom =
      (derivedAssociatorIso T X Y Z).hom ≫ tensorMap f (tensorMap g h) := by
  rw [tensorMap, Category.assoc]
  exact derivedAssociatorIso_naturality T f g h

@[reassoc]
private theorem assoc_flat (hP : P.KFlat) (hN : N.KFlat) (hU : U.KFlat) :
    (derivedAssociatorIso T (Q.obj P) (Q.obj N) (Q.obj U)).hom ≫
        tensorMap (𝟙 (Q.obj P)) ((T).comparison N U hN hU).hom ≫
        ((T).comparison P (N ⊗ U) hP (CochainComplex.KFlat.tensor R N U hN hU)).hom =
      tensorMap ((T).comparison P N hP hN).hom (𝟙 (Q.obj U)) ≫
        ((T).comparison (P ⊗ N) U (CochainComplex.KFlat.tensor R P N hP hN) hU).hom ≫
        Q.map (α_ P N U).hom := by
  simp only [tensorMap, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  exact derivedAssociatorIso_comparison T P N U hP hN hU

/-- Compatibility with the canonical derived associator for arbitrary inputs. -/
@[reassoc]
theorem tensorComparison_assoc (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    tensorMap (tensorComparison K L) (𝟙 (Q.obj M)) ≫ tensorComparison (K ⊗ L) M ≫
        Q.map (α_ K L M).hom =
      (derivedAssociatorIso T (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫
        tensorMap (𝟙 (Q.obj K)) (tensorComparison L M) ≫ tensorComparison K (L ⊗ M) := by
  obtain ⟨P, p, hP, hp⟩ := resolution K
  obtain ⟨N, q, hN, hq⟩ := resolution L
  obtain ⟨U, r, hU, hr⟩ := resolution M
  apply (cancel_epi (tensorMap (tensorMap (Q.map p) (Q.map q)) (Q.map r))).mp
  rw [reassoc_of% compare_left p q r hP hN hU, assoc_natural_assoc,
    compare_right p q r hP hN hU, assoc_flat_assoc hP hN hU,
    ← Q.map_comp, ← Q.map_comp, associator_naturality]

end Coherence

section Product

variable (B : SimplexCategory ⥤ CommAlgCat.{u} R)

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80. The derived cup product on
the alternating representative, computed by resolving both inputs. -/
@[expose] def cupD : dt(Q.obj (A B),Q.obj (A B)) ⟶ Q.obj (A B) :=
  tensorComparison (A B) (A B) ≫ Q.map (awMap B)

/-- Compute on any two K-flat sources, including products of resolutions. -/
theorem cupD_spec {P N : CochainComplex (ModuleCat.{u} R) ℤ} (p : P ⟶ A B) (q : N ⟶ A B)
    (hP : P.KFlat) (hN : N.KFlat) :
    tensorMap (Q.map p) (Q.map q) ≫ cupD B =
      ((T).comparison P N hP hN).hom ≫ Q.map ((p ⊗ₘ q) ≫ awMap B) := by
  rw [cupD, tensorComparison_spec_assoc p q hP hN, Q.map_comp]

/-- Both resolutions can be chosen independently. -/
theorem cupD_eq_of_resolutions {P N : CochainComplex (ModuleCat.{u} R) ℤ} (p : P ⟶ A B) (q : N ⟶ A B)
    (hP : P.KFlat) (hN : N.KFlat) [QuasiIso p] [QuasiIso q] :
    cupD B = inv (tensorMap (Q.map p) (Q.map q)) ≫
      ((T).comparison P N hP hN).hom ≫ Q.map ((p ⊗ₘ q) ≫ awMap B) := by
  rw [← cupD_spec B p q hP hN, IsIso.inv_hom_id_assoc]

variable {B} in
/-- Paper: Complete Proposition I.3.1.5.1, pp. 81–82. Every map of cosimplicial
algebras preserves the derived cup product. -/
theorem cupD_map {B' : SimplexCategory ⥤ CommAlgCat.{u} R} (f : B ⟶ B') :
    cupD B ≫ Q.map (Amap f) =
      tensorMap (Q.map (Amap f)) (Q.map (Amap f)) ≫ cupD B' := by
  rw [cupD, cupD, Category.assoc, tensorComparison_naturality_assoc,
    ← Q.map_comp, ← Q.map_comp, awMap_map]

/-- Associativity with the canonical associator of the derived tensor product. -/
theorem cupD_assoc :
    tensorMap (cupD B) (𝟙 (Q.obj (A B))) ≫ cupD B =
      (derivedAssociatorIso T (Q.obj (A B)) (Q.obj (A B)) (Q.obj (A B))).hom ≫
        tensorMap (𝟙 (Q.obj (A B))) (cupD B) ≫ cupD B := by
  unfold cupD
  rw [map_left_comp, map_right_comp, Category.assoc, Category.assoc _ _ (tensorComparison _ _ ≫ _)]
  have e : 𝟙 (Q.obj (A B)) = Q.map (𝟙 (A B)) := (Q.map_id _).symm
  rw [e, tensorComparison_naturality_assoc, tensorComparison_naturality_assoc,
    ← Q.map_comp, ← Q.map_comp, awMap_assoc B, Q.map_comp, ← e, tensorComparison_assoc_assoc]

end Product

section DerivedUnit

open CochainComplex.KFlatHomotopyTensor

local notation "I₀" => 𝟙_ (CochainComplex (ModuleCat R) ℤ)

omit [HasDerivedCategory (ModuleCat.{u} R)] in
private theorem swap_unit (K : CochainComplex (ModuleCat.{u} R) ℤ) (s : I₀ ⊗ K ⟶ K ⊗ I₀) (hs : IsKoszulSwap I₀ K s) :
    s ≫ (ρ_ K).hom = (λ_ K).hom := by
  have he : (λ_ K).inv ≫ s = (ρ_ K).inv := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have e := hs 0 n n (zero_add n)
    rw [zero_mul, Int.negOnePow_zero, one_smul] at e
    change ((λ_ K).inv ≫ s).f n x = (ρ_ K).inv.f n x
    rw [comp_f, ModuleCat.comp_apply, pure_left, pure_right]
    let u := (singleObjXSelf upZ 0 (ModuleCat.of R R)).inv (1 : R)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (u ⊗ₜ[R] x)
  apply (cancel_epi (λ_ K).inv).mp
  rw [← Category.assoc, he, Iso.inv_hom_id, Iso.inv_hom_id]

private theorem flat_left_unit (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) :
    ((T).comparison I₀ P kFlat_unit hP).hom ≫ Q.map (λ_ P).hom =
      (derivedTensorProductCommIso (Q.obj I₀) (Q.obj P)).hom ≫
        (derivedTensorProductRightUnitorIso (Q.obj P)).hom := by
  obtain ⟨s, hs, he⟩ := (derivedTensorProductKoszulBraiding R).isKoszul I₀ P kFlat_unit hP
  rw [← swap_unit P s hs, Q.map_comp, he, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, (T).rightUnitor_comparison]
  rfl

private theorem right_unit_natural {X Y : D} (f : X ⟶ Y) :
    tensorMap f (𝟙 (Q.obj I₀)) ≫ (derivedTensorProductRightUnitorIso Y).hom =
      (derivedTensorProductRightUnitorIso X).hom ≫ f := by
  rw [tensorMap, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (T).rightUnitor.hom.naturality f

private theorem left_unit_natural {X Y : D} (f : X ⟶ Y) :
    tensorMap (𝟙 (Q.obj I₀)) f ≫ (derivedTensorProductCommIso (Q.obj I₀) Y).hom ≫
        (derivedTensorProductRightUnitorIso Y).hom =
      (derivedTensorProductCommIso (Q.obj I₀) X).hom ≫
        (derivedTensorProductRightUnitorIso X).hom ≫ f := by
  have e : tensorMap (𝟙 (Q.obj I₀)) f ≫ (derivedTensorProductCommIso (Q.obj I₀) Y).hom =
      (derivedTensorProductCommIso (Q.obj I₀) X).hom ≫ tensorMap f (𝟙 (Q.obj I₀)) := by
    simp only [tensorMap, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
    exact ((derivedTensorProductKoszulBraiding R).iso.hom.app (Q.obj I₀)).naturality f
  rw [reassoc_of% e, right_unit_natural]

/-- The right constraint of the comparison is the canonical derived right unitor. -/
theorem tensorComparison_right_unit (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    tensorComparison K I₀ ≫ Q.map (ρ_ K).hom =
      (derivedTensorProductRightUnitorIso (Q.obj K)).hom := by
  obtain ⟨P, p, hP, hp⟩ := resolution K
  apply (cancel_epi (tensorMap (Q.map p) (𝟙 (Q.obj I₀)))).mp
  rw [right_unit_natural, ← Q.map_id, tensorComparison_spec_assoc p (𝟙 I₀) hP kFlat_unit,
    ← Q.map_comp, tensorHom_id, rightUnitor_naturality, Q.map_comp,
    ← Category.assoc, (T).rightUnitor_comparison]
  rfl

/-- The left constraint uses the Koszul symmetry and the derived right unitor. -/
theorem tensorComparison_left_unit (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    tensorComparison I₀ K ≫ Q.map (λ_ K).hom =
      (derivedTensorProductCommIso (Q.obj I₀) (Q.obj K)).hom ≫
        (derivedTensorProductRightUnitorIso (Q.obj K)).hom := by
  obtain ⟨P, p, hP, hp⟩ := resolution K
  apply (cancel_epi (tensorMap (𝟙 (Q.obj I₀)) (Q.map p))).mp
  rw [left_unit_natural, ← Q.map_id, tensorComparison_spec_assoc (𝟙 I₀) p kFlat_unit hP,
    ← Q.map_comp, id_tensorHom, leftUnitor_naturality, Q.map_comp,
    reassoc_of% flat_left_unit P hP]

variable (B : SimplexCategory ⥤ CommAlgCat.{u} R)

/-- The derived unit is represented by the unit in degree zero. -/
@[expose] def unitD : Q.obj I₀ ⟶ Q.obj (A B) := Q.map (awUnit B)

variable {B} in
theorem unitD_map {B' : SimplexCategory ⥤ CommAlgCat.{u} R} (f : B ⟶ B') :
    unitD B ≫ Q.map (Amap f) = unitD B' := by
  rw [unitD, unitD, ← Q.map_comp, awUnit_map]

theorem cupD_left_unit :
    tensorMap (unitD B) (𝟙 (Q.obj (A B))) ≫ cupD B =
      (derivedTensorProductCommIso (Q.obj I₀) (Q.obj (A B))).hom ≫
        (derivedTensorProductRightUnitorIso (Q.obj (A B))).hom := by
  rw [unitD, cupD, ← Q.map_id, tensorComparison_naturality_assoc, ← Q.map_comp,
    awMap_left_unit, tensorComparison_left_unit]

theorem cupD_right_unit :
    tensorMap (𝟙 (Q.obj (A B))) (unitD B) ≫ cupD B =
      (derivedTensorProductRightUnitorIso (Q.obj (A B))).hom := by
  rw [unitD, cupD, ← Q.map_id, tensorComparison_naturality_assoc, ← Q.map_comp,
    awMap_right_unit, tensorComparison_right_unit]

end DerivedUnit
end Derived

section Scalars

open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

variable {S : Type u} [CommRing S] (f : R →+* S)

attribute [local instance] HasDerivedCategory.standard

/-- Degreewise scalar extension on the algebra diagram. -/
@[expose] def extendAlgebras : CommAlgCat.{u} R ⥤ CommAlgCat.{u} S := by
  letI := f.toAlgebra
  exact {
    obj := fun X => CommAlgCat.of S (S ⊗[R] X)
    map := fun g => CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) g.hom)
    map_id := fun X => CommAlgCat.hom_ext Algebra.TensorProduct.map_id
    map_comp := fun g h => CommAlgCat.hom_ext (Algebra.TensorProduct.map_id_comp h.hom g.hom) }

local notation "E" => extensionOfScalarsCochain f
local notation "Ext" => ModuleCat.extendScalars f
local notation "Bₛ" B:arg => (B ⋙ extendAlgebras f)

variable (B : SimplexCategory ⥤ CommAlgCat.{u} R)

private def scalarNatIso :
    ((Ext).mapHomologicalComplex (.up ℕ)).obj ((affineCochains R).obj B) ≅
    (affineCochains S).obj (Bₛ B) := by
  let G := ModuleCat.extendScalars.{u,u,u} f
  let X := B ⋙ forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat.{u} R)
  exact (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso G).app X

/-- Ordinary extension of alternating cochains agrees with the cochains of
the degreewise tensor product of algebras. -/
def scalarIso : (E).obj (A B) ≅ A (Bₛ B) :=
  (mapHomologicalComplexExtendIso (Ext) ((affineCochains R).obj B) upN).symm ≪≫
    ((upN).extendFunctor _).mapIso (scalarNatIso f B)

theorem scalarIso_tmul (i : ℕ) (s : S) (x : B.obj ⦋i⦌) :
    (scalarIso f B).hom.f i (s ⊗ₜ[R,f] cochain B i x) =
      cochain (Bₛ B) i (s ⊗ₜ[R,f] x) := by
  let K := (affineCochains R).obj B
  let L := (affineCochains S).obj (Bₛ B)
  let e := (eval (ModuleCat S) upZ (↑i)).mapIso (scalarIso f B)
  apply e.toLinearEquiv.symm.injective
  change e.toLinearEquiv.symm (e.toLinearEquiv _) = e.inv _
  erw [LinearEquiv.symm_apply_apply]
  symm
  change (extendMap (scalarNatIso f B).inv upN ≫
    (mapHomologicalComplexExtendIso (Ext) K upN).hom).f i
      ((L.extendXIso upN (ComplexShape.embeddingUpNat_f i)).inv _) = _
  erw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (ComplexShape.embeddingUpNat_f i)]
  erw [← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
  rfl

/-- On pure tensors the two new coefficients multiply before the
front/back face product. -/
theorem awMap_scalar_pure {i j n : ℕ} (h : i+j = n) (s t : S)
    (x : B.obj ⦋i⦌) (y : B.obj ⦋j⦌) :
    (awMap (Bₛ B)).f n (pureTensor (A (Bₛ B)) (A (Bₛ B)) (by omega : (i : ℤ)+j = n)
      (cochain (Bₛ B) i (s ⊗ₜ[R,f] x)) (cochain (Bₛ B) j (t ⊗ₜ[R,f] y))) =
      cochain (Bₛ B) n ((s*t) ⊗ₜ[R,f] aw B h x y) := by
  erw [awMap_pure _ h]
  apply congrArg (cochain (Bₛ B) n)
  let := f.toAlgebra
  exact Algebra.TensorProduct.tmul_mul_tmul s t _ _

private theorem aw_scalar {i j n : ℤ} (h : i+j = n) (s t : S)
    (x : (A B).X i) (y : (A B).X j) :
    (scalarIso f B).hom.f n ((s*t) ⊗ₜ[R,f] (awMap B).f n (pureTensor (A B) (A B) h x y)) =
    (awMap (Bₛ B)).f n (pureTensor (A (Bₛ B)) (A (Bₛ B)) h
      ((scalarIso f B).hom.f i (s ⊗ₜ[R,f] x)) ((scalarIso f B).hom.f j (t ⊗ₜ[R,f] y))) := by
  cases i with
  | negSucc i =>
    rw [neg_zero B i x]
    simp only [pureTensor, TensorProduct.zero_tmul, map_zero]
    erw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero, map_zero,
      TensorProduct.zero_tmul, map_zero, map_zero]
  | ofNat i =>
    cases j with
    | negSucc j =>
      rw [neg_zero B j y]
      simp only [pureTensor, TensorProduct.tmul_zero, map_zero]
      erw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero, map_zero,
        TensorProduct.tmul_zero, map_zero, map_zero]
    | ofNat j =>
      subst n
      obtain ⟨x, rfl⟩ := (cochain B i).surjective x
      obtain ⟨y, rfl⟩ := (cochain B j).surjective y
      erw [awMap_pure B (rfl : i+j = i+j), scalarIso_tmul, scalarIso_tmul,
        scalarIso_tmul, awMap_scalar_pure f B (rfl : i+j = i+j)]

section ScalarTensor

variable {P N : CochainComplex (ModuleCat.{u} R) ℤ}

private theorem extend_pure {K L : CochainComplex (ModuleCat.{u} R) ℤ} (a : K ⟶ L) (i : ℤ) (s : S) (x : K.X i) :
    ((E).map a).f i (s ⊗ₜ[R,f] x) = s ⊗ₜ[R,f] a.f i x := rfl

/-- A tensor comparison for extension of scalars with its formula on summands. -/
private structure Change (K L : CochainComplex (ModuleCat.{u} R) ℤ) where
  iso : (E).obj K ⊗ (E).obj L ≅ (E).obj (K ⊗ L)
  standard : IsTensorBaseChangeIso.{u,u,0} f K L iso

private theorem baseChange_pure (e : (E).obj P ⊗ (E).obj N ≅ (E).obj (P ⊗ N))
    (he : IsTensorBaseChangeIso.{u,u,0} f P N e)
    {i j n : ℤ} (h : i+j = n) (s t : S) (x : P.X i) (y : N.X j) :
    e.hom.f n (pureTensor ((E).obj P) ((E).obj N) h (s ⊗ₜ[R,f] x) (t ⊗ₜ[R,f] y)) =
      (s*t) ⊗ₜ[R,f] pureTensor P N h x y := by
  let := f.toAlgebra
  have v := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (he i j n h))
    ((s ⊗ₜ[R] x) ⊗ₜ[S] (t ⊗ₜ[R] y))
  refine v.trans ?_
  change (Ext).map (ιTensorObj P N i j n h)
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (P.X i) (N.X j)).symm
      ((s ⊗ₜ[R] x) ⊗ₜ[S] (t ⊗ₜ[R] y))) = _
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
  rfl

private theorem ext_scalar {X Y : ModuleCat.{u} R} {Z : ModuleCat.{u} S}
    {a b : (Ext).obj X ⊗ (Ext).obj Y ⟶ Z}
    (h : ∀ (s t : S) (x : X) (y : Y),
      a ((s ⊗ₜ[R,f] x) ⊗ₜ[S] (t ⊗ₜ[R,f] y)) = b ((s ⊗ₜ[R,f] x) ⊗ₜ[S] (t ⊗ₜ[R,f] y))) :
    a = b := by
  let := f.toAlgebra
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  change TensorProduct R S X at x
  change TensorProduct R S Y at y
  change a (x ⊗ₜ[S] y) = b (x ⊗ₜ[S] y)
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => erw [TensorProduct.add_tmul, map_add, map_add, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => erw [TensorProduct.tmul_add, map_add, map_add, hy, hy']
    | tmul t y => exact h s t x y

/-- The scalar comparison respects multiplication on arbitrary representatives
mapping into the two factors of the cup product. -/
theorem awMap_scalar (p : P ⟶ A B) (q : N ⟶ A B)
    (e : (E).obj P ⊗ (E).obj N ≅ (E).obj (P ⊗ N))
    (he : IsTensorBaseChangeIso.{u,u,0} f P N e) :
    e.hom ≫ (E).map ((p ⊗ₘ q) ≫ awMap B) ≫ (scalarIso f B).hom =
      (((E).map p ≫ (scalarIso f B).hom) ⊗ₘ ((E).map q ≫ (scalarIso f B).hom)) ≫
        awMap (Bₛ B) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext (K₁ := (E).obj P) (K₂ := (E).obj N)
    (F := curriedTensor (ModuleCat.{u} S)) (c := upZ)
  intro i j h
  apply ext_scalar f (X := P.X i) (Y := N.X j)
  intro s t x y
  let z := pureTensor ((E).obj P) ((E).obj N) h (s ⊗ₜ[R,f] x) (t ⊗ₜ[R,f] y)
  change (scalarIso f B).hom.f n (((E).map ((p ⊗ₘ q) ≫ awMap B)).f n (e.hom.f n z)) =
    (awMap (Bₛ B)).f n ((((E).map p ≫ (scalarIso f B).hom) ⊗ₘ
      ((E).map q ≫ (scalarIso f B).hom)).f n z)
  dsimp only [z]
  erw [baseChange_pure f e he h s t x y, extend_pure, pure_map]
  change (scalarIso f B).hom.f n ((s*t) ⊗ₜ[R,f]
      (awMap B).f n ((p ⊗ₘ q).f n (pureTensor P N h x y))) =
    (awMap (Bₛ B)).f n (pureTensor (A (Bₛ B)) (A (Bₛ B)) h
      ((scalarIso f B).hom.f i (((E).map p).f i (s ⊗ₜ[R,f] x)))
      ((scalarIso f B).hom.f j (((E).map q).f j (t ⊗ₜ[R,f] y))))
  erw [pure_map, extend_pure, extend_pure]
  exact aw_scalar f B h s t _ _

end ScalarTensor

section DerivedScalars

/-- Derived scalar extension in the common module universe. -/
@[expose] def scalarExtension : TotalDerivedExtensionScalars.{u,0,u} f :=
  derivedExtensionScalarsGeneral.{u,0,u} f

local notation "BC" => scalarExtension f
local notation "G" => TotalDerivedExtensionScalars.functor BC
local notation "tR" => canonicalDerivedTensorProduct R
local notation "tS" => canonicalDerivedTensorProduct S
local notation "dtS(" X "," Y ")" =>
  Functor.obj (Functor.obj (DerivedTensorProduct.tensor tS) X) Y

/-- The monoidal comparison of derived scalar extension for the same
derived tensor products as in `cupD`. -/
@[expose] def scalarTensorIso (X Y : DObj R) :
    dtS((G).obj X,(G).obj Y) ≅ (G).obj (((tR).tensor.obj X).obj Y) :=
  (derivedExtensionScalarsTensorIso.{u,u,0} f (tR).toGeneral (tS).toGeneral
    (BC)).iso.app (X,Y)

@[reassoc]
theorem scalarTensorIso_natural {X X' Y Y' : DObj R} (a : X ⟶ X') (b : Y ⟶ Y') :
    tensorMap ((G).map a) ((G).map b) ≫ (scalarTensorIso f X' Y').hom =
      (scalarTensorIso f X Y).hom ≫ (G).map (tensorMap a b) :=
  (derivedExtensionScalarsTensorIso.{u,u,0} f (tR).toGeneral (tS).toGeneral
    (BC)).iso.hom.naturality (X := (X,Y)) (Y := (X',Y')) (a,b)

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. Product on the derived scalar
extension, also defined when ordinary extension does not compute it. -/
@[expose] def scalarCup :
    dtS((G).obj (Q.obj (A B)),(G).obj (Q.obj (A B))) ⟶ (G).obj (Q.obj (A B)) :=
  (scalarTensorIso f (Q.obj (A B)) (Q.obj (A B))).hom ≫ (G).map (cupD B)

variable {B} in
theorem scalarCup_map {B' : SimplexCategory ⥤ CommAlgCat.{u} R} (g : B ⟶ B') :
    scalarCup f B ≫ (G).map (Q.map (Amap g)) =
      tensorMap ((G).map (Q.map (Amap g))) ((G).map (Q.map (Amap g))) ≫ scalarCup f B' := by
  rw [scalarCup, scalarCup, Category.assoc, scalarTensorIso_natural_assoc,
    ← (G).map_comp, ← (G).map_comp, cupD_map]

/-- The comparison of scalar extension on an arbitrary complex. -/
@[expose] def scalarComparison (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (G).obj (Q.obj P) ⟶ Q.obj ((E).obj P) :=
  (BC).comparison.app P

/-- The comparison to the alternating cochains of the degreewise
base change. It is a morphism for every ring homomorphism. -/
@[expose] def toScalar : (G).obj (Q.obj (A B)) ⟶ Q.obj (A (Bₛ B)) :=
  scalarComparison f (A B) ≫ Q.map (scalarIso f B).hom

private theorem scalar_natural {P N : CochainComplex (ModuleCat.{u} R) ℤ} (p : P ⟶ N) :
    (G).map (Q.map p) ≫ scalarComparison f N =
      scalarComparison f P ≫ Q.map ((E).map p) :=
  (BC).comparison.naturality p

private theorem scalar_flat (P N : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) (hN : N.KFlat) :
    ∃ (h₁ : ((E).obj P).KFlat) (h₂ : ((E).obj N).KFlat)
      (e : (E).obj P ⊗ (E).obj N ≅ (E).obj (P ⊗ N)),
      IsTensorBaseChangeIso.{u,u,0} f P N e ∧
        tensorMap (scalarComparison f P) (scalarComparison f N) ≫
            ((tS).comparison _ _ h₁ h₂).hom ≫ Q.map e.hom =
          (scalarTensorIso f (Q.obj P) (Q.obj N)).hom ≫
            (G).map ((tR).comparison P N hP hN).hom ≫ scalarComparison f (P ⊗ N) := by
  obtain ⟨h₁, h₂, e, he, hc⟩ := (derivedExtensionScalarsTensorIso.{u,u,0}
    f (tR).toGeneral (tS).toGeneral (BC)).comparison P N hP hN
  refine ⟨h₁, h₂, e, he, ?_⟩
  rw [tensorMap, Category.assoc]
  exact hc

/-- Evaluate the product after derived scalar extension using any two K-flat
sources over the original ring. -/
theorem scalarCup_spec {P N : CochainComplex (ModuleCat.{u} R) ℤ} (p : P ⟶ A B) (q : N ⟶ A B)
    (hP : P.KFlat) (hN : N.KFlat) :
    tensorMap ((G).map (Q.map p)) ((G).map (Q.map q)) ≫ scalarCup f B =
      (scalarTensorIso f (Q.obj P) (Q.obj N)).hom ≫
        (G).map ((tR).comparison P N hP hN).hom ≫ (G).map (Q.map ((p ⊗ₘ q) ≫ awMap B)) := by
  rw [scalarCup, scalarTensorIso_natural_assoc, ← (G).map_comp, cupD_spec B p q hP hN,
    (G).map_comp]

private theorem scalar_leg {P : CochainComplex (ModuleCat.{u} R) ℤ} (p : P ⟶ A B) :
    (G).map (Q.map p) ≫ toScalar f B =
      scalarComparison f P ≫ Q.map ((E).map p ≫ (scalarIso f B).hom) := by
  rw [toScalar, ← Category.assoc, scalar_natural f p, Category.assoc, Q.map_comp]

private theorem scalar_tensor_comp {P N : CochainComplex (ModuleCat.{u} R) ℤ} (p : P ⟶ A B) (q : N ⟶ A B)
    (h₁ : ((E).obj P).KFlat) (h₂ : ((E).obj N).KFlat) :
    tensorMap ((G).map (Q.map p)) ((G).map (Q.map q)) ≫
        tensorMap (toScalar f B) (toScalar f B) ≫ cupD (Bₛ B) =
      tensorMap (scalarComparison f P) (scalarComparison f N) ≫
        ((tS).comparison _ _ h₁ h₂).hom ≫
          Q.map (((E).map p ≫ (scalarIso f B).hom) ⊗ₘ ((E).map q ≫ (scalarIso f B).hom)) ≫
          Q.map (awMap (Bₛ B)) := by
  rw [tensorMap_comp_assoc, scalar_leg, scalar_leg]
  rw [← tensorMap_comp, Category.assoc, cupD, tensorComparison_spec_assoc _ _ h₁ h₂]

/-- The canonical morphism from derived to degreewise scalar extension
intertwines the products, without any flatness assumption. -/
theorem scalarCup_toScalar :
    scalarCup f B ≫ toScalar f B =
      tensorMap (toScalar f B) (toScalar f B) ≫ cupD (Bₛ B) := by
  obtain ⟨P, p, hP, hp⟩ := resolution (A B)
  obtain ⟨N, q, hN, hq⟩ := resolution (A B)
  obtain ⟨h₁, h₂, e, he, hc⟩ := scalar_flat f P N hP hN
  apply (cancel_epi (tensorMap ((G).map (Q.map p)) ((G).map (Q.map q)))).mp
  rw [reassoc_of% scalarCup_spec f B p q hP hN, scalar_tensor_comp f B p q h₁ h₂, scalar_leg]
  rw [← reassoc_of% hc, ← Q.map_comp, awMap_scalar f B p q e he, Q.map_comp]

section ScalarLaws

open CochainComplex.KFlatHomotopyTensor

/-- Resolve before changing rings. Each input may be lifted independently,
so we can apply the same formula a second time to a product of inputs. -/
private def leg {P : CochainComplex (ModuleCat.{u} R) ℤ} (a : P ⟶ A B) (hP : P.KFlat) :
    Q.obj ((E).obj P) ⟶ (G).obj (Q.obj (A B)) := by
  have : IsIso (scalarComparison f P) := (BC).comparison_isIso_of_kFlat P hP
  exact inv (scalarComparison f P) ≫ (G).map (Q.map a)

variable {P N : CochainComplex (ModuleCat.{u} R) ℤ}

private theorem leg_cancel (a : P ⟶ A B) (hP : P.KFlat) :
    scalarComparison f P ≫ leg f B a hP = (G).map (Q.map a) := by
  have : IsIso (scalarComparison f P) := (BC).comparison_isIso_of_kFlat P hP
  change scalarComparison f P ≫ inv (scalarComparison f P) ≫ _ = _
  rw [IsIso.hom_inv_id_assoc]

private theorem leg_iso (a : P ⟶ A B) (hP : P.KFlat) [QuasiIso a] :
    IsIso (leg f B a hP) := by
  have : IsIso (scalarComparison f P) := (BC).comparison_isIso_of_kFlat P hP
  apply (isIso_comp_left_iff (scalarComparison f P) _).mp
  rw [leg_cancel]
  infer_instance

@[reassoc]
private theorem leg_comp (a : P ⟶ N) (b : N ⟶ A B) (hP : P.KFlat) (hN : N.KFlat) :
    Q.map ((E).map a) ≫ leg f B b hN = leg f B (a ≫ b) hP := by
  have : IsIso (scalarComparison f P) := (BC).comparison_isIso_of_kFlat P hP
  apply (cancel_epi (scalarComparison f P)).mp
  rw [← Category.assoc, ← scalar_natural, Category.assoc, leg_cancel, leg_cancel,
    Q.map_comp, (G).map_comp]

private theorem leg_product (a : P ⟶ A B) (b : N ⟶ A B) (hP : P.KFlat) (hN : N.KFlat) :
    ∃ e : Change f P N,
      tensorMap (leg f B a hP) (leg f B b hN) ≫ scalarCup f B =
        tensorComparison ((E).obj P) ((E).obj N) ≫ Q.map e.iso.hom ≫
          leg f B ((a ⊗ₘ b) ≫ awMap B) (CochainComplex.KFlat.tensor R P N hP hN) := by
  obtain ⟨h₁, h₂, e, he, hc⟩ := scalar_flat f P N hP hN
  refine ⟨⟨e, he⟩, ?_⟩
  have ht := tensorComparison_spec (𝟙 ((E).obj P)) (𝟙 ((E).obj N)) h₁ h₂
  rw [Q.map_id, Q.map_id, tensorMap_id, Category.id_comp, id_tensorHom_id,
    Q.map_id, Category.comp_id] at ht
  rw [ht]
  have : IsIso (scalarComparison f P) := (BC).comparison_isIso_of_kFlat P hP
  have : IsIso (scalarComparison f N) := (BC).comparison_isIso_of_kFlat N hN
  apply (cancel_epi (tensorMap (scalarComparison f P) (scalarComparison f N))).mp
  rw [tensorMap_comp_assoc, leg_cancel, leg_cancel, scalarCup_spec f B a b hP hN,
    reassoc_of% hc, leg_cancel]

local notation "IR" => 𝟙_ (CochainComplex (ModuleCat R) ℤ)
local notation "IS" => 𝟙_ (CochainComplex (ModuleCat S) ℤ)
local notation "r₀" => (singleObjXSelf upZ 0 (ModuleCat.of R R))
local notation "s₀" => (singleObjXSelf upZ 0 (ModuleCat.of S S))

private def scalarOne : IS ⟶ (E).obj IR :=
  let v : ((E).obj IR).X 0 := (1 : S) ⊗ₜ[R,f] (r₀).inv (1 : R)
  mkHomFromSingle (K := (E).obj IR) (j := 0) (A := ModuleCat.of S S)
    (ModuleCat.ofHom (Y := ((E).obj IR).X 0) (LinearMap.toSpanSingleton S (((E).obj IR).X 0) v)) (by
      intro k _
      have hd : ((E).obj IR).d 0 k = 0 := by
        change (Ext).map ((IR).d 0 k) = _
        erw [single_obj_d, CategoryTheory.Functor.map_zero]
        rfl
      erw [hd, Limits.comp_zero])

private theorem scalarOne_apply :
    (scalarOne f).f 0 ((s₀).inv (1 : S)) = (1 : S) ⊗ₜ[R,f] (r₀).inv (1 : R) := by
  unfold scalarOne
  erw [← ModuleCat.comp_apply, mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  exact one_smul S (show ((E).obj IR).X 0 from (1 : S) ⊗ₜ[R,f] (r₀).inv (1 : R))

private theorem scalar_left (e : Change f IR P) :
    (scalarOne f ⊗ₘ 𝟙 ((E).obj P)) ≫ e.iso.hom ≫ (E).map (λ_ P).hom = (λ_ ((E).obj P)).hom := by
  apply (cancel_epi (λ_ ((E).obj P)).inv).mp
  rw [Iso.inv_hom_id]
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.ExtendScalars.hom_ext (f := f) (M := P.X n)
  intro x
  have hx := pure_left P n x
  change ((λ_ ((E).obj P)).inv ≫ _).f n ((1 : S) ⊗ₜ[R,f] x) = _
  erw [comp_f, comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    pure_left, pure_map, id_f, ModuleCat.id_apply, scalarOne_apply, baseChange_pure f e.iso e.standard,
    one_mul (1 : S), ← hx]
  change (1 : S) ⊗ₜ[R,f] ((λ_ P).hom.f n ((λ_ P).inv.f n x)) = (1 : S) ⊗ₜ[R,f] x
  rw [← ModuleCat.comp_apply, ← comp_f, Iso.inv_hom_id]
  rfl

private theorem scalar_right (e : Change f P IR) :
    (𝟙 ((E).obj P) ⊗ₘ scalarOne f) ≫ e.iso.hom ≫ (E).map (ρ_ P).hom = (ρ_ ((E).obj P)).hom := by
  apply (cancel_epi (ρ_ ((E).obj P)).inv).mp
  rw [Iso.inv_hom_id]
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.ExtendScalars.hom_ext (f := f) (M := P.X n)
  intro x
  have hx := pure_right P n x
  change ((ρ_ ((E).obj P)).inv ≫ _).f n ((1 : S) ⊗ₜ[R,f] x) = _
  erw [comp_f, comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    pure_right, pure_map, id_f, ModuleCat.id_apply, scalarOne_apply, baseChange_pure f e.iso e.standard,
    one_mul (1 : S), ← hx]
  change (1 : S) ⊗ₜ[R,f] ((ρ_ P).hom.f n ((ρ_ P).inv.f n x)) = (1 : S) ⊗ₜ[R,f] x
  rw [← ModuleCat.comp_apply, ← comp_f, Iso.inv_hom_id]
  rfl

/-- The derived scalar extension of the unit sends one to one. -/
def scalarUnit : Q.obj IS ⟶ (G).obj (Q.obj (A B)) :=
  Q.map (scalarOne f) ≫ leg f B (awUnit B) kFlat_unit

variable {B} in
theorem scalarUnit_map {B' : SimplexCategory ⥤ CommAlgCat.{u} R} (g : B ⟶ B') :
    scalarUnit f B ≫ (G).map (Q.map (Amap g)) = scalarUnit f B' := by
  rw [scalarUnit, scalarUnit, Category.assoc]
  apply congrArg (Q.map (scalarOne f) ≫ ·)
  have : IsIso (scalarComparison f IR) := (BC).comparison_isIso_of_kFlat IR kFlat_unit
  apply (cancel_epi (scalarComparison f IR)).mp
  rw [← Category.assoc, leg_cancel, leg_cancel, ← (G).map_comp, ← Q.map_comp, awUnit_map]

private theorem scalarOne_comp :
    scalarOne f ≫ (E).map (awUnit B) ≫ (scalarIso f B).hom = awUnit (Bₛ B) := by
  apply from_single_hom_ext (j := (0 : ℤ)) (A := ModuleCat.of S S)
  apply (cancel_epi (s₀).inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change ((s₀).inv ≫ (scalarOne f ≫ (E).map (awUnit B) ≫ (scalarIso f B).hom).f 0) (1 : S) =
    ((s₀).inv ≫ (awUnit (Bₛ B)).f 0) (1 : S)
  rw [comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, scalarOne_apply]
  erw [extend_pure f (awUnit B), awUnit_apply B, awUnit_apply (Bₛ B), one_smul, one_smul]
  exact scalarIso_tmul f B 0 1 1

/-- The comparison with the degreewise scalar extension preserves the unit. -/
theorem scalarUnit_toScalar :
    scalarUnit f B ≫ toScalar f B = unitD (Bₛ B) := by
  have h : leg f B (awUnit B) kFlat_unit ≫ toScalar f B =
      Q.map ((E).map (awUnit B) ≫ (scalarIso f B).hom) := by
    have : IsIso (scalarComparison f IR) := (BC).comparison_isIso_of_kFlat IR kFlat_unit
    apply (cancel_epi (scalarComparison f IR)).mp
    rw [← Category.assoc, leg_cancel, scalar_leg]
  rw [scalarUnit, Category.assoc, h, ← Q.map_comp, scalarOne_comp, unitD]

private theorem aw_left_leg (p : P ⟶ A B) :
    (awUnit B ⊗ₘ p) ≫ awMap B = (λ_ P).hom ≫ p := by
  rw [← leftUnitor_naturality, ← awMap_left_unit, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

private theorem aw_right_leg (p : P ⟶ A B) :
    (p ⊗ₘ awUnit B) ≫ awMap B = (ρ_ P).hom ≫ p := by
  rw [← rightUnitor_naturality, ← awMap_right_unit, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

theorem scalarCup_left_unit :
    tensorMap (scalarUnit f B) (𝟙 ((G).obj (Q.obj (A B)))) ≫ scalarCup f B =
      (derivedTensorProductCommIso (Q.obj IS) ((G).obj (Q.obj (A B)))).hom ≫
        (derivedTensorProductRightUnitorIso ((G).obj (Q.obj (A B)))).hom := by
  obtain ⟨P, p, hP, hp⟩ := resolution (A B)
  have := leg_iso f B p hP
  obtain ⟨e, hm⟩ := leg_product f B (awUnit B) p kFlat_unit hP
  apply (cancel_epi (tensorMap (𝟙 (Q.obj IS)) (leg f B p hP))).mp
  rw [left_unit_natural, tensorMap_comp_assoc, Category.id_comp, Category.comp_id,
    scalarUnit, map_left_comp, Category.assoc, hm, aw_left_leg, ← leg_comp f B _ _ _ hP,
    ← Q.map_id, tensorComparison_naturality_assoc, ← Q.map_comp_assoc e.iso.hom, ← Q.map_comp_assoc,
    scalar_left f e, ← Category.assoc, tensorComparison_left_unit, Category.assoc]

theorem scalarCup_right_unit :
    tensorMap (𝟙 ((G).obj (Q.obj (A B)))) (scalarUnit f B) ≫ scalarCup f B =
      (derivedTensorProductRightUnitorIso ((G).obj (Q.obj (A B)))).hom := by
  obtain ⟨P, p, hP, hp⟩ := resolution (A B)
  have := leg_iso f B p hP
  obtain ⟨e, hm⟩ := leg_product f B p (awUnit B) hP kFlat_unit
  apply (cancel_epi (tensorMap (leg f B p hP) (𝟙 (Q.obj IS)))).mp
  rw [right_unit_natural, tensorMap_comp_assoc, Category.id_comp, Category.comp_id,
    scalarUnit, map_right_comp, Category.assoc, hm, aw_right_leg, ← leg_comp f B _ _ _ hP,
    ← Q.map_id, tensorComparison_naturality_assoc, ← Q.map_comp_assoc e.iso.hom, ← Q.map_comp_assoc,
    scalar_right f e, ← Category.assoc, tensorComparison_right_unit]

private theorem ext_scalar_three {X Y W : ModuleCat.{u} R} {Z : ModuleCat.{u} S}
    {a b : ((Ext).obj X ⊗ (Ext).obj Y) ⊗ (Ext).obj W ⟶ Z}
    (h : ∀ (s t r : S) (x : X) (y : Y) (z : W),
      letI := f.toAlgebra
      let v := ((s ⊗ₜ[R] x) ⊗ₜ[S] (t ⊗ₜ[R] y)) ⊗ₜ[S] (r ⊗ₜ[R] z)
      a v = b v) : a = b := by
  let := f.toAlgebra
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  change TensorProduct R S X at x
  change TensorProduct R S Y at y
  change TensorProduct R S W at z
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => erw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => erw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, hy, hy']
    | tmul t y =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => erw [TensorProduct.tmul_add, map_add, map_add, hz, hz']
      | tmul r z => exact h s t r x y z

private def triple (X : CochainComplex (ModuleCat.{u} S) ℤ) {i j k : ℤ}
    (x : X.X i) (y : X.X j) (z : X.X k) : ((X ⊗ X) ⊗ X).X (i+j+k) :=
  pureTensor (X ⊗ X) X rfl (pureTensor X X rfl x y) z

private theorem ext_scalar_chain {Y : CochainComplex (ModuleCat.{u} S) ℤ} :
    let X := (E).obj P
    ∀ {a b : (X ⊗ X) ⊗ X ⟶ Y},
    (∀ (i j k : ℤ) (s t r : S) (x : P.X i) (y : P.X j) (z : P.X k),
      let w := triple X (i := i) (j := j) (k := k) (s ⊗ₜ[R,f] x) (t ⊗ₜ[R,f] y) (r ⊗ₜ[R,f] z)
      a.f (i+j+k) w = b.f (i+j+k) w) → a = b := by
  intro X a b h
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor₁₂.hom_ext (F₁₂ := curriedTensor (ModuleCat.{u} S))
    («G» := curriedTensor (ModuleCat.{u} S)) (K₁ := X) (K₂ := X) (K₃ := X) (c₁₂ := upZ) (c₄ := upZ)
  intro i j k h'
  change i+j+k = n at h'
  subst n
  apply ext_scalar_three f (X := P.X i) (Y := P.X j) (W := P.X k)
  exact h i j k

/-- Test an associativity square on a homogeneous tensor before specializing
the four complexes to extensions of scalars. -/
private theorem triple_calc {X Y Z W : CochainComplex (ModuleCat.{u} S) ℤ}
    (e : X ⊗ X ⟶ Y) (l : Y ⊗ X ⟶ Z) (r : X ⊗ Y ⟶ W) (u : Z ⟶ W)
    {i j k : ℤ} (x : X.X i) (y : X.X j) (z : X.X k)
    (h : u.f (i+j+k) (l.f (i+j+k) (pureTensor Y X rfl (e.f (i+j) (pureTensor X X rfl x y)) z)) =
        r.f (i+j+k) (pureTensor X Y (add_assoc i j k).symm x (e.f (j+k) (pureTensor X X rfl y z)))) :
    ((e ⊗ₘ 𝟙 X) ≫ l ≫ u).f (i+j+k) (triple X x y z) =
      ((α_ X X X).hom ≫ (𝟙 X ⊗ₘ e) ≫ r).f (i+j+k) (triple X x y z) := by
  simp only [triple, comp_f, ModuleCat.comp_apply, pure_assoc, pure_map, id_f, ModuleCat.id_apply]
  exact h

private theorem change_pure (e : Change f P N) {i j n : ℤ} (h : i+j = n)
    (s t : S) (x : P.X i) (y : N.X j) :
    e.iso.hom.f n (pureTensor ((E).obj P) ((E).obj N) h (s ⊗ₜ[R,f] x) (t ⊗ₜ[R,f] y)) =
      (s*t) ⊗ₜ[R,f] pureTensor P N h x y :=
  baseChange_pure f e.iso e.standard h s t x y

/-- Scalar extension respects the tensor associator on the resolutions. -/
private theorem scalar_chain_assoc
    (e : Change f P P) (l : Change f (P ⊗ P) P) (r : Change f P (P ⊗ P)) :
    let X := ((E).obj P)
    (e.iso.hom ⊗ₘ 𝟙 X) ≫ l.iso.hom ≫ (E).map (α_ P P P).hom =
      (α_ X X X).hom ≫ (𝟙 X ⊗ₘ e.iso.hom) ≫ r.iso.hom := by
  intro X
  apply ext_scalar_chain f (P := P)
  intro i j k a b c x y z
  apply triple_calc
  erw [change_pure f e rfl a b x y, change_pure f e rfl b c y z,
    change_pure f l, change_pure f r, extend_pure, pure_assoc, mul_assoc]

private theorem aw_assoc_leg (p : P ⟶ A B) :
    (((p ⊗ₘ p) ≫ awMap B) ⊗ₘ p) ≫ awMap B =
      (α_ P P P).hom ≫ (p ⊗ₘ ((p ⊗ₘ p) ≫ awMap B)) ≫ awMap B := by
  have h := congrArg (((p ⊗ₘ p) ⊗ₘ p) ≫ ·) (awMap_assoc B)
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, associator_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id] at h
  exact h

private theorem scalar_three_left (p : P ⟶ A B) (hP : P.KFlat)
    (e : Change f P P)
    (hm : tensorMap (leg f B p hP) (leg f B p hP) ≫ scalarCup f B =
      tensorComparison ((E).obj P) ((E).obj P) ≫ Q.map e.iso.hom ≫
        leg f B ((p ⊗ₘ p) ≫ awMap B) (CochainComplex.KFlat.tensor R P P hP hP)) :
    ∃ l : Change f (P ⊗ P) P,
        tensorMap (tensorMap (leg f B p hP) (leg f B p hP)) (leg f B p hP) ≫
          tensorMap (scalarCup f B) (𝟙 _) ≫ scalarCup f B =
        tensorMap (tensorComparison ((E).obj P) ((E).obj P)) (𝟙 (Q.obj ((E).obj P))) ≫
          tensorComparison ((E).obj P ⊗ (E).obj P) ((E).obj P) ≫
          Q.map (e.iso.hom ⊗ₘ 𝟙 ((E).obj P)) ≫ Q.map l.iso.hom ≫
          leg f B ((((p ⊗ₘ p) ≫ awMap B) ⊗ₘ p) ≫ awMap B)
            (CochainComplex.KFlat.tensor R _ _ (CochainComplex.KFlat.tensor R P P hP hP) hP) := by
  obtain ⟨l, h⟩ := leg_product f B ((p ⊗ₘ p) ≫ awMap B) p
    (CochainComplex.KFlat.tensor R P P hP hP) hP
  refine ⟨l, ?_⟩
  rw [tensorMap_comp_assoc, Category.comp_id, hm, map_left_comp, Category.assoc,
    map_left_comp, Category.assoc, h, ← Q.map_id, tensorComparison_naturality_assoc]

private theorem scalar_three_right (p : P ⟶ A B) (hP : P.KFlat)
    (e : Change f P P)
    (hm : tensorMap (leg f B p hP) (leg f B p hP) ≫ scalarCup f B =
      tensorComparison ((E).obj P) ((E).obj P) ≫ Q.map e.iso.hom ≫
        leg f B ((p ⊗ₘ p) ≫ awMap B) (CochainComplex.KFlat.tensor R P P hP hP)) :
    ∃ r : Change f P (P ⊗ P),
        tensorMap (leg f B p hP) (tensorMap (leg f B p hP) (leg f B p hP)) ≫
          tensorMap (𝟙 _) (scalarCup f B) ≫ scalarCup f B =
        tensorMap (𝟙 (Q.obj ((E).obj P))) (tensorComparison ((E).obj P) ((E).obj P)) ≫
          tensorComparison ((E).obj P) ((E).obj P ⊗ (E).obj P) ≫
          Q.map (𝟙 ((E).obj P) ⊗ₘ e.iso.hom) ≫ Q.map r.iso.hom ≫
          leg f B ((p ⊗ₘ ((p ⊗ₘ p) ≫ awMap B)) ≫ awMap B)
            (CochainComplex.KFlat.tensor R _ _ hP (CochainComplex.KFlat.tensor R P P hP hP)) := by
  obtain ⟨r, h⟩ := leg_product f B p ((p ⊗ₘ p) ≫ awMap B)
    hP (CochainComplex.KFlat.tensor R P P hP hP)
  refine ⟨r, ?_⟩
  rw [tensorMap_comp_assoc, Category.comp_id, hm, map_right_comp, Category.assoc,
    map_right_comp, Category.assoc, h, ← Q.map_id, tensorComparison_naturality_assoc]

/-- The product on the derived extension is associative even if the
comparison to degreewise scalar extension is not an isomorphism. -/
theorem scalarCup_assoc :
    let X := (G).obj (Q.obj (A B))
    tensorMap (scalarCup f B) (𝟙 X) ≫ scalarCup f B =
      (derivedAssociatorIso tS X X X).hom ≫ tensorMap (𝟙 X) (scalarCup f B) ≫ scalarCup f B := by
  obtain ⟨P, p, hP, hp⟩ := resolution (A B)
  have := leg_iso f B p hP
  obtain ⟨e, hm⟩ := leg_product f B p p hP hP
  obtain ⟨l, hL⟩ := scalar_three_left f B p hP e hm
  obtain ⟨r, hR⟩ := scalar_three_right f B p hP e hm
  let a := leg f B p hP
  apply (cancel_epi (tensorMap (tensorMap a a) a)).mp
  dsimp only [a]
  rw [hL, assoc_natural_assoc, hR, aw_assoc_leg,
    ← leg_comp f B _ _ _ (CochainComplex.KFlat.tensor R _ _ hP (CochainComplex.KFlat.tensor R P P hP hP)),
    ← Q.map_comp_assoc l.iso.hom, ← Q.map_comp_assoc, scalar_chain_assoc f e l r,
    Q.map_comp, Q.map_comp, Category.assoc, Category.assoc, tensorComparison_assoc_assoc]

end ScalarLaws

end DerivedScalars
end Scalars

end Masullo.ADII.Hab.PrimePower.CosimplicialCup
