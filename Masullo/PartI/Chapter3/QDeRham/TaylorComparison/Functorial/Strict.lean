module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Universal
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.CategoryTheory.Limits.Connected
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower

/-! Complete, Part I, Chapter 3.

ADII v1, Proposition 10.1.1 (proof), p. 33. A functorial cochain model
for the completion of (10.1.2), using the tower of mapping cones of aᵣ.

The termwise split sequences of complexes from the cones form an exact sequence
of towers. The third tower has transition multipliers 1 − q^(r+1). Its Milnor
limit vanishes modulo each aₙ because the weighted shift becomes nilpotent there.
Thus the strict augmentation is a quotient equivalence. We separately prove that
the target is complete, so the universal property identifies the two models. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits Pretriangulated CochainComplex CountableMilnorTower
open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "C" => CochainComplex (ModuleCat Habiro) ℤ
local notation "Q" => DerivedCategory.Q
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro

section StrictTower

private def weight (n : ℕ) : Habiro := ι (1 - Polynomial.X ^ (n+1))

private def coneStage (n : ℕ) : C ⥤ C where
  obj K := mappingCone (ι (a n) • 𝟙 K)
  map f := mappingCone.map _ _ f f (by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  map_id _ := mappingCone.map_id _
  map_comp _ _ := mappingCone.map_comp _ _ _ _ _ _ _ _ _

private theorem step_square (K : C) (n : ℕ) :
    (ι (a (n+1)) • 𝟙 K) ≫ 𝟙 K = (weight n • 𝟙 K) ≫ (ι (a n) • 𝟙 K) := by
  rw [a_succ, map_mul, Category.comp_id, Linear.comp_smul, Category.comp_id, mul_smul]
  rfl

private def coneStep (n : ℕ) : coneStage (n+1) ⟶ coneStage n where
  app K := mappingCone.map _ _ _ _ (step_square K n)
  naturality K L f := by
    dsimp only [coneStage]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private def coneTower : C ⥤ (ℕᵒᵖ ⥤ C) :=
  (Functor.ofOpSequence coneStep).flip

private theorem coneTower_step (K : C) (n : ℕ) :
    (coneTower.obj K).map (homOfLE (Nat.le_succ n)).op = (coneStep n).app K := by
  change ((Functor.ofOpSequence coneStep).map _).app K = _
  rw [Functor.ofOpSequence_map_homOfLE_succ]

private def coneAugmentation (K : C) :
    (Functor.const ℕᵒᵖ).obj K ⟶ coneTower.obj K :=
  NatTrans.ofOpSequence (fun n => mappingCone.inr (ι (a n) • 𝟙 K)) (fun n => by
    rw [coneTower_step]
    exact (mappingCone.triangleMap _ _ _ _ (step_square K n)).comm₂.symm)

private def weightedTower (K : C) : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ => K) (fun n => weight n • 𝟙 K)

private def coneProjection (K : C) :
    coneTower.obj K ⟶ weightedTower (K⟦(1 : ℤ)⟧) :=
  NatTrans.ofOpSequence (fun n => (mappingCone.triangle (ι (a n) • 𝟙 K)).mor₃) (fun n => by
    rw [coneTower_step]
    unfold weightedTower
    erw [Functor.ofOpSequence_map_homOfLE_succ]
    have he := (mappingCone.triangleMap _ _ _ _ (step_square K n)).comm₃.symm
    change _ ≫ _ = _ ≫ (weight n • 𝟙 K)⟦(1 : ℤ)⟧' at he
    rw [Functor.map_smul, (CategoryTheory.shiftFunctor C (1 : ℤ)).map_id] at he
    exact he)

private def coneSequence (K : C) : ShortComplex (ℕᵒᵖ ⥤ C) :=
  ShortComplex.mk (coneAugmentation K) (coneProjection K) (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (ι (a n.unop) • 𝟙 K)).zero)

private theorem coneSequence_exact (K : C) : (coneSequence K).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro n
  exact HomologicalComplex.shortExact_of_degreewise_shortExact
    (mappingCone.triangleRotateShortComplex (ι (a n.unop) • 𝟙 K))
    (fun i => (mappingCone.triangleRotateShortComplexSplitting _ i).shortExact)

private def constantUnit (K : C) : K ⟶ countableMilnorFunctor.obj ((Functor.const ℕᵒᵖ).obj K) :=
  (TowerAugmentation.ofCone (constCone ℕᵒᵖ K)).augmentationMap

private theorem constantUnit_quasiIso (K : C) : QuasiIso (constantUnit K) := by
  have : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  apply quasiIso_augmentationMap_ofCone
  refine ⟨fun s => s.π.app ⟨0⟩, fun s n => ?_, fun s m hm => ?_⟩
  · have he := s.w (homOfLE (Nat.zero_le n.unop)).op
    change _ ≫ 𝟙 K = _ at he ⊢
    rw [Category.comp_id] at he ⊢
    exact he.symm
  · exact (Category.comp_id m).symm.trans (hm ⟨0⟩)

private theorem constantUnit_naturality {K L : C} (f : K ⟶ L) :
    f ≫ constantUnit L =
      constantUnit K ≫ countableMilnorFunctor.map ((Functor.const ℕᵒᵖ).map f) :=
  TowerAugmentation.augmentationMap_naturality (TowerAugmentation.ofCone (constCone ℕᵒᵖ K))
    (TowerAugmentation.ofCone (constCone ℕᵒᵖ L)) f ((Functor.const ℕᵒᵖ).map f) (fun _ =>
    (Category.comp_id f).trans (Category.id_comp f).symm)

private theorem coneAugmentation_naturality {K L : C} (f : K ⟶ L) :
    (Functor.const ℕᵒᵖ).map f ≫ coneAugmentation L =
      coneAugmentation K ≫ coneTower.map f := by
  apply NatTrans.ext
  funext n
  have e : (ι (a n.unop) • 𝟙 K) ≫ f = f ≫ (ι (a n.unop) • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  exact (mappingCone.triangleMap _ _ _ _ e).comm₂.symm

end StrictTower

/-- Paper: Complete (I.1.6.1.2), p. 42. Strict cochain model of cyclotomic
completion by the Milnor mapping fibre of the tower of cones of aᵣ. -/
def cyclotomicCompletionComplex : C ⥤ C :=
  coneTower ⋙ countableMilnorFunctor

/-- The strict augmentation induced by the inclusions into the mapping cones. -/
def cyclotomicCompletionComplexUnit : 𝟭 C ⟶ cyclotomicCompletionComplex where
  app K := constantUnit K ≫ countableMilnorFunctor.map (coneAugmentation K)
  naturality K L f := by
    dsimp only [Functor.id_map, cyclotomicCompletionComplex, Functor.comp_map]
    erw [← Category.assoc, constantUnit_naturality, Category.assoc, ← Functor.map_comp,
      coneAugmentation_naturality, Functor.map_comp, Category.assoc]
    rfl

section WeightedShift

/-- A block of m consecutive indices contains a multiple of m. -/
private theorem block_factor (n m : ℕ) (hm : 0 < m) :
    ι (1 - Polynomial.X ^ m) ∣ ∏ i ∈ Finset.range m, weight (n + i) := by
  have hmod := Nat.mod_lt n hm
  have he : n + (m - 1 - n % m) + 1 = m * (n / m + 1) := by
    have := Nat.div_add_mod n m
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem (fun i => weight (n+i))
    (Finset.mem_range.mpr (show m - 1 - n % m < m by omega)))
  unfold weight
  rw [he, pow_mul]
  exact map_dvd _ (one_sub_dvd_one_sub_pow _ _)

/-- Assign disjoint successive blocks to the factors of aᵣ. Their total
length works uniformly at every starting index. -/
private theorem block_dvd (r : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, ι (a r) ∣ ∏ i ∈ Finset.range c, weight (n + i) := by
  induction r with
  | zero =>
    refine ⟨0, fun n => ?_⟩
    rw [a, Finset.range_zero, Finset.prod_empty, Finset.prod_empty, map_one]
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (r+1), fun n => ?_⟩
    rw [a_succ, map_mul, Finset.prod_range_add]
    exact mul_dvd_mul (hc n) (by
      simp only [← Nat.add_assoc]
      exact block_factor (n+c) (r+1) (Nat.succ_pos _))

private def weightedShift (X : D) : End (∏ᶜ fun _ : ℕ => X) :=
  End.of (Pi.lift fun n => weight n • Pi.π (fun _ : ℕ => X) (n+1))

private theorem shift_power (X : D) (k n : ℕ) :
    (weightedShift X ^ k).asHom ≫ Pi.π (fun _ : ℕ => X) n =
      (∏ i ∈ Finset.range k, weight (n+i)) • Pi.π (fun _ : ℕ => X) (n+k) := by
  induction k with
  | zero => rw [pow_zero, End.one_asHom, Category.id_comp, Finset.range_zero, Finset.prod_empty,
      one_smul, Nat.add_zero]
  | succ k ih =>
    rw [pow_succ, End.mul_asHom, Category.assoc, ih, Linear.comp_smul, Finset.prod_range_succ,
      mul_smul, ← Nat.add_assoc]
    exact congrArg (_ • ·) (Pi.lift_comp_π (fun j => weight j • Pi.π (fun _ : ℕ => X) (j+1))
      (n+k))

private theorem shift_power_factor (X : D) (r : ℕ) :
    ∃ (c : ℕ) (f : (∏ᶜ fun _ : ℕ => X) ⟶ ∏ᶜ fun _ : ℕ => X),
      (weightedShift X ^ c).asHom = (ι (a r) • 𝟙 _) ≫ f := by
  obtain ⟨c, hc⟩ := block_dvd r
  choose b hb using hc
  refine ⟨c, Pi.lift (fun n => b n • Pi.π (fun _ : ℕ => X) (n+c)), ?_⟩
  apply Pi.hom_ext
  intro n
  rw [shift_power, hb, mul_smul, Linear.smul_comp, Category.id_comp, Linear.smul_comp,
    Pi.lift_comp_π]

private theorem difference_invertible (X : D) (r : ℕ) (G : D ⥤ D) [G.Additive]
    (hz : G.map (ι (a r) • 𝟙 (∏ᶜ fun _ : ℕ => X)) = 0) :
    IsIso (G.map (𝟙 _ - (weightedShift X).asHom)) := by
  have hn : IsNilpotent (G.mapEnd _ (weightedShift X)) := by
    obtain ⟨c, f, hf⟩ := shift_power_factor X r
    refine ⟨c, ?_⟩
    rw [← map_pow]
    apply End.ext
    change G.map (weightedShift X ^ c).asHom = 0
    rw [hf, G.map_comp, hz, zero_comp]
  rw [G.map_sub, G.map_id]
  exact (isUnit_iff_isIso _).mp hn.isUnit_one_sub

end WeightedShift

section StrictComparison

private theorem weighted_difference (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    (Pi.lift fun n : ℕ =>
      Pi.π (fun k : ℕ => (Q).obj ((weightedTower K).obj ⟨k⟩)) n -
        Pi.π (fun k : ℕ => (Q).obj ((weightedTower K).obj ⟨k⟩)) (n+1) ≫
        (Q).map ((weightedTower K).map (homOfLE (Nat.le_succ n)).op)) =
      𝟙 _ - (weightedShift ((Q).obj K)).asHom := by
  apply Pi.hom_ext
  intro n
  erw [Pi.lift_comp_π, Preadditive.sub_comp, Category.id_comp]
  unfold weightedTower weightedShift
  erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.map_smul, (Q).map_id, Linear.comp_smul,
    Category.comp_id, Pi.lift_comp_π]
  rfl

private theorem weighted_zero (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) (r : ℕ)
    (G : D ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ X, G.map (ι (a r) • 𝟙 X) = 0) :
    IsZero (G.obj ((Q).obj (countableMilnorFunctor.obj (weightedTower K)))) := by
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 (weightedTower K)
  apply (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hd)).mpr
  change IsIso (G.map (Pi.lift fun n : ℕ =>
    Pi.π (fun k : ℕ => (Q).obj ((weightedTower K).obj ⟨k⟩)) n -
      Pi.π (fun k : ℕ => (Q).obj ((weightedTower K).obj ⟨k⟩)) (n+1) ≫
      (Q).map ((weightedTower K).map (homOfLE (Nat.le_succ n)).op)))
  rw [weighted_difference]
  exact difference_invertible _ _ _ (hz _)

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. The strict augmentation
preserves reduction modulo every aᵣ, even on unbounded complexes. -/
theorem cyclotomicCompletionComplexUnit_reduction
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) (r : ℕ) :
    IsIso ((derivedReduction (ι (a r))).map ((Q).map (cyclotomicCompletionComplexUnit.app K))) := by
  let T := canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {ι (a r)}))
  let G := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  have hd := DerivedCategory.triangleOfSES_distinguished
    (countableMilnorFunctor_map_shortExact _ (coneSequence_exact K))
  have hi : IsIso (G.map ((Q).map (countableMilnorFunctor.map (coneAugmentation K)))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hd)).mp
      (weighted_zero (K⟦(1 : ℤ)⟧) r G (derivedReduction_map_scalar _))
  have := constantUnit_quasiIso K
  change IsIso (G.map ((Q).map (constantUnit K ≫ countableMilnorFunctor.map (coneAugmentation K))))
  rw [(Q).map_comp, G.map_comp]
  infer_instance

private theorem cone_complete {X Y : D} {n : ℕ} {v : X ⟶ Y} {w : Y ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (ι (a n) • 𝟙 X) v w ∈ distTriang D) : IsCyclotomicallyComplete Y := by
  intro W hw f
  have := hw n
  have hv : (ι (a n) • 𝟙 X) ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have h₃ : w ≫ (ι (a n) • 𝟙 X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  rw [Linear.smul_comp, Category.id_comp] at hv
  rw [Functor.map_smul, (CategoryTheory.shiftFunctor D (1 : ℤ)).map_id,
    Linear.comp_smul, Category.comp_id] at h₃
  have hfw : f ≫ w = 0 := by
    rw [← cancel_epi (ι (a n) • 𝟙 W), comp_zero, Linear.smul_comp, Category.id_comp,
      ← Linear.comp_smul, h₃, comp_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hd f hfw
  rw [hg, Triangle.mk_mor₂, ← cancel_epi (ι (a n) • 𝟙 W), comp_zero,
    Linear.smul_comp, Category.id_comp, ← Linear.comp_smul, hv, comp_zero]

/-- The strict Milnor model is cyclotomically complete after localization. -/
theorem cyclotomicCompletionComplex_complete (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsCyclotomicallyComplete ((Q).obj (cyclotomicCompletionComplex.obj K)) := by
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 (coneTower.obj K)
  refine IsCyclotomicallyComplete.of_derivedLimit (B := coneTower.obj K ⋙ Q)
    ⟨_, _, hd⟩ (fun n => ?_)
  have h := DerivedCategory.mappingCone_triangle_distinguished (ι (a n) • 𝟙 K)
  have he : ι (a n) • 𝟙 ((Q).obj K) = (Q).map (ι (a n) • 𝟙 K) := by
    rw [Functor.map_smul, (Q).map_id]
  apply cone_complete (X := (Q).obj K) (n := n)
    (v := ((Q).mapTriangle.obj (mappingCone.triangle (ι (a n) • 𝟙 K))).mor₂)
    (w := ((Q).mapTriangle.obj (mappingCone.triangle (ι (a n) • 𝟙 K))).mor₃)
  rw [he]
  exact h

end StrictComparison

section Bound

private theorem towerProduct_lower_bound (F : ℕᵒᵖ ⥤ C) (b : ℤ)
    (hF : ∀ n : ℕ, (F.obj ⟨n⟩).IsStrictlyGE b) :
    (towerProductObj F).IsStrictlyGE b := by
  rw [isStrictlyGE_iff]
  intro i hi
  have hz (n : ℕ) : Subsingleton ((F.obj ⟨n⟩).X i) :=
    ModuleCat.isZero_iff_subsingleton.mp ((F.obj ⟨n⟩).isZero_of_isStrictlyGE b i hi)
  let e : (towerProductObj F).X i ≅ ModuleCat.of Habiro (∀ n : ℕ, (F.obj ⟨n⟩).X i) :=
    PreservesProduct.iso (HomologicalComplex.eval _ _ i) (fun n : ℕ => F.obj ⟨n⟩) ≪≫
      ModuleCat.piIsoPi _
  exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstanceAs (Subsingleton (∀ n : ℕ, (F.obj ⟨n⟩).X i)))) e

/-- Completion by the cone tower lowers a strict lower bound by at most one.
In particular a single shift suffices to represent a completed nonnegative
complex in the nonnegative cochain category of §7.3. -/
theorem cyclotomicCompletionComplex_isStrictlyGE (K : C) (b : ℤ) [K.IsStrictlyGE b] :
    (cyclotomicCompletionComplex.obj K).IsStrictlyGE (b - 1) := by
  have ht : (towerProductObj (coneTower.obj K)).IsStrictlyGE (b - 1) :=
    towerProduct_lower_bound _ _ (fun n =>
      isStrictlyGE_mappingCone (ι (a n) • 𝟙 K) b b (b - 1))
  let f := oneMinusShift (coneTower.obj K)
  have hc := isStrictlyGE_mappingCone f (b - 1) (b - 1) (b - 2)
  exact (mappingCone f).isStrictlyGE_shift (b - 2) (-1) (b - 1) (by omega)

end Bound
section Regularity

/-- Regularity transfers backwards along an isomorphism of modules. -/
private theorem p28c3u_regular_of_iso {M N : ModuleCat.{0} Habiro} (e : M ≅ N) (r : Habiro)
    (hN : IsSMulRegular N r) : IsSMulRegular M r :=
  IsSMulRegular.of_injective e.toLinearEquiv e.toLinearEquiv.injective hN

/-- A biproduct of `r`-regular modules is `r`-regular. -/
private theorem p28c3u_biprod_regular {M N : ModuleCat.{0} Habiro} (r : Habiro)
    (hM : IsSMulRegular M r) (hN : IsSMulRegular N r) : IsSMulRegular ((biprod M N : ModuleCat.{0} Habiro) : Type) r := by
  refine p28c3u_regular_of_iso (ModuleCat.biprodIsoProd M N) r ?_
  intro x y hxy
  have h1 : r • x.1 = r • y.1 := congrArg Prod.fst hxy
  have h2 : r • x.2 = r • y.2 := congrArg Prod.snd hxy
  exact Prod.ext (hM h1) (hN h2)

/-- The degree-`i` term of a countable product of complexes with `r`-regular degree-`i` terms is
`r`-regular. -/
private theorem p28c3u_product_regular (F : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ) (r : Habiro) (i : ℤ)
    (hF : ∀ n : ℕ, IsSMulRegular ((F.obj ⟨n⟩).X i) r) :
    IsSMulRegular ((towerProductObj.{0, 0} F).X i) r := by
  refine p28c3u_regular_of_iso
    (PreservesProduct.iso (HomologicalComplex.eval _ _ i) (fun n : ℕ ↦ F.obj ⟨n⟩) ≪≫
      ModuleCat.piIsoPi _) r ?_
  exact IsSMulRegular.pi hF

/-- The terms of a mapping cone of an endomorphism of `K` are `r`-regular when those of `K` are. -/
private theorem p28c3u_cone_regular (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) (r : Habiro) (hK : ∀ n : ℤ, IsSMulRegular (K.X n) r)
    (m : ℕ) (n : ℤ) : IsSMulRegular ((mappingCone (ι (a m) • 𝟙 K)).X n) r :=
  p28c3u_regular_of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod (ι (a m) • 𝟙 K) n (n + 1)
    rfl) r (p28c3u_biprod_regular r (hK (n + 1)) (hK n))

/-- Paper: Complete (I.1.6.1.2), p. 42. If every term of `K` is `r`-regular, so is every term of
the strict Milnor model `cyclotomicCompletionComplex K`: the terms of the cones are biproducts of
terms of `K`, the Milnor fibre is a cocone on a countable product, and products and biproducts
preserve regularity. -/
theorem cyclotomicCompletionComplex_regular (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (r : Habiro) (hK : ∀ n : ℤ, IsSMulRegular (K.X n) r) (n : ℤ) :
    IsSMulRegular ((cyclotomicCompletionComplex.obj K).X n) r := by
  have hc : ∀ (m : ℕ) (j : ℤ), IsSMulRegular (((coneTower.obj K).obj ⟨m⟩).X j) r :=
    fun m j => p28c3u_cone_regular K r hK m j
  refine p28c3u_regular_of_iso (milnorDegreeIso (coneTower.obj K) n) r
    (p28c3u_biprod_regular r (p28c3u_product_regular _ r n (fun m => hc m n))
      (p28c3u_product_regular _ r (n + -1) (fun m => hc m (n + -1))))

end Regularity

end Masullo.ADII.Hab
