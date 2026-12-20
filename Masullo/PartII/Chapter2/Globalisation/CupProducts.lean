module

public import Masullo.PartII.Chapter2.Globalisation.Products
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Cochains
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Cup products of cochains of cosimplicial algebras (§II.2.3.2, pp. 166–167)

Complete, Part II, §II.2.3.2 'Reduction by the ideal of the base', pp. 166–167. The front-face times
back-face product on the cochains of a cosimplicial commutative algebra, on the alternating cochain
complex (`alternatingProduct`) and on the normalized cochains used for `C_{H_A,V}(R)`
(`normalizedProduct`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Masullo.ADIV.PrimeComparison
open scoped Simplicial

universe u w

/-- The underlying module of a commutative algebra. -/
@[expose] def algebraModule (S : Type u) [CommRing S] : CommAlgCat.{w} S ⥤ ModuleCat.{w} S :=
  forget₂ (CommAlgCat.{w} S) (AlgCat.{w} S) ⋙ forget₂ (AlgCat.{w} S) (ModuleCat.{w} S)

/-- Limits of commutative algebras are computed on the underlying modules. -/
instance instPreservesLimitsAlgebraModule (S : Type u) [CommRing S] :
    PreservesLimits (algebraModule.{u, u} S) := by
  have h : PreservesLimits (algebraModule.{u, u} S ⋙ forget (ModuleCat.{u} S)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of S)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat.{u}))
  exact preservesLimits_of_reflects_of_preserves _ (forget (ModuleCat.{u} S))

section Cup

variable {S : Type u} [CommRing S] (E : CosimplicialObject (CommAlgCat.{w} S))

/-- The front `i`-face times the back `j`-face, as a bilinear map `Eⁱ × Eʲ → Eⁿ`, `i + j = n`. -/
@[expose] def frontBack {i j n : ℕ} (h : i + j = n) :
    E.obj ⦋i⦌ →ₗ[S] E.obj ⦋j⦌ →ₗ[S] E.obj ⦋n⦌ :=
  (LinearMap.mul S (E.obj ⦋n⦌)).compl₁₂
    (E.map (SimplexCategory.subinterval 0 i (by omega : 0 + i ≤ n))).hom.toLinearMap
    (E.map (SimplexCategory.subinterval i j h.le)).hom.toLinearMap

/-- Characterizing lemma for `frontBack`. -/
theorem frontBack_apply {i j n : ℕ} (h : i + j = n) (x : E.obj ⦋i⦌) (y : E.obj ⦋j⦌) :
    frontBack E h x y = (E.map (SimplexCategory.subinterval 0 i (by omega : 0 + i ≤ n))).hom x *
      (E.map (SimplexCategory.subinterval i j h.le)).hom y := by rfl

/-- `frontBack` is additive in the first variable. -/
theorem frontBack_add_left {i j n : ℕ} (h : i + j = n) (x x' : E.obj ⦋i⦌) (y : E.obj ⦋j⦌) :
    frontBack E h (x + x') y = frontBack E h x y + frontBack E h x' y :=
  LinearMap.map_add₂ _ _ _ _

/-- `frontBack` is linear in the first variable. -/
theorem frontBack_smul_left {i j n : ℕ} (h : i + j = n) (s : S) (x : E.obj ⦋i⦌)
    (y : E.obj ⦋j⦌) : frontBack E h (s • x) y = s • frontBack E h x y :=
  LinearMap.map_smul₂ _ _ _ _

/-- `frontBack` is additive in the second variable. -/
theorem frontBack_add_right {i j n : ℕ} (h : i + j = n) (x : E.obj ⦋i⦌) (y y' : E.obj ⦋j⦌) :
    frontBack E h x (y + y') = frontBack E h x y + frontBack E h x y' :=
  map_add _ _ _

/-- `frontBack` is linear in the second variable. -/
theorem frontBack_smul_right {i j n : ℕ} (h : i + j = n) (s : S) (x : E.obj ⦋i⦌)
    (y : E.obj ⦋j⦌) : frontBack E h x (s • y) = s • frontBack E h x y :=
  map_smul _ _ _

/-- The cosimplicial module of a cosimplicial algebra. -/
@[expose] def cosimplicialModule : CosimplicialObject (CommAlgCat.{w} S) ⥤
    CosimplicialObject (ModuleCat.{w} S) :=
  (CosimplicialObject.whiskering _ _).obj (algebraModule S)

/-- The alternating cochains of a cosimplicial algebra. -/
@[expose] def algebraCochains :
    CosimplicialObject (CommAlgCat.{w} S) ⥤ CochainComplex (ModuleCat.{w} S) ℕ :=
  cosimplicialModule ⋙ alternatingCofaceMapComplex _

/-- The Leibniz rule for `frontBack` and the alternating sum of the cofaces; in the universe of the
base ring it is `HodgeTateCup.aw_leibniz`. -/
theorem frontBack_leibniz {i j n : ℕ} (h : i + j = n) (x : E.obj ⦋i⦌) (y : E.obj ⦋j⦌) :
    ((algebraCochains.obj E).d n (n + 1)).hom (frontBack E h x y) =
      frontBack E (show i + 1 + j = n + 1 by omega)
          (((algebraCochains.obj E).d i (i + 1)).hom x) y +
        (-1 : ℤ) ^ i • frontBack E (show i + (j + 1) = n + 1 by omega) x
          (((algebraCochains.obj E).d j (j + 1)).hom y) := by
  -- The Alexander–Whitney identity uses only the ring structure, so view the
  -- terms as algebras over the integers in their own universe.
  let (A : CommAlgCat.{w} S) : Algebra (ULift.{w} ℤ) A := ULift.algebra' ℤ A
  let F : CommAlgCat.{w} S ⥤ CommAlgCat.{w} (ULift.{w} ℤ) :=
    { obj := fun A => CommAlgCat.of _ A
      map := fun f => CommAlgCat.ofHom
        { f.hom.toRingHom with
          commutes' := fun r => map_intCast f.hom r.down }
      map_id := fun A => by rfl
      map_comp := fun f g => by rfl }
  let X := cosimplicialModule.obj E
  have hd (a : ℕ) (z : E.obj ⦋a⦌) :
      ((algebraCochains.obj E).d a (a + 1)).hom z = diagonalDifferential (E ⋙ F) a z := by
    have hv (v : X.obj ⦋a⦌) : (AlternatingCofaceMapComplex.objD X a).hom v =
        ∑ k : Fin (a + 2), (-1 : ℤ) ^ k.val • X.δ k v := by
      simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
        LinearMap.sum_apply, LinearMap.smul_apply]
    change (((alternatingCofaceMapComplex _).obj X).d a (a + 1)).hom z = _
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d]
    exact (hv z).trans (diagonalDifferential_apply (E ⋙ F) a z).symm
  rw [hd, hd, hd]
  exact HodgeTateCup.aw_leibniz (E ⋙ F) h x y

/-- The cup product on the alternating cochains of a cosimplicial algebra. -/
@[expose] def alternatingProduct : CochainProduct (algebraCochains.obj E) where
  mul h := frontBack E h
  leibniz := frontBack_leibniz E

end Cup

section Degeneracies

open SimplexCategory Masullo.ADIII

private theorem subinterval_val {a b n : ℕ} (h : a + b ≤ n) (v : Fin (b + 1)) :
    ((subinterval a b h).toOrderHom v).val = v.val + a := by rfl

private theorem sigma_val {n : ℕ} (k : Fin (n + 1)) (v : Fin (n + 2)) :
    ((σ k).toOrderHom v).val = if k.val < v.val then v.val - 1 else v.val := by
  change (k.predAbove v).val = _
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred,
    Fin.coe_castPred, dite_eq_ite]

/-- A codegeneracy within a subinterval kills the image of a normalized cochain. -/
private theorem normalizedInterval_eq_zero {S : Type u} [CommRing S]
    (G : CosimplicialObject (CommAlgCat.{u} S)) {a b n : ℕ} (h : a + b ≤ n + 1)
    (z : cosimplicialNormSubmodule (cosimplicialModule.obj G) b) (k : Fin (n + 1))
    (hk : a ≤ k.val ∧ k.val < a + b) :
    (G.map (σ k)).hom ((G.map (subinterval a b h)).hom z.val) = 0 := by
  cases b with
  | zero => omega
  | succ b =>
    let l : Fin (b + 1) := ⟨k.val - a, by omega⟩
    have he : subinterval a (b + 1) h ≫ σ k =
        σ l ≫ subinterval a b (by omega : a + b ≤ n) := by
      ext v : 3
      apply Fin.ext
      change Fin (b + 2) at v
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, sigma_val,
        subinterval_val, l]
      split_ifs <;> omega
    have hz : (G.map (σ l)).hom z.val = 0 :=
      (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ
        (cosimplicialModule.obj G) b z.val).mp z.property l
    calc
      _ = (G.map (subinterval a (b + 1) h ≫ σ k)).hom z.val := by
        rw [G.map_comp]
        rfl
      _ = (G.map (subinterval a b (by omega : a + b ≤ n))).hom
          ((G.map (σ l)).hom z.val) := by
        rw [he, G.map_comp]
        rfl
      _ = 0 := by rw [hz, map_zero]

end Degeneracies

section Normalized

open Masullo.ADIII

variable {S : Type u} [CommRing S] {D : Type*} [Category* D]

/-- The differential of normalized cochains is the alternating sum of the cofaces. -/
theorem normalizedCochains_d (F : D ⥤ CosimplicialObject (ModuleCat.{u} S)) (c : D) (a : ℕ)
    (x : cosimplicialNormSubmodule (F.obj c) a) :
    (show cosimplicialNormSubmodule (F.obj c) (a + 1) from
      (((normalizedCochains F).asFunctor.obj c).d a (a + 1)).hom x).val =
        cosimplicialCofaceSum (F.obj c) a x.val := by
  change ((((normalizedCochains F).d a (a + 1)).app c).hom x).val = _
  unfold normalizedCochains Foundations.ChartSite.normalizedCochains
  dsimp only [CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

variable (E : D ⥤ CosimplicialObject (CommAlgCat.{u} S)) (c : D)

/-- The cup product of normalized cochains is normalized. -/
theorem frontBack_mem {i j n : ℕ} (h : i + j = n)
    (x : cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) i)
    (y : cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) j) :
    frontBack (E.obj c) h x.val y.val ∈
      cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) n := by
  let G := E.obj c
  cases n with
  | zero =>
    exact Submodule.mem_top (R := S) (M := (cosimplicialModule.obj G).obj ⦋0⦌)
  | succ n =>
    apply (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ
      (cosimplicialModule.obj G) n _).mpr
    intro k
    refine (congrArg (G.map (SimplexCategory.σ k)).hom
      (frontBack_apply G h x.val y.val)).trans ?_
    refine (map_mul (G.map (SimplexCategory.σ k)).hom _ _).trans ?_
    by_cases hk : k.val < i
    · exact mul_eq_zero_of_left
        (normalizedInterval_eq_zero G (a := 0) (by omega) x k ⟨by omega, by omega⟩) _
    · exact mul_eq_zero_of_right _
        (normalizedInterval_eq_zero G (a := i) h.le y k ⟨by omega, by omega⟩)

/-- The product of two normalized cochains, as a bilinear map of the normalized terms. -/
@[expose] def normalizedFrontBack {i j n : ℕ} (h : i + j = n) :
    cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) i →ₗ[S]
      cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) j →ₗ[S]
        cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) n :=
  LinearMap.mk₂ S (fun x y => ⟨frontBack (E.obj c) h x.val y.val, frontBack_mem E c h x y⟩)
    (fun x x' y => by
      have e := frontBack_add_left (E.obj c) h x.val x'.val y.val
      exact Subtype.ext e)
    (fun s x y => by
      have e := frontBack_smul_left (E.obj c) h s x.val y.val
      exact Subtype.ext e)
    (fun x y y' => by
      have e := frontBack_add_right (E.obj c) h x.val y.val y'.val
      exact Subtype.ext e)
    (fun s x y => by
      have e := frontBack_smul_right (E.obj c) h s x.val y.val
      exact Subtype.ext e)

/-- The alternating sum of the cofaces in the two notations of `UncompletedSite.Cohomology` and of
`HodgeTateCup`. -/
private theorem ii23Fix_cofaceSum (F : CosimplicialObject (CommAlgCat.{u} S)) (n : ℕ)
    (x : F.obj ⦋n⦌) :
    cosimplicialCofaceSum (cosimplicialModule.obj F) n x = diagonalDifferential F n x := by
  exact (LinearMap.sum_apply _ _ _).trans (diagonalDifferential_apply F n x).symm

/-- The Leibniz rule for normalized cochains. -/
theorem normalizedFrontBack_leibniz {i j n : ℕ} (h : i + j = n)
    (x : cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) i)
    (y : cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) j) :
    (((normalizedCochains (E ⋙ cosimplicialModule)).asFunctor.obj c).d n (n + 1)).hom
        (normalizedFrontBack E c h x y) =
      normalizedFrontBack E c (show i + 1 + j = n + 1 by omega)
          ((((normalizedCochains (E ⋙ cosimplicialModule)).asFunctor.obj c).d i (i + 1)).hom x) y +
        (-1 : ℤ) ^ i • normalizedFrontBack E c (show i + (j + 1) = n + 1 by omega) x
          ((((normalizedCochains (E ⋙ cosimplicialModule)).asFunctor.obj c).d j (j + 1)).hom
            y) := by
  refine Subtype.ext ((normalizedCochains_d _ c n _).trans ?_)
  have hx := normalizedCochains_d (E ⋙ cosimplicialModule) c i x
  have hy := normalizedCochains_d (E ⋙ cosimplicialModule) c j y
  have h₁ := HodgeTateCup.aw_leibniz (E.obj c) h x.val y.val
  refine (ii23Fix_cofaceSum (E.obj c) n _).trans (h₁.trans ?_)
  exact congrArg₂ (· + ·)
    (congrArg (fun t => HodgeTateCup.aw (E.obj c) (show i + 1 + j = n + 1 by omega) t y.val)
      (hx.trans (ii23Fix_cofaceSum (E.obj c) i x.val)).symm)
    (congrArg (fun t => (-1 : ℤ) ^ i •
      HodgeTateCup.aw (E.obj c) (show i + (j + 1) = n + 1 by omega) x.val t)
      (hy.trans (ii23Fix_cofaceSum (E.obj c) j y.val)).symm)

/-- The cup product on the normalized cochains `Tot(E_c)` of a diagram of cosimplicial algebras. -/
@[expose] def normalizedProduct :
    CochainProduct ((normalizedCochains (E ⋙ cosimplicialModule)).asFunctor.obj c) where
  mul h := normalizedFrontBack E c h
  leibniz := normalizedFrontBack_leibniz E c

/-- Characterizing lemma for `normalizedProduct`: it is the restriction of `frontBack`. -/
theorem normalizedProduct_val {i j n : ℕ} (h : i + j = n)
    (x : cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) i)
    (y : cosimplicialNormSubmodule (cosimplicialModule.obj (E.obj c)) j) :
    (normalizedFrontBack E c h x y).val = frontBack (E.obj c) h x.val y.val := by rfl

end Normalized

end Masullo.PartII.Chapter2
