module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesOperad
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShuffle
public import Masullo.Foundations.ChartSite.Cohomology
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Cochains
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Normalized cochains and the Alexander–Whitney operation

Complete, Theorem I.2.1.2.1, pp. 55–56, Theorem I.2.3.5.1, p. 68,
and Proposition I.3.4.3.1, p. 98. We use negative cohomological degrees
for chains of operations and positive degrees for cosimplicial cochains.
The two intervals defining the cup product overlap in one vertex.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory HomologicalComplex SimplexCategory
open Masullo.Foundations.ChartSite Masullo.ADIV.PrimeComparison
open scoped Simplicial

variable {R : Type} [CommRing R]

section Reindex

local notation "down" => ComplexShape.embeddingDownNat

/-- Put chains in nonpositive cohomological degrees, extending by zero. -/
@[expose] def reindex (R : Type) [CommRing R] :
    ChainComplex (ModuleCat.{0} R) ℕ ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  (down).extendFunctor _

variable (C : ChainComplex (ModuleCat.{0} R) ℕ)

/-- The summand in degree `-n` is the original degree `n`. -/
@[expose] def atNeg (n : ℕ) : ((reindex R).obj C).X (-(n : ℤ)) ≅ C.X n :=
  C.extendXIso down (ComplexShape.embeddingDownNat_f n)

theorem atNeg_d (n : ℕ) :
    (atNeg C (n+1)).inv ≫ ((reindex R).obj C).d (-(↑(n+1 : ℕ) : ℤ)) (-↑n) ≫
      (atNeg C n).hom = C.d (n+1) n := by
  change _ ≫ (C.extend down).d _ _ ≫ _ = _
  rw [extend_d_eq _ down (ComplexShape.embeddingDownNat_f (n+1))
    (ComplexShape.embeddingDownNat_f n), atNeg, atNeg, Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem atNeg_natural {D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) (n : ℕ) :
    ((reindex R).map f).f (-↑n) ≫ (atNeg D n).hom = (atNeg C n).hom ≫ f.f n := by
  change (extendMap f down).f _ ≫ _ = _
  rw [extendMap_f f down (ComplexShape.embeddingDownNat_f n), atNeg, atNeg,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Cohomology in degree `-n` is homology in degree `n`. -/
def homologyAtNeg (n : ℕ) : ((reindex R).obj C).homology (-↑n) ≅ C.homology n :=
  C.extendHomologyIso down (ComplexShape.embeddingDownNat_f n)

/-- Grading convention for the arity complexes of Barratt–Eccles. -/
@[expose] def operations (R : Type) [CommRing R] (r : ℕ) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  (reindex R).obj (BarrattEccles.BE R r)

/-- The same reindexing on the normalized direct-sum total of simplicial
nonnegative chain complexes. -/
@[expose] def chainTotal (R : Type) [CommRing R] :
    SimplicialObject (ChainComplex (ModuleCat.{0} R) ℕ) ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  SimplicialShuffle.totalNormalization (ModuleCat.{0} R) ⋙ reindex R

end Reindex

local notation "up" => ComplexShape.embeddingUpNat

variable (A : CosimplicialObject (CommAlgCat.{0} R))

/-- The underlying cosimplicial module. -/
@[expose] def modules : CosimplicialObject (ModuleCat.{0} R) :=
  A ⋙ forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)

/-- Normalization by the kernels of all codegeneracies. -/
@[expose] def normalized (n : ℕ) : Submodule R (A.obj ⦋n⦌) :=
  cosimplicialNormSubmodule (modules A) n

/-- Restricted alternating sum of cofaces. -/
@[expose] def differential (n : ℕ) : normalized A n →ₗ[R] normalized A (n+1) :=
  (cosimplicialCofaceSum (modules A) n).restrict (cofaceSum_mem (modules A) n)

section

private theorem sum_apply (M : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) (x : M.obj ⦋n⦌) :
    cosimplicialCofaceSum M n x = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (M.map (δ i)).hom x := by
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply]

end

theorem differential_val (n : ℕ) (x : normalized A n) :
    (differential A n x).val = diagonalDifferential A n x.val := by
  change cosimplicialCofaceSum (modules A) n x.val = _
  exact (sum_apply (modules A) n x.val).trans (diagonalDifferential_apply A n x.val).symm

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The cochain complex before extension. -/
@[expose] def normComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (normalized A n))
    (fun n ↦ ModuleCat.ofHom (differential A n))
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Subtype.ext (cofaceSum_cofaceSum (modules A) n x.val)))

theorem normComplex_d (n : ℕ) : (normComplex A).d n (n+1) =
    ModuleCat.ofHom (differential A n) :=
  CochainComplex.of_d (fun i ↦ ModuleCat.of R (normalized A i))
    (fun i ↦ ModuleCat.ofHom (differential A i)) n

variable {A} {B : CosimplicialObject (CommAlgCat.{0} R)}

/-- Restrict the component in degree `n`. -/
@[expose] def normMap (f : A ⟶ B) (n : ℕ) : normalized A n →ₗ[R] normalized B n :=
  let g : modules A ⟶ modules B := Functor.whiskerRight f
    (forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R))
  (g.app ⦋n⦌).hom.restrict (normMap_mem g n)

theorem normMap_val (f : A ⟶ B) (n : ℕ) (x : normalized A n) :
    (normMap f n x).val = (f.app ⦋n⦌).hom x.val := rfl

/-- Normalized cochains with strict maps. -/
@[expose] def normalization (R : Type) [CommRing R] :
    CosimplicialObject (CommAlgCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
  obj := normComplex
  map f := CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (normMap f n)) (fun n ↦ by
    rw [normComplex_d, normComplex_d]
    let g := Functor.whiskerRight f
      (forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R))
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Subtype.ext (normMap_cofaceSum g n x.val)))
  map_id _ := by ext n; rfl
  map_comp _ _ := by ext n; rfl

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. Normalized totalization
in the cohomological indexing used by the comparison. -/
@[expose] def totalization (R : Type) [CommRing R] :
    CosimplicialObject (CommAlgCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  normalization R ⋙ (up).extendFunctor _

variable (A)

/-- Identify a normalized cochain with its copy inside the total complex. -/
@[expose] def cochain (n : ℕ) :
    normalized A n ≃ₗ[R] ((totalization R).obj A).X n :=
  ((normComplex A).extendXIso up (ComplexShape.embeddingUpNat_f n)).symm.toLinearEquiv

theorem cochain_d (n : ℕ) (x : normalized A n) :
    ((totalization R).obj A).d n (↑(n+1 : ℕ) : ℤ) (cochain A n x) =
      cochain A (n+1) (differential A n x) := by
  let K := normComplex A
  change (K.extend up).d _ _ ((K.extendXIso up (ComplexShape.embeddingUpNat_f n)).inv x) = _
  erw [← ModuleCat.comp_apply, extend_d_eq _ up (ComplexShape.embeddingUpNat_f n)
    (ComplexShape.embeddingUpNat_f (n+1)), Iso.inv_hom_id_assoc, ModuleCat.comp_apply, normComplex_d]
  rfl

theorem cochain_natural (f : A ⟶ B) (n : ℕ) (x : normalized A n) :
    ((totalization R).map f).f n (cochain A n x) = cochain B n (normMap f n x) := by
  let K := normComplex A
  change (extendMap ((normalization R).map f) up).f _
    ((K.extendXIso up (ComplexShape.embeddingUpNat_f n)).inv x) = _
  erw [← ModuleCat.comp_apply, extendMap_f _ up (ComplexShape.embeddingUpNat_f n),
    Iso.inv_hom_id_assoc]
  rfl

open HodgeTateCup

section Intervals

variable {i j n : ℕ}

/-- On a simplex, the summand of the Alexander–Whitney diagonal at a cut. -/
@[expose] def cut {a : SimplexCategory} (h : i + j = n) (s : ⦋n⦌ ⟶ a) :
    (⦋i⦌ ⟶ a) × (⦋j⦌ ⟶ a) :=
  (subinterval 0 i (by omega : 0+i ≤ n) ≫ s, subinterval i j h.le ≫ s)

theorem cut_natural {a b : SimplexCategory} (h : i + j = n) (s : ⦋n⦌ ⟶ a) (f : a ⟶ b) :
    cut h (s ≫ f) = ((cut h s).1 ≫ f, (cut h s).2 ≫ f) := by
  simp only [cut, Category.assoc]

/-- Restricting an interval twice adds the offsets. -/
theorem interval_comp {a b c d e f : ℕ} (h : a + b ≤ c) (g : d + c ≤ e)
    (l : f + b ≤ e) (he : a + d = f) :
    subinterval a b h ≫ subinterval d c g = subinterval f b l := by
  ext v : 3
  apply Fin.ext
  change v.val + a + d = v.val + f
  rw [Nat.add_assoc, he]

/-- Coassociativity summand by summand, including empty edge intervals. -/
theorem cut_coassoc {a : SimplexCategory} {k l m : ℕ} (hi : i+j = l) (hj : j+k = m)
    (hn : l+k = n) (s : ⦋n⦌ ⟶ a) :
    (let x := cut hn s
     let y := cut hi x.1
     (y.1, y.2, x.2)) =
    (let x := cut (by omega : i+m = n) s
     (x.1, cut hj x.2)) := by
  simp only [cut, ← Category.assoc]
  rw [interval_comp (f := 0) _ _ (by omega) rfl,
    interval_comp (f := i) _ _ (by omega) (Nat.add_zero _),
    interval_comp (f := i) _ _ (by omega) (Nat.zero_add _),
    interval_comp (f := l) _ _ (by omega) (by omega)]

/-- A normalized input vanishes when an edge in its interval is collapsed. -/
theorem collapse_interval (h : i + j ≤ n+1) (t : Fin (n+1))
    (ht : i ≤ t.val) (hu : t.val < i+j) (x : normalized A j) :
    (A.map (subinterval i j h ≫ σ t)).hom x.val = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    let v : Fin (j+1) := ⟨t.val - i, by omega⟩
    have h₀ : (subinterval i (j+1) h).toOrderHom v.castSucc = t.castSucc := by
      apply Fin.ext
      change t.val - i + i = t.val
      omega
    have h₁ : (subinterval i (j+1) h).toOrderHom v.succ = t.succ := by
      apply Fin.ext
      change t.val - i + 1 + i = t.val + 1
      omega
    obtain ⟨g, hg⟩ := eq_σ_comp_of_not_injective' (subinterval i (j+1) h ≫ σ t) v (by
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, h₀, h₁]
      exact (Fin.predAbove_castSucc_self t).trans (Fin.predAbove_succ_self t).symm)
    have hx : (A.map (σ v)).hom x.val = 0 :=
      (mem_cosimplicialNormSubmodule_succ (modules A) j _).mp x.property v
    rw [hg, A.map_comp]
    change (A.map g).hom ((A.map (σ v)).hom x.val) = 0
    rw [hx, map_zero]

private theorem mapped {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (x : A.obj a) :
    (A.map g).hom ((A.map f).hom x) = (A.map (f ≫ g)).hom x :=
  ConcreteCategory.congr_hom (A.map_comp f g).symm x

/-- Every codegeneracy collapses an edge of one of the two intervals. -/
theorem aw_mem (h : i+j = n) (x : normalized A i) (y : normalized A j) :
    aw A h x.val y.val ∈ normalized A n := by
  cases n with
  | zero => trivial
  | succ n =>
    refine (mem_cosimplicialNormSubmodule_succ (modules A) n _).mpr fun t ↦ ?_
    change (A.map (σ t)).hom (aw A h x.val y.val) = 0
    rw [aw, map_mul, mapped, mapped]
    by_cases ht : t.val < i
    · rw [collapse_interval A _ t (Nat.zero_le _) (by omega) x, zero_mul]
    · rw [collapse_interval A _ t (by omega) (by omega) y, mul_zero]

end Intervals

variable {i j n : ℕ}

/-- The Alexander–Whitney product on normalized cochains, in bidegree `(i,j)`. -/
@[expose] def product (h : i+j = n) :
    normalized A i →ₗ[R] normalized A j →ₗ[R] normalized A n :=
  LinearMap.mk₂ R (fun x y ↦ ⟨aw A h x.val y.val, aw_mem A h x y⟩)
    (fun x x' y ↦ Subtype.ext (aw_add_left A h x.val x'.val y.val))
    (fun s x y ↦ Subtype.ext (aw_smul_left A h s x.val y.val))
    (fun x y y' ↦ Subtype.ext (aw_add_right A h x.val y.val y'.val))
    (fun s x y ↦ Subtype.ext (aw_smul_right A h s x.val y.val))

theorem product_val (h : i+j = n) (x : normalized A i) (y : normalized A j) :
    (product A h x y).val = aw A h x.val y.val := rfl

theorem product_natural (f : A ⟶ B) (h : i+j = n) (x : normalized A i) (y : normalized A j) :
    normMap f n (product A h x y) = product B h (normMap f i x) (normMap f j y) :=
  Subtype.ext (aw_natural A f h x.val y.val)

theorem product_assoc {k l m : ℕ} (hi : i+j = l) (hj : j+k = m) (hn : l+k = n)
    (x : normalized A i) (y : normalized A j) (z : normalized A k) :
    product A hn (product A hi x y) z =
      product A (by omega : i+m = n) x (product A hj y z) :=
  Subtype.ext (aw_assoc A hi hj hn x.val y.val z.val)

theorem product_d (h : i+j = n) (x : normalized A i) (y : normalized A j) :
    differential A n (product A h x y) =
      product A (by omega : i+1+j = n+1) (differential A i x) y +
      (-1 : ℤ)^i • product A (by omega : i+(j+1) = n+1) x (differential A j y) := by
  apply Subtype.ext
  rw [differential_val, product_val, Submodule.coe_add, Submodule.coe_smul_of_tower,
    product_val, product_val, differential_val, differential_val, aw_leibniz]

/-- The normalized unit. -/
@[expose] def one : normalized A 0 := ⟨1, by trivial⟩

theorem one_natural (f : A ⟶ B) : normMap f 0 (one A) = one B :=
  Subtype.ext (map_one (f.app ⦋0⦌).hom)

theorem one_d : differential A 0 (one A) = 0 := by
  apply Subtype.ext
  rw [differential_val, diagonalDifferential_apply]
  simp [one, Fin.sum_univ_succ]

section

private theorem full_interval (n : ℕ) (h : 0+n ≤ n) : subinterval 0 n h = 𝟙 ⦋n⦌ := by
  ext v : 3
  rfl

end

theorem one_product (x : normalized A i) : product A (Nat.zero_add i) (one A) x = x := by
  apply Subtype.ext
  rw [product_val, aw, full_interval, A.map_id]
  exact (congrArg (· * x.val) (map_one _)).trans (one_mul _)

theorem product_one (x : normalized A i) : product A (Nat.add_zero i) x (one A) = x := by
  apply Subtype.ext
  rw [product_val, aw, full_interval, A.map_id]
  exact (congrArg (x.val * ·) (map_one _)).trans (mul_one _)

section Cohomology

local notation "K" => normComplex A
local notation "H(" E "," n ")" => ModuleCat.carrier (homology (Functor.obj (totalization _) E) (n : ℤ))

/-- Inclusion of cohomology in cochains modulo coboundaries, expressed
in the original normalization via the extension isomorphism. -/
@[expose] def classInclusion (n : ℕ) : H(A,n) →ₗ[R] (K).opcycles n :=
  (((K).extendHomologyIso up (ComplexShape.embeddingUpNat_f n)).hom ≫ (K).homologyι n).hom

/-- Project a cochain to its residue modulo coboundaries. -/
@[expose] def residue (n : ℕ) : normalized A n →ₗ[R] (K).opcycles n :=
  ((K).pOpcycles n).hom

local notation:max "cl" n:arg => classInclusion A n
local notation:max "res" n:arg => residue A n

theorem classInclusion_injective (n : ℕ) : Function.Injective (cl n) :=
  (ModuleCat.mono_iff_injective
    (((K).extendHomologyIso up (ComplexShape.embeddingUpNat_f n)).hom ≫ (K).homologyι n)).mp
      inferInstance

theorem representative (n : ℕ) (a : H(A,n)) : ∃ x : normalized A n, cl n a = res n x := by
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective ((K).pOpcycles n)).mp inferInstance (cl n a)
  exact ⟨x, hx.symm⟩

theorem represents_iff (n : ℕ) (x : normalized A n) :
    (∃ a : H(A,n), cl n a = res n x) ↔ differential A n x = 0 := by
  let t := ShortComplex.mk _ _ ((K).homologyι_comp_fromOpcycles n (n+1))
  have ht : t.Exact := t.exact_of_f_is_kernel
    ((K).homologyIsKernel n (n+1) (ComplexShape.next_eq' _ rfl))
  have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht
  let F := ((K).extendHomologyIso up (ComplexShape.embeddingUpNat_f n)).toLinearEquiv
  refine Iff.trans (b := ∃ a : (K).homology n, (K).homologyι n a = res n x) ?_ ?_
  · constructor
    · rintro ⟨a, ha⟩
      exact ⟨F a, ha⟩
    · rintro ⟨a, ha⟩
      obtain ⟨z, rfl⟩ := F.surjective a
      exact ⟨z, ha⟩
  refine (e (res n x)).symm.trans ?_
  change (K).fromOpcycles n (n+1) ((K).pOpcycles n x) = 0 ↔ _
  erw [← ModuleCat.comp_apply, p_fromOpcycles, normComplex_d]
  rfl

theorem residue_zero_iff (n : ℕ) (x : normalized A (n+1)) :
    res (n+1) x = 0 ↔ ∃ z : normalized A n, differential A n z = x := by
  let t := ShortComplex.mk _ _ ((K).d_pOpcycles n (n+1))
  have ht : t.Exact := t.exact_of_g_is_cokernel
    ((K).opcyclesIsCokernel n (n+1) (ComplexShape.prev_eq' _ rfl))
  have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht
  refine (e x).trans ?_
  change (∃ z : (K).X n, (K).d n (n+1) z = x) ↔ _
  rw [normComplex_d]
  rfl

section

private theorem residue_zero (x : normalized A 0) (hx : res 0 x = 0) : x = 0 :=
  (ModuleCat.mono_iff_injective ((K).pOpcycles 0)).mp inferInstance
    (hx.trans (map_zero (res 0)).symm)

private theorem left_boundary (h : i+j = n) (x : normalized A i) (y : normalized A j)
    (hx : res i x = 0) (hy : differential A j y = 0) :
    res n (product A h x y) = 0 := by
  cases i with
  | zero => rw [residue_zero A x hx, map_zero, LinearMap.zero_apply, map_zero]
  | succ i =>
    obtain ⟨z, rfl⟩ := (residue_zero_iff A i x).mp hx
    obtain rfl : i+j+1 = n := by omega
    refine (residue_zero_iff A (i+j) _).mpr ⟨product A (rfl : i+j = i+j) z y, ?_⟩
    rw [product_d, hy, map_zero, smul_zero, add_zero]

private theorem right_boundary (h : i+j = n) (x : normalized A i) (y : normalized A j)
    (hx : differential A i x = 0) (hy : res j y = 0) :
    res n (product A h x y) = 0 := by
  cases j with
  | zero => rw [residue_zero A y hy, map_zero, map_zero]
  | succ j =>
    obtain ⟨z, rfl⟩ := (residue_zero_iff A j y).mp hy
    subst n
    refine (residue_zero_iff A (i+j) _).mpr
      ⟨(-1 : ℤ)^i • product A (rfl : i+j = i+j) x z, ?_⟩
    rw [map_zsmul, product_d, hx, map_zero, LinearMap.zero_apply, zero_add, ← mul_smul,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_zsmul]

private theorem product_congr (h : i+j = n) (x x' : normalized A i) (y y' : normalized A j)
    (hx : differential A i x = 0) (hy : differential A j y' = 0)
    (ex : res i x = res i x') (ey : res j y = res j y') :
    res n (product A h x y) = res n (product A h x' y') := by
  have a := left_boundary A h (x-x') y' (by rw [map_sub, ex, sub_self]) hy
  have b := right_boundary A h x (y-y') hx (by rw [map_sub, ey, sub_self])
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
  exact b.trans a

private theorem cup_exists (h : i+j = n) (a : H(A,i)) (b : H(A,j)) :
    ∃ c : H(A,n), ∀ (x : normalized A i) (y : normalized A j), cl i a = res i x →
      cl j b = res j y → cl n c = res n (product A h x y) := by
  obtain ⟨x,hx⟩ := representative A i a
  obtain ⟨y,hy⟩ := representative A j b
  have dx := (represents_iff A i x).mp ⟨a,hx⟩
  have dy := (represents_iff A j y).mp ⟨b,hy⟩
  have dz : differential A n (product A h x y) = 0 := by
    rw [product_d, dx, dy, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  obtain ⟨c,hc⟩ := (represents_iff A n _).mpr dz
  exact ⟨c, fun x' y' hx' hy' ↦ hc.trans (product_congr A h x x' y y' dx
    ((represents_iff A j y').mp ⟨b,hy'⟩) (hx.symm.trans hx') (hy.symm.trans hy'))⟩

end



/-- Paper: Complete Theorem I.2.1.2.1, p. 55. Cup product on the cohomology
of the normalized totalization. -/
def cup (h : i+j = n) : H(A,i) →ₗ[R] H(A,j) →ₗ[R] H(A,n) := by
  let f := fun a b ↦ (cup_exists A h a b).choose
  have hf (a : H(A,i)) (b : H(A,j)) (x : normalized A i) (y : normalized A j)
      (hx : cl i a = res i x) (hy : cl j b = res j y) :
      cl n (f a b) = res n (product A h x y) := (cup_exists A h a b).choose_spec x y hx hy
  refine LinearMap.mk₂ R f ?_ ?_ ?_ ?_
  · intro a a' b
    obtain ⟨x,hx⟩ := representative A i a
    obtain ⟨x',hx'⟩ := representative A i a'
    obtain ⟨y,hy⟩ := representative A j b
    apply classInclusion_injective
    rw [hf _ _ (x+x') y (by rw [map_add, hx, hx', map_add]) hy,
      map_add, LinearMap.add_apply, map_add, map_add, hf _ _ x y hx hy, hf _ _ x' y hx' hy]
  · intro s a b
    obtain ⟨x,hx⟩ := representative A i a
    obtain ⟨y,hy⟩ := representative A j b
    apply classInclusion_injective
    rw [hf _ _ (s • x) y (by rw [map_smul, hx, map_smul]) hy, map_smul, LinearMap.smul_apply,
      map_smul, map_smul, hf _ _ x y hx hy]
  · intro a b b'
    obtain ⟨x,hx⟩ := representative A i a
    obtain ⟨y,hy⟩ := representative A j b
    obtain ⟨y',hy'⟩ := representative A j b'
    apply classInclusion_injective
    rw [hf _ _ x (y+y') hx (by rw [map_add, hy, hy', map_add]), map_add, map_add, map_add,
      hf _ _ x y hx hy, hf _ _ x y' hx hy']
  · intro s a b
    obtain ⟨x,hx⟩ := representative A i a
    obtain ⟨y,hy⟩ := representative A j b
    apply classInclusion_injective
    rw [hf _ _ x (s • y) hx (by rw [map_smul, hy, map_smul]), map_smul, map_smul,
      map_smul, hf _ _ x y hx hy]

theorem cup_apply (h : i+j = n) (a : H(A,i)) (b : H(A,j)) (x : normalized A i)
    (y : normalized A j) (hx : cl i a = res i x) (hy : cl j b = res j y) :
    cl n (cup A h a b) = res n (product A h x y) :=
  (cup_exists A h a b).choose_spec x y hx hy

theorem cup_assoc {k l m : ℕ} (hi : i+j = l) (hj : j+k = m) (hn : l+k = n)
    (a : H(A,i)) (b : H(A,j)) (c : H(A,k)) :
    cup A hn (cup A hi a b) c = cup A (by omega : i+m = n) a (cup A hj b c) := by
  obtain ⟨x,hx⟩ := representative A i a
  obtain ⟨y,hy⟩ := representative A j b
  obtain ⟨z,hz⟩ := representative A k c
  apply classInclusion_injective
  exact (cup_apply A hn _ _ _ _ (cup_apply A hi _ _ x y hx hy) hz).trans
    ((congrArg (res n) (product_assoc A hi hj hn x y z)).trans
      (cup_apply A _ _ _ _ _ hx (cup_apply A hj _ _ y z hy hz)).symm)

theorem classInclusion_map (f : A ⟶ B) (n : ℕ) (a : H(A,n)) (x : normalized A n)
    (hx : cl n a = res n x) :
    classInclusion B n (homologyMap ((totalization R).map f) n a) = residue B n (normMap f n x) := by
  let g := (normalization R).map f
  have e := extendHomologyIso_hom_naturality g up (ComplexShape.embeddingUpNat_f n)
  let t := ((normComplex A).extendHomologyIso up (ComplexShape.embeddingUpNat_f n)).hom a
  refine (congrArg ((normComplex B).homologyι n).hom
    (ConcreteCategory.congr_hom e a)).trans ?_
  exact (ConcreteCategory.congr_hom (homologyι_naturality g n) t).trans
    ((congrArg (opcyclesMap g n).hom hx).trans (ConcreteCategory.congr_hom (p_opcyclesMap g n) x))

/-- Strict functoriality of the product induced on cohomology. -/
theorem cup_natural (f : A ⟶ B) (h : i+j = n) (a : H(A,i)) (b : H(A,j)) :
    homologyMap ((totalization R).map f) n (cup A h a b) =
      cup B h (homologyMap ((totalization R).map f) i a) (homologyMap ((totalization R).map f) j b) := by
  obtain ⟨x,hx⟩ := representative A i a
  obtain ⟨y,hy⟩ := representative A j b
  apply classInclusion_injective
  exact (classInclusion_map A f n _ _ (cup_apply A h _ _ x y hx hy)).trans
    ((congrArg (residue B n) (product_natural A f h x y)).trans
      (cup_apply B h _ _ _ _ (classInclusion_map A f i a x hx)
        (classInclusion_map A f j b y hy)).symm)

/-- Cohomology class of the nullary operation. -/
def cupUnit : H(A,0) := ((represents_iff A 0 (one A)).mpr (one_d A)).choose

theorem cupUnit_rep : cl 0 (cupUnit A) = res 0 (one A) :=
  ((represents_iff A 0 (one A)).mpr (one_d A)).choose_spec

theorem cupUnit_left (a : H(A,i)) : cup A (Nat.zero_add i) (cupUnit A) a = a := by
  obtain ⟨x,hx⟩ := representative A i a
  apply classInclusion_injective
  rw [cup_apply A _ _ _ _ _ (cupUnit_rep A) hx, one_product, hx]

theorem cupUnit_right (a : H(A,i)) : cup A (Nat.add_zero i) a (cupUnit A) = a := by
  obtain ⟨x,hx⟩ := representative A i a
  apply classInclusion_injective
  rw [cup_apply A _ _ _ _ _ hx (cupUnit_rep A), product_one, hx]

theorem cupUnit_natural (f : A ⟶ B) :
    homologyMap ((totalization R).map f) 0 (cupUnit A) = cupUnit B := by
  apply classInclusion_injective B 0
  exact (classInclusion_map A f 0 _ _ (cupUnit_rep A)).trans
    ((congrArg (residue B 0) (one_natural A f)).trans (cupUnit_rep B).symm)

end Cohomology

end Masullo.Complete.EInfinity
