module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Masullo.PartIII.Chapter4.LubinTateSite_Detection_Imports

/-! Scalar detection for the factorial towers of Complete, Theorem III.4.2.2.1,
pp. 313–314. We solve the product difference equation directly in the
degreewise inverse limits. -/

public section
noncomputable section
namespace Masullo.ADIII.LubinTateDetection
open CategoryTheory Limits NumberField IsDedekindDomain CochainComplex
open scoped Classical

section Recurrence

-- A coefficient sequence eventually zero in a given quotient makes the
-- backward recursion finite in that quotient.
private theorem finite_recursion {A : Type} [CommRing A] (s : ℕ → A) (r : ℕ)
    (hs : ∀ n, r ≤ n → s n = 0) (x : ℕ → A) :
    ∃! y : ℕ → A, ∀ n, y n = x n + s n * y (n + 1) := by
  have build (k : ℕ) : ∃ y : ℕ → A, ∀ n, r ≤ n + k → y n = x n + s n * y (n + 1) := by
    induction k with
    | zero => exact ⟨x, fun n hn ↦ by rw [hs n hn, zero_mul, add_zero]⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨fun n ↦ x n + s n * y (n + 1), fun n hn ↦ ?_⟩
      exact congrArg (fun z ↦ x n + s n * z) (hy (n + 1) (by omega))
  obtain ⟨y, hy⟩ := build r
  have ey (n : ℕ) := hy n (by omega)
  refine ⟨y, ey, fun z hz ↦ ?_⟩
  have he (k : ℕ) : ∀ n, r ≤ n + k → z n = y n := by
    induction k with
    | zero =>
      intro n hn
      rw [hz n, ey n, hs n hn, zero_mul, zero_mul]
    | succ k ih =>
      intro n hn
      rw [hz n, ey n, ih (n + 1) (by omega)]
  exact funext fun n ↦ he r n (by omega)

private theorem system_recursion {A : Type} [CommRing A] (D : Masullo.System A)
    (s : ℕ → A) (hs : ∀ r n, r ≤ n → s n ∈ D.level r) (x : ℕ → D.limit) :
    ∃! y : ℕ → D.limit, ∀ n, y n = x n + D.of (s n) * y (n + 1) := by
  let q (r : ℕ) := Ideal.Quotient.mk (D.level r)
  have unique (r : ℕ) := finite_recursion (fun n ↦ q r (s n)) r
    (fun n hn ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hs r n hn)) (fun n ↦ (x n).val r)
  choose y hy using fun r ↦ (unique r).exists
  have hc (n : ℕ) : (fun r ↦ y r n) ∈ D.limit := by
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro r
    have he : (fun k ↦ D.step r (y (r+1) k)) = y r := by
      refine (unique r).unique ?_ (hy r)
      intro k
      dsimp only
      rw [hy, map_add, map_mul]
      exact congrArg (· + q r (s k) * D.step r (y (r+1) (k+1))) (D.compat (x k) (Nat.le_succ r))
    exact congrFun he n
  refine ⟨fun n ↦ ⟨_, hc n⟩, fun n ↦ Subtype.ext (funext fun r ↦ hy r n), fun z hz ↦ ?_⟩
  funext n
  apply Subtype.ext
  funext r
  exact congrFun ((unique r).unique (y₁ := fun k ↦ (z k).val r)
    (fun k ↦ congrArg (fun a : D.limit ↦ a.val r) (hz k)) (hy r)) n

variable {A : Type} [CommRing A] (s : ℕ → A)

/-- The difference map on sequences with coefficients `s n` is bijective. -/
def Recurrence (X : ModuleCat.{0} A) : Prop :=
  ∀ x : ℕ → X, ∃! y : ℕ → X, ∀ n, y n = x n + s n • y (n+1)

end Recurrence

section Detection

open CategoryTheory Limits Masullo.ADII.Descent HomologicalComplex
open scoped Simplicial
variable {A : Type} [CommRing A] (s : ℕ → A)
local notation "Mod" => (ModuleCat A : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "Cx" => CochainComplex Mod ℕ

section Difference
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear A C] [CategoryTheory.Linear A D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]

private def delta (X : C) : ∏ᶜ (fun _ : ℕ ↦ X) ⟶ ∏ᶜ (fun _ : ℕ ↦ X) :=
  Pi.lift fun i ↦ Pi.π (fun _ : ℕ ↦ X) i - s i • Pi.π (fun _ : ℕ ↦ X) (i+1)

private theorem map_delta (G : C ⥤ D) [G.Additive] [G.Linear A] [PreservesLimitsOfShape (Discrete ℕ) G]
    (X : C) : G.map (delta s X) ≫ piComparison G (fun _ : ℕ ↦ X) =
      piComparison G (fun _ : ℕ ↦ X) ≫ delta s (G.obj X) := by
  apply Pi.hom_ext
  intro n
  simp only [delta, Category.assoc, piComparison_comp_π, Pi.lift_comp_π, ← G.map_comp,
    G.map_sub, G.map_smul, Preadditive.comp_sub, Linear.comp_smul]

private theorem isIso_map_delta (G : C ⥤ D) [G.Additive] [G.Linear A]
    [PreservesLimitsOfShape (Discrete ℕ) G] (X : C) :
    IsIso (G.map (delta s X)) ↔ IsIso (delta s (G.obj X)) := by
  rw [← isIso_comp_right_iff _ (piComparison G (fun _ : ℕ ↦ X)), map_delta,
    isIso_comp_left_iff]

private theorem recurrence_iff (M : Mod) : Recurrence s M ↔ IsIso (delta s M) := by
  let e := ModuleCat.piIsoPi (fun _ : ℕ ↦ M)
  let d : (ℕ → M) →ₗ[A] (ℕ → M) := LinearMap.pi fun i ↦
    LinearMap.proj i - s i • LinearMap.proj (i+1)
  have h : e.inv ≫ delta s M = ModuleCat.ofHom d ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    simp only [delta, e, Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub,
      Linear.comp_smul, ModuleCat.piIsoPi_inv_kernel_ι]
    ext a
    rfl
  rw [← isIso_comp_left_iff e.inv, h, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
  change Recurrence s M ↔ Function.Bijective (fun x : ℕ → M ↦ fun n ↦ x n - s n • x (n+1))
  rw [Function.bijective_iff_existsUnique]
  simp only [Recurrence, funext_iff, sub_eq_iff_eq_add]
end Difference

private theorem homology_delta (X : Cx) :
    QuasiIso (delta s X) ↔ ∀ i, Recurrence s (X.homology i) := by
  rw [quasiIso_iff]
  refine forall_congr' fun i ↦ ?_
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := Mod) (I := ℕ)
  have : PreservesLimitsOfShape (Discrete ℕ) (homologyFunctor Mod upN i) :=
    comp_preservesLimitsOfShape (shortComplexFunctor Mod upN i) (ShortComplex.homologyFunctor Mod)
  rw [recurrence_iff, quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_map_delta s (homologyFunctor Mod upN i) X

/-- Solving the recurrence degreewise suffices to solve it on all cohomology modules. -/
theorem recurrence_homology (X : Cx) (h : ∀ n, Recurrence s (X.X n)) :
    ∀ i, Recurrence s (X.homology i) := by
  apply (homology_delta s X).mp
  have hx (n : ℕ) : IsIso ((delta s X).f n) := by
    have : (eval Mod upN n).Linear A := ⟨fun _ _ ↦ rfl⟩
    exact (isIso_map_delta s (eval Mod upN n) X).mpr ((recurrence_iff s _).mp (h n))
  have := HomologicalComplex.Hom.isIso_of_components (delta s X)
  infer_instance

/-- Solvability of the recurrence is invariant under change of coordinates. -/
theorem recurrence_iso {X Y : Mod} (i : X ≅ Y) (h : Recurrence s X) : Recurrence s Y := by
  intro x
  obtain ⟨y, hy, hu⟩ := h fun n ↦ i.inv (x n)
  refine ⟨fun n ↦ i.hom (y n), fun n ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [hy, map_add, map_smul]
    exact congrArg (· + _) (ConcreteCategory.congr_hom i.inv_hom_id (x n))
  · have he : (fun n ↦ i.inv (z n)) = y := hu _ (fun n ↦ by rw [hz, map_add, map_smul])
    rw [← he]
    exact funext fun n ↦ (ConcreteCategory.congr_hom i.inv_hom_id (z n)).symm

open AlgebraicTopology HomologicalComplex₂
attribute [local instance] Masullo.ADII.ToricPresentation.affineTensorSigns
local notation "totalDegree" => ComplexShape.π upN upN upN

private def diag (n : ℕ) : (SimplexCategory ⥤ Cx) ⥤ Discrete (totalDegree ⁻¹' {n}) ⥤ Mod where
  obj D := Discrete.functor ((additiveBicomplex D).toGradedObject.mapObjFun totalDegree n)
  map f := Discrete.natTrans fun i ↦ (f.app ⦋i.as.val.1⦌).f i.as.val.2
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private theorem diagonal_total (n : ℕ) :
    diag (A := A) n ⋙ colim = additiveTotal A ⋙ eval Mod upN n := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {D E} f ↦ ?_
  change (diag n ⋙ colim).map f = 𝟙 _ ≫ ((additiveTotal A).map f).f n ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  refine Sigma.hom_ext (f := (additiveBicomplex D).toGradedObject.mapObjFun totalDegree n) _ _ fun i ↦ ?_
  have eq := colimit.ι_map ((diag (A := A) n).map f) (Discrete.mk i)
  refine eq.trans ?_
  exact (ιTotal_map _ _ ((alternatingCofaceMapComplex _).map f) upN i.val.1 i.val.2 n i.property).symm

private theorem total_preserves :
    PreservesLimitsOfShape (Discrete ℕ) (additiveTotal A) := by
  refine HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦ ?_
  rw [← diagonal_total]
  have : Finite ((totalDegree) ⁻¹' {n}) := by
    rw [Set.finite_coe_iff]
    exact (Finset.antidiagonal n).finite_toSet.subset fun _ h ↦ Finset.mem_antidiagonal.mpr h
  have : HasFiniteBiproducts Mod := HasFiniteBiproducts.of_hasFiniteProducts
  have : PreservesLimitsOfShape (Discrete ℕ) (colim (J := Discrete (totalDegree ⁻¹' {n})) (C := Mod)) :=
    preservesLimitsOfShape_of_natIso HasBiproductsOfShape.colimIsoLim.symm
  have : PreservesLimitsOfShape (Discrete ℕ) (diag (A := A) n) := by
    refine preservesLimitsOfShape_of_evaluation _ _ fun i ↦ ?_
    exact comp_preservesLimitsOfShape ((evaluation SimplexCategory Cx).obj ⦋i.as.val.1⦌)
      (eval Mod upN i.as.val.2)
  infer_instance

private theorem total_linear : (additiveTotal A).Linear A := by
  refine ⟨fun {D E} f r ↦ ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  refine Sigma.hom_ext (f := (additiveBicomplex D).toGradedObject.mapObjFun totalDegree n) _ _ fun i ↦ ?_
  erw [HomologicalComplex.smul_f_apply, Linear.comp_smul,
    ιTotal_map _ _ ((alternatingCofaceMapComplex _).map (r • f)) upN i.val.1 i.val.2 n i.property,
    ιTotal_map _ _ ((alternatingCofaceMapComplex _).map f) upN i.val.1 i.val.2 n i.property]
  exact Linear.smul_comp _ _ _ r ((f.app ⦋i.val.1⦌).f i.val.2) ((additiveBicomplex E).ιTotal upN i.val.1 i.val.2 n i.property)

private theorem quasiIso_map_delta {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] [HasProductsOfShape ℕ C] (G : C ⥤ Cx) [G.Additive]
    [G.Linear A] [PreservesLimitsOfShape (Discrete ℕ) G] (X : C) :
    QuasiIso (G.map (delta s X)) ↔ QuasiIso (delta s (G.obj X)) := by
  rw [← quasiIso_iff_comp_right _ (piComparison G (fun _ : ℕ ↦ X)), map_delta,
    quasiIso_iff_comp_left]

/-- Passing to the first-quadrant total complex preserves solvability on cohomology. -/
theorem recurrence_total (D : SimplexCategory ⥤ Cx)
    (h : ∀ j i, Recurrence s ((D.obj j).homology i)) :
    ∀ i, Recurrence s (((additiveTotal A).obj D).homology i) := by
  have := total_preserves (A := A)
  have := total_linear (A := A)
  apply (homology_delta s _).mp
  apply (quasiIso_map_delta s (additiveTotal A) D).mp
  apply additiveTotal_map_quasiIso
  intro j
  let E := (evaluation SimplexCategory Cx).obj j
  have : E.Linear A := ⟨fun _ _ ↦ rfl⟩
  exact (quasiIso_map_delta s E D).mpr ((homology_delta s _).mpr (h j))

/-- Arbitrary products of complexes inherit the recurrence on cohomology. -/
theorem recurrence_product {I : Type} (K : I → Cx)
    (h : ∀ j n, Recurrence s ((K j).homology n)) (i : ℕ) :
    Recurrence s ((∏ᶜ K).homology i) := by
  let H := homologyFunctor Mod upN i
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := Mod) (I := I)
  have : PreservesLimitsOfShape (Discrete I) H :=
    comp_preservesLimitsOfShape (shortComplexFunctor Mod upN i) (ShortComplex.homologyFunctor Mod)
  let e := asIso (piComparison H K) ≪≫ ModuleCat.piIsoPi (fun j ↦ H.obj (K j))
  apply recurrence_iso s e.symm
  intro x
  choose y hy hu using fun j ↦ h j i (fun n ↦ x n j)
  refine ⟨fun n j ↦ y j n, fun n ↦ funext fun j ↦ hy j n, fun z hz ↦ ?_⟩
  funext n j
  exact congrFun (hu j (fun n ↦ z n j) (fun n ↦ congrFun (hz n) j)) n

open CochainComplex
attribute [local instance] HasDerivedCategory.standard

private theorem recurrence_extend_homology (X : Cx)
    (h : ∀ n, Recurrence s (X.homology n)) (i : ℤ) :
    Recurrence s ((X.extend ComplexShape.embeddingUpNat).homology i) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hi : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact recurrence_iso s (X.extendHomologyIso e hn).symm (h n)
  · have : Subsingleton ((X.extend e).homology i) := ModuleCat.subsingleton_of_isZero
      ((exactAt_iff_isZero_homology _ _).mp (X.extend_exactAt e i fun n h ↦ hi ⟨n,h⟩))
    exact fun _ ↦ ⟨fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

private theorem recurrence_zero {X : Mod} (hX : Recurrence s X)
    (x : ℕ → X) (hx : ∀ n, x n = s n • x (n+1)) : ∀ n, x n = 0 := by
  have h : x = fun _ ↦ 0 := (hX (fun _ ↦ 0)).unique
    (fun n ↦ (hx n).trans (zero_add _).symm) (fun n ↦ by rw [smul_zero, add_zero])
  exact fun n ↦ congrFun h n

-- An infinitely divisible sequence on the middle term maps to zero on
-- the right. Correct the lifts on the left by solving the recurrence.
private theorem exact_zero {X Y Z W : Mod} {f : X ⟶ Y} {g : Y ⟶ Z} {a : Z ⟶ W}
    {w : f ≫ g = 0} {v : g ≫ a = 0}
    (he : (ShortComplex.mk f g w).Exact) (he' : (ShortComplex.mk g a v).Exact)
    (hx : Recurrence s X) (hy : Recurrence s Y) (hw : Recurrence s W)
    (hs : ∀ n, Function.Surjective (fun z : Z ↦ s n • z)) : IsZero Z := by
  apply (ModuleCat.isZero_iff_subsingleton).mpr
  suffices h : ∀ z : Z, z = 0 from ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro z
  choose next hn using hs
  let b : ℕ → Z := Nat.rec z next
  have hb (n : ℕ) : s n • b (n+1) = b n := hn n _
  have ha := recurrence_zero s hw (fun n ↦ a (b n))
    (fun n ↦ by dsimp only; rw [← a.hom.map_smul, hb])
  choose y hgy using fun n ↦ (ShortComplex.moduleCat_exact_iff _).mp he' (b n) (ha n)
  change ∀ n, g (y n) = b n at hgy
  have hh (n : ℕ) : ∃ x, f x = y n - s n • y (n+1) := by
    apply (ShortComplex.moduleCat_exact_iff _).mp he
    change g _ = 0
    rw [map_sub, map_smul, hgy, hgy, hb, sub_self]
  choose x hfx using hh
  obtain ⟨u, hu⟩ := (hx x).exists
  have hz := recurrence_zero s hy (fun n ↦ y n - f (u n)) (by
    intro n
    rw [hu, map_add, map_smul, hfx, smul_sub]
    abel)
  exact (hgy 0).symm.trans ((congrArg g (sub_eq_zero.mp (hz 0))).trans
    (ConcreteCategory.congr_hom w (u 0)))

open CategoryTheory.Pretriangulated

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. Divisibility on the
cone suffices if both endpoints satisfy the recurrence on cohomology. -/
theorem detect_homology {K L : Cx} (f : K ⟶ L)
    (hK : ∀ n, Recurrence s (K.homology n)) (hL : ∀ n, Recurrence s (L.homology n))
    (hs : ∀ (i : ℤ) (n : ℕ), Function.Surjective
      (fun z : (mappingCone (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)).homology i ↦
        s n • z)) : QuasiIso f := by
  let g := HomologicalComplex.extendMap f ComplexShape.embeddingUpNat
  let C := mappingCone g
  let T := mappingCone.triangle g
  have ht : DerivedCategory.Q.mapTriangle.obj T ∈ distTriang _ :=
    DerivedCategory.mappingCone_triangle_distinguished g
  have hz (i : ℤ) : IsZero (C.homology i) := exact_zero s
    (homologyMap_exact₂_of_distTriang T ht i) (homologyMap_exact₃_of_distTriang T ht i (i+1) rfl)
    (recurrence_extend_homology s K hK i) (recurrence_extend_homology s L hL i)
    (recurrence_extend_homology s K hK (i+1)) (hs i)
  have hq : QuasiIso (0 : C ⟶ C) := by
    rw [quasiIso_iff]
    intro i
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ((hz i).isIso (hz i) _)
  have h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  rw [Functor.map_zero] at h
  have hc : IsZero (DerivedCategory.Q.obj C) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi (0 : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj C)).mp
    rw [zero_comp, zero_comp]
  exact (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mp
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mp
      ((Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished g)).mp hc))

end Detection

section Adams
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)

/-- Paper: Complete Theorem III.4.2.2.1, pp. 313–314. The scalars
`h^n b_n` kill every fixed level of the factorial tower eventually. -/
theorem completion_recurrence {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    Recurrence (fun n ↦ PowerSeries.X ^ n * factorialSeries M n)
      (ModuleCat.of S (factorialCompletion M K hh)) := by
  let s := fun n ↦ (PowerSeries.X : S) ^ n * factorialSeries M n
  let D := hFactorialSystem M K hh
  let a := algebraMap S (adamsEnvelope M K)
  have hs (r n : ℕ) (hr : r ≤ n) : a (s n) ∈ D.level r := by
    apply D.anti hr
    dsimp only [D]
    rw [hFactorialSystem_level]
    exact (baseFactorialSystem_limit_equiv M K hh).1 n (Ideal.mem_span_singleton_self _)
  intro x
  have he (n : ℕ) (z : factorialCompletion M K hh) : s n • z = D.of (a (s n)) * (show D.limit from z) := by
    exact (Algebra.smul_def (s n) z).trans (congrArg (fun x : factorialCompletion M K hh ↦ x * z)
      (factorialCompletion_algebraMap M K hh (s n)))
  obtain ⟨y, hy, hu⟩ := system_recursion D (fun n ↦ a (s n)) hs x
  refine ⟨y, fun n ↦ (hy n).trans (congrArg (x n + ·) (he n (y (n+1))).symm), ?_⟩
  exact fun z hz ↦ hu z fun n ↦ (hz n).trans (congrArg (x n + ·) (he n (z (n+1))))

/-- Surjectivity for the individual division factors and for `h` suffices
for all the finite-level annihilators. -/
theorem factorial_surjective (X : ModuleCat.{0} S)
    (hh : Function.Surjective (fun z : X ↦ (PowerSeries.X : S) • z))
    (hd : ∀ v : HeightOneSpectrum (𝓞 F), ∀ j : ℕ+,
      Function.Surjective (fun z : X ↦ M.divisionFactor v j.val • z)) (n : ℕ) :
    Function.Surjective (fun z : X ↦ (PowerSeries.X ^ n * factorialSeries M n) • z) := by
  let P := fun a : S ↦ Function.Surjective (fun z : X ↦ a • z)
  have h₁ : P 1 := fun z ↦ ⟨z, one_smul _ _⟩
  have hm (a b : S) (ha : P a) (hb : P b) : P (a * b) := by
    intro z
    obtain ⟨y, rfl⟩ := ha z
    obtain ⟨x, rfl⟩ := hb y
    exact ⟨x, mul_smul _ _ _⟩
  have hp (a : S) (ha : P a) (m : ℕ) : P (a ^ m) := by
    induction m with
    | zero => rw [pow_zero]; exact h₁
    | succ m ih => rw [pow_succ]; exact hm _ _ ih ha
  apply hm _ _ (hp _ hh n)
  rw [factorialSeries]
  refine finprod_induction P h₁ hm fun v ↦ ?_
  apply Finset.prod_induction _ _ hm h₁
  intro j hj
  exact hp _ (hd v ⟨j, (Finset.mem_Icc.mp hj).1⟩) _

end Adams

end Masullo.ADIII.LubinTateDetection
