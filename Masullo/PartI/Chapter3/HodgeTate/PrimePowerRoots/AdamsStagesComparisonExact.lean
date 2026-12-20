module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.AdamsStagesExact
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsComp
public import StacksFrontier.Homology.Tor.DerivedTensor
public import StacksFrontier.Homology.TensorComplex.BifunctorSingleRightComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import StacksFrontier.Homology.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
import StacksFrontier.Homology.KFlat.Flat
import StacksFrontier.Homology.Tor.KFlatResolutionSingleTensor

/-! Complete, Proposition I.3.1.5.1, pp. 81–82 (`1:prop:adams-ht`).
The two arrows of (I.3.1.5.3) respect reduction and the extension defining the Bockstein. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits MonoidalCategory Pretriangulated
open Masullo.ADII.Affine
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open StacksDraft.DerivedExtensionScalarsComp

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "BC" => derivedExtensionScalarsGeneral
local notation "T" => canonicalDerivedTensorProduct Habiro
local notation "F[" p "," n "," j "]" =>
  (TotalDerivedExtensionScalars.functor (BC (localStagePoint p n j)))
local notation "U[" p "," n "," j "]" => ModuleCat.restrictScalars (localStagePoint p n j)
local notation "M[" p "," n "," j "]" =>
  (ModuleCat.RestrictScalars.obj' (localStagePoint p n j)
    (ModuleCat.of (localStage p n j) (localStage p n j)))
local notation "F₀[" p "," n "," j "]" => (F[p,n,j] ⋙ Functor.mapDerivedCategory (U[p,n,j]))
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0

section Scalars

private theorem asce333_point_of_proj (p : Nat.Primes) (n j k : ℕ) [NeZero n]
    (hjk : n * j ≤ k) (z : Habiro) (u : S) (hu : proj k z = Ideal.Quotient.mk _ u) :
    localStagePoint p n j z = toLocalStage p n j u := by
  have hj := proj_compat z hjk
  rw [hu, Ideal.Quotient.factor_mk] at hj
  rw [localStagePoint, habiroPoint, RingHom.comp_apply, ← hj, Ideal.Quotient.lift_mk]

/-- Paper: Complete Proposition I.3.1.5.1, p. 82. Reduction between the stages commutes
with the points of the Habiro ring. The printed reduction is the case `s = 1`. -/
theorem stageReduction_point (p : Nat.Primes) (n r s : ℕ) [NeZero n] :
    (stageReduction p n r s).comp (localStagePoint p n (r + s)) = localStagePoint p n r := by
  ext z : 1
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (proj (n * (r + s)) z)
  rw [RingHom.comp_apply, asce333_point_of_proj p n (r + s) _ le_rfl z u hu.symm,
    asce333_point_of_proj p n r _ (Nat.mul_le_mul_left n (Nat.le_add_right r s)) z u hu.symm,
    stageReduction_toLocalStage]

/-- Multiplication by the divisor power is linear for the two Habiro stage points. -/
theorem stageDivisor_habiro_smul (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    (z : Habiro) (x : localStage p n s) :
    stageDivisor p n r s (localStagePoint p n s z * x) =
      localStagePoint p n (r + s) z * stageDivisor p n r s x := by
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (proj (n * (r + s)) z)
  rw [asce333_point_of_proj p n s _ (Nat.mul_le_mul_left n (Nat.le_add_left s r)) z u hu.symm,
    asce333_point_of_proj p n (r + s) _ le_rfl z u hu.symm, stageDivisor_mul]

private theorem asce333_stageDivisor_mk (p : Nat.Primes) (n r s : ℕ)
    (f : Polynomial (localInts p)) :
    stageDivisor p n r s (Ideal.Quotient.mk (localStageIdeal p n s) f) =
      Ideal.Quotient.mk (localStageIdeal p n (r + s))
        (((cycl n).map (algebraMap ℤ (localInts p))) ^ r * f) := by rfl

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. Multiplication by `t_n^r` injects
`R_{n,s}` into `R_{n,r+s}`. The coefficient sequence defining the printed Bockstein has
`r = s = 1`. -/
theorem stageDivisor_injective (p : Nat.Primes) (n r s : ℕ) :
    Function.Injective (stageDivisor p n r s) := by
  apply (injective_iff_map_eq_zero (stageDivisor p n r s)).mpr
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  let t := (cycl n).map (algebraMap ℤ (localInts p))
  have hmem : t ^ r * f ∈ localStageIdeal p n (r + s) :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((asce333_stageDivisor_mk p n r s f).symm.trans hx)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (show t ^ r * f ∈ Ideal.span {t ^ (r + s)} from hmem)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  show f ∈ Ideal.span {t ^ s}
  refine Ideal.mem_span_singleton.mpr ⟨g, ?_⟩
  have ht : t.Monic := (Polynomial.cyclotomic.monic n ℤ).map _
  apply (ht.pow r).isRegular.left
  simpa only [pow_add, mul_assoc] using hg

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The image of multiplication by
`t_n^r` is the kernel of reduction from order `r+s` to order `r`. -/
theorem stageDivisor_reduction_exact (p : Nat.Primes) (n r s : ℕ) :
    Function.Exact (stageDivisor p n r s) (stageReduction p n r s) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  let t := (cycl n).map (algebraMap ℤ (localInts p))
  change Ideal.Quotient.mk (localStageIdeal p n r) f = (0 : _ ⧸ _) ↔ _
  constructor
  · intro hf
    have hmem : f ∈ Ideal.span {t ^ r} := Ideal.Quotient.eq_zero_iff_mem.mp hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨Ideal.Quotient.mk (localStageIdeal p n s) g, asce333_stageDivisor_mk p n r s g⟩
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : t ^ r * g - f ∈ Ideal.span {t ^ (r + s)} :=
      Ideal.Quotient.eq.mp ((asce333_stageDivisor_mk p n r s g).symm.trans hy)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
    rw [pow_add, mul_assoc] at hw
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    show f ∈ Ideal.span {t ^ r}
    exact Ideal.mem_span_singleton.mpr ⟨g - t ^ s * w, by rw [mul_sub, ← hw, sub_sub_cancel]⟩

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. Reduction from order `r+s` to
order `r` is surjective. -/
theorem stageReduction_surjective (p : Nat.Primes) (n r s : ℕ) :
    Function.Surjective (stageReduction p n r s) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk (localStageIdeal p n (r + s)) f, rfl⟩

/-- Reduction is linear for the two Habiro stage points. -/
theorem stageReduction_habiro_smul (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    (z : Habiro) (x : localStage p n (r + s)) :
    stageReduction p n r s (localStagePoint p n (r + s) z * x) =
      localStagePoint p n r z * stageReduction p n r s x := by
  rw [map_mul]
  exact congrArg (· * stageReduction p n r s x) (DFunLike.congr_fun (stageReduction_point p n r s) z)

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The coefficient extension as a
short complex of Habiro modules using the actual points at the three stages. -/
@[expose] def stageScalarSequence (p : Nat.Primes) (n r s : ℕ) [NeZero n] :
    ShortComplex (ModuleCat.{0} Habiro) :=
  ShortComplex.mk
    (ModuleCat.ofHom (X := M[p,n,s]) (Y := M[p,n,r+s])
      { toFun := stageDivisor p n r s
        map_add' := map_add (stageDivisor p n r s)
        map_smul' := fun z x => stageDivisor_habiro_smul p n r s z x })
    (ModuleCat.ofHom (X := M[p,n,r+s]) (Y := M[p,n,r])
      { toFun := stageReduction p n r s
        map_add' := map_add (stageReduction p n r s)
        map_smul' := fun z x => stageReduction_habiro_smul p n r s z x })
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (stageDivisor_reduction_exact p n r s _).2 ⟨x, rfl⟩)

/-- On elements the two Habiro-linear maps are multiplication by `t_n^r` and reduction. -/
theorem stageScalarSequence_apply (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    (x : M[p,n,s]) (y : M[p,n,r+s]) :
    (stageScalarSequence p n r s).f x = stageDivisor p n r s x ∧
      (stageScalarSequence p n r s).g y = stageReduction p n r s y :=
  ⟨by rfl, by rfl⟩

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The coefficient extension
`0 → R_{n,s} →^{t_n^r} R_{n,r+s} → R_{n,r} → 0` is short exact over the Habiro ring. -/
theorem stageScalarSequence_shortExact (p : Nat.Primes) (n r s : ℕ) [NeZero n] :
    (stageScalarSequence p n r s).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (stageDivisor_reduction_exact p n r s)
    (stageDivisor_injective p n r s) (stageReduction_surjective p n r s)

end Scalars

/-! ### Reduction in (I.3.1.5.3) -/

/-- Paper: Complete Proposition I.3.1.5.1, p. 82. Derived reduction in two steps identifies
canonically with direct reduction, using the equality of the two points. -/
def stageReductionCompIso (p : Nat.Primes) (n r s : ℕ) [NeZero n] :
    F[p,n,r+s] ⋙ (BC (stageReduction p n r s)).functor ≅ F[p,n,r] :=
  derivedExtensionScalarsCompIso (localStagePoint p n (r + s)) (stageReduction p n r s) ≪≫
    eqToIso (congrArg (fun g => (BC g).functor) (stageReduction_point p n r s))

/-- The reduction isomorphism is derived associativity transported along the point equality. -/
theorem stageReductionCompIso_def (p : Nat.Primes) (n r s : ℕ) [NeZero n] :
    stageReductionCompIso p n r s =
      derivedExtensionScalarsCompIso (localStagePoint p n (r + s)) (stageReduction p n r s) ≪≫
        eqToIso (congrArg (fun g => (BC g).functor) (stageReduction_point p n r s)) := by rfl

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, reduction clause. Further derived reduction
of each comparison in (I.3.1.5.3) agrees with the comparison at the lower stage. This includes
all reductions from order `r+s` to order `r` for positive `r,s`. -/
theorem stage_derived_reduction (p : Nat.Primes) (b n r s : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hr : 1 ≤ r) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) :
    let f := DerivedCategory.Q.map ((Original.extended ν).app A)
    let g := cyclotomicCompletionFunctor.map f
    let L := F[p,n,r+s] ⋙ (BC (stageReduction p n r s)).functor
    let e := (stageReductionCompIso p n r s).hom
    IsIso (L.map f) ∧ IsIso (F[p,n,r].map f) ∧
      IsIso (L.map g) ∧ IsIso (F[p,n,r].map g) ∧
      (L.map f ≫ e.app _ = e.app _ ≫ F[p,n,r].map f) ∧
      (L.map g ≫ e.app _ = e.app _ ≫ F[p,n,r].map g) := by
  dsimp only
  have hhigh := stage_derived p b (r + s) n hn (hs.trans (Nat.le_add_left s r)) ν A
  have hlow := stage_derived p b r n hn hr ν A
  let L := (BC (stageReduction p n r s)).functor
  exact ⟨@Functor.map_isIso _ _ _ _ _ _ L _ hhigh.1, hlow.1,
    @Functor.map_isIso _ _ _ _ _ _ L _ hhigh.2.1, hlow.2.1,
    (stageReductionCompIso p n r s).hom.naturality _,
    (stageReductionCompIso p n r s).hom.naturality _⟩

/-- At `p = n = 2`, the kernel of the reduction from order two to order one contains the
nonzero class `t_2 = 1+q`. -/
theorem stage_two_divisor_witness :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    stageDivisor p 2 1 1 1 ≠ 0 ∧ stageReduction p 2 1 1 (stageDivisor p 2 1 1 1) = 0 := by
  dsimp only
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have : IsDomain (localInts p) := IsLocalization.isDomain_localization (M := pComplement p) (by
    intro z hz
    rw [mem_pComplement_iff] at hz
    exact mem_nonZeroDivisors_of_ne_zero fun h => hz (h ▸ dvd_zero _))
  have hone : (1 : localStage p 2 1) ≠ 0 := by
    let t := (cycl 2).map (algebraMap ℤ (localInts p))
    intro h
    have hm : (1 : Polynomial (localInts p)) ∈ localStageIdeal p 2 1 :=
      Ideal.Quotient.eq_zero_iff_mem.mp h
    have hm' : (1 : Polynomial (localInts p)) ∈ Ideal.span {t} := by
      simpa only [localStageIdeal, pow_one] using hm
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hm'
    have hmonic : t.Monic := (Polynomial.cyclotomic.monic 2 ℤ).map _
    have hdeg : t.natDegree = 1 := by
      change ((Polynomial.cyclotomic 2 ℤ).map (algebraMap ℤ (localInts p))).natDegree = 1
      rw [Polynomial.map_cyclotomic, Polynomial.natDegree_cyclotomic]
      decide
    have hu' : u ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hu
      exact one_ne_zero hu
    have hd := hmonic.natDegree_mul' hu'
    rw [← hu, Polynomial.natDegree_one, hdeg] at hd
    omega
  refine ⟨?_, (stageDivisor_reduction_exact p 2 1 1 _).2 ⟨1, rfl⟩⟩
  intro h
  exact hone (stageDivisor_injective p 2 1 1 (h.trans (map_zero (stageDivisor p 2 1 1)).symm))

/-! ### The connecting map of the coefficient extension -/

section Connecting

local notation "C" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "N[" p "," n "," j "]" => (Functor.obj ι₀ M[p,n,j])
local notation "G[" p "," n "," j "]" =>
  (Functor.obj (Functor.flip (DerivedTensorProduct.tensor T)) N[p,n,j])

/-- Total tensoring with the stage module in degree zero agrees with termwise extension to
the stage followed by restriction to the Habiro ring. -/
def stageTensorComplexIso (p : Nat.Primes) (n j : ℕ) [NeZero n] (K : C) :
    (K ⊗ (CochainComplex.singleFunctor (ModuleCat Habiro) 0).obj M[p,n,j]) ≅
      ((U[p,n,j]).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars (localStagePoint p n j)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
  let e : ModuleCat.extendScalars (localStagePoint p n j) ⋙ U[p,n,j] ≅
      (curriedTensor (ModuleCat Habiro)).obj M[p,n,j] :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  HomologicalComplex.mapBifunctorSingleRightIso (curriedTensor (ModuleCat Habiro)) K M[p,n,j] ≪≫
    (NatIso.mapHomologicalComplex ((BraidedCategory.curriedBraidingNatIso
      (ModuleCat Habiro)).app M[p,n,j]).symm (ComplexShape.up ℤ)).app K ≪≫
    ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app K).symm

/-- The comparison uses the degree-zero tensor identification and the tensor symmetry to put
the coefficient module in the left slot of ordinary extension of scalars. -/
theorem stageTensorComplexIso_def (p : Nat.Primes) (n j : ℕ) [NeZero n] (K : C) :
    stageTensorComplexIso p n j K =
      let e : ModuleCat.extendScalars (localStagePoint p n j) ⋙ U[p,n,j] ≅
          (curriedTensor (ModuleCat Habiro)).obj M[p,n,j] :=
        NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
      HomologicalComplex.mapBifunctorSingleRightIso (curriedTensor (ModuleCat Habiro)) K M[p,n,j] ≪≫
        (NatIso.mapHomologicalComplex ((BraidedCategory.curriedBraidingNatIso
          (ModuleCat Habiro)).app M[p,n,j]).symm (ComplexShape.up ℤ)).app K ≪≫
        ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app K).symm := by rfl

open ModuleSystemRlimTensor DerivedCategory

local notation "B[" M "]" => (Functor.mapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ))
local notation "J[" M "]" => (Functor.obj (CochainComplex.singleFunctor (ModuleCat Habiro) 0) M)

/-! A family on resolving complexes determines a transformation on the derived category.
We also record its value on *any* such complex, using naturality for fractions. -/

private theorem asc348_descend (P : C → Prop)
    (hP : ∀ K, ∃ (L : C) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : D ⥤ D)
    (e : ∀ K, P K → (F.obj (Q.obj K) ⟶ G.obj (Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (Q.map f) ≫ e L hL = e K hK ≫ G.map (Q.map f)) :
    ∃! η : F ⟶ G, ∀ K hK, η.app (Q.obj K) = e K hK := by
  refine ⟨natTransOfResolutions P hP F G e he, fun K hK => ?_, fun η hη => ?_⟩
  · rw [natTransOfResolutions_app, ← map_comp_eq_of_resolutions P hP F G e he
      _ K (resolutionComplex_prop P hP _) hK (resolutionIso P hP (Q.obj K)).hom,
      ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · apply NatTrans.ext
    funext X
    rw [natTransOfResolutions_app, ← hη _ (resolutionComplex_prop P hP X),
      ← η.naturality, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

private theorem asc348_descendIso (F G : D ⥤ D)
    (e : ∀ K : C, K.KFlat → (F.obj (Q.obj K) ≅ G.obj (Q.obj K)))
    (he : ∀ (K L : C) (hK : K.KFlat) (hL : L.KFlat) (f : K ⟶ L),
      F.map (Q.map f) ≫ (e L hL).hom = (e K hK).hom ≫ G.map (Q.map f)) :
    ∃ η : F ≅ G, ∀ K hK, η.hom.app (Q.obj K) = (e K hK).hom := by
  have res (K : C) : ∃ (L : C) (s : L ⟶ K), L.KFlat ∧ QuasiIso s := by
    obtain ⟨L, s, hL, -, hs, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} K
    exact ⟨L, s, hL, hs⟩
  obtain ⟨η, hη, -⟩ := asc348_descend (fun K => K.KFlat) res F G (fun K h => (e K h).hom) he
  have hi (X : D) : IsIso (η.app X) := by
    let i := resolutionIso (fun K : C => K.KFlat) res X
    have h := η.naturality i.hom
    rw [hη _ (resolutionComplex_prop _ res X)] at h
    rw [(IsIso.eq_inv_comp _).mpr h]
    infer_instance
  have := NatIso.isIso_of_isIso_app η
  exact ⟨asIso η, hη⟩

/-- Descend the comparison in the coefficient variable first. For a K-flat left
factor, ordinary tensor already inverts quasi-isomorphisms in that variable. -/
private theorem asc348_tensor_left (K : C) (hK : K.KFlat) :
    ∃ e : Q ⋙ (T).tensor.obj (Q.obj K) ≅ TleftCochain K ⋙ Q,
      ∀ P hP, e.hom.app P = ((T).comparison K P hK hP).hom := by
  let W := HomologicalComplex.quasiIso (ModuleCat.{0} Habiro) (.up ℤ)
  have hi : W.IsInvertedBy (TleftCochain K ⋙ Q) :=
    fun _ _ g hg => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (quasiIso_tleftCochain_map_of_kFlat K hK g hg)
  let L := Localization.lift (TleftCochain K ⋙ Q) hi Q
  let c : Q ⋙ L ≅ TleftCochain K ⋙ Q := Localization.fac _ hi Q
  let a := fun P hP => (T).comparison K P hK hP ≪≫ (c.app P).symm
  have ha (P R : C) (hP : P.KFlat) (hR : R.KFlat) (f : P ⟶ R) :
      ((T).tensor.obj (Q.obj K)).map (Q.map f) ≫ (a R hR).hom =
        (a P hP).hom ≫ L.map (Q.map f) := by
    have h := (T).comparison_naturality (𝟙 K) f hK hK hP hR
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    change _ ≫ ((T).comparison K R hK hR).hom ≫ c.inv.app R =
      (((T).comparison K P hK hP).hom ≫ c.inv.app P) ≫ _
    erw [reassoc_of% h, Category.assoc]
    exact congrArg (((T).comparison K P hK hP).hom ≫ ·) (c.inv.naturality f)
  obtain ⟨u, hu⟩ := asc348_descendIso _ L a ha
  refine ⟨Functor.isoWhiskerLeft Q u ≪≫ c, fun P hP => ?_⟩
  change u.hom.app (Q.obj P) ≫ c.hom.app P = _
  rw [hu P hP]
  change (((T).comparison K P hK hP).hom ≫ c.inv.app P) ≫ c.hom.app P = _
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- On K-flat complexes the fibre has a canonical termwise model, with coefficients
placed on the left in accordance with `ModuleCat.extendScalars`. -/
@[expose] def stageFibreModelIso (p : Nat.Primes) (n j : ℕ) [NeZero n] (K : C) (hK : K.KFlat) :
    F₀[p,n,j].obj (Q.obj K) ≅ Q.obj (B[M[p,n,j]].obj K) :=
  let u := localStagePoint p n j
  let E := (ModuleCat.extendScalars u).mapHomologicalComplex (.up ℤ)
  have := (BC u).comparison_isIso_of_kFlat K hK
  (U[p,n,j]).mapDerivedCategory.mapIso (asIso ((BC u).comparison.app K)) ≪≫
    (U[p,n,j]).mapDerivedCategoryFactors.app (E.obj K)

private theorem asc348_model_nat (p : Nat.Primes) (n j : ℕ) [NeZero n]
    (K L : C) (hK : K.KFlat) (hL : L.KFlat) (f : K ⟶ L) :
    F₀[p,n,j].map (Q.map f) ≫ (stageFibreModelIso p n j L hL).hom =
      (stageFibreModelIso p n j K hK).hom ≫ Q.map (B[M[p,n,j]].map f) := by
  let u := localStagePoint p n j
  let E := (ModuleCat.extendScalars u).mapHomologicalComplex (.up ℤ)
  let V := (U[p,n,j]).mapDerivedCategory
  have hn : F[p,n,j].map (Q.map f) ≫ (BC u).comparison.app L =
      (BC u).comparison.app K ≫ Q.map (E.map f) := (BC u).comparison.naturality f
  let c := (U[p,n,j]).mapDerivedCategoryFactors.hom
  change V.map (F[p,n,j].map (Q.map f)) ≫ V.map ((BC u).comparison.app L) ≫ c.app (E.obj L) =
    (V.map ((BC u).comparison.app K) ≫ c.app (E.obj K)) ≫ _
  erw [← V.map_comp_assoc, hn, V.map_comp, Category.assoc, Category.assoc]
  exact congrArg (V.map ((BC u).comparison.app K) ≫ ·) (c.naturality (E.map f))

private theorem asc348_single_nat (p : Nat.Primes) (n j : ℕ) [NeZero n]
    {K L : C} (f : K ⟶ L) :
    (f ▷ J[M[p,n,j]]) ≫ (stageTensorComplexIso p n j L).hom =
      (stageTensorComplexIso p n j K).hom ≫ B[M[p,n,j]].map f := by
  let A := curriedTensor (ModuleCat.{0} Habiro)
  let m := M[p,n,j]
  let e : ModuleCat.extendScalars (localStagePoint p n j) ⋙ U[p,n,j] ≅ A.obj m :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  let w := NatIso.mapHomologicalComplex
    ((BraidedCategory.curriedBraidingNatIso (ModuleCat Habiro)).app m).symm (.up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso e (.up ℤ)).symm
  have h : f ▷ J[m] ≫ (HomologicalComplex.mapBifunctorSingleRightIso A L m).hom =
      (HomologicalComplex.mapBifunctorSingleRightIso A K m).hom ≫
        ((A.flip.obj m).mapHomologicalComplex (.up ℤ)).map f :=
    HomologicalComplex.mapBifunctorSingleRightIso_hom_naturality A K m f
  let c := fun X : C => (HomologicalComplex.mapBifunctorSingleRightIso A X m).hom
  change f ▷ J[m] ≫ c L ≫ w.hom.app L = (c K ≫ w.hom.app K) ≫ _
  calc
    _ = (c K ≫ ((A.flip.obj m).mapHomologicalComplex (.up ℤ)).map f) ≫ w.hom.app L :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ w.hom.app L) h)
    _ = c K ≫ w.hom.app K ≫ _ :=
      (Category.assoc _ _ _).trans (congrArg (c K ≫ ·) (w.hom.naturality f))
    _ = _ := (Category.assoc _ _ _).symm

/-- To check naturality in the other variable, resolve the coefficient complex
and cancel the induced isomorphism. -/
private theorem asc348_tensor_nat {K L : C} (hK : K.KFlat) (hL : L.KFlat)
    (f : K ⟶ L) (X : C) :
    ((T).tensor.map (Q.map f)).app (Q.obj X) ≫
        (asc348_tensor_left L hL).choose.hom.app X =
      (asc348_tensor_left K hK).choose.hom.app X ≫ Q.map (f ▷ X) := by
  obtain ⟨P, g, hP, -, hg, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} X
  have hc := (T).comparison_naturality f (𝟙 P) hK hL hP hP
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at hc
  let a := (asc348_tensor_left K hK).choose.hom
  let b := (asc348_tensor_left L hL).choose.hom
  have ha := a.naturality g
  have hb := b.naturality g
  dsimp only [Functor.comp_map] at ha hb
  erw [(asc348_tensor_left K hK).choose_spec P hP] at ha
  erw [(asc348_tensor_left L hL).choose_spec P hP] at hb
  apply (cancel_epi (((T).tensor.obj (Q.obj K)).map (Q.map g))).mp
  erw [NatTrans.naturality_assoc, hb, ← Category.assoc, hc, ← Category.assoc, ha,
    Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp]
  exact congrArg (((T).comparison K P hK hP).hom ≫ ·)
    (congrArg Q.map (whisker_exchange f g).symm)

private def asc348_tensor_model (p : Nat.Primes) (n j : ℕ) [NeZero n] (K : C) (hK : K.KFlat) :
    G[p,n,j].obj (Q.obj K) ≅ F₀[p,n,j].obj (Q.obj K) :=
  (asc348_tensor_left K hK).choose.app J[M[p,n,j]] ≪≫
    Q.mapIso (stageTensorComplexIso p n j K) ≪≫ (stageFibreModelIso p n j K hK).symm

private theorem asc348_tensor_model_nat (p : Nat.Primes) (n j : ℕ) [NeZero n]
    (K L : C) (hK : K.KFlat) (hL : L.KFlat) (f : K ⟶ L) :
    G[p,n,j].map (Q.map f) ≫ (asc348_tensor_model p n j L hL).hom =
      (asc348_tensor_model p n j K hK).hom ≫ F₀[p,n,j].map (Q.map f) := by
  let X := J[M[p,n,j]]
  apply (cancel_mono (stageFibreModelIso p n j L hL).hom).mp
  rw [Category.assoc, Category.assoc, asc348_model_nat p n j K L hK hL f]
  change (((T).tensor.map (Q.map f)).app (Q.obj X)) ≫
      ((asc348_tensor_left L hL).choose.hom.app X ≫
        Q.map (stageTensorComplexIso p n j L).hom ≫ (stageFibreModelIso p n j L hL).inv) ≫ _ =
    ((asc348_tensor_left K hK).choose.hom.app X ≫
        Q.map (stageTensorComplexIso p n j K).hom ≫ (stageFibreModelIso p n j K hK).inv) ≫ _
  erw [Category.assoc, Category.assoc _ (stageFibreModelIso p n j L hL).inv, Iso.inv_hom_id,
    Category.comp_id, Category.assoc _ _ ((stageFibreModelIso p n j K hK).hom ≫ _),
    Category.assoc, Iso.inv_hom_id_assoc]
  erw [reassoc_of% asc348_tensor_nat hK hL f X, Category.assoc, ← Q.map_comp,
    asc348_single_nat, Q.map_comp]
  rfl

/-- On K-flat models the natural comparison with restricted derived extension agrees with
the derived tensor comparison followed by ordinary extension and restriction of scalars. -/
theorem stageRestrictedTensorIso_exists (p : Nat.Primes) (n j : ℕ) [NeZero n] :
    ∃ e : G[p,n,j] ≅ F₀[p,n,j],
      ∀ (K P : C) (hK : K.KFlat) (hP : P.KFlat)
        (f : P ⟶ (CochainComplex.singleFunctor (ModuleCat Habiro) 0).obj M[p,n,j]), QuasiIso f →
        let u := localStagePoint p n j
        let E := (ModuleCat.extendScalars u).mapHomologicalComplex (ComplexShape.up ℤ)
        ((T).tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map f) ≫
            e.hom.app (DerivedCategory.Q.obj K) ≫
            (U[p,n,j]).mapDerivedCategory.map ((BC u).comparison.app K) ≫
            (U[p,n,j]).mapDerivedCategoryFactors.hom.app (E.obj K) =
          ((T).comparison K P hK hP).hom ≫
            DerivedCategory.Q.map ((TleftCochain K).map f) ≫
            DerivedCategory.Q.map (stageTensorComplexIso p n j K).hom := by
  obtain ⟨e, he⟩ := asc348_descendIso G[p,n,j] F₀[p,n,j]
    (asc348_tensor_model p n j) (asc348_tensor_model_nat p n j)
  refine ⟨e, fun K P hK hP f _ => ?_⟩
  dsimp only
  erw [he K hK]
  have h := (asc348_tensor_left K hK).choose.hom.naturality f
  erw [(asc348_tensor_left K hK).choose_spec P hP] at h
  let a := stageFibreModelIso p n j K hK
  change _ ≫ ((asc348_tensor_left K hK).choose.hom.app J[M[p,n,j]] ≫
    Q.map (stageTensorComplexIso p n j K).hom ≫ a.inv) ≫ a.hom = _
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, h, Category.assoc]
  rfl

/-- The derived tensor product with the stage, viewed as a Habiro module, identifies with
derived extension to that stage followed by restriction of scalars. The identification descends
from the ordinary tensor product on K-flat complexes. -/
def stageRestrictedTensorIso (p : Nat.Primes) (n j : ℕ) [NeZero n] :
    G[p,n,j] ≅ F₀[p,n,j] :=
  (stageRestrictedTensorIso_exists p n j).choose

/-- The comparison is the isomorphism characterized by its K-flat calculation. -/
theorem stageRestrictedTensorIso_def (p : Nat.Primes) (n j : ℕ) [NeZero n] :
    stageRestrictedTensorIso p n j = (stageRestrictedTensorIso_exists p n j).choose := by rfl

/-! ### The Bockstein on flat resolutions

We tensor term by term, putting the coefficient on the left as for extension of
scalars. Degreewise flatness gives a short exact sequence. K-flatness identifies
its outer terms with the required derived fibres. -/

/-- The covariant action on coefficients of the degreewise tensor product. -/
@[expose] def stageTensorMap {M N : ModuleCat.{0} Habiro} (f : M ⟶ N) : B[M] ⟶ B[N] :=
  NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat Habiro)).map f) (.up ℤ)

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The coefficient extension tensored
degreewise with a cochain complex. The maps act on the coefficient factor alone. -/
@[expose] def stageTensorSequence (p : Nat.Primes) (n r s : ℕ) [NeZero n] (K : C) :
    ShortComplex C :=
  let W := stageScalarSequence p n r s
  ShortComplex.mk ((stageTensorMap W.f).app K) ((stageTensorMap W.g).app K) (by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((tensorRight (K.X i)).map_comp W.f W.g).symm.trans
      (by rw [W.zero, Functor.map_zero]; rfl))

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The coefficient sequence remains
short exact after tensoring with a complex of flat modules. -/
theorem stageTensorSequence_shortExact (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    (K : C) (h : ∀ i, Module.Flat Habiro (K.X i)) :
    (stageTensorSequence p n r s K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have := h i
  let W := stageScalarSequence p n r s
  have hW := stageScalarSequence_shortExact p n r s
  apply ModuleCat.shortComplex_shortExact
  · exact Module.Flat.rTensor_exact (K.X i : Type)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact W).mp hW.exact)
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := (K.X i : Type))
      W.f.hom hW.moduleCat_injective_f
  · exact LinearMap.rTensor_surjective _ hW.moduleCat_surjective_g

private theorem asc348_delta_nat (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    (K L : C) (hK : ∀ i, Module.Flat Habiro (K.X i)) (hL : ∀ i, Module.Flat Habiro (L.X i))
    (f : K ⟶ L) :
    Q.map (B[M[p,n,r]].map f) ≫ triangleOfSESδ (stageTensorSequence_shortExact p n r s L hL) =
      triangleOfSESδ (stageTensorSequence_shortExact p n r s K hK) ≫
        (Q.map (B[M[p,n,s]].map f))⟦(1 : ℤ)⟧' := by
  let W := stageScalarSequence p n r s
  let g : stageTensorSequence p n r s K ⟶ stageTensorSequence p n r s L :=
    ShortComplex.homMk (B[M[p,n,s]].map f) (B[M[p,n,r+s]].map f) (B[M[p,n,r]].map f)
      ((stageTensorMap W.f).naturality f) ((stageTensorMap W.g).naturality f)
  exact (triangleOfSESδ_naturality (stageTensorSequence_shortExact p n r s K hK)
    (stageTensorSequence_shortExact p n r s L hL) g).symm

private theorem asc348_transport {X Y X' Y' A B A' B' : D}
    (a : X ≅ A) (b : Y ≅ B) (a' : X' ≅ A') (b' : Y' ≅ B')
    {f : X ⟶ X'} {g : Y ⟶ Y'} {u : A ⟶ A'} {v : B ⟶ B'}
    {d : A ⟶ B⟦(1 : ℤ)⟧} {d' : A' ⟶ B'⟦(1 : ℤ)⟧}
    (ha : f ≫ a'.hom = a.hom ≫ u) (hb : g ≫ b'.hom = b.hom ≫ v)
    (hd : u ≫ d' = d ≫ v⟦(1 : ℤ)⟧') :
    f ≫ a'.hom ≫ d' ≫ b'.inv⟦(1 : ℤ)⟧' =
      (a.hom ≫ d ≫ b.inv⟦(1 : ℤ)⟧') ≫ g⟦(1 : ℤ)⟧' := by
  have h : b.inv ≫ g = v ≫ b'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% ha, reassoc_of% hd, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← h, Functor.map_comp]

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The connecting maps of the
tensored short exact sequences descend uniquely to the derived category. Their value on every
degreewise flat K-flat model is the boundary transported by the fibre comparisons. -/
theorem stageConnecting_existsUnique (p : Nat.Primes) (n r s : ℕ) [NeZero n] :
    ∃! δ : F₀[p,n,r] ⟶ F₀[p,n,s] ⋙ shiftFunctor D (1 : ℤ),
      ∀ (K : C) (hK : K.KFlat) (h : ∀ i, Module.Flat Habiro (K.X i)),
        δ.app (Q.obj K) = (stageFibreModelIso p n r K hK).hom ≫
          triangleOfSESδ (stageTensorSequence_shortExact p n r s K h) ≫
          (stageFibreModelIso p n s K hK).inv⟦(1 : ℤ)⟧' := by
  let P (K : C) := K.KFlat ∧ ∀ i, Module.Flat Habiro (K.X i)
  have res (K : C) : ∃ (L : C) (f : L ⟶ K), P L ∧ QuasiIso f := by
    obtain ⟨L, f, hL, h, hf, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} K
    exact ⟨L, f, ⟨hL, h⟩, hf⟩
  let d (K : C) (h : P K) := (stageFibreModelIso p n r K h.1).hom ≫
    triangleOfSESδ (stageTensorSequence_shortExact p n r s K h.2) ≫
    (stageFibreModelIso p n s K h.1).inv⟦(1 : ℤ)⟧'
  obtain ⟨δ, hδ, hu⟩ := asc348_descend P res F₀[p,n,r] (F₀[p,n,s] ⋙ shiftFunctor D (1 : ℤ)) d
    (fun K L hK hL f => asc348_transport
      (stageFibreModelIso p n r K hK.1) (stageFibreModelIso p n s K hK.1)
      (stageFibreModelIso p n r L hL.1) (stageFibreModelIso p n s L hL.1)
      (asc348_model_nat p n r K L hK.1 hL.1 f) (asc348_model_nat p n s K L hK.1 hL.1 f)
      (asc348_delta_nat p n r s K L hK.2 hL.2 f))
  exact ⟨δ, fun K hK h => hδ K ⟨hK, h⟩, fun ε hε => hu ε (fun K h => hε K h.1 h.2)⟩

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. The derived connecting
morphism of the coefficient sequence, computed on flat resolutions. At `r = s = 1`
it gives the printed `t_n`-Bockstein. -/
def stageConnecting (p : Nat.Primes) (n r s : ℕ) [NeZero n] (K : D) :
    F₀[p,n,r].obj K ⟶ (F₀[p,n,s].obj K)⟦(1 : ℤ)⟧ :=
  (stageConnecting_existsUnique p n r s).exists.choose.app K

/-- The connecting morphism is the component of the descended transformation. -/
theorem stageConnecting_def (p : Nat.Primes) (n r s : ℕ) [NeZero n] (K : D) :
    stageConnecting p n r s K = (stageConnecting_existsUnique p n r s).exists.choose.app K := by rfl

/-- Compute the derived boundary using any degreewise flat K-flat model. -/
theorem stageConnecting_model (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    (K : C) (hK : K.KFlat) (h : ∀ i, Module.Flat Habiro (K.X i)) :
    stageConnecting p n r s (Q.obj K) = (stageFibreModelIso p n r K hK).hom ≫
      triangleOfSESδ (stageTensorSequence_shortExact p n r s K h) ≫
      (stageFibreModelIso p n s K hK).inv⟦(1 : ℤ)⟧' :=
  (stageConnecting_existsUnique p n r s).exists.choose_spec K hK h

/-- Naturality of the boundary for arbitrary morphisms in the derived category. -/
theorem stageConnecting_naturality (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    {K L : D} (f : K ⟶ L) :
    F₀[p,n,r].map f ≫ stageConnecting p n r s L =
      stageConnecting p n r s K ≫ (F₀[p,n,s].map f)⟦(1 : ℤ)⟧' :=
  (stageConnecting_existsUnique p n r s).exists.choose.naturality f

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, Bockstein clause. The comparison arrows
in both lines of (I.3.1.5.3) intertwine the connecting morphism of
`0 → R_{n,1} →^{t_n} R_{n,2} → R_{n,1} → 0`. Applying cohomology gives compatibility
with the `t_n`-Bockstein in every degree. -/
theorem stage_derived_bockstein (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (ν : Enlargement) (A : SmoothZ) :
    let f := DerivedCategory.Q.map ((Original.extended ν).app A)
    let g := cyclotomicCompletionFunctor.map f
    let F₁ := F₀[p,n,1]
    let δ := stageConnecting p n 1 1
    IsIso (F[p,n,1].map f) ∧ IsIso (F[p,n,1].map g) ∧
      (F₁.map f ≫ δ _ = δ _ ≫ (F₁.map f)⟦(1 : ℤ)⟧') ∧
      (F₁.map g ≫ δ _ = δ _ ≫ (F₁.map g)⟦(1 : ℤ)⟧') := by
  have h := stage_derived p b 1 n hn le_rfl ν A
  exact ⟨h.1, h.2.1, stageConnecting_naturality p n 1 1 _,
    stageConnecting_naturality p n 1 1 _⟩

/-- Paper: Complete Proposition I.3.1.5.1, p. 82. On cohomology the two comparisons commute
with the Bockstein from degree `i` to degree `i+1`. -/
theorem stage_derived_bockstein_cohomology (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (ν : Enlargement) (A : SmoothZ) (i : ℤ) :
    let f := F₀[p,n,1].map (DerivedCategory.Q.map ((Original.extended ν).app A))
    let g := F₀[p,n,1].map (cyclotomicCompletionFunctor.map
      (DerivedCategory.Q.map ((Original.extended ν).app A)))
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 0
    let β := fun K => H.shiftMap (stageConnecting p n 1 1 K) i (i + 1) (Int.add_comm 1 i)
    ((H.shift i).map f ≫ β _ = β _ ≫ (H.shift (i + 1)).map f) ∧
      ((H.shift i).map g ≫ β _ = β _ ≫ (H.shift (i + 1)).map g) := by
  have h := stage_derived_bockstein p b n hn ν A
  dsimp only
  constructor
  · rw [← Functor.shiftMap_comp', ← Functor.shiftMap_comp, h.2.2.1]
  · rw [← Functor.shiftMap_comp', ← Functor.shiftMap_comp, h.2.2.2]

section Line

open scoped TensorProduct ChangeOfRings
open HomologicalComplex

local notation "H₀" => (DerivedCategory.homologyFunctor (ModuleCat Habiro) 0)
local notation "t₂" => (algebraMap S Habiro (cycl 2))
local notation "Eₗ" => (HomologicalComplex.extend (totalComplex habiroData lineZ)
  ComplexShape.embeddingUpNat)

/-- Exactness at the first cohomology of the left term detects a vanishing boundary. -/
private theorem asc348_mono_of_zero {W : ShortComplex C} (hW : W.ShortExact)
    (h : (H₀).shiftMap (triangleOfSESδ hW) 0 1 (Int.add_zero 1) = 0) :
    Mono (homologyMap W.f 1) := by
  have hm : Mono ((DerivedCategory.homologyFunctor (ModuleCat Habiro) 1).map (Q.map W.f)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      (triangleOfSES hW) (triangleOfSES_distinguished hW) 0 1 rfl).mpr h
  have hc := DerivedCategory.homologyFunctorFactors_hom_naturality W.f 1
  rw [((homologyFunctorFactors (ModuleCat Habiro) 1).app W.X₁).eq_inv_comp.mpr hc.symm]
  infer_instance

private theorem asc348_cancel_shift {A B X Y : D} (u : A ⟶ X) (v : B ⟶ Y) [IsIso u] [IsIso v]
    (δ : A ⟶ B⟦(1 : ℤ)⟧) (δ' : X ⟶ Y⟦(1 : ℤ)⟧)
    (eq : u ≫ δ' = δ ≫ v⟦(1 : ℤ)⟧')
    (h : (H₀).shiftMap δ' 0 1 (Int.add_zero 1) = 0) :
    (H₀).shiftMap δ 0 1 (Int.add_zero 1) = 0 := by
  apply (cancel_mono (((H₀).shift 1).map v)).mp
  rw [← Functor.shiftMap_comp, ← eq, Functor.shiftMap_comp', h, comp_zero, zero_comp]

private theorem asc348_stage_mono (p : Nat.Primes) (P : C) (hP : P.KFlat)
    (hflat : ∀ i, Module.Flat Habiro (P.X i))
    (h : (H₀).shiftMap (stageConnecting p 2 1 1 (Q.obj P)) 0 1 (Int.add_zero 1) = 0) :
    Mono (homologyMap (stageTensorSequence p 2 1 1 P).f 1) := by
  rw [stageConnecting_model p 2 1 1 P hP hflat] at h
  let e := stageFibreModelIso p 2 1 P hP
  let w := stageTensorSequence_shortExact p 2 1 1 P hflat
  apply asc348_mono_of_zero w
  exact asc348_cancel_shift e.inv e.inv (triangleOfSESδ w) _ (by
    erw [Iso.inv_hom_id_assoc]
    rfl) h

/-- Inserting a coefficient into the left tensor factor is a chain map. -/
private def asc348_insert (P : C) (M : ModuleCat.{0} Habiro) (x : M) :
    P ⟶ B[M].obj P where
  f i := ModuleCat.ofHom (TensorProduct.mk Habiro M (P.X i) x)
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    rfl

private theorem asc348_insert_divisor (p : Nat.Primes) (P : C) :
    asc348_insert P M[p,2,1] (1 : localStage p 2 1) ≫ (stageTensorSequence p 2 1 1 P).f =
      t₂ • asc348_insert P M[p,2,2] (1 : localStage p 2 2) := by
  have ht : (stageScalarSequence p 2 1 1).f (1 : localStage p 2 1) =
      t₂ • (show M[p,2,2] from (1 : localStage p 2 2)) := by
    change stageDivisor p 2 1 1 1 = localStagePoint p 2 2 t₂ * 1
    rw [stageDivisor_one, pow_one, localStagePoint_algebraMap, mul_one]
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change ((stageScalarSequence p 2 1 1).f (1 : localStage p 2 1)) ⊗ₜ[Habiro] y =
    t₂ • ((show M[p,2,2] from (1 : localStage p 2 2)) ⊗ₜ[Habiro] y)
  rw [ht, TensorProduct.smul_tmul']
  rfl

/-- If the divisor is injective on first cohomology, all classes killed by the
divisor have zero image at the first stage. -/
private theorem asc348_kill (p : Nat.Primes) (P : C)
    (hm : Mono (homologyMap (stageTensorSequence p 2 1 1 P).f 1))
    (z : P.homology 1) (hz : t₂ • z = 0) :
    homologyMap (asc348_insert P M[p,2,1] (1 : localStage p 2 1)) 1 z = 0 := by
  let u := asc348_insert P M[p,2,2] (1 : localStage p 2 2)
  have h : homologyMap (t₂ • u) 1 = t₂ • homologyMap u 1 :=
    ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ (1 : ℤ)).map u) t₂
  apply (ModuleCat.mono_iff_injective _).mp hm
  erw [map_zero, ← ModuleCat.comp_apply, ← homologyMap_comp, asc348_insert_divisor, h]
  exact (map_smul (homologyMap u 1).hom t₂ z).symm.trans
    ((congrArg (homologyMap u 1).hom hz).trans (map_zero _))

local notation "O[" p "]" => (ModuleCat.RestrictScalars.obj' (localPoint p 2)
  (ModuleCat.of (localCycl p 2) (localCycl p 2)))
local notation "GO[" p "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localPoint p 2)) (ComplexShape.up ℤ))

private theorem asc348_coeff (p : Nat.Primes) :
    ∃ v : M[p,2,1] ⟶ O[p], v (1 : localStage p 2 1) = (1 : localCycl p 2) := by
  obtain ⟨e, he⟩ := stage_one_point p 2
  refine ⟨ModuleCat.ofHom (X := M[p,2,1]) (Y := O[p])
    { toFun := e, map_add' := map_add e, map_smul' := ?_ }, map_one e⟩
  intro a b
  let x : localStage p 2 1 := b
  change e (localStagePoint p 2 1 a * x) = localPoint p 2 a * e x
  rw [map_mul]
  exact congrArg (· * e x) (RingHom.congr_fun he a)

private theorem asc348_vanish (p : Nat.Primes) {P K : C} (q : P ⟶ K) [QuasiIso q]
    (hm : Mono (homologyMap (stageTensorSequence p 2 1 1 P).f 1))
    (z : K.homology 1) (hz : t₂ • z = 0) :
    homologyMap (asc348_insert K O[p] (1 : localCycl p 2)) 1 z = 0 := by
  obtain ⟨v, hv⟩ := asc348_coeff p
  let a := asc348_insert P M[p,2,1] (1 : localStage p 2 1)
  let b := asc348_insert K O[p] (1 : localCycl p 2)
  let c := (stageTensorMap v).app P ≫ B[O[p]].map q
  have he : q ≫ b = a ≫ c := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change (show O[p] from (1 : localCycl p 2)) ⊗ₜ[Habiro] q.f i y =
      v (1 : localStage p 2 1) ⊗ₜ[Habiro] q.f i y
    rw [hv]
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap q 1)).mp inferInstance z
  have hw : t₂ • w = 0 := by
    apply (ModuleCat.mono_iff_injective (homologyMap q 1)).mp inferInstance
    rw [map_smul, hz, map_zero]
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, he, homologyMap_comp, ModuleCat.comp_apply,
    asc348_kill p P hm w hw, map_zero]

/-- A divided differential represents a class annihilated by the divisor. Its image
at the cyclotomic point can therefore be tested by the stage-one inclusion. -/
private theorem asc348_divided (p : Nat.Primes) {P K : C} (q : P ⟶ K) [QuasiIso q]
    (hm : Mono (homologyMap (stageTensorSequence p 2 1 1 P).f 1))
    (hK : ∀ i, IsSMulRegular (K.X i) t₂) (x : decalageCycles t₂ K 0)
    (z : (GO[p].obj K).cycles 1)
    (hz : (GO[p].obj K).iCycles 1 z =
      (1 : localCycl p 2) ⊗ₜ[Habiro, localPoint p 2] (decalageD t₂ K hK 0 x).val) :
    (GO[p].obj K).homologyπ 1 z = 0 := by
  let y := decalageDiv t₂ K hK 0 x
  have hy : K.d 1 2 y = 0 := d_decalageDiv t₂ K hK 0 x
  let w : K.cycles 1 := K.cyclesMk y 2 (by simp) hy
  have hw : K.iCycles 1 w = y := K.i_cyclesMk y 2 (by simp) hy
  have ht : t₂ • K.homologyπ 1 w = 0 := by
    rw [← map_smul, CochainComplex.KFlat.homologyπ_eq_zero_iff]
    refine ⟨x.val, ?_⟩
    rw [map_smul, hw]
    exact (smul_decalageDiv t₂ K hK 0 x).symm
  have h := asc348_vanish p q hm _ ht
  obtain ⟨u, hu⟩ := (CochainComplex.KFlat.homologyMap_eq_zero_iff _ 1 _ w rfl).mp h
  apply (CochainComplex.KFlat.homologyπ_eq_zero_iff _ _ _).mpr
  refine ⟨u, ?_⟩
  rw [hz]
  rw [hw] at hu
  exact hu

private theorem asc348_bockstein_zero (p : Nat.Primes) {P K : C} (q : P ⟶ K) [QuasiIso q]
    (hm : Mono (homologyMap (stageTensorSequence p 2 1 1 P).f 1))
    (hK : ∀ i, IsSMulRegular (K.X i) t₂)
    (ρ : (GO[p].obj (bockstein t₂ K hK)).X 1 ≅ (GO[p].obj K).homology 1)
    (hρ : ∀ x : decalageCycles t₂ K 1,
      ∃ z : (GO[p].obj K).cycles 1,
        (GO[p].obj K).iCycles 1 z = (1 : localCycl p 2) ⊗ₜ[Habiro, localPoint p 2] x.val ∧
        ρ.hom ((1 : localCycl p 2) ⊗ₜ[Habiro, localPoint p 2]
          (Submodule.Quotient.mk (p := bocksteinRel t₂ K 1) x)) =
            (GO[p].obj K).homologyπ 1 z) :
    (GO[p].obj (bockstein t₂ K hK)).d 0 1 = 0 := by
  let W := bockstein t₂ K hK
  change (ModuleCat.extendScalars (localPoint p 2)).map (W.d 0 1) = 0
  apply ModuleCat.ExtendScalars.hom_ext
  intro a
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t₂ K 0) a
  obtain ⟨z, hz, he⟩ := hρ (decalageD t₂ K hK 0 x)
  have hd : W.d 0 1 a =
      Submodule.Quotient.mk (p := bocksteinRel t₂ K 1) (decalageD t₂ K hK 0 x) := by
    exact (congrArg (W.d 0 1).hom hx.symm).trans (bockstein_d_mk t₂ K hK 0 x)
  erw [ModuleCat.ExtendScalars.map_tmul (localPoint p 2) (W.d 0 1) 1 a, hd]
  apply (ModuleCat.mono_iff_injective ρ.hom).mp inferInstance
  erw [he, asc348_divided p q hm hK x z hz]
  exact (map_zero ρ.hom.hom).symm

private theorem asc348_deRham_ne (R : Type) [CommRing R] [Nontrivial R] :
    (deRhamComplexOver R lineZ).d 0 1 ≠ 0 := by
  let A := TensorProduct ℤ R (Polynomial ℤ)
  intro h
  have hs : Subsingleton (KaehlerDifferential R A) := by
    suffices (⊤ : Submodule A (KaehlerDifferential R A)) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun y => this trivial
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hd := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := R) (B := A) 0
      (fun _ => a)
    change (KaehlerDifferential.deRhamComplex R A).d 0 (0 + 1) = 0 at h
    erw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at hd
    have he := congrArg (exteriorPower.oneEquiv A (KaehlerDifferential R A)) hd.symm
    erw [exteriorPower.oneEquiv_ιMulti] at he
    exact he.trans (exteriorPower.oneEquiv A (KaehlerDifferential R A)).map_zero
  have : Algebra.FormallyUnramified R A := ⟨hs⟩
  have hu : Algebra.FormallyUnramified R (Polynomial R) :=
    Algebra.FormallyUnramified.of_equiv (polyEquivTensor' ℤ R).symm
  have := hu.subsingleton_kaehlerDifferential
  exact not_subsingleton (Polynomial R)
    (KaehlerDifferential.polynomialEquiv R).symm.toEquiv.subsingleton

private theorem asc348_deRham_transport {R : Type} [CommRing R] [Nontrivial R]
    {A : CochainComplex (ModuleCat.{0} R) ℕ} {W : CochainComplex (ModuleCat.{0} R) ℤ}
    (e : A ≅ deRhamComplexOver R lineZ) (θ : A.extend ComplexShape.embeddingUpNat ≅ W) :
    W.d 0 1 ≠ 0 := by
  intro hd
  have h : (A.extend ComplexShape.embeddingUpNat).d 0 1 = 0 := by
    apply (cancel_mono (θ.hom.f 1)).mp
    rw [← θ.hom.comm, hd, comp_zero, zero_comp]
  have ha : A.d 0 1 = 0 := by
    rw [A.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1)
      (i' := 0) (j' := 1) rfl rfl] at h
    exact (cancel_mono (A.extendXIso ComplexShape.embeddingUpNat
      (i := 1) (i' := 1) rfl).inv).mp (by
        rw [zero_comp]
        apply (cancel_epi (A.extendXIso ComplexShape.embeddingUpNat
          (i := 0) (i' := 0) rfl).hom).mp
        rw [h, comp_zero])
  apply asc348_deRham_ne R
  apply (cancel_epi (e.hom.f 0)).mp
  rw [e.hom.comm, ha, zero_comp, comp_zero]

/-- Paper: Complete Proposition I.3.1.5.1 (proof), p. 82. At order two on the affine line
there is a degreewise flat K-flat model with nonzero Bockstein. A zero boundary would
force every divided differential to vanish after specialization. By Theorem I.3.1.4.1
this would kill the de Rham differential on the affine line. -/
theorem stage_flat_line_witness :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ (P : C) (q : P ⟶ Eₗ), QuasiIso q ∧ P.KFlat ∧ (∀ i, Module.Flat Habiro (P.X i)) ∧
      (H₀).shiftMap (stageConnecting p 2 1 1 (Q.obj P)) 0 1 (Int.add_zero 1) ≠ 0 := by
  dsimp only
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨P, q, hP, hflat, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} Eₗ
  refine ⟨P, q, hq, hP, hflat, fun h => ?_⟩
  have hm := asc348_stage_mono p P hP hflat h
  obtain ⟨A, ω, θ, ρ, -, hρ, -, -, -, -⟩ := local_hodgeTate_natural p 2 rfl
  have := localCycl_nontrivial p 2
  exact asc348_deRham_transport (ω lineZ) (θ lineZ)
    (asc348_bockstein_zero p q hm (habiro_nerve_regular lineZ (by decide : 1 < 2)
      (isCyclOrQInt_cycl 2)) (ρ lineZ 1) (hρ lineZ 1))

private theorem asc348_line_boundary_ne_zero :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let δ := stageConnecting p 2 1 1 (derivedTotal habiroData lineZ)
    (H₀).shiftMap δ 0 1 (Int.add_zero 1) ≠ 0 := by
  dsimp only
  obtain ⟨P, q, hq, -, -, hP⟩ := stage_flat_line_witness
  intro h
  exact hP (asc348_cancel_shift _ _ _ _
    (stageConnecting_naturality ⟨2, Nat.prime_two⟩ 2 1 1 (Q.map q)) h)

end Line

/-- Paper: Complete Proposition I.3.1.5.1, pp. 81–82. At `p = n = 2` on the affine line
`ℤ[x]` both comparison arrows are isomorphisms at orders one and two. The divisor is
nonzero at order two and dies at order one, and the original Bockstein is nonzero. -/
theorem stage_comparison_line_witness (ν : Enlargement) :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let K := derivedTotal habiroData lineZ
    let δ := stageConnecting p 2 1 1 K
    let f := DerivedCategory.Q.map ((Original.extended ν).app lineZ)
    let g := cyclotomicCompletionFunctor.map f
    stageDivisor p 2 1 1 1 ≠ 0 ∧
      stageReduction p 2 1 1 (stageDivisor p 2 1 1 1) = 0 ∧
      IsIso (F[p,2,1].map f) ∧ IsIso (F[p,2,2].map f) ∧
      IsIso (F[p,2,1].map g) ∧ IsIso (F[p,2,2].map g) ∧
      (DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 0).shiftMap
        δ 0 1 (Int.add_zero 1) ≠ 0 := by
  dsimp only
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h₁ := stage_derived p 0 1 2 rfl (by decide) ν lineZ
  have h₂ := stage_derived p 0 2 2 rfl (by decide) ν lineZ
  exact ⟨stage_two_divisor_witness.1, stage_two_divisor_witness.2,
    h₁.1, h₂.1, h₁.2.1, h₂.2.1, asc348_line_boundary_ne_zero⟩

end Connecting

end Masullo.ADII.Hab.PrimePower
