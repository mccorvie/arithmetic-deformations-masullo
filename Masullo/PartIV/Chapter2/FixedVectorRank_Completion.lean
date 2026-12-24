module

public import Masullo.PartIV.Chapter2.PerfectRealizations
public import Masullo.PartIII.Chapter4.CompletedDeformation
public import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.RingTheory.Flat.TorsionFree

/-! Proofs for Complete Lemma IV.2.5.3.2, p. 426. The scalar comparison
uses recurrence completeness, the two cone towers, and bounded power
torsion in the next cohomology degree. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.FixedVectorCompletion

open CategoryTheory CategoryTheory.Pretriangulated Opposite Masullo.ADIII
open CategoryTheory.Limits CountableMilnorTower CochainComplex
open DerivedCompleteRecurrence
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] derivedHomologyFunctorLinear

section Algebra

/-- Flatness at a principal residue kernel in a DVR, using divisibility reflection
to factor every nonzero element in the source localization. -/
theorem principalLocalFlat {R B : Type*} [CommRing R] [IsDomain R]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] (f : R →+* B)
    (hf : Function.Injective f) (p : R)
    (hp : Ideal.span {f p} = IsLocalRing.maximalIdeal B)
    (hk : RingHom.ker ((IsLocalRing.residue B).comp f) = Ideal.span {p}) :
    f.Flat := by
  classical
  let P : Ideal R := Ideal.span {p}
  have hk' : RingHom.ker ((IsLocalRing.residue B).comp f) = P := hk
  have hprime : P.IsPrime := hk' ▸ RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let j : L →+* B := IsLocalization.lift (g := f) (fun a : P.primeCompl => by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro ha
    have hmem : (a : R) ∈ RingHom.ker ((IsLocalRing.residue B).comp f) := ha
    rw [hk] at hmem
    exact a.property hmem)
  have hj : j.comp (algebraMap R L) = f := IsLocalization.lift_comp _
  have hpi : j (algebraMap R L p) = f p := DFunLike.congr_fun hj p
  have hir := (IsDiscreteValuationRing.irreducible_iff_uniformizer (f p)).mpr hp.symm
  have hnonzero : algebraMap R L p ≠ 0 := fun h =>
    hir.ne_zero (hpi.symm.trans ((congrArg j h).trans (map_zero j)))
  have hm : IsLocalRing.maximalIdeal L = Ideal.span {algebraMap R L p} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
    simp only [P, Ideal.map_span, Set.image_singleton]
  have hfactor (a : R) (n : ℕ) (u : Bˣ) (h : f a = ↑u * (f p) ^ n) :
      ∃ b : R, a = b * p ^ n ∧ b ∉ P := by
    induction n generalizing a with
    | zero =>
      have hunit : IsUnit (f a) := by rw [h, pow_zero, mul_one]; exact u.isUnit
      refine ⟨a, by rw [pow_zero, mul_one], ?_⟩
      intro ha
      have hz : (IsLocalRing.residue B) (f a) = 0 := by
        change a ∈ RingHom.ker ((IsLocalRing.residue B).comp f)
        rw [hk]
        exact ha
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit) hz
    | succ n ih =>
      have hz : (IsLocalRing.residue B) (f a) = 0 := by
        have hpzero : IsLocalRing.residue B (f p) = 0 := by
          rw [← RingHom.mem_ker, IsLocalRing.ker_residue, ← hp]
          exact Ideal.mem_span_singleton_self _
        rw [h, map_mul, map_pow, hpzero, zero_pow (Nat.succ_ne_zero _), mul_zero]
      have ha : p ∣ a := Ideal.mem_span_singleton.mp (hk ▸ (show a ∈ RingHom.ker ((IsLocalRing.residue B).comp f) from hz))
      obtain ⟨d, rfl⟩ := ha
      rw [map_mul, pow_succ', mul_left_comm] at h
      obtain ⟨b, hb, hbP⟩ := ih d (mul_left_cancel₀ hir.ne_zero h)
      exact ⟨b, by rw [hb, pow_succ', mul_left_comm], hbP⟩
  have hdvr : IsDiscreteValuationRing L := by
    apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    refine ⟨algebraMap R L p, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hnonzero hm, ?_⟩
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have ha : a ≠ 0 := by
      intro h
      subst a
      exact hz (IsLocalization.mk'_zero _)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (fun h => ha (hf (h.trans (map_zero f).symm))) hir
    obtain ⟨b, hb, hbP⟩ := hfactor a n u hu
    have hbUnit : IsUnit (IsLocalization.mk' L b s) :=
      (IsLocalization.AtPrime.isUnit_mk'_iff L P b s).mpr hbP
    refine ⟨n, hbUnit.unit, ?_⟩
    rw [IsUnit.unit_spec]
    change _ = IsLocalization.mk' L a s
    rw [hb, IsLocalization.mk'_eq_mul_mk'_one (b * p ^ n), map_mul, map_pow,
      IsLocalization.mk'_eq_mul_mk'_one b]
    ac_rfl
  have hinj : Function.Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro a ha
    rw [RingHom.mem_ker] at ha
    change a = 0
    by_contra h
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hm)
    rw [hu, map_mul, map_pow, hpi] at ha
    exact (mul_ne_zero ((Units.isUnit u).map j).ne_zero (pow_ne_zero n hir.ne_zero)) ha
  have hjflat : j.Flat := by
    let : Algebra L B := j.toAlgebra
    have : Module.IsTorsionFree L B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat L B)
  rw [← hj]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L P.primeCompl)) hjflat


open scoped Pointwise

private theorem seqIdeal_mem_iff {R : Type*} [CommRing R] (p : R) (n : ℕ)
    (a : ℕ → R) :
    a ∈ (Ideal.span {p} ^ n • (⊤ : Submodule R (ℕ → R))) ↔
      ∀ k, p ^ n ∣ a k := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  constructor
  · intro ha
    obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
    exact fun k => ⟨b k, (congrFun hb k).symm⟩
  · intro h
    choose b hb using h
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨b, Submodule.mem_top, funext fun k => (hb k).symm⟩

private theorem sequence_complete {R : Type*} [CommRing R] (p : R)
    [IsAdicComplete (Ideal.span {p}) R] :
    IsAdicComplete (Ideal.span {p}) (ℕ → R) := by
  let I := Ideal.span {p}
  have hmod (n : ℕ) (b : R) : b ∈ I ^ n • (⊤ : Submodule R R) ↔ p ^ n ∣ b := by
    change b ∈ I ^ n • (⊤ : Ideal R) ↔ _
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hhaus : IsHausdorff I (ℕ → R) := ⟨fun b hb => funext fun k =>
    IsHausdorff.haus (inferInstance : IsHausdorff I R) (b k) fun n =>
      SModEq.zero.mpr ((hmod n _).mpr
        ((seqIdeal_mem_iff p n b).mp (SModEq.zero.mp (hb n)) k))⟩
  have hpre : IsPrecomplete I (ℕ → R) := ⟨fun b hb => by
    have hcoord (k : ℕ) : ∀ {m n : ℕ}, m ≤ n →
        b m k ≡ b n k [SMOD I ^ m • (⊤ : Submodule R R)] := by
      intro m n hmn
      apply SModEq.sub_mem.mpr
      exact (hmod m _).mpr ((seqIdeal_mem_iff p m _).mp (SModEq.sub_mem.mp (hb hmn)) k)
    choose l hl using fun k => IsPrecomplete.prec
      (inferInstance : IsPrecomplete I R) (hcoord k)
    refine ⟨l, fun n => SModEq.sub_mem.mpr ((seqIdeal_mem_iff p n _).mpr fun k =>
      (hmod n _).mp (SModEq.sub_mem.mp (hl k n)))⟩⟩
  exact ⟨⟩

/-- Lift solvability and uniqueness of the scalar recurrence modulo a regular
element to a separated complete ring. -/
theorem recurrence_lift {R : Type*} [CommRing R] [IsDomain R] (p t : R)
    (hp : p ≠ 0) [IsAdicComplete (Ideal.span {p}) R]
    (hinj : ∀ b : ℕ → R, (∀ n, p ∣ recurrence t b n) → ∀ n, p ∣ b n)
    (hsurj : ∀ b : ℕ → R, ∃ a : ℕ → R, ∀ n, p ∣ recurrence t a n - b n) :
    Function.Bijective (recurrence (M := R) t) := by
  let I := Ideal.span {p}
  have : IsAdicComplete I (ℕ → R) := sequence_complete p
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hd (n : ℕ) : ∀ b : ℕ → R, recurrence t b = 0 → ∀ k, p ^ n ∣ b k := by
      induction n with
      | zero => intro b hb k; rw [pow_zero]; exact one_dvd _
      | succ n ih =>
        intro b hb
        have hbdiv := hinj b (fun k => by rw [hb]; exact dvd_zero _)
        choose c hc using hbdiv
        have hbc : b = p • c := funext hc
        have hcz : recurrence t c = 0 := by
          rw [hbc, map_smul] at hb
          funext k
          exact (mul_eq_zero.mp (congrFun hb k)).resolve_left hp
        intro k
        obtain ⟨d, hd⟩ := ih c hcz k
        exact ⟨d, by rw [hc k, hd, pow_succ', mul_assoc]⟩
    exact IsHausdorff.haus (inferInstance : IsHausdorff I (ℕ → R)) a fun n =>
      SModEq.zero.mpr ((seqIdeal_mem_iff p n a).mpr (hd n a ha))
  · apply surjective_of_mkQ_comp_surjective (I := I)
    intro b
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    obtain ⟨a, ha⟩ := hsurj b
    refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
    have h := (seqIdeal_mem_iff p 1 (recurrence t a - b)).mpr
      (fun n => by
        change p ^ 1 ∣ recurrence t a n - b n
        rw [pow_one]
        exact ha n)
    rw [pow_one] at h
    exact h

/-- A nilpotent scalar gives an invertible recurrence operator. -/
theorem recurrence_nilpotent {B : Type*} [CommRing B] (t : B)
    (n : ℕ) (h : t ^ n = 0) :
    Function.Bijective (recurrence (M := B) t) := by
  have hN : IsNilpotent (t • LinearMap.funLeft B B Nat.succ) := by
    refine ⟨n, ?_⟩
    rw [smul_pow, h, zero_smul]
  exact (Module.End.isUnit_iff _).mp hN.isUnit_one_sub


/-- Base change of a finite module over a noetherian ring is derived complete
over a derived complete coefficient ring. Use a finite free presentation. -/
theorem pullback_complete {R B : Type} [CommRing R] [CommRing B]
    [IsNoetherianRing R] (f : R →+* B) (I : Ideal B)
    (hB : IsDerivedCompleteModule I (ModuleCat.of B B))
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsDerivedCompleteModule I (ModuleCat.of B (PullbackModule f M)) := by
  have : Module.FinitePresentation R M := (Module.finitePresentation_iff_finite R M).mpr inferInstance
  obtain ⟨n, m, u, v, hu, hv⟩ := Module.FinitePresentation.exists_fin' R M
  let u' : PullbackModule f (Fin n → R) →ₗ[B] PullbackModule f M :=
    LinearMap.baseChange (ScalarTarget f) u
  let v' : PullbackModule f (Fin m → R) →ₗ[B] PullbackModule f (Fin n → R) :=
    LinearMap.baseChange (ScalarTarget f) v
  have hu' : Function.Surjective u' :=
    LinearMap.lTensor_surjective (ScalarTarget f) hu
  have hv' : Function.Exact v' u' :=
    lTensor_exact (ScalarTarget f) hv hu
  let e (k : ℕ) := PullbackModule.piEquiv f k
  have hc (k : ℕ) : IsDerivedCompleteModule I
      (ModuleCat.of B (PullbackModule f (Fin k → R))) :=
    (IsDerivedCompleteModule.pi (fun _ : Fin k => B) (fun _ => hB)).of_linearEquiv (e k).symm
  have hn := hc n
  have hm := hc m
  rw [isDerivedCompleteModule_iff_forall_bijective_recurrence] at hn hm ⊢
  intro t ht
  exact bijective_recurrence_X₃ (i := v') (p := u') hu'
    (fun y => hv'.apply_apply_eq_zero y) (fun y hy => (hv' y).mp hy)
    (hm t ht).2 (hn t ht)


private theorem finite_torsion_bound {R M : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (p : R) :
    ∃ N : ℕ, ∀ (x : M) (n : ℕ), p^(N+n) • x = 0 → p^N • x = 0 := by
  let K : ℕ →o Submodule R M :=
    ⟨fun n => LinearMap.ker ((p ^ n) • LinearMap.id), fun a b hab x hx => by
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [pow_add, mul_comm, mul_smul, hx, smul_zero]⟩
  obtain ⟨t, ht⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  refine ⟨t, fun x n hx => ?_⟩
  have hmem : x ∈ K (t + n) := by
    change x ∈ LinearMap.ker ((p ^ (t + n)) • LinearMap.id)
    simpa only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] using hx
  rw [← ht (t + n) (Nat.le_add_right t n)] at hmem
  change x ∈ LinearMap.ker ((p ^ t) • LinearMap.id) at hmem
  simpa only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] using hmem

/-- In an exact pair, after flat extension to a noetherian ring, bounded
power torsion in the finite left image bounds the power torsion in the
middle module when the right module is regular for the scalar. -/
theorem pullback_torsion_bound {R B : Type} [CommRing R] [CommRing B]
    [IsNoetherianRing B] (f : R →+* B) (hf : f.Flat) (p : R)
    {M N L : ModuleCat.{0} R} (u : M ⟶ N) (v : N ⟶ L) (he : Function.Exact u.hom v.hom)
    [Module.Finite B (PullbackModule f M)] (hr : IsSMulRegular L p) :
    ∃ t : ℕ, ∀ (x : ScalarTarget f ⊗[R] N) (n : ℕ),
      (algebraMap R (ScalarTarget f) p) ^ (t+n) • x = 0 →
        (algebraMap R (ScalarTarget f) p) ^ t • x = 0 := by
  let B' := ScalarTarget f
  let u' := LinearMap.baseChange B' u.hom
  let v' := LinearMap.baseChange B' v.hom
  have hflat : Module.Flat R B' := RingHom.flat_algebraMap_iff.mp hf
  have he' : Function.Exact u' v' := Module.Flat.lTensor_exact B' he
  have hr' : IsSMulRegular (B' ⊗[R] L) (algebraMap R B' p) :=
    (isSMulRegular_algebraMap_iff B').mpr (hr.lTensor B')
  have hfin : Module.Finite B' (B' ⊗[R] M) := inferInstanceAs (Module.Finite B (PullbackModule f M))
  have hnoeth : IsNoetherianRing B' := inferInstanceAs (IsNoetherianRing B)
  let Z := LinearMap.range u'
  have : Module.Finite B' Z := Module.Finite.of_surjective u'.rangeRestrict (fun z => by
    obtain ⟨y, hy⟩ := z.property
    exact ⟨y, Subtype.ext hy⟩)
  obtain ⟨t, ht⟩ := finite_torsion_bound (R := B') (M := Z) (algebraMap R B' p)
  refine ⟨t, fun x n hx => ?_⟩
  have hv : v' x = 0 := by
    apply (isSMulRegular_iff_right_eq_zero_of_smul.mp (hr'.pow (t+n)))
    rw [← map_smul, hx, map_zero]
  obtain ⟨y, rfl⟩ := (he' x).mp hv
  let z : Z := ⟨u' y, LinearMap.mem_range_self _ _⟩
  have hz : (algebraMap R B' p) ^ (t+n) • z = 0 := Subtype.ext hx
  exact congrArg Subtype.val (ht z n hz)


end Algebra

section Towers

variable {A : Type} [CommRing A]

private theorem rangeIso_of_ge (T : Triangle (DerivedCategory (ModuleCat.{0} A)))
    (h : T ∈ distTriang _) (b i : ℤ) (hi : i < b) (hz : T.obj₃.IsGE b) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
  have : Epi ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ h i]
    exact (DerivedCategory.isZero_of_isGE T.obj₃ b i hi).eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ h (i - 1) i (by omega)]
    exact (DerivedCategory.isZero_of_isGE T.obj₃ b (i - 1) (by omega)).eq_of_src _ _
  exact isIso_of_mono_of_epi _

private theorem rangeIso_iff {K L : CochainComplex (ModuleCat.{0} A) ℤ}
    (f : K ⟶ L) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map (DerivedCategory.Q.map f)) ↔
      QuasiIsoAt f i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ i) f

-- As in LubinTateCohomology, the quotient of the cone tower by the target
-- tower is the shifted source tower. A lower bound on its Milnor fibre
-- suffices to control the inclusion in the degrees of interest.
private theorem coneTower_triangle
    {X Y : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (dx : ∀ n, X (n + 1) ⟶ X n) (dy : ∀ n, Y (n + 1) ⟶ Y n)
    (u : ∀ n, X n ⟶ Y n) (hu : ∀ n, u (n + 1) ≫ dy n = dx n ≫ u n)
    (dz : ∀ n, mappingCone (u (n + 1)) ⟶ mappingCone (u n))
    (hdz : ∀ n, dz n = mappingCone.map _ _ (dx n) (dy n) (hu n)) :
    let T := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz
    let U := Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧)
      (fun n => (dx n)⟦(1 : ℤ)⟧')
    ∃ (i : Functor.ofOpSequence dy ⟶ T) (p : T ⟶ U),
      (∀ n : ℕ, i.app (op n) = mappingCone.inr (u n)) ∧
      (∀ n : ℕ, p.app (op n) = (mappingCone.triangle (u n)).mor₃) ∧
      ∃ δ, Triangle.mk (DerivedCategory.Q.map (countableMilnorFunctor.map i))
        (DerivedCategory.Q.map (countableMilnorFunctor.map p)) δ ∈
          distTriang (DerivedCategory (ModuleCat.{0} A)) := by
  dsimp only
  let i := NatTrans.ofOpSequence (F := Functor.ofOpSequence dy)
    (G := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (fun n => mappingCone.inr (u n)) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₂).symm)
  let p := NatTrans.ofOpSequence
    (F := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (G := Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧'))
    (fun n => (mappingCone.triangle (u n)).mor₃) (fun n => by
      simp only [Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₃).symm)
  let seq := ShortComplex.mk i p (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (u n.unop)).zero)
  have h (n : ℕᵒᵖ) : (seq.map ((evaluation _ _).obj n)).ShortExact :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j =>
      (mappingCone.triangleRotateShortComplexSplitting (u n.unop) j).shortExact)
  have hmono (n : ℕᵒᵖ) : Mono (seq.f.app n) := (h n).mono_f
  have hepi (n : ℕᵒᵖ) : Epi (seq.g.app n) := (h n).epi_g
  let : Mono seq.f := NatTrans.mono_of_mono_app seq.f
  let : Epi seq.g := NatTrans.epi_of_epi_app seq.g
  have hS : seq.ShortExact := by
    refine { exact := ?_ }
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext n
    exact (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h n).exact)
      (seq.mapHomologyIso ((evaluation _ _).obj n)).symm).eq_of_src _ _
  let hT := countableMilnorFunctor_map_shortExact seq hS
  exact ⟨i, p, fun _ => rfl, fun _ => rfl, (DerivedCategory.triangleOfSES hT).mor₃,
    DerivedCategory.triangleOfSES_distinguished hT⟩

private theorem coneMap_smul {X Y X' Y' : CochainComplex (ModuleCat.{0} A) ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : f ≫ b = a ≫ f') (t : A) :
    t • mappingCone.map f f' a b h =
      mappingCone.map f f' (t • a) (t • b) (by rw [Linear.comp_smul, Linear.smul_comp, h]) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.smul_f_apply, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f, Linear.smul_comp, Linear.comp_smul, smul_add]

private theorem milnorIso_map {C : Type*} [Category* C] [Preadditive C]
    [HasProductsOfShape ℕ C] (F : C ⥤ C) [F.Additive] [F.IsEquivalence]
    (X Y : ℕ → C) (d : ∀ n, X (n + 1) ⟶ X n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (e : ∀ n, F.obj (X n) ≅ Y n)
    (he : ∀ n, F.map (d n) ≫ (e n).hom = (e (n + 1)).hom ≫ t n) :
    ∃ E : F.obj (∏ᶜ X) ≅ ∏ᶜ Y, F.map (milnorMap X d) ≫ E.hom = E.hom ≫ milnorMap Y t := by
  let E := PreservesProduct.iso F X ≪≫ Pi.mapIso e
  have hp (n : ℕ) : E.hom ≫ Pi.π Y n = F.map (Pi.π X n) ≫ (e n).hom := by
    dsimp only [E, Iso.trans_hom]
    rw [Category.assoc, Pi.mapIso_hom_π, PreservesProduct.iso_hom, piComparison_comp_π_assoc]
  have hE : F.map (milnorMap X d) ≫ E.hom = E.hom ≫ milnorMap Y t := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, hp, ← F.map_comp_assoc, milnorMap_π, F.map_sub, F.map_comp,
      Preadditive.sub_comp, Category.assoc, he, Category.assoc E.hom, milnorMap_π,
      Preadditive.comp_sub, hp, ← Category.assoc E.hom, hp, Category.assoc]
  exact ⟨E, hE⟩

private theorem fibreIso {T U : Triangle (DerivedCategory (ModuleCat.{0} A))}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _) (e : T.obj₂ ≅ U.obj₂)
    (f : T.obj₃ ≅ U.obj₃) (h : T.mor₂ ≫ f.hom = e.hom ≫ U.mor₂) :
    Nonempty (T.obj₁ ≅ U.obj₁) := by
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hU e.hom f.hom h
  let φ : T ⟶ U := ⟨a, e.hom, f.hom, ha, h, ha'⟩
  have : IsIso a := isIso₁_of_isIso₂₃ φ hT hU (by dsimp [φ]; infer_instance)
    (by dsimp [φ]; infer_instance)
  exact ⟨asIso a⟩

private theorem tower_shift_iso {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (d : ∀ n, X (n + 1) ⟶ X n)
    : Nonempty ((DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence d)))⟦(1 : ℤ)⟧ ≅
      DerivedCategory.Q.obj (countableMilnorFunctor.obj
        (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧')))) := by
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let F := CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 (Functor.ofOpSequence d)
  obtain ⟨ε, hε⟩ := map_quasiIso_and_milnor_triangle.2
    (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧'))
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ hε
  obtain ⟨E, he⟩ := milnorIso_map F (fun n => Q.obj (X n)) (fun n => Q.obj ((X n)⟦(1 : ℤ)⟧))
    (fun n => Q.map (d n)) (fun n => Q.map ((d n)⟦(1 : ℤ)⟧'))
    (fun n => (Q.commShiftIso (1 : ℤ)).symm.app (X n))
    (fun n => (Q.commShiftIso (1 : ℤ)).inv.naturality (d n))
  have hr := rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hδ))
  -- Rotating three times introduces a minus sign on the shifted Milnor map.
  let E' : F.obj (∏ᶜ fun n => Q.obj (X n)) ≅ ∏ᶜ fun n => Q.obj ((X n)⟦(1 : ℤ)⟧) :=
    ⟨-E.hom, -E.inv, by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, E.hom_inv_id],
      by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, E.inv_hom_id]⟩
  exact fibreIso hr hε E' E (by
    exact (Preadditive.neg_comp _ _).trans ((congrArg Neg.neg he).trans
      (Preadditive.neg_comp _ _).symm))

private theorem fibre_ge (T : Triangle (DerivedCategory (ModuleCat.{0} A)))
    (h : T ∈ distTriang _) (b : ℤ)
    (hiso : ∀ j, j < b → IsIso ((DerivedCategory.homologyFunctor _ j).map T.mor₂)) :
    T.obj₁.IsGE b := by
  rw [DerivedCategory.isGE_iff]
  intro j hj
  have := hiso j hj
  have := hiso (j - 1) (by omega)
  apply (DerivedCategory.HomologySequence.exact₁ _ h (j - 1) j (by omega)).isZero_X₂
  · exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ h (j - 1) j
      (by omega)).mp inferInstance
  · exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ h j).mp inferInstance

private theorem scalarTower_ge_complete (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) (a : A) (ha : a ∈ I) (c : ℤ)
    (hf : ∀ j, j < c → IsDerivedCompleteModule I (coh (DerivedCategory.Q.obj K) j)) :
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K)))).IsGE c := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K))
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ
  apply fibre_ge _ hδ
  intro j hj
  have hm : DerivedCategory.Q.map (a • 𝟙 K) = a • 𝟙 (DerivedCategory.Q.obj K) :=
    (Functor.map_smul DerivedCategory.Q a (𝟙 K)).trans
      (congrArg (a • ·) (DerivedCategory.Q.map_id K))
  change IsIso ((DerivedCategory.homologyFunctor _ j).map
    (milnorMap (fun _ : ℕ => DerivedCategory.Q.obj K) (fun _ => DerivedCategory.Q.map (a • 𝟙 K))))
  rw [hm]
  let M := coh (DerivedCategory.Q.obj K) j
  have hc : IsDerivedCompleteModule I M := hf j hj
  exact (isIso_homology_map_oneSubSmulShift_iff A _ a j).mpr
    ((isDerivedCompleteAt_single_iff_isIso_oneSubSmulShift M a).mp (hc a ha))

private theorem tower_shift_ge' {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (d : ∀ n, X (n+1) ⟶ X n) (b : ℤ)
    (h : (DerivedCategory.Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence d))).IsGE (b + 1)) :
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧')))).IsGE b := by
  obtain ⟨e⟩ := tower_shift_iso d
  have hs := DerivedCategory.TStructure.t.isGE_shift
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence d))) (b + 1) 1 b (by omega)
  exact DerivedCategory.TStructure.t.isGE_of_iso e b

private theorem scalarTower_diff_iso (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) (t : A) (ht : t ∈ I) (j : ℤ)
    (hc : IsDerivedCompleteModule I (coh (DerivedCategory.Q.obj K) j)) :
    IsIso ((DerivedCategory.homologyFunctor _ j).map
      (milnorMap (fun _ : ℕ => DerivedCategory.Q.obj K)
        (fun _ => DerivedCategory.Q.map (t • 𝟙 K)))) := by
  have hm : DerivedCategory.Q.map (t • 𝟙 K) = t • 𝟙 (DerivedCategory.Q.obj K) :=
    (Functor.map_smul DerivedCategory.Q t (𝟙 K)).trans
      (congrArg (t • ·) (DerivedCategory.Q.map_id K))
  rw [hm]
  exact (isIso_homology_map_oneSubSmulShift_iff A _ t j).mpr
    ((isDerivedCompleteAt_single_iff_isIso_oneSubSmulShift (coh (DerivedCategory.Q.obj K) j) t).mp
      (hc t ht))

private theorem milnor_projection_zero
    (T : Tower.{0,0} (A := A)) (j : ℤ)
    (h : Epi ((DerivedCategory.homologyFunctor _ (j-1)).map
      (milnorMap (fun n : ℕ => DerivedCategory.Q.obj (T.obj (op n)))
        (fun n => DerivedCategory.Q.map (T.map (homOfLE (Nat.le_succ n)).op)))))
    (z : coh (DerivedCategory.Q.obj (countableMilnorFunctor.obj T)) j)
    (hz : ∀ n : ℕ, (DerivedCategory.homologyFunctor _ j).map
      (DerivedCategory.Q.map ((projection n).app T)) z = 0) : z = 0 := by
  let X (n : ℕ) := DerivedCategory.Q.obj (T.obj (op n))
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) j
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 T
  let U := Triangle.mk (Pi.lift fun n => Q.map ((projection n).app T))
    (milnorMap X (fun n => Q.map (T.map (homOfLE (Nat.le_succ n)).op))) δ
  have hU : U ∈ distTriang _ := hδ
  have hmono : Mono (H.map U.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hU (j-1) j (by omega)).mpr
      ((DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hU (j-1) j
        (by omega)).mp h)
  have hi : IsIso (piComparison H X) :=
    Stacks.DerivedProducts.isIso_piComparison_homologyFunctor X j
  let e := ModuleCat.piIsoPi (fun n => H.obj (X n))
  let f := H.map U.mor₁ ≫ piComparison H X ≫ e.hom
  have hf : Mono f := by dsimp only [f]; infer_instance
  have hfz : f z = 0 := by
    funext n
    have he : f ≫ ModuleCat.ofHom (LinearMap.proj n) = H.map (Q.map ((projection n).app T)) := by
      dsimp only [f]
      rw [Category.assoc, Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype,
        piComparison_comp_π, ← H.map_comp]
      exact congrArg H.map (Pi.lift_comp_π _ _)
    exact (ConcreteCategory.congr_hom he z).trans (hz n)
  exact (ModuleCat.mono_iff_injective f).mp hf (hfz.trans (map_zero f.hom).symm)

private theorem scalarTower_projection_eq (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (t : A) (d : ℕ → (K ⟶ K)) (hd : ∀ n, d n = t • 𝟙 K) (j : ℤ)
    (z : coh (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) d))) j) (n : ℕ) :
    let F := Functor.ofOpSequence (X := fun _ => K) d
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) j
    H.map (DerivedCategory.Q.map ((projection n).app F)) z =
      t • H.map (DerivedCategory.Q.map ((projection (n+1)).app F)) z := by
  dsimp only
  let F := Functor.ofOpSequence (X := fun _ => K) d
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) j
  let v (n : ℕ) : Q.obj (countableMilnorFunctor.obj F) ⟶ Q.obj K :=
    Q.map ((projection n).app F)
  have he := projection_transition F n
  rw [Functor.ofOpSequence_map_homOfLE_succ, hd n] at he
  have hv : v (n+1) ≫ Q.map (t • 𝟙 K) = v n := he
  have hm : Q.map (t • 𝟙 K) = t • 𝟙 (Q.obj K) :=
    (Functor.map_smul Q t (𝟙 K)).trans (congrArg (t • ·) (Q.map_id K))
  rw [hm, Linear.comp_smul, Category.comp_id] at hv
  have hh := congrArg H.map hv
  rw [Functor.map_smul] at hh
  exact (ConcreteCategory.congr_hom hh z).symm

-- The first possibly nonzero scalar Milnor cohomology has no p-torsion
-- when the transition scalar is divisible by p.
private theorem scalarTower_regular (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) (p t : A) (ht : t ∈ I) (hp : p ∣ t) (j : ℤ)
    (hc : IsDerivedCompleteModule I (coh (DerivedCategory.Q.obj K) (j-1))) :
    IsSMulRegular (coh (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => t • 𝟙 K)))) j) p := by
  let F := Functor.ofOpSequence (X := fun _ => K) (fun _ => t • 𝟙 K)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) j
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro z hz
  apply milnor_projection_zero F j
  · simp only [F, Functor.ofOpSequence_map_homOfLE_succ]
    change Epi ((DerivedCategory.homologyFunctor _ (j-1)).map
      (milnorMap (fun _ : ℕ => DerivedCategory.Q.obj K) (fun _ => DerivedCategory.Q.map (t • 𝟙 K))))
    have := scalarTower_diff_iso K I t ht (j-1) hc
    infer_instance
  · intro n
    rw [scalarTower_projection_eq K t _ (fun _ => rfl) j z n]
    let f : coh (DerivedCategory.Q.obj (countableMilnorFunctor.obj F)) j →ₗ[A]
        coh (DerivedCategory.Q.obj K) j :=
      (H.map (DerivedCategory.Q.map ((projection (n+1)).app F))).hom
    change t • f z = 0
    have hh : p • f z = 0 := by
      rw [← map_smul, hz, map_zero]
    obtain ⟨s, hs⟩ := hp
    rw [hs, mul_comm, mul_smul, hh, smul_zero]

private theorem regular_of_injective {M N : ModuleCat.{0} A} (f : M →ₗ[A] N)
    (hf : Function.Injective f) (p : A) (h : IsSMulRegular N p) :
    IsSMulRegular M p := by
  intro x y he
  apply hf
  apply h
  exact ((map_smul f p x).symm.trans ((congrArg f he).trans (map_smul f p y)))

private theorem tower_shift_regular {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (d : ∀ n, X (n+1) ⟶ X n) (p : A) (j : ℤ)
    (h : IsSMulRegular (coh (DerivedCategory.Q.obj
      (countableMilnorFunctor.obj (Functor.ofOpSequence d))) (j+1)) p) :
    IsSMulRegular (coh (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧')))) j) p := by
  obtain ⟨e⟩ := tower_shift_iso d
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A)
  let w := (H j).mapIso e.symm ≪≫
    ((H 0).shiftIso 1 j (j+1) (by omega)).app _
  exact regular_of_injective w.toLinearEquiv.toLinearMap w.toLinearEquiv.injective p h

-- The weighted first cone tower begins in degree c. In that degree it
-- embeds into the shifted (a*b)-scalar tower, so it has no a-torsion.
private theorem weightedElemTower_range (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) (a b : A) (hb : b ∈ I) (c : ℤ)
    (hf : ∀ j, j < c + 1 → IsDerivedCompleteModule I (coh (DerivedCategory.Q.obj K) j)) :
    let L := DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (fun n => b • derivedElemStep a K n)))
    L.IsGE c ∧ IsSMulRegular (coh L c) a := by
  let u := fun n : ℕ => (a ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ (b • 𝟙 K) = ((b * a) • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    congr 1
    ring
  have ht (n : ℕ) : b • derivedElemStep a K n =
      mappingCone.map (u (n + 1)) (u n) ((b * a) • 𝟙 K) (b • 𝟙 K) (hu n) := by
    rw [derivedElemStep_def]
    simpa only [smul_smul] using! coneMap_smul
      (f := u (n + 1)) (f' := u n) (a := a • 𝟙 K) (b := 𝟙 K) (by
        simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
        rw [pow_succ a (n + 1), mul_comm (a ^ (n + 1)) a]) b
  have hz := scalarTower_ge_complete K I (b * a) (I.mul_mem_right a hb) _ hf
  have hz' := tower_shift_ge' (X := fun _ => K) (fun _ => (b * a) • 𝟙 K) c hz
  obtain ⟨i, p, _, _, δ, hT⟩ := coneTower_triangle (X := fun _ => K) (Y := fun _ => K)
    (fun _ => (b * a) • 𝟙 K) (fun _ => b • 𝟙 K) u hu
    (fun n => b • derivedElemStep a K n) ht
  have h := scalarTower_ge_complete K I b hb _ hf
  have h' : (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => b • 𝟙 K)))).IsGE c :=
    DerivedCategory.TStructure.t.isGE_of_ge _ c (c+1) (by omega)
  refine ⟨DerivedCategory.TStructure.t.isGE₂ _ hT c h' hz', ?_⟩
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) c
  let f := H.map (DerivedCategory.Q.map (countableMilnorFunctor.map p))
  have hmono : Mono f := by
    apply (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT c).mpr
    exact (DerivedCategory.isZero_of_isGE (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => b • 𝟙 K)))) (c+1) c (by omega)).eq_of_src _ _
  apply regular_of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hmono) a
  apply tower_shift_regular (X := fun _ => K) (fun _ => (b * a) • 𝟙 K)
  exact scalarTower_regular K I a (b * a) (I.mul_mem_right a hb) (dvd_mul_left a b) (c+1)
    (hf _ (by omega))

private theorem quasiIso_lift_congr (j : ℤ) {K P : CochainComplex (ModuleCat.{0} A) ℤ}
    {d d' : P ⟶ P} (hd : d = d') {i i' : K ⟶ P} (hi : i = i')
    (h : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (i ≫ d) = 0)
    (h' : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (i' ≫ d') = 0) :
    QuasiIsoAt (mappingCocone.lift d i 0 h) j ↔ QuasiIsoAt (mappingCocone.lift d' i' 0 h') j := by
  subst d' i'
  rfl

-- Compare the given lift to the augmentation of the constant tower by naturality.
private theorem tower_lift_quasiIso (j : ℤ) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ) (d : ∀ n, X (n + 1) ⟶ X n)
    (p : (Functor.const ℕᵒᵖ).obj K ⟶ Functor.ofOpSequence d)
    (hp : QuasiIsoAt (countableMilnorFunctor.map p) j)
    (D : (∏ᶜ X) ⟶ (∏ᶜ X)) (hD : ∀ n, D ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) ≫ d n)
    (u : ∀ n, K ⟶ X n) (hu : ∀ n, p.app (op n) = u n)
    (h : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (Pi.lift u ≫ D) = 0) :
    QuasiIsoAt (mappingCocone.lift D (Pi.lift u) 0 h) j := by
  let C := TowerAugmentation.ofCone (constCone ℕᵒᵖ K)
  let B := TowerAugmentation.ofCone (⟨K, p⟩ : Cone (Functor.ofOpSequence d))
  let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  have hC : QuasiIso C.augmentationMap :=
    quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ K)
  have hB : QuasiIsoAt B.augmentationMap j := by
    have eqB : B.augmentationMap = C.augmentationMap ≫ countableMilnorFunctor.map p :=
      (Category.id_comp _).symm.trans
        (C.augmentationMap_naturality B (𝟙 K) p (fun _ => rfl))
    rw [eqB]
    exact quasiIsoAt_comp _ _ j (hφ := hC.quasiIsoAt j) (hφ' := hp)
  have hd : D = oneMinusShift (Functor.ofOpSequence d) := by
    apply Pi.hom_ext
    intro n
    exact (hD n).trans (by
      simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
        (oneMinusShift_π (Functor.ofOpSequence d) n).symm)
  have hi : Pi.lift u = B.productLift := by
    have he : u = fun n => p.app (op n) := funext fun n => (hu n).symm
    rw [he]
    rfl
  have h' : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom
      (B.productLift ≫ oneMinusShift (Functor.ofOpSequence d)) = 0 := by
    simp only [TowerAugmentation.productLift_oneMinusShift, HomComplex.δ_zero,
      HomComplex.Cochain.ofHom_zero, add_zero]
  exact (quasiIso_lift_congr j hd hi h h').mpr hB

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. If cohomology through degree
`j+2` is derived complete, the pair completion unit is invertible in
degree `j`. In the next degree the cokernel of the inner tower inclusion
embeds in a module regular for the first scalar. -/
theorem pairCompletion_range (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) (a b : A) (ha : a ∈ I) (hb : b ∈ I) (j : ℤ)
    (hf : ∀ n, n < j + 1 + 1 + 1 → IsDerivedCompleteModule I (coh (DerivedCategory.Q.obj K) n)) :
    let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
    let L := Q.obj (derivedPairCompletion a b K)
    IsIso ((DerivedCategory.homologyFunctor _ j).map (Q.map (derivedPairCompletionMap a b K))) ∧
    ∃ (M N : ModuleCat.{0} A) (f : M ⟶ coh L (j+1)) (g : coh L (j+1) ⟶ N),
      Nonempty (M ≅ coh (Q.obj K) (j+1)) ∧ Function.Exact f.hom g.hom ∧ IsSMulRegular N a := by
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let F := Functor.ofOpSequence (X := fun _ => K) (fun _ => 𝟙 K)
  let E := Functor.ofOpSequence (X := derivedElemStage a K) (derivedElemStep a K)
  let P := Functor.ofOpSequence (X := derivedPairStage a b K) (derivedPairStep a b K)
  let u := fun n : ℕ => (a ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have ha' := tower_shift_ge' (X := fun _ => K) (fun _ => a • 𝟙 K) (j + 1 + 1)
    (scalarTower_ge_complete K I a ha _ hf)
  obtain ⟨i, p, hi, _, δ, hT⟩ := coneTower_triangle (X := fun _ => K) (Y := fun _ => K)
    (fun _ => a • 𝟙 K) (fun _ => 𝟙 K) u hu (derivedElemStep a K)
    (derivedElemStep_def a K)
  let v := fun n : ℕ => (b ^ (n + 1)) • 𝟙 (derivedElemStage a K n)
  have hv (n : ℕ) : v (n + 1) ≫ derivedElemStep a K n =
      (b • derivedElemStep a K n) ≫ v n := by
    simp only [v, Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have hw := weightedElemTower_range K I a b hb (j+1+1) hf
  have hb' := tower_shift_ge' (X := derivedElemStage a K) (fun n => b • derivedElemStep a K n)
    (j+1) hw.1
  have hr := tower_shift_regular (X := derivedElemStage a K)
    (fun n => b • derivedElemStep a K n) a (j+1) hw.2
  obtain ⟨k, l, hk, _, ε, hU⟩ := coneTower_triangle (X := derivedElemStage a K)
    (Y := derivedElemStage a K) (fun n => b • derivedElemStep a K n) (derivedElemStep a K)
    v hv (derivedPairStep a b K) (derivedPairStep_def a b K)
  let z : (Functor.const ℕᵒᵖ).obj K ⟶ F :=
    NatTrans.ofOpSequence (fun _ => 𝟙 K) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      rfl)
  have qz : QuasiIso (countableMilnorFunctor.map z) :=
    map_quasiIso_and_milnor_triangle.1 z (fun _ => inferInstanceAs (QuasiIso (𝟙 K)))
  have qi (r : ℤ) (hr : r < j+1+1) :
      QuasiIsoAt (countableMilnorFunctor.map i) r :=
    (rangeIso_iff _ r).mp (rangeIso_of_ge _ hT _ _ hr ha')
  have qk : QuasiIsoAt (countableMilnorFunctor.map k) j :=
    (rangeIso_iff _ j).mp (rangeIso_of_ge _ hU _ _ (by omega) hb')
  have comp {U V W : Tower.{0,0} (A := A)} (l : U ⟶ V) (r : V ⟶ W)
      (hl : QuasiIsoAt (countableMilnorFunctor.map l) j)
      (hr : QuasiIsoAt (countableMilnorFunctor.map r) j) :
      QuasiIsoAt (countableMilnorFunctor.map (l ≫ r)) j := by
    rw [Functor.map_comp]
    exact quasiIsoAt_comp _ _ j (hφ := hl) (hφ' := hr)
  have qp : QuasiIsoAt (countableMilnorFunctor.map (z ≫ i ≫ k)) j :=
    comp z _ (qz.quasiIsoAt j) (comp i k (qi j (by omega)) qk)
  refine ⟨?_, ?_⟩
  · obtain ⟨h, he⟩ := derivedPairCompletionMap_lift a b K
    apply (rangeIso_iff _ j).mpr
    rw [he]
    apply tower_lift_quasiIso j K _ (derivedPairStep a b K) (z ≫ i ≫ k) qp _
      (derivedPairOneMinusShift_π a b K) _ _ h
    intro n
    exact (Category.id_comp (i.app (op n) ≫ k.app (op n))).trans
      (congrArg₂ (· ≫ ·) (hi n) (hk n))
  · let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) (j+1)
    let C := TowerAugmentation.ofCone (constCone ℕᵒᵖ K)
    let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
      fun _ => inferInstanceAs (Epi (𝟙 K))
    have hC : QuasiIso C.augmentationMap :=
      quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ K)
    have hci : IsIso (H.map (Q.map C.augmentationMap)) := (rangeIso_iff _ _).mpr (hC.quasiIsoAt _)
    have hzi : IsIso (H.map (Q.map (countableMilnorFunctor.map z))) :=
      (rangeIso_iff (countableMilnorFunctor.map z) (j+1)).mpr (qz.quasiIsoAt (j+1))
    have hii : IsIso (H.map (Q.map (countableMilnorFunctor.map i))) :=
      (rangeIso_iff _ _).mpr (qi _ (by omega))
    let eM := asIso (H.map (Q.map C.augmentationMap)) ≪≫
      (@asIso _ _ _ _ (H.map (Q.map (countableMilnorFunctor.map z))) hzi) ≪≫
      asIso (H.map (Q.map (countableMilnorFunctor.map i)))
    have hL : derivedPairCompletion a b K = countableMilnorFunctor.obj P := by
      change mappingCocone (derivedPairOneMinusShift a b K) = mappingCocone (oneMinusShift P)
      have hd : derivedPairOneMinusShift a b K = oneMinusShift P := by
        apply Pi.hom_ext
        intro n
        exact (derivedPairOneMinusShift_π a b K n).trans (by
          simpa only [P, Functor.ofOpSequence_map_homOfLE_succ] using!
            (oneMinusShift_π P n).symm)
      rw [hd]
      rfl
    let eL : H.obj (Q.obj (derivedPairCompletion a b K)) ≅
        H.obj (Q.obj (countableMilnorFunctor.obj P)) := H.mapIso (Q.mapIso (eqToIso hL))
    let f := H.map (Q.map (countableMilnorFunctor.map k))
    let g := H.map (Q.map (countableMilnorFunctor.map l))
    refine ⟨_, _, f ≫ eL.inv, eL.hom ≫ g, ⟨eM.symm⟩, ?_, hr⟩
    have hx := (DerivedCategory.HomologySequence.exact₂ _ hU (j+1)).moduleCat_range_eq_ker
    have hex : Function.Exact f.hom g.hom := LinearMap.exact_iff.mpr hx.symm
    intro y
    have hh := hex (eL.hom y)
    constructor
    · intro hy
      obtain ⟨m, hm⟩ := hh.mp hy
      exact ⟨m, (congrArg eL.inv hm).trans (eL.toLinearEquiv.symm_apply_apply y)⟩
    · rintro ⟨m, rfl⟩
      change g (eL.hom (eL.inv (f m))) = 0
      exact (congrArg g (eL.toLinearEquiv.apply_symm_apply (f m))).trans (hex.apply_apply_eq_zero m)

private theorem coneScalarOut_zero (K : CochainComplex (ModuleCat.{0} A) ℤ) (r : A) :
    DerivedCategory.Q.map (mappingCone.triangle (r • 𝟙 K)).mor₃ ≫
      (r • 𝟙 (DerivedCategory.Q.obj (K⟦(1 : ℤ)⟧))) = 0 := by
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let X := Q.obj (K⟦(1 : ℤ)⟧)
  let Y := (Q.obj K)⟦(1 : ℤ)⟧
  let f : Q.obj (mappingCone (r • 𝟙 K)) ⟶ X :=
    Q.map (mappingCone.triangle (r • 𝟙 K)).mor₃
  let T := Q.mapTriangle.obj (mappingCone.triangle (r • 𝟙 K))
  let e : X ≅ Y := (Q.commShiftIso (1 : ℤ)).app K
  have h := comp_distTriang_mor_zero₃₁ T
    (DerivedCategory.mappingCone_triangle_distinguished (r • 𝟙 K))
  have hm : (Q.map (r • 𝟙 K))⟦(1 : ℤ)⟧' = r • 𝟙 Y := by
    rw [Functor.map_smul Q, Q.map_id, Functor.map_smul, (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id]
  change (f ≫ e.hom) ≫ (Q.map (r • 𝟙 K))⟦(1 : ℤ)⟧' = 0 at h
  rw [hm] at h
  have hs : r • (f ≫ e.hom) = 0 :=
    ((Linear.comp_smul _ _ _ (f ≫ e.hom) r (𝟙 Y)).trans (congrArg (r • ·) (Category.comp_id (f ≫ e.hom)))).symm.trans h
  change f ≫ (r • 𝟙 X) = 0
  apply (cancel_mono e.hom).mp
  calc
    (f ≫ (r • 𝟙 X)) ≫ e.hom = (r • f) ≫ e.hom :=
      congrArg (· ≫ e.hom) ((Linear.comp_smul _ _ _ f r (𝟙 X)).trans (congrArg (r • ·) (Category.comp_id f)))
    _ = r • (f ≫ e.hom) := (Linear.smul_comp _ _ _ r f e.hom)
    _ = 0 := hs
    _ = 0 ≫ e.hom := by simp only [zero_comp]

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. If cohomology through degree
`j` is derived complete, and the power torsion in degree `j+1` is
bounded, the principal completion unit is invertible in degree `j`.
Boundedness kills compatible power-torsion sequences in the shifted source
tower. -/
theorem elemCompletion_isoAt_bounded (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) (p : A) (hp : p ∈ I) (j : ℤ)
    (hf : ∀ n, n < j+1 → IsDerivedCompleteModule I (coh (DerivedCategory.Q.obj K) n))
    (ht : ∃ N : ℕ, ∀ (x : coh (DerivedCategory.Q.obj K) (j+1)) (n : ℕ),
      p ^ (N+n) • x = 0 → p ^ N • x = 0) :
    IsIso ((DerivedCategory.homologyFunctor _ j).map (DerivedCategory.Q.map (derivedElemCompletionMap p K))) := by
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A)
  let X := K⟦(1 : ℤ)⟧
  let d : ℕ → (X ⟶ X) := fun _ => (p • 𝟙 K)⟦(1 : ℤ)⟧'
  let U := Functor.ofOpSequence (X := fun _ => X) d
  let F := Functor.ofOpSequence (X := fun _ => K) (fun _ => 𝟙 K)
  let T := Functor.ofOpSequence (X := derivedElemStage p K) (derivedElemStep p K)
  let u := fun n : ℕ => (p ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ 𝟙 K = (p • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have hge : (Q.obj (countableMilnorFunctor.obj U)).IsGE j :=
    tower_shift_ge' (X := fun _ => K) (fun _ => p • 𝟙 K) j (scalarTower_ge_complete K I p hp _ hf)
  obtain ⟨i, k, hi, hk, δ, hT⟩ := coneTower_triangle (X := fun _ => K) (Y := fun _ => K)
    (fun _ => p • 𝟙 K) (fun _ => 𝟙 K) u hu (derivedElemStep p K) (derivedElemStep_def p K)
  have hd (n : ℕ) : d n = p • 𝟙 X := by
    change (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (p • 𝟙 K) = p • 𝟙 X
    rw [Functor.map_smul, (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id]
  let e (n : ℤ) : (H n).obj (Q.obj X) ≅ (H (n+1)).obj (Q.obj K) :=
    (H n).mapIso ((Q.commShiftIso (1 : ℤ)).app K) ≪≫
      ((H 0).shiftIso 1 n (n+1) (by omega)).app (Q.obj K)
  have hc' : IsDerivedCompleteModule I (coh (Q.obj X) (j-1)) :=
    (hf ((j-1)+1) (by omega)).of_iso (e (j-1)).symm
  have hD := scalarTower_diff_iso X I p hp (j-1) hc'
  have hEpi : Epi ((H (j-1)).map
      (milnorMap (fun n : ℕ => Q.obj (U.obj (op n)))
        (fun n => Q.map (U.map (homOfLE (Nat.le_succ n)).op)))) := by
    simp only [U, Functor.ofOpSequence_map_homOfLE_succ, hd]
    change Epi ((H (j-1)).map (milnorMap (fun _ : ℕ => Q.obj X) (fun _ => Q.map (p • 𝟙 X))))
    infer_instance
  have hzero : (H j).map (Q.map (countableMilnorFunctor.map k)) = 0 := by
    ext x
    change (H j).map (Q.map (countableMilnorFunctor.map k)) x = 0
    let y : coh (Q.obj (countableMilnorFunctor.obj U)) j :=
      (H j).map (Q.map (countableMilnorFunctor.map k)) x
    change y = 0
    apply milnor_projection_zero U j hEpi
    let q (n : ℕ) : coh (Q.obj X) j :=
      (H j).map (Q.map ((projection n).app U)) y
    have hq (n : ℕ) : q n = p • q (n+1) :=
      scalarTower_projection_eq X p d hd j y n
    have hpow (n m : ℕ) : q n = p^m • q (n+m) := by
      induction m generalizing n with
      | zero => rw [pow_zero, one_smul, Nat.add_zero]
      | succ m ih =>
        calc
          q n = p • q (n+1) := hq n
          _ = p ^ (m+1) • q (n+(m+1)) := by
            rw [ih (n+1), smul_smul, pow_succ', show n+1+m = n+(m+1) by omega]
    have htors (n : ℕ) : p ^ (n+1) • q n = 0 := by
      have hnat := (projection n).naturality k
      have heq : countableMilnorFunctor.map k ≫ (projection n).app U =
          (projection n).app T ≫ (mappingCone.triangle (u n)).mor₃ := by
        exact hnat.trans (congrArg ((projection n).app T ≫ ·) (hk n))
      let k' : T ⟶ U := k
      let out : T.obj (op n) ⟶ U.obj (op n) := (mappingCone.triangle (u n)).mor₃
      have heq' : countableMilnorFunctor.map k' ≫ (projection n).app U =
          (projection n).app T ≫ out := heq
      have hz := congrArg (fun f => (H j).map (Q.map f)) heq'
      simp only [Q.map_comp, (H j).map_comp] at hz
      let f : (H j).obj (Q.obj (T.obj (op n))) ⟶ (H j).obj (Q.obj X) := (H j).map (Q.map out)
      let z : (H j).obj (Q.obj (T.obj (op n))) := (H j).map (Q.map ((projection n).app T)) x
      have hz' : q n = f z := ConcreteCategory.congr_hom hz x
      rw [hz']
      have he : Q.map out ≫ (p^(n+1) • 𝟙 (Q.obj X)) = 0 :=
        coneScalarOut_zero K (p^(n+1))
      have hm : (H j).map (p^(n+1) • 𝟙 (Q.obj X)) = p^(n+1) • 𝟙 ((H j).obj (Q.obj X)) :=
        (Functor.map_smul (H j) _ _).trans (congrArg (p^(n+1) • ·) ((H j).map_id _))
      have hzero : f ≫ (H j).map (p^(n+1) • 𝟙 (Q.obj X)) = 0 :=
        ((H j).map_comp (Q.map out) (p^(n+1) • 𝟙 (Q.obj X))).symm.trans
          ((congrArg (H j).map he).trans ((H j).map_zero _ _))
      rw [hm] at hzero
      have hzero' : p^(n+1) • f = 0 :=
        ((Linear.comp_smul _ _ _ f (p^(n+1)) (𝟙 _)).trans (congrArg (p^(n+1) • ·) (Category.comp_id f))).symm.trans hzero
      exact ConcreteCategory.congr_hom hzero' z
    obtain ⟨N, hN⟩ := ht
    intro n
    change q n = 0
    rw [hpow n N]
    let E : coh (Q.obj X) j ≃ₗ[A] coh (Q.obj K) (j+1) := (e j).toLinearEquiv
    apply E.injective
    have hx : p ^ (N+(n+1)) • E (q (n+N)) = 0 := by
      rw [← map_smul]
      have he : N+(n+1) = n+N+1 := by omega
      rw [he, htors, map_zero]
    rw [map_smul, map_zero]
    exact hN _ (n+1) hx
  have hmono : Mono ((H j).map (Q.map (countableMilnorFunctor.map i))) := by
    apply (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (j-1) j (by omega)).mpr
    exact (DerivedCategory.isZero_of_isGE (Q.obj (countableMilnorFunctor.obj U)) j
      (j-1) (by omega)).eq_of_src _ _
  have hepi : Epi ((H j).map (Q.map (countableMilnorFunctor.map i))) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT j).mpr hzero
  have qi : QuasiIsoAt (countableMilnorFunctor.map i) j :=
    (rangeIso_iff _ _).mp (isIso_of_mono_of_epi _)
  let z : (Functor.const ℕᵒᵖ).obj K ⟶ F :=
    NatTrans.ofOpSequence (fun _ => 𝟙 K) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      rfl)
  have qz : QuasiIso (countableMilnorFunctor.map z) :=
    map_quasiIso_and_milnor_triangle.1 z (fun _ => inferInstanceAs (QuasiIso (𝟙 K)))
  have qp : QuasiIsoAt (countableMilnorFunctor.map (z ≫ i)) j := by
    rw [Functor.map_comp]
    exact quasiIsoAt_comp _ _ j (hφ := qz.quasiIsoAt j) (hφ' := qi)
  obtain ⟨h, he⟩ := derivedElemCompletionMap_lift p K
  apply (rangeIso_iff _ j).mpr
  rw [he]
  apply tower_lift_quasiIso j K _ (derivedElemStep p K) (z ≫ i) qp _
    (derivedElemOneMinusShift_π p K) _ _ h
  intro n
  exact (Category.id_comp (i.app (op n))).trans (hi n)


end Towers

end Masullo.PartIV.Shtukas.FixedVectorCompletion
