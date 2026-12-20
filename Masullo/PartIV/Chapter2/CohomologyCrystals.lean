module

public import Masullo.PartIV.Chapter2.HigherDirectImages
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.Foundations.Completion.Module
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
import Masullo.PartIV.Chapter2.CohomologyCrystals_Imports

/-! Complete IV.2.5.4, pp. 428–430. Evaluation uses the factorial system
even on the point. All chart comparison maps are part of the data. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "bc" => derivedBaseChangeFunctor

open AlgebraicGeometry Limits Opposite Masullo.ADII.Scholze
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)

section EmptyPresentation

variable {ι : Type} [IsEmpty ι]

local notation "P" => MvPolynomial ι S

private theorem empty_kernel (u : ι → 𝓞 H) :
    RingHom.ker (presentationMap H u) = Ideal.span {MvPolynomial.C PowerSeries.X} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (presentationMap_ker_mem_h u))
  intro p hp
  obtain ⟨a, rfl⟩ := (MvPolynomial.isEmptyRingEquiv S ι).symm.surjective p
  rw [MvPolynomial.isEmptyRingEquiv_symm_apply, RingHom.mem_ker, presentationMap,
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply] at hp
  have ha : PowerSeries.constantCoeff a = 0 := hp
  rw [MvPolynomial.isEmptyRingEquiv_symm_apply]
  exact Ideal.mem_span_singleton.mpr (map_dvd MvPolynomial.C (PowerSeries.X_dvd_iff.mpr ha))

private theorem empty_prime (v : HeightOneSpectrum (𝓞 F)) (u : ι → 𝓞 H) :
    primeEnvelope G v (RingHom.ker (presentationMap H u)) ≤ ⊥ := by
  let L := Localization (primeDenoms G v ι)
  let j := algebraMap P L
  apply sInf_le
  constructor
  · intro f hf
    rw [empty_kernel, Ideal.mem_span_singleton] at hf
    obtain ⟨a, rfl⟩ := hf
    refine ⟨MvPolynomial.C PowerSeries.X * polyFrobenius G v ι a, Eq.symm ?_⟩
    rw [primeFraction, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    have hx : polyFrobenius G v ι (MvPolynomial.C PowerSeries.X) =
        MvPolynomial.C PowerSeries.X * MvPolynomial.C (G.divisionFactor v 1) := by
      rw [polyFrobenius, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, G.globalFrobenius_X,
        ← G.X_mul_firstDivisionFactor, map_mul, IntegralModel.divisionFactor, pow_zero]
      rfl
    exact (congrArg j ((map_mul (polyFrobenius G v ι) _ _).trans
      ((congrArg (· * polyFrobenius G v ι a) hx).trans (mul_right_comm _ _ _)))).trans
      (map_mul j _ _)
  · rintro _ ⟨a, rfl⟩
    have ha := polyFrobenius_frobenius G v ι a
    rw [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H) P, ← Ideal.map_map, ← c.generates,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    refine ⟨b, (existsUnique_dividedFrobenius G v ι (j a)).unique ?_
      (existsUnique_dividedFrobenius G v ι (j a)).exists.choose_spec⟩
    have he : locFrobenius G v ι (j a) = j (polyFrobenius G v ι a) :=
      IsLocalization.map_eq (primeDenoms_stable G v ι) a
    rw [he, ← map_pow, ← map_sub, hb, map_mul]
    rfl

private theorem empty_surj (u : ι → 𝓞 H) :
    Function.Surjective (algebraMap S (adamsEnvelope G (RingHom.ker (presentationMap H u)))) := by
  have h : adamsEnvelope G (RingHom.ker (presentationMap H u)) ≤ ⊥ := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨v, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨a, rfl⟩ := empty_prime G v u hy
    exact ⟨a, ((includePrimeLoc G v ι).commutes a).symm⟩
  intro z
  obtain ⟨a, ha⟩ := h z.property
  obtain ⟨b, rfl⟩ := (MvPolynomial.isEmptyRingEquiv S ι).symm.surjective a
  exact ⟨b, Subtype.ext ha⟩

private theorem empty_order (u : ι → 𝓞 H) (r : ℕ) :
    let K := RingHom.ker (presentationMap H u)
    (orderIdeal G K (presentationMap_ker_mem_h u) r).comap (algebraMap S (adamsEnvelope G K)) =
      Ideal.span {PowerSeries.X ^ r} := by
  intro K
  let e := MvPolynomial.isEmptyAlgEquiv S ι
  have ec (a : S) : e (MvPolynomial.C a) = a := e.apply_symm_apply a
  have hi (a : S) : algebraMap S (adamsEnvelope G K) a =
      algebraMap P (adamsEnvelope G K) (MvPolynomial.C a) := rfl
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · intro a ha
    rw [Ideal.mem_comap, orderIdeal, RingHom.mem_ker, hi, evalOrderMap_algebraMap] at ha
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro n hn
    let f := (PowerSeries.coeff (R := 𝓞 H) n).comp (e.toLinearMap.restrictScalars (𝓞 H))
    have hf : (K ^ r).restrictScalars (𝓞 H) ≤ LinearMap.ker f := by
      intro x hx
      have hx' : x ∈ K ^ r := hx
      rw [show K = _ from empty_kernel u, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx'
      have hd := map_dvd e hx'
      rw [map_pow, ec] at hd
      exact PowerSeries.X_pow_dvd_iff.mp hd n hn
    let l : (P ⧸ K ^ r) →ₗ[𝓞 H] 𝓞 H := Submodule.liftQ _ f hf
    let t := (TensorProduct.lid (𝓞 H) H).toLinearMap.comp (TensorProduct.map l LinearMap.id)
    have ht := congrArg t ha
    rw [map_zero] at ht
    have he : (PowerSeries.coeff n (e (MvPolynomial.C a))) • (1 : H) = 0 := ht
    rw [ec, Algebra.smul_def, mul_one] at he
    exact (FaithfulSMul.algebraMap_injective (𝓞 H) H) (he.trans (map_zero _).symm)
  · have hX : MvPolynomial.C PowerSeries.X ∈ K := presentationMap_ker_mem_h u
    rw [Ideal.mem_comap, orderIdeal, RingHom.mem_ker, hi, evalOrderMap_algebraMap,
      map_pow MvPolynomial.C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hX r), map_zero]

end EmptyPresentation

/-- Paper: Complete (IV.2.5.4.1), p. 428. Empty presentation in any
cosimplicial degree, with order and factorial ideals pulled back to S. -/
theorem empty_presentation (ι : Type) [IsEmpty ι] :
    let u := fun _ : ι => (0 : 𝓞 H)
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let i := algebraMap S (adamsEnvelope G K)
    Function.Bijective i ∧
      ∀ r : ℕ, (orderIdeal G K hh r).comap i = Ideal.span {PowerSeries.X ^ r} ∧
        (hFactorialFiltration G K hh r).comap i = (baseFactorialSystem G).level r := by
  intro u K hh i
  have hinj : Function.Injective i := by
    intro a b hab
    apply sub_eq_zero.mp
    apply PowerSeries.ext
    intro n
    have hm : a - b ∈ Ideal.span {PowerSeries.X ^ (n+1)} := by
      rw [← empty_order G u, Ideal.mem_comap, map_sub, hab, sub_self]
      exact Ideal.zero_mem _
    rw [map_zero]
    exact PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hm) n (Nat.lt_succ_self n)
  have hbij : Function.Bijective i := ⟨hinj, empty_surj G u⟩
  refine ⟨hbij, fun r => ⟨empty_order G u r, ?_⟩⟩
  have ho : orderIdeal G K hh r = Ideal.map i (Ideal.span {PowerSeries.X ^ r}) := by
    rw [← empty_order G u, Ideal.map_comap_of_surjective i hbij.2]
  rw [hFactorialFiltration, ho, baseFactorialSystem_level, mul_comm (PowerSeries.X ^ r : S),
    ← Ideal.span_singleton_mul_span_singleton, ← Ideal.comap_map_of_bijective i hbij
      (I := Ideal.span {factorialSeries G r} * Ideal.span {PowerSeries.X ^ r}),
    Ideal.map_mul, Ideal.map_span i {factorialSeries G r}, Set.image_singleton]

/-- Paper: Complete (IV.2.5.4.1), p. 428. The canonical map S → lim S_r
is an isomorphism for S_r = S/(h^r b_r). -/
theorem empty_limit : Function.Bijective (baseFactorialSystem G).of :=
  (baseFactorialSystem_limit_equiv G (⊤ : Ideal (MvPolynomial Empty S)) (by simp)).2

section ModuleLimit

private theorem factorialScalar_complete : Function.Bijective (baseFactorialSystem G).of := by
  let D := baseFactorialSystem G
  let I : Ideal S := Ideal.span {PowerSeries.X}
  have hI : I ≤ Ring.jacobson S := by
    rw [Ideal.span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
    intro y
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, map_one, zero_add]
    exact isUnit_one
  have hD (n : ℕ) : D.level n ≤ I ^ n := by
    dsimp only [D, I]
    rw [baseFactorialSystem_level, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact dvd_mul_right _ _
  constructor
  · intro a b hab
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hD n (Ideal.Quotient.eq.mp (congrArg (fun x : D.limit => x.val n) hab))
  · intro x
    choose a ha using fun n => Ideal.Quotient.mk_surjective (x.val n)
    have hd {m n : ℕ} (h : m ≤ n) : a n ≡ a m [SMOD D.level m] := by
      apply SModEq.sub_mem.mpr
      apply Ideal.Quotient.eq.mp
      rw [← Ideal.Quotient.factor_mk (D.anti h), ha, D.compat x h, ha]
    have hc {m n : ℕ} (h : m ≤ n) : a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule S S)] := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact (hd h).symm.mono (hD m)
    obtain ⟨b, hb⟩ := IsPrecomplete.prec (I := I) (M := S) inferInstance @hc
    refine ⟨b, Subtype.ext (funext fun r => ?_)⟩
    let q := Ideal.Quotient.mk (D.level r)
    change q b = x.val r
    rw [← ha r]
    have : IsHausdorff I (S ⧸ D.level r) := IsHausdorff.of_le_jacobson _ _ hI
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    have hbr : b - a (max r n) ∈ I ^ n := by
      have hm := SModEq.sub_mem.mp (hb (max r n)).symm
      rw [Ideal.smul_eq_mul, Ideal.mul_top] at hm
      exact Ideal.pow_le_pow_right (le_max_right r n) hm
    have hq : q (a (max r n)) = q (a r) :=
      Ideal.Quotient.eq.mpr (SModEq.sub_mem.mp (hd (le_max_left r n)))
    rw [← hq]
    apply SModEq.sub_mem.mpr
    rw [← map_sub]
    exact Submodule.map_le_smul_top (I ^ n) (Ideal.Quotient.mkₐ S (D.level r)).toLinearMap
      ⟨b - a (max r n), hbr, rfl⟩

private theorem moduleLimit_glue {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (D : System R)
    (hD : Function.Bijective D.of) (y : ℕ → N)
    (hy : ∀ n, y (n+1) - y n ∈ D.level n • (⊤ : Submodule R N)) :
    ∃! x : N, ∀ n, x - y n ∈ D.level n • (⊤ : Submodule R N) := by
  classical
  obtain ⟨m, b, d, hd⟩ := Masullo.ADIV.dual_frame (ModuleCat.of R N)
  have hcoord (j : Fin m) (n : ℕ) :
      Ideal.Quotient.mk (D.level n) (d j (y (n+1))) =
        Ideal.Quotient.mk (D.level n) (d j (y n)) := by
    apply (Submodule.Quotient.eq _).mpr
    have hm := Submodule.smul_top_le_comap_smul_top (D.level n) (d j).hom (hy n)
    change (d j).hom (_ - _) ∈ D.level n * ⊤ at hm
    rwa [map_sub, Ideal.mul_top] at hm
  let z (j : Fin m) : D.limit := ⟨fun n => Ideal.Quotient.mk (D.level n) (d j (y n)), by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro n
    exact hcoord j n⟩
  choose a ha using fun j => hD.2 (z j)
  have hres (j : Fin m) (n : ℕ) :
      Ideal.Quotient.mk (D.level n) (a j) = Ideal.Quotient.mk (D.level n) (d j (y n)) :=
    congrArg (fun w : D.limit => w.val n) (ha j)
  refine ⟨∑ j, a j • b j, fun n => ?_, fun x hx => ?_⟩
  · rw [← hd (y n), ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro j _
    rw [← sub_smul]
    exact Submodule.smul_mem_smul ((Submodule.Quotient.eq _).mp (hres j n)) (Submodule.mem_top)
  · refine (hd x).symm.trans (Finset.sum_congr rfl fun j _ => congrArg (· • b j) ?_)
    apply hD.1
    refine (Subtype.ext (funext fun n => ?_)).trans (ha j).symm
    apply (Submodule.Quotient.eq _).mpr
    have hm := Submodule.smul_top_le_comap_smul_top (D.level n) (d j).hom (hx n)
    change (d j).hom (_ - _) ∈ D.level n * ⊤ at hm
    rwa [map_sub, Ideal.mul_top] at hm

end ModuleLimit

/-- Paper: Complete (IV.2.5.4.2), p. 428. N is recovered from its own
factorial reductions. The extra level zero is the zero quotient. -/
theorem empty_module_limit (N : Type) [AddCommGroup N] [Module S N]
    [Module.Finite S N] [Module.Projective S N] :
    ∃ e : N ≃ₗ[S] (baseFactorialSystem G).moduleLimit N,
      ∀ (m : N) (r : ℕ), (e m).val r = Submodule.Quotient.mk m := by
  let D := baseFactorialSystem G
  let K (n : ℕ) := D.level n • (⊤ : Submodule S N)
  let f : N →ₗ[S] D.moduleLimit N :=
    { toFun := fun x => ⟨fun _ => Submodule.Quotient.mk x, fun _ => rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro x y h
    have e := moduleLimit_glue D (factorialScalar_complete G) (fun _ => y)
      (fun n => by rw [sub_self]; exact (K n).zero_mem)
    apply e.unique (fun n => ?_) (fun n => by rw [sub_self]; exact (K n).zero_mem)
    exact (Submodule.Quotient.eq _).mp (congrArg (fun w : D.moduleLimit N => w.val n) h)
  · intro z
    choose y hy using fun n => Submodule.Quotient.mk_surjective (K n) (z.val n)
    have hc (n : ℕ) : y (n+1) - y n ∈ K n := by
      have hz : Submodule.factor (Submodule.smul_mono (D.anti (Nat.le_succ n)) le_rfl)
          (z.val (n+1)) = z.val n := z.property n
      rw [← hy (n+1), ← hy n] at hz
      exact (Submodule.Quotient.eq _).mp hz
    obtain ⟨x, hx, _⟩ := moduleLimit_glue D (factorialScalar_complete G) y hc
    exact ⟨x, Subtype.ext (funext fun n => ((Submodule.Quotient.eq _).mpr (hx n)).trans (hy n))⟩

/-- Paper: Complete (IV.2.5.4.1), p. 428. Empty charts on the point at
r=n+1, with their actual reductions in the deformation site. -/
structure EmptyCharts (s : Sm) where
  point : IsIso s.obj.hom
  T : ℕ → DeformationSiteObj G s
  empty (n) : (T n).chart.U = ∅
  degree (n) : (T n).chart.a = ⦋0⦌
  level (n) : (T n).chart.r.val = n+1
  base (n) : IsIso (T n).chart.Y.hom
  whole (n) : IsIso (T n).etale.hom
  affine (n) : IsAffine (T n).etale.left
  quotient (n) : Function.Surjective (deformationObjAlgMap G (T n)) ∧
    RingHom.ker (deformationObjAlgMap G (T n)) = (baseFactorialSystem G).level (n+1)
  step (n) : T n ⟶ T (n+1)

/-- Paper: Complete (IV.2.5.4.2), p. 428. Evaluation of an arbitrary crystal
on Spec B as compatible sections, with its S-linear structure. -/
@[expose] def pointEvaluation {s : Sm} (E : EmptyCharts G s) (C : LTCrystal G s) :
    Submodule S (∀ n, (ModuleCat.restrictScalars
      (ULift.ringEquiv (R := S)).symm.toRingHom).obj (C.sheaf.obj.obj (op (E.T n)))) :=
  let res := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := S)).symm.toRingHom
  { carrier := {a | ∀ n, (res.map (C.sheaf.obj.map (E.step n).op)).hom (a (n+1)) = a n}
    zero_mem' := fun _ => map_zero _
    add_mem' := fun {_ _} ha hb n =>
      (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
    smul_mem' := fun r _ ha n => (map_smul _ r _).trans (congrArg (r • ·) (ha n)) }

/-- Paper: Complete IV.2.5.4, p. 428. The crystal associated to N on the
point. On affines specify the O_T-linear charts and compatibility on all
base generators. -/
structure IsPointCrystal {s : Sm} (C : LTCrystal G s) (N : Type)
    [AddCommGroup N] [Module S N] where
  point : IsIso s.obj.hom
  value (T : DeformationSiteObj G s) (h : IsAffine T.etale.left) :
    letI := C.action T
    PullbackModule (deformationObjAlgMap G T) N ≃ₗ[Γ(T.etale.left, ⊤)] C.sheaf.obj.obj (op T)
  change {T U : DeformationSiteObj G s} (f : T ⟶ U)
      (h : IsAffine T.etale.left) (k : IsAffine U.etale.left) (m : N) :
    letI := C.action T
    letI := C.action U
    C.sheaf.obj.map f.op (value U k (PullbackModule.tmul _ 1 m)) =
      value T h (PullbackModule.tmul _ 1 m)

section PointTensor

private theorem scalar_naturality {s : Sm} {T U : DeformationSiteObj G s} (f : T ⟶ U) :
    f.schemeHom.appTop.hom.comp (deformationObjAlgMap G U) = deformationObjAlgMap G T := by
  let R (ch : DeformationChart s) := CommRingCat.of (deformationChartRing G ch)
  let a (ch : DeformationChart s) : CommRingCat.of S ⟶ R ch :=
    CommRingCat.ofHom (algebraMap S (deformationChartRing G ch))
  let j : R U.chart ⟶ R T.chart := CommRingCat.ofHom
    (deformationChartRingHom G f.chartHom).toRingHom
  let i (ch : DeformationChart s) := (Scheme.ΓSpecIso (R ch)).inv
  have ha : a U.chart ≫ j = a T.chart :=
    CommRingCat.hom_ext (RingHom.ext (deformationChartRingHom G f.chartHom).commutes)
  have hi : i U.chart ≫ (deformationChartSchemeMap G f.chartHom).appTop = j ≫ i T.chart :=
    (Scheme.ΓSpecIso_inv_naturality j).symm
  have hc : U.etale.hom.appTop ≫ f.schemeHom.appTop =
      (deformationChartSchemeMap G f.chartHom).appTop ≫ T.etale.hom.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun k ↦ k.appTop) f.comm
  have he : (a U.chart ≫ i U.chart ≫ U.etale.hom.appTop) ≫ f.schemeHom.appTop =
      a T.chart ≫ i T.chart ≫ T.etale.hom.appTop := by
    let t := (deformationChartSchemeMap G f.chartHom).appTop
    calc
      _ = a U.chart ≫ i U.chart ≫ (U.etale.hom.appTop ≫ f.schemeHom.appTop) :=
        (Category.assoc _ _ _).trans (congrArg (a U.chart ≫ ·) (Category.assoc _ _ _))
      _ = a U.chart ≫ i U.chart ≫ t ≫ T.etale.hom.appTop :=
        congrArg (fun k ↦ a U.chart ≫ i U.chart ≫ k) hc
      _ = a U.chart ≫ (i U.chart ≫ t) ≫ T.etale.hom.appTop :=
        congrArg (a U.chart ≫ ·) (Category.assoc _ _ _).symm
      _ = a U.chart ≫ (j ≫ i T.chart) ≫ T.etale.hom.appTop :=
        congrArg (fun k ↦ a U.chart ≫ k ≫ T.etale.hom.appTop) hi
      _ = (a U.chart ≫ j) ≫ i T.chart ≫ T.etale.hom.appTop :=
        (congrArg (a U.chart ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ i T.chart ≫ T.etale.hom.appTop) ha
  exact congrArg CommRingCat.Hom.hom he

variable {s : (smoothBSchemes H).FullSubcategory} (N : Type) [AddCommGroup N]
  [Module (PowerSeries (𝓞 H)) N]

private def tensorRestriction {T U : DeformationSiteObj G s} (f : T ⟶ U) :
    PullbackModule (deformationObjAlgMap G U) N →ₛₗ[f.schemeHom.appTop.hom]
      PullbackModule (deformationObjAlgMap G T) N :=
  let p := deformationObjAlgMap G U
  let q := f.schemeHom.appTop.hom
  let e := PullbackModule.congr (scalar_naturality G f) N
  e.toLinearMap.comp (PullbackModule.liftSemi p q (PullbackModule.toBase (q.comp p) N))

private theorem tensorRestriction_tmul {T U : DeformationSiteObj G s} (f : T ⟶ U)
    (a : Γ(U.etale.left, ⊤)) (m : N) :
    tensorRestriction G N f (PullbackModule.tmul _ a m) =
      PullbackModule.tmul _ (f.schemeHom.appTop.hom a) m := by
  simp only [tensorRestriction, LinearMap.comp_apply, PullbackModule.liftSemi_tmul,
    PullbackModule.toBase_apply, PullbackModule.smul_tmul, mul_one]
  exact PullbackModule.congr_tmul (scalar_naturality G f) _ _

private def tensorObj (T : DeformationSiteObj G s) : ModuleCat.{0} S :=
  letI := Module.compHom (PullbackModule (deformationObjAlgMap G T) N) (deformationObjAlgMap G T)
  ModuleCat.of S (PullbackModule (deformationObjAlgMap G T) N)

private def tensorMap {T U : DeformationSiteObj G s} (f : T ⟶ U) :
    tensorObj G N U ⟶ tensorObj G N T :=
  letI := Module.compHom (PullbackModule (deformationObjAlgMap G U) N) (deformationObjAlgMap G U)
  letI := Module.compHom (PullbackModule (deformationObjAlgMap G T) N) (deformationObjAlgMap G T)
  ModuleCat.ofHom (R := S) (X := tensorObj G N U) (Y := tensorObj G N T)
    { toFun := fun x => tensorRestriction G N f x
      map_add' := map_add (tensorRestriction G N f)
      map_smul' := fun a m => by
        exact (map_smulₛₗ (tensorRestriction G N f) (deformationObjAlgMap G U a) m).trans
          (congrArg (· • tensorRestriction G N f m) (RingHom.congr_fun (scalar_naturality G f) a)) }

private def tensorPresheaf (s : Sm) : (DeformationSiteObj G s)ᵒᵖ ⥤ ModuleCat.{0} S where
  obj T := tensorObj G N T.unop
  map f := tensorMap G N f.unop
  map_id T := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    suffices ∀ z, tensorRestriction G N (𝟙 T.unop) z = z from this x
    intro z
    induction z using PullbackModule.inductionOn with
    | tmul a m =>
      rw [tensorRestriction_tmul]
      exact congrArg (fun b => PullbackModule.tmul _ b m)
        (ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := T.unop.etale.left)) a)
    | add _ _ hx hy => rw [map_add, hx, hy]
  map_comp {T U V} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    suffices ∀ z, tensorRestriction G N (g.unop ≫ f.unop) z =
        tensorRestriction G N g.unop (tensorRestriction G N f.unop z) from this x
    intro z
    induction z using PullbackModule.inductionOn with
    | tmul a m =>
      rw [tensorRestriction_tmul, tensorRestriction_tmul, tensorRestriction_tmul]
      exact congrArg (fun b => PullbackModule.tmul _ b m)
        (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop g.unop.schemeHom f.unop.schemeHom) a)
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

-- Glue the coordinates in the ambient finite power, then project back to the retract.
private theorem retract_sheaf {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
    (P Q : Dᵒᵖ ⥤ Type 1) (h : Presieve.IsSheaf J Q) (n : ℕ)
    (i : ∀ T : D, P.obj (op T) → Fin n → Q.obj (op T))
    (p : ∀ T : D, (Fin n → Q.obj (op T)) → P.obj (op T))
    (hi : ∀ {T U : D} (f : T ⟶ U) x j, i T (P.map f.op x) j = Q.map f.op (i U x j))
    (hp : ∀ {T U : D} (f : T ⟶ U) x, P.map f.op (p U x) = p T (fun j => Q.map f.op (x j)))
    (hid : ∀ T x, p T (i T x) = x) : Presieve.IsSheaf J P := by
  intro X W hW a ha
  let b (j : Fin n) : Presieve.FamilyOfElements Q (W : Presieve X) :=
    fun Y f hf => i Y (a f hf) j
  have hb (j) : (b j).Compatible := by
    intro Y Z U f g u v hu hv e
    exact (hi f _ j).symm.trans ((congrArg (fun x => i U x j) (ha f g hu hv e)).trans (hi g _ j))
  let y (j) := (h W hW (b j) (hb j)).choose
  refine ⟨p X y, ?_, ?_⟩
  · intro Y f hf
    exact (hp f y).trans ((congrArg (p Y) (funext fun j =>
      (h W hW (b j) (hb j)).choose_spec.1 f hf)).trans (hid Y _))
  · intro x hx
    refine (hid X x).symm.trans (congrArg (p X) (funext fun j => ?_))
    apply (h W hW (b j) (hb j)).choose_spec.2
    intro Y f hf
    exact (hi f x j).symm.trans (congrArg (fun u => i Y u j) (hx f hf))

private theorem tensor_pi_in {n : ℕ} (i : N →ₗ[S] (Fin n → S))
    {T U : DeformationSiteObj G s} (f : T ⟶ U) (x : PullbackModule (deformationObjAlgMap G U) N)
    (j : Fin n) :
    PullbackModule.piEquiv _ n (PullbackModule.map _ i (tensorRestriction G N f x)) j =
      f.schemeHom.appTop.hom (PullbackModule.piEquiv _ n (PullbackModule.map _ i x) j) := by
  induction x using PullbackModule.inductionOn with
  | tmul a m =>
    simp only [tensorRestriction_tmul, PullbackModule.map_tmul, PullbackModule.piEquiv_tmul,
      map_mul]
    exact congrArg (f.schemeHom.appTop.hom a * ·)
      (RingHom.congr_fun (scalar_naturality G f) (i m j)).symm
  | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem tensor_pi_out {n : ℕ} (p : (Fin n → S) →ₗ[S] N)
    {T U : DeformationSiteObj G s} (f : T ⟶ U) (x : Fin n → Γ(U.etale.left, ⊤)) :
    tensorRestriction G N f (PullbackModule.map _ p
      ((PullbackModule.piEquiv (deformationObjAlgMap G U) n).symm x)) =
      PullbackModule.map _ p ((PullbackModule.piEquiv (deformationObjAlgMap G T) n).symm
        (fun j => f.schemeHom.appTop.hom (x j))) := by
  obtain ⟨y, rfl⟩ := (PullbackModule.piEquiv (deformationObjAlgMap G U) n).surjective x
  have eq := funext (tensor_pi_in G (Fin n → S) LinearMap.id f y)
  simp only [PullbackModule.map_id, LinearMap.id_apply] at eq
  rw [← eq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  clear eq
  induction y using PullbackModule.inductionOn with
  | tmul a m => rw [PullbackModule.map_tmul, tensorRestriction_tmul, tensorRestriction_tmul,
      PullbackModule.map_tmul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem tensor_sheaf (s : Sm) [Module.Finite S N] [Module.Projective S N] :
    Presheaf.IsSheaf (deformationSiteTopology G s) (tensorPresheaf G N s ⋙ moduleCatLift S) := by
  let L := deformationStructureSheaf G s
  let e (T : DeformationSiteObj G s) : L.obj.obj (op T) ≃ Γ(T.etale.left, ⊤) :=
    (deformationStructureSheaf_obj_iso G T).toLinearEquiv.toEquiv.trans Equiv.ulift
  have he {T U : DeformationSiteObj G s} (f : T ⟶ U) x :
      e T (L.obj.map f.op x) = f.schemeHom.appTop.hom (e U x) :=
    deformationStructureSheaf_map_apply G f x
  obtain ⟨n, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective S N
  let k (T : DeformationSiteObj G s) := deformationObjAlgMap G T
  let u (T : DeformationSiteObj G s) := PullbackModule.piEquiv (k T) n
  let a (T : DeformationSiteObj G s) (x : PullbackModule (k T) N) :=
    u T (PullbackModule.map (k T) i x)
  let b (T : DeformationSiteObj G s) (x : Fin n → Γ(T.etale.left, ⊤)) :=
    PullbackModule.map (k T) p ((u T).symm x)
  let W := forget (ModuleCat.{1} (ULift.{1} S))
  have hL := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ W).mp L.property)
  refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ W).mpr
    ((isSheaf_iff_isSheaf_of_type _ _).mpr (retract_sheaf _ _ hL n
      (fun T x j => (e T).symm (a T x.down j))
      (fun T x => ULift.up (b T fun j => e T (x j))) ?_ ?_ ?_))
  · intro T U f x j
    apply (e T).injective
    exact ((e T).apply_symm_apply _).trans ((tensor_pi_in G N i f x.down j).trans
      ((congrArg f.schemeHom.appTop.hom ((e U).apply_symm_apply _).symm).trans (he f _).symm))
  · intro T U f x
    apply ULift.ext
    exact (tensor_pi_out G N p f (fun j => e U (x j))).trans
      (congrArg (b T) (funext fun j => (he f (x j)).symm))
  · intro T x
    apply ULift.ext
    have hab : b T (a T x.down) = x.down := by
      dsimp only [b, a]
      rw [LinearEquiv.symm_apply_apply]
      have hh := PullbackModule.map_comp (k T) p i
      rw [hpi, PullbackModule.map_id] at hh
      exact DFunLike.congr_fun hh.symm x.down
    exact (congrArg (b T) (funext fun j => (e T).apply_symm_apply _)).trans hab

private theorem tensor_change {T U : DeformationSiteObj G s} (f : T ⟶ U) :
    ∃ e : PullbackModule f.schemeHom.appTop.hom
        (ULift.{1} (PullbackModule (deformationObjAlgMap G U) N)) ≃ₗ[Γ(T.etale.left, ⊤)]
        ULift.{1} (PullbackModule (deformationObjAlgMap G T) N),
      ∀ x, e (PullbackModule.tmul _ 1 x) = ULift.up (tensorRestriction G N f x.down) := by
  let u := deformationObjAlgMap G U
  let r := f.schemeHom.appTop.hom
  let w := (PullbackModule.compEquiv u r N).trans (PullbackModule.congr (scalar_naturality G f) N)
  refine ⟨(PullbackModule.mapEquiv r ULift.moduleEquiv).trans (w.trans ULift.moduleEquiv.symm), ?_⟩
  rintro ⟨x⟩
  suffices w (PullbackModule.tmul r 1 x) = tensorRestriction G N f x by
    rw [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul]
    exact congrArg ULift.up this
  induction x using PullbackModule.inductionOn with
  | tmul a m =>
    simp only [w, u, r, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, one_mul,
      PullbackModule.congr_tmul, tensorRestriction_tmul]
  | add _ _ hx hy => rw [PullbackModule.tmul_add, map_add, map_add, hx, hy]

end PointTensor

/-- Paper: Complete IV.2.5.4, p. 428. Existence of the attached crystal. -/
theorem tilde_exists (s : Sm) (hs : IsIso s.obj.hom)
    (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] [Module.Projective S N] :
    ∃ C : LTCrystal G s, Nonempty (IsPointCrystal G C N) := by
  let C : LTCrystal G s :=
    { sheaf := ⟨tensorPresheaf G N s ⋙ moduleCatLift S, tensor_sheaf G N s⟩
      action := fun T => inferInstanceAs
        (Module Γ(T.etale.left, ⊤) (ULift.{1} (PullbackModule (deformationObjAlgMap G T) N)))
      compatible := fun _ _ _ => rfl
      map_smul := fun f r m => congrArg ULift.up (map_smulₛₗ (tensorRestriction G N f) r m.down)
      locallyFree := fun T _ => by
        let p := deformationObjAlgMap G T
        let e : PullbackModule p N ≃ₗ[Γ(T.etale.left, ⊤)] ULift.{1} (PullbackModule p N) :=
          ULift.moduleEquiv.symm
        have : Module.Finite Γ(T.etale.left, ⊤) (PullbackModule p N) :=
          inferInstanceAs (Module.Finite (ScalarTarget p) (ScalarTarget p ⊗[S] N))
        have : Module.Projective Γ(T.etale.left, ⊤) (PullbackModule p N) :=
          inferInstanceAs (Module.Projective (ScalarTarget p) (ScalarTarget p ⊗[S] N))
        have he : Module.Finite Γ(T.etale.left, ⊤) (ULift.{1} (PullbackModule p N)) :=
          Module.Finite.equiv e
        have hp : Module.Projective Γ(T.etale.left, ⊤) (ULift.{1} (PullbackModule p N)) :=
          Module.Projective.of_equiv e
        exact ⟨he, hp⟩
      change := fun f _ _ => tensor_change G N f }
  refine ⟨C, ⟨⟨hs, fun T _ =>
    (ULift.moduleEquiv (R := Γ(T.etale.left, ⊤))
      (M := PullbackModule (deformationObjAlgMap G T) N)).symm, ?_⟩⟩⟩
  intro T U f _ _ m
  exact congrArg ULift.up ((tensorRestriction_tmul G N f 1 m).trans
    (congrArg (fun a => PullbackModule.tmul (deformationObjAlgMap G T) a m)
      (map_one f.schemeHom.appTop.hom)))

/-- Paper: Complete (IV.2.5.4.4), p. 429. Base change on the empty charts,
with the reduction squares. No Frobenius data are required. -/
structure EmptyBaseChange {s : Sm} (E : EmptyCharts G s) (C : LTCrystal G s)
    (N : Type) [AddCommGroup N] [Module S N] where
  level (n : ℕ) :
    letI := C.action (E.T n)
    PullbackModule (deformationObjAlgMap G (E.T n)) N ≃ₗ[Γ((E.T n).etale.left, ⊤)]
      C.sheaf.obj.obj (op (E.T n))
  reduction (n : ℕ) (m : N) :
    letI := C.action (E.T n)
    letI := C.action (E.T (n+1))
    C.sheaf.obj.map (E.step n).op (level (n+1) (PullbackModule.tmul _ 1 m)) =
      level n (PullbackModule.tmul _ 1 m)

/-- Paper: Complete (IV.2.5.4.2), p. 428. Restrict the crystal of N
to the empty charts and their reductions. -/
def IsPointCrystal.onEmpty {s : Sm} {C : LTCrystal G s} {N : Type}
    [AddCommGroup N] [Module S N] (b : IsPointCrystal G C N) (E : EmptyCharts G s) :
    EmptyBaseChange G E C N where
  level n := b.value (E.T n) (E.affine n)
  reduction n m := b.change (E.step n) (E.affine n) (E.affine (n+1)) m

section PointEvaluation

private theorem pullback_generator_quotient {R A : Type} {N : Type*} [CommRing R] [CommRing A]
    [AddCommGroup N] [Module R N] (f : R →+* A) (hf : Function.Surjective f) :
    letI : Module R (PullbackModule f N) :=
      inferInstanceAs (Module R (ScalarTarget f ⊗[R] N))
    ∃ e : PullbackModule f N ≃ₗ[R] N ⧸ (RingHom.ker f • (⊤ : Submodule R N)),
      ∀ m, e (PullbackModule.tmul f 1 m) = Submodule.Quotient.mk m := by
  let e := (ScalarTarget.ringEquiv f).trans (RingHom.quotientKerEquivOfSurjective hf).symm
  let a : ScalarTarget f ≃ₗ[R] R ⧸ RingHom.ker f :=
    { e.toAddEquiv with
      map_smul' := fun r x => by
        change e (algebraMap R (ScalarTarget f) r * x) = _
        rw [map_mul]
        change e (algebraMap R (ScalarTarget f) r) * e x =
          Ideal.Quotient.mk (RingHom.ker f) r * e x
        exact congrArg (· * e x) (RingHom.quotientKerEquivOfSurjective_symm_apply hf r) }
  let b := TensorProduct.congr a (LinearEquiv.refl R N)
  let q := TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker f)
  refine ⟨b.trans q, ?_⟩
  intro m
  change q (b ((1 : ScalarTarget f) ⊗ₜ[R] m)) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  have ha : a (1 : ScalarTarget f) = 1 := map_one e
  rw [ha, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]

private theorem emptyChart_generators {s : Sm} (E : EmptyCharts G s) (C : LTCrystal G s)
    (N : Type) [AddCommGroup N] [Module S N] (b : EmptyBaseChange G E C N) (n : ℕ) :
    letI := C.action (E.T n)
    let v := fun m : N => b.level n (PullbackModule.tmul _ 1 m)
    Function.Surjective v ∧ ∀ x y, v x = v y ↔
      x - y ∈ (baseFactorialSystem G).level (n+1) • (⊤ : Submodule S N) := by
  letI := C.action (E.T n)
  let p := deformationObjAlgMap G (E.T n)
  obtain ⟨a, ha⟩ := pullback_generator_quotient (N := N) p (E.quotient n).1
  refine ⟨?_, fun x y => ?_⟩
  · intro z
    obtain ⟨y, rfl⟩ := (b.level n).surjective z
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (a y)
    exact ⟨m, congrArg (b.level n) (a.injective ((ha m).trans hm))⟩
  · change b.level n (PullbackModule.tmul p 1 x) = b.level n (PullbackModule.tmul p 1 y) ↔ _
    rw [(b.level n).injective.eq_iff, ← a.injective.eq_iff, ha, ha, Submodule.Quotient.eq]
    change _ ∈ RingHom.ker p • (⊤ : Submodule S N) ↔ _
    rw [(E.quotient n).2]

end PointEvaluation

/-- Paper: Complete (IV.2.5.4.2), p. 428. Evaluation recovers the given
module by the prescribed comparison at every level. -/
theorem point_evaluation {s : Sm} (E : EmptyCharts G s) (C : LTCrystal G s)
    (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] [Module.Projective S N]
    (b : EmptyBaseChange G E C N) :
    ∃ e : N ≃ₗ[S] pointEvaluation G E C, ∀ m n,
      letI := C.action (E.T n)
      (e m).val n = b.level n (PullbackModule.tmul _ 1 m) := by
  let D := baseFactorialSystem G
  let K (n : ℕ) := D.level n • (⊤ : Submodule S N)
  let res := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := S)).symm.toRingHom
  let v (n : ℕ) (m : N) : res.obj (C.sheaf.obj.obj (op (E.T n))) :=
    letI := C.action (E.T n)
    b.level n (PullbackModule.tmul _ 1 m)
  have ve (n : ℕ) (x y : N) : v n x = v n y ↔ x - y ∈ K (n+1) :=
    (emptyChart_generators G E C N b n).2 x y
  have vs (n : ℕ) : Function.Surjective (v n) := (emptyChart_generators G E C N b n).1
  let f : N →ₗ[S] pointEvaluation G E C :=
    { toFun := fun m => ⟨fun n => v n m, fun n => b.reduction n m⟩
      map_add' := fun x y => Subtype.ext (funext fun n => by
        letI := C.action (E.T n)
        change b.level n (PullbackModule.tmul _ 1 (x + y)) = _
        rw [PullbackModule.tmul_add, map_add]
        rfl)
      map_smul' := fun a x => Subtype.ext (funext fun n => by
        letI := C.action (E.T n)
        let p := deformationObjAlgMap G (E.T n)
        change b.level n (PullbackModule.tmul p 1 (a • x)) =
          (ULift.up a : ULift.{1} S) • v n x
        calc
          _ = p a • (show C.sheaf.obj.obj (op (E.T n)) from v n x) := by
            rw [PullbackModule.tmul_smul, one_mul]
            have he := PullbackModule.smul_tmul p (p a) 1 x
            rw [mul_one] at he
            rw [← he]
            exact (b.level n).map_smul (p a) (PullbackModule.tmul p 1 x)
          _ = _ := (C.compatible (E.T n) a (v n x)).symm) }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro x y h
    have hx (n : ℕ) : x - y ∈ K (n+1) :=
      (ve n x y).mp (congrArg (fun w : pointEvaluation G E C => w.val n) h)
    have e := moduleLimit_glue D (factorialScalar_complete G) (fun _ => y)
      (fun n => by rw [sub_self]; exact (K n).zero_mem)
    apply e.unique _ (fun n => by rw [sub_self]; exact (K n).zero_mem)
    intro n
    exact Submodule.smul_mono (D.anti (Nat.le_succ n)) le_rfl (hx n)
  · intro z
    choose y hy using fun n => vs n (z.val n)
    let w (n : ℕ) := match n with
      | 0 => y 0
      | n+1 => y n
    have hw (n : ℕ) : w (n+1) - w n ∈ K n := by
      cases n with
      | zero => rw [show w 1 = w 0 from rfl, sub_self]; exact (K 0).zero_mem
      | succ n =>
        apply (ve n (y (n+1)) (y n)).mp
        have hz := z.property n
        rw [← hy (n+1), ← hy n] at hz
        exact (b.reduction n (y (n+1))).symm.trans hz
    obtain ⟨x, hx, _⟩ := moduleLimit_glue D (factorialScalar_complete G) w hw
    exact ⟨x, Subtype.ext (funext fun n =>
      ((ve n x (y n)).mpr (hx (n+1))).trans (hy n))⟩

section EmptyArrows

variable {s : (smoothBSchemes H).FullSubcategory}

private theorem emptyChart_surj (T : DeformationSiteObj G s)
    (h : T.chart.U = ∅) (hy : IsIso T.chart.Y.hom) (hs : IsIso s.obj.hom)
    (ht : IsIso T.etale.hom) : Function.Surjective (deformationObjAlgMap G T) := by
  let ch := T.chart
  let I := Fin (ch.a.len + 1) × ch.U
  have : IsEmpty I := ⟨fun a => Finset.notMem_empty a.2.val (h ▸ a.2.property)⟩
  let f := Scheme.Spec.preimage (ch.Y.hom ≫ s.obj.hom)
  have : IsIso (Scheme.Spec.map f) := by
    rw [show Scheme.Spec.map f = _ from Scheme.Spec.map_preimage (ch.Y.hom ≫ s.obj.hom)]
    exact inferInstanceAs (IsIso (T.chart.Y.hom ≫ s.obj.hom))
  have : IsIso f := isIso_of_reflects_iso f Scheme.Spec
  have hf : Function.Injective f.unop.hom := (ConcreteCategory.bijective_of_isIso f.unop).1
  let K := RingHom.ker (presentationMap H (fun _ : I => (0 : 𝓞 H)))
  have hk : deformationChartKer ch = K := by
    ext p
    obtain ⟨a, rfl⟩ := (MvPolynomial.isEmptyRingEquiv S I).symm.surjective p
    simp only [MvPolynomial.isEmptyRingEquiv_symm_apply, deformationChartKer, K,
      RingHom.mem_ker, presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact map_eq_zero_iff f.unop.hom hf
  have ha : Function.Surjective (algebraMap S (adamsEnvelope G (deformationChartKer ch))) := by
    rw [hk]
    exact empty_surj G _
  let e := deformationChartRingEquiv G ch
  have hr : Function.Surjective (algebraMap S (deformationChartRing G ch)) := by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, rfl⟩ := ha z
    exact ⟨a, (e.commutes a).symm⟩
  let R := CommRingCat.of (deformationChartRing G ch)
  have ht' := (ConcreteCategory.bijective_of_isIso (T.etale.hom.app ⊤)).2
  have hi := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2
  exact ht'.comp (hi.comp hr)

private def emptyArrow {T U : DeformationSiteObj G s}
    (h : U.chart.U = ∅) (hy : IsIso U.chart.Y.hom) (ht : IsIso U.etale.hom)
    (hr : T.chart.r ≤ U.chart.r) (θ : U.chart.a ⟶ T.chart.a) : T ⟶ U :=
  let y := Scheme.Spec.preimage (T.chart.Y.hom ≫ inv U.chart.Y.hom)
  let p : T.chart ⟶ U.chart :=
    ⟨MorphismProperty.CostructuredArrow.homMk y trivial
      ((congrArg (· ≫ U.chart.Y.hom) (Scheme.Spec.map_preimage _)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (T.chart.Y.hom ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))),
      fun a ha => False.elim (Finset.notMem_empty a (h ▸ ha)),
      θ, hr⟩
  ⟨p, (T.etale.hom ≫ deformationChartSchemeMap G p) ≫ inv U.etale.hom, by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

private theorem emptyArrow_ext {T U : DeformationSiteObj G s} (hy : IsIso U.chart.Y.hom)
    (ht : IsIso U.etale.hom) (f k : T ⟶ U) (he : f.chartHom.θ = k.chartHom.θ) : f = k := by
  have h : f.chartHom = k.chartHom := by
    refine DeformationChartHom.ext (MorphismProperty.CostructuredArrow.Hom.ext ?_) he
    apply Scheme.Spec.map_injective
    exact (cancel_mono U.chart.Y.hom).mp (f.chartHom.y.w.trans k.chartHom.y.w.symm)
  refine DeformationSiteHom.ext h ((cancel_mono U.etale.hom).mp ?_)
  rw [f.comm, k.comm, h]

private theorem restrict_surj (C : LTCrystal G s) {T U : DeformationSiteObj G s} (f : T ⟶ U)
    (ht : IsAffine T.etale.left) (hu : IsAffine U.etale.left)
    (hs : Function.Surjective (deformationObjAlgMap G T)) :
    Function.Surjective (C.sheaf.obj.map f.op) := by
  let := C.action T
  let := C.action U
  obtain ⟨e, he⟩ := C.change f ht hu
  have h : Function.Surjective f.schemeHom.appTop.hom := by
    intro x
    obtain ⟨a, rfl⟩ := hs x
    exact ⟨_, RingHom.congr_fun (scalar_naturality G f) a⟩
  obtain ⟨q, hq⟩ := pullback_generator_quotient
    (N := C.sheaf.obj.obj (op U)) f.schemeHom.appTop.hom h
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (q z)
  exact ⟨m, (he m).symm.trans (congrArg e (q.injective ((hq m).trans hm)))⟩

variable (E : EmptyCharts G s) (C : LTCrystal G s)

private theorem emptyEnd (n : ℕ) (f : E.T n ⟶ E.T n) : f = 𝟙 _ := by
  apply emptyArrow_ext G (E.base n) (E.whole n)
  have : Subsingleton ((E.T n).chart.a ⟶ (E.T n).chart.a) := by
    rw [E.degree]
    infer_instance
  exact Subsingleton.elim _ _

-- A choice of vertex gives a map to degree zero. Factor through the empty
-- chart of the original degree to see that all vertices act identically.
private theorem empty_independent {T : DeformationSiteObj G s} (n : ℕ) (f k : T ⟶ E.T n) :
    C.sheaf.obj.map f.op = C.sheaf.obj.map k.op := by
  let ch := { (E.T n).chart with a := T.chart.a }
  let A : DeformationSiteObj G s :=
    ⟨ch, MorphismProperty.Over.mk ⊤ (𝟙 (deformationChartScheme G ch)) inferInstance⟩
  have hw : IsIso A.etale.hom := inferInstanceAs (IsIso (𝟙 (deformationChartScheme G ch)))
  have ha : IsAffine A.etale.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (deformationChartRing G ch))))
  let u : T ⟶ A := emptyArrow G (E.empty n) (E.base n) hw f.chartHom.levelLE (𝟙 _)
  let p : E.T n ⟶ A := emptyArrow G (E.empty n) (E.base n) hw le_rfl
    (SimplexCategory.const _ _ 0)
  let q (v : T ⟶ E.T n) : A ⟶ E.T n :=
    emptyArrow G (E.empty n) (E.base n) (E.whole n) le_rfl v.chartHom.θ
  have fac (v) : u ≫ q v = v :=
    emptyArrow_ext G (E.base n) (E.whole n) _ _ (Category.comp_id v.chartHom.θ)
  have invq (v) : C.sheaf.obj.map (q v).op ≫ C.sheaf.obj.map p.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, emptyEnd G E n (p ≫ q v), op_id, C.sheaf.obj.map_id]
  have hm : Epi (C.sheaf.obj.map (q f).op) :=
    (ModuleCat.epi_iff_surjective _).mpr (restrict_surj G C (q f) ha (E.affine n)
      (emptyChart_surj G A (E.empty n) (E.base n) E.point hw))
  have hinv : C.sheaf.obj.map p.op ≫ C.sheaf.obj.map (q f).op = 𝟙 _ := by
    apply (cancel_epi (C.sheaf.obj.map (q f).op)).mp
    rw [← Category.assoc, invq, Category.id_comp, Category.comp_id]
  have eq : C.sheaf.obj.map (q f).op = C.sheaf.obj.map (q k).op := by
    calc
      _ = (C.sheaf.obj.map (q k).op ≫ C.sheaf.obj.map p.op) ≫ C.sheaf.obj.map (q f).op := by
        rw [invq, Category.id_comp]
      _ = _ := by rw [Category.assoc, hinv, Category.comp_id]
  exact (congrArg (fun v : T ⟶ E.T n => C.sheaf.obj.map v.op) (fac f).symm).trans
    (by rw [op_comp, Functor.map_comp, eq, ← Functor.map_comp, ← op_comp, fac])

-- Start at the first admissible level. The reduction squares identify the
-- images of the generators at every higher level.
private theorem empty_restrict (N : Type) [AddCommGroup N] [Module S N]
    (b : EmptyBaseChange G E C N) (T : DeformationSiteObj G s) (ht : IsAffine T.etale.left) :
    letI := C.action T
    ∃ e : PullbackModule (deformationObjAlgMap G T) N ≃ₗ[Γ(T.etale.left, ⊤)]
        C.sheaf.obj.obj (op T), ∀ n (f : T ⟶ E.T n) (m : N),
      letI := C.action (E.T n)
      C.sheaf.obj.map f.op (b.level n (PullbackModule.tmul _ 1 m)) =
        e (PullbackModule.tmul _ 1 m) := by
  let := C.action T
  let j := T.chart.r.val - 1
  have hj : T.chart.r ≤ (E.T j).chart.r := by
    apply (PNat.coe_le_coe _ _).mp
    rw [E.level]
    exact Nat.sub_le_iff_le_add.mp (le_refl j)
  let u : T ⟶ E.T j :=
    emptyArrow G (E.empty j) (E.base j) (E.whole j) hj (SimplexCategory.const _ _ 0)
  let := C.action (E.T j)
  obtain ⟨w, hw⟩ := C.change u ht (E.affine j)
  let e := (PullbackModule.congr (scalar_naturality G u).symm N).trans
    ((PullbackModule.compEquiv (deformationObjAlgMap G (E.T j)) u.schemeHom.appTop.hom N).symm.trans
      ((PullbackModule.mapEquiv u.schemeHom.appTop.hom (b.level j)).trans w))
  refine ⟨e, ?_⟩
  intro n f m
  have hle : j ≤ n := by
    have h := (PNat.coe_le_coe _ _).mpr f.chartHom.levelLE
    rw [E.level] at h
    exact Nat.sub_le_iff_le_add.mpr h
  induction n, hle using Nat.le_induction with
  | base =>
    rw [empty_independent G E C j f u]
    simp only [e, LinearEquiv.trans_apply, PullbackModule.congr_tmul,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul, hw]
  | succ n hn ih =>
    have hl : T.chart.r ≤ (E.T n).chart.r :=
      hj.trans ((PNat.coe_le_coe _ _).mp (by rw [E.level, E.level]; exact Nat.succ_le_succ hn))
    let v : T ⟶ E.T n :=
      emptyArrow G (E.empty n) (E.base n) (E.whole n) hl (SimplexCategory.const _ _ 0)
    rw [empty_independent G E C _ f (v ≫ E.step n), op_comp, Functor.map_comp,
      ModuleCat.comp_apply, b.reduction]
    exact ih v

end EmptyArrows

/-- Paper: Complete IV.2.5.4, p. 428. Reconstruction on all charts from
the compatible identifications on the point. -/
theorem point_reconstruction {s : Sm} (E : EmptyCharts G s) (C : LTCrystal G s)
    (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] [Module.Projective S N]
    (b : EmptyBaseChange G E C N) :
    ∃ u : IsPointCrystal G C N, ∀ n, u.value (E.T n) (E.affine n) = b.level n := by
  choose e he using empty_restrict G E C N b
  have hchange {T U : DeformationSiteObj G s} (f : T ⟶ U) (ht : IsAffine T.etale.left)
      (hu : IsAffine U.etale.left) (m : N) :
      C.sheaf.obj.map f.op (e U hu (PullbackModule.tmul _ 1 m)) =
        e T ht (PullbackModule.tmul _ 1 m) := by
    let n := U.chart.r.val
    have hn : U.chart.r ≤ (E.T n).chart.r :=
      (PNat.coe_le_coe _ _).mp (by rw [E.level]; exact Nat.le_succ _)
    let v : U ⟶ E.T n :=
      emptyArrow G (E.empty n) (E.base n) (E.whole n) hn (SimplexCategory.const _ _ 0)
    rw [← he U hu n v m, ← he T ht n (f ≫ v) m, op_comp, Functor.map_comp, ModuleCat.comp_apply]
  refine ⟨⟨E.point, e, hchange⟩, fun n => ?_⟩
  let := C.action (E.T n)
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  have h := he (E.T n) (E.affine n) n (𝟙 _) m
  rw [op_id, C.sheaf.obj.map_id, ModuleCat.id_apply] at h
  exact h.symm

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. Finite projective
cohomology supported in a finite interval. -/
@[expose] def boundedProjectiveCohomology {A : Type} [CommRing A]
    (K : DerivedCategory (ModuleCat.{0} A)) : Prop :=
  (∀ a, Module.Finite A (coh K a) ∧ Module.Projective A (coh K a)) ∧
    ∃ l u : ℤ, ∀ a : ℤ, (a < l ∨ u < a) → IsZero (coh K a)

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. Lifts to cycles give
a quasi-isomorphism from the graded cohomology with zero differentials. -/
theorem pointImage_split {A : Type} [CommRing A] (K : DerivedCategory (ModuleCat.{0} A))
    (h : boundedProjectiveCohomology K) :
    let H : CochainComplex (ModuleCat.{0} A) ℤ :=
      { X := coh K
        d := fun _ _ => 0
        shape := fun _ _ _ => rfl }
    ∃ f : H ⟶ DerivedCategory.Q.objPreimage K, QuasiIso f := by
  intro H
  let L := DerivedCategory.Q.objPreimage K
  let e (a : ℤ) : coh K a ≅ L.homology a :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).mapIso
      (DerivedCategory.Q.objObjPreimageIso K)).symm ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) a).app L
  have hlift (a : ℤ) :
      ∃ s : (coh K a) →ₗ[A] L.cycles a, (L.homologyπ a).hom.comp s = (e a).hom.hom := by
    have : Module.Projective A (coh K a) := (h.1 a).2
    exact Module.projective_lifting_property (L.homologyπ a).hom (e a).hom.hom
      ((ModuleCat.epi_iff_surjective (L.homologyπ a)).mp inferInstance)
  let σ (a : ℤ) : coh K a ⟶ L.cycles a := ModuleCat.ofHom (hlift a).choose
  have hσ (a : ℤ) : σ a ≫ L.homologyπ a = (e a).hom :=
    ModuleCat.hom_ext (hlift a).choose_spec
  let f : H ⟶ L :=
    { f := fun a => σ a ≫ L.iCycles a
      comm' := fun a b _ => by
        change (σ a ≫ L.iCycles a) ≫ L.d a b = 0 ≫ (σ b ≫ L.iCycles b)
        rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero, zero_comp] }
  refine ⟨f, ?_⟩
  apply (quasiIso_iff f).mpr
  intro a
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hc : HomologicalComplex.cyclesMap f a = H.iCycles a ≫ σ a := by
    apply (cancel_mono (L.iCycles a)).mp
    rw [HomologicalComplex.cyclesMap_i, Category.assoc]
  have hπ : IsIso (H.homologyπ a) := H.isIso_homologyπ _ _ rfl rfl
  have hi : IsIso (H.iCycles a) := H.isIso_iCycles _ _ rfl rfl
  have he : HomologicalComplex.homologyMap f a =
      inv (H.homologyπ a) ≫ H.iCycles a ≫ (e a).hom := by
    apply (cancel_epi (H.homologyπ a)).mp
    rw [HomologicalComplex.homologyπ_naturality, hc, Category.assoc, hσ,
      IsIso.hom_inv_id_assoc]
  rw [he]
  infer_instance

section PointComparison

open CochainComplex.DerivedExtensionScalars

-- Adapted from the pinned StacksFrontier files ExactFunctorExtendHomology,
-- AffineChartSourceComparison/Mates and DerivedExtensionScalarsTopDegree.
-- Only the split case is needed, in all degrees, with no flatness of f.
section Exact

open CategoryTheory.Functor
variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]

/-- At a representative, restriction of scalars commutes with cohomology
by the comparison on complexes, conjugated by the two factorization isomorphisms. -/
private theorem mapDerivedCategoryHomologyIso_hom_app_Q (F' : C₁ ⥤ C₂) [F'.Additive]
    [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] (n : ℤ) (K : CochainComplex C₁ ℤ) :
    (F'.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor C₂ n).map (F'.mapDerivedCategoryFactors.hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors C₂ n).hom.app
            ((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
          (F'.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app K ≫
            F'.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app K) := by
  simp only [Functor.mapDerivedCategoryHomologyIso, Functor.mapDerivedCategoryHomologyIsoAux,
    Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Localization.Lifting.compRight_iso]
  rfl

end Exact

section
universe v v' u u'

variable {B : Type u} {D : Type u'} [Category.{v} B] [Category.{v'} D] [Abelian B] [Abelian D]

/-- `CategoryTheory.ShortComplex.mapHomologyIso` against the projection from the cycles. -/
private lemma homologyπ_mapHomologyIso_hom (T : ShortComplex B) (G' : B ⥤ D) [G'.Additive]
    [G'.PreservesLeftHomologyOf T] :
    (T.map G').homologyπ ≫ (T.mapHomologyIso G').hom =
      (T.mapCyclesIso G').hom ≫ G'.map T.homologyπ := by
  let h := T.homologyData.left
  have hA : (T.mapHomologyIso G').hom =
      (h.map G').homologyIso.hom ≫ G'.map h.homologyIso.inv :=
    congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq h G')
  have hB : (T.mapCyclesIso G').hom =
      (h.map G').cyclesIso.hom ≫ G'.map h.cyclesIso.inv :=
    congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq h G')
  rw [hA, hB, ← Category.assoc, (h.map G').homologyπ_comp_homologyIso_hom,
    ShortComplex.LeftHomologyData.map_π, Category.assoc, ← G'.map_comp,
    h.π_comp_homologyIso_inv, G'.map_comp, Category.assoc]

section Extend

variable {ι : Type*} {c : ComplexShape ι}
  (G' : B ⥤ D) [G'.Additive] [G'.PreservesHomology]

/-- For an exact `G'`, the comparison between the cycles of `G'` applied termwise to a complex
and `G'` applied to the cycles. -/
private def mapExactCyclesIso (K : HomologicalComplex B c) (i : ι) :
    ((G'.mapHomologicalComplex c).obj K).cycles i ≅ G'.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso G'

/-- For an exact `G'`, the comparison between the homology of `G'` applied termwise to a complex
and `G'` applied to the homology. -/
private def mapExactHomologyIso (K : HomologicalComplex B c) (i : ι) :
    ((G'.mapHomologicalComplex c).obj K).homology i ≅ G'.obj (K.homology i) :=
  (K.sc i).mapHomologyIso G'

/-- `mapExactCyclesIso` against the inclusion of the cycles. -/
private lemma mapExactCyclesIso_hom_iCycles (K : HomologicalComplex B c) (i : ι) :
    (mapExactCyclesIso G' K i).hom ≫ G'.map (K.iCycles i) =
      ((G'.mapHomologicalComplex c).obj K).iCycles i :=
  ShortComplex.mapCyclesIso_hom_iCycles (K.sc i) G'

/-- `mapExactHomologyIso` against the projection from the cycles. -/
private lemma homologyπ_mapExactHomologyIso_hom (K : HomologicalComplex B c) (i : ι) :
    ((G'.mapHomologicalComplex c).obj K).homologyπ i ≫ (mapExactHomologyIso G' K i).hom =
      (mapExactCyclesIso G' K i).hom ≫ G'.map (K.homologyπ i) :=
  homologyπ_mapHomologyIso_hom (K.sc i) G'

end Extend

end

section Split

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]

variable {F' : C ⥤ D} {G' : D ⥤ C} [F'.Additive] [G'.Additive] [G'.PreservesHomology]
  (adj : F' ⊣ G')

/-- Transpose the map `Hᵗ(K) ⟶ Hᵗ(G' F' K) ≅ G'(Hᵗ(F' K))` induced by the unit. -/
private def homologyComparison (K : CochainComplex C ℤ) (t : ℤ) :
    F'.obj (K.homology t) ⟶ ((F'.mapHomologicalComplex _).obj K).homology t :=
  (adj.homEquiv _ _).symm
    (HomologicalComplex.homologyMap ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) t ≫
      (mapExactHomologyIso G' ((F'.mapHomologicalComplex _).obj K) t).hom)

private def cyclesProjection (K : CochainComplex C ℤ) (t : ℤ) (hK : IsIso (K.iCycles t)) :
    K.X t ⟶ K.homology t := inv (K.iCycles t) ≫ K.homologyπ t

private theorem map_cyclesProjection_comp_homologyComparison (K : CochainComplex C ℤ) (t : ℤ)
    (hK : IsIso (K.iCycles t)) (hFK : IsIso (((F'.mapHomologicalComplex _).obj K).iCycles t)) :
    F'.map (cyclesProjection K t hK) ≫ homologyComparison adj K t =
      cyclesProjection ((F'.mapHomologicalComplex _).obj K) t hFK := by
  set L := (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  set u := (adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K
  rw [homologyComparison, ← Adjunction.homEquiv_naturality_left_symm,
    ← (adj.homEquiv _ _).symm_apply_apply (cyclesProjection L t hFK)]
  congr 1
  rw [Adjunction.homEquiv_unit]
  have hu : u.f t = adj.unit.app (K.X t) := rfl
  have key : inv (K.iCycles t) ≫ HomologicalComplex.cyclesMap u t ≫
      (mapExactCyclesIso G' L t).hom =
        adj.unit.app (K.X t) ≫ G'.map (inv (L.iCycles t)) := by
    rw [← cancel_epi (K.iCycles t), ← cancel_mono (G'.map (L.iCycles t))]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, ← G'.map_comp, IsIso.inv_hom_id, G'.map_id,
      mapExactCyclesIso_hom_iCycles]
    exact (HomologicalComplex.cyclesMap_i u t).trans
      (congrArg (K.iCycles t ≫ ·) (hu.trans (Category.comp_id _).symm))
  have hnat : HomologicalComplex.homologyπ K t ≫ HomologicalComplex.homologyMap u t =
      HomologicalComplex.cyclesMap u t ≫
        ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homologyπ t :=
    HomologicalComplex.homologyπ_naturality u t
  calc cyclesProjection K t hK ≫ HomologicalComplex.homologyMap u t ≫
        (mapExactHomologyIso G' L t).hom
      = inv (K.iCycles t) ≫ (HomologicalComplex.homologyπ K t ≫
          HomologicalComplex.homologyMap u t) ≫
          (mapExactHomologyIso G' L t).hom := by
        simp only [cyclesProjection, Category.assoc]
    _ = inv (K.iCycles t) ≫ HomologicalComplex.cyclesMap u t ≫
          (((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homologyπ t ≫
          (mapExactHomologyIso G' L t).hom) := by
        rw [hnat]; simp only [Category.assoc]
    _ = (inv (K.iCycles t) ≫ HomologicalComplex.cyclesMap u t ≫
          (mapExactCyclesIso G' L t).hom) ≫ G'.map (L.homologyπ t) := by
        rw [homologyπ_mapExactHomologyIso_hom]; simp only [Category.assoc]
    _ = adj.unit.app (K.X t) ≫ G'.map (cyclesProjection L t hFK) := by
        rw [key, cyclesProjection, G'.map_comp, Category.assoc]

/-- With zero differentials both projections from terms to cohomology are
isomorphisms. Their compatibility with the comparison proves the claim in every degree. -/
private theorem split_comparison (K : CochainComplex C ℤ) (t : ℤ) (hd : ∀ i j, K.d i j = 0) :
    IsIso (homologyComparison adj K t) := by
  let L := (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hd' (i j) : L.d i j = 0 := (congrArg F'.map (hd i j)).trans (F'.map_zero _ _)
  have h := K.isIso_iCycles _ _ rfl (hd t _)
  have h' := L.isIso_iCycles _ _ rfl (hd' t _)
  have := K.isIso_homologyπ _ _ rfl (hd _ t)
  have := L.isIso_homologyπ _ _ rfl (hd' _ t)
  have hπ : IsIso (cyclesProjection K t h) := by dsimp only [cyclesProjection]; infer_instance
  have hπ' : IsIso (cyclesProjection L t h') := by dsimp only [cyclesProjection]; infer_instance
  have hc : IsIso (F'.map (cyclesProjection K t h) ≫ homologyComparison adj K t) :=
    (map_cyclesProjection_comp_homologyComparison adj K t h h').symm ▸ hπ'
  exact IsIso.of_isIso_comp_left (F'.map (cyclesProjection K t h)) _

end Split

section Derived

universe u

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

private def extAdj := (derivedExtensionScalarsGeneral.{u,u,u} f).adjunction

private def transpose {X : DerivedCategory (ModuleCat.{u} R)}
    {Y : DerivedCategory (ModuleCat.{u} A)}
    (g : X ⟶ (ModuleCat.restrictScalars f).mapDerivedCategory.obj Y) :=
  ((extAdj f).homEquiv X Y).symm g

/-- The cohomology comparison `A ⊗_R Hᵗ(N) ⟶ Hᵗ(N ⊗_R^𝐋 A)` is the transpose of
the map induced on `Hᵗ` by the unit `N ⟶ (N ⊗_R^𝐋 A)|_R`. -/
private def derivedComparison (N : DerivedCategory (ModuleCat.{u} R)) (t : ℤ) :
    (ModuleCat.extendScalars f).obj ((DerivedCategory.homologyFunctor _ t).obj N) ⟶
      (DerivedCategory.homologyFunctor _ t).obj
        ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj N) :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    ((DerivedCategory.homologyFunctor _ t).map ((extAdj f).unit.app N) ≫
      ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso t).hom.app _)

/-- The cohomology comparison against the cohomology of a derived base-change map. -/
private theorem derivedComparison_comp {N : DerivedCategory (ModuleCat.{u} R)}
    {E : DerivedCategory (ModuleCat.{u} A)}
    (g : N ⟶ (ModuleCat.restrictScalars f).mapDerivedCategory.obj E) (t : ℤ) :
    derivedComparison f N t ≫ (DerivedCategory.homologyFunctor _ t).map
        (transpose f g) =
      ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
        ((DerivedCategory.homologyFunctor _ t).map g ≫
          ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso t).hom.app E) := by
  rw [transpose, derivedComparison,
    ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  conv_rhs => rw [← ((extAdj f).homEquiv N E).apply_symm_apply g, Adjunction.homEquiv_unit]
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  exact (((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso t).hom.naturality _).symm

/-- The cohomology comparison is natural in the derived object. -/
private theorem derivedComparison_naturality {N N' : DerivedCategory (ModuleCat.{u} R)} (φ : N ⟶ N')
    (t : ℤ) :
    derivedComparison f N t ≫ (DerivedCategory.homologyFunctor _ t).map
        ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.map φ) =
      (ModuleCat.extendScalars f).map ((DerivedCategory.homologyFunctor _ t).map φ) ≫
        derivedComparison f N' t := by
  have h : (derivedExtensionScalarsGeneral.{u, u, u} f).functor.map φ = transpose f
        (φ ≫ (extAdj f).unit.app N') := by
    rw [transpose, ← (extAdj f).unit_naturality,
      ← Adjunction.homEquiv_unit, Equiv.symm_apply_apply]
  rw [h, derivedComparison_comp, derivedComparison,
    ← Adjunction.homEquiv_naturality_left_symm, Functor.map_comp, Category.assoc]

/-- Compute the cohomology of the termwise unit after passage through the localization. -/
private theorem restrict_homology_unit (P : CochainComplex (ModuleCat.{u} R) ℤ) (t : ℤ) :
    let G' := ModuleCat.restrictScalars.{u} f
    let F' := ModuleCat.extendScalars.{u, u, u} f
    let adjM := ModuleCat.extendRestrictScalarsAdj.{u, u, u} f
    let u := (adjM.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P
    let FP := (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) t).map
        (DerivedCategory.Q.map u ≫ G'.mapDerivedCategoryFactors.inv.app FP) ≫
        (G'.mapDerivedCategoryHomologyIso t).hom.app (DerivedCategory.Q.obj FP) =
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) t).hom.app P ≫
        (HomologicalComplex.homologyMap u t ≫ (mapExactHomologyIso G' FP t).hom) ≫
        G'.map ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) t).inv.app FP) := by
  intro G' F' adjM u FP
  have hQ := mapDerivedCategoryHomologyIso_hom_app_Q G' t FP
  have hnat := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) t).hom.naturality u
  simp only [Functor.comp_map] at hnat
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) t
  let a := H.map (DerivedCategory.Q.map u)
  let b := H.map (G'.mapDerivedCategoryFactors.inv.app FP)
  let c' := H.map (G'.mapDerivedCategoryFactors.hom.app FP)
  let r := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) t).hom.app
        ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj FP) ≫
      (G'.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) t).hom.app FP ≫
        G'.map ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) t).inv.app FP)
  have e2 : b ≫ c' = 𝟙 _ := by
    simp only [b, c', H, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.comp_obj]
    exact H.map_id _
  calc _ = (a ≫ b) ≫ (c' ≫ r) :=
          congrArg₂ (· ≫ ·) (H.map_comp _ _) hQ
      _ = a ≫ (b ≫ c') ≫ r := by simp only [Category.assoc]
      _ = a ≫ r := congrArg (a ≫ ·) ((congrArg (· ≫ r) e2).trans (Category.id_comp r))
      _ = (a ≫ (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) t).hom.app
            ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj FP)) ≫
          (G'.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) t).hom.app FP ≫
            G'.map ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) t).inv.app FP) :=
          (Category.assoc _ _ _).symm
      _ = ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) t).hom.app P ≫
            HomologicalComplex.homologyMap u t) ≫
          (G'.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) t).hom.app FP ≫
            G'.map ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) t).inv.app FP) :=
          congrArg (· ≫ _) hnat
      _ = _ := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

/-- A bounded above projective representative computes derived extension termwise.
The adjunction unit identifies the induced comparison with `homologyComparison`. -/
private theorem isIso_derivedComparison_Q (P : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] (t : ℤ) (b : ℤ) [P.IsStrictlyLE b] (hd : ∀ i j, P.d i j = 0) :
    IsIso (derivedComparison f (DerivedCategory.Q.obj P) t) := by
  let D := derivedExtensionScalarsGeneral.{u, u, u} f
  let G' := ModuleCat.restrictScalars.{u} f
  let F' := ModuleCat.extendScalars.{u, u, u} f
  let adjM := ModuleCat.extendRestrictScalarsAdj.{u, u, u} f
  have hc : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P b
  let hD : D.functor.IsLeftDerivedFunctor D.comparison
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) := D.isLeftDerived
  have hunit := @derivedExtensionScalarsAdjunction_unit_app
    R A _ _ f _ _ D.functor D.comparison hD P
  have key : derivedComparison f (DerivedCategory.Q.obj P) t ≫
      (DerivedCategory.homologyFunctor _ t).map (D.comparison.app P) =
      F'.map ((DerivedCategory.homologyFunctorFactors _ t).hom.app P) ≫
        homologyComparison adjM P t ≫
          (DerivedCategory.homologyFunctorFactors _ t).inv.app
            ((F'.mapHomologicalComplex _).obj P) := by
    have hcomp : D.comparison.app P = transpose f
        ((extAdj f).unit.app _ ≫ (ModuleCat.restrictScalars f).mapDerivedCategory.map
          (D.comparison.app P)) := by
      rw [transpose]
      exact (Equiv.eq_symm_apply _).mpr ((extAdj f).homEquiv_unit _ _ _)
    rw [hcomp, derivedComparison_comp]
    have hunit' : (extAdj f).unit.app (DerivedCategory.Q.obj P) ≫
        (ModuleCat.restrictScalars f).mapDerivedCategory.map (D.comparison.app P) =
      DerivedCategory.Q.map ((adjM.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P) ≫
        G'.mapDerivedCategoryFactors.inv.app ((F'.mapHomologicalComplex _).obj P) := hunit
    rw [hunit']
    have key2 := restrict_homology_unit f P t
    refine (congrArg (fun w => (adjM.homEquiv _ _).symm w) key2).trans ?_
    exact (Adjunction.homEquiv_naturality_left_symm _ _ _).trans
      (congrArg _ (Adjunction.homEquiv_naturality_right_symm _ _ _))
  have : IsIso (derivedComparison f (DerivedCategory.Q.obj P) t ≫
      (DerivedCategory.homologyFunctor _ t).map (D.comparison.app P)) := by
    rw [key]
    have h1 : IsIso (F'.map ((DerivedCategory.homologyFunctorFactors _ t).hom.app P)) :=
      Functor.map_isIso _ _
    have h2 := split_comparison adjM P t hd
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1
      (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 (Iso.isIso_hom ((DerivedCategory.homologyFunctorFactors _
          t).app _).symm))
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.homologyFunctor _ t).map (D.comparison.app P))

private theorem comparison_iso (N : DerivedCategory (ModuleCat.{u} R)) (t : ℤ)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) [∀ i, Projective (P.X i)]
    (b : ℤ) [P.IsStrictlyLE b] (hd : ∀ i j, P.d i j = 0) (e : DerivedCategory.Q.obj P ≅ N) :
    IsIso (derivedComparison f N t) := by
  have := isIso_derivedComparison_Q f P t b hd
  have h := derivedComparison_naturality f e.hom t
  have : IsIso ((ModuleCat.extendScalars f).map
      ((DerivedCategory.homologyFunctor _ t).map e.hom) ≫ derivedComparison f N t) := by
    rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_left ((ModuleCat.extendScalars f).map
    ((DerivedCategory.homologyFunctor _ t).map e.hom)) _

end Derived

private theorem linearizeCoh_eq_derivedComparison
    {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (K : DerivedCategory (ModuleCat.{0} A)) (i : ℤ) :
    linearizeCoh (cohomologyUnit f (K := K) (𝟙 ((bc f).obj K)) i) =
      (derivedComparison f K i).hom := by
  apply PullbackModule.semilinear_ext
  intro m
  rw [linearizeCoh_one, cohomologyUnit_eq]
  have hh := (ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _ |>.apply_symm_apply
    ((DerivedCategory.homologyFunctor _ i).map ((extAdj f).unit.app K) ≫
      ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso i).hom.app _)
  have he := ConcreteCategory.congr_hom hh m
  have eq := congrArg (fun z => (DerivedCategory.homologyFunctor (ModuleCat.{0} A) i).map z ≫
    ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso i).hom.app ((bc f).obj K))
      ((extAdj f).homEquiv_id K)
  exact (ConcreteCategory.congr_hom eq m).trans he.symm

end PointComparison

/-- Paper: Complete (IV.2.5.4.3), p. 429. The comparison to Hⁱ of the
chart extension is the natural map, independently of any choice of lifts. -/
theorem pointImage_baseChange {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (K : DerivedCategory (ModuleCat.{0} A)) (h : boundedProjectiveCohomology K) (i : ℤ) :
    Function.Bijective (linearizeCoh (cohomologyUnit f (K := K) (𝟙 ((bc f).obj K)) i)) := by
  let H : CochainComplex (ModuleCat.{0} A) ℤ :=
    { X := coh K
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl }
  obtain ⟨_, b, hb⟩ := h.2
  have : H.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr
    fun j hj => hb j (Or.inr hj)
  have : ∀ j, Projective (H.X j) := fun j => by
    have : Module.Projective A (H.X j) := (h.1 j).2
    infer_instance
  obtain ⟨u, hu⟩ := pointImage_split K h
  have : IsIso (DerivedCategory.Q.map u) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hu
  let e : DerivedCategory.Q.obj H ≅ K :=
    asIso (DerivedCategory.Q.map u) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  have := comparison_iso f K i H b (fun _ _ => rfl) e
  rw [linearizeCoh_eq_derivedComparison]
  exact ConcreteCategory.bijective_of_isIso (derivedComparison f K i)

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. The chartwise direct image
is specified by comparison with the already formed complex. -/
structure ChartImage (s : Sm) (K : DerivedCategory (ModuleCat.{0} S)) where
  relative (T : DeformationSiteObj G s) :
    DerivedCategory (ModuleCat.{0} Γ(T.etale.left, ⊤))
  baseChange (T : DeformationSiteObj G s) (h : IsAffine T.etale.left) :
    (bc (deformationObjAlgMap G T)).obj K ≅ relative T

section ChartComparison

open CochainComplex.DerivedExtensionScalars

/-- Transport the comparison along the given chart isomorphism, keeping track
of its value on the generators `1 ⊗ m`. -/
private theorem chart_unit
    {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (K : DerivedCategory (ModuleCat.{0} A)) (h : boundedProjectiveCohomology K)
    (J : DerivedCategory (ModuleCat.{0} B)) (e : (bc f).obj K ≅ J) (i : ℤ) :
    ∃ v : PullbackModule f (coh K i) ≃ₗ[B] coh J i, ∀ m,
      v (PullbackModule.tmul f 1 m) = cohomologyUnit f (K := K) e.hom i m := by
  let L := (bc f).obj K
  let F := DerivedCategory.homologyFunctor (ModuleCat.{0} A) i
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} B) i
  let adj := (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  let R := ModuleCat.restrictScalars.{0} f
  let W := R.mapDerivedCategoryHomologyIso i
  let u := cohomologyUnit f (K := K) (𝟙 L) i
  let v := LinearEquiv.ofBijective (linearizeCoh u) (pointImage_baseChange f K h i)
  refine ⟨v.trans (H.mapIso e).toLinearEquiv, fun m => ?_⟩
  have hv : v (PullbackModule.tmul f 1 m) = u m := linearizeCoh_one u m
  refine (congrArg (H.mapIso e).toLinearEquiv hv).trans ?_
  have hh : adj.homEquiv K J e.hom =
      adj.homEquiv K L (𝟙 L) ≫ R.mapDerivedCategory.map e.hom :=
    (congrArg (adj.homEquiv K J) (Category.id_comp e.hom).symm).trans
      (adj.homEquiv_naturality_right (𝟙 L) e.hom)
  have eq : F.map (adj.homEquiv K J e.hom) ≫ W.hom.app J =
      (F.map (adj.homEquiv K L (𝟙 L)) ≫ W.hom.app L) ≫ R.map (H.map e.hom) := by
    rw [hh, F.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (W.hom.naturality e.hom)
  simp only [u, cohomologyUnit_eq]
  exact (ConcreteCategory.congr_hom eq m).symm

end ChartComparison

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. This includes the
literal extension (identity comparison) and relative complexes computed
anew when the chart base change is available. -/
theorem pointCrystal {s : Sm} (E : EmptyCharts G s)
    {C : DeformedDeRhamAlgebraModel G} (P : StructureComparisons G C)
    (X : Sm) (h : IsProper X.obj.hom) (i : ℕ)
    (hb : boundedProjectiveCohomology (structureComplex G C X))
    (D : ChartImage G s (structureComplex G C X)) :
    let K := structureComplex G C X
    let M := coh (A := S) K i
    ∃ (B : LTCrystal G s) (u : IsPointCrystal G B M)
      (T : ShtukaOn G M (Module.finrank S M)) (hf : finiteThrough K i),
      (∃ e : M ≃ₗ[S] pointEvaluation G E B, ∀ m n,
        letI := B.action (E.T n)
        (e m).val n = u.value (E.T n) (E.affine n) (PullbackModule.tmul _ 1 m)) ∧
      InducesEdges G T.Y T.e (fun x => directImagePsi G P X i x h hf) ∧
      ∀ (Z : DeformationSiteObj G s) (hz : IsAffine Z.etale.left),
        letI := B.action Z
        ∃ e : coh (D.relative Z) i ≃ₗ[Γ(Z.etale.left, ⊤)] B.sheaf.obj.obj (op Z),
          ∀ m, e (cohomologyUnit (deformationObjAlgMap G Z) (D.baseChange Z hz).hom i m) =
            u.value Z hz (PullbackModule.tmul _ 1 m) := by
  intro K M
  have hf : finiteThrough K i := fun a _ => (hb.1 a).1
  have : Module.Finite S M := (hb.1 i).1
  have hp : Module.Projective S M := (hb.1 i).2
  obtain ⟨B, ⟨u⟩⟩ := tilde_exists G s E.point M
  obtain ⟨T, hT⟩ := directImage G P X i h hf hp
  refine ⟨B, u, T, hf, point_evaluation G E B M (u.onEmpty G E), hT, ?_⟩
  intro Z hz
  let := B.action Z
  obtain ⟨v, hv⟩ := chart_unit (deformationObjAlgMap G Z) K hb (D.relative Z) (D.baseChange Z hz) i
  refine ⟨v.symm.trans (u.value Z hz), fun m => ?_⟩
  rw [LinearEquiv.trans_apply, ← hv, LinearEquiv.symm_apply_apply]

/-- Paper: Complete (IV.2.5.4.4), p. 429. A smooth proper family at an
integral point. Use the permitted evaluated-system formulation of the
relative direct image. The pulled-back crystal is specified by its compatible
chart comparisons, with no chosen action on the parameters of Y. -/
structure FamilyAtPoint (C : DeformedDeRhamAlgebraModel G) (i : ℕ) where
  s : Sm
  empty : EmptyCharts G s
  X : Sm
  Y : Sm
  f : X ⟶ Y
  smooth : Smooth f.hom.left
  proper : IsProper f.hom.left
  y : s ⟶ Y
  fibre : Sm
  toX : fibre ⟶ X
  toBase : fibre ⟶ s
  cartesian : IsPullback toX.hom.left toBase.hom.left f.hom.left y.hom.left
  evaluated : LTCrystal G s
  baseChange : EmptyBaseChange G empty evaluated (coh (structureComplex G C fibre) i)

/-- Paper: Complete Corollary IV.2.5.4.2, p. 429. The fibre is proper. -/
theorem FamilyAtPoint.proper_fibre {C : DeformedDeRhamAlgebraModel G} {i : ℕ}
    (A : FamilyAtPoint G C i) : IsProper A.fibre.obj.hom := by
  have : IsProper A.toBase.hom.left :=
    MorphismProperty.of_isPullback (P := @IsProper) A.cartesian A.proper
  have : IsIso A.s.obj.hom := A.empty.point
  rw [← Over.w A.toBase.hom]
  infer_instance

/-- Paper: Complete Corollary IV.2.5.4.2, (IV.2.5.4.5), p. 429. Relative evaluation, characterized
on all reductions, and the associated crystal on every chart. -/
theorem relative_evaluation {C : DeformedDeRhamAlgebraModel G} {i : ℕ}
    (A : FamilyAtPoint G C i) (hf : finiteThrough (structureComplex G C A.fibre) i)
    (hp : Module.Projective S (coh (structureComplex G C A.fibre) i)) :
    let M := coh (structureComplex G C A.fibre) i
    Nonempty (IsPointCrystal G A.evaluated M) ∧
      ∃ e : M ≃ₗ[S] pointEvaluation G A.empty A.evaluated, ∀ m n,
        letI := A.evaluated.action (A.empty.T n)
        (e m).val n = A.baseChange.level n (PullbackModule.tmul _ 1 m) := by
  have := hf i (by omega)
  obtain ⟨u, _⟩ := point_reconstruction G A.empty A.evaluated _ A.baseChange
  exact ⟨⟨u⟩, point_evaluation G A.empty A.evaluated _ A.baseChange⟩

/-- Paper: Complete Corollary IV.2.5.4.2, p. 429. Evaluation inherits
the canonical comparisons of the geometric fibre. -/
theorem relative_shtuka {C : DeformedDeRhamAlgebraModel G} (P : StructureComparisons G C)
    {i : ℕ} (A : FamilyAtPoint G C i) (hf : finiteThrough (structureComplex G C A.fibre) i)
    (hp : Module.Projective S (coh (structureComplex G C A.fibre) i)) :
    let M := coh (structureComplex G C A.fibre) i
    ∃ T : ShtukaOn G M (Module.finrank S M),
      InducesEdges G T.Y T.e (fun x => directImagePsi G P A.fibre i x (A.proper_fibre G) hf) :=
  directImage G P A.fibre i (A.proper_fibre G) hf hp

/-- Paper: Complete Corollary IV.2.5.4.2, p. 429. Compatibility on the
empty charts determines the map on evaluations, before taking any edges. -/
theorem relative_evaluation_map {C : DeformedDeRhamAlgebraModel G} {i : ℕ}
    (A B : FamilyAtPoint G C i) (k : A.fibre ⟶ B.fibre)
    (eA : coh (structureComplex G C A.fibre) i ≃ₗ[S] pointEvaluation G A.empty A.evaluated)
    (eB : coh (structureComplex G C B.fibre) i ≃ₗ[S] pointEvaluation G B.empty B.evaluated)
    (α : pointEvaluation G B.empty B.evaluated →ₗ[S] pointEvaluation G A.empty A.evaluated)
    (ea : ∀ m n, letI := A.evaluated.action (A.empty.T n)
                 (eA m).val n = A.baseChange.level n (PullbackModule.tmul _ 1 m))
    (compat : ∀ m n, letI := A.evaluated.action (A.empty.T n)
                     (α (eB m)).val n = A.baseChange.level n
                       (PullbackModule.tmul _ 1 (structurePullback G C k i m))) :
    ∀ m, α (eB m) = eA (structurePullback G C k i m) := by
  intro m
  exact Subtype.ext (funext fun n => (compat m n).trans (ea _ n).symm)

/-- Functoriality of the cohomology pullback on the global model: the pullback along a
composite is the composite of the pullbacks, in reverse order. -/
private theorem relCart_structurePullback_comp (C : DeformedDeRhamAlgebraModel G)
    {X Y Z : Sm} (f : X ⟶ Y) (g : Y ⟶ Z) (a : ℤ) (z : coh (A := S) (structureComplex G C Z) a) :
    structurePullback G C (f ≫ g) a z =
      structurePullback G C f a (structurePullback G C g a z) := by
  unfold structurePullback
  simp only [op_comp, Functor.map_comp, Functor.comp_map]
  rfl

/-- The pullback along equal morphisms agrees. -/
private theorem relCart_structurePullback_congr (C : DeformedDeRhamAlgebraModel G)
    {X Y : Sm} {f g : X ⟶ Y} (h : f = g) (a : ℤ) (z : coh (A := S) (structureComplex G C Y) a) :
    structurePullback G C f a z = structurePullback G C g a z := by
  subst h
  rfl

/-- Paper: Complete Corollary IV.2.5.4.2, p. 429. For compatible Cartesian data on `A` and `B`
(the squares `cart`, `pt`, `top`, `bottom`), the map on Shtuka data induced by fibre pullback `k`
exists uniquely; any `S`-linear map `α` between the evaluated systems `B.evaluated → A.evaluated`
compatible with the base-change comparison of `A` along `k` is pinned (by
`relative_evaluation_map`) to the evaluation of the fibre pullback: `α (eB m)` is `eA (k^* m)`;
and the comparison isomorphisms `eA`, `eB` commute with the base-change maps induced by the
Cartesian data `(u, v, p)` and `k`: the cohomology classes pulled back from the target of `B`
through its total space `B.X` (resp. through its point `B.s`) are carried by `α` to those pulled
back along `v`, `A.f`, `A.toX` (resp. along `p`, `A.toBase`), and the point-evaluation squares
`A.y ≫ v = p ≫ B.y` commute on cohomology. -/
theorem relative_cartesian {C : DeformedDeRhamAlgebraModel G} (P : StructureComparisons G C)
    {i : ℕ} (A B : FamilyAtPoint G C i) (u : A.X ⟶ B.X) (v : A.Y ⟶ B.Y)
    (p : A.s ⟶ B.s) (k : A.fibre ⟶ B.fibre)
    (cart : IsPullback u.hom.left A.f.hom.left B.f.hom.left v.hom.left)
    (pt : A.y ≫ v = p ≫ B.y) (top : k ≫ B.toX = A.toX ≫ u)
    (bottom : k ≫ B.toBase = A.toBase ≫ p)
    (ha : finiteThrough (structureComplex G C A.fibre) i)
    (hb : finiteThrough (structureComplex G C B.fibre) i)
    {r t : ℕ} (U : ShtukaOn G (coh (structureComplex G C A.fibre) i) r)
    (V : ShtukaOn G (coh (structureComplex G C B.fibre) i) t)
    (hu : InducesEdges G U.Y U.e (fun x => directImagePsi G P A.fibre i x (A.proper_fibre G) ha))
    (hv : InducesEdges G V.Y V.e (fun x => directImagePsi G P B.fibre i x (B.proper_fibre G) hb))
    (eA : coh (structureComplex G C A.fibre) i ≃ₗ[S] pointEvaluation G A.empty A.evaluated)
    (eB : coh (structureComplex G C B.fibre) i ≃ₗ[S] pointEvaluation G B.empty B.evaluated)
    (α : pointEvaluation G B.empty B.evaluated →ₗ[S] pointEvaluation G A.empty A.evaluated)
    (ea : ∀ m n, letI := A.evaluated.action (A.empty.T n)
                 (eA m).val n = A.baseChange.level n (PullbackModule.tmul _ 1 m))
    (compat : ∀ m n, letI := A.evaluated.action (A.empty.T n)
                     (α (eB m)).val n = A.baseChange.level n
                       (PullbackModule.tmul _ 1 (structurePullback G C k i m))) :
    (∃! m : ShtukaHom V.Y U.Y, ∀ z, m.toLinearMap (V.e z) = U.e (structurePullback G C k i z)) ∧
      (∀ m, α (eB m) = eA (structurePullback G C k i m)) ∧
      (∀ z : coh (structureComplex G C B.Y) i,
        α (eB (structurePullback G C B.toX i (structurePullback G C B.f i z))) =
          eA (structurePullback G C A.toX i (structurePullback G C A.f i
            (structurePullback G C v i z)))) ∧
      (∀ w : coh (structureComplex G C B.s) i,
        α (eB (structurePullback G C B.toBase i w)) =
          eA (structurePullback G C A.toBase i (structurePullback G C p i w))) ∧
      (∀ z : coh (structureComplex G C B.Y) i,
        structurePullback G C p i (structurePullback G C B.y i z) =
          structurePullback G C A.y i (structurePullback G C v i z)) := by
  have hα := relative_evaluation_map G A B k eA eB α ea compat
  have hsq : u ≫ B.f = A.f ≫ v := by
    apply InducedCategory.Hom.ext
    exact Over.OverMorphism.ext (by simpa using cart.w)
  refine ⟨directImage_pullback G P A.fibre i k (A.proper_fibre G) (B.proper_fibre G) ha hb U V
      hu hv, hα, fun z => ?_, fun w => ?_, fun z => ?_⟩
  · rw [hα]
    simp only [← relCart_structurePullback_comp]
    exact congrArg eA (relCart_structurePullback_congr G C
      (by rw [← Category.assoc, top, Category.assoc, hsq]) _ z)
  · rw [hα]
    simp only [← relCart_structurePullback_comp]
    exact congrArg eA (relCart_structurePullback_congr G C bottom _ w)
  · simp only [← relCart_structurePullback_comp]
    exact relCart_structurePullback_congr G C pt.symm _ z

/-- Paper: Complete Remark IV.2.5.4.3, p. 430. After base change from A
the underlying module is still over B⟦h⟧. There is no descent assertion. -/
theorem ground_extension {C : DeformedDeRhamAlgebraModel G} (P : StructureComparisons G C)
    (X₀ : Scheme) (f : X₀ ⟶ Spec (CommRingCat.of (𝓞 F))) (hs : Smooth f) (hp : IsProper f)
    (X : Sm) (u : X.obj.left ⟶ X₀)
    (cart : IsPullback u X.obj.hom f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) (𝓞 H)))))
    (i : ℕ) (hf : finiteThrough (structureComplex G C X) i)
    (h : Module.Projective S (coh (structureComplex G C X) i)) :
    ∃ (p : IsProper X.obj.hom) (r : ℕ) (T : ShtukaOn G (coh (structureComplex G C X) i) r),
      InducesEdges G T.Y T.e (fun x => directImagePsi G P X i x p hf) := by
  have p : IsProper X.obj.hom := MorphismProperty.of_isPullback (P := @IsProper) cart hp
  obtain ⟨T, hT⟩ := directImage G P X i p hf h
  exact ⟨p, _, T, hT⟩

/-- Paper: Complete Example IV.2.5.4.4, p. 430. A finite étale cover has
only H⁰, the unique étale lift, with invertible integral linearization. -/
theorem finiteCover (C : DeformedDeRhamAlgebraModel G) (P : StructureComparisons G C)
    (B' : Type) [CommRing B'] [Algebra (𝓞 H) B'] [Module.Finite (𝓞 H) B']
    [Algebra.Etale (𝓞 H) B'] (X : Sm)
    (e : X.obj ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) B')))) :
    ∃ h : IsProper X.obj.hom,
      Nonempty (structureComplex G C X ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj
        (ModuleCat.of S (S ⊗[𝓞 H] B'))) ∧
      ∃ hf : finiteThrough (structureComplex G C X) 0,
        ∀ x : PlaceIndex F H,
          let D := PowerSeries (x.w.adicCompletionIntegers H)
          letI : Algebra (𝓞 H) D := ((localDiscMap x.w).comp PowerSeries.C).toAlgebra
          let N := PullbackModule (localDiscMap x.w) (coh (structureComplex G C X) 0)
          let ψ := directImagePsi G P X 0 x h hf
          let π := (canonicalLocalGround g x.liesOver).intMap (canonicalLocalUniformizer x.v)
          let I : Ideal D := Ideal.span {PowerSeries.C π, PowerSeries.X}
          Function.Bijective (linearizeCoh ψ) ∧
            ∃ b : (D ⊗[𝓞 H] B') ≃ₗ[D] N, ∀ a : B',
              ψ (b (1 ⊗ₜ[𝓞 H] a)) - b (1 ⊗ₜ[𝓞 H] (a ^ x.v.asIdeal.absNorm)) ∈
                I • (⊤ : Submodule D N) := by sorry

section PointWitness

private theorem empty_quotient {ι : Type} [IsEmpty ι] {K : Ideal (MvPolynomial ι S)}
    (hK : K = RingHom.ker (presentationMap H (fun _ : ι => (0 : 𝓞 H))))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) {A : Type} [CommRing A] [Algebra S A]
    (e : (adamsEnvelope G K ⧸ hFactorialFiltration G K hh r) ≃ₐ[S] A) :
    Function.Surjective (algebraMap S A) ∧
      RingHom.ker (algebraMap S A) = (baseFactorialSystem G).level r := by
  subst K
  let K := RingHom.ker (presentationMap H (fun _ : ι => (0 : 𝓞 H)))
  let I := hFactorialFiltration G K hh r
  let j := algebraMap S (adamsEnvelope G K)
  have he (x : S) : e (Ideal.Quotient.mk I (j x)) = algebraMap S A x := e.commutes x
  constructor
  · intro a
    obtain ⟨y, rfl⟩ := e.surjective a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := (empty_presentation G ι).1.2 z
    exact ⟨x, (he x).symm⟩
  · ext x
    rw [RingHom.mem_ker, ← he, map_eq_zero_iff e e.injective,
      Ideal.Quotient.eq_zero_iff_mem, ← ((empty_presentation G ι).2 r).2]
    rfl

private theorem whole_quotient {s : Sm} (ch : DeformationChart s)
    (h : Function.Surjective (algebraMap S (deformationChartRing G ch)) ∧
      RingHom.ker (algebraMap S (deformationChartRing G ch)) =
        (baseFactorialSystem G).level ch.r.val) :
    let T : DeformationSiteObj G s :=
      ⟨ch, MorphismProperty.Over.mk ⊤ (𝟙 (deformationChartScheme G ch)) inferInstance⟩
    Function.Surjective (deformationObjAlgMap G T) ∧
      RingHom.ker (deformationObjAlgMap G T) = (baseFactorialSystem G).level ch.r.val := by
  intro T
  let R := CommRingCat.of (deformationChartRing G ch)
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have he (x : S) : deformationObjAlgMap G T x =
      e (algebraMap S (deformationChartRing G ch) x) :=
    ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := deformationChartScheme G ch))
      (e (algebraMap S (deformationChartRing G ch) x))
  constructor
  · intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    obtain ⟨x, rfl⟩ := h.1 b
    exact ⟨x, he x⟩
  · rw [← h.2]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker, he]
    exact map_eq_zero_iff e e.injective

private theorem witness_charts (s : Sm) (hs : IsIso s.obj.hom) :
    Nonempty (EmptyCharts G s) := by
  let i := inv s.obj.hom
  let Y : s.obj.left.AffineEtale :=
    @Scheme.AffineEtale.mk s.obj.left (CommRingCat.of (𝓞 H)) i
      (inferInstanceAs (AlgebraicGeometry.Etale i))
  let f : 𝓞 H →+* 𝓞 H := (Scheme.Spec.preimage (Y.hom ≫ s.obj.hom)).unop.hom
  have hf : f = RingHom.id _ := by
    have hp : Scheme.Spec.preimage (Y.hom ≫ s.obj.hom) = 𝟙 Y.left := by
      apply Scheme.Spec.map_injective
      exact (Scheme.Spec.map_preimage _).trans ((IsIso.inv_hom_id s.obj.hom).trans
        (Scheme.Spec.map_id Y.left).symm)
    exact congrArg (fun k : Y.left ⟶ Y.left => k.unop.hom) hp
  have hgen : letI := f.toAlgebra
              Algebra.adjoin (𝓞 H) (↑(∅ : Finset (𝓞 H)) : Set (𝓞 H)) = ⊤ := by
    rw [hf]
    apply top_unique
    intro x _
    exact (Algebra.adjoin (𝓞 H)
      (↑(∅ : Finset (𝓞 H)) : Set (𝓞 H))).algebraMap_mem x
  let ch (n : ℕ) : DeformationChart s := ⟨Y, ∅, hgen, ⦋0⦌, ⟨n+1, Nat.succ_pos n⟩⟩
  let T (n : ℕ) : DeformationSiteObj G s :=
    ⟨ch n, MorphismProperty.Over.mk ⊤ (𝟙 (deformationChartScheme G (ch n))) inferInstance⟩
  refine ⟨⟨hs, T, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ =>
    inferInstanceAs (IsIso (inv s.obj.hom)), fun n =>
    inferInstanceAs (IsIso (𝟙 (deformationChartScheme G (ch n)))), fun n =>
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (deformationChartRing G (ch n))))),
    fun n => whole_quotient G (ch n) ?_, fun n => ?_⟩⟩
  · let I := Fin ((ch n).a.len + 1) × (ch n).U
    have : IsEmpty I := ⟨fun a => Finset.notMem_empty a.2.val a.2.property⟩
    have hK : deformationChartKer (ch n) =
        RingHom.ker (presentationMap H (fun _ : I => (0 : 𝓞 H))) := by
      let u : I → 𝓞 H := fun a => a.2.val
      have hu : u = (fun _ : I => (0 : 𝓞 H)) := Subsingleton.elim _ _
      exact congrArg₂ (fun (p : 𝓞 H →+* 𝓞 H) (v : I → 𝓞 H) =>
        RingHom.ker (@presentationMap H _ _ (𝓞 H) I _ p.toAlgebra v)) hf hu
    exact empty_quotient G hK _ _ (deformationChartRingEquiv G (ch n))
  · let p : (T n).chart ⟶ (T (n+1)).chart :=
      ⟨𝟙 Y, fun _ h => h, 𝟙 ⦋0⦌, (PNat.coe_le_coe _ _).mp (Nat.le_succ (n+1))⟩
    exact ⟨p, deformationChartSchemeMap G p, (Category.comp_id _).trans (Category.id_comp _).symm⟩

private theorem witness_line (K : DerivedCategory (ModuleCat.{0} S))
    (e : K ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj
      (ModuleCat.of S (S ⊗[𝓞 H] 𝓞 H))) :
    boundedProjectiveCohomology K ∧ Nonempty (coh K 0 ≃ₗ[S] S) := by
  let L := ModuleCat.of S (S ⊗[𝓞 H] 𝓞 H)
  let J := (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj L
  let v : coh K 0 ≃ₗ[S] S :=
    (((DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app L).toLinearEquiv).trans
        (TensorProduct.AlgebraTensorModule.rid (𝓞 H) S S)
  have hz (i : ℤ) (hi : i < 0 ∨ 0 < i) : IsZero (coh K i) := by
    refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e)
    exact hi.elim ((DerivedCategory.isGE_iff J 0).mp inferInstance i)
      ((DerivedCategory.isLE_iff J 0).mp inferInstance i)
  refine ⟨⟨fun i => ?_, 0, 0, hz⟩, ⟨v⟩⟩
  by_cases hi : i = 0
  · subst i
    exact ⟨Module.Finite.equiv v.symm, Module.Projective.of_equiv v.symm⟩
  · have : Subsingleton (coh K i) := ModuleCat.isZero_iff_subsingleton.mp (hz i (by omega))
    exact ⟨inferInstance, inferInstance⟩

end PointWitness

/-- Paper: Complete IV.2.5.4, p. 429. Nonzero point and family test, using
the identity family and a chartwise extension of the degree-zero line. -/
theorem pointCrystal_witness :
    ∃ (C : DeformedDeRhamAlgebraModel G) (P : StructureComparisons G C)
      (A : FamilyAtPoint G C 0),
      let K := structureComplex G C A.fibre
      IsIso A.f.hom.left ∧ IsIso A.y.hom.left ∧ IsProper A.fibre.obj.hom ∧
      boundedProjectiveCohomology K ∧ Nonempty (ChartImage G A.s K) ∧
      Nonempty (coh K 0 ≃ₗ[S] S) ∧ Nonempty (IsPointCrystal G A.evaluated S) ∧
      Nontrivial (pointEvaluation G A.empty A.evaluated) ∧
      ∃ (hf : finiteThrough K 0) (T : ShtukaOn G (coh K 0) 1),
        InducesEdges G T.Y T.e (fun x => directImagePsi G P A.fibre 0 x (A.proper_fibre G) hf) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) (𝓞 H)))
  have hid : p = 𝟙 (specB H) := Scheme.Spec.map_id (op (CommRingCat.of (𝓞 H)))
  have hp : IsIso p := hid.symm ▸ inferInstanceAs (IsIso (𝟙 (specB H)))
  let X : Sm := ⟨Over.mk p, inferInstanceAs (Smooth p)⟩
  obtain ⟨E⟩ := witness_charts G X hp
  obtain ⟨C, ⟨P⟩⟩ := structureComparisons_exist G
  obtain ⟨h, ⟨e⟩, hf, _⟩ := finiteCover G C P (𝓞 H) X (Iso.refl _)
  let K := structureComplex G C X
  obtain ⟨hb, ⟨v⟩⟩ := witness_line K e
  obtain ⟨B, ⟨u⟩⟩ := tilde_exists G X hp S
  let u' : IsPointCrystal G B (coh K 0) :=
    { point := hp
      value := fun T ht => (PullbackModule.mapEquiv _ v).trans (u.value T ht)
      change := fun f ht hu m => by
        simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul]
        exact u.change f ht hu (v m) }
  let A : FamilyAtPoint G C 0 :=
    { s := X, empty := E, X := X, Y := X, f := 𝟙 X, y := 𝟙 X, fibre := X
      smooth := inferInstanceAs (Smooth (𝟙 X.obj.left))
      proper := inferInstanceAs (IsProper (𝟙 X.obj.left))
      toX := 𝟙 X, toBase := 𝟙 X, cartesian := IsPullback.id_horiz (𝟙 X.obj.left)
      evaluated := B, baseChange := u'.onEmpty G E }
  let D : ChartImage G X K := ⟨fun T => (bc (deformationObjAlgMap G T)).obj K,
    fun _ _ => Iso.refl _⟩
  obtain ⟨w, _⟩ := point_evaluation G E B S (u.onEmpty G E)
  refine ⟨C, P, A, inferInstanceAs (IsIso (𝟙 X.obj.left)),
    inferInstanceAs (IsIso (𝟙 X.obj.left)), h, hb, ⟨D⟩, ⟨v⟩, ⟨u⟩,
    w.symm.toEquiv.nontrivial, hf, ?_⟩
  have ht := directImage G P X 0 h hf (hb.1 0).2
  have hr : Module.finrank S (coh K 0) = 1 := v.finrank_eq.trans (Module.finrank_self S)
  exact (congrArg (fun r => ∃ T : ShtukaOn G (coh K 0) r,
    InducesEdges G T.Y T.e (fun x => directImagePsi G P X 0 x h hf)) hr).mp ht

section Multiplicative

variable {gQ : Ground ℚ ℚ} {cQ : CoherentGenerators gQ} (M : IntegralModel cQ)
local notation "SQ" => PowerSeries (𝓞 ℚ)
local notation "SmQ" => ObjectProperty.FullSubcategory (smoothBSchemes ℚ)

/-- Paper: Complete Example IV.2.5.4.5, p. 430. The freeness assumption
on de Rham cohomology over ℤ gives the hypotheses of the point proposition. -/
theorem multiplicative_projectivity
    (hπ : ∀ v, cQ.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (C : DeformedDeRhamAlgebraModel M) (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (hp : IsProper (specZIsTerminal.from Y.obj))
    (hf : letI : Smooth (specZIsTerminal.from Y.obj) := Y.property
          ∀ a, Module.Free ℤ (relDeRhamCoh (specZIsTerminal.from Y.obj) a)) :
    boundedProjectiveCohomology (structureComplex M C (smoothSchemeToRatB Y)) := by sorry

/-- Paper: Complete Example IV.2.5.4.5, p. 430. A line in each even
degree up to 2m, and zero in every other degree. -/
theorem projectiveSpace_cohomology
    (hπ : ∀ v, cQ.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (C : DeformedDeRhamAlgebraModel M) (m : ℕ) (X : SmQ)
    (e : X.obj ≅ (projectiveSpaceOver m (specB ℚ)).asOver (specB ℚ)) :
    let K := structureComplex M C X
    (∀ a : ℕ, a ≤ m → Nonempty (coh K (2 * (a : ℤ)) ≃ₗ[SQ] SQ)) ∧
      ∀ i : ℤ, (∀ a : ℕ, a ≤ m → i ≠ 2 * (a : ℤ)) → IsZero (coh K i) := by sorry

/-- Paper: Complete Example IV.2.5.4.5, p. 430. Exact order along a divisor,
expressed by two divisibility conditions to exclude the zero multiplier. -/
@[expose] def HasDivisionOrder {R : Type} [CommRing R] (d z : R) (a : ℕ) : Prop :=
  d ^ a ∣ z ∧ ¬ d ^ (a+1) ∣ z

/-- Paper: Complete Example IV.2.5.4.5, p. 430. Orders of the actual
comparison on each even line. Level j+2 ranges over all later divisors. -/
theorem projectiveSpace_orders (hπ : ∀ v, cQ.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (C : DeformedDeRhamAlgebraModel M) (P : StructureComparisons M C)
    (m : ℕ) (X : SmQ) (e : X.obj ≅ (projectiveSpaceOver m (specB ℚ)).asOver (specB ℚ)) :
    ∃ h : IsProper X.obj.hom,
      ∀ (a : ℕ), a ≤ m → ∃ hf : finiteThrough (structureComplex M C X) (2*a),
        ∀ x : PlaceIndex ℚ ℚ,
          let D := PowerSeries (x.w.adicCompletionIntegers ℚ)
          let N := PullbackModule (localDiscMap x.w) (coh (structureComplex M C X) (↑(2*a : ℕ)))
          let ψ := directImagePsi M P X (2*a) x h hf
          ∃ b : N ≃ₗ[D] D,
            HasDivisionOrder (M.localDivisionFactor x.v x.w 1) (b (ψ (b.symm 1))) a ∧
            ∀ j : ℕ, HasDivisionOrder (M.localDivisionFactor x.v x.w (j+2))
              (b (ψ (b.symm 1))) 0 := by sorry

/-- Paper: Complete Example IV.2.5.4.6, p. 430. Write the multiplier in
the printed q=1+h coordinate by substituting −X in Part III's q=1−X model.
The specialization is p, and the full multiplier is a unit times [p]_q.

Deviation: E-056. The division factor uses the Part III sign convention,
so the displayed q-integer formula changes the coordinate by h ↦ −h. -/
theorem projectiveLine_multiplier (hπ : ∀ v, cQ.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (C : DeformedDeRhamAlgebraModel M) (P : StructureComparisons M C)
    (X : SmQ) (e : X.obj ≅ (projectiveSpaceOver 1 (specB ℚ)).asOver (specB ℚ)) :
    ∃ (h : IsProper X.obj.hom) (hf : finiteThrough (structureComplex M C X) 2),
      ∀ x : PlaceIndex ℚ ℚ,
        let D := PowerSeries (x.w.adicCompletionIntegers ℚ)
        let N := PullbackModule (localDiscMap x.w) (coh (structureComplex M C X) 2)
        let ψ := directImagePsi M P X 2 x h hf
        let p := residueChar x.v
        let q := (1 + PowerSeries.X : D)
        let t := M.localDivisionFactor x.v x.w 1
        ∃ (b : N ≃ₗ[D] D) (u : Dˣ),
          let z := b (ψ (b.symm 1))
          t.subst (-PowerSeries.X : D) = ∑ k ∈ Finset.range p, q ^ k ∧
          z.constantCoeff = p ∧ z = u * t ∧ HasDivisionOrder t z 1 ∧
          (∀ j : ℕ, HasDivisionOrder (M.localDivisionFactor x.v x.w (j+2)) z 0) ∧
          (∀ (R : Type) [CommRing R] (f : D →+* R), f t = 0 → f z = 0) := by sorry

/-- Paper: Complete Example IV.2.5.4.6, p. 430. A nonzero line at a
nonconstant divisor through which the multiplier vanishes. -/
theorem projectiveLine_witness :
    ∃ (gQ : Ground ℚ ℚ) (cQ : CoherentGenerators gQ) (M : IntegralModel cQ)
      (X : SmQ) (x : PlaceIndex ℚ ℚ) (C : DeformedDeRhamAlgebraModel M),
      (∀ v, cQ.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) ∧
      Nonempty (X.obj ≅ (projectiveSpaceOver 1 (specB ℚ)).asOver (specB ℚ)) ∧
      Nonempty (StructureComparisons M C) ∧ Nontrivial (coh (structureComplex M C X) 2) ∧
      let t := M.localDivisionFactor x.v x.w 1
      t ≠ PowerSeries.C t.constantCoeff ∧ HasDivisionOrder t t 1 := by
  obtain ⟨g, c, v, s, M, _, _, hπ, _, _, _, _, _, _, hn, _⟩ :=
    multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two
  let x : PlaceIndex ℚ ℚ := ⟨v, v, s.liesOver⟩
  let B := specB ℚ
  let P := projectiveSpaceAtUniverse.{0} 1
  let Z := Spec (CommRingCat.of (ULift.{0} ℤ))
  let p : P ⟶ Z := Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff (ULift.{0} ℤ) 1
  have hZ : IsIso (terminal.from Z) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have hp : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff _ _
  have hP : Smooth (terminal.from P) :=
    (terminalIsTerminal.hom_ext (p ≫ terminal.from Z) (terminal.from P)) ▸
      (MorphismProperty.comp_mem @Smooth p (terminal.from Z) hp inferInstance)
  have h : Smooth (projectiveSpaceOver 1 B ↘ B) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback (terminal.from B) (terminal.from P)).flip hP
  let X : SmQ := ⟨(projectiveSpaceOver 1 B).asOver B, h⟩
  obtain ⟨C, hC⟩ := structureComparisons_exist M
  have he : X.obj ≅ (projectiveSpaceOver 1 B).asOver B := Iso.refl _
  obtain ⟨b⟩ := (projectiveSpace_cohomology M hπ C 1 X he).1 1 le_rfl
  have hb : Nontrivial (coh (structureComplex M C X) 2) := b.toEquiv.nontrivial
  refine ⟨g, c, M, X, x, C, hπ, ⟨he⟩, hC, hb, ?_⟩
  let t := M.localDivisionFactor v v 1
  have hcoeff (z : SQ) : (localDiscMap v z).constantCoeff =
      algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) z.constantCoeff := by
    simp only [localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  have hnonconst : t ≠ PowerSeries.C t.constantCoeff := by
    intro ht
    apply hn
    apply PowerSeries.map_injective (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ))
      (FaithfulSMul.algebraMap_injective _ _)
    rw [PowerSeries.map_C]
    exact ht.trans (congrArg PowerSeries.C (hcoeff _))
  have hc : t.constantCoeff = algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) (c.pi v) := by
    rw [show t = localDiscMap v (M.divisionFactor v 1) from rfl, hcoeff,
      IntegralModel.divisionFactor, pow_zero]
    exact congrArg (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ)) (M.firstDivisionFactor_constantCoeff v)
  have hI := primeGenerator_uniformizer c s.liesOver
  have ht : ¬ IsUnit t := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hc]
    exact hI.not_isUnit
  have ht0 : t ≠ 0 := fun hzero => hnonconst (by rw [hzero, map_zero, map_zero])
  refine ⟨hnonconst, ?_⟩
  refine ⟨by rw [pow_one], fun hd => ht (isUnit_of_dvd_one ?_)⟩
  have hd' : t * t ∣ t * 1 := by simpa only [← pow_two, mul_one] using hd
  exact (dvd_cancel_left_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ht0)).mp hd'

end Multiplicative
end Masullo.PartIV.Shtukas
