module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Torsion_Imports

/-! Complete, Proposition I.3.1.5.2, pp. 82–83. Splitting torsion using the
Taylor comparison and the Jackson complex of the affine line. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Torsion

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex
  Masullo.ADII.Affine CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))
local notation "F[" f "]" => (TotalDerivedExtensionScalars.functor (derivedExtensionScalarsGeneral f))

variable {R L : Type} [CommRing R] [CommRing L]

section Valuation

variable [IsDomain L]

private theorem factor (p : Nat.Primes) (b : ℕ) (ζ : L)
    (hζ : IsPrimitiveRoot ζ (p.val ^ (b + 2))) (μ : L) (hμ : IsPrimitiveRoot μ p.val) :
    Associated (ζ - μ) (ζ - 1) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hn : 0 < p.val ^ (b + 2) := pow_pos p.property.pos _
  have hw : IsPrimitiveRoot (ζ ^ (p.val ^ (b + 1))) p.val := hζ.pow hn (pow_succ _ _)
  obtain ⟨i, _, hi⟩ := hw.eq_pow_of_pow_eq_one hμ.pow_eq_one
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hi
    exact hμ.ne_one p.property.one_lt hi.symm
  let k := p.val ^ (b + 1) * i
  have hk : 1 ≤ k := Nat.mul_pos (pow_pos p.property.pos _) (Nat.pos_of_ne_zero hi0)
  have hpk : p.val ∣ k := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hc : (k - 1).Coprime (p.val ^ (b + 2)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, p.property.coprime_iff_not_dvd, Nat.dvd_sub_iff_right hk hpk]
    exact p.property.not_dvd_one
  obtain ⟨j, _, hj⟩ := (hζ.pow_of_coprime _ hc).eq_pow_of_pow_eq_one hζ.pow_eq_one
  have ha : Associated (ζ ^ (k - 1) - 1) (ζ - 1) :=
    associated_of_dvd_dvd (by
      simpa only [hj] using sub_one_dvd_pow_sub_one (ζ ^ (k - 1)) j)
      (sub_one_dvd_pow_sub_one ζ _)
  rw [← pow_mul] at hi
  have he : ζ - μ = -(ζ ^ (k - 1) - 1) * ζ := by
    rw [neg_mul, sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hk, show ζ ^ k = μ from hi,
      neg_sub]
  rw [he]
  exact (associated_mul_unit_right _ _ (hζ.isUnit hn.ne')).symm.trans ha.neg_left

/-- Paper: Complete Proposition I.3.1.5.2, p. 83. Each root of order p
contributes one factor associated to ζ − 1 in the cyclotomic polynomial. -/
theorem valuation (p : Nat.Primes) (b : ℕ) (ζ : L) (hζ : IsPrimitiveRoot ζ (p.val ^ (b + 2)))
    (g : Polynomial ℤ →+* L) (hg : g Polynomial.X = ζ) :
    Associated (g (Polynomial.cyclotomic p.val ℤ)) ((ζ - 1) ^ (p.val - 1)) := by
  have hw : IsPrimitiveRoot (ζ ^ (p.val ^ (b + 1))) p.val :=
    hζ.pow (pow_pos p.property.pos _) (pow_succ _ _)
  have he : g = Polynomial.eval₂RingHom (algebraMap ℤ L) ζ :=
    Polynomial.ringHom_ext' (Subsingleton.elim ..) (by
      rw [hg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X])
  rw [he, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
  rw [Polynomial.map_cyclotomic, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hw,
    Polynomial.eval_prod]
  have h := Associated.prod (primitiveRoots p.val L) (fun μ => ζ - μ) (fun _ => ζ - 1)
    (fun μ hμ => factor p b ζ hζ μ ((mem_primitiveRoots p.property.pos).mp hμ))
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_const,
    hw.card_primitiveRoots, Nat.totient_prime p.property] at h ⊢
  exact h

end Valuation

section Transfer

open DerivedCategory
private theorem homology_linear (i : ℤ) :
    Functor.Linear L (DerivedCategory.homologyFunctor (ModuleCat.{0} L) i) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} L) (.up ℤ) i
  have h : Functor.Linear L H := by
    constructor
    intro X Y f r
    exact ShortComplex.homologyMap_smul
      ((shortComplexFunctor (ModuleCat.{0} L) (.up ℤ) i).map f) r
  let : CategoryTheory.Localization.Lifting (Q (C := ModuleCat.{0} L))
      (HomologicalComplex.quasiIso _ _) H (DerivedCategory.homologyFunctor _ i) :=
    ⟨DerivedCategory.homologyFunctorFactors (ModuleCat.{0} L) i⟩
  exact (CategoryTheory.Localization.functor_linear_iff (Q (C := ModuleCat.{0} L))
    (HomologicalComplex.quasiIso _ _) L H (DerivedCategory.homologyFunctor _ i)).mp h

local notation "H" => DerivedCategory.homologyFunctor (ModuleCat L)

private theorem transfer_iso {C D : DerivedCategory (ModuleCat.{0} R)} (e : C ≅ D)
    (t : R) (ht : IsIso (t • 𝟙 C)) : IsIso (t • 𝟙 D) := by
  have h : t • 𝟙 D = e.inv ≫ (t • 𝟙 C) ≫ e.hom := by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, e.inv_hom_id]
  rw [h]
  infer_instance

private theorem transfer (g : R →+* L) (W : DerivedCategory (ModuleCat.{0} R)) (t : R)
    (ht : IsIso (t • 𝟙 W)) : IsIso (g t • 𝟙 (F[g].obj W)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative W
  let D := derivedExtensionScalarsGeneral.{0,0,0} g
  have h := transfer_iso e.symm t ht
  change IsIso (t • 𝟙 (Q.obj P)) at h
  rw [← Q.map_id, ← Functor.map_smul] at h
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  apply transfer_iso ((asIso (D.comparison.app P)).symm ≪≫ D.functor.mapIso e)
  have eq : G[g].map (t • 𝟙 P) = g t • 𝟙 (G[g].obj P) :=
    HomologicalComplex.Hom.ext (funext fun i => StageDecalage.map_scalar g t (P.X i))
  have hn := D.comparison.naturality (t • 𝟙 P)
  change D.functor.map (Q.map _) ≫ _ = _ ≫ Q.map (G[g].map (t • 𝟙 P)) at hn
  rw [eq, Q.map_smul (g t), Q.map_id (G[g].obj P)] at hn
  have : IsIso (D.functor.map (Q.map (t • 𝟙 P))) := D.functor.map_isIso _
  change IsIso (g t • 𝟙 (Q.obj (G[g].obj P)))
  rw [← IsIso.inv_hom_id_assoc (D.comparison.app P) (g t • 𝟙 (Q.obj (G[g].obj P)))]
  erw [← hn]
  have hi : IsIso (inv (D.comparison.app P) ≫ D.functor.map (Q.map (t • 𝟙 P)) ≫
      D.comparison.app P) := by infer_instance
  exact hi

private theorem lift_class (T : Triangle (DerivedCategory (ModuleCat.{0} L)))
    (hd : T ∈ distTriang _) (t : L) (ht : IsIso (t • 𝟙 T.obj₃))
    (y : (H 1).obj T.obj₂) (hy : t • y = 0) :
    ∃ x : (H 1).obj T.obj₁, (H 1).map T.mor₁ x = y ∧ t • x = 0 := by
  have hi (i : ℤ) : IsIso (t • 𝟙 ((H i).obj T.obj₃)) := by
    have := homology_linear (L := L) i
    rw [← (H i).map_id, ← Functor.map_smul]
    infer_instance
  have hv : (H 1).map T.mor₂ y = 0 := by
    have := hi 1
    apply (ModuleCat.mono_iff_injective (t • 𝟙 ((H 1).obj T.obj₃))).mp inferInstance
    change t • (H 1).map T.mor₂ y = t • (0 : (H 1).obj T.obj₃)
    rw [← map_smul, hy, map_zero, smul_zero]
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((H 0).homologySequence_exact₂ T hd 1) y hv
  change (H 1).obj T.obj₁ at x
  change (H 1).map T.mor₁ x = y at hx
  have hf : (H 1).map T.mor₁ (t • x) = 0 := by rw [map_smul, hx, hy]
  let δ : (H 0).obj T.obj₃ ⟶ (H 1).obj T.obj₁ := (H 0).homologySequenceδ T 0 1 rfl
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((H 0).homologySequence_exact₁ T hd 0 1 rfl) _ hf
  change (H 0).obj T.obj₃ at z
  change δ z = t • x at hz
  have := hi 0
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (t • 𝟙 ((H 0).obj T.obj₃))).mp inferInstance z
  change t • w = z at hw
  refine ⟨x - δ w, ?_, ?_⟩
  · have h : δ ≫ (H 1).map T.mor₁ = 0 := (H 0).homologySequenceδ_comp T hd 0 1 rfl
    rw [map_sub, hx, ← ModuleCat.comp_apply, h]
    exact sub_zero _
  · rw [smul_sub, ← map_smul, hw, hz, sub_self]

end Transfer

section Detection

variable (K : CochainComplex (ModuleCat.{0} R) ℤ) (N : ModuleCat.{0} R)

private theorem classes (a : K.X 1 ⟶ N) (h : K.d 0 1 ≫ a = 0) :
    ∃ v : K.homology 1 →ₗ[R] N, ∀ z, v (K.homologyπ 1 z) = a (K.iCycles 1 z) := by
  let q := (K.homologyπ 1).hom
  let b := a.hom.comp (K.iCycles 1).hom
  have hb : LinearMap.ker q ≤ LinearMap.ker b := by
    intro z hz
    obtain ⟨y, hy⟩ := (CochainComplex.KFlat.homologyπ_eq_zero_iff K 1 z).mp hz
    change a (K.iCycles 1 z) = 0
    change K.d 0 1 y = _ at hy
    rw [← hy, ← ModuleCat.comp_apply, h]
    rfl
  have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine ⟨((LinearMap.ker q).liftQ b hb).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap, ?_⟩
  intro z
  change (LinearMap.ker q).liftQ b hb ((q.quotKerEquivOfSurjective hq).symm (q z)) = _
  rw [q.quotKerEquivOfSurjective_symm_apply hq z]
  rfl

private theorem resolve (t : R) (a : K.X 1 ⟶ N) (ha : K.d 0 1 ≫ a = 0)
    (x : K.X 0) (y : K.X 1) (hy : K.d 1 2 y = 0) (hx : K.d 0 1 x = t • y)
    {P : CochainComplex (ModuleCat.{0} R) ℤ} (u : P ⟶ K) [QuasiIso u] :
    ∃ (z : P.X 1) (w : P.X 0), P.d 1 2 z = 0 ∧ P.d 0 1 w = t • z ∧
      (u.f 1 ≫ a) z = a y := by
  let c := K.cyclesMk y 2 (by simp) hy
  have hc : K.iCycles 1 c = y := K.i_cyclesMk _ _ _ _
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective (homologyMap u 1)).mp inferInstance
    (K.homologyπ 1 c)
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ 1)).mp inferInstance v
  have ht : P.homologyπ 1 (t • z) = 0 := by
    apply (ModuleCat.mono_iff_injective (homologyMap u 1)).mp inferInstance
    rw [map_smul, map_smul, hv, map_zero, ← map_smul, CochainComplex.KFlat.homologyπ_eq_zero_iff]
    exact ⟨x, by rw [map_smul, hc]; exact hx⟩
  obtain ⟨w, hw⟩ := (CochainComplex.KFlat.homologyπ_eq_zero_iff P 1 _).mp ht
  rw [map_smul] at hw
  refine ⟨P.iCycles 1 z, w, ConcreteCategory.congr_hom (P.iCycles_d 1 2) z, hw, ?_⟩
  obtain ⟨r, hr⟩ := classes K N a ha
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply] at hv
  have he := congrArg r hv
  rw [hr, hr, hc, ← ModuleCat.comp_apply (cyclesMap u 1) (K.iCycles 1), cyclesMap_i, ModuleCat.comp_apply] at he
  exact he

end Detection

section BaseChange

variable (f : R →+* L) (I : Ideal L)

private theorem ordinary (P : CochainComplex (ModuleCat.{0} R) ℤ)
    (t : R) (x : P.X 0) (y : P.X 1) (hy : P.d 1 2 y = 0) (hx : P.d 0 1 x = t • y)
    (a : P.X 1 ⟶ (ModuleCat.restrictScalars f).obj (ModuleCat.of L (L ⧸ I)))
    (ha : P.d 0 1 ≫ a = 0) (he : a y = (1 : L ⧸ I)) :
    let M := (G[f].obj P).homology 1
    ∃ (z : M) (r : M →ₗ[L] L ⧸ I), f t • z = 0 ∧ r z = 1 := by
  intro M
  let N := ModuleCat.of L (L ⧸ I)
  let Y := G[f].obj P
  let e := (ModuleCat.extendRestrictScalarsAdj f).homEquiv (P.X 1) N
  let b := e.symm a
  have hb (v : P.X 1) : b ((1 : L) ⊗ₜ[R,f] v) = a v := by
    exact ConcreteCategory.congr_hom (e.apply_symm_apply a) v
  have hz : Y.d 0 1 ≫ b = 0 := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    change b ((ModuleCat.extendScalars f).map (P.d 0 1) ((1 : L) ⊗ₜ[R,f] v)) = 0
    rw [ModuleCat.ExtendScalars.map_tmul]
    exact (hb (P.d 0 1 v)).trans (ConcreteCategory.congr_hom ha v)
  obtain ⟨r, hr⟩ := classes Y N b hz
  have hd : Y.d 1 2 ((1 : L) ⊗ₜ[R,f] y) = 0 := by
    refine (ModuleCat.ExtendScalars.map_tmul f (P.d 1 2) 1 y).trans ?_
    rw [hy, TensorProduct.tmul_zero]
    rfl
  let c := Y.cyclesMk ((1 : L) ⊗ₜ[R,f] y) 2 (by simp) hd
  have hc : Y.iCycles 1 c = (1 : L) ⊗ₜ[R,f] y := Y.i_cyclesMk _ _ _ _
  refine ⟨Y.homologyπ 1 c, r, ?_, ?_⟩
  · rw [← map_smul, CochainComplex.KFlat.homologyπ_eq_zero_iff]
    refine ⟨(1 : L) ⊗ₜ[R,f] x, ?_⟩
    rw [map_smul, hc]
    refine (ModuleCat.ExtendScalars.map_tmul f (P.d 0 1) 1 x).trans ?_
    rw [hx]
    exact map_smul ((ModuleCat.extendRestrictScalarsAdj f).unit.app (P.X 1)).hom t y
  · rw [hr, hc]
    exact (hb y).trans he

private theorem derived (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (t : R) (x : K.X 0) (y : K.X 1) (hy : K.d 1 2 y = 0) (hx : K.d 0 1 x = t • y)
    (a : K.X 1 ⟶ (ModuleCat.restrictScalars f).obj (ModuleCat.of L (L ⧸ I)))
    (ha : K.d 0 1 ≫ a = 0) (he : a y = (1 : L ⧸ I)) :
    let M := (DerivedCategory.homologyFunctor (ModuleCat.{0} L) 1).obj
      (F[f].obj (DerivedCategory.Q.obj K))
    ∃ (z : M) (r : M →ₗ[L] L ⧸ I), f t • z = 0 ∧ r z = 1 := by
  intro M
  obtain ⟨P, u, hP, _, hu, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
  obtain ⟨z, w, hz, hw, h⟩ := resolve K _ t a ha x y hy hx u
  have h' : P.d 0 1 ≫ u.f 1 ≫ a = 0 := by rw [← Category.assoc, ← u.comm, Category.assoc, ha,
    Limits.comp_zero]
  obtain ⟨v, r, hv, hr⟩ := ordinary f I P t w z hz hw (u.f 1 ≫ a) h' (h.trans he)
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  have : IsIso (DerivedCategory.Q.map u) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ u).mpr hu
  let j := asIso (D.comparison.app P)
  let i : D.functor.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj (G[f].obj P) :=
    (D.functor.mapIso (asIso (DerivedCategory.Q.map u))).symm ≪≫ j
  let e : M ≃ₗ[L] (G[f].obj P).homology 1 :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} L) 1).mapIso i ≪≫
      (DerivedCategory.homologyFunctorFactors _ _).app (G[f].obj P)).toLinearEquiv
  refine ⟨e.symm v, r ∘ₗ e.toLinearMap, ?_, ?_⟩
  · rw [← map_smul, hv, map_zero]
  · exact (congrArg r (e.apply_symm_apply v)).trans hr

end BaseChange

section Jackson

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P" => MvPolynomial (Fin 1) S
local notation "X" => (MvPolynomial.X (0 : Fin 1) : P)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "ι" => algebraMap S Habiro
open DerivedCategory
local notation "U" => ModuleCat.restrictScalars taylor

variable (f : Habiro →+* L) (I : Ideal L)

private theorem eval_taylor (m : ℕ) (hm : 1 ≤ m) (hI : f (ι h) ^ m ∈ I) :
    ∃ a : Sh →+* L ⧸ I, ∀ r, a (taylor r) = Ideal.Quotient.mk I (f r) := by
  let g := (Ideal.Quotient.mk I).comp f
  have hg : g (ι (h ^ m)) = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_pow, map_pow]
    exact hI
  let b := Ideal.Quotient.lift ((Ih) ^ m) (g.comp ι) (by
    suffices (Ih) ^ m ≤ RingHom.ker (g.comp ι) from fun _ hx => this hx
    change Ideal.span {h} ^ m ≤ _
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))
  let a := b.comp (AdicCompletion.evalₐ Ih m).toRingHom
  have ha (s : S) : a (taylor (ι s)) = g (ι s) := by
    rw [taylor_algebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes]
    rfl
  refine ⟨a, fun r => ?_⟩
  obtain ⟨x, hx⟩ := (quotient_bijective isTaylorOrCyclotomic_h hm).2
    (Ideal.Quotient.mk _ r)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (Ideal.span {ι (h ^ m)}) (ι s) = Ideal.Quotient.mk _ r at hx
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hx)
  change a (taylor r) = g r
  rw [show r = ι s - ι (h ^ m) * u by rw [← hu, sub_sub_cancel]]
  rw [map_sub, map_mul, map_sub, map_mul, ha, ha, hg, zero_mul, sub_zero, map_sub, map_mul, hg,
    zero_mul, sub_zero]

private theorem eval_qInt (m : ℕ) (hm : 1 ≤ m) (hI : f (ι h) ^ m ∈ I)
    (ht : f (ι (qInt (m+1))) ∈ I) :
    let J : Ideal Sh := Ideal.span {algebraMap S Sh (qInt (m+1))}
    ∃ a : (Sh ⧸ J) →+* L ⧸ I,
      ∀ r, a (Ideal.Quotient.mk J (taylor r)) = Ideal.Quotient.mk I (f r) := by
  intro J
  obtain ⟨a, ha⟩ := eval_taylor f I m hm hI
  have hj : ∀ x ∈ J, a x = 0 := by
    suffices J ≤ RingHom.ker a from fun _ hx => this hx
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    rw [SetLike.mem_coe, RingHom.mem_ker, ← taylor_algebraMap, ha, Ideal.Quotient.eq_zero_iff_mem]
    exact ht
  exact ⟨Ideal.Quotient.lift J a hj, ha⟩

private theorem coefficient (m : ℕ) (hm : 1 ≤ m) (hI : f (ι h) ^ m ∈ I)
    (ht : f (ι (qInt (m+1))) ∈ I) :
    ∃ a : (U).obj (ModuleCat.of Sh (AdicCompletion Ih P)) ⟶
        (ModuleCat.restrictScalars f).obj (ModuleCat.of L (L ⧸ I)),
      (U).map (ModuleCat.ofHom lineDerivative) ≫ a = 0 ∧
      a (AdicCompletion.of Ih P (X ^ m)) = (1 : L ⧸ I) := by
  let J : Ideal Sh := Ideal.span {algebraMap S Sh (qInt (m+1))}
  obtain ⟨b, hb⟩ := eval_qInt f I m hm hI ht
  obtain ⟨j, r, hj, _, hr⟩ := line_summand m
  let c := r.comp (LinearMap.range lineDerivative).mkQ
  let M := (U).obj (ModuleCat.of Sh (AdicCompletion Ih P))
  let N := (ModuleCat.restrictScalars f).obj (ModuleCat.of L (L ⧸ I))
  let v : M →ₗ[Habiro] N :=
    { toFun := fun y => b (c y)
      map_add' := fun y z => by
        exact (congrArg b (map_add c y z)).trans (b.map_add (c y) (c z))
      map_smul' := fun s y => by
        change b (c (taylor s • (show AdicCompletion Ih P from y))) =
          Ideal.Quotient.mk I (f s) * b (c y)
        rw [map_smul]
        change b (Ideal.Quotient.mk J (taylor s) * c y) = _
        rw [map_mul, hb] }
  let a : M ⟶ N := (ModuleCat.homLinearEquiv (M := M) (N := N) («S» := Habiro)).symm v
  refine ⟨a, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change b (r (Submodule.Quotient.mk (lineDerivative x))) = 0
    rw [show Submodule.Quotient.mk (p := LinearMap.range lineDerivative) (lineDerivative x) = 0
      from (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _), map_zero, map_zero]
  · change b (r (Submodule.Quotient.mk (AdicCompletion.of Ih P (X ^ m)))) = 1
    rw [← hj, ← LinearMap.comp_apply, hr, LinearMap.id_apply, map_one]

private def jackson : CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  ((U).mapHomologicalComplex (ComplexShape.up ℤ)).obj (lineComplex.extend emb)

private theorem line_model (A : smoothRings.FullSubcategory) (e : A.obj ≃+* Polynomial ℤ) :
    Nonempty (Q.obj jackson ≅ taylorRestrictedCochains A) := by
  obtain ⟨i⟩ := line_comparison A e
  exact ⟨((U).mapDerivedCategoryFactors.app (lineComplex.extend emb)).symm ≪≫
    (U).mapDerivedCategory.mapIso i ≪≫
    (U).mapDerivedCategoryFactors.app ((cochains.obj A).extend emb) ≪≫
    Q.mapIso (mapHomologicalComplexExtendIso (U) (cochains.obj A) emb).symm⟩

private theorem jackson_class (m : ℕ) (hm : 1 ≤ m) (hI : f (ι h) ^ m ∈ I)
    (ht : f (ι (qInt (m+1))) ∈ I) :
    let M := (DerivedCategory.homologyFunctor (ModuleCat.{0} L) 1).obj
      (F[f].obj (Q.obj jackson))
    ∃ (z : M) (r : M →ₗ[L] L ⧸ I), f (ι (qInt (m+1))) • z = 0 ∧ r z = 1 := by
  let d := ModuleCat.ofHom lineDerivative
  have hrel : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let a₀ : lineComplex.X 0 ≅ ModuleCat.of Sh (AdicCompletion Ih P) := doubleXIso₀ d hrel
  let a₁ : lineComplex.X 1 ≅ ModuleCat.of Sh (AdicCompletion Ih P) := doubleXIso₁ d hrel (by decide)
  let e₀ := lineComplex.extendXIso emb (i := 0) (i' := 0) rfl ≪≫ a₀
  let e₁ := lineComplex.extendXIso emb (i := 1) (i' := 1) rfl ≪≫ a₁
  let u : jackson.X 0 ≅ (U).obj (ModuleCat.of Sh (AdicCompletion Ih P)) := (U).mapIso e₀
  let v : jackson.X 1 ≅ (U).obj (ModuleCat.of Sh (AdicCompletion Ih P)) := (U).mapIso e₁
  have hd : jackson.d 0 1 = u.hom ≫ (U).map d ≫ v.inv := by
    have he : (lineComplex.extend emb).d 0 1 = e₀.hom ≫ d ≫ e₁.inv := by
      rw [extend_d_eq lineComplex emb (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
        show lineComplex.d 0 1 = a₀.hom ≫ d ≫ a₁.inv from double_d d hrel (by decide)]
      simp only [e₀, e₁, Iso.trans_hom, Iso.trans_inv, Category.assoc]
    change (U).map ((lineComplex.extend emb).d 0 1) = _
    rw [he, Functor.map_comp, Functor.map_comp]
    rfl
  have hzero : jackson.d 1 2 = 0 := by
    change (U).map ((lineComplex.extend emb).d 1 2) = _
    rw [extend_d_eq lineComplex emb (i := 1) (j := 2) (i' := 1) (j' := 2) rfl rfl,
      show lineComplex.d 1 2 = 0 from double_d_eq_zero₀ _ _ 1 2 (by decide),
      zero_comp, comp_zero, Functor.map_zero]
    rfl
  let w (n : ℕ) : (U).obj (ModuleCat.of Sh (AdicCompletion Ih P)) :=
    AdicCompletion.of Ih P (X ^ n)
  obtain ⟨a, ha, hb⟩ := coefficient f I m hm hI ht
  refine derived f I jackson (ι (qInt (m+1))) (u.inv (w (m+1))) (v.inv (w m)) ?_ ?_
    (v.hom ≫ a) ?_ ?_
  · rw [hzero]
    rfl
  · rw [hd, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc, ModuleCat.comp_apply, ← map_smul]
    apply congrArg v.inv
    rw [ModuleCat.restrictScalars.smul_def, taylor_algebraMap]
    exact lineDerivative_power m
  · rw [hd, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      show (U).map d ≫ a = 0 from ha, comp_zero]
  · rw [← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
    exact hb

private theorem pow_iso (W : DerivedCategory (ModuleCat.{0} L)) (t : L)
    (ht : IsIso (t • 𝟙 W)) (m : ℕ) : IsIso (t ^ m • 𝟙 W) := by
  induction m with
  | zero => rw [pow_zero, one_smul]; infer_instance
  | succ m ih =>
    have he : t ^ (m + 1) • 𝟙 W = (t • 𝟙 W) ≫ (t ^ m • 𝟙 W) := by
      rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']
    rw [he]
    infer_instance

private theorem taylor_unit (A : smoothRings.FullSubcategory) (e : A.obj ≃+* Polynomial ℤ)
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) :
    ∃ u : C ⟶ Q.obj jackson, IsIso ((derivedReduction (ι h)).map u) := by
  obtain ⟨T, hT⟩ := exists_isTaylorCompletion C
  obtain ⟨i⟩ := taylor_comparison A hC hT
  obtain ⟨j⟩ := line_model A e
  refine ⟨hT.unit ≫ (i ≪≫ j.symm).hom, ?_⟩
  have hi := hT.unit_reduction 1
  rw [pow_one] at hi
  rw [Functor.map_comp]
  infer_instance

private theorem split_of_class (t : L) (I : Ideal L) (he : I = Ideal.span {t})
    (H : ModuleCat.{0} L) (e : H) (b : H →ₗ[L] L ⧸ I) (hb : b e = 1) (ht : t • e = 0) :
    ∃ (j : (L ⧸ I) →ₗ[L] H) (r : H →ₗ[L] (L ⧸ I)),
      Function.Injective j ∧ r ∘ₗ j = LinearMap.id := by
  let v := LinearMap.toSpanSingleton L H e
  have h : I ≤ LinearMap.ker v := by
    rw [he]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  let j : (L ⧸ I) →ₗ[L] H := I.liftQ v h
  have hj (y : L ⧸ I) : b (j y) = y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change b (x • e) = _
    rw [map_smul, hb]
    exact mul_one (Ideal.Quotient.mk I x)
  exact ⟨j, b, Function.LeftInverse.injective hj, LinearMap.ext hj⟩

/-- Paper: Complete Proposition I.3.1.5.2, pp. 82–83. At a point where
the q-integer [m+1] generates the same ideal as the m-th power of q−1, the Jackson
coefficient of degree m detects a split summand. We lift its generator along the
Taylor completion unit using invertibility of q−1 on the cone. -/
theorem split (m : ℕ) (hm : 1 ≤ m) (hI : I = Ideal.span {f (ι h) ^ m})
    (ht : I = Ideal.span {f (ι (qInt (m+1)))})
    (A : smoothRings.FullSubcategory) (e : A.obj ≃+* Polynomial ℤ)
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) :
    let M := (DerivedCategory.homologyFunctor (ModuleCat.{0} L) 1).obj (F[f].obj C)
    ∃ (j : (L ⧸ I) →ₗ[L] M) (r : M →ₗ[L] (L ⧸ I)),
      Function.Injective j ∧ r ∘ₗ j = LinearMap.id := by
  intro M
  let t := f (ι h)
  obtain ⟨u, hu⟩ := taylor_unit A e hC
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle u
  have hi := (isIso_derivedReduction_map_iff hd
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mp hu
  have hi' := pow_iso _ _ (transfer f W _ hi) m
  have hx : t ^ m ∈ I := hI.symm ▸ Ideal.mem_span_singleton_self _
  have ht' : f (ι (qInt (m+1))) ∈ I := ht.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨z, r, hz, hr⟩ := jackson_class f I m hm hx ht'
  have htz : t ^ m • z = 0 := by
    rw [ht] at hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
    rw [hc, mul_comm, mul_smul, hz, smul_zero]
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  obtain ⟨y, hy, hy'⟩ := lift_class _ (D.functor.map_distinguished _ hd) (t ^ m) hi' z htz
  exact split_of_class _ I hI M y
    (r ∘ₗ ((DerivedCategory.homologyFunctor (ModuleCat L) 1).map (D.functor.map u)).hom)
    ((congrArg r hy).trans hr) hy'

end Jackson

end Masullo.ADII.Hab.PrimePower.Torsion
