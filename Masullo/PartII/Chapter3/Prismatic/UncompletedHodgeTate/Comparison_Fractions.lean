module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Fibre
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Fractions_Imports

/-! Complete, Parts II.3.1.1–II.3.1.3, pp. 173–176, and II.3.2.1, p. 177.

Compare normalized cochains before and after factorial completion. Lifting a cocycle
modulo the divisor changes a divided differential by a boundary. The statements
about representatives apply to arbitrary relations on cohomology classes, including
the ones obtained by reduction and localization. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Masullo.ADIV
open scoped TensorProduct ChangeOfRings

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

namespace FractionComparison

section
/-- The coefficient map factors through a flat map out of the quotient by the divisor. -/
theorem flat_factor (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) :
    ∃ g : (A ⧸ Ideal.span {N.d n.val}) →+* Coeff n M,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = toCoeff n M := by
  rw [N.generates n.val n.property]
  exact ⟨algebraMap _ _, RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Coeff n M) M), rfl⟩

end
section
-- Adapt the quotient argument of RationalComparison.EtaFibre before flat localization.
open HomologicalComplex
open Masullo.ADII.Hab (decalage decalageCycles bocksteinRel)
variable {R : Type} [CommRing R] (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))
local notation "extQ" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars q) (ComplexShape.up ℤ)
local notation "u" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

/-- Extension to a principal quotient is the quotient by scalar multiplication. -/
theorem quotient_exact (M : ModuleCat.{0} R) :
    Function.Exact (fun x : M => t • x) ((u).app M) ∧ Function.Surjective ((u).app M) := by
  let I : Ideal R := Ideal.span {t}
  let e : ((ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q).obj M) ≃ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) := TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((u).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero]
    dsimp only [I]
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

end
section
private theorem limit_regular (D : ℕ+ᵒᵈ ⥤ CommAlgCat.{0} A)
    (F : CommAlgCat.{0} A) (S : Masullo.System F) (f : F ⟶ limit D) (t : A)
    (hc : S.ColonShrinks (algebraMap A F t))
    (hs : ∀ r, Function.Surjective (f ≫ limit.π D r).hom)
    (hk : ∀ r x, (f ≫ limit.π D r).hom x = 0 ↔ x ∈ S.level (OrderDual.ofDual r).natPred) :
    IsSMulRegular (limit D : CommAlgCat.{0} A) t := by
  let : PreservesLimits (forget (CommAlgCat.{0} A)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  refine Concrete.limit_ext D _ _ fun r => ?_
  obtain ⟨j, hj, h⟩ := hc (OrderDual.ofDual r).natPred
  let s := OrderDual.toDual j.succPNat
  have hsr : OrderDual.ofDual r ≤ j.succPNat :=
    PNat.natPred_le_natPred.mp (by rw [Nat.natPred_succPNat]; exact hj)
  let u : s ⟶ r := homOfLE hsr
  obtain ⟨y, hy⟩ := hs s ((limit.π D s).hom x)
  have he : (limit.π D s).hom (f.hom y) = (limit.π D s).hom x := hy
  have hz : (f ≫ limit.π D s).hom (t • y) = 0 := by
    rw [map_smul, hy, ← map_smul, hx, map_zero]
  have hy0 := h y (by rw [← Algebra.smul_def]; exact (hk s _).mp hz)
  have hw (z : (limit D : CommAlgCat.{0} A)) :
      (D.map u).hom ((limit.π D s).hom z) = (limit.π D r).hom z :=
    ConcreteCategory.congr_hom (limit.w D u) z
  exact (hw x).symm.trans ((congrArg (D.map u).hom he.symm).trans
    ((hw (f.hom y)).trans (((hk r y).mpr hy0).trans (map_zero (limit.π D r).hom).symm)))

/-- The divisor is regular in each degree of the completed algebra. -/
theorem fixed_level_regular (n : DivisorOrder) (N : AllOrders.Normalized G)
    (k : AllOrders.Choice) (C : Pair G) (a : ℕ) :
    IsSMulRegular (((fixedAlgebra N k).obj C).obj (.mk a)) (N.d n.val) := by
  let U := presentation C.alg C.V a
  have hc := U.cartier_colonShrinks N k n.val 1 n.property (by decide)
  rw [pow_one] at hc
  refine limit_regular ((Functor.curry.obj (Pair.levels N k)).obj (C, .mk a))
    (CommAlgCat.of A (AllOrders.adams N _ k U.K)) (U.system N k) (ofFraction N k C a)
    _ hc ?_ ?_
  · intro r
    erw [ofFraction_π N k C a r]
    exact Ideal.Quotient.mk_surjective
  · intro r x
    have eq : (U.system N k).level (OrderDual.ofDual r).natPred =
        N.factorialLevel k U.base_le_K (OrderDual.ofDual r) := by
      rw [U.system_level, PNat.natPred_add_one, U.weighted_eq_factorialLevel]
    erw [ofFraction_π N k C a r, eq]
    exact Ideal.Quotient.eq_zero_iff_mem

end

section

/-- Evaluation of normalized cochains commutes with cosimplicial maps. -/
theorem cochainValue_map {B C : CosimplicialObject (CommAlgCat.{0} A)} (f : B ⟶ C) (i : ℕ)
    (x : ((cochains A).obj B).X i) :
    cochainValue C i (((cochains A).map f).f i x) =
      (f.app (.mk i)).hom (cochainValue B i x) := by
  let e (D : CosimplicialObject (CommAlgCat.{0} A)) :=
    ((cochainsNat A).obj D).extendXIso ComplexShape.embeddingUpNat (i := i) (i' := i) rfl
  have h : ((cochains A).map f).f i ≫ (e C).hom =
      (e B).hom ≫ ((cochainsNat A).map f).f i := by
    erw [HomologicalComplex.extendMap_f ((cochainsNat A).map f) ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f i), Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl
  exact congrArg Subtype.val (ConcreteCategory.congr_hom h x)

/-- Every normalized value comes from a cochain. -/
theorem exists_cochainValue (B : CosimplicialObject (CommAlgCat.{0} A))
    (i : ℕ) (x : B.obj (.mk i))
    (hx : x ∈ ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj B) i) :
    ∃ y, cochainValue B i y = x := by
  let e := ((cochainsNat A).obj B).extendXIso ComplexShape.embeddingUpNat
    (i := i) (i' := i) rfl
  exact ⟨e.inv ⟨x, hx⟩, congrArg Subtype.val (ModuleCat.hom_inv_apply e ⟨x, hx⟩)⟩

/-- Membership in the normalized summand in positive degree. -/
theorem mem_norm_succ (B : CosimplicialObject (ModuleCat.{0} A)) (i : ℕ)
    (x : B.obj (.mk (i+1))) :
    x ∈ ADIII.cosimplicialNormSubmodule B (i+1) ↔
      ∀ a : Fin (i+1), (B.map (SimplexCategory.σ a)).hom x = 0 := by
  simp only [ADIII.cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]

/-- All values in degree zero are normalized. -/
theorem mem_norm_zero (B : CosimplicialObject (ModuleCat.{0} A))
    (x : B.obj (.mk 0)) : x ∈ ADIII.cosimplicialNormSubmodule B 0 := by
  rw [ADIII.cosimplicialNormSubmodule]
  exact Submodule.mem_top

open Masullo.ADII.Hab (decalageCycles map_mem_decalageCycles mem_decalageCycles_iff)
/-- The image of a cochain closed modulo the divisor. -/
@[expose] def pushCycle {B C : CosimplicialObject (CommAlgCat.{0} A)} (f : B ⟶ C)
    {t : A} {i : ℤ} (x : decalageCycles t ((cochains A).obj B) i) :
    decalageCycles t ((cochains A).obj C) i :=
  ⟨_, map_mem_decalageCycles t ((cochains A).map f) i x⟩

/-- The cohomology map takes classes of lifts to classes of their images. -/
theorem cocycleClass_map (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) {B C : CosimplicialObject (CommAlgCat.{0} A)} (f : B ⟶ C)
    (i : ℕ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) i) :
    (cohomology n M i).map f (cocycleClass n M N B i x) =
      cocycleClass n M N C i (pushCycle f x) := by
  let g := (fibre n M).map f
  have he : HomologicalComplex.cyclesMap g i (cocycle n M N B i x) =
      cocycle n M N C i (pushCycle f x) := by
    apply (ModuleCat.mono_iff_injective (((fibre n M).obj C).iCycles i)).mp inferInstance
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g i) _).trans ?_
    rw [ModuleCat.comp_apply, iCycles_cocycle, iCycles_cocycle]
    exact ModuleCat.ExtendScalars.map_tmul (toCoeff n M) (((cochains A).map f).f i) 1 x.val
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g i)
    (cocycle n M N B i x)).trans
    (congrArg (((fibre n M).obj C).homologyπ i) he)

end

section

/-- Cosimplicial maps preserve the front and back formula for cup products. -/
theorem cochainValue_map_product {B C : CosimplicialObject (CommAlgCat.{0} A)}
    (f : B ⟶ C) (i j : ℕ) (x : ((cochains A).obj B).X i) (y : ((cochains A).obj B).X j)
    (z : ((cochains A).obj B).X (↑(i+j : ℕ) : ℤ))
    (hz : cochainValue B (i+j) z = (B.map (front i j)).hom (cochainValue B i x) *
      (B.map (back i j)).hom (cochainValue B j y)) :
    cochainValue C (i+j) (((cochains A).map f).f _ z) =
      (C.map (front i j)).hom (cochainValue C i (((cochains A).map f).f i x)) *
      (C.map (back i j)).hom (cochainValue C j (((cochains A).map f).f j y)) := by
  rw [cochainValue_map, cochainValue_map, cochainValue_map, hz, map_mul]
  exact congrArg₂ (· * ·)
    (ConcreteCategory.congr_hom (f.naturality (front i j)) _)
    (ConcreteCategory.congr_hom (f.naturality (back i j)) _)

end

/-! ### Regularity on the localized divisor -/

section
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)
-- Compare the categorical limit with the compatible quotient families,
-- keeping track of the constant family on each fraction.
private theorem completion_system (V : Pair G) (a : SimplexCategory) :
    let P := presentation V.alg V.V a.len
    letI := FactorialLimit.limitAlgebra (P.system N k) A
    ∃ e : (((fixedAlgebra N k).obj V).obj a) ≃ₐ[A] (P.system N k).limit,
      ∀ z : AllOrders.adams N _ k P.K,
        e ((ofFraction N k V a.len).hom z) = (P.system N k).of z := by
  let P := presentation V.alg V.V a.len
  let S := P.system N k
  let D := (Functor.curry.obj (Pair.levels N k)).obj (V, a)
  let r (n : ℕ) := OrderDual.toDual n.succPNat
  let := ADIV.FactorialLimit.limitAlgebra S A
  have : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{0} A)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ
      ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{0}))
  let e (n : ℕ) : D.obj (r n) ≃ₐ[A] (_ ⧸ S.level n) :=
    (Ideal.quotientEquivAlgOfEq A (P.weighted_eq_factorialLevel N k n.succPNat)).symm
  have hmap (m n : ℕ) (g : r m ⟶ r n) (x : D.obj (r m)) :
      e n ((D.map g).hom x) = Ideal.Quotient.factor (S.anti (Nat.le_of_succ_le_succ (leOfHom g)))
        (e m x) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hz : (D.map g).hom (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z := by
      refine (Pair.levelMap_mk N k (𝟙 V) (𝟙 a) (leOfHom g) z).trans ?_
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext
        (RingHom.congr_fun (N.renameLocalization_id (σ := Fin (a.len+1) × V.V.val)) z.val))
    rw [hz]
    rfl
  let π (n : ℕ) := (e n).toAlgHom.comp (limit.π D (r n)).hom
  let f : ↑(limit D) →ₐ[A] S.limit :=
    { toFun := fun x => ⟨fun n => π n x, TauCeti.mem_ringTowerLimit.mpr fun n => by
        let g : r (n + 1) ⟶ r n := homOfLE (show r (n + 1) ≤ r n from Nat.le_succ _)
        refine (hmap (n + 1) n g _).symm.trans (congrArg (e n) ?_)
        exact ConcreteCategory.congr_hom (limit.w D g) x⟩
      map_zero' := Subtype.ext (funext fun n => map_zero (π n))
      map_one' := Subtype.ext (funext fun n => map_one (π n))
      map_add' x y := Subtype.ext (funext fun n => map_add (π n) x y)
      map_mul' x y := Subtype.ext (funext fun n => map_mul (π n) x y)
      commutes' c := Subtype.ext (funext fun n => (π n).commutes c) }
  have hf (z : AllOrders.adams N _ k P.K) :
      f ((ofFraction N k V a.len).hom z) = S.of z := by
    refine Subtype.ext (funext fun n => ?_)
    have he := ConcreteCategory.congr_hom (ofFraction_π N k V a.len (r n)) z
    exact congrArg (e n) he
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro x y hxy
    refine Concrete.limit_ext D x y ?_
    rintro ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    · exact (e n).injective (congrArg (fun z : S.limit => z.val n) hxy)
  · intro x
    let w : ∀ j, (D ⋙ forget (CommAlgCat.{0} A)).obj j := by
      rintro ⟨_ | n, hn⟩
      · exact False.elim (Nat.lt_irrefl _ hn)
      · exact (e n).symm (x.val n)
    have hw : w ∈ (D ⋙ forget (CommAlgCat.{0} A)).sections := by
      rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ g
      · exact False.elim (Nat.lt_irrefl _ hm)
      · exact False.elim (Nat.lt_irrefl _ hm)
      · exact False.elim (Nat.lt_irrefl _ hn)
      · apply (e n).injective
        let g' : r m ⟶ r n := g
        change e n ((D.map g').hom ((e m).symm (x.val m))) = e n ((e n).symm (x.val n))
        refine (hmap m n g' _).trans ?_
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        exact S.compat x (Nat.le_of_succ_le_succ (leOfHom g'))
    let t := isLimitOfPreserves (forget (CommAlgCat.{0} A)) (limit.isLimit D)
    let y := (Types.isLimitEquivSections t).symm ⟨w, hw⟩
    refine ⟨y, Subtype.ext (funext fun n => ?_)⟩
    have hy : (limit.π D (r n)).hom y = (e n).symm (x.val n) :=
      Types.isLimitEquivSections_symm_apply t ⟨w, hw⟩ (r n)
    change e n ((limit.π D (r n)).hom y) = x.val n
    rw [hy, AlgEquiv.apply_symm_apply]

-- Cancellation is unchanged on passing to a completion that is an isomorphism modulo c.
private theorem cancel_in_completion {F : Type} [CommRing F] (S : Masullo.System F)
    (c a : F) (hc : Function.Bijective (AllOrders.quotientLimitMap S c))
    (ha : ∀ x : F, c ∣ a * x → c ∣ x)
    (x : S.limit) (hx : S.of c ∣ S.of a * x) : S.of c ∣ x := by
  let q := Ideal.Quotient.mk (Ideal.span {S.of c})
  let f := AllOrders.quotientLimitMap S c
  obtain ⟨w, hw⟩ := hc.2 (q x)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hz : q (S.of z) = q x := hw
  have he : c ∣ a * z := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hc.1
    rw [map_zero, AllOrders.quotientLimitMap_mk, map_mul]
    suffices q (S.of a * S.of z) = 0 from this
    rw [map_mul, hz, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact hz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (map_dvd S.of (ha z he))))

private theorem swap_regular {F D : Type} [CommRing F] [CommRing D] (ρ : F →+* D)
    {a c : F} (hr : IsLeftRegular a) (hk : RingHom.ker ρ = Ideal.span {a})
    (hc : IsLeftRegular (ρ c)) (x : F) (hx : c ∣ a * x) : c ∣ x := by
  obtain ⟨y, hy⟩ := hx
  have hy' : y ∈ RingHom.ker ρ := by
    apply RingHom.mem_ker.mpr
    apply hc
    have ha := RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self a :
      a ∈ RingHom.ker ρ)
    beta_reduce
    rw [← map_mul, ← hy, map_mul, ha, zero_mul, mul_zero]
  rw [hk, Ideal.mem_span_singleton] at hy'
  obtain ⟨z, rfl⟩ := hy'
  exact ⟨z, hr (hy.trans (mul_left_comm _ _ _))⟩

private theorem cancel_in_fractions {R σ : Type} [CommRing R] [Algebra (A ⧸ G.I) R]
    (P : AllOrders.Presentation G R σ) (p : Nat.Primes)
    {h : A} (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    let F := AllOrders.adams N σ k P.K
    let f := algebraMap A F
    ∀ x : F, f (N.d p.val) ∣ f h * x → f (N.d p.val) ∣ x := by
  let F := AllOrders.adams N σ k P.K
  obtain ⟨ρ⟩ := AllOrders.exists_reduction_proved P N k
  refine swap_regular ρ.hom ?_ ?_ ?_
  · let L := Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
    have hs := Module.Flat.isSMulRegular_of_isRegular (M := L) (isLeftRegular_iff_isRegular.mp hh)
    have hf : IsSMulRegular F h := fun _ _ hxy => Subtype.ext (hs (congrArg Subtype.val hxy))
    intro x y hxy
    apply hf
    simpa only [Algebra.smul_def] using hxy
  · rw [ρ.ker, hI, Ideal.map_span, Set.image_singleton]
  · have hd : Ideal.Quotient.mk G.I (N.d p.val) = (p.val : A ⧸ G.I) := by
      simpa only [zero_add, pow_one] using N.residue_primePow p 0
    let g := Ideal.Quotient.lift G.I (ρ.hom.comp (algebraMap A F)) fun a ha =>
      RingHom.mem_ker.mp (ρ.ker.ge (Ideal.mem_map_of_mem _ ha))
    suffices IsLeftRegular (g (Ideal.Quotient.mk G.I (N.d p.val))) from this
    rw [hd, map_natCast]
    have : Module.Flat ℤ P.pdEnvelope.object := (AllOrders.PrimeReduction.presentation_flat P N).1
    have hr := Module.Flat.isSMulRegular_of_isRegular (M := P.pdEnvelope.object)
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero))
    exact isLeftRegular_natCast.mpr fun _ _ e => hr (by simpa only [natCast_zsmul] using e)

private theorem cancel_at_level (V : Pair G) (i : ℕ) (p : Nat.Primes)
    {h : A} (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (x y : ((fixedAlgebra N k).obj V).obj (.mk i)) (hxy : h • x = N.d p.val • y) :
    ∃ z, N.d p.val • z = x := by
  let P := presentation V.alg V.V i
  let S := P.system N k
  let := FactorialLimit.limitAlgebra S A
  obtain ⟨e, -⟩ := completion_system N k V (.mk i)
  have hc := P.cartier_bijective N k p.val 1 p.property.one_lt (by decide)
  rw [pow_one] at hc
  have he : algebraMap A S.limit h * e x = algebraMap A S.limit (N.d p.val) * e y := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← map_smul, ← map_smul, hxy]
  obtain ⟨u, hu⟩ := cancel_in_completion S _ _ hc (cancel_in_fractions N k P p hh hI) (e x)
    ⟨e y, he⟩
  refine ⟨e.symm u, e.injective ?_⟩
  rw [map_smul, AlgEquiv.apply_symm_apply, Algebra.smul_def]
  exact hu.symm

end
section
private theorem divide_normalized (B : CosimplicialObject (CommAlgCat.{0} A))
    (t : A) (ht : ∀ i, IsSMulRegular (B.obj (.mk i)) t)
    (i : ℕ) (z : B.obj (.mk i)) (x : ((cochains A).obj B).X i)
    (hz : t • z = cochainValue B i x) :
    ∃ u, t • u = x := by
  have hm : z ∈ ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj B) i := by
    cases i with
    | zero => exact mem_norm_zero ((underlyingModule A).obj B) z
    | succ i =>
      have hx : cochainValue B (i+1) x ∈
          ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj B) (i+1) :=
        ((((cochainsNat A).obj B).extendXIso ComplexShape.embeddingUpNat
          (i := i+1) (i' := (↑(i+1 : ℕ) : ℤ)) rfl).hom x).property
      rw [← hz] at hx
      have ht' := (mem_norm_succ ((underlyingModule A).obj B) i _).mp hx
      refine (mem_norm_succ ((underlyingModule A).obj B) i z).mpr ?_
      intro a
      have ha : (B.map (SimplexCategory.σ a)).hom (t • z) = 0 := ht' a
      rw [map_smul] at ha
      exact (ht i).right_eq_zero_of_smul ha
  obtain ⟨u, hu⟩ := exists_cochainValue B i z hm
  exact ⟨u, cochainValue_injective B i ((map_smul _ _ _).trans ((congrArg (t • ·) hu).trans hz))⟩

private theorem regular_quotient (X : ModuleCat.{0} A) (t h : A)
    (hs : ∀ x y : X, h • x = t • y → ∃ z, t • z = x) :
    let q := Ideal.Quotient.mk (Ideal.span {t})
    IsSMulRegular ((ModuleCat.extendScalars q).obj X) (q h) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let u := ((ModuleCat.extendRestrictScalarsAdj q).unit.app X).hom
  have he : Function.Exact (fun x : X => t • x) u ∧ Function.Surjective u :=
    quotient_exact t X
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨y, rfl⟩ := he.2 x
  have hy : u (h • y) = 0 := (map_smul u h y).trans hx
  obtain ⟨z, hz⟩ := (he.1 (h • y)).mp hy
  exact (he.1 y).mpr (hs y z hz.symm)

private theorem regular_flat {D : Type} [CommRing D] (X : ModuleCat.{0} A)
    (g : A →+* D) (hg : g.Flat) (a : A) (ha : IsSMulRegular X a) :
    IsSMulRegular ((ModuleCat.extendScalars g).obj X) (g a) := by
  let := g.toAlgebra
  have : Module.Flat A D := RingHom.flat_algebraMap_iff.mp hg
  have ht : IsSMulRegular (D ⊗[A] X) (algebraMap A D a) :=
    ha.of_flat_of_isBaseChange (TensorProduct.isBaseChange A X D)
  exact ht

private theorem regular_localized {D : Type} [CommRing D] (f : A →+* D)
    (X : ModuleCat.{0} A) (t h : A)
    (hf : ∃ g : (A ⧸ Ideal.span {t}) →+* D, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (hs : ∀ x y : X, h • x = t • y → ∃ z, t • z = x) :
    IsSMulRegular ((ModuleCat.extendScalars f).obj X) (f h) := by
  obtain ⟨g, hg, rfl⟩ := hf
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let e := (ModuleCat.extendScalarsComp q g).app X
  exact (e.toLinearEquiv.isSMulRegular_congr _).mpr
    (regular_flat _ g hg (q h) (regular_quotient X t h hs))

/-- Paper: Complete Theorem II.3.1.3.1, p. 175. A regular generator of I acts injectively
on each cochain group of the localized fibre. -/
theorem regular_fibre_term (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
    {h : A} (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) (P : Pair G) (i : ℕ) :
    IsSMulRegular (((fibre (primeOrder p) M).obj ((fixedAlgebra N k).obj P)).X i)
      (toCoeff (primeOrder p) M h) := by
  let B := (fixedAlgebra N k).obj P
  refine regular_localized (toCoeff (primeOrder p) M) (((cochains A).obj B).X i)
    (N.d p.val) h (flat_factor (primeOrder p) M N) ?_
  intro x y hxy
  have he := congrArg (cochainValue B i) hxy
  rw [map_smul, map_smul] at he
  obtain ⟨z, hz⟩ := cancel_at_level N k P i p hh hI _ _ he
  exact divide_normalized B _ (fixed_level_regular (primeOrder p) N k P) i z x hz

end

/-! ### The comparison on normalized cochains -/

section

-- A criterion on representatives for inducing an isomorphism modulo t.
private def IsoModulo (t : A) {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module A Y] (f : X →ₗ[A] Y) : Prop :=
  (∀ x z, f x = t • z → ∃ w, x = t • w) ∧
  ∀ y, ∃ x z, f x - y = t • z

private theorem limit_modulo {F : Type} [CommRing F] [Algebra A F]
    (S : Masullo.System F) {B : Type} [CommRing B] [Algebra A B] (f : F →ₐ[A] B)
    (e : letI := FactorialLimit.limitAlgebra S A; B ≃ₐ[A] S.limit)
    (he : ∀ z, e (f z) = S.of z) (t : A)
    (hb : Function.Bijective (AllOrders.quotientLimitMap S (algebraMap A F t))) :
    IsoModulo t f.toLinearMap := by
  let := FactorialLimit.limitAlgebra S A
  let c := algebraMap A F t
  let q := Ideal.Quotient.mk (Ideal.span {S.of c})
  constructor
  · intro x z hz
    have hx : S.of x = S.of c * e z := by
      rw [← he, show f x = t • z from hz, map_smul, Algebra.smul_def]
      rfl
    have hx' : Ideal.Quotient.mk (Ideal.span {c}) x = 0 := by
      apply hb.1
      rw [map_zero, AllOrders.quotientLimitMap_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨e z, hx⟩)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx')
    exact ⟨w, hw.trans (Algebra.smul_def _ _).symm⟩
  · intro y
    obtain ⟨u, hu⟩ := hb.2 (q (e y))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hq : q (S.of x) = q (e y) := hu
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
    refine ⟨x, e.symm w, e.injective ?_⟩
    rw [AlgHom.toLinearMap_apply, map_sub, he, map_smul, AlgEquiv.apply_symm_apply,
      Algebra.smul_def]
    exact hw

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (P : Pair G)

/-- Paper: Complete §II.3.1.1, p. 173. The cosimplicial fraction algebra before completion. -/
@[expose] def fractionNerve : CosimplicialObject (CommAlgCat.{0} A) where
  obj a := CommAlgCat.of A (AllOrders.adams N _ k (presentation P.alg P.V a.len).K)
  map θ := CommAlgCat.ofHom (N.adamsMap k (Pair.substitute (𝟙 P) θ)
    (Pair.kernel_substitute (𝟙 P) θ))
  map_id a := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => Subtype.ext ?_
    exact RingHom.congr_fun (N.renameLocalization_id (σ := Fin (a.len+1) × P.V.val)) x.val
  map_comp θ η := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => Subtype.ext ?_
    exact RingHom.congr_fun (N.renameLocalization_comp
      (Pair.substitute (𝟙 P) θ) (Pair.substitute (𝟙 P) η)) x.val

private theorem fraction_proj (a : SimplexCategory) (r : ℕ+ᵒᵈ)
    (x : AllOrders.adams N _ k (presentation P.alg P.V a.len).K) :
    (limit.π ((Functor.curry.obj (Pair.levels N k)).obj (P, a)) r).hom
      (ofFraction N k P a.len x) =
      Ideal.Quotient.mk (N.factorialLevel k (presentation P.alg P.V a.len).base_le_K
        (OrderDual.ofDual r)) x :=
  ConcreteCategory.congr_hom (ofFraction_π N k P a.len r) x

/-- The morphism from the fraction algebra to its factorial completion. -/
@[expose] def toFixed : fractionNerve N k P ⟶ (fixedAlgebra N k).obj P where
  app a := ofFraction N k P a.len
  naturality a b θ := by
    let : PreservesLimits (forget (CommAlgCat.{0} A)) :=
      inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
        Under.forget _ ⋙ forget CommRingCat))
    let t := (Functor.curry.obj (Pair.levels N k)).map
      ((𝟙 P, θ) : (P, a) ⟶ (P, b))
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => Eq.symm ?_
    refine Concrete.limit_ext ((Functor.curry.obj (Pair.levels N k)).obj (P, b))
      _ _ fun r => ?_
    refine (ConcreteCategory.congr_hom (limMap_π t r) (ofFraction N k P a.len x)).trans ?_
    refine (congrArg (t.app r).hom (fraction_proj N k P a r x)).trans ?_
    exact (Pair.levelMap_mk N k (𝟙 P) θ (le_refl (OrderDual.ofDual r)) x).trans
      (fraction_proj N k P b r _).symm

private theorem normalizationStage (n : DivisorOrder) (s : ℕ) (hs : 0 < s) (i : ℕ) :
    IsoModulo (N.d n.val ^ s) (((toFixed N k P).app (.mk i)).hom.toLinearMap) := by
  let U := presentation P.alg P.V i
  let := FactorialLimit.limitAlgebra (U.system N k) A
  obtain ⟨e, he⟩ := completion_system N k P (.mk i)
  exact limit_modulo (U.system N k) (ofFraction N k P i).hom e he _
    (U.cartier_bijective N k n.val s n.property hs)

end

section

open AlgebraicTopology DoldKan Opposite
open scoped Simplicial
variable (X : CosimplicialObject (ModuleCat.{0} A))

private def normalizationProjector (i : ℕ) : X.obj ⦋i⦌ ⟶ X.obj ⦋i⦌ :=
  ((PInfty (X := X.op)).f i).unop

private theorem projector_mem (i : ℕ) (x : X.obj ⦋i⦌) :
    normalizationProjector X i x ∈ ADIII.cosimplicialNormSubmodule X i := by
  cases i with
  | zero => exact mem_norm_zero X _
  | succ n =>
    refine (mem_norm_succ X n _).mpr fun j => ?_
    have h : normalizationProjector X (n+1) ≫ X.σ j = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op j)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom h x

private theorem projector_fixed (i : ℕ) (x : ADIII.cosimplicialNormSubmodule X i) :
    normalizationProjector X i x.val = x.val := by
  let a : ModuleCat.of A (ADIII.cosimplicialNormSubmodule X i) ⟶ X.obj ⦋i⦌ :=
    ModuleCat.ofHom (ADIII.cosimplicialNormSubmodule X i).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := i) a.op := by
    cases i with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ i =>
      apply (degeneraciesVanish_succ_iff _).2
      intro j
      have hz : a ≫ X.σ j = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_norm_succ X i y.val).mp y.property j)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := i) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) i)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ normalizationProjector X i = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee x

section
variable (B : CosimplicialObject (CommAlgCat.{0} A))
local notation "Y" => Functor.obj (underlyingModule A) B
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "Norm" => Functor.obj (cochainsNat A) B

private theorem alt_step (i : ℕ) :
    ((Alt).obj X).d i (i+1) = AlternatingCofaceMapComplex.objD X i :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i

private theorem normalized_step (i : ℕ) (x : (Norm).X i) :
    ((Norm).d i (i+1) x).val = ((Alt).obj (Y)).d i (i+1) x.val := by
  refine (Chapter2.normalizedCochains_d (underlyingModule A) B i x).trans ?_
  rw [alt_step]
  change _ = (AlternatingCofaceMapComplex.objD (Y) i).hom x.val
  simp only [ADIII.cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

private def includeNormalized : Norm ⟶ (Alt).obj (Y) :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (ADIII.cosimplicialNormSubmodule (Y) i).subtype)
    fun i => ModuleCat.hom_ext (LinearMap.ext (normalized_step B i))

private def projectNormalized : (Alt).obj (Y) ⟶ Norm :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom
    ((normalizationProjector (Y) i).hom.codRestrict _ (projector_mem (Y) i))) fun i => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => Subtype.ext ?_
      refine Eq.trans ?_ (normalized_step B i _).symm
      have hp := (PInfty (X := (Y).op)).comm (i+1) i
      rw [AlternatingFaceMapComplex.obj_d_eq] at hp
      have hd : ((Alt).obj (Y)).d i (i+1) ≫ normalizationProjector (Y) (i+1) =
          normalizationProjector (Y) i ≫ ((Alt).obj (Y)).d i (i+1) := by
        rw [alt_step, AlternatingCofaceMapComplex.d_eq_unop_d]
        exact congrArg Quiver.Hom.unop hp
      exact ConcreteCategory.congr_hom hd x

private def oppositeIso : (Alt).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans (alt_step X i).symm)

/-- Dual Dold–Kan on the actual cochain functor, with forward map the inclusion. -/
def inclusionEquiv : HomotopyEquiv (Norm) ((Alt).obj (Y)) where
  hom := includeNormalized B
  inv := projectNormalized B
  homotopyHomInvId := Homotopy.ofEq (by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (projector_fixed (Y) i x)))
  homotopyInvHomId := by
    let e := oppositeIso (Y)
    let h := (((homotopyPInftyToId (Y).op).unop).compLeft e.hom).compRight e.inv
    refine (Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))
    · ext i : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    · ext i : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The inclusion retains the actual value of a normalized representative. -/
theorem inclusionEquiv_apply (i : ℕ) (x : (Norm).X i) :
    (inclusionEquiv B).hom.f i x = x.val := by rfl

end

private theorem projector_split (B : CosimplicialObject (CommAlgCat.{0} A)) (i : ℕ) :
    ∃ r : (B.obj (.mk i)) →ₗ[A] ((cochains A).obj B).X i,
      (∀ x, cochainValue B i (r x) = normalizationProjector ((underlyingModule A).obj B) i x) ∧
      ∀ x, r (cochainValue B i x) = x := by
  let Y := (underlyingModule A).obj B
  let e := ((cochainsNat A).obj B).extendXIso ComplexShape.embeddingUpNat
    (i := i) (i' := i) rfl
  let s := (normalizationProjector Y i).hom.codRestrict (ADIII.cosimplicialNormSubmodule Y i)
    (projector_mem Y i)
  let r := e.inv.hom.comp s
  have hr (x : B.obj (.mk i)) : cochainValue B i (r x) = normalizationProjector Y i x :=
    congrArg Subtype.val (ModuleCat.hom_inv_apply e (s x))
  refine ⟨r, hr, fun x => cochainValue_injective B i ((hr _).trans ?_)⟩
  exact projector_fixed Y i (e.hom x)

private theorem normalized_modulo {B C : CosimplicialObject (CommAlgCat.{0} A)} (f : B ⟶ C)
    (i : ℕ) (t : A) (h : IsoModulo t (f.app (.mk i)).hom.toLinearMap) :
    IsoModulo t (((cochains A).map f).f i).hom := by
  obtain ⟨r, hr, hr'⟩ := projector_split B i
  obtain ⟨s, hs, hs'⟩ := projector_split C i
  let g := (((cochains A).map f).f (i : ℤ)).hom
  have hnat (x : B.obj (.mk i)) : g (r x) = s ((f.app (.mk i)).hom x) := by
    have hn : normalizationProjector ((underlyingModule A).obj B) i ≫
        ((underlyingModule A).map f).app (.mk i) = ((underlyingModule A).map f).app (.mk i) ≫
          normalizationProjector ((underlyingModule A).obj C) i :=
      congrArg Quiver.Hom.unop (PInfty_f_naturality i (NatTrans.op ((underlyingModule A).map f)))
    apply cochainValue_injective C i
    refine (cochainValue_map f i (r x)).trans ?_
    rw [hr, hs]
    exact ConcreteCategory.congr_hom hn x
  constructor
  · intro x z hx
    have e := (cochainValue_map f i x).symm.trans
      ((congrArg (cochainValue C i) hx).trans (map_smul _ _ _))
    obtain ⟨w, hw⟩ := h.1 _ _ e
    exact ⟨r w, (hr' x).symm.trans ((congrArg r hw).trans (map_smul _ _ _))⟩
  · intro y
    obtain ⟨x, z, hx⟩ := h.2 (cochainValue C i y)
    have he := congrArg s hx
    rw [map_sub, hs', map_smul, AlgHom.toLinearMap_apply, ← hnat] at he
    exact ⟨r x, s z, he⟩

end
section

private theorem isoModulo_quotient {X Y : ModuleCat.{0} A} (t : A) (f : X ⟶ Y)
    (h : IsoModulo t f.hom) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))).map f) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let g := (ModuleCat.extendScalars q).map f
  let u := (ModuleCat.extendRestrictScalarsAdj q).unit
  have hn (x : X) : g (u.app X x) = u.app Y (f x) :=
    ModuleCat.ExtendScalars.map_tmul q f 1 x
  obtain ⟨hX, sX⟩ := quotient_exact t X
  obtain ⟨hY, sY⟩ := quotient_exact t Y
  apply (ConcreteCategory.isIso_iff_bijective g).mpr
  constructor
  · apply (injective_iff_map_eq_zero g.hom).mpr
    intro x hx
    obtain ⟨v, rfl⟩ := sX x
    obtain ⟨y, hy⟩ := (hY (f v)).mp ((hn v).symm.trans hx)
    obtain ⟨w, hw⟩ := h.1 v y hy.symm
    exact (hX v).mpr ⟨w, hw.symm⟩
  · intro y
    obtain ⟨(w : Y), rfl⟩ := sY y
    obtain ⟨v, z, hz⟩ := h.2 w
    have he : u.app Y (f v - w) = 0 := (hY _).mpr ⟨z, hz.symm⟩
    have he := (map_sub (u.app Y).hom (f v) w).symm.trans he
    exact ⟨u.app X v, (hn v).trans (sub_eq_zero.mp he)⟩

private theorem isoModulo_fibre {D : Type} [CommRing D] (t : A) (d : A →+* D)
    (hd : ∃ g : (A ⧸ Ideal.span {t}) →+* D, g.comp (Ideal.Quotient.mk _) = d)
    {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (h : IsoModulo t f.hom) :
    IsIso ((ModuleCat.extendScalars d).map f) := by
  obtain ⟨g, rfl⟩ := hd
  let q := Ideal.Quotient.mk (Ideal.span {t})
  have := isoModulo_quotient t f h
  exact (NatIso.isIso_map_iff (ModuleCat.extendScalarsComp q g) f).mpr
    ((ModuleCat.extendScalars g).map_isIso _)

private theorem completion_modulo (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (P : Pair G) (n : DivisorOrder) (s : ℕ) (hs : 0 < s) (i : ℕ) :
    IsoModulo (N.d n.val ^ s) (((cochains A).map (toFixed N k P)).f i).hom :=
  normalized_modulo _ i _ (normalizationStage N k P n s hs i)

/-- Paper: Complete §II.3.1.1, p. 173. The completion map induces an isomorphism on the fibre. -/
theorem completion_fibre_iso (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (P : Pair G) (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) :
    IsIso ((fibre n M).map (toFixed N k P)) := by
  obtain ⟨g, -, hg⟩ := flat_factor n M N
  have hi : ∀ i, IsIso (((fibre n M).map (toFixed N k P)).f i) := by
    intro i
    cases i with
    | ofNat i =>
      have h := completion_modulo N k P n 1 (by decide) i
      rw [pow_one] at h
      exact isoModulo_fibre (N.d n.val) (toCoeff n M) ⟨g, hg⟩ _ h
    | negSucc i =>
      have hz (B : CosimplicialObject (CommAlgCat.{0} A)) :
          IsZero (((fibre n M).obj B).X (.negSucc i)) := by
        apply (ModuleCat.extendScalars (toCoeff n M)).map_isZero
        exact ((cochainsNat A).obj B).isZero_extend_X ComplexShape.embeddingUpNat _
          (fun j hj => by rw [ComplexShape.embeddingUpNat_f] at hj; omega)
      exact (hz _).isIso (hz _) _
  exact HomologicalComplex.Hom.isIso_of_components _

end

/-! ### Lifting representatives -/

section

open Masullo.ADII.Hab (decalageCycles mem_decalageCycles_iff)
private theorem lift_cycle_modulo {X Y : CochainComplex (ModuleCat.{0} A) ℤ} (f : X ⟶ Y)
    (t : A) (hf : ∀ i : ℕ, IsoModulo t (f.f i).hom) (i : ℕ)
    (x : decalageCycles t Y i) :
    ∃ a : decalageCycles t X i, ∃ w, x.val = f.f i a.val + t • w := by
  obtain ⟨a, w, ha⟩ := (hf i).2 x.val
  have ha' : f.f i a = x.val + t • w := sub_eq_iff_eq_add'.mp ha
  obtain ⟨z, hz⟩ := (mem_decalageCycles_iff _ _ _ _).mp x.property
  have hd : f.f ((i : ℤ)+1) ((X.d i ((i : ℤ)+1)).hom a) =
      t • (z + (Y.d i ((i : ℤ)+1)).hom w) := by
    have hc : f.f ((i : ℤ)+1) ((X.d i ((i : ℤ)+1)).hom a) =
        (Y.d i ((i : ℤ)+1)).hom (f.f i a) :=
      (ConcreteCategory.congr_hom (f.comm i ((i : ℤ)+1)) a).symm
    rw [hc, ha', map_add, map_smul, ← hz, smul_add]
  have hi := hf (i+1)
  rw [Nat.cast_succ] at hi
  obtain ⟨b, hb⟩ := hi.1 _ _ hd
  refine ⟨⟨a, (mem_decalageCycles_iff _ _ _ _).mpr ⟨b, hb.symm⟩⟩, -w, ?_⟩
  exact (by rw [smul_neg, ← sub_eq_add_neg]; exact (eq_sub_iff_add_eq.mpr ha'.symm))

private theorem cup_exists (B : CosimplicialObject (CommAlgCat.{0} A))
    (i j : ℕ) (x : ((cochains A).obj B).X i) (y : ((cochains A).obj B).X j) :
    ∃ z, cochainValue B (i+j) z =
      (B.map (front i j)).hom (cochainValue B i x) *
        (B.map (back i j)).hom (cochainValue B j y) := by
  have h₁ : front i j = SimplexCategory.subinterval 0 i (by omega : 0+i ≤ i+j) := by
    ext v
    rfl
  have h₂ : back i j = SimplexCategory.subinterval i j le_rfl := by
    ext v
    exact Nat.add_comm i v.val
  rw [h₁, h₂]
  have hx (m : ℕ) (u : ((cochains A).obj B).X m) : cochainValue B m u ∈
      ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj B) m :=
    ((((cochainsNat A).obj B).extendXIso ComplexShape.embeddingUpNat
      (i := m) (i' := m) rfl).hom u).property
  refine exists_cochainValue _ _ _ ?_
  exact Chapter2.frontBack_mem (𝟭 (CosimplicialObject (CommAlgCat.{0} A))) B
    (i := i) (j := j) rfl ⟨_, hx i x⟩ ⟨_, hx j y⟩

private theorem add_multiple (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (t : A) (i : ℤ) (x : decalageCycles t K i) (y : K.X i) :
    x.val + t • y ∈ decalageCycles t K i := by
  obtain ⟨w, hw⟩ := (mem_decalageCycles_iff _ _ _ _).mp x.property
  apply (mem_decalageCycles_iff _ _ _ _).mpr
  exact ⟨w + (K.d i (i+1)).hom y, by rw [smul_add, hw, map_add, map_smul]⟩

variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)
    (B : CosimplicialObject (CommAlgCat.{0} A))

private theorem reduce_add (i : ℤ) (x y : ((cochains A).obj B).X i) :
    reduce n M B i (x + y) = reduce n M B i x + reduce n M B i y :=
  TensorProduct.tmul_add _ _ _

private theorem class_add_multiple (i : ℕ)
    (x y : decalageCycles (N.d n.val) ((cochains A).obj B) i)
    (z : ((cochains A).obj B).X i) (h : y.val = x.val + N.d n.val • z) :
    cocycleClass n M N B i x = cocycleClass n M N B i y := by
  apply congrArg (((fibre n M).obj B).homologyπ i)
  apply (ModuleCat.mono_iff_injective (((fibre n M).obj B).iCycles i)).mp inferInstance
  rw [iCycles_cocycle, iCycles_cocycle, h, reduce_add, reduce_smul, toCoeff_d,
    zero_smul, add_zero]

private theorem class_add_boundary (i : ℕ)
    (x y : decalageCycles (N.d n.val) ((cochains A).obj B) (↑(i+1 : ℕ) : ℤ))
    (w : ((cochains A).obj B).X i)
    (h : y.val = x.val + ((cochains A).obj B).d i (↑(i+1 : ℕ) : ℤ) w) :
    cocycleClass n M N B (i+1) x = cocycleClass n M N B (i+1) y := by
  let K := (fibre n M).obj B
  let j : ℤ := ↑(i+1 : ℕ)
  have he (u : decalageCycles (N.d n.val) ((cochains A).obj B) j) :
      K.homologyι j (cocycleClass n M N B (i+1) u) = K.pOpcycles j (reduce n M B j u.val) :=
    (ConcreteCategory.congr_hom (K.homology_π_ι j) (cocycle n M N B j u)).trans
      (congrArg (K.pOpcycles j) (iCycles_cocycle n M N B j u))
  apply (ModuleCat.mono_iff_injective (K.homologyι j)).mp inferInstance
  have hz : K.pOpcycles j (K.d i j (reduce n M B i w)) = 0 :=
    ConcreteCategory.congr_hom (K.d_pOpcycles i j) (reduce n M B i w)
  rw [he, he, h, reduce_add, ← reduce_d, map_add]
  exact (congrArg (_ + ·) hz).trans (add_zero _ ) |>.symm
end

section
open Masullo.ADII.Hab (decalageCycles mem_decalageCycles_iff)
variable (B : CosimplicialObject (CommAlgCat.{0} A))

private theorem correct_product (t : A) (i j : ℕ)
    (x x' u : ((cochains A).obj B).X i) (y y' v : ((cochains A).obj B).X j)
    (z : decalageCycles t ((cochains A).obj B) (↑(i+j : ℕ) : ℤ))
    (hx : x = x' + t • u) (hy : y = y' + t • v)
    (hz : cochainValue B (i+j) z.val =
      (B.map (front i j)).hom (cochainValue B i x') *
      (B.map (back i j)).hom (cochainValue B j y')) :
    ∃ z' : decalageCycles t ((cochains A).obj B) (↑(i+j : ℕ) : ℤ),
      cochainValue B (i+j) z'.val =
        (B.map (front i j)).hom (cochainValue B i x) *
        (B.map (back i j)).hom (cochainValue B j y) ∧
      ∃ w, z'.val = z.val + t • w := by
  obtain ⟨a, ha⟩ := cup_exists B i j u y
  obtain ⟨b, hb⟩ := cup_exists B i j x' v
  refine ⟨⟨_, add_multiple _ _ _ z (a+b)⟩, ?_, a+b, rfl⟩
  suffices cochainValue B (i+j) (z.val + t • (a+b)) =
      (B.map (front i j)).hom (cochainValue B i x) *
      (B.map (back i j)).hom (cochainValue B j y) from this
  rw [map_add, map_smul, map_add, ha, hb, hz, hx, map_add, map_smul, map_add, map_smul,
    add_mul, smul_mul_assoc, smul_add, add_comm (t • _), ← add_assoc, ← mul_smul_comm,
    ← mul_add]
  rw [hy, map_add, map_smul, map_add, map_smul]

private theorem correct_differential (t : A) (i : ℕ)
    (x x' w : ((cochains A).obj B).X i)
    (z : decalageCycles t ((cochains A).obj B) (↑(i+1 : ℕ) : ℤ))
    (hx : x = x' + t • w)
    (hz : t • z.val = ((cochains A).obj B).d i (↑(i+1 : ℕ) : ℤ) x') :
    ∃ z' : decalageCycles t ((cochains A).obj B) (↑(i+1 : ℕ) : ℤ),
      t • z'.val = ((cochains A).obj B).d i (↑(i+1 : ℕ) : ℤ) x ∧
      z'.val = z.val + ((cochains A).obj B).d i (↑(i+1 : ℕ) : ℤ) w := by
  let T := (cochains A).obj B
  let j : ℤ := ↑(i+1 : ℕ)
  have h : T.d i j w ∈ decalageCycles t T j := by
    refine (mem_decalageCycles_iff _ _ _ _).mpr ⟨0, ?_⟩
    exact (smul_zero _).trans (ConcreteCategory.congr_hom (T.d_comp_d i j (j+1)) w).symm
  refine ⟨⟨_, Submodule.add_mem _ z.property h⟩, ?_, rfl⟩
  suffices t • (z.val + T.d i j w) = T.d i j x from this
  rw [hx, map_add, map_smul, smul_add]
  exact congrArg (· + t • T.d i j w) hz
end

section
open Masullo.ADII.Hab (decalageCycles)
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) (P : Pair G)
local notation "F" => fractionNerve N k P
/-- The three rules on classes before completion. The function representative
is the Adams polynomial in the fraction algebra itself. -/
structure ClassRules
    (rel : ∀ i : ℕ, ((forms n M).obj P.alg).X i → (cohomology n M i).obj (F) → Prop) : Prop where
  function (f : MvPolynomial (Fin 1 × P.V.val) A) :
    ∃ x : decalageCycles (N.d n.val) ((cochains A).obj (F)) ((0 : ℕ) : ℤ),
      cochainValue (F) 0 x.val =
        algebraMap (MvPolynomial (Fin 1 × P.V.val) A)
          (AllOrders.adams N _ k (presentation P.alg P.V 0).K)
          (AllOrders.polyPsi G _ n.val n.ne_zero f) ∧
      rel 0 (functionForm n M P.alg (1 ⊗ₜ[A ⧸ G.I] (presentation P.alg P.V 0).eval f))
        (cocycleClass n M N (F) 0 x)
  wedge (i j : ℕ) (x : decalageCycles (N.d n.val) ((cochains A).obj (F)) (i : ℤ))
    (y : decalageCycles (N.d n.val) ((cochains A).obj (F)) (j : ℤ))
    (ω : ((forms n M).obj P.alg).X i) (η : ((forms n M).obj P.alg).X j)
    (ζ : ((forms n M).obj P.alg).X (i + j)) (hω : rel i ω (cocycleClass n M N (F) i x))
    (hη : rel j η (cocycleClass n M N (F) j y)) (hζ : IsWedge n M P.alg ω η ζ) :
    ∃ z : decalageCycles (N.d n.val) ((cochains A).obj (F)) ((i + j : ℕ) : ℤ),
      cochainValue (F) (i + j) z.val =
        ((F).map (front i j)).hom (cochainValue (F) i x.val) *
          ((F).map (back i j)).hom (cochainValue (F) j y.val) ∧
      rel (i + j) ζ (cocycleClass n M N (F) (i + j) z)
  differential (i : ℕ) (x : decalageCycles (N.d n.val) ((cochains A).obj (F)) (i : ℤ))
    (ω : ((forms n M).obj P.alg).X i) (hω : rel i ω (cocycleClass n M N (F) i x)) :
    ∃ z : decalageCycles (N.d n.val) ((cochains A).obj (F)) ((i + 1 : ℕ) : ℤ),
      N.d n.val • z.val = ((cochains A).obj (F)).d (i : ℤ) ((i + 1 : ℕ) : ℤ) x.val ∧
      rel (i + 1) (((forms n M).obj P.alg).d i (i + 1) ω) (cocycleClass n M N (F) (i + 1) z)

/-- Transfer the class rules along the completion map by correcting arbitrary representatives. -/
theorem complete_rules
    (rel : ∀ i : ℕ, ((forms n M).obj P.alg).X i →
      (cohomology n M i).obj ((fixedAlgebra N k).obj P) → Prop)
    (he : ClassRules n M N k P fun i ω c =>
      rel i ω ((cohomology n M i).map (toFixed N k P) c)) :
    RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) rel := by
  let B := (fixedAlgebra N k).obj P
  let f := toFixed N k P
  let g := (cochains A).map f
  have hf : ∀ i : ℕ, IsoModulo (N.d n.val) (g.f i).hom := by
    intro i
    simpa only [pow_one] using completion_modulo N k P n 1 (by decide) i
  have lift (i : ℕ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) i) ω
      (hx : rel i ω (cocycleClass n M N B i x)) :
      ∃ b : decalageCycles (N.d n.val) ((cochains A).obj (F)) i,
        rel i ω ((cohomology n M i).map f (cocycleClass n M N (F) i b)) ∧
          ∃ w, x.val = g.f i b.val + N.d n.val • w := by
    obtain ⟨b, w, hw⟩ := lift_cycle_modulo g _ hf i x
    refine ⟨b, ?_, w, hw⟩
    rw [cocycleClass_map, class_add_multiple n M N B i (pushCycle f b) x w hw]
    exact hx
  constructor
  · intro r
    obtain ⟨x, hx, hc⟩ := he.function r
    refine ⟨pushCycle f x, (cochainValue_map f 0 x.val).trans
      (congrArg (f.app (.mk 0)).hom hx), ?_⟩
    rw [← cocycleClass_map]
    exact hc
  · intro i j x y ω η ζ hx hy hζ
    obtain ⟨b, hb, u, hu⟩ := lift i x ω hx
    obtain ⟨c, hc, v, hv⟩ := lift j y η hy
    obtain ⟨z, hz, hz'⟩ := he.wedge i j b c ω η ζ hb hc hζ
    obtain ⟨d, hd, w, hw⟩ := correct_product B _ i j _ _ u _ _ v (pushCycle f z)
      hu hv (cochainValue_map_product f i j b.val c.val z.val hz)
    refine ⟨d, hd, ?_⟩
    rw [← class_add_multiple n M N B (i+j) (pushCycle f z) d w hw,
      ← cocycleClass_map]
    exact hz'
  · intro i x ω hx
    obtain ⟨b, hb, w, hw⟩ := lift i x ω hx
    obtain ⟨z, hz, hz'⟩ := he.differential i b ω hb
    obtain ⟨d, hd, hd'⟩ := correct_differential B _ i _ _ w (pushCycle f z) hw
      ((map_smul (g.f (↑(i+1 : ℕ) : ℤ)).hom _ z.val).symm.trans
        ((congrArg (g.f (↑(i+1 : ℕ) : ℤ)) hz).trans
          (ConcreteCategory.congr_hom (g.comm i (↑(i+1 : ℕ) : ℤ)) b.val).symm))
    refine ⟨d, hd, ?_⟩
    rw [← class_add_boundary n M N B i (pushCycle f z) d w hd', ← cocycleClass_map]
    exact hz'
end

/-- A comparison on the uncompleted algebra gives one on a fixed generating set. -/
theorem complete_pointwise (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) (P : Pair G)
    (e : ∀ i : ℕ, ((forms n M).obj P.alg).X i ≅ (cohomology n M i).obj (fractionNerve N k P))
    (he : ClassRules n M N k P (fun i ω c => (e i).hom ω = c)) :
    ∃ a : ∀ i : ℕ, ((forms n M).obj P.alg).X i ≅
      (cohomology n M i).obj ((fixedAlgebra N k).obj P),
      RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) fun i ω c =>
        (a i).hom ω = c := by
  let f := toFixed N k P
  have : IsIso ((fibre n M).map f) := completion_fibre_iso N k P n M
  let d (i : ℕ) := HomologicalComplex.homologyMapIso (asIso ((fibre n M).map f)) (i : ℤ)
  refine ⟨fun i => e i ≪≫ d i, complete_rules n M N k P _ ?_⟩
  apply (congrArg (ClassRules n M N k P) ?_).mp he
  exact funext fun i => funext fun ω => funext fun c => propext (d i).toLinearEquiv.injective.eq_iff.symm

end FractionComparison
end Masullo.PartII.Chapter3.UncompletedHodgeTate
