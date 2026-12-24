module

public import Masullo.Foundations.PrismaticSite.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Masullo.Foundations.PrismaticSite.FlatDescent.CechAcyclicity_Tor_Imports

/-!
# Complete faithful flatness from the reductions of a bounded prism map

To pass from ordinary flatness to Tor vanishing, first reduce by the invertible
prism ideal. Bounded torsion then makes the transition maps on higher Tor for
the quotients by `(I, p^n)` eventually zero. Dimension shifting against projective
covers over the base gives vanishing for all modules killed by one of these ideals.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe u

section DimensionShift

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- Tensoring a transition by a projective preserves its vanishing on Tor.
We use the same associator comparison as in the power-torsion argument in Tor. -/
private theorem transition_projective {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
    (P : ModuleCat.{u} R) [Projective P] (i : ℕ)
    (h : ((tensorLeft M).leftDerived i).map f = 0) :
    ((tensorLeft M).leftDerived i).map ((tensorRight P).map f) = 0 := by
  have : Module.Projective R P := inferInstance
  have : Module.Flat R P := inferInstance
  have : PreservesFiniteColimits (tensorRight P) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight P)
  have : (tensorRight P).PreservesHomology := Functor.preservesHomologyOfExact _
  have : (tensorRight P).PreservesProjectiveObjects := by
    constructor
    intro X hX
    have : Module.Projective R X := inferInstance
    exact (IsProjective.iff_projective (R := R) (X ⊗[R] P)).mp inferInstance
  let e : tensorLeft M ⋙ tensorRight P ≅ tensorRight P ⋙ tensorLeft M :=
    NatIso.ofComponents (fun X => α_ M X P) (fun f => associator_naturality_middle M f P)
  let t := ((tensorRight P).compLeftDerivedIso (tensorLeft M) i).symm ≪≫
    Functor.leftDerivedIsoOfNatIso e.symm i ≪≫
    (tensorLeft M).leftDerivedCompIso (tensorRight P) i
  exact (cancel_mono (t.hom.app Y)).mp (by
    refine (t.hom.naturality f).trans ?_
    rw [Functor.comp_map, h, Functor.map_zero, comp_zero, zero_comp])

private theorem derived_zero_mono {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
    (h : Function.Injective (f.hom.lTensor M)) :
    Mono (((tensorLeft M).leftDerived 0).map f) := by
  have : Mono ((tensorLeft M).map f) := (ModuleCat.mono_iff_injective _).mpr h
  rw [← NatIso.naturality_2 (tensorLeft M).leftDerivedZeroIsoSelf f]
  infer_instance

private theorem flat_tensor_inj {B : Type u} [CommRing B] [Algebra R B]
    (hflat : Module.Flat B (B ⊗[R] M))
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module B X] [IsScalarTower R B X]
    [Module R Y] [Module B Y] [IsScalarTower R B Y] (f : X →ₗ[B] Y)
    (h : Function.Injective f) : Function.Injective ((f.restrictScalars R).lTensor M) := by
  have h' := Module.Flat.lTensor_preserves_injective_linearMap (M := B ⊗[R] M) f h
  rw [LinearMap.lTensor_inj_iff_rTensor_inj] at h' ⊢
  let eX := (AlgebraTensorModule.cancelBaseChange R B B X M).symm
  let eY := (AlgebraTensorModule.cancelBaseChange R B B Y M).symm
  refine (Equiv.comp_injective _ eY.toEquiv).mp ?_
  convert h'.comp eX.injective using 1
  funext z
  induction z using TensorProduct.inductionOn with
  | tmul x m => rfl
  | add x y hx hy =>
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, map_add] at hx hy ⊢
    rw [hx, hy]

/-- In degree one use flatness of the finite reduction on the kernel. In degree
`i + 2`, the induction hypothesis in degree `i + 1` makes the connecting map zero. -/
private theorem tor_epi {B : Type u} [CommRing B] [Algebra R B]
    (hflat : Module.Flat B (B ⊗[R] M)) (i : ℕ)
    (ih : 0 < i → ∀ (L : Type u) [AddCommGroup L] [Module R L] [Module B L]
      [IsScalarTower R B L], IsZero (((tensorLeft M).leftDerived i).obj (ModuleCat.of R L)))
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module B X] [IsScalarTower R B X]
    [Module R Y] [Module B Y] [IsScalarTower R B Y] (f : X →ₗ[B] Y)
    (h : Function.Surjective f) :
    Epi (((tensorLeft M).leftDerived (i + 1)).map (ModuleCat.ofHom (f.restrictScalars R))) := by
  have hs := LinearMap.shortExact_shortComplexKer (f := f.restrictScalars R) h
  apply ((tensorLeft M).leftDerived_exact_δ₁ hs i).epi_f
  cases i with
  | zero =>
    have := derived_zero_mono M (f.restrictScalars R).shortComplexKer.f
      (flat_tensor_inj M hflat f.ker.subtype f.ker.injective_subtype)
    exact zero_of_comp_mono _ ((tensorLeft M).leftDerivedδ_comp_map_f hs 0)
  | succ i => exact (ih (Nat.succ_pos _) (f.ker.restrictScalars R)).eq_of_tgt _ _

/-- A pro-zero system of higher Tor groups against the quotients, together with
flatness at each level, gives vanishing against modules over any finite level. -/
private theorem vanish_of_transition (K : ℕ → Ideal R)
    (hf : ∀ e : ℕ, Module.Flat (R ⧸ K e) ((R ⧸ K e) ⊗[R] M))
    (ht : ∀ i e : ℕ, ∃ (m : ℕ) (h : K m ≤ K e),
      ((tensorLeft M).leftDerived (i + 1)).map (ModuleCat.ofHom
        (Ideal.Quotient.factorₐ R h).toLinearMap) = 0)
    (i : ℕ) (hi : 0 < i) :
    ∀ (e : ℕ), ∀ (N : Type u) [AddCommGroup N] [Module R N]
      [Module (R ⧸ K e) N] [IsScalarTower R (R ⧸ K e) N],
      IsZero (((tensorLeft M).leftDerived i).obj (ModuleCat.of R N)) := by
  induction i with
  | zero => exact (lt_irrefl _ hi).elim
  | succ i ih =>
    intro e N _ _ _ _
    obtain ⟨m, h, hm⟩ := ht i e
    let q := Ideal.Quotient.factorₐ R h
    let P := Projective.over (ModuleCat.of R N)
    let π := (Projective.π (ModuleCat.of R N)).hom
    let p := π.liftBaseChange (R ⧸ K e)
    let := Module.compHom N q.toRingHom
    have : IsScalarTower R (R ⧸ K m) N := IsScalarTower.of_algebraMap_smul fun r n => by
      change q (algebraMap R (R ⧸ K m) r) • n = _
      rw [AlgHom.commutes, algebraMap_smul]
    let f := π.liftBaseChange (R ⧸ K m)
    have hsur : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (Projective.π (ModuleCat.of R N))).mp
        inferInstance y
      exact ⟨1 ⊗ₜ[R] x, LinearMap.liftBaseChange_one_tmul _ π x⟩
    have hE := tor_epi M (hf m) i (fun h' => ih h' m) f hsur
    have ht' := transition_projective M (ModuleCat.ofHom q.toLinearMap) P _ hm
    have heq : ModuleCat.ofHom (f.restrictScalars R) =
        (tensorRight P).map (ModuleCat.ofHom q.toLinearMap) ≫
        ModuleCat.ofHom (p.restrictScalars R) := by
      apply ModuleCat.hom_ext
      refine TensorProduct.ext' fun x y => ?_
      change f (x ⊗ₜ[R] y) = p (q x ⊗ₜ[R] y)
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
      rfl
    rw [heq, Functor.map_comp, ht', zero_comp] at hE
    exact @IsZero.of_epi_zero _ _ _ _ _ hE

end DimensionShift

section Transition

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

private theorem tensor_kernel {X U : ModuleCat.{u} R} (a b : R)
    (q : X ⟶ U) (f d : U ⟶ X) (hq : Function.Surjective q.hom)
    (hf : q ≫ f = a • 𝟙 X) (hd : q ≫ d = b • 𝟙 X)
    (hb : ∀ z : M ⊗[R] X, a • z = 0 → b • z = 0)
    (x : M ⊗[R] U) (hx : f.hom.lTensor M x = 0) :
    d.hom.lTensor M x = 0 := by
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective M hq x
  have he (g : U ⟶ X) (r : R) (h : q ≫ g = r • 𝟙 X) :
      g.hom.lTensor M (q.hom.lTensor M z) = r • z := by
    rw [← LinearMap.lTensor_comp_apply, ← ModuleCat.hom_comp, h, ModuleCat.hom_smul,
      ModuleCat.hom_id, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
      LinearMap.id_apply]
  rw [he f a hf] at hx
  rw [he d b hd, hb z hx]

private theorem transition_zero {S T : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) (ht : T.ShortExact) (φ : S ⟶ T)
    (d : S.X₁ ⟶ S.X₂) (t : S.X₂ ⟶ T.X₁) (hdt : φ.τ₁ = d ≫ t)
    (hS : ∀ i, IsZero (((tensorLeft M).leftDerived (i + 1)).obj S.X₂))
    (hT : ∀ i, IsZero (((tensorLeft M).leftDerived (i + 1)).obj T.X₂))
    (hd : ∀ x, S.f.hom.lTensor M x = 0 → d.hom.lTensor M x = 0) (i : ℕ) :
    ((tensorLeft M).leftDerived (i + 1)).map φ.τ₃ = 0 := by
  let F := tensorLeft M
  have : Mono (F.leftDerivedδ ht i) :=
    (F.leftDerived_exact_δ₁ ht i).mono_g ((hT i).eq_of_src _ _)
  apply (cancel_mono (F.leftDerivedδ ht i)).mp
  rw [F.leftDerivedδ_naturality hs ht, hdt, Functor.map_comp, zero_comp, ← Category.assoc]
  suffices F.leftDerivedδ hs i ≫ (F.leftDerived i).map d = 0 by rw [this, zero_comp]
  cases i with
  | succ i =>
    exact (hS i).eq_of_tgt _ _
  | zero =>
    let e := F.leftDerivedZeroIsoSelf
    have h : F.leftDerivedδ hs 0 ≫ e.hom.app S.X₁ ≫ F.map S.f = 0 := by
      rw [← e.hom.naturality, ← Category.assoc, F.leftDerivedδ_comp_map_f hs, zero_comp]
    apply (cancel_mono (e.hom.app S.X₂)).mp
    rw [Category.assoc, e.hom.naturality d, zero_comp]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => hd _ ?_
    exact congrArg (fun k => ModuleCat.Hom.hom k x) h

/-- The kernel map from level `n + c` to level `n` factors through `X`
by sending `r ^ (n + c) • x` to `r ^ c • x`. Bounded torsion makes this well-defined.
The same bound after tensoring kills the remaining kernel in degree one. -/
private theorem quotient_transition {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (s : X →ₗ[R] Y) (t : X →ₗ[R] Z) (f : Y →ₗ[R] Z)
    (hs : Function.Surjective s) (ht : Function.Surjective t) (hf : f.comp s = t)
    (r : R) (n c : ℕ)
    (hk : ∀ x, s x = 0 ↔ ∃ y, r ^ (n + c) • y = x)
    (hl : ∀ x, t (r ^ n • x) = 0)
    (hx : ∀ x : X, r ^ (n + c) • x = 0 → r ^ c • x = 0)
    (hm : ∀ x : M ⊗[R] X, r ^ (n + c) • x = 0 → r ^ c • x = 0)
    (hTor : ∀ i, IsZero (((tensorLeft M).leftDerived (i + 1)).obj (ModuleCat.of R X)))
    (i : ℕ) :
    ((tensorLeft M).leftDerived (i + 1)).map (ModuleCat.ofHom f) = 0 := by
  let q : X →ₗ[R] s.ker := (r ^ (n + c) • LinearMap.id).codRestrict s.ker fun x =>
    (hk _).mpr ⟨x, rfl⟩
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, he⟩ := (hk _).mp y.property
    exact ⟨x, Subtype.ext he⟩
  have hqk : q.ker ≤ (r ^ c • (LinearMap.id : X →ₗ[R] X)).ker := by
    intro x hx'
    exact hx x (congrArg Subtype.val (LinearMap.mem_ker.mp hx'))
  let d := LinearMap.liftOfSurjective hq ⟨_, hqk⟩
  let l := (r ^ n • (LinearMap.id : X →ₗ[R] X)).codRestrict t.ker fun x => hl x
  have hd (x) : d (q x) = r ^ c • x := LinearMap.equivOfSurjective_apply hq hqk
  let φ : s.shortComplexKer ⟶ t.shortComplexKer :=
    { τ₁ := ModuleCat.ofHom d ≫ ModuleCat.ofHom l
      τ₂ := 𝟙 _
      τ₃ := ModuleCat.ofHom f
      comm₁₂ := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        obtain ⟨x, rfl⟩ := hq x
        change r ^ n • d (q x) = r ^ (n + c) • x
        rw [hd, smul_smul, pow_add]
      comm₂₃ := ModuleCat.hom_ext hf.symm }
  refine transition_zero M (LinearMap.shortExact_shortComplexKer hs)
    (LinearMap.shortExact_shortComplexKer ht) φ (ModuleCat.ofHom d) (ModuleCat.ofHom l)
    rfl hTor hTor ?_ i
  exact tensor_kernel M (r ^ (n + c)) (r ^ c) (ModuleCat.ofHom q) (ModuleCat.ofHom s.ker.subtype)
    (ModuleCat.ofHom d) hq rfl
    (ModuleCat.hom_ext (LinearMap.ext hd)) hm

end Transition

section Powers

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (I : Ideal R) (r : R)

private theorem quotient_factor_kernel (n : ℕ) (x : R ⧸ I) :
    (Ideal.Quotient.factorₐ R (show I ≤ I ⊔ Ideal.span {r ^ n} from le_sup_left)) x = 0 ↔
      ∃ y, r ^ n • y = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, map_mul]
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hy
    have h := Ideal.Quotient.eq.mp hy.symm
    exact Submodule.mem_sup.mpr ⟨_, h, _, Ideal.mem_span_singleton.mpr ⟨y, rfl⟩,
      sub_add_cancel _ _⟩

private theorem powers_transition (c : ℕ)
    (hx : ∀ x : R ⧸ I, ∀ m : ℕ, r ^ m • x = 0 → r ^ c • x = 0)
    (hm : ∀ x : M ⊗[R] (R ⧸ I), ∀ m : ℕ, r ^ m • x = 0 → r ^ c • x = 0)
    (hTor : ∀ i, IsZero (((tensorLeft M).leftDerived (i + 1)).obj (ModuleCat.of R (R ⧸ I))))
    (i n : ℕ) :
    let J := fun m : ℕ => I ⊔ Ideal.span {r ^ m}
    ∃ (m : ℕ) (h : J m ≤ J n), ((tensorLeft M).leftDerived (i + 1)).map
      (ModuleCat.ofHom (Ideal.Quotient.factorₐ R h).toLinearMap) = 0 := by
  intro J
  let e (a : ℕ) := (Ideal.Quotient.factorₐ R (show I ≤ J a from le_sup_left)).toLinearMap
  have he (a : ℕ) : Function.Surjective (e a) :=
    Ideal.Quotient.factor_surjective (show I ≤ J a from le_sup_left)
  have h : J (n + c) ≤ J n := by
    unfold J
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_add_right _ _)) _
  let f := (Ideal.Quotient.factorₐ R h).toLinearMap
  refine ⟨n + c, h, ?_⟩
  exact quotient_transition M (e (n + c)) (e n) f
    (he _) (he _) (by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl) r n c (quotient_factor_kernel I r _)
    (fun x => (quotient_factor_kernel I r _ _).mpr ⟨x, rfl⟩)
    (fun x => hx x _) (fun x => hm x _) hTor i

private theorem flat_of_larger_ideal {J : Ideal R} (h : I ≤ J)
    (hf : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M)) :
    Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] M) := by
  let := (Ideal.Quotient.factor h).toAlgebra
  have : IsScalarTower R (R ⧸ I) (R ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Flat.of_linearEquiv
    (AlgebraTensorModule.cancelBaseChange R (R ⧸ I) (R ⧸ J) (R ⧸ J) M).symm

end Powers

section Criterion

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The invertibility of the extended Cartier ideal makes the two-term resolution
of the residue ring stay exact after tensoring. -/
private theorem tor_cartier [Algebra R S] (I : Ideal R) [Module.Invertible R I]
    [Module.Invertible S (I.map (algebraMap R S))] (i : ℕ) :
    IsZero (((tensorLeft (ModuleCat.of R S)).leftDerived (i + 1)).obj
      (ModuleCat.of R (R ⧸ I))) := by
  have he := LinearMap.exact_subtype_mkQ I
  let T := ModuleCat.shortComplexOfCompEqZero _ _ he.linearMap_comp_eq_zero
  have ht := ModuleCat.shortComplex_shortExact T he I.injective_subtype I.mkQ_surjective
  let M := ModuleCat.of R S
  have hmid : IsZero (((tensorLeft M).leftDerived (i + 1)).obj T.X₂) :=
    isZero_Tor_succ_of_projective _ M (ModuleCat.of R R) _
  refine ((tensorLeft M).leftDerived_exact_δ₁ ht i).isZero_X₂ (hmid.eq_of_src _ _) ?_
  cases i with
  | succ i =>
    have h : IsZero (((tensorLeft M).leftDerived (i + 1)).obj T.X₁) :=
      isZero_Tor_succ_of_projective _ M (ModuleCat.of R I) _
    exact h.eq_of_tgt _ _
  | zero =>
    have h : Function.Injective (I.subtype.lTensor S) := by
      let g := (I.map (algebraMap R S)).subtype.comp ((Algebra.idealMap S I).liftBaseChange S)
      have hg : Function.Injective g := Subtype.val_injective.comp
        (Ideal.liftBaseChange_idealMap_bijective_of_invertible S I).injective
      have eq : (TensorProduct.rid R S).toLinearMap.comp (I.subtype.lTensor S) =
          g.restrictScalars R := by
        refine TensorProduct.ext' fun x y => ?_
        change TensorProduct.rid R S (x ⊗ₜ[R] (y : R)) = g (x ⊗ₜ[R] y)
        simp only [TensorProduct.rid_tmul, g, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul,
          Submodule.subtype_apply, SetLike.val_smul, Algebra.idealMap_apply_coe, Algebra.smul_def,
          Algebra.algebraMap_self_apply, mul_comm]
      have hc : Function.Injective ((TensorProduct.rid R S).toLinearMap.comp
          (I.subtype.lTensor S)) := eq.symm ▸ hg
      exact fun _ _ hxy => hc (congrArg (TensorProduct.rid R S) hxy)
    have := derived_zero_mono M T.f h
    exact zero_of_comp_mono _ ((tensorLeft M).leftDerivedδ_comp_map_f ht 0)

private theorem quotient_faithful [Algebra R S] (I : Ideal R) (J : Ideal S)
    (h : I.map (algebraMap R S) = J)
    (hf : (Ideal.quotientMap J (algebraMap R S)
      (Ideal.map_le_iff_le_comap.mp h.le)).FaithfullyFlat) :
    Module.FaithfullyFlat (R ⧸ I) ((R ⧸ I) ⊗[R] S) := by
  subst J
  change (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S))).FaithfullyFlat at hf
  rw [RingHom.faithfullyFlat_algebraMap_iff] at hf
  exact Module.FaithfullyFlat.of_linearEquiv _ _
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv.symm

private theorem complete_ff_criterion [Algebra R S] (r : R) (I : Ideal R)
    [Module.Invertible R I] [Module.Invertible S (I.map (algebraMap R S))]
    (c : ℕ) (hx : ∀ x : R ⧸ I, ∀ m : ℕ, r ^ m • x = 0 → r ^ c • x = 0)
    (hy : ∀ x : S ⧸ I.map (algebraMap R S), ∀ m : ℕ, r ^ m • x = 0 → r ^ c • x = 0)
    (K : Ideal R) (hK : K = Ideal.span {r} ⊔ I)
    (hf : ∀ m : ℕ, 1 ≤ m → Module.FaithfullyFlat (R ⧸ K ^ m) ((R ⧸ K ^ m) ⊗[R] S)) :
    IsCompletelyFaithfullyFlatModule R K (ModuleCat.of R S) := by
  have h₁ := hf 1 le_rfl
  rw [pow_one] at h₁
  refine ⟨⟨?_, h₁.toFlat⟩, h₁⟩
  let M := ModuleCat.of R S
  let J (n : ℕ) := I ⊔ Ideal.span {r ^ n}
  have hflat (n : ℕ) : Module.Flat (R ⧸ J n) ((R ⧸ J n) ⊗[R] M) := by
    refine flat_of_larger_ideal M (K ^ (n + 1)) ?_ (hf (n + 1) (Nat.succ_pos _)).toFlat
    rw [hK]
    exact Ideal.sup_pow_add_le_pow_sup_pow.trans (by
      rw [pow_one, Ideal.span_singleton_pow, sup_comm])
  have hm (x : M ⊗[R] (R ⧸ I)) (m : ℕ) (h : r ^ m • x = 0) : r ^ c • x = 0 := by
    let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearEquiv
      |>.restrictScalars R
    apply e.injective
    rw [map_smul, map_zero]
    apply hy _ m
    rw [← map_smul, h, map_zero]
  intro i hi
  have h := vanish_of_transition M J hflat
    (powers_transition M I r c hx hm (tor_cartier I)) i hi 1 (R ⧸ J 1)
  have hJ : J 1 = K := by unfold J; rw [pow_one, sup_comm, hK]
  rw [hJ] at h
  exact h

/-- Criterion used in the construction of BS Corollary 3.12, p. 33. For bounded prisms,
ordinary faithful flatness modulo all powers of the ideal of definition implies complete
faithful flatness. -/
public theorem isFaithfullyFlat_of_quotient_powers
    {p : ℕ} [Fact p.Prime] [TauCeti.DeltaRing p R] [TauCeti.DeltaRing p S]
    {P : TauCeti.Prism p R} {Q : TauCeti.Prism p S}
    (f : P.Hom Q) (hp : P.IsBounded) (hq : Q.IsBounded)
    (K : Ideal R) (hk : K = Ideal.span {(p : R)} ⊔ P.ideal)
    (L : Ideal S) (hl : K.map f.toRingHom = L)
    (hf : ∀ e : ℕ, 1 ≤ e → (Ideal.quotientMap (L ^ e) f.toRingHom (I := K ^ e)
      (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hl]))).FaithfullyFlat) :
    IsFaithfullyFlat f := by
  let := f.toRingHom.toAlgebra
  have hI : P.ideal.map (algebraMap R S) = Q.ideal := f.map_ideal_eq
  have : Module.Invertible S (P.ideal.map (algebraMap R S)) := hI.symm ▸ Q.invertible
  obtain ⟨a, ha⟩ := P.isBounded_iff.mp hp
  obtain ⟨b, hb⟩ := Q.isBounded_iff.mp hq
  unfold IsFaithfullyFlat
  rw [← hk]
  refine complete_ff_criterion (S := S) (p : R) P.ideal (a + b) ?_ ?_ K hk ?_
  · intro x m hx
    simp only [Algebra.smul_def, map_pow, map_natCast] at hx ⊢
    rw [pow_add, mul_comm (_ ^ a), mul_assoc, ha x ⟨m, hx⟩, mul_zero]
  · rw [hI]
    intro x m hx
    simp only [Algebra.smul_def, map_pow, map_natCast] at hx ⊢
    rw [pow_add, mul_assoc, hb x ⟨m, hx⟩, mul_zero]
  · intro e he
    exact quotient_faithful (K ^ e) (L ^ e)
      (by rw [Ideal.map_pow]; exact congrArg (· ^ e) hl) (hf e he)

end Criterion

end Masullo.Foundations.PrismaticSite

end
