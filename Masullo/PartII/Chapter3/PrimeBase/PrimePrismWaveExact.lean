module

public import Masullo.PartII.Chapter3.PrimeBase.PrimeCompletionIdealsExact
import Masullo.PartII.Chapter3.PrimeBase.PrimePrismWaveExact_Imports

/-! Complete, §II.3.6.2, pp. 194–195. The bounded prism at a rational prime. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeDivisorData

open CategoryTheory TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Pointwise

section
variable {R : Type*} [CommRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Bounded torsion and comparison at every finite precision imply that multiplication by p
is invertible on the kernel and cokernel. -/
private theorem ppw352_pdiv_of_precision (p : Nat.Primes) (c : ℕ) (f : M →ₗ[R] N)
    (hM : TorsionBound p c M) (hN : TorsionBound p c N)
    (hs : ∀ n y, ∃ x z, y = f x + p.val ^ n • z)
    (hi : ∀ n x y, f x = p.val ^ n • y → ∃ t, x = p.val ^ n • t) :
    Function.Bijective (fun x : LinearMap.ker f => p.val • x) ∧
      Function.Bijective (fun x : N ⧸ LinearMap.range f => p.val • x) := by
  have hl (x : M) (hx : p.val • x = 0) (hfx : f x = 0) : x = 0 := by
    obtain ⟨t, rfl⟩ := hi c x 0 (by rw [hfx, smul_zero])
    exact hM t ⟨c + 1, Nat.succ_pos _, by rwa [pow_succ', mul_smul]⟩
  have hm (x : M) (y : N) (hxy : f x = p.val • y) :
      ∃ t, p.val • t = x ∧ f t = y := by
    obtain ⟨a, b, hab⟩ := hs c y
    have h : f (x - p.val • a) = p.val ^ (c + 1) • b := by
      rw [map_sub, map_nsmul, hxy, hab, smul_add, smul_smul, ← pow_succ',
        add_sub_cancel_left]
    obtain ⟨t, ht⟩ := hi (c + 1) _ _ h
    rw [ht, map_nsmul] at h
    have hz := hN (b - f t) ⟨c + 1, Nat.succ_pos _, by
      rw [smul_sub, h, sub_self]⟩
    rw [smul_sub, sub_eq_zero] at hz
    refine ⟨a + p.val ^ c • t, ?_, ?_⟩
    · rw [smul_add, smul_smul, ← pow_succ', ← ht]
      abel
    · rw [map_add, map_nsmul, ← hz, ← hab]
  let q := (LinearMap.range f).mkQ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y h
    apply Subtype.ext
    exact sub_eq_zero.mp (hl ((x : M) - y)
      (by rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val h)
      (by rw [map_sub, x.property, y.property, sub_zero]))
  · intro x
    obtain ⟨t, ht, hft⟩ := hm x 0 (by rw [x.property, smul_zero])
    exact ⟨⟨t, hft⟩, Subtype.ext ht⟩
  · intro x y h
    obtain ⟨z, hz⟩ := (LinearMap.range f).mkQ_surjective (x - y)
    have h0 : q (p.val • z) = 0 := by
      rw [map_nsmul, show q z = x - y from hz, smul_sub, sub_eq_zero]
      exact h
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨b, _, hb⟩ := hm a z ha
    exact sub_eq_zero.mp (hz.symm.trans
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hb⟩))
  · intro y
    obtain ⟨z, rfl⟩ := (LinearMap.range f).mkQ_surjective y
    obtain ⟨a, b, hab⟩ := hs 1 z
    rw [pow_one] at hab
    refine ⟨q b, ?_⟩
    change p.val • q b = q z
    rw [hab, map_add, map_nsmul,
      show q (f a) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩, zero_add]
end

section
universe u
variable {A : Type u} [CommRing A] (p : Nat.Primes)
local notation "P" => Ideal.span {(p.val : A)}

private theorem ppw352_mem_prime_pow {M : Type*} [AddCommGroup M] [Module A M]
    (n : ℕ) (x : M) :
    x ∈ P ^ n • (⊤ : Submodule A M) ↔ ∃ y : M, p.val ^ n • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

private theorem ppw352_completionEquiv_of {S : Type*} [CommRing S] [Algebra A S]
    (K : Ideal A) {L : Ideal S} (h : K.map (algebraMap A S) = L) (x : S) :
    (show AdicCompletion K S ≃ₗ[A] AdicCompletion L S from
      h ▸ AdicCompletion.mapAlgebraMapLinearEquiv K S S) (AdicCompletion.of K S x) =
      AdicCompletion.of L S x := by
  subst L
  exact AdicCompletion.mapAlgebraMapLinearEquiv_of K S S x

private theorem ppw352_quotient_pdiv (J : Ideal A) (c : ℕ)
    (hc : TorsionBound p c (A ⧸ J)) :
    let K := P ⊔ J
    let f := AdicCompletion.of K (A ⧸ J)
    Function.Bijective (fun x : LinearMap.ker f => p.val • x) ∧
      Function.Bijective (fun x : AdicCompletion K (A ⧸ J) ⧸ LinearMap.range f => p.val • x) := by
  let K := P ⊔ J
  let Q := A ⧸ J
  let L := Ideal.span {(p.val : Q)}
  let N := AdicCompletion L Q
  let f := AdicCompletion.of K Q
  have hK : K.map (algebraMap A Q) = L := by
    change K.map (Ideal.Quotient.mk J) = L
    simp only [K, L, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_quotient_self, sup_bot_eq]
    rfl
  let e : AdicCompletion K Q ≃ₗ[A] AdicCompletion L Q :=
    hK ▸ AdicCompletion.mapAlgebraMapLinearEquiv K Q Q
  have he (x : Q) : e (f x) = AdicCompletion.of L Q x := by
    exact ppw352_completionEquiv_of K hK x
  let Z := Ideal.span {(p.val : ℤ)}
  have hZ : Z.map (algebraMap ℤ Q) = L := by
    simp only [Z, L, Ideal.map_span, Set.image_singleton, map_natCast]
  let g : AdicCompletion Z Q ≃ₗ[ℤ] AdicCompletion L Q :=
    hZ ▸ AdicCompletion.mapAlgebraMapLinearEquiv Z Q Q
  have hN : TorsionBound p c (AdicCompletion K Q) := by
    let v := e.toAddEquiv.trans g.symm.toAddEquiv
    intro x ⟨n, hn, hx⟩
    apply v.injective
    rw [map_nsmul, map_zero]
    apply torsionBound_pCompletion p Q c hc
    exact ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  apply ppw352_pdiv_of_precision p c f hc hN
  · intro n y
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval L Q n (e y))
    have hz : AdicCompletion.eval L Q n (e y - AdicCompletion.of L Q a) = 0 := by
      rw [map_sub, AdicCompletion.eval_of]
      exact sub_eq_zero.mpr ha.symm
    have hz' : e y - AdicCompletion.of L Q a ∈ L ^ n • (⊤ : Submodule Q N) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)]
      exact hz
    obtain ⟨z, hz⟩ := (ppw352_mem_prime_pow (A := Q) p n _).mp hz'
    refine ⟨a, e.symm z, e.injective ?_⟩
    rw [map_add, he, map_nsmul, e.apply_symm_apply, hz]
    abel
  · intro n x y h
    have h' := congrArg (fun z => AdicCompletion.eval L Q n (e z)) h
    simp only [he, map_nsmul, AdicCompletion.eval_of] at h'
    have hy : p.val ^ n • AdicCompletion.eval L Q n (e y) = 0 := by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
        (AdicCompletion.eval L Q n (e y))
      rw [← hz, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact (ppw352_mem_prime_pow (A := Q) p n _).mpr ⟨z, rfl⟩
    rw [hy] at h'
    obtain ⟨t, ht⟩ := (ppw352_mem_prime_pow (A := Q) p n x).mp
      ((Submodule.Quotient.mk_eq_zero _).mp h')
    exact ⟨t, ht.symm⟩
end

section
universe u
variable {A : Type u} [CommRing A]

/-- Derived completeness of the target implies derived completeness of each module of morphisms. -/
private theorem ppw352_homComplete {J : Ideal A} {X E : DerivedCategory (ModuleCat.{u} A)}
    (hE : _root_.IsDerivedComplete J E) : TauCeti.IsDerivedComplete J (X ⟶ E) := by
  rw [TauCeti.isDerivedComplete_iff]
  intro a ha
  let P := ∏ᶜ fun _ : ℕ => E
  let d := oneSubSmulShift E a
  let e : (ℕ → (X ⟶ E)) ≃ (X ⟶ P) :=
    { toFun := Pi.lift
      invFun := fun f n => f ≫ Pi.π (fun _ : ℕ => E) n
      left_inv := fun f => funext fun n => Pi.lift_comp_π f n
      right_inv := fun f => Pi.hom_ext _ _ fun n => Pi.lift_comp_π _ n }
  have he (f : ℕ → (X ⟶ E)) : e (telescope (X ⟶ E) a f) = e f ≫ d := by
    apply Pi.hom_ext
    intro n
    change Pi.lift (telescope (X ⟶ E) a f) ≫ Pi.π _ n =
      (Pi.lift f ≫ d) ≫ Pi.π _ n
    simp only [d, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub,
      Linear.comp_smul, telescope_apply, Pi.lift_comp_π]
  have heq : telescope (X ⟶ E) a =
      e.symm ∘ (fun f : X ⟶ P => f ≫ d) ∘ e := by
    funext f
    change _ = e.symm (e f ≫ d)
    rw [← he, e.symm_apply_apply]
  rw [heq]
  exact e.symm.bijective.comp
    (((isIso_iff_yoneda_map_bijective d).mp (hE a ha) X).comp e.bijective)

/-- Shift all maps out of an object into derived complete targets. -/
private theorem ppw352_orthogonal {J : Ideal A} (X : DerivedCategory (ModuleCat.{u} A))
    (h : ∀ E : DerivedCategory (ModuleCat.{u} A), _root_.IsDerivedComplete J E → ∀ f : X ⟶ E, f = 0)
    (E : DerivedCategory (ModuleCat.{u} A)) (hE : _root_.IsDerivedComplete J E) :
      DerivedComplete.IsLeftOrthogonalShifts E X := by
  intro k f
  let F := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-k)
  let e := shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} A)) k (-k) (add_neg_cancel k)
  have hz := h (E⟦-k⟧) (isDerivedComplete_shift J hE (-k)) (e.inv.app X ≫ F.map f)
  apply F.map_injective
  rw [F.map_zero, ← cancel_epi (e.inv.app X), hz, comp_zero]

/-- If no shift of the third term maps nontrivially to E, the first map of the triangle
induces a bijection on maps to E. -/
private theorem ppw352_bijectiveTriangle
    {T : Triangle (DerivedCategory (ModuleCat.{u} A))} (hT : T ∈ distTriang _)
    {E : DerivedCategory (ModuleCat.{u} A)} (h : DerivedComplete.IsLeftOrthogonalShifts E T.obj₃) :
    Function.Bijective fun f : T.obj₂ ⟶ E => T.mor₁ ≫ f := by
  have h₀ (f : T.obj₃ ⟶ E) : f = 0 := by
    have hz := h 0 ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).hom.app T.obj₃ ≫ f)
    rw [← cancel_epi ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).hom.app T.obj₃), hz, comp_zero]
  refine ⟨fun f g hf => ?_, fun f => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ T hT (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact hf)
    rw [ht, h₀ t, comp_zero]
  · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang T hT) f (by
      dsimp [Triangle.invRotate]
      rw [Preadditive.neg_comp]
      exact neg_eq_zero.mpr (h (-1) _))
    exact ⟨g, hg.symm⟩

/-- When the first morphism of a distinguished triangle is a sum of J-multiples
of morphisms, orthogonality of the third term to a derived J-complete target forces
orthogonality of the middle term by derived Nakayama on the module of morphisms. -/
private theorem ppw352_homZero_of_triangle {J : Ideal A} (hJ : J.FG)
    {T : Triangle (DerivedCategory (ModuleCat.{u} A))} (hT : T ∈ distTriang _)
    {n : ℕ} (r : Fin n → J)
    (g : Fin n → (T.obj₁ ⟶ T.obj₂))
    (hμ : T.mor₁ = ∑ i, (r i : A) • g i)
    {E : DerivedCategory (ModuleCat.{u} A)} (hE : _root_.IsDerivedComplete J E)
    (h : DerivedComplete.IsLeftOrthogonalShifts E T.obj₃) :
    ∀ f : T.obj₂ ⟶ E, f = 0 := by
  classical
  have hb := ppw352_bijectiveTriangle hT h
  have ht : J • (⊤ : Submodule A (T.obj₂ ⟶ E)) = ⊤ := by
    apply top_unique
    intro f _
    choose t ht using fun i => hb.surjective (g i ≫ f)
    have hsum : f = ∑ i, (r i : A) • t i := by
      apply hb.injective
      change T.mor₁ ≫ f = T.mor₁ ≫ _
      rw [Preadditive.comp_sum]
      simp only [Linear.comp_smul, ht]
      rw [hμ, Preadditive.sum_comp]
      simp only [Linear.smul_comp]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (r i).property Submodule.mem_top
  have := (ppw352_homComplete hE).subsingleton_of_smul_top_eq_top hJ ht
  exact fun f => Subsingleton.elim f 0

private theorem ppw352_piso_single (p : ℕ) (M : Type u) [AddCommGroup M] [Module A M]
    (h : Function.Bijective (fun x : M => p • x)) :
    IsIso (p • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M))) := by
  let X := ModuleCat.of A M
  have hi : IsIso (p • 𝟙 X) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have H := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map_isIso (p • 𝟙 X)
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at H

private theorem ppw352_piso_orthogonal (p : ℕ) {E X : DerivedCategory (ModuleCat.{u} A)}
    (hE : IsDerivedCompleteAt E (p : A)) (hX : IsIso (p • 𝟙 X)) :
    DerivedComplete.IsLeftOrthogonalShifts E X := by
  intro k f
  have h := (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) k).map_isIso (p • 𝟙 X)
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hE _ f
  rw [Nat.cast_smul_eq_nsmul]
  exact (isIso_iff_coyoneda_map_bijective _).mp h E

/-- The two exact sequences of a module map identify its effect on maps into a
derived p-complete object when p acts invertibly on its kernel and cokernel. -/
private theorem ppw352_pdiv_hom_bijective (p : ℕ)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (hk : Function.Bijective (fun x : LinearMap.ker f => p • x))
    (hq : Function.Bijective (fun x : N ⧸ LinearMap.range f => p • x))
    {E : DerivedCategory (ModuleCat.{u} A)} (hE : IsDerivedCompleteAt E (p : A)) :
    Function.Bijective (fun g : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A N) ⟶ E =>
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (ModuleCat.ofHom f) ≫ g) := by
  let im := LinearMap.range f
  let L := ModuleCat.shortComplexOfCompEqZero (LinearMap.ker f).subtype f.rangeRestrict
    (by ext x; simp)
  have hL : L.ShortExact := ModuleCat.shortComplex_shortExact L
    (fun x => by
      change f.rangeRestrict x = 0 ↔ ∃ y : LinearMap.ker f, (y : M) = x
      simp only [Subtype.ext_iff, Submodule.coe_zero, Subtype.exists, exists_prop,
        exists_eq_right, LinearMap.mem_ker]
      rfl)
    (LinearMap.ker f).injective_subtype (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  let T := ModuleCat.shortComplexOfCompEqZero im.subtype im.mkQ
    (LinearMap.exact_subtype_mkQ im).linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (LinearMap.exact_subtype_mkQ im) im.injective_subtype im.mkQ_surjective
  have h₁ := ppw352_bijectiveTriangle (rot_of_distTriang _ hL.singleTriangle_distinguished)
    (ppw352_piso_orthogonal p hE (by
      let X := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (LinearMap.ker f))
      have : IsIso (p • 𝟙 X) := ppw352_piso_single p _ hk
      have h := (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map_isIso (p • 𝟙 X)
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
      exact h))
  have h₂ := ppw352_bijectiveTriangle hT.singleTriangle_distinguished
    (ppw352_piso_orthogonal p hE (ppw352_piso_single p _ hq))
  have he : ModuleCat.ofHom f = ModuleCat.ofHom f.rangeRestrict ≫ ModuleCat.ofHom im.subtype := rfl
  rw [he, Functor.map_comp]
  simp only [Category.assoc]
  exact h₁.comp h₂

/-- Conversely, a map inducing bijections into all complete targets has a cone admitting
no maps to any complete target. -/
private theorem ppw352_cone_homZero {J : Ideal A}
    {T : Triangle (DerivedCategory (ModuleCat.{u} A))} (hT : T ∈ distTriang _)
    (hb : ∀ E : DerivedCategory (ModuleCat.{u} A), _root_.IsDerivedComplete J E →
      Function.Bijective fun g : T.obj₂ ⟶ E => T.mor₁ ≫ g)
    (E : DerivedCategory (ModuleCat.{u} A)) (hE : _root_.IsDerivedComplete J E)
    (f : T.obj₃ ⟶ E) : f = 0 := by
  have hz : T.mor₂ ≫ f = 0 := (hb E hE).injective (by
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp, comp_zero])
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T hT f hz
  let F := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)
  let adj := (shiftEquiv (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).toAdjunction
  obtain ⟨g', hg'⟩ := (hb (E⟦(-1 : ℤ)⟧) (isDerivedComplete_shift J hE (-1))).surjective
    (adj.homEquiv T.obj₁ E g)
  let k := (adj.homEquiv T.obj₂ E).symm g'
  have hk : F.map T.mor₁ ≫ k = g := (adj.homEquiv T.obj₁ E).injective (by
    change (adj.homEquiv _ _) ((shiftEquiv _ (1 : ℤ)).functor.map T.mor₁ ≫ k) = _
    rw [adj.homEquiv_naturality_left, show adj.homEquiv T.obj₂ E k = g' from
      (adj.homEquiv T.obj₂ E).apply_symm_apply _]
    exact hg')
  rw [hg, ← hk, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
end

section
universe u
variable {A : Type u} [CommRing A]
open CochainComplex HomologicalComplex

/-- Take the mapping cone of a natural transformation between complex-valued functors. -/
private def ppw352_coneFunctor
    {F G : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ} (η : F ⟶ G) :
    ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj M := mappingCone (η.app M)
  map f := mappingCone.map _ _ (F.map f) (G.map f) (η.naturality f).symm
  map_id M := by
    apply HomologicalComplex.Hom.ext
    funext i
    simp [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map]
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext i
    simp [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map]

private theorem ppw352_coneFunctor_additive
    {F G : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ} (η : F ⟶ G)
    [F.Additive] [G.Additive] : (ppw352_coneFunctor η).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.Hom.ext
    funext n
    rw [HomologicalComplex.add_f_apply]
    let m (h : X ⟶ Y) : mappingCone (η.app X) ⟶ mappingCone (η.app Y) :=
      mappingCone.map _ _ (F.map h) (G.map h) (η.naturality h).symm
    change (m (f + g)).f n = (m f).f n + (m g).f n
    rw [mappingCone.ext_from_iff (η.app X) (n + 1) n rfl]
    constructor <;> rw [Preadditive.comp_add] <;> simp [m, mappingCone.map]

private theorem ppw352_coneFunctor_linear
    {F G : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ} (η : F ⟶ G)
    [F.Linear A] [G.Linear A] : (ppw352_coneFunctor η).Linear A where
  map_smul := by
    intro X Y f a
    apply HomologicalComplex.Hom.ext
    funext n
    rw [HomologicalComplex.smul_f_apply]
    let m (h : X ⟶ Y) : mappingCone (η.app X) ⟶ mappingCone (η.app Y) :=
      mappingCone.map _ _ (F.map h) (G.map h) (η.naturality h).symm
    change (m (a • f)).f n = a • (m f).f n
    rw [mappingCone.ext_from_iff (η.app X) (n + 1) n rfl]
    constructor <;> rw [Linear.comp_smul] <;> simp [m, mappingCone.map, Linear.smul_comp]

private def ppw352_coneXIso {M N : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : M ⟶ N) (i : ℤ) : (mappingCone f).X i ≅ M.X (i + 1) ⊞ N.X i :=
  homotopyCofiber.XIsoBiprod f i (i + 1) rfl

@[reassoc (attr := simp)]
private theorem ppw352_coneXIso_inl {M N : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : M ⟶ N) (i : ℤ) :
    (mappingCone.inl f).v (i + 1) i (by omega) ≫ (ppw352_coneXIso f i).hom = biprod.inl :=
  homotopyCofiber.inlX_XIsoBiprod_hom f (i + 1) i rfl

@[reassoc (attr := simp)]
private theorem ppw352_coneXIso_inr {M N : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : M ⟶ N) (i : ℤ) :
    (mappingCone.inr f).f i ≫ (ppw352_coneXIso f i).hom = biprod.inr :=
  homotopyCofiber.inrX_XIsoBiprod_hom f (i + 1) i rfl

private theorem ppw352_coneFunctor_map_XIso
    {F G : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ} (η : F ⟶ G)
    {M N : ModuleCat.{u} A} (f : M ⟶ N) (i : ℤ) :
    ((ppw352_coneFunctor η).map f).f i ≫
        (ppw352_coneXIso (η.app N) i).hom =
      (ppw352_coneXIso (η.app M) i).hom ≫
        biprod.map ((F.map f).f (i + 1)) ((G.map f).f i) := by
  change (mappingCone.map _ _ (F.map f) (G.map f) (η.naturality f).symm).f i ≫ _ = _
  rw [mappingCone.ext_from_iff (η.app M) (i + 1) i rfl]
  constructor <;> refine biprod.hom_ext _ _ ?_ ?_ <;> simp [mappingCone.map]

/-- Exactness of the direct sum of two short exact sequences of modules. -/
private theorem ppw352_biprod_shortExact {X Y : ShortComplex (ModuleCat.{u} A)}
    (hX : X.ShortExact) (hY : Y.ShortExact) :
    let h := show biprod.map X.f Y.f ≫ biprod.map X.g Y.g = 0 by
      apply biprod.hom_ext <;> simp [X.zero, Y.zero]
    (ShortComplex.mk (biprod.map X.f Y.f) (biprod.map X.g Y.g) h).ShortExact := by
  intro h
  have := hX.mono_f
  have := hY.mono_f
  have := hX.epi_g
  have := hY.epi_g
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  refine ((ShortComplex.exact_and_mono_f_iff_f_is_kernel _).2 ⟨?_⟩).1
  refine KernelFork.IsLimit.ofι _ _
    (fun {T} s hs => biprod.lift
      (hX.exact.lift (s ≫ biprod.fst) (by simpa using hs =≫
        (biprod.fst : X.X₃ ⊞ Y.X₃ ⟶ X.X₃)))
      (hY.exact.lift (s ≫ biprod.snd) (by simpa using hs =≫
        (biprod.snd : X.X₃ ⊞ Y.X₃ ⟶ Y.X₃)))) ?_ ?_
  · intro T s hs
    refine biprod.hom_ext _ _ ?_ ?_
    · simp
    · simp
  · intro T s hs m hm
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [biprod.lift_fst]
      refine (cancel_mono X.f).1 ?_
      rw [hX.exact.lift_f]
      simpa using hm =≫ (biprod.fst : X.X₂ ⊞ Y.X₂ ⟶ X.X₂)
    · rw [biprod.lift_snd]
      refine (cancel_mono Y.f).1 ?_
      rw [hY.exact.lift_f]
      simpa using hm =≫ (biprod.snd : X.X₂ ⊞ Y.X₂ ⟶ Y.X₂)

/-- A termwise short exact sequence of arrows yields a short exact sequence of mapping cones. -/
private theorem ppw352_coneFunctor_shortExact
    {F G : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (η : F ⟶ G) [F.Additive] [G.Additive]
    (T : ShortComplex (ModuleCat.{u} A))
    (hF : (T.map F).ShortExact) (hG : (T.map G).ShortExact) :
    let : (ppw352_coneFunctor η).Additive := ppw352_coneFunctor_additive η
    (T.map (ppw352_coneFunctor η)).ShortExact := by
  let : (ppw352_coneFunctor η).Additive := ppw352_coneFunctor_additive η
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have hFi := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hF (i + 1)
  have hGi := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hG i
  let X := (T.map F).map (HomologicalComplex.eval _ _ (i + 1))
  let Y := (T.map G).map (HomologicalComplex.eval _ _ i)
  have hB := ppw352_biprod_shortExact (X := X) (Y := Y) hFi hGi
  exact (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
    (ppw352_coneXIso (η.app T.X₁) i)
    (ppw352_coneXIso (η.app T.X₂) i)
    (ppw352_coneXIso (η.app T.X₃) i)
    (ppw352_coneFunctor_map_XIso η T.f i).symm
    (ppw352_coneFunctor_map_XIso η T.g i).symm)).mpr hB

/-- Ordinary completion, with scalars restricted back to the original ring. -/
private def ppw352_moduleCompletion (K : Ideal A) : ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A (AdicCompletion K M)
  map f := ModuleCat.ofHom ((AdicCompletion.map K f.hom).restrictScalars A)
  map_id M := by
    apply ModuleCat.hom_ext
    simp [AdicCompletion.map_id]
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact (congrArg (LinearMap.restrictScalars A) (AdicCompletion.map_comp K f.hom g.hom)).symm

private theorem ppw352_moduleCompletion_additive (K : Ideal A) :
    (ppw352_moduleCompletion K).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    exact (congrArg (LinearMap.restrictScalars A) (map_add (AdicCompletion.map K) f.hom g.hom))

private theorem ppw352_moduleCompletion_linear (K : Ideal A) :
    (ppw352_moduleCompletion K).Linear A where
  map_smul f a := by
    apply ModuleCat.hom_ext
    exact (congrArg (LinearMap.restrictScalars A) (map_smul (AdicCompletion.map K) a f.hom))

private def ppw352_moduleCompletionUnit (K : Ideal A) :
    𝟭 (ModuleCat.{u} A) ⟶ ppw352_moduleCompletion K where
  app M := ModuleCat.ofHom (AdicCompletion.of K M)
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    ext x
    exact (AdicCompletion.map_of K f.hom x).symm

end

section
universe u
variable {A : Type u} [CommRing A]

/-- The Cartier inclusion is a finite sum of scalar multiples of linear maps, since
the ideal is finite projective. -/
private theorem ppw352_cartierFactor (J : Ideal A) [Module.Invertible A J] :
    ∃ (n : ℕ) (r : Fin n → J) (g : Fin n → (J →ₗ[A] A)),
      J.subtype = ∑ i, (r i : A) • g i := by
  classical
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A J
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let r (i : Fin n) := f (Pi.single i 1)
  let t (i : Fin n) : J →ₗ[A] A := (LinearMap.proj i).comp g
  refine ⟨n, r, t, LinearMap.ext fun x => ?_⟩
  have hsum : (∑ i, (g x i) • Pi.single i (1 : A)) = g x := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  have hx : f (g x) = x := LinearMap.congr_fun hg x
  have hs := congrArg (fun y => (f y : A)) hsum
  simpa only [map_sum, map_smul, hx, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    smul_eq_mul, mul_comm, r, t, Submodule.subtype_apply] using hs.symm

/-- Paper: Complete Theorem II.3.6.2.2, pp. 194–195. The ordinary completion map at
(p,J) has the reflection property if completion is exact on the Cartier sequence
and the quotient has bounded p-power torsion. -/
private theorem ppw352_cartierHom (p : Nat.Primes) (J : Ideal A) [Module.Invertible A J]
    (c : ℕ) (hc : TorsionBound p c (A ⧸ J))
    (hbound : ∀ n : ℕ,
      ((Ideal.span {(p.val : A)} ⊔ J) ^ (n + (c + 1)) • (⊤ : Submodule A A)).comap J.subtype ≤
        (Ideal.span {(p.val : A)} ⊔ J) ^ n • (⊤ : Submodule A J)) :
    let K := Ideal.span {(p.val : A)} ⊔ J
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    ∀ E : DerivedCategory (ModuleCat.{u} A), _root_.IsDerivedComplete K E →
      Function.Bijective (fun f : S.obj (ModuleCat.of A (AdicCompletion K A)) ⟶ E =>
        S.map (ModuleCat.ofHom (AdicCompletion.of K A)) ≫ f) := by
  dsimp only
  let K := Ideal.span {(p.val : A)} ⊔ J
  let S := CochainComplex.singleFunctor (ModuleCat.{u} A) 0
  let U := ppw352_moduleCompletion K
  let : U.Additive := ppw352_moduleCompletion_additive K
  let : U.Linear A := ppw352_moduleCompletion_linear K
  let η := (Functor.leftUnitor S).inv ≫ Functor.whiskerRight (ppw352_moduleCompletionUnit K) S
  let C := ppw352_coneFunctor η
  let : C.Additive := ppw352_coneFunctor_additive η
  let : C.Linear A := ppw352_coneFunctor_linear η
  let T := ModuleCat.shortComplexOfCompEqZero J.subtype J.mkQ
    (LinearMap.exact_subtype_mkQ J).linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (LinearMap.exact_subtype_mkQ J) J.injective_subtype J.mkQ_surjective
  have hU : (T.map U).ShortExact := ModuleCat.shortComplex_shortExact (T.map U)
    (AdicCompletion.map_exact_of_comap_pow_smul_top_le (I := K)
      (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective hbound)
    (AdicCompletion.map_injective_of_comap_pow_smul_top_le (I := K) hbound)
    (AdicCompletion.map_surjective K J.mkQ_surjective)
  have hC : (T.map C).ShortExact := ppw352_coneFunctor_shortExact η T
    (hT.map_of_exact S) (hU.map_of_exact S)
  let V := DerivedCategory.triangleOfSES hC
  have hV : V ∈ distTriang _ := DerivedCategory.triangleOfSES_distinguished hC
  obtain ⟨n, r, g, hg⟩ := ppw352_cartierFactor J
  let a (i : Fin n) : V.obj₁ ⟶ V.obj₂ :=
    DerivedCategory.Q.map (C.map (ModuleCat.ofHom (g i)))
  have hμ : V.mor₁ = ∑ i, (r i : A) • a i := by
    change DerivedCategory.Q.map (C.map (ModuleCat.ofHom J.subtype)) = _
    have hg' : ModuleCat.ofHom J.subtype = ∑ i, (r i : A) • ModuleCat.ofHom (g i) := by
      apply ModuleCat.hom_ext
      simpa only [ModuleCat.hom_ofHom, ModuleCat.hom_sum, ModuleCat.hom_smul] using hg
    rw [hg', Functor.map_sum, Functor.map_sum]
    simp only [Functor.Linear.map_smul, a]
  have hQ (E : DerivedCategory (ModuleCat.{u} A)) (hE : _root_.IsDerivedComplete K E)
      (f : V.obj₃ ⟶ E) : f = 0 := by
    let Q := ModuleCat.of A (A ⧸ J)
    let W := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (η.app Q))
    have hW : W ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished _
    obtain ⟨hk, hq⟩ := ppw352_quotient_pdiv p J c hc
    have hp : (p.val : A) ∈ K := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
    exact ppw352_cone_homZero hW (fun E hE =>
      ppw352_pdiv_hom_bijective p.val (AdicCompletion.of K (A ⧸ J)) hk hq (hE _ hp)) E hE f
  have hA (E : DerivedCategory (ModuleCat.{u} A)) (hE : _root_.IsDerivedComplete K E)
      (f : V.obj₂ ⟶ E) : f = 0 := by
    exact ppw352_homZero_of_triangle (Module.Finite.iff_fg.mp inferInstance) hV r a hμ
      (fun x hx => hE x ((show J ≤ K from le_sup_right) hx)) (ppw352_orthogonal _ hQ E hE) f
  intro E hE
  let W := DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle (η.app (ModuleCat.of A A)))
  have hW : W ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished _
  exact ppw352_bijectiveTriangle hW (ppw352_orthogonal _ hA E hE)

end

end

universe u

variable {A : Type u} [CommRing A]
variable (G : PrimeDivisorData A) (p : Nat.Primes)

local instance instFactPrimePrismWaveExact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "B" => AdicCompletion H A
local notation "D" => Ideal.map (algebraMap A B) (G.J p)
local notation "Q" => A ⧸ G.J p
local notation "Qhat" => AdicCompletion (Ideal.span {(p.val : Q)}) Q

section

open scoped Pointwise TensorProduct

private theorem ppw352_compareAdic (K L : Ideal A) (hK : K.FG) (hL : L.FG)
    (h : K.radical = L.radical) : Nonempty (AdicCompletion K A ≃ₐ[A] AdicCompletion L A) := by
  let : TopologicalSpace A := K.adicTopology
  let : IsTopologicalRing A := K.nonarchimedean.toIsTopologicalRing
  let : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  let : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup (G := A)
  have h₀ : IsAdic K := rfl
  exact ⟨h₀.adicCompletionEquiv (h₀.of_radical_eq hK hL h) hK hL⟩

/-- The torsion bound controls the filtration induced on the Cartier ideal. -/
private theorem ppw352_filtrationShift (J : Ideal A) (c : ℕ)
    (hc : TorsionBound p c (A ⧸ J)) (n : ℕ) :
    let K := Ideal.span {(p.val : A)} ⊔ J
    (K ^ (n + (c + 1)) • (⊤ : Submodule A A)).comap J.subtype ≤
      K ^ n • (⊤ : Submodule A J) := by
  dsimp only
  let P := Ideal.span {(p.val : A)}
  let K := P ⊔ J
  have hpow (m : ℕ) : K ^ (m + 1) ≤ P ^ (m + 1) ⊔ K ^ m * J := by
    induction m with
    | zero => simp only [K, Nat.zero_add, pow_one, pow_zero, one_mul, le_rfl]
    | succ m ih =>
      calc
        K ^ (m + 2) = K ^ (m + 1) * P ⊔ K ^ (m + 1) * J := by
          rw [← Ideal.mul_sup, ← pow_succ]
        _ ≤ (P ^ (m + 1) ⊔ K ^ m * J) * P ⊔ K ^ (m + 1) * J := by
          exact sup_le_sup_right (Ideal.mul_mono_left ih) _
        _ ≤ P ^ (m + 2) ⊔ K ^ (m + 1) * J := by
          rw [Ideal.sup_mul, ← pow_succ, mul_right_comm (K ^ m) J P]
          have hKP : K ^ m * P ≤ K ^ (m + 1) := by
            rw [pow_succ]
            exact Ideal.mul_mono_right le_sup_left
          exact sup_le (sup_le le_sup_left ((Ideal.mul_mono_left hKP).trans le_sup_right))
            le_sup_right
  intro x hx
  change (x : A) ∈ K ^ (n + (c + 1)) • (⊤ : Submodule A A) at hx
  rw [smul_eq_mul, Ideal.mul_top, ← Nat.add_assoc] at hx
  have htarget : (K ^ n • (⊤ : Submodule A J)).map J.subtype = K ^ n * J := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rfl
  suffices hm : (x : A) ∈ K ^ n * J by
    rw [← htarget] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    exact J.injective_subtype hyx ▸ hy
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hpow (n + c) hx)
  have haJ : a ∈ J := (J.add_mem_iff_left (Ideal.mul_le_right hb)).mp (hab.symm ▸ x.property)
  change a ∈ Ideal.span {(p.val : A)} ^ (n + c + 1) at ha
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨z, rfl⟩ := ha
  let π := Ideal.Quotient.mk J
  have hkill := Ideal.Quotient.eq_zero_iff_mem.mpr haJ
  have hz : (p.val : A) ^ c * z ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz' : p.val ^ (n + c + 1) • π z = 0 := by
      simpa only [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, π] using hkill
    simpa only [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, π] using
      hc (π z) ⟨n + c + 1, Nat.succ_pos _, hz'⟩
  change (x : A) ∈ K ^ n * J
  rw [← hab]
  apply add_mem _ (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right n c)) hb)
  rw [show n + c + 1 = (n + 1) + c by omega, pow_add, mul_assoc]
  exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right n.le_succ
    (Ideal.pow_mem_pow (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)) _)) hz

open AdicCompletion in
/-- Exactness at `(p,J_p)` gives the reduction isomorphism with its prescribed values. -/
private theorem ppw352_quotientAtCartier (c : ℕ) (hc : TorsionBound p c Q) :
    let J := G.J p
    let K := Ideal.span {(p.val : A)} ⊔ J
    let D' := J.map (algebraMap A (AdicCompletion K A))
    ∃ e : AdicCompletion K A ⧸ D' ≃+* Qhat, ∀ a : A,
      e (Ideal.Quotient.mk D' (algebraMap A (AdicCompletion K A) a)) = algebraMap Q Qhat
        (Ideal.Quotient.mk J a) := by
  let J := G.J p
  let K := Ideal.span {(p.val : A)} ⊔ J
  let P := Ideal.span {(p.val : Q)}
  let D' := J.map (algebraMap A (AdicCompletion K A))
  let f := Algebra.ofId A Q
  let F := mapₐ f (I := K) (I' := K.map f) Ideal.le_comap_map
  have he : Function.Exact (map K J.subtype) (map K J.mkQ) :=
    map_exact_of_comap_pow_smul_top_le (I := K) (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective
      (ppw352_filtrationShift p J c hc)
  have hF : RingHom.ker F.toRingHom = D' := by
    have : Module.Finite A J := Module.Finite.iff_fg.mpr (G.fg_J p)
    have hmem (y : AdicCompletion K J) : map K J.subtype y ∈ D' := by
      obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite K J y
      induction t using TensorProduct.inductionOn with
      | tmul b j =>
        rw [ofTensorProduct_tmul, map_smul, map_of]
        exact D'.mul_mem_left b (Ideal.mem_map_of_mem (algebraMap A (AdicCompletion K A)) j.property)
      | add s t hs ht => simpa only [map_add] using D'.add_mem hs ht
    apply le_antisymm
    · intro x hx
      change F x = 0 at hx
      have hx' : mapAlgebraMapLinearEquiv K Q Q (map K (Algebra.linearMap A Q) x) = 0 :=
        (mapAlgebraMapLinearEquiv_map_algebraLinearMap K (S := Q) x).trans hx
      obtain ⟨y, hy⟩ := (he x).mp ((map_eq_zero_iff _
        (mapAlgebraMapLinearEquiv K Q Q).injective).mp hx')
      exact hy ▸ hmem y
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change F (algebraMap A (AdicCompletion K A) a) = 0
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A Q (AdicCompletion (K.map f) Q)]
      rw [show algebraMap A Q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, _root_.map_zero]
  have hmap : K.map f = P := by
    change K.map (Ideal.Quotient.mk J) = P
    simp only [K, P, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_quotient_self, sup_bot_eq]
    rfl
  let e := (Ideal.quotientEquivAlgOfEq A hF.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.mapₐ_ofId_quotient_surjective K J))
  let d : AdicCompletion (K.map f) Q ≃ₐ[A] Qhat :=
    congrₐ (AlgEquiv.refl : Q ≃ₐ[A] Q) (by
      change (K.map f).map (RingHom.id Q) = P
      rwa [Ideal.map_id])
  exact ⟨(e.trans d).toRingEquiv, fun a => (e.trans d).commutes a⟩

open AdicCompletion in
private theorem ppw352_cartierAfterCompletion (K J : Ideal A) [Module.Invertible A J]
    (hj : Function.Injective (map K J.subtype)) :
    Module.Invertible (AdicCompletion K A) (J.map (algebraMap A (AdicCompletion K A))) := by
  let R := AdicCompletion K A
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A J
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hsplit : (f.baseChange R).comp (g.baseChange R) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  have hi : Function.Injective (ofTensorProduct K J) := by
    intro x y hxy
    have h := congrArg (map K g) hxy
    change (map K g ∘ₗ ofTensorProduct K J) x = (map K g ∘ₗ ofTensorProduct K J) y at h
    rw [ofTensorProduct_naturality] at h
    have hg' := (ofTensorProduct_bijective_of_pi_of_fintype K (Fin n)).injective h
    have he := congrArg (f.baseChange R) hg'
    change ((f.baseChange R).comp (g.baseChange R)) x =
      ((f.baseChange R).comp (g.baseChange R)) y at he
    simpa only [hsplit, LinearMap.id_apply] using he
  let l := (Algebra.idealMap R J).liftBaseChange R
  have hl : ((J.map (algebraMap A R)).subtype.restrictScalars A).comp
      (l.restrictScalars A) = (map K J.subtype ∘ₗ ofTensorProduct K J).restrictScalars A := by
    apply TensorProduct.ext'
    intro b j
    change ((l (b ⊗ₜ j) : J.map (algebraMap A R)) : R) = map K J.subtype (ofTensorProduct K J (b ⊗ₜ j))
    rw [LinearMap.liftBaseChange_tmul, ofTensorProduct_tmul, map_smul, map_of]
    rfl
  have hlinj : Function.Injective l := by
    intro x y hxy
    apply hj.comp hi
    change ((map K J.subtype ∘ₗ ofTensorProduct K J).restrictScalars A) x =
      ((map K J.subtype ∘ₗ ofTensorProduct K J).restrictScalars A) y
    rw [← hl]
    exact congrArg Subtype.val hxy
  exact Module.Invertible.congr (LinearEquiv.ofBijective l
    ⟨hlinj, Ideal.liftBaseChange_idealMap_surjective R J⟩)

end

section

/-- The comparison with ordinary completion for the ideal `(p,J_p)`. -/
private theorem ppw352_cartierDerivedCompletion (hb : ∃ c, TorsionBound p c Q) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let K := Ideal.span {(p.val : A)} ⊔ G.J p
    let hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
    let X := S.obj (ModuleCat.of A A)
    ∃ e : (completionFunctor K hK).obj X ≅ S.obj (ModuleCat.of A (AdicCompletion K A)),
      (completionUnit K hK).app X ≫ e.hom = S.map (ModuleCat.ofHom (AdicCompletion.of K A)) := by
  dsimp only
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let J := G.J p
  let K := Ideal.span {(p.val : A)} ⊔ J
  have hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  let X := S.obj (ModuleCat.of A A)
  let Y := S.obj (ModuleCat.of A (AdicCompletion K A))
  let η := (completionUnit K hK).app X
  let f := S.map (ModuleCat.ofHom (AdicCompletion.of K A))
  obtain ⟨c, hc⟩ := hb
  let : Module.Invertible A J := G.cartier p
  have hf := ppw352_cartierHom p J c hc (ppw352_filtrationShift p J c hc)
  have hY : _root_.IsDerivedComplete K Y :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective
      A K (AdicCompletion K A)).1 (AdicCompletion.isAdicComplete hK)
  have href := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators K hK).val
  rw [(completionGenerators K hK).property] at href
  have hX : _root_.IsDerivedComplete K ((completionFunctor K hK).obj X) := href.1 X
  obtain ⟨a, ha : η ≫ a = f⟩ := (href.2 X Y hY).surjective f
  obtain ⟨b, hb : f ≫ b = η⟩ := (hf _ hX).surjective η
  refine ⟨⟨a, b, (href.2 X _ hX).injective ?_, (hf Y hY).injective ?_⟩, ha⟩
  · change η ≫ (a ≫ b) = η ≫ 𝟙 _
    exact (Category.assoc η a b).symm.trans
      ((congrArg (fun k => k ≫ b) ha).trans (hb.trans (Category.comp_id η).symm))
  · change f ≫ (b ≫ a) = f ≫ 𝟙 _
    exact (Category.assoc f b a).symm.trans
      ((congrArg (fun k => k ≫ a) hb).trans (ha.trans (Category.comp_id f).symm))

end

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c1): derived `(p,I)`-completion of
`A` is the ordinary `(p,I)`-adic completion placed in degree zero, compatibly with the
completion unit. -/
theorem boundedPrime_discrete (hb : ∃ c, TorsionBound p c Q) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
    let X := S.obj (ModuleCat.of A A)
    ∃ e : (completionFunctor H hH).obj X ≅ S.obj (ModuleCat.of A B),
      (completionUnit H hH).app X ≫ e.hom = S.map (ModuleCat.ofHom (AdicCompletion.of H A)) := by
  dsimp only
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let X := S.obj (ModuleCat.of A A)
  let K := Ideal.span {(p.val : A)} ⊔ G.J p
  have hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  have hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  obtain ⟨e, he, _⟩ := G.completionFunctor_iso p
  obtain ⟨q, hq⟩ := ppw352_cartierDerivedCompletion G p hb
  obtain ⟨r⟩ := ppw352_compareAdic K H hK hH (G.radical_eq p).symm
  refine ⟨e.app X ≪≫ q ≪≫ S.mapIso r.toLinearEquiv.toModuleIso, ?_⟩
  have heX : (completionUnit H hH).app X ≫ e.hom.app X = (completionUnit K hK).app X :=
    NatTrans.congr_app he X
  have hr : ModuleCat.ofHom (AdicCompletion.of K A) ≫ r.toLinearEquiv.toModuleIso.hom =
      ModuleCat.ofHom (AdicCompletion.of H A) := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext r.commutes
  let t := r.toLinearEquiv.toModuleIso.hom
  change (completionUnit H hH).app X ≫ (e.hom.app X ≫ q.hom ≫ S.map t) = _
  calc
    _ = (((completionUnit H hH).app X ≫ e.hom.app X) ≫ q.hom) ≫ S.map t := by
      simp only [Category.assoc]
    _ = ((completionUnit K hK).app X ≫ q.hom) ≫ S.map t :=
      congrArg (fun k => (k ≫ q.hom) ≫ S.map t) heX
    _ = S.map (ModuleCat.ofHom (AdicCompletion.of K A)) ≫ S.map t :=
      congrArg (fun k => k ≫ S.map t) hq
    _ = _ := (S.map_comp _ _).symm.trans (congrArg S.map hr)

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c2): the canonical `p`-derivation of the
special λ-ring extends uniquely along the completion map. -/
theorem boundedPrime_uniqueDelta (_hb : ∃ c, TorsionBound p c Q) :
    ∃! d : DeltaRing p.val B, ∀ a : A,
      d.delta (algebraMap A B a) = algebraMap A B (canonicalDelta G.lambda p a) := by
  obtain ⟨d, hd⟩ := canonicalDelta_isDeltaRing G.lambda G.special p
  let := d
  have hp : (p.val : A) ∈ H := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  refine ⟨DeltaRing.adicCompletion hp, fun a => ?_, fun e he => ?_⟩
  · simp only [DeltaRing.delta_adicCompletion_algebraMap, hd]
  · exact DeltaRing.eq_adicCompletion
      ((Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg) hp e (by rwa [hd])

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c4): reduction of the completion unit
induces the ring isomorphism in (II.3.6.2.2). The equation specifies its composite with
`A → A/J_p → (A/J_p)^∧_p`. -/
theorem boundedPrime_quotient (hb : ∃ c, TorsionBound p c Q) :
    ∃! e : Qhat ≃+* B ⧸ D,
      e.toRingHom.comp ((algebraMap Q Qhat).comp (Ideal.Quotient.mk (G.J p))) =
        (Ideal.Quotient.mk D).comp (algebraMap A B) := by
  let K := Ideal.span {(p.val : A)} ⊔ G.J p
  let D' := (G.J p).map (algebraMap A (AdicCompletion K A))
  obtain ⟨c, hc⟩ := hb
  obtain ⟨g, hg⟩ := ppw352_quotientAtCartier G p c hc
  have hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  have hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  obtain ⟨r⟩ := ppw352_compareAdic K H hK hH (G.radical_eq p).symm
  have hr : D = D'.map r.toRingEquiv := by
    change D = D'.map r.toRingEquiv.toRingHom
    rw [Ideal.map_map]
    congr 1
    ext1 a
    exact (r.commutes a).symm
  let e := g.symm.trans (Ideal.quotientEquiv D' D r.toRingEquiv hr)
  have h (e' : Qhat ≃+* B ⧸ D)
      (he' : e'.toRingHom.comp ((algebraMap Q Qhat).comp (Ideal.Quotient.mk (G.J p))) =
      (Ideal.Quotient.mk D).comp (algebraMap A B)) (a : A) :
      e' (algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a)) =
        Ideal.Quotient.mk D (algebraMap A B a) := DFunLike.congr_fun he' a
  have he : e.toRingHom.comp ((algebraMap Q Qhat).comp (Ideal.Quotient.mk (G.J p))) =
      (Ideal.Quotient.mk D).comp (algebraMap A B) := by
    ext a
    change e (algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a)) =
      Ideal.Quotient.mk D (algebraMap A B a)
    rw [← hg a, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    exact congrArg (Ideal.Quotient.mk D) (r.commutes a)
  refine ⟨e, he, fun e' he' => ?_⟩
  let P := Ideal.span {(p.val : Q)}
  let f := e.symm.toRingHom.comp e'.toRingHom
  let := AdicCompletion.isAdicComplete (I := P) (M := Q)
    (Submodule.fg_span_singleton (p.val : Q))
  let P' := P.map (algebraMap Q Qhat)
  have hle (k : Qhat →+* Qhat) : P' ≤ P'.comap k := by
    change P.map (algebraMap Q Qhat) ≤ P'.comap k
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_le, Set.singleton_subset_iff]
    apply Ideal.mem_comap.mpr
    rw [map_natCast]
    simpa only [map_natCast] using
      Ideal.mem_map_of_mem (algebraMap Q Qhat) (Ideal.mem_span_singleton_self (p.val : Q))
  have hf : f = RingHom.id Qhat := by
    let : IsHausdorff P' Qhat := IsHausdorff.map_algebraMap_iff.mpr
      (show IsHausdorff P Qhat from inferInstance)
    apply AdicCompletion.ringHom_ext (J := P') (Submodule.fg_span_singleton (p.val : Q))
      (hle f) (hle (RingHom.id Qhat))
    apply RingHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change e.symm (e' (algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a))) =
      algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a)
    rw [h e' he' a, ← h e he a, e.symm_apply_apply]
  ext1 x
  exact e.symm.injective ((DFunLike.congr_fun hf x).trans (e.symm_apply_apply x).symm)

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c5): every exponent bounding the
`p`-power torsion of `A/J_p` also bounds the `p`-power torsion of `B_p/J_p B_p`. -/
theorem boundedPrime_torsionBound (c : ℕ) (hc : TorsionBound p c Q) :
    TorsionBound p c (B ⧸ D) := by
  obtain ⟨e, _, _⟩ := G.boundedPrime_quotient p ⟨c, hc⟩
  let P := Ideal.span {(p.val : ℤ)}
  have hP : P.map (algebraMap ℤ Q) = Ideal.span {(p.val : Q)} := by
    simp only [P, Ideal.map_span, Set.image_singleton, map_natCast]
  let g : AdicCompletion P Q ≃ₗ[ℤ] Qhat :=
    hP ▸ AdicCompletion.mapAlgebraMapLinearEquiv P Q Q
  let f := e.symm.toAddEquiv.trans g.symm.toAddEquiv
  intro x ⟨n, hn, hx⟩
  apply f.injective
  rw [map_nsmul, map_zero]
  apply torsionBound_pCompletion p Q c hc
  exact ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c3): the completion, with the extended
`p`-derivation and the ideal `J_p B_p`, is a bounded Bhatt–Scholze prism. -/
theorem boundedPrime_isPrism (hb : ∃ c, TorsionBound p c Q) :
    ∃ d : DeltaRing p.val B,
      (∀ a : A, d.delta (algebraMap A B a) = algebraMap A B (canonicalDelta G.lambda p a)) ∧
      (let := d
       ∃ P : Prism p.val B, P.ideal = D ∧ P.IsBounded) := by
  obtain ⟨d, hd, _⟩ := G.boundedPrime_uniqueDelta p hb
  refine ⟨d, hd, ?_⟩
  let := d
  let J := G.J p
  let K := Ideal.span {(p.val : A)} ⊔ J
  let f := algebraMap A B
  obtain ⟨c, hc⟩ := hb
  have hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  have hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  obtain ⟨r⟩ := ppw352_compareAdic K H hK hH (G.radical_eq p).symm
  let : Module.Invertible A J := G.cartier p
  have hcK := ppw352_cartierAfterCompletion K J
    (AdicCompletion.map_injective_of_comap_pow_smul_top_le (I := K)
      (ppw352_filtrationShift p J c hc))
  have hD : Module.Invertible B D := by
    apply (Ideal.invertible_map_iff B (I := J)).mpr
    intro b hb'
    apply r.symm.injective
    rw [map_zero]
    apply (Ideal.invertible_map_iff (AdicCompletion K A) (I := J)).mp hcK
    intro a ha
    apply r.injective
    rw [map_mul, r.apply_symm_apply, r.commutes, map_zero]
    exact hb' a ha
  have hmap : K.map f = Ideal.span {(p.val : B)} ⊔ D := by
    rw [show K = Ideal.span {(p.val : A)} ⊔ J from rfl, Ideal.map_sup, Ideal.map_span,
      Set.image_singleton, map_natCast]
  have hcomplete : TauCeti.IsDerivedComplete (Ideal.span {(p.val : B)} ⊔ D) B := by
    let : IsAdicComplete K (AdicCompletion K A) := AdicCompletion.isAdicComplete hK
    have hB : IsAdicComplete K B := IsAdicComplete.of_linearEquiv r.toLinearEquiv
    let : IsAdicComplete (Ideal.span {(p.val : B)} ⊔ D) B :=
      hmap ▸ (IsAdicComplete.map_algebraMap_iff K B).mpr hB
    exact TauCeti.IsDerivedComplete.of_isAdicComplete
  have hφ : (DeltaRing.frobenius p.val B).comp f =
      f.comp (G.special.adamsRingHom p.property.ne_zero) := by
    ext1 a
    simp only [RingHom.comp_apply, DeltaRing.frobenius_apply, f, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special p a, map_add, map_pow, map_mul, map_natCast]
    exact congrArg (fun z : B => f a ^ p.val + (p.val : B) * z) (hd a)
  have hp := Ideal.mem_map_of_mem f (G.prime_mem p)
  rw [Ideal.map_sup, Ideal.map_map, ← hφ, ← Ideal.map_map, map_natCast] at hp
  let P : Prism p.val B := ⟨D, hD, hcomplete, hp⟩
  refine ⟨P, rfl, P.isBounded_iff.mpr ⟨c, fun x ⟨n, hn⟩ => ?_⟩⟩
  have hz : p.val ^ (n + 1) • x = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow, pow_succ', mul_assoc, hn, mul_zero]
  simpa only [nsmul_eq_mul, Nat.cast_pow] using
    G.boundedPrime_torsionBound p c hc x ⟨n + 1, Nat.succ_pos _, hz⟩

/-- Paper: Complete Example II.3.6.3.1, p. 195. The crystalline example at two satisfies all
the prime-divisor hypotheses and has torsion bound one. Its Cartier quotient has nonzero
2-torsion, and the canonical 2-derivation is nonzero. -/
example :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ G : PrimeDivisorData ℤ, G.I = ⊥ ∧ G.J p = Ideal.span {(2 : ℤ)} ∧
      TorsionBound p 1 (ℤ ⧸ G.J p) ∧ ¬ TorsionBound p 0 (ℤ ⧸ G.J p) ∧
      canonicalDelta G.lambda p 2 = -1 := by
  dsimp only
  obtain ⟨G, _, hI, _, hδ, hJ⟩ := crystallineGlobalPrism_exists
  let G' : PrimeDivisorData ℤ :=
    ⟨G.lambda, G.special, G.I, G.J, G.locallyPrincipal, G.cartier, G.map_I_le, G.le_radical,
      G.prime_mem⟩
  obtain ⟨hJ₂, _, hb, hb₀⟩ := hJ ⟨2, Nat.prime_two⟩
  exact ⟨G', hI, hJ₂, hb, hb₀, hδ⟩

end Masullo.ADIV.PrimeDivisorData
