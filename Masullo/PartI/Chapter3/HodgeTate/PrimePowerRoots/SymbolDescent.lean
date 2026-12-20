module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.IntegralSymbols
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SymbolDescent_Imports

/-! Complete Theorem I.3.1.4.1, p. 80. Descent from the generic point by
saturation, without requiring finite generation over the coefficient ring. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols

open TaylorNerve
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" n "]" => algebraMap S Habiro (cycl n)
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "B[" A "]" => common habiroData A
local notation "J[" A "," m "]" => HomologicalComplex.extendXIso (totalComplex habiroData A)
  upN (i := m) (i' := (Int.ofNat m)) rfl
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

local notation "W[" p "," A "]" => bockstein t[Subtype.val p] E[A]
  (habiro_nerve_regular A (Nat.Prime.one_lt (Subtype.property p))
    (isCyclOrQInt_cycl (Subtype.val p)))
local notation "F[" O "," A "," m "]" => HomologicalComplex.extendXIso (deRhamComplexOver O A)
  upN (i := m) (i' := (Int.ofNat m)) rfl

section Saturation

variable {O : Type} [CommRing O]

/-- Forms modulo the uniformizer. -/
@[expose] def multiples (π : O) (X : ModuleCat.{0} O) : Submodule O X :=
  LinearMap.range (π • (LinearMap.id : X →ₗ[O] X))

private theorem saturate (π : O) {X Y : ModuleCat.{0} O} (hY : IsSMulRegular Y π)
    (u : X →ₗ[O] Y) (v : Y →ₗ[O] (X ⧸ multiples π X))
    (hv : ∀ x, v (u x) = Submodule.Quotient.mk x)
    (h : ∀ y, ∃ n : ℕ, π ^ n • y ∈ LinearMap.range u) :
    Function.Surjective u := by
  intro y
  obtain ⟨n, hn⟩ := h y
  induction n with
  | zero => rwa [pow_zero, one_smul] at hn
  | succ n ih =>
    rw [pow_succ', mul_smul] at hn
    obtain ⟨x, hx⟩ := hn
    have h0 : (Submodule.Quotient.mk (p := multiples π X) x) = 0 := by
      rw [← hv, hx, map_smul]
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (multiples π X) (v (π ^ n • y))
      rw [← hz, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    change π • z = x at hz
    rw [← hz, map_smul] at hx
    exact ih ⟨z, hY hx⟩

private theorem descend_term (π : O) {X Y : ModuleCat.{0} O}
    {Z : Type} [AddCommGroup Z] [Module O Z]
    (hY : IsSMulRegular Y π) (f : X →ₗ[O] Z) (g : Y →ₗ[O] Z)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : ∀ y, ∃ n : ℕ, π ^ n • g y ∈ LinearMap.range f)
    (s : Set X) (he : ∀ {M : Type} [AddCommGroup M] [Module O M]
      (a b : X →ₗ[O] M), (∀ x ∈ s, a x = b x) → a = b)
    (v : Y →ₗ[O] (X ⧸ multiples π X))
    (hv : ∀ x ∈ s, ∃ y : Y, f x = g y ∧ v y = Submodule.Quotient.mk x) :
    ∃ e : X ≅ Y, ∀ x, g (e.hom x) = f x := by
  have h : (LinearMap.range g).mkQ.comp f = 0 := by
    apply he
    intro x hx
    obtain ⟨y, hy, _⟩ := hv x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, hy.symm⟩
  let r := f.codRestrict (LinearMap.range g) (fun x => (Submodule.Quotient.mk_eq_zero _).mp
    (LinearMap.congr_fun h x))
  let e := LinearEquiv.ofInjective g hg
  let u := e.symm.toLinearMap.comp r
  have hu (x : X) : g (u x) = f x := congrArg Subtype.val (e.apply_symm_apply (r x))
  have h₁ : Function.Injective u := fun x y hxy =>
    hf ((hu x).symm.trans ((congrArg g hxy).trans (hu y)))
  have h₂ : Function.Surjective u := by
    apply saturate π hY u v
    · have eq : v.comp u = (multiples π X).mkQ := by
        apply he
        intro x hx
        obtain ⟨y, hy, hy'⟩ := hv x hx
        exact (congrArg v (hg ((hu x).trans hy))).trans hy'
      exact fun x => LinearMap.congr_fun eq x
    intro y
    obtain ⟨n, x, hx⟩ := hs y
    exact ⟨n, x, hg ((hu x).trans (hx.trans (map_smul g _ y).symm))⟩
  exact ⟨(LinearEquiv.ofBijective u ⟨h₁, h₂⟩).toModuleIso, hu⟩

variable (K : Type) [CommRing K] [Algebra O K]

local notation "g" => algebraMap O K
local notation "L[" X "]" => Functor.obj (ModuleCat.extendScalars g) X

private def embed (X : ModuleCat.{0} O) : X →ₗ[O] ((ModuleCat.restrictScalars g).obj L[X] : ModuleCat.{0} O) :=
  ((ModuleCat.extendRestrictScalarsAdj g).unit.app X).hom

private theorem loc_embed (π : O) [IsLocalization.Away π K] (X : ModuleCat.{0} O) :
    IsLocalizedModule.Away π (embed K X) := by
  let e : K ≃ₗ[O] (ModuleCat.restrictScalars g).obj (ModuleCat.of K K) :=
    { AddEquiv.refl K with map_smul' := fun r s => Algebra.smul_def r s }
  let a := TensorProduct.congr e (LinearEquiv.refl O X)
  let a' : K ⊗[O] X ≃+ (ModuleCat.restrictScalars g).obj L[X] := a.toAddEquiv
  let b : K ⊗[O] X ≃ₗ[O] (ModuleCat.restrictScalars g).obj L[X] :=
    { a' with
      map_smul' := by
        intro r z
        change a' (r • z) = r • a' z
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [smul_add, map_add, map_add, hu, hv, smul_add]
        | tmul s x =>
          rw [TensorProduct.smul_tmul', Algebra.smul_def]
          rfl }
  have h : embed K X = b.toLinearMap.comp (TensorProduct.mk O K X 1) := by
    ext x
    rfl
  rw [h]
  exact IsLocalizedModule.of_linearEquiv (.powers π) (TensorProduct.mk O K X 1) b

private theorem embed_inj (π : O) [IsLocalization.Away π K] (X : ModuleCat.{0} O)
    (h : IsSMulRegular X π) : Function.Injective (embed K X) := by
  have := loc_embed K π X
  intro x y he
  obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq π he
  exact h.pow n hn

private theorem degree (π : O) [IsLocalization.Away π K] (X Y : ModuleCat.{0} O)
    (hX : IsSMulRegular X π) (hY : IsSMulRegular Y π)
    (θ : L[X] ≅ L[Y])
    (s : Set X) (he : ∀ {M : Type} [AddCommGroup M] [Module O M]
      (a b : X →ₗ[O] M), (∀ x ∈ s, a x = b x) → a = b)
    (v : Y →ₗ[O] (X ⧸ multiples π X))
    (hv : ∀ x ∈ s, ∃ y : Y, θ.hom ((1 : K) ⊗ₜ[O,g] x) = (1 : K) ⊗ₜ[O,g] y ∧
      v y = Submodule.Quotient.mk x) :
    ∃ e : X ≅ Y, ∀ x, (1 : K) ⊗ₜ[O,g] (e.hom x) = θ.hom ((1 : K) ⊗ₜ[O,g] x) := by
  let l := ((ModuleCat.restrictScalars g).mapIso θ).toLinearEquiv
  refine descend_term π hY (l.toLinearMap.comp (embed K X)) (embed K Y)
    (l.injective.comp (embed_inj K π X hX)) (embed_inj K π Y hY) ?_ s he v hv
  intro y
  have := loc_embed K π X
  obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj (embed K X) π (l.symm (embed K Y y))
  refine ⟨n, x, ?_⟩
  change l (embed K X x) = _
  rw [← hx, map_smul, LinearEquiv.apply_symm_apply]

end Saturation

section ScalarChange

variable {R O K : Type} [CommRing R] [CommRing O] [CommRing K]
variable (f : R →+* O) (g : O →+* K) (k : R →+* K)

/-- Successive scalar extensions of cochains, on generators. -/
theorem compose_scalars {ι : Type} (c : ComplexShape ι)
    (h : g.comp f = k) (X : HomologicalComplex (ModuleCat.{0} R) c) :
    let T := fun {A B : Type} [CommRing A] [CommRing B] (l : A →+* B) =>
      (ModuleCat.extendScalars.{0} l).mapHomologicalComplex c
    ∃ e : (T k).obj X ≅ (T g).obj ((T f).obj X),
      ∀ (i : ι) (x : X.X i), e.hom.f i ((1 : K) ⊗ₜ[R,k] x) =
        ((ModuleCat.extendRestrictScalarsAdj g).unit.app ((ModuleCat.extendScalars f).obj (X.X i)))
          ((1 : O) ⊗ₜ[R,f] x) := by
  subst k
  exact ⟨(NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) c).app X,
    fun i x => ModuleCat.extendScalarsComp_hom_app_one_tmul f g (X.X i) x⟩

private theorem scalar_forms (A : SmoothZ) :
    let T := (ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)
    ∃ e : deRhamComplexOver K A ≅ T.obj (deRhamComplexOver O A),
      ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj),
        e.hom.f m (form K A m a x) = (1 : K) ⊗ₜ[O,g] (form O A m a x) := by
  intro T
  obtain ⟨e, he⟩ := compose_scalars (algebraMap ℤ O) g (algebraMap ℤ K) (.up ℕ)
    (Subsingleton.elim ..) (deRham.obj A)
  let s := NaturalForms.baseChangeIso K A
  let t := NaturalForms.baseChangeIso O A
  refine ⟨s.symm ≪≫ e ≪≫ T.mapIso t, ?_⟩
  intro m a x
  have hk := ((eval _ _ m).mapIso s).toLinearEquiv.symm_apply_apply
    ((1 : K) ⊗ₜ[ℤ,algebraMap ℤ K] (a • exteriorPower.ιMulti A.obj m
      (fun i => KaehlerDifferential.D ℤ A.obj (x i))))
  let w := a • exteriorPower.ιMulti A.obj m (fun i => KaehlerDifferential.D ℤ A.obj (x i))
  have h₁ : s.inv.f m (form K A m a x) = (1 : K) ⊗ₜ[ℤ,algebraMap ℤ K] w :=
    (congrArg (s.inv.f m) (NaturalForms.baseChangeIso_hom_tmul K A m 1 a x).symm).trans hk
  have h₂ : t.hom.f m ((1 : O) ⊗ₜ[ℤ,algebraMap ℤ O] w) = form O A m a x :=
    NaturalForms.baseChangeIso_hom_tmul O A m 1 a x
  exact (congrArg ((ModuleCat.extendScalars g).map (t.hom.f m))
    ((congrArg (e.hom.f m) h₁).trans (he m w))).trans
      ((ModuleCat.ExtendScalars.map_tmul g _ _ _).trans
        (congrArg (fun z => (1 : K) ⊗ₜ[O,g] z) h₂))

private theorem extend_scalars {X : CochainComplex (ModuleCat.{0} K) ℕ}
    {Y : CochainComplex (ModuleCat.{0} O) ℕ}
    (e : X ≅ ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj Y) :
    ∃ l : X.extend upN ≅ G[g].obj (Y.extend upN),
      ∀ (m : ℕ) (x : X.X m), l.hom.f m ((X.extendXIso upN (i := m) (i' := m) rfl).inv x) =
        (ModuleCat.extendScalars g).map (Y.extendXIso upN (i := m) (i' := m) rfl).inv
          (e.hom.f m x) := by
  refine ⟨((upN).extendFunctor _).mapIso e ≪≫
    mapHomologicalComplexExtendIso (ModuleCat.extendScalars g) Y upN, ?_⟩
  intro m x
  change ((extendMap e.hom upN ≫ (mapHomologicalComplexExtendIso (ModuleCat.extendScalars g) Y upN).hom).f (m : ℤ)) ((X.extendXIso upN (i := m) (i' := m) rfl).inv x) = _
  rw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (ComplexShape.embeddingUpNat_f m),
    ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
  rfl

/-- Change coefficients on the extended complex of forms and its elementary symbols. -/
theorem scalar_forms_extended (A : SmoothZ) :
    ∃ e : (deRhamComplexOver K A).extend upN ≅ G[g].obj ((deRhamComplexOver O A).extend upN),
      ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj),
        e.hom.f m ((F[K,A,m]).inv (form K A m a x)) =
          (1 : K) ⊗ₜ[O,g] ((F[O,A,m]).inv (form O A m a x)) := by
  obtain ⟨e, he⟩ := scalar_forms g A
  obtain ⟨l, hl⟩ := extend_scalars g e
  refine ⟨l, fun m a x => (hl m _).trans ?_⟩
  rw [he]
  exact ModuleCat.ExtendScalars.map_tmul g _ _ _

end ScalarChange

section Integral

variable {O K : Type} [CommRing O] [CommRing K] (p : Nat.Primes) (f : Habiro →+* O)
  (A : SmoothZ)

local notation "X" => HomologicalComplex.extend (deRhamComplexOver O A) upN
local notation "Y" => (Functor.obj G[f] (W[p,A]))
local notation "Z[" m "]" => decalageCycles t[Subtype.val p] E[A] (Int.ofNat m)
local notation "R[" m "]" => bocksteinRel t[Subtype.val p] E[A] (Int.ofNat m)

/-- The special-fibre inputs needed for descent. There is no torsion in the
cohomology, and the reduction of the symbol classes admits a linear left inverse. -/
@[expose] def Residue (π : O) : Prop :=
  (∀ i, IsSMulRegular ((Y).X i) π) ∧
  ∀ m : ℕ, ∃ v : (Y).X m →ₗ[O] ((X).X m ⧸ multiples π ((X).X m)),
    ∀ (a : A.obj) (x : Fin m → A.obj), ∃ y : Z[m],
      (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x ∧
      v ((1 : O) ⊗ₜ[Habiro,f] (Submodule.Quotient.mk (p := R[m]) y)) =
        Submodule.Quotient.mk ((F[O,A,m]).inv (form O A m a x))

variable [Algebra O K]

local notation "ι" => algebraMap O K

private theorem generic_iso (k : Habiro →+* K) (hk : (algebraMap O K).comp f = k)
    (β : (deRhamComplexOver K A).extend upN ≅ G[k].obj (W[p,A]))
    (hβ : ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj) (y : Z[m]),
      (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x →
      β.hom.f m ((F[K,A,m]).inv (form K A m a x)) =
        (1 : K) ⊗ₜ[Habiro,k] (Submodule.Quotient.mk (p := R[m]) y)) :
    ∃ θ : G[ι].obj X ≅ G[ι].obj Y,
      ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj) (y : Z[m]),
        (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x →
        θ.hom.f m (embed K ((X).X m) ((F[O,A,m]).inv (form O A m a x))) =
          embed K ((Y).X m) ((1 : O) ⊗ₜ[Habiro,f] (Submodule.Quotient.mk (p := R[m]) y)) := by
  obtain ⟨e, he⟩ := scalar_forms_extended (algebraMap O K) A
  obtain ⟨l, hl⟩ := compose_scalars f (algebraMap O K) k (.up ℤ) hk (W[p,A])
  refine ⟨e.symm ≪≫ β ≪≫ l, ?_⟩
  intro m a x y hy
  have hh : e.inv.f m (embed K ((X).X m) ((F[O,A,m]).inv (form O A m a x))) =
      (F[K,A,m]).inv (form K A m a x) :=
    (congrArg (e.inv.f m) (he m a x).symm).trans
      (((eval _ _ (m : ℤ)).mapIso e).toLinearEquiv.symm_apply_apply _)
  exact (congrArg (l.hom.f m) ((congrArg (β.hom.f m) hh).trans (hβ m a x y hy))).trans
    (hl m _)

private theorem spanning (m : ℕ) {M : Type} [AddCommGroup M] [Module O M]
    (a b : (X).X m →ₗ[O] M) (h : ∀ c x, a ((F[O,A,m]).inv (form O A m c x)) =
      b ((F[O,A,m]).inv (form O A m c x))) : a = b := by
  have e := form_ext (A := A) (m := m) (a.comp (F[O,A,m]).inv.hom)
    (b.comp (F[O,A,m]).inv.hom) h
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (F[O,A,m]).toLinearEquiv.symm.surjective x
  exact LinearMap.congr_fun e z

private theorem term_iso (π : O) [IsLocalization.Away π K]
    (hX : ∀ m, IsSMulRegular ((deRhamComplexOver O A).X m) π)
    (h : Residue p f A π) (θ : G[ι].obj X ≅ G[ι].obj Y)
    (hθ : ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj) (y : Z[m]),
      (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x →
      θ.hom.f m (embed K ((X).X m) ((F[O,A,m]).inv (form O A m a x))) =
        embed K ((Y).X m) ((1 : O) ⊗ₜ[Habiro,f] (Submodule.Quotient.mk (p := R[m]) y)))
    (i : ℤ) :
    ∃ e : (X).X i ≅ (Y).X i, ∀ x, embed K ((Y).X i) (e.hom x) =
      θ.hom.f i (embed K ((X).X i) x) := by
  by_cases hi : ∃ m, (upN).f m = i
  · obtain ⟨m, rfl⟩ := hi
    obtain ⟨v, hv⟩ := h.2 m
    let s : Set ((X).X m) := {z | ∃ a x, z = (F[O,A,m]).inv (form O A m a x)}
    have hx : IsSMulRegular ((X).X m) π := by
      intro x y hxy
      apply (F[O,A,m]).toLinearEquiv.injective
      apply hX m
      exact (map_smul (F[O,A,m]).toLinearEquiv π x).symm.trans
        ((congrArg (F[O,A,m]).toLinearEquiv hxy).trans (map_smul (F[O,A,m]).toLinearEquiv π y))
    refine degree K π ((X).X m) ((Y).X m) hx (h.1 m) ((eval _ _ (m : ℤ)).mapIso θ)
      s (fun a b h' => spanning A m a b (fun c x => h' _ ⟨c, x, rfl⟩)) v ?_
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hv a x
    exact ⟨_, hθ m a x y hy, hy'⟩
  · have hz := ModuleCat.subsingleton_of_isZero ((deRhamComplexOver O A).isZero_extend_X
      upN i (not_exists.mp hi))
    exact degree K π ((X).X i) ((Y).X i) (fun _ _ _ => Subsingleton.elim ..) (h.1 i)
      ((eval _ _ i).mapIso θ) ∅ (fun a b _ => LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero]) 0 (fun _ hx => hx.elim)

private theorem assemble (π : O) [IsLocalization.Away π K]
    (hY : ∀ i, IsSMulRegular ((Y).X i) π) (θ : G[ι].obj X ≅ G[ι].obj Y)
    (e : ∀ i, (X).X i ≅ (Y).X i) (he : ∀ i x, embed K ((Y).X i) ((e i).hom x) =
      θ.hom.f i (embed K ((X).X i) x)) :
    ∃ l : X ≅ Y, ∀ i, l.hom.f i = (e i).hom := by
  refine ⟨Hom.isoOfComponents e ?_, fun i => rfl⟩
  intro i j _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply embed_inj K π _ (hY j)
  have hd {B C : ModuleCat.{0} O} (u : B ⟶ C) (z : B) :
      embed K C (u z) = (ModuleCat.extendScalars ι).map u (embed K B z) :=
    (ModuleCat.ExtendScalars.map_tmul ι u 1 z).symm
  change embed K _ ((Y).d i j ((e i).hom x)) = embed K _ ((e j).hom ((X).d i j x))
  rw [hd, he, he, hd]
  exact ConcreteCategory.congr_hom (θ.hom.comm i j) _

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. Compare over the fraction field,
descend each map by saturation using its residue classes and then check the
differentials by the injectivity of localization on the target. -/
theorem descend (π : O) [IsLocalization.Away π K]
    (hX : ∀ m, IsSMulRegular ((deRhamComplexOver O A).X m) π)
    (h : Residue p f A π)
    (k : Habiro →+* K) (hk : (algebraMap O K).comp f = k)
    (β : (deRhamComplexOver K A).extend upN ≅ G[k].obj (W[p,A]))
    (hβ : ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj) (y : Z[m]),
      (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x →
      β.hom.f m ((F[K,A,m]).inv (form K A m a x)) =
        (1 : K) ⊗ₜ[Habiro,k] (Submodule.Quotient.mk (p := R[m]) y)) :
    ∃ l : X ≅ Y, Represents p f A l := by
  obtain ⟨θ, hθ⟩ := generic_iso p f A k hk β hβ
  choose e he using term_iso p f A π hX h θ hθ
  obtain ⟨l, hl⟩ := assemble p f A π h.1 θ e he
  refine ⟨l, fun m a x => ?_⟩
  obtain ⟨_, hv⟩ := h.2 m
  obtain ⟨y, hy, _⟩ := hv a x
  refine ⟨y, hy, ?_⟩
  rw [hl]
  exact embed_inj K π _ (h.1 m) ((he m _).trans (hθ m a x y hy))

end Integral

end Masullo.ADII.Hab.PrimePower.Symbols
