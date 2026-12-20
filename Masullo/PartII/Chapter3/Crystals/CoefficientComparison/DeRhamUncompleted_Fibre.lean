module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Grid
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.RingTheory.TensorProduct.Quotient
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.EffectivityUncompleted
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Tower

/-!
# The derived fibre of a cartesian module on a completed chart

Identify the limit using a cofinal diagonal. The colon estimate on the diagonal
proves discreteness for the regular module. Finite projectivity transfers the
calculation to coefficients. The resulting tensor map is natural in all three
variables and uses the reduction map of the factorial PD comparison.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Adic
open AlgebraicGeometry CategoryTheory Limits Opposite Masullo.PartII.Chapter2 AdicComparison CompletionBridge
open Crystalline
open scoped AlgebraicGeometry TensorProduct ChangeOfRings Pointwise
attribute [local instance] HasDerivedCategory.standard
universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (choice : AllOrders.Choice)
local notation "Prec" => ℕ+ᵒᵈ
local notation "Diagonals" => Chart f × SimplexCategory

-- Use the cofinal path of CoefficientComparisonUncompleted before reduction.
section
variable {B : Type u} [CommRing B] [Algebra A B]
local notation "d(" n ")" => OrderDual.toDual (n : ℕ)

-- Compare a limiting cone with compatible residues by the first isomorphism
-- theorem at each stage. Record the effect on every representative.
private theorem ccu338_limit (T : Masullo.System B)
    (D : ℕᵒᵈ ⥤ CommAlgCat.{u} A) (c : Cone D) (hc : IsLimit c)
    (q : ∀ n : ℕ, B →ₐ[A] D.obj d(n))
    (hs : ∀ n, Function.Surjective (q n))
    (hk : ∀ n, T.level n = RingHom.ker (q n))
    (hw : ∀ {n m : ℕ} (g : d(n) ⟶ d(m)) (x : B), D.map g (q n x) = q m x) :
    letI := FactorialLimit.limitAlgebra T A
    ∃ e : c.pt ≃ₐ[A] T.limit, ∀ (n : ℕ) (y : c.pt) (x : B),
      c.π.app d(n) y = q n x → (e y).val n = Ideal.Quotient.mk _ x := by
  let := FactorialLimit.limitAlgebra T A
  let a (n : ℕ) : (B ⧸ T.level n) ≃ₐ[A] D.obj d(n) :=
    (Ideal.quotientEquivAlgOfEq A (hk n)).trans (Ideal.quotientKerAlgEquivOfSurjective (hs n))
  have w {n m : ℕ} (g : d(n) ⟶ d(m)) (z : B ⧸ T.level n) :
      D.map g (a n z) = a m (Ideal.Quotient.factor (T.anti (leOfHom g)) z) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hw g x
  let p (n : ℕ) := (a n).symm.toAlgHom.comp (c.π.app d(n)).hom
  have hp (n : ℕ) (x : c.pt) : a n (p n x) = c.π.app d(n) x := (a n).apply_symm_apply _
  let r : c.pt →ₐ[A] T.limit := {
    toFun := fun x => ⟨fun n => p n x, TauCeti.mem_ringTowerLimit.mpr fun n => by
      apply (a n).injective
      let g : d(n+1) ⟶ d(n) := homOfLE (Nat.le_succ n)
      exact (w g _).symm.trans ((congrArg (D.map g) (hp _ x)).trans
        ((ConcreteCategory.congr_hom (c.w g) x).trans (hp _ x).symm))⟩
    map_zero' := Subtype.ext (funext fun n => map_zero (p n))
    map_one' := Subtype.ext (funext fun n => map_one (p n))
    map_add' := fun x y => Subtype.ext (funext fun n => map_add (p n) x y)
    map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (p n) x y)
    commutes' := fun z => Subtype.ext (funext fun n => (p n).commutes z) }
  let l (n : ℕ) : T.limit →ₐ[A] D.obj d(n) :=
    (a n).toAlgHom.comp { (Pi.evalRingHom _ n).comp T.limit.subtype with commutes' := fun _ => rfl }
  let s : Cone D := {
    pt := CommAlgCat.of A T.limit
    π := { app := fun n => CommAlgCat.ofHom (l (OrderDual.ofDual n))
           naturality := fun {i j} g => by
             apply CommAlgCat.hom_ext
             apply AlgHom.ext
             intro x
             exact ((w g (x.val _)).trans (congrArg (a _) (T.compat x (leOfHom g)))).symm } }
  have hl (n : ℕ) (x : T.limit) : p n (hc.lift s x) = x.val n :=
    (a n).injective ((hp n _).trans (ConcreteCategory.congr_hom (hc.fac s d(n)) x))
  have hi : CommAlgCat.ofHom r ≫ hc.lift s = 𝟙 c.pt := by
    apply hc.hom_ext
    intro n
    rw [Category.assoc, hc.fac]
    exact CommAlgCat.hom_ext (AlgHom.ext (hp (OrderDual.ofDual n)))
  refine ⟨AlgEquiv.ofBijective r ⟨Function.LeftInverse.injective
    (g := fun x => hc.lift s x) (fun x => ConcreteCategory.congr_hom hi x),
    fun x => ⟨hc.lift s x, Subtype.ext (funext fun n => hl n x)⟩⟩, ?_⟩
  intro n y x h
  exact (a n).injective ((hp n y).trans h)

end

section
variable {B : Type u} [CommRing B] [Algebra A B]

private theorem ccu338_pairKer (J : Ideal B) (I : Ideal A) :
    J ⊔ I.map (algebraMap A B) =
      RingHom.ker ((Ideal.Quotient.mkₐ A (I.map (algebraMap A (B ⧸ J)))).comp
        (Ideal.Quotient.mkₐ A J)) := by
  let q := Ideal.Quotient.mk J
  have h : algebraMap A (B ⧸ J) = q.comp (algebraMap A B) := by rfl
  change _ = RingHom.ker ((Ideal.Quotient.mk _).comp q)
  rw [← RingHom.comap_ker, Ideal.mk_ker, h, ← Ideal.map_map,
    Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
  rw [Ideal.mk_ker, sup_comm]

-- For fixed k, take the cofinal path (n+1,k+n) through the two precisions.
private def ccu338_diag (T : Masullo.System B) (I : Ideal A) (k : ℕ+) : Masullo.System B where
  level n := T.level n ⊔ (I ^ (k.val + n)).map (algebraMap A B)
  anti := fun _ _ h => sup_le_sup (T.anti h)
    (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_left h _)))

-- A colon estimate for T survives the addition of the coefficient powers.
-- Subtract the I^(k+n) part before dividing by the generator of I^k.
private theorem ccu338_diagHyp (T : Masullo.System B) (I : Ideal A) (k : ℕ+)
    (h : FactorialLimit.ReductionHypotheses T (I ^ k.val)) :
    FactorialLimit.ReductionHypotheses (ccu338_diag T I k) (I ^ k.val) := by
  rcases h with h | ⟨x,hx,hI,hc⟩
  · exact Or.inl h
  refine Or.inr ⟨x,hx,hI,fun n => ?_⟩
  obtain ⟨m,hm,hdiv⟩ := hc n
  refine ⟨k.val + m, by omega, fun y hy => ?_⟩
  obtain ⟨z,hz,t,ht,he⟩ := Submodule.mem_sup.mp hy
  have ht' : t ∈ Ideal.span {algebraMap A B x} *
      (I ^ (k.val + n)).map (algebraMap A B) := by
    have H : t ∈ (I ^ (k.val + (k.val + n))).map (algebraMap A B) :=
      Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_left (Nat.add_le_add_left hm _) _)) ht
    rwa [pow_add I k.val, hI, Ideal.map_mul, Ideal.map_span, Set.image_singleton] at H
  obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp ht'
  apply Submodule.mem_sup.mpr
  refine ⟨y - v, hdiv _ ?_, v, hv, sub_add_cancel _ _⟩
  rw [mul_sub, ← he, add_sub_cancel_right]
  exact T.anti (by omega : m ≤ k.val + m) hz

end

section
local notation "r(" n ")" => OrderDual.toDual (Nat.succPNat n)
private def ccu338_m (k : ℕ+) (n : ℕ) : ℕ+ := ⟨k.val + n, Nat.add_pos_left k.pos n⟩
local notation "m(" k "," n ")" => OrderDual.toDual (ccu338_m k n)

private def ccu338_path (k : ℕ+) : ℕᵒᵈ ⥤ Prec × Prec where
  obj n := (r(OrderDual.ofDual n), m(k,OrderDual.ofDual n))
  map g := (homOfLE (Nat.succ_le_succ (leOfHom g)), homOfLE (Nat.add_le_add_left (leOfHom g) k.val))

private theorem ccu338_initial (k : ℕ+) : (ccu338_path k).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · rintro ⟨a,b⟩
    let x := (OrderDual.ofDual a).val
    let y := (OrderDual.ofDual b).val
    exact ⟨OrderDual.toDual (x+y), ⟨(homOfLE (show x ≤ x+y+1 by omega),
      homOfLE (show y ≤ k.val + (x+y) by omega))⟩⟩
  · exact fun {_ c} _ _ => ⟨c, 𝟙 _, Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

variable [Smooth f] (i : Chart f × SimplexCategory)

local notation "B" => AllOrders.adams N
  (Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) choice
  (Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i)))
local notation "J(" n ")" => AllOrders.Normalized.factorialLevel N choice
  (Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) (Nat.succPNat n)
local notation "K(" n "," k ")" => coefficientIdeal (AllOrders.Prism.I G)
  (Functor.obj (levelFunctor f N choice) (i,r(n))) (OrderDual.toDual k)

private def ccu338_q (n : ℕ) (k : ℕ+) :
    B →ₐ[A] (finiteAlgebras f N choice).obj ((i,r(n)),OrderDual.toDual k) :=
  (Ideal.Quotient.mkₐ A ((G.I ^ k.val).map (algebraMap A (B ⧸ J(n))))).comp
    (Ideal.Quotient.mkₐ A J(n))

private theorem ccu338_ker (n : ℕ) (k : ℕ+) :
    letI := (chartScalars f i.1.U).toAlgebra
    ((chartPresentation f i).system N choice).level n ⊔
      (G.I ^ k.val).map (algebraMap A B) = RingHom.ker (ccu338_q f N choice i n k) := by
  let := (chartScalars f i.1.U).toAlgebra
  exact (congrArg (fun L : Ideal B => L ⊔ (G.I ^ k.val).map (algebraMap A B))
    ((chartPresentation f i).weighted_eq_factorialLevel N choice n.succPNat)).trans
    (ccu338_pairKer J(n) (G.I ^ k.val))

private theorem limit_path (k : ℕ+) :
    letI := (chartScalars f i.1.U).toAlgebra
    let T := (chartPresentation f i).system N choice
    letI := FactorialLimit.limitAlgebra (ccu338_diag T G.I k) A
    Nonempty (((completedAlgebras f N choice).obj i) ≃ₐ[A] (ccu338_diag T G.I k).limit) := by
  let := (chartScalars f i.1.U).toAlgebra
  let T := (chartPresentation f i).system N choice
  let D := (Functor.curry.obj ((CategoryTheory.prod.associativity Diagonals Prec Prec).inverse ⋙
    finiteAlgebras f N choice)).obj i
  have : (ccu338_path k).Initial := ccu338_initial k
  let hc := (Functor.Initial.isLimitWhiskerEquiv (ccu338_path k) (limit.cone D)).symm (limit.isLimit D)
  let q := fun n : ℕ => ccu338_q f N choice i n (OrderDual.ofDual m(k,n))
  have hs (n) : Function.Surjective (q n) := by
    intro v
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (I := K(n,ccu338_m k n)) v
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := J(n)) t
    exact ⟨x,ht⟩
  have hw {n l : ℕ} (g : OrderDual.toDual n ⟶ OrderDual.toDual l) (x : B) :
      (ccu338_path k ⋙ D).map g (q n x) = q l x := by
    exact congrArg (q l) (Subtype.ext
      (RingHom.congr_fun (N.renameLocalization_id (σ := i.1.Variables i.2.len)) x.val))
  obtain ⟨e,he⟩ := ccu338_limit (ccu338_diag T G.I k) (ccu338_path k ⋙ D) _ hc q hs
    (fun n => ccu338_ker f N choice i n (ccu338_m k n)) hw
  exact ⟨e⟩
end

-- Transfer the derived calculation on a regular module to its finite
-- projectives as in CompletedCrystalsUncompleted.
section
universe v w
private theorem ccu343_iso_app_of_sum_of_retractions {K : Type v} [Category.{w} K] [Preadditive K]
    {L : Type*} [Category L] [Preadditive L]
    {F₁ F₁' : K ⥤ L} [F₁.Additive] [F₁'.Additive] (τ : F₁ ⟶ F₁')
    {ι : Type*} [Fintype ι] {P : K} (D : ι → K)
    (p : ∀ l, P ⟶ D l) (i : ∀ l, D l ⟶ P)
    (h : ∑ l, p l ≫ i l = 𝟙 P) [∀ l, IsIso (τ.app (D l))] : IsIso (τ.app P) := by
  let g (l : ι) := F₁'.map (p l) ≫ inv (τ.app (D l)) ≫ F₁.map (i l)
  refine ⟨⟨∑ l, g l, ?_, ?_⟩⟩
  · calc
      τ.app P ≫ ∑ l, g l = ∑ l, F₁.map (p l ≫ i l) := by
        rw [Preadditive.comp_sum]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [g]
        rw [← Category.assoc, ← τ.naturality (p l), Category.assoc,
          IsIso.hom_inv_id_assoc, ← F₁.map_comp]
      _ = 𝟙 _ := by rw [← F₁.map_sum, h, F₁.map_id]
  · calc
      (∑ l, g l) ≫ τ.app P = ∑ l, F₁'.map (p l ≫ i l) := by
        rw [Preadditive.sum_comp]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [g]
        rw [Category.assoc, Category.assoc, τ.naturality (i l),
          IsIso.inv_hom_id_assoc, ← F₁'.map_comp]
      _ = 𝟙 _ := by rw [← F₁'.map_sum, h, F₁'.map_id]

private theorem ccu343_iso_app_projective_of_iso_regular
    {B₁ : Type u} [CommRing B₁] {L : Type*} [Category L] [Preadditive L]
    {F₁ F₁' : ModuleCat.{u} B₁ ⥤ L} [F₁.Additive] [F₁'.Additive] (τ : F₁ ⟶ F₁')
    (P : ModuleCat.{u} B₁) [Module.Finite B₁ P] [Module.Projective B₁ P]
    [IsIso (τ.app (ModuleCat.of B₁ B₁))] : IsIso (τ.app P) := by
  classical
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective B₁ P
  let U := ModuleCat.of B₁ (Fin n → B₁)
  let proj (j : Fin n) : U ⟶ ModuleCat.of B₁ B₁ := ModuleCat.ofHom (LinearMap.proj j)
  let incl (j : Fin n) : ModuleCat.of B₁ B₁ ⟶ U :=
    ModuleCat.ofHom (LinearMap.single B₁ (fun _ : Fin n => B₁) j)
  have hu : ∑ j, proj j ≫ incl j = 𝟙 U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id,
      LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply, proj, incl]
    exact LinearMap.sum_single_apply (fun _ : Fin n => B₁) x
  let _ : IsIso (τ.app U) := ccu343_iso_app_of_sum_of_retractions τ (fun _ => ModuleCat.of B₁ B₁) proj incl hu
  have hh : (∑ _ : Unit, ModuleCat.ofHom i ≫ ModuleCat.ofHom p) = 𝟙 P := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact ModuleCat.hom_ext hi
  exact ccu343_iso_app_of_sum_of_retractions τ (fun _ : Unit => U) (fun _ => ModuleCat.ofHom i)
    (fun _ => ModuleCat.ofHom p) hh

private def ccu343_restrict_regular_iso (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] :
    (ModuleCat.restrictScalars (algebraMap S T)).obj (ModuleCat.of T T) ≅ ModuleCat.of S T :=
  (AddEquiv.toLinearEquiv
    (M := ↑((ModuleCat.restrictScalars (algebraMap S T)).obj (ModuleCat.of T T))) (M₂ := T)
    (by rfl) (fun s x => (Algebra.smul_def s (show T from x)).symm)).toModuleIso

private theorem ccu343_extend_scalars_additive {S T : Type u} [CommRing S] [CommRing T] (p : S →+* T) :
    (ModuleCat.extendScalars.{u,u,u} p).Additive := by
  constructor
  intro U V f g
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  show (ModuleCat.extendScalars p).map (f + g) ((1 : T) ⊗ₜ[S,p] x) =
    (ModuleCat.extendScalars p).map f ((1 : T) ⊗ₜ[S,p] x) +
      (ModuleCat.extendScalars p).map g ((1 : T) ⊗ₜ[S,p] x)
  rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul,
    ModuleCat.ExtendScalars.map_tmul]
  let _ : Module S T := Module.compHom T p
  exact TensorProduct.tmul_add (1 : T) (f x) (g x)

open CochainComplex.DerivedExtensionScalars

private theorem ccu343_discrete {S : Type u} [CommRing S] (T : Masullo.System S)
    [Algebra A S] (I : Ideal A) (h : FactorialLimit.ReductionHypotheses T I)
    {L : Type u} [CommRing L] [Algebra A L]
    (e : letI := FactorialLimit.limitAlgebra T A
         L ≃ₐ[A] T.limit)
    (P : ModuleCat.{u} L) (hp : finiteProjective L P) :
    let q := Ideal.Quotient.mk I
    let V := (ModuleCat.restrictScalars (algebraMap A L)).obj P
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj V) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars q) (.up ℤ) 0).hom.app V)) := by
  let := FactorialLimit.limitAlgebra T A
  let q := Ideal.Quotient.mk I
  let W := totalDerivedExtensionScalars.{u,u,0} q
  let U := ModuleCat.restrictScalars.{u} (algebraMap A L)
  let C := CochainComplex.singleFunctor (ModuleCat.{u} A) 0
  let D := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let D' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ I)) 0
  let V := ModuleCat.extendScalars.{u,u,u} q
  let τ : D ⋙ W.functor ⟶ V ⋙ D' :=
    Functor.whiskerLeft C W.comparison ≫ Functor.whiskerRight
      (HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).hom DerivedCategory.Q
  let a : U.obj (ModuleCat.of L L) ≅ ModuleCat.of A T.limit :=
    ccu343_restrict_regular_iso A L ≪≫ e.toLinearEquiv.toModuleIso
  have ht : IsIso (τ.app (ModuleCat.of A T.limit)) :=
    IsIso.comp_isIso' (FactorialLimit.derived_discrete T I h)
      (DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).app
        (ModuleCat.of A T.limit))).isIso_hom
  have h₀ : IsIso (τ.app (U.obj (ModuleCat.of L L))) := IsIso.of_isIso_fac_right
    (τ.naturality a.hom).symm
  let := W.additive
  let := ccu343_extend_scalars_additive q
  let t := Functor.whiskerLeft U τ
  have : IsIso (t.app (ModuleCat.of L L)) := h₀
  obtain ⟨_,_⟩ := hp
  exact ccu343_iso_app_projective_of_iso_regular t P


private theorem ccu343_square_map {A₁ A₂ B₁ B₂ : Type u}
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    (i : A₁ →+* B₁) (q : A₁ →+* A₂) (p : B₁ →+* B₂) (j : A₂ →+* B₂)
    (h : p.comp i = j.comp q) :
    ∃ κ : ModuleCat.restrictScalars.{u} i ⋙ ModuleCat.extendScalars q ⟶
        ModuleCat.extendScalars p ⋙ ModuleCat.restrictScalars j,
      ∀ (M : ModuleCat.{u} B₁) (x : M),
        κ.app M ((1 : A₂) ⊗ₜ[A₁,q] (x : (ModuleCat.restrictScalars i).obj M)) =
          ((1 : B₂) ⊗ₜ[B₁,p] x : (ModuleCat.extendScalars p).obj M) := by
  let V := ModuleCat.restrictScalars.{u} i
  let W := ModuleCat.extendScalars.{u,u,u} p ⋙ ModuleCat.restrictScalars j
  let s : ModuleCat.restrictScalars.{u} p ⋙ V ≅
      ModuleCat.restrictScalars j ⋙ ModuleCat.restrictScalars q :=
    (ModuleCat.restrictScalarsComp i p).symm ≪≫ ModuleCat.restrictScalarsComp' q j _ h
  let adj := (ModuleCat.extendRestrictScalarsAdj q).whiskerRight (ModuleCat.{u} B₁)
  let η : V ⟶ W ⋙ ModuleCat.restrictScalars q :=
    Functor.whiskerRight (ModuleCat.extendRestrictScalarsAdj p).unit V ≫
      Functor.whiskerLeft (ModuleCat.extendScalars p) s.hom
  let κ := (adj.homEquiv V W).symm η
  refine ⟨κ, fun M x => ?_⟩
  have hh := (adj.homEquiv V W).apply_symm_apply η
  rw [Adjunction.homEquiv_unit] at hh
  have hm := NatTrans.congr_app hh M
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) x

private theorem ccu343_tensor {L D : Type u} [CommRing L] [CommRing D]
    (I : Ideal A) (i : A →+* L) (p : L →+* D) (j : (A ⧸ I) →+* D)
    (h : p.comp i = j.comp (Ideal.Quotient.mk I))
    (a : (L ⧸ I.map i) ≃+* D) (ha : ∀ y, a (Ideal.Quotient.mk _ y) = p y)
    (M : ModuleCat.{u} L) (hf : finiteProjective L M) :
    let q := Ideal.Quotient.mk I
    let V := ModuleCat.restrictScalars.{u} i
    let W := (ModuleCat.extendScalars p).obj M
    IsIso (((ModuleCat.extendRestrictScalarsAdj q).homEquiv (V.obj M)
      ((ModuleCat.restrictScalars j).obj W)).symm
      (V.map ((ModuleCat.extendRestrictScalarsAdj p).unit.app M) ≫
        ((ModuleCat.restrictScalarsComp i p).symm ≪≫
          ModuleCat.restrictScalarsComp' q j _ h).hom.app W)) := by
  let q := Ideal.Quotient.mk I
  let := i.toAlgebra
  let := j.toAlgebra
  let b : (L ⧸ I.map (algebraMap A L)) ≃ₐ[A ⧸ I] D :=
    AlgEquiv.ofCommutes a fun z => by
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (ha (i x)).trans (RingHom.congr_fun h x)
  let d := Algebra.TensorProduct.quotIdealMapEquivQuotTensor L I
  let e := d.symm.trans b
  obtain ⟨κ,hκ⟩ := ccu343_square_map i q p j h
  let U := ModuleCat.of L L
  let eP : (ModuleCat.extendScalars p).obj U ≅ ModuleCat.of D D :=
    let _ := p.toAlgebra
    (TensorProduct.AlgebraTensorModule.rid L D D).toModuleIso
  let eD := (ModuleCat.restrictScalars j).mapIso eP ≪≫ ccu343_restrict_regular_iso (A ⧸ I) D
  let eA := ccu343_restrict_regular_iso A L
  let k : (ModuleCat.extendScalars q).obj (ModuleCat.of A L) ≅ ModuleCat.of (A ⧸ I) D :=
    e.toLinearEquiv.toModuleIso
  have hk : κ.app U ≫ eD.hom = (ModuleCat.extendScalars q).map eA.hom ≫ k.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have he : e (1 ⊗ₜ[A] (x : L)) = p x :=
      (congrArg b (d.symm_apply_apply (Ideal.Quotient.mk _ x))).trans (ha x)
    exact (congrArg eD.hom (hκ U x)).trans ((mul_one (p x)).trans he.symm)
  have hU : IsIso (κ.app U) := IsIso.of_isIso_fac_right hk
  let := ccu343_extend_scalars_additive q
  let := ccu343_extend_scalars_additive p
  obtain ⟨_,_⟩ := hf
  have hm := ccu343_iso_app_projective_of_iso_regular κ M
  let V := ModuleCat.restrictScalars.{u} i
  let W := (ModuleCat.extendScalars p).obj M
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} q
  have eq : adj.homEquiv (V.obj M) ((ModuleCat.restrictScalars j).obj W) (κ.app M) =
      V.map ((ModuleCat.extendRestrictScalarsAdj p).unit.app M) ≫
        ((ModuleCat.restrictScalarsComp i p).symm ≪≫
          ModuleCat.restrictScalarsComp' q j _ h).hom.app W :=
    ModuleCat.hom_ext (LinearMap.ext (fun x => hκ M x))
  exact (congrArg IsIso ((adj.homEquiv _ _).symm_apply_eq.mpr eq.symm)).mpr hm

end
local notation "A₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "PD" => etaleCompletedPD f

/-- Transition maps on PD diagonals respect the quotient scalars. -/
public theorem scalar_map {i j : Pairs} (g : i ⟶ j) (a : A₀) :
    (etalePDMap_exists f g).choose (completedPDScalars f i a) = completedPDScalars f j a := by
  obtain ⟨b,hb,hc,_,he⟩ := (etalePDMap_exists f g).choose_spec
  rw [he]
  let E := diagonalPD (etaleKernel f j)
  have hi := RingHom.congr_fun (diagonalPD (etaleKernel f i)).algebraMap_comp a
  have hj := RingHom.congr_fun E.algebraMap_comp a
  exact (pdMap_of hb _).trans (congrArg (pdSystem E.object.dividedPowers).of
    ((congrArg b hi.symm).trans ((hc a).trans hj)))

/-- The action of the base on the PD diagonals. -/
@[expose] public def pdAction : Foundations.ChartSite.ScalarAction A₀
    ((PD) ⋙ forget₂ CommRingCat RingCat) where
  hom i := completedPDScalars f i.unop.unop
  map {_ _} g := RingHom.ext (scalar_map f g.unop.unop)

/-- The diagram underlying a PD stratification, with the action of the reduced base. -/
@[expose] public def pdDiagram : EtaleStratified N f ⥤ Pairs ⥤ ModuleCat.{u} A₀ :=
  ObjectProperty.ι (FiniteCartesian (PD)) ⋙ (pdAction f).presheaf ⋙
    (Functor.whiskeringLeft _ _ _).obj (opOpEquivalence (Pairs)).inverse


variable [Smooth f] (hc : G.IsICrystalline)

local notation "E" => completedAlgebras f N choice
local notation "s" => (OrderDual.toDual (1 : ℕ+))

/-- The ring map from each completed chart to the corresponding PD diagonal. -/
@[expose] public def pdMorphism : rings f N choice ⟶ PD :=
  Functor.whiskerLeft (atFirst f).op.op (reductions f N choice) ≫
    (firstPDComparison_exists f N choice hc).choose.hom

private theorem pd_scalars (i : Pairs) :
    ((pdMorphism f N choice hc).app (op (op i))).hom.comp (algebraMap A ((E).obj i)) =
      (completedPDScalars f i).comp (Ideal.Quotient.mk G.I) := by
  let := (chartScalars f i.1.U).toAlgebra
  apply RingHom.ext
  intro a
  apply Subtype.ext
  funext n
  let j : Index f × Prec := ((i, OrderDual.toDual n.succPNat), s)
  have h := (firstPDComparison_exists f N choice hc).choose_spec i n
    (algebraMap A ((E).obj i) a) (algebraMap A (AllOrders.adams N (i.1.Variables i.2.len) choice
      (i.1.kernel i.2.len)) a) ((completedProjection f N choice j).hom.commutes a)
  exact h.trans (congrArg (Ideal.Quotient.mk ((chartPresentation f i).pdLevels.level n))
    ((chartReduction f N choice i).hom_algebraMap N choice a))
open ChartDescent

local notation "C₀" => ObjectProperty.FullSubcategory (FiniteCartesian (rings f N choice))
local notation "ρ" => pdMorphism f N choice hc
local notation "q" => Ideal.Quotient.mk (AllOrders.Prism.I G)
local notation "ext₀" => ModuleCat.extendScalars q
local notation "at[" M "," i "]" => PresheafOfModules.obj (ObjectProperty.FullSubcategory.obj M)
  (op (op i))
local notation "red[" i "]" => CommRingCat.Hom.hom (NatTrans.app (ρ) (op (op i)))

/-- Scalar extension from the completed rings to the PD fibre in one step. -/
@[expose] public def toPD : C₀ ⥤ EtaleStratified N f :=
  changeSystem (𝟭 _) (pdMorphism f N choice hc)

/-- Taking the PD fibre is reduction to the first power followed by the
canonical ring isomorphism. -/
public def toPDIso : toPD f N choice hc ≅ reduce f N choice ⋙ firstStratification f N choice hc :=
  (change_comp _ (reductions f N choice) (atFirst f).op.op
    (firstPDComparison_exists f N choice hc).choose.hom (pdMorphism f N choice hc)
    (fun _ => rfl)).some

local notation "W" => toPD f N choice hc ⋙ pdDiagram f N

private def component (M : C₀) (i : Pairs) :
    (ext₀).obj (((values f N choice).obj M).obj i) ⟶ ((W).obj M).obj i :=
  let a := algebraMap A ((E).obj i)
  let U := ModuleCat.restrictScalars.{u} a
  let b := completedPDScalars f i
  let V := (ModuleCat.extendScalars (red[i])).obj (at[M,i])
  ((ModuleCat.extendRestrictScalarsAdj q).homEquiv _ _).symm
    (U.map ((ModuleCat.extendRestrictScalarsAdj (red[i])).unit.app (at[M,i])) ≫
        ((ModuleCat.restrictScalarsComp a (red[i])).symm ≪≫
          ModuleCat.restrictScalarsComp' q b _ (pd_scalars f N choice hc i)).hom.app V)

private theorem component_gen (M : C₀) (i : Pairs) (x : M.obj.obj (op (op i))) :
    component f N choice hc M i (gen q (M := ((values f N choice).obj M).obj i) x) =
      gen (red[i]) x := by
  let a := algebraMap A ((E).obj i)
  let U := ModuleCat.restrictScalars.{u} a
  let b := completedPDScalars f i
  let V := (ModuleCat.extendScalars (red[i])).obj (at[M,i])
  let t := U.map ((ModuleCat.extendRestrictScalarsAdj (red[i])).unit.app (at[M,i])) ≫
    ((ModuleCat.restrictScalarsComp a (red[i])).symm ≪≫
      ModuleCat.restrictScalarsComp' q b _ (pd_scalars f N choice hc i)).hom.app V
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (((ModuleCat.extendRestrictScalarsAdj q).homEquiv (U.obj (at[M,i]))
      ((ModuleCat.restrictScalars b).obj V)).apply_symm_apply t)) x

section
variable {S T : Type u} [CommRing S] [CommRing T] (r : S →+* T)
    {X Y : ModuleCat.{u} S} {Z L : ModuleCat.{u} T}

private theorem extend_square (a : X ⟶ Y) (b : Z ⟶ L)
    (t : (ModuleCat.extendScalars r).obj X ⟶ Z) (t' : (ModuleCat.extendScalars r).obj Y ⟶ L)
    (v : X → Z) (v' : Y → L) (h : ∀ x, t (gen r x) = v x)
    (h' : ∀ y, t' (gen r y) = v' y) (w : ∀ x : X, b (v x) = v' (a x)) :
    (ModuleCat.extendScalars r).map a ≫ t' = t ≫ b := by
  apply ext_gen r
  intro x
  exact (congrArg t' (map_gen r a x)).trans
    ((h' _).trans ((w x).symm.trans (congrArg b (h x).symm)))

end

section
variable {C : Type*} [Category* C] {L R : Cᵒᵖᵒᵖ ⥤ CommRingCat.{u}}
    (p : L ⟶ R) (a : Foundations.ChartSite.ScalarAction A (L ⋙ forget₂ _ RingCat))
    (b : Foundations.ChartSite.ScalarAction (A ⧸ G.I) (R ⋙ forget₂ _ RingCat))
local notation "Src" => ObjectProperty.FullSubcategory (FiniteCartesian L)
local notation "src" => ObjectProperty.ι (FiniteCartesian L) ⋙
    Foundations.ChartSite.ScalarAction.presheaf a ⋙
    Functor.obj (Functor.whiskeringLeft _ _ _) (Equivalence.inverse (opOpEquivalence C))
local notation "dst" => changeSystem (𝟭 _) p ⋙ ObjectProperty.ι (FiniteCartesian R) ⋙
    Foundations.ChartSite.ScalarAction.presheaf b ⋙
    Functor.obj (Functor.whiskeringLeft _ _ _) (Equivalence.inverse (opOpEquivalence C))
local notation "r[" i "]" => CommRingCat.Hom.hom (NatTrans.app p (op (op i)))

private def assemble
    (t : ∀ (M : Src) (i : C), (ext₀).obj (((src).obj M).obj i) ⟶ ((dst).obj M).obj i)
    (h : ∀ (M : Src) (i : C) (x : M.obj.obj (op (op i))),
      t M i (gen q (M := ((src).obj M).obj i) x) = gen (r[i]) x) :
    (src) ⋙ (Functor.whiskeringRight C _ _).obj (ext₀) ⟶ dst where
  app M := {
    app := t M
    naturality := fun {i j} g =>
      extend_square q (((src).obj M).map g) (((dst).obj M).map g)
        (t M i) (t M j)
        (fun x => gen (r[i]) (M := M.obj.obj (op (op i))) x)
        (fun x => gen (r[j]) (M := M.obj.obj (op (op j))) x)
        (h M i) (h M j) (fun x => changeSystem_gen (𝟭 _) p M g.op.op x) }
  naturality {M Z} u := by
    apply NatTrans.ext
    funext i
    exact extend_square q (((src).map u).app i) (((dst).map u).app i)
      (t M i) (t Z i)
      (fun x => gen (r[i]) (M := M.obj.obj (op (op i))) x)
      (fun x => gen (r[i]) (M := Z.obj.obj (op (op i))) x)
      (h M i) (h Z i) (fun x => map_gen (r[i]) (u.hom.app (op (op i))) x)
end

/-- The ordinary tensor comparison on completed chart modules, natural in
the chart, simplex and coefficient variables. -/
public def baseChange :
    values f N choice ⋙ (Functor.whiskeringRight (Pairs) _ _).obj (ext₀) ⟶ W :=
  assemble (G := G) (ρ) (ringAction f N choice) (pdAction f)
    (component f N choice hc) (component_gen f N choice hc)

private theorem component_iso (M : C₀) (i : Pairs) :
    IsIso (component f N choice hc M i) := by
  let a := algebraMap A ((E).obj i)
  let e := (firstPDComparison_exists f N choice hc).choose.app (op (op i))
  have he : G.I.map a = coefficientIdeal G.I ((E).obj i) s := by
    change G.I.map a = (G.I ^ 1).map a
    rw [pow_one]
  let r := (Ideal.quotEquivOfEq he).trans e.commRingCatIsoToRingEquiv
  exact ccu343_tensor G.I a (red[i]) (completedPDScalars f i)
    (pd_scalars f N choice hc i) r (fun _ => rfl) _ (M.property.1 (op (op i)))

private theorem discrete (M : C₀) (i : Pairs) :
    let Z := ((values f N choice).obj M).obj i
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj Z) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (ext₀) (.up ℤ) 0).hom.app Z)) := by
  let := (chartScalars f i.1.U).toAlgebra
  let T := (chartPresentation f i).system N choice
  have h : FactorialLimit.ReductionHypotheses (ccu338_diag T G.I 1) G.I := by
    have ht := ccu338_diagHyp T G.I 1
    rw [show G.I ^ (1 : ℕ+).val = G.I from pow_one _] at ht
    exact ht (chartReduction f N choice i).completedHypotheses
  obtain ⟨e⟩ := limit_path f N choice i 1
  exact ccu343_discrete _ G.I h e (at[M,i])
    (M.property.1 (op (op i)))


/-- Paper: Complete Corollary II.3.4.1.4, p. 184. On each completed chart the
ordinary comparison induces an isomorphism on derived special fibres. -/
public theorem fibre_iso (M : C₀) (i : Pairs) :
    let Z := ((values f N choice).obj M).obj i
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj Z) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (ext₀) (.up ℤ) 0).hom.app Z) ≫
        (DerivedCategory.singleFunctor _ 0).map (((baseChange f N choice hc).app M).app i)) := by
  have := component_iso f N choice hc M i
  exact (congrArg IsIso (Category.assoc _ _ _)).mp
    (IsIso.comp_isIso' (discrete f N choice M i)
      ((DerivedCategory.singleFunctor _ 0).map_isIso (component f N choice hc M i)))
end Masullo.ADIV.UncompletedCoefficientComparison.Adic
