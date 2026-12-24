module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Tower_Imports

/-!
# Cohomology of inverse systems of sheaves

Use the long exact sequence of the product difference on injective towers.
Products here are products of abelian groups, so the calculation does not
require exact products of sheaves. The product and injective-tower arguments
are adapted from the private constructions in Masullo.GeneralBases.Sec6.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open CategoryTheory CategoryTheory.Limits Opposite

variable {A : Type 2} [Category.{1} A] [Abelian A]
  (G : A ⥤ AddCommGrpCat.{1}) [G.Additive] [PreservesFiniteLimits G]

/-- Sections of a tower, with all the restriction compatibilities imposed. -/
@[expose] def towerSections : (ℕᵒᵖ ⥤ A) ⥤ AddCommGrpCat.{1} :=
  Functor.obj (Functor.whiskeringRight ℕᵒᵖ A AddCommGrpCat.{1}) G ⋙ lim

instance towerSectionsAdditive : (towerSections G).Additive := by
  let : (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{1})).Additive :=
    Functor.additive_of_preserves_binary_products _
  unfold towerSections
  infer_instance

private instance whiskerLex :
    PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ A _).obj G) :=
  ⟨fun _ _ _ => by infer_instance⟩

instance towerSectionsLex : PreservesFiniteLimits (towerSections G) := by
  unfold towerSections
  infer_instance

section

private def towerTerms : (ℕᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ Discrete ℕ ⥤ AddCommGrpCat.{1} where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map f := Discrete.natTrans fun n ↦ f.app (op n.as)

private instance towerTermsAdditive : towerTerms.Additive where
  map_add := rfl

private def towerProduct : (ℕᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ AddCommGrpCat.{1} :=
  towerTerms ⋙ lim

private instance towerProductAdditive : towerProduct.Additive where
  map_add := by
    intro F G f g
    apply limit.hom_ext
    intro n
    dsimp only [towerProduct, Functor.comp_map]
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    simp only [lim_map, limMap_π, Preadditive.comp_add, Functor.map_add, NatTrans.app_add]

private def towerLimitToProduct :
    (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{1})) ⟶ towerProduct where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G f := Pi.hom_ext _ _ fun n ↦ by
    change (lim.map f ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ f.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.map_π, lim_map, limMap_π]

private def towerProductDifference : towerProduct ⟶ towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private theorem towerDifference_epi {T : ℕᵒᵖ ⥤ AddCommGrpCat.{1}}
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := Concrete.productEquiv M
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro y
  obtain ⟨x, hx⟩ := h (e y)
  refine ⟨e.symm x, e.injective ?_⟩
  funext n
  rw [Concrete.productEquiv_apply_apply, ← congrFun hx n]
  have hd := ConcreteCategory.congr_hom (T.towerDifference_π n) (e.symm x)
  change Pi.π M n (T.towerDifference (e.symm x)) =
    x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1))
  change Pi.π M n (T.towerDifference (e.symm x)) =
    Pi.π M n (e.symm x) - T.map (homOfLE (Nat.le_succ n)).op
      (Pi.π M (n+1) (e.symm x)) at hd
  have hπ (i : ℕ) : Pi.π M i (e.symm x) = x i := Concrete.productEquiv_symm_apply_π M x i
  rw [hπ n, hπ (n+1)] at hd
  exact hd

private theorem towerInjectiveTransition {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] (I : ℕᵒᵖ ⥤ A) [Injective I] (n : ℕ) :
    IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let f : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op
  let M := I.obj (op n)
  let E := fun a : ℕᵒᵖ ↦ (evaluationLeftAdjoint A a).obj M
  let i : E (op n) ⟶ E (op (n+1)) :=
    { app a := Sigma.map' (fun g : op n ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (a : ℕᵒᵖ) : Mono (i.app a) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : op n ⟶ a ↦ f ≫ g)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E (op n) ⟶ I :=
    { app a := Sigma.desc fun g ↦ I.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : op (n+1) ⟶ op (n+1) ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : op (n+1) ⟶ op n ↦ M) ⟶ M := r.app (op n)
  have h := Sigma.ι (fun _ : op n ⟶ op n ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) (op n)
  change Sigma.ι _ (𝟙 (op n)) ≫ Sigma.map' (fun g : op n ⟶ op n ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 (op n)) ≫ Sigma.desc (fun g : op n ⟶ op n ↦ I.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 (op (n+1))) ≫ Sigma.desc (fun g : op (n+1) ⟶ op (n+1) ↦
    Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (I.map_id _)

private theorem evaluationTower_preservesInjectives {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A] (n : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ A).obj n).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint A n).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : ℕᵒᵖ) : Mono (((evaluationLeftAdjoint A n).map f).app j) := by
      let D := Discrete (n ⟶ j)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := A)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight A n)

private def termsIso :
    ((Functor.whiskeringLeft (Discrete ℕ) ℕᵒᵖ AddCommGrpCat.{1}).obj
      (Discrete.functor fun n : ℕ => op n)) ≅ towerTerms :=
  NatIso.ofComponents (fun _ => Discrete.natIso fun _ => Iso.refl _)
    fun f => by ext n x; rfl

private instance productLex : PreservesFiniteLimits towerProduct :=
  preservesFiniteLimits_of_natIso (Functor.isoWhiskerRight termsIso lim)

private instance productRex : PreservesFiniteColimits towerProduct :=
  preservesFiniteColimits_of_natIso (Functor.isoWhiskerRight termsIso lim)

end

section

variable [EnoughInjectives A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  [EnoughInjectives (ℕᵒᵖ ⥤ A)]

local notation "WG" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ A _) G

private theorem zero_of_iso {B C : Type*} [Category* B] [Category* C] [HasZeroMorphisms C]
    {F H : B ⥤ C} (e : F ≅ H) {T : B} {f : T ⟶ T} (h : H.map f = 0) : F.map f = 0 := by
  rw [← cancel_mono (e.hom.app T), e.hom.naturality, h, comp_zero, zero_comp]

private theorem product_map_zero {T : ℕᵒᵖ ⥤ A} (v : T ⟶ T) (i : ℕ)
    (h : ∀ n : ℕ, (G.rightDerived i).map (v.app (op n)) = 0) :
    ((WG ⋙ towerProduct).rightDerived i).map v = 0 := by
  apply zero_of_iso (Functor.rightDerivedCompIso WG towerProduct i)
  have he : ((WG).rightDerived i).map v = 0 := by
    apply NatTrans.ext
    funext n
    let E := (evaluation ℕᵒᵖ A).obj n
    let E' := (evaluation ℕᵒᵖ AddCommGrpCat.{1}).obj n
    have := evaluationTower_preservesInjectives (A := A) n
    let e : WG ⋙ E' ≅ E ⋙ G := Iso.refl _
    let φ := (Functor.rightDerivedCompIso WG E' i).symm ≪≫
      Functor.rightDerivedIsoOfNatIso e i ≪≫
      Functor.rightDerivedCompNatIsoOfPreservesInjectiveObjects E G i
    exact zero_of_iso φ (f := v) (h n.unop)
  rw [Functor.comp_map, he, Functor.map_zero]

private def inc : towerSections G ⟶ WG ⋙ towerProduct :=
  Functor.whiskerLeft WG towerLimitToProduct

private def diff : WG ⋙ towerProduct ⟶ WG ⋙ towerProduct :=
  Functor.whiskerLeft WG towerProductDifference

private theorem inc_diff : inc G ≫ diff G = 0 :=
  NatTrans.ext (funext fun T => ((WG).obj T).lift_π_app_towerDifference (limit.cone _))

private theorem injective_exact (I : ℕᵒᵖ ⥤ A) (hi : Injective I) :
    (NatTrans.appShortComplex (inc G) (diff G) (inc_diff G) I).ShortExact := by
  let T := (WG).obj I
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit T)
  have hs (n : ℕ) : IsSplitEpi (T.map (homOfLE (Nat.le_succ n)).op) := by
    have := towerInjectiveTransition I n
    exact inferInstanceAs (IsSplitEpi (G.map (I.map (homOfLE (Nat.le_succ n)).op)))
  have := T.isSplitEpi_towerDifference (fun n => section_ _) (fun n => IsSplitEpi.id _)
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (inferInstanceAs (Epi T.towerDifference))

private theorem diff_epi (T : ℕᵒᵖ ⥤ A)
    (h : ∀ n : ℕ, Epi (G.map (T.map (homOfLE (Nat.le_succ n)).op))) :
    Epi ((NatTrans.rightDerived (diff G) 0).app T) := by
  let P := WG ⋙ towerProduct
  have hs : Epi ((diff G).app T) := by
    let M := (WG).obj T
    have hh (n : ℕ) := (AddCommGrpCat.epi_iff_surjective _).mp (h n)
    apply towerDifference_epi (T := M)
    intro y
    change ∀ n : ℕ, G.obj (T.obj (op n)) at y
    let x : ∀ n : ℕ, G.obj (T.obj (op n)) :=
      Nat.rec (motive := fun n => G.obj (T.obj (op n))) 0 fun n z => (hh n (z - y n)).choose
    refine ⟨x, funext fun n => ?_⟩
    change x n - G.map (T.map (homOfLE (Nat.le_succ n)).op) ((hh n (x n - y n)).choose) = y n
    rw [(hh n (x n - y n)).choose_spec, sub_sub_cancel]
  have he : Epi (P.toRightDerivedZero.app T ≫ (NatTrans.rightDerived (diff G) 0).app T) := by
    rw [Functor.toRightDerivedZero_naturality_app]
    infer_instance
  exact epi_of_epi (P.toRightDerivedZero.app T) _

/-- Milnor's sequence transfers annihilation to the derived inverse limit.
The first endomorphism kills degree i + 1 on each term, and the second
kills degree i. In degree zero surjectivity of restriction suffices. -/
theorem towerSections_annihilation (T : ℕᵒᵖ ⥤ A) (i : ℕ) (u v : T ⟶ T)
    (hu : ∀ n : ℕ, (G.rightDerived (i+1)).map (u.app (op n)) = 0)
    (hv : 0 < i → ∀ n : ℕ, (G.rightDerived i).map (v.app (op n)) = 0)
    (hs : ∀ n : ℕ, Epi (G.map (T.map (homOfLE (Nat.le_succ n)).op))) :
    ((towerSections G).rightDerived (i+1)).map (u ≫ v) = 0 := by
  obtain ⟨δ, _, hδ⟩ := longExact_rightDerived_of_shortExact_on_injectives
    (inc G) (diff G) (inc_diff G) (injective_exact G)
  let H := (towerSections G).rightDerived (i+1)
  let π := NatTrans.rightDerived (inc G) (i+1)
  have h₁ : H.map u ≫ π.app T = 0 := by
    rw [π.naturality, product_map_zero G u _ hu, comp_zero]
  have h₂ : (δ i).app T ≫ H.map v = 0 := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst i
      have := diff_epi G T hs
      have hz : (NatTrans.rightDerived (diff G) 0).app T ≫ (δ 0).app T = 0 := (hδ 0 T).zero 1
      rw [← cancel_epi ((NatTrans.rightDerived (diff G) 0).app T), ← Category.assoc,
        hz, zero_comp, comp_zero]
    · rw [← (δ i).naturality, product_map_zero G v _ (hv h), zero_comp]
  rw [Functor.map_comp]
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp ((hδ i T).exact 2) (H.map u x)
    (ConcreteCategory.congr_hom h₁ x)
  change H.map v (H.map u x) = 0
  rw [← hy]
  exact ConcreteCategory.congr_hom h₂ y

end

section Completeness

open TauCeti
open scoped Pointwise

private theorem middle_complete {M N P : AddCommGrpCat.{1}} (f : M ⟶ M) (g : M ⟶ N)
    (h : N ⟶ P) (k : P ⟶ P) (I : Ideal ℤ)
    (h₁ : Function.Exact f g) (h₂ : Function.Exact g h) (h₃ : Function.Exact h k)
    (hm : IsDerivedComplete I M) (hp : IsDerivedComplete I P) :
    IsDerivedComplete I N := by
  let a := f.hom.toIntLinearMap
  let b := g.hom.toIntLinearMap
  let c := h.hom.toIntLinearMap
  let d := k.hom.toIntLinearMap
  have e₁ : Function.Exact (a.compLeft ℕ) (b.compLeft ℕ) := Function.Exact.piMap fun _ => h₁
  have e₂ : Function.Exact (b.compLeft ℕ) (c.compLeft ℕ) := Function.Exact.piMap fun _ => h₂
  have e₃ : Function.Exact (c.compLeft ℕ) (d.compLeft ℕ) := Function.Exact.piMap fun _ => h₃
  apply isDerivedComplete_iff.mpr
  intro x hx
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (a.compLeft ℕ) (b.compLeft ℕ) (c.compLeft ℕ) (d.compLeft ℕ)
    (a.compLeft ℕ) (b.compLeft ℕ) (c.compLeft ℕ) (d.compLeft ℕ)
    (telescope M x) (telescope M x) (telescope N x) (telescope P x) (telescope P x)
    (compLeft_comp_telescope x a) (compLeft_comp_telescope x b)
    (compLeft_comp_telescope x c) (compLeft_comp_telescope x d) e₁ e₂ e₃ e₁ e₂ e₃
    (hm.bijective hx).2 (hm.bijective hx) (hp.bijective hx) (hp.bijective hx).1

private theorem torsion_complete (C : AddCommGrpCat.{1}) (p n : ℕ)
    (h : p ^ n • 𝟙 C = 0) : IsDerivedComplete (Ideal.span {(p : ℤ)}) C := by
  apply IsDerivedComplete.of_pow_smul_eq_bot (k := n)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  change (p : ℤ) ^ n • y = 0
  rw [← Nat.cast_pow, natCast_zsmul]
  have hh := congrArg AddCommGrpCat.Hom.hom h
  rw [AddCommGrpCat.hom_nsmul] at hh
  exact DFunLike.congr_fun hh y

private theorem product_complete (T : ℕᵒᵖ ⥤ AddCommGrpCat.{1}) (I : Ideal ℤ)
    (h : ∀ n : ℕ, IsDerivedComplete I (T.obj (op n))) :
    IsDerivedComplete I (towerProduct.obj T) := by
  let M := fun n : ℕ => T.obj (op n)
  let e : (∏ᶜ M : AddCommGrpCat.{1}) ≃+ (∀ n, M n) :=
    { toEquiv := Concrete.productEquiv M
      map_add' := fun x y => funext fun n => by
        change Concrete.productEquiv M (x+y) n =
          Concrete.productEquiv M x n + Concrete.productEquiv M y n
        simp only [Concrete.productEquiv_apply_apply, map_add] }
  exact (IsDerivedComplete.pi h).of_linearEquiv e.symm.toIntLinearEquiv

variable [EnoughInjectives A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  [EnoughInjectives (ℕᵒᵖ ⥤ A)]

local notation "WG" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ A _) G

private theorem derived_product_complete (T : ℕᵒᵖ ⥤ A) (p i : ℕ)
    (h : ∀ n : ℕ, p ^ n • 𝟙 (T.obj (op n)) = 0) :
    IsDerivedComplete (Ideal.span {(p : ℤ)}) (((WG ⋙ towerProduct).rightDerived i).obj T) := by
  let e := (Functor.rightDerivedCompIso WG towerProduct i).app T
  apply IsDerivedComplete.of_linearEquiv _ e.symm.addCommGroupIsoToAddEquiv.toIntLinearEquiv
  apply product_complete
  intro n
  let E := (evaluation ℕᵒᵖ A).obj (op n)
  let E' := (evaluation ℕᵒᵖ AddCommGrpCat.{1}).obj (op n)
  have := evaluationTower_preservesInjectives (A := A) (op n)
  let u : WG ⋙ E' ≅ E ⋙ G := Iso.refl _
  let φ := (Functor.rightDerivedCompIso WG E' i).symm ≪≫
    Functor.rightDerivedIsoOfNatIso u i ≪≫
    Functor.rightDerivedCompNatIsoOfPreservesInjectiveObjects E G i
  apply IsDerivedComplete.of_linearEquiv _
    (φ.app T).symm.addCommGroupIsoToAddEquiv.toIntLinearEquiv
  have := Stacks.DerivedLinear.rightDerived_additive G i
  apply torsion_complete _ p n
  change p ^ n • 𝟙 ((G.rightDerived i).obj (T.obj (op n))) = 0
  rw [← (G.rightDerived i).map_id, ← Functor.map_nsmul, h, Functor.map_zero]

/-- When term n is killed by p^n, the positive-degree cohomology of the
derived limit of sections is derived p-complete. -/
theorem towerSections_complete (T : ℕᵒᵖ ⥤ A) (p i : ℕ)
    (h : ∀ n : ℕ, p ^ n • 𝟙 (T.obj (op n)) = 0) :
    IsDerivedComplete (Ideal.span {(p : ℤ)}) (((towerSections G).rightDerived (i+1)).obj T) := by
  obtain ⟨δ, _, hδ⟩ := longExact_rightDerived_of_shortExact_on_injectives
    (inc G) (diff G) (inc_diff G) (injective_exact G)
  exact middle_complete ((NatTrans.rightDerived (diff G) i).app T) ((δ i).app T)
    ((NatTrans.rightDerived (inc G) (i+1)).app T) ((NatTrans.rightDerived (diff G) (i+1)).app T) _
    ((ShortComplex.ab_exact_iff_function_exact _).mp ((hδ i T).exact 1))
    ((ShortComplex.ab_exact_iff_function_exact _).mp ((hδ i T).exact 2))
    ((ShortComplex.ab_exact_iff_function_exact _).mp ((hδ i T).exact 3))
    (derived_product_complete G T p i h) (derived_product_complete G T p (i+1) h)

end Completeness

end Masullo.Foundations.PrismaticSite.AOmega
