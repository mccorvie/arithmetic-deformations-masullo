module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Lift
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Classes

/-!
# The completed base and the completion at `p` in each degree

Complete, §II.3.7.1, p. 200, and Proposition II.3.8.3.2, p. 210 (setup). Let `B` be the completed base
at `p`. The maps `Â[-q] ⟶ B[-q]` and `C_A(X) ⟶ K_p(X)`, read in the next universe, are completion maps
at `p`: multiplication by `p` is invertible on the cone, and the target is complete.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open DerivedCompletionReflection Masullo.ADIV.CompletedEtaleComparison
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.UncompletedSiteCompletion Masullo.ADIV.PrimewiseComparisonUncompleted
open TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  preservesBinaryBiproducts_of_preservesBiproducts

universe u

section Scalars

variable {A D : Type*} [CommRing A] [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear A D]
  [∀ n : ℤ, (shiftFunctor D n).Linear A] {a : A}

theorem scalarEquiv_arrow {X Y X' Y' : D} {s : X ⟶ Y} {s' : X' ⟶ Y'} (h : ScalarEquiv a s)
    (e : X ≅ X') (e' : Y ≅ Y') (w : s ≫ e'.hom = e.hom ≫ s') : ScalarEquiv a s' := by
  obtain ⟨W, v, d, hT, hi⟩ := h
  refine ⟨W, e'.inv ≫ v, d ≫ e.hom⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e.symm e'.symm (Iso.refl _) ?_ ?_ ?_), hi⟩
  · change s' ≫ e'.inv = e.inv ≫ s
    rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]
  · exact Category.comp_id _
  · change (d ≫ e.hom⟦(1 : ℤ)⟧') ≫ e.inv⟦(1 : ℤ)⟧' = 𝟙 _ ≫ d
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

theorem scalarEquiv_shift {X Y : D} {s : X ⟶ Y} (h : ScalarEquiv a s) (n : ℤ) :
    ScalarEquiv a (s⟦n⟧') := by
  obtain ⟨W, v, d, hT, hi⟩ := h
  have h₁ : ScalarEquiv a (n.negOnePow • s⟦n⟧') :=
    ⟨_, _, _, Triangle.shift_distinguished _ hT n, isIso_smul_shift (A := A) (N := W) n⟩
  refine scalarEquiv_arrow h₁ (Iso.refl _) ⟨n.negOnePow • 𝟙 _, n.negOnePow • 𝟙 _, ?_, ?_⟩ ?_
  · rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      Category.comp_id]
  · rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      Category.comp_id]
  · change (n.negOnePow • s⟦n⟧') ≫ (n.negOnePow • 𝟙 _) = 𝟙 _ ≫ s⟦n⟧'
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      Category.comp_id, Category.id_comp]

variable [HasProductsOfShape ℕ D]

theorem complete_iso {X Y : D} (e : X ≅ Y) (h : IsDerivedCompleteAt X a) :
    IsDerivedCompleteAt Y a := by
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  rw [← cancel_mono e.inv, h.eq_zero_of_isIso_smul (g ≫ e.inv), zero_comp]

theorem complete_shift {X : D} (h : IsDerivedCompleteAt X a) (n : ℤ) :
    IsDerivedCompleteAt (X⟦n⟧) a := by
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  have := isIso_smul_shift (A := A) (N := N) (f := a) (-n)
  have h₁ := h.eq_zero_of_isIso_smul (g⟦-n⟧' ≫ (shiftShiftNeg X n).hom)
  have h₂ : g⟦-n⟧' = 0 := by rwa [← cancel_mono (shiftShiftNeg X n).hom, zero_comp]
  exact (shiftFunctor D (-n)).map_injective (by rw [h₂, Functor.map_zero])

theorem complete_biprod [HasBinaryBiproducts D] {X Y : D} (h : IsDerivedCompleteAt X a)
    (h' : IsDerivedCompleteAt Y a) : IsDerivedCompleteAt (X ⊞ Y) a := by
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  ext
  · rw [h.eq_zero_of_isIso_smul (g ≫ biprod.fst), zero_comp]
  · rw [h'.eq_zero_of_isIso_smul (g ≫ biprod.snd), zero_comp]

end Scalars

section Single

/-- A map placed in degree `q` is the shift of the map in degree `0`. -/
theorem single_shift {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {X Y : C}
    (g : X ⟶ Y) (q : ℤ) :
    ∃ (e : ((DerivedCategory.singleFunctor C 0).obj X)⟦-q⟧ ≅ (DerivedCategory.singleFunctor C q).obj X)
      (e' : ((DerivedCategory.singleFunctor C 0).obj Y)⟦-q⟧ ≅ (DerivedCategory.singleFunctor C q).obj Y),
      ((DerivedCategory.singleFunctor C 0).map g)⟦-q⟧' ≫ e'.hom =
        e.hom ≫ (DerivedCategory.singleFunctor C q).map g :=
  let i := (DerivedCategory.singleFunctors C).shiftIso (-q) q 0 (neg_add_cancel q)
  ⟨i.app X, i.app Y, i.hom.naturality g⟩

end Single

section Raise

variable {S : Type u} [CommRing S]

theorem raise_smul (a : S) (X : DerivedCategory (ModuleCat.{u} S)) :
    (raise S).map (a • 𝟙 X) = a • 𝟙 _ := by
  have : (raise S).Linear S := inferInstanceAs
    ((ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategory.Linear S)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- A completion map in degree zero gives a completion map in each degree, in the next universe. -/
theorem single_raise {M M' : ModuleCat.{u} S} (g : M ⟶ M') {a : S}
    (h : ScalarEquiv a ((DerivedCategory.singleFunctor _ 0).map g)) (q : ℤ) :
    ScalarEquiv a ((DerivedCategory.singleFunctor _ q).map
      ((ModuleCat.uliftFunctor.{u + 1, u} S).map g)) := by
  have h₁ : ScalarEquiv a ((raise S).map ((DerivedCategory.singleFunctor _ 0).map g)) :=
    h.map (ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategory (raise_smul a)
  let i := (ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategorySingleFunctor 0
  have h₂ := scalarEquiv_arrow h₁ (i.app M) (i.app M') (i.hom.naturality g)
  obtain ⟨e, e', w⟩ := single_shift ((ModuleCat.uliftFunctor.{u + 1, u} S).map g) q
  exact scalarEquiv_arrow (scalarEquiv_shift h₂ (-q)) e e' w

theorem single_raise_complete {M M' : ModuleCat.{u} S} (g : M ⟶ M') {a : S}
    (h : ScalarEquiv a ((DerivedCategory.singleFunctor _ 0).map g))
    (hc : IsDerivedCompleteAt ((DerivedCategory.singleFunctor _ 0).obj M') a) (q : ℤ) :
    IsDerivedCompleteAt ((DerivedCategory.singleFunctor _ q).obj
      ((ModuleCat.uliftFunctor.{u + 1, u} S).obj M')) a := by
  obtain ⟨e, he⟩ : ∃ e : (DerivedCategory.singleFunctor _ 0).obj M' ≅
      (completionFunctor (Ideal.span {a}) (Submodule.fg_span_singleton _)).obj
        ((DerivedCategory.singleFunctor _ 0).obj M),
      (DerivedCategory.singleFunctor _ 0).map g ≫ e.hom = (completionUnit (Ideal.span {a}) _).app _ := by
    have hr := completion_reflection (Ideal.span {a}) (Submodule.fg_span_singleton _)
      ((DerivedCategory.singleFunctor _ 0).obj M)
    exact (existsUnique_iso_of_universal
      (fun E : DerivedCategory (ModuleCat.{u} S) => IsDerivedCompleteAt E a) hc
      ((complete_span_iff a _).mp hr.1) (fun E hE => h.bijective hE)
      (fun E hE => hr.2 E ((complete_span_iff a E).mpr hE))).exists
  have h₁ := (raised_completion_reflection rfl ((DerivedCategory.singleFunctor _ 0).map g) e he).1
  have h₂ := complete_iso (((ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategorySingleFunctor
    0).app M') h₁
  obtain ⟨-, e', -⟩ := single_shift ((ModuleCat.uliftFunctor.{u + 1, u} S).map g) q
  exact complete_iso e' (complete_shift h₂ (-q))

end Raise

section Base

variable {A : Type u} [CommRing A] (G : GlobalPrism A) (p : Nat.Primes)

/-- The completed base as a module over the original base, with the map from the base. -/
private def baseMap : ModuleCat.of A A ⟶ ModuleCat.of A (CompletedBase G p) :=
  ModuleCat.ofHom (Algebra.linearMap A (CompletedBase G p))

private theorem base_complete (hb : G.BoundedAtPrime p) :
    IsDerivedCompleteAt ((DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of A (CompletedBase G p))) (p.val : A) ∧
    ScalarEquiv (p.val : A) ((DerivedCategory.singleFunctor _ 0).map (baseMap G p)) := by
  obtain ⟨e, he⟩ := G.completion_ring_iso p
  obtain ⟨b, hb'⟩ := G.comparison_discrete p hb
  have hr := completion_reflection (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A))
  let c := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso
    (completedBaseEquiv G p).symm.toLinearEquiv.toModuleIso
  refine ⟨complete_iso ((e ≪≫ b) ≪≫ c) ((complete_span_iff _ _).mp hr.1), ?_⟩
  have h := (completionUnit_scalarEquiv (p.val : A) ((DerivedCategory.singleFunctor _ 0).obj
    (ModuleCat.of A A))).comp_iso ((e ≪≫ b) ≪≫ c)
  refine cast (congrArg (ScalarEquiv (p.val : A)) ?_) h
  have h₁ : (completionUnit (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)).app
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A)) ≫ (e ≪≫ b).hom = _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.hom) he).trans hb')
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.hom) h₁).trans ?_)
  refine ((DerivedCategory.singleFunctor _ 0).map_comp _ _).symm.trans
    (congrArg (DerivedCategory.singleFunctor _ 0).map ?_)
  exact ModuleCat.hom_ext (LinearMap.ext (completedBaseEquiv G p).symm.commutes)

/-- The identification of the restriction of the free module over the completed base. -/
private def baseRestrict : (ModuleCat.uliftFunctor.{u + 1, u} A).obj (ModuleCat.of A (CompletedBase G p)) ≅
    (ModuleCat.restrictScalars.{u + 1} (toCompletedBase G p)).obj (freeOne (CompletedBase G p)) :=
  LinearEquiv.toModuleIso
    (show ULift.{u + 1} (CompletedBase G p) ≃ₗ[A]
      (ModuleCat.restrictScalars.{u + 1} (toCompletedBase G p)).obj (freeOne (CompletedBase G p)) from
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => congrArg ULift.up (Algebra.smul_def a x.down) })

/-- Paper: Complete, §II.3.7.1, p. 200. The map `Â[-q] ⟶ B[-q]` is the completion at `p`. -/
theorem classAlong_completion (hb : G.BoundedAtPrime p) (q : ℤ) :
    ScalarEquiv (p.val : A) (classAlong (toCompletedBase G p) q) ∧
      IsDerivedCompleteAt ((ModuleCat.restrictScalars.{u + 1} (toCompletedBase G p)).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor _ q).obj (freeOne (CompletedBase G p)))) (p.val : A) := by
  obtain ⟨h₁, h₂⟩ := base_complete G p hb
  let i := (DerivedCategory.singleFunctor _ q).mapIso (baseRestrict G p) ≪≫
    ((ModuleCat.restrictScalars.{u + 1} (toCompletedBase G p)).mapDerivedCategorySingleFunctor
      q).symm.app (freeOne (CompletedBase G p))
  refine ⟨scalarEquiv_arrow (single_raise (baseMap G p) h₂ q) (Iso.refl _) i ?_,
    complete_iso i (single_raise_complete (baseMap G p) h₂ h₁ q)⟩
  have h : (ModuleCat.uliftFunctor.{u + 1, u} A).map (baseMap G p) ≫ (baseRestrict G p).hom =
      freeAlong (toCompletedBase G p) :=
    freeOne_ext (Eq.trans (ULift.ext (map_one (algebraMap A (CompletedBase G p)))) (freeAlong_gen
      (toCompletedBase G p)).symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ ((ModuleCat.restrictScalars.{u + 1}
    (toCompletedBase G p)).mapDerivedCategorySingleFunctor q).inv.app _) ?_
  exact ((DerivedCategory.singleFunctor _ q).map_comp _ _).symm.trans
    (congrArg (DerivedCategory.singleFunctor _ q).map h)

end Base

section Site

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "Â" => AdicCompletion G.I A

/-- Paper: Complete, §II.3.7.1, p. 200. The map from `C_A(X)` to the `B`-linear realization of its
completion `K_p(X)`. -/
@[expose] def toKpB : (raise Â).obj (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) ⟶
    (restrictBase J.prism p).obj (KpB f N k p J) :=
  (raise Â).map ((completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).app _) ≫
    (KpUnderlying f N k p J).hom

/-- Paper: Complete, §II.3.7.1, p. 200. The map from `C_A(X)` to the `B`-linear realization of
`K_p(X)` is the completion at `p`. -/
theorem toKpB_completion : ScalarEquiv (p.val : Â) (toKpB f N k p J) ∧
    IsDerivedCompleteAt ((restrictBase J.prism p).obj (KpB f N k p J)) (p.val : Â) := by
  have h := (completionUnit_scalarEquiv (p.val : Â)
    (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))).map
      (ModuleCat.uliftFunctor.{u + 1, u} Â).mapDerivedCategory (raise_smul (p.val : Â))
  have h' := (raised_completion_reflection (I := Ideal.span {(p.val : Â)})
    (hI := Submodule.fg_span_singleton _) rfl _ (Iso.refl _) (Category.comp_id
      ((completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).app
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))))).1
  exact ⟨h.comp_iso (KpUnderlying f N k p J), complete_iso (KpUnderlying f N k p J) h'⟩

end Site

end Masullo.ADIV.TateTwist
