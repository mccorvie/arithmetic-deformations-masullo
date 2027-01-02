module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Lift
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsScalars
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Scalars

/-!
# Extension of scalars to the completed base

Complete, §II.3.7.1, p. 200, and Proposition II.3.8.3.2, p. 210 (setup). Let `B` be the completion at `p`
of the noetherian base `A` of a normalized global prism. The map `A → B` is flat and is an
isomorphism modulo `p`. Hence, for every complex `X` of `A`-modules, the unit `X → B ⊗ᴸ_A X` is an
isomorphism up to objects on which `p` is invertible (`unit_scalarEquiv`). The complexes are read in the
next universe, where the `B`-linear object `KpB` lives.
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCompletionReflection Masullo.ADIV.CompletedEtaleComparison
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.StringCobar
open Masullo.ADIV.ProjectiveLineTate (scalarClass scalarClass_universal)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Scalars

variable {A D : Type*} [CommRing A] [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear A D]
  [∀ n : ℤ, (shiftFunctor D n).Linear A] [HasProductsOfShape ℕ D] {a : A}

/-- Derived completeness is invariant under isomorphisms. -/
theorem complete_iso {X Y : D} (e : X ≅ Y) (h : IsDerivedCompleteAt X a) :
    IsDerivedCompleteAt Y a := by
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  rw [← cancel_mono e.inv, h.eq_zero_of_isIso_smul (g ≫ e.inv), zero_comp]

/-- Derived completeness is invariant under shifts. -/
theorem complete_shift {X : D} (h : IsDerivedCompleteAt X a) (n : ℤ) :
    IsDerivedCompleteAt (X⟦n⟧) a := by
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  have := isIso_smul_shift (A := A) (N := N) (f := a) (-n)
  have h₁ := h.eq_zero_of_isIso_smul (g⟦-n⟧' ≫ (shiftShiftNeg X n).hom)
  have h₂ : g⟦-n⟧' = 0 := by rwa [← cancel_mono (shiftShiftNeg X n).hom, zero_comp]
  exact (shiftFunctor D (-n)).map_injective (by rw [h₂, Functor.map_zero])

/-- The middle object of a distinguished triangle is complete if the outer objects are. -/
theorem complete_middle {T : Triangle D} (hT : T ∈ distTriang D) (h₁ : IsDerivedCompleteAt T.obj₁ a)
    (h₃ : IsDerivedCompleteAt T.obj₃ a) : IsDerivedCompleteAt T.obj₂ a := by
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ T hT g (h₃.eq_zero_of_isIso_smul _)
  rw [ht, h₁.eq_zero_of_isIso_smul t, zero_comp]

/-- An object killed by the scalar is complete. -/
theorem complete_of_smul_zero {X : D} (h : a • 𝟙 X = 0) : IsDerivedCompleteAt X a := by
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  have h₁ : (a • 𝟙 N) ≫ g = 0 := by
    rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id g, ← Linear.comp_smul, h, comp_zero]
  rwa [← cancel_epi (a • 𝟙 N), comp_zero]

/-- A map between complete objects which is compared with a completion map through a completion map is
an isomorphism. -/
theorem isIso_of_completions {X Y Z : D} {s : X ⟶ Y} {t : X ⟶ Z} (hs : ScalarEquiv a s)
    (ht : ScalarEquiv a t) (hY : IsDerivedCompleteAt Y a) (hZ : IsDerivedCompleteAt Z a) (c : Y ⟶ Z)
    (h : s ≫ c = t) : IsIso c := by
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_universal (fun E : D => IsDerivedCompleteAt E a) hY hZ
    (fun E hE => hs.bijective hE) (fun E hE => ht.bijective hE)
  have : c = e.hom := (hs.bijective hZ).injective (h.trans he.symm)
  exact this ▸ e.isIso_hom

end Scalars

section Quotient

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private theorem single_smul_zero {M : ModuleCat.{u} R} {a : R} (h : ∀ x : M, a • x = 0) :
    a • 𝟙 ((DerivedCategory.singleFunctor _ 0).obj M) = 0 := by
  have h₀ : a • 𝟙 M = 0 := ModuleCat.hom_ext (LinearMap.ext h)
  have hl : Functor.Linear R (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0) := inferInstance
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, h₀, Functor.map_zero]

/-- If `R → S` is an isomorphism up to modules on which `a` is invertible, it is an isomorphism
modulo `a`. -/
theorem quotient_bijective {a : R} (h : ScalarEquiv a ((DerivedCategory.singleFunctor _ 0).map
    (ModuleCat.ofHom (Algebra.linearMap R S)))) :
    Function.Bijective (Ideal.quotientMap ((Ideal.span {a}).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
  let g : ModuleCat.of R R ⟶ ModuleCat.of R S := ModuleCat.ofHom (Algebra.linearMap R S)
  have key {M : Type u} [AddCommGroup M] [Module R M] (hM : ∀ x : M, a • x = 0) :
      Function.Bijective fun q : ModuleCat.of R S ⟶ ModuleCat.of R M => g ≫ q := by
    have h₁ := h.bijective (complete_of_smul_zero (single_smul_zero (M := ModuleCat.of R M) hM))
    have hF (X Y : ModuleCat.{u} R) : Function.Bijective (F.map : (X ⟶ Y) → _) :=
      (Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y
    refine (Function.Bijective.of_comp_iff' (hF _ _) _).mp ?_
    refine cast (congrArg Function.Bijective (funext fun q => ?_)) (h₁.comp (hF _ _))
    exact (F.map_comp g q).symm
  have hS (s : S) : s ∈ (Ideal.span {a}).map (algebraMap R S) ↔ ∃ t : S, a • t = s := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
    exact exists_congr fun t => by rw [Algebra.smul_def, mul_comm]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, hS] at hx
    obtain ⟨t, ht⟩ := hx
    have hM (x : R ⧸ Ideal.span {a}) : a • x = 0 := by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self a))
    obtain ⟨q, hq⟩ := (key hM).surjective (ModuleCat.ofHom (Ideal.span {a}).mkQ)
    have h₁ := ConcreteCategory.congr_hom hq r
    change q.hom (algebraMap R S r) = Ideal.Quotient.mk _ r at h₁
    rw [← h₁, ← ht, map_smul, hM]
  · let W : Submodule R S := LinearMap.range (Algebra.linearMap R S) ⊔
      LinearMap.range (a • (LinearMap.id : S →ₗ[R] S))
    have hM (x : S ⧸ W) : a • x = 0 := by
      obtain ⟨y, rfl⟩ := W.mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_sup_right ⟨y, rfl⟩)
    have h₀ : ModuleCat.ofHom W.mkQ = (0 : ModuleCat.of R S ⟶ ModuleCat.of R (S ⧸ W)) := by
      refine (key hM).injective (ModuleCat.hom_ext (LinearMap.ext fun r => ?_))
      exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_sup_left ⟨r, rfl⟩)
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs : s ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (ConcreteCategory.congr_hom h₀ s)
    obtain ⟨_, ⟨r, rfl⟩, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hs
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    refine (hS _).mpr ⟨-t, ?_⟩
    change a • -t = algebraMap R S r - (algebraMap R S r + a • t)
    rw [smul_neg]
    abel

end Quotient

section Raise

variable {S : Type u} [CommRing S]

/-- The universe lift is linear. -/
theorem raise_smul (a : S) (X : DerivedCategory (ModuleCat.{u} S)) :
    (ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategory.map (a • 𝟙 X) = a • 𝟙 _ := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

end Raise

section Unit

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). Let `R → S` be flat and an isomorphism
modulo `a`. For every complex `X` of `R`-modules, read in the next universe, the unit
`X → S ⊗ᴸ X` is an isomorphism up to objects on which `a` is invertible. -/
theorem unit_scalarEquiv {a : R} (hf : (algebraMap R S).Flat)
    (hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {a}).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) (X : DerivedCategory (ModuleCat.{u} R)) :
    ScalarEquiv a ((totalDerivedExtensionScalars.{u, u, u + 1} (algebraMap R S)).adjunction.unit.app
      ((raise R).obj X)) := by
  have h₀ := extensionUnit_scalarEquiv (S := S) a (RingHom.flat_algebraMap_iff.mp hf) hq X
  have h₁ := (h₀.map (ModuleCat.uliftFunctor.{u + 1, u} R).mapDerivedCategory (raise_smul a)).comp_iso
    ((restrictRaise (algebraMap R S)).app _)
  have h₂ := universalMap_raise (algebraMap R S) hf _
    (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, 0} (algebraMap R S)).adjunction X)
  obtain ⟨e, he⟩ := h₂.iso (UniversalMap.unit
    (totalDerivedExtensionScalars.{u, u, u + 1} (algebraMap R S)).adjunction ((raise R).obj X))
  exact he ▸ h₁.comp_iso ((ModuleCat.restrictScalars.{u + 1} (algebraMap R S)).mapDerivedCategory.mapIso e)

end Unit

section Base

variable {A : Type u} [CommRing A] (G : GlobalPrism A) (p : Nat.Primes)

/-- Paper: Complete, §II.3.7.1, p. 200. The completed base is the derived completion at `p` of the base,
in degree zero. -/
theorem base_completion (hb : G.BoundedAtPrime p) :
    IsDerivedCompleteAt ((DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of A (CompletedBase G p))) (p.val : A) ∧
    ScalarEquiv (p.val : A) ((DerivedCategory.singleFunctor _ 0).map
      (ModuleCat.ofHom (Algebra.linearMap A (CompletedBase G p)))) := by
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

/-- The completed base is flat over a noetherian base. -/
theorem base_flat (hA : IsNoetherianRing A) : (algebraMap A (CompletedBase G p)).Flat :=
  RingHom.flat_algebraMap_iff.mpr
    (Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The unit `X → B ⊗ᴸ_A X` for the completed
base `B` at `p` is an isomorphism up to objects on which `p` is invertible. -/
theorem base_unit_scalarEquiv (N : Normalization G) (X : DerivedCategory (ModuleCat.{u} A)) :
    ScalarEquiv (p.val : A) ((totalDerivedExtensionScalars.{u, u, u + 1}
      (toCompletedBase G p)).adjunction.unit.app ((raise A).obj X)) :=
  unit_scalarEquiv (S := CompletedBase G p) (base_flat G p N.noetherian)
    (quotient_bijective (base_completion G p (N.bounded p)).2) X

/-- The extension of scalars of the base ring to the completed base is complete at `p`. -/
theorem base_unit_complete (N : Normalization G) :
    IsDerivedCompleteAt ((restrictBase G p).obj ((totalDerivedExtensionScalars.{u, u, u + 1}
      (toCompletedBase G p)).functor.obj ((raise A).obj
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A))))) (p.val : A) := by
  obtain ⟨h₁, h₂⟩ := base_completion G p (N.bounded p)
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let g : ModuleCat.of A A ⟶ ModuleCat.of A (CompletedBase G p) :=
    ModuleCat.ofHom (Algebra.linearMap A (CompletedBase G p))
  have hr := completion_reflection (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)
    (F.obj (ModuleCat.of A A))
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_universal
    (fun E : DerivedCategory (ModuleCat.{u} A) => IsDerivedCompleteAt E (p.val : A)) h₁
    ((complete_span_iff (p.val : A) _).mp hr.1) (fun E hE => h₂.bijective hE)
    (fun E hE => hr.2 E ((complete_span_iff (p.val : A) E).mpr hE))
  have h₃ := (raised_completion_reflection rfl (F.map g) e he).1
  let φ := algebraMap A (CompletedBase G p)
  let Y := (DerivedCategory.singleFunctor (ModuleCat.{u} (CompletedBase G p)) 0).obj
    (ModuleCat.of (CompletedBase G p) (CompletedBase G p))
  let j : ModuleCat.of A (CompletedBase G p) ≅ (ModuleCat.restrictScalars.{u} φ).obj
      (ModuleCat.of (CompletedBase G p) (CompletedBase G p)) :=
    LinearEquiv.toModuleIso
      (show CompletedBase G p ≃ₗ[A] (ModuleCat.restrictScalars.{u} φ).obj
        (ModuleCat.of (CompletedBase G p) (CompletedBase G p)) from
        { toFun := id
          invFun := id
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun a x => Algebra.smul_def a x })
  have hφ : φ.Flat := base_flat G p N.noetherian
  have hx := universalMap_raise φ hφ _ (universalMap_single φ hφ _
    (universalMap_one (A := A) (CompletedBase G p)))
  obtain ⟨t, -⟩ := (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction
    ((raise A).obj (F.obj (ModuleCat.of A A)))).iso hx
  let i := (raise A).mapIso (F.mapIso j ≪≫
    ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor 0).symm.app _) ≪≫
      (restrictRaise φ).app Y
  exact complete_iso ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.mapIso t.symm)
    (complete_iso i h₃)

end Base

end Masullo.ADIV.LineConormal
