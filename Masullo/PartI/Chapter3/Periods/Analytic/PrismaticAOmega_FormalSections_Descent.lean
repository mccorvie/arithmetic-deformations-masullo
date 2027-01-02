module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Removal
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction

/-!
# Descent on a basis computes derived sections

Paper: BMS Proposition 9.14, pp. 77–80. A bounded below complex of presheaves of modules
whose restriction to a basis satisfies descent for covering sieves has the same values on
the basis as the derived sections of its sheafification.
The proof considers the lowest cohomology presheaf of the cone of the unit.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory Pretriangulated
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback
open PullbackClosure
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

section Quotient

variable {B : Type 1} [Category.{0} B] (A : Type 1) [CommRing A]

/-- The free presheaf of modules on a presheaf of sets. -/
@[expose] def freeOn : (Bᵒᵖ ⥤ Type) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A) :=
  (Functor.whiskeringRight Bᵒᵖ Type (ModuleCat.{1} A)).obj (uliftFunctor.{1} ⋙ ModuleCat.free.{1} A)

/-- The free presheaf on the object `b` modulo the free presheaf on the sieve `S`. Maps out
of its shifts measure the failure of descent along `S`. -/
@[expose] def sieveQuotient {b : B} (S : Sieve b) : Bᵒᵖ ⥤ ModuleCat.{1} A :=
  cokernel ((freeOn A).map S.functorInclusion)

/-- Descent for a complex of presheaves of modules along the sieves of a given class. All
maps from the shifts of `sieveQuotient A S` vanish. Equivalently the value of the complex on
`b` is the derived limit of its values over `S`. -/
@[expose] def HasSieveDescent (𝒮 : ∀ b : B, Set (Sieve b))
    (Y : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)) : Prop :=
  ∀ (b : B) (S : Sieve b), S ∈ 𝒮 b → ∀ (n : ℤ)
    (f : (singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).obj (sieveQuotient A S) ⟶ Y⟦n⟧), f = 0

/-- A section of the presheaf vanishes if it vanishes on a sieve of the class. -/
@[expose] def SeparatedFor (𝒮 : ∀ b : B, Set (Sieve b)) (F : Bᵒᵖ ⥤ ModuleCat.{1} A) : Prop :=
  ∀ (b : B) (S : Sieve b), S ∈ 𝒮 b → ∀ x : F.obj (op b),
    (∀ ⦃V⦄ (f : V ⟶ b), S f → F.map f.op x = 0) → x = 0

/-- The class of sieves consists of coverings and suffices to test separatedness. -/
structure Generates (K : GrothendieckTopology B) (𝒮 : ∀ b : B, Set (Sieve b)) : Prop where
  covering : ∀ b, ∀ S ∈ 𝒮 b, S ∈ K b
  separated : ∀ F : Bᵒᵖ ⥤ ModuleCat.{1} A, SeparatedFor A 𝒮 F → SeparatedFor A (fun b => {S | S ∈
      K b}) F

variable {A} {b : B} {S : Sieve b} {F : Bᵒᵖ ⥤ ModuleCat.{1} A}

/-- The class of the identity in the quotient by a sieve. -/
def sieveOne (S : Sieve b) : (sieveQuotient A S).obj (op b) :=
  (cokernel.π ((freeOn A).map S.functorInclusion)).app (op b)
    (ModuleCat.freeMk (R := A) (ULift.up (𝟙 b)))

private theorem proj_free (S : Sieve b) {V : B} (f : V ⟶ b) :
    (cokernel.π ((freeOn A).map S.functorInclusion)).app (op V)
      (ModuleCat.freeMk (R := A) (ULift.up f)) = (sieveQuotient A S).map f.op (sieveOne S) := by
  have h := congrArg (fun q => q (ModuleCat.freeMk (R := A) (ULift.up (𝟙 b))))
    ((cokernel.π ((freeOn A).map S.functorInclusion)).naturality f.op)
  refine Eq.trans ?_ h
  change _ = (cokernel.π ((freeOn A).map S.functorInclusion)).app (op V)
    ((ModuleCat.free.{1} A).map _ (ModuleCat.freeMk _))
  rw [ModuleCat.free_map_apply]
  exact congrArg (fun q => (cokernel.π ((freeOn A).map S.functorInclusion)).app (op V)
    (ModuleCat.freeMk (R := A) (ULift.up q))) (Category.comp_id f).symm

theorem sieveOne_restrict {V : B} (f : V ⟶ b) (hf : S f) :
    (sieveQuotient A S).map f.op (sieveOne S) = 0 := by
  rw [← proj_free]
  have h := congrArg (fun q => q.app (op V) (ModuleCat.freeMk (R := A)
    (ULift.up (⟨f, hf⟩ : S.functor.obj (op V)))))
    (cokernel.condition ((freeOn A).map S.functorInclusion))
  refine Eq.trans ?_ h
  change _ = (cokernel.π ((freeOn A).map S.functorInclusion)).app (op V)
    ((ModuleCat.free.{1} A).map _ (ModuleCat.freeMk _))
  rw [ModuleCat.free_map_apply]
  rfl

theorem sieveQuotient_ext {g h : sieveQuotient A S ⟶ F}
    (e : g.app (op b) (sieveOne S) = h.app (op b) (sieveOne S)) : g = h := by
  apply (cancel_epi (cokernel.π ((freeOn A).map S.functorInclusion))).mp
  apply NatTrans.ext
  funext V
  apply ModuleCat.free_hom_ext
  rintro ⟨f⟩
  change g.app V ((cokernel.π ((freeOn A).map S.functorInclusion)).app V _) =
    h.app V ((cokernel.π ((freeOn A).map S.functorInclusion)).app V _)
  have hg := congrArg (fun q => q (sieveOne S)) (g.naturality (Quiver.Hom.op f))
  have hh := congrArg (fun q => q (sieveOne S)) (h.naturality (Quiver.Hom.op f))
  erw [proj_free S f]
  exact hg.trans ((congrArg (F.map (Quiver.Hom.op f)) e).trans hh.symm)

theorem sieveQuotient_desc (x : F.obj (op b)) (h : ∀ ⦃V⦄ (f : V ⟶ b), S f → F.map f.op x = 0) :
    ∃ g : sieveQuotient A S ⟶ F, g.app (op b) (sieveOne S) = x := by
  let g : (freeOn A).obj (yoneda.obj b) ⟶ F :=
    { app := fun V => ModuleCat.freeDesc (↾fun f => F.map (Quiver.Hom.op f.down) x)
      naturality := fun V W k => by
        apply ModuleCat.free_hom_ext
        rintro ⟨f⟩
        change ModuleCat.freeDesc _ ((ModuleCat.free.{1} A).map _ (ModuleCat.freeMk _)) =
          F.map k (ModuleCat.freeDesc _ (ModuleCat.freeMk _))
        rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
        exact congrArg (fun q => q x) (F.map_comp (Quiver.Hom.op f) k) }
  have hg : (freeOn A).map S.functorInclusion ≫ g = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.free_hom_ext
    rintro ⟨f⟩
    change ModuleCat.freeDesc _ ((ModuleCat.free.{1} A).map _ (ModuleCat.freeMk _)) = 0
    rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply]
    exact h f.1 f.2
  refine ⟨cokernel.desc _ g hg, ?_⟩
  have e := congrArg (fun q => q.app (op b) (ModuleCat.freeMk (R := A) (ULift.up (𝟙 b))))
    (cokernel.π_desc _ g hg)
  refine Eq.trans e ?_
  change ModuleCat.freeDesc _ (ModuleCat.freeMk _) = x
  rw [ModuleCat.freeDesc_apply]
  exact congrArg (fun q => q x) (F.map_id (op b))

/-- Maps from the quotient by a covering sieve to a presheaf without locally zero sections
vanish. -/
theorem sieveQuotient_hom_eq_zero (g : sieveQuotient A S ⟶ F)
    (h : ∀ x : F.obj (op b), (∀ ⦃V⦄ (f : V ⟶ b), S f → F.map f.op x = 0) → x = 0) : g = 0 := by
  apply sieveQuotient_ext
  refine h _ fun V f hf => ?_
  have hg := congrArg (fun q => q (sieveOne S)) (g.naturality f.op)
  refine hg.symm.trans ?_
  change g.app (op V) ((sieveQuotient A S).map f.op (sieveOne S)) = 0
  rw [sieveOne_restrict f hf, map_zero]

end Quotient

section Lowest

variable {V : Type 2} [Category.{1} V] [Abelian V]

/-- The lowest cohomology object of a bounded below complex. A map to it vanishes when the
corresponding maps to the complex vanish. -/
private theorem exists_lowest (Y : DerivedCategory V) (m : ℤ) [Y.IsGE m] :
    ∃ (N : V) (_ : (homologyFunctor V m).obj Y ≅ N),
      (∀ (X : V) (g : X ⟶ N), (∀ f : (singleFunctor V m).obj X ⟶ Y, f = 0) → g = 0) ∧
      (IsZero N → Y.IsGE (m + 1)) := by
  obtain ⟨X, Z, hX, hZ, f, g, h, hT⟩ := TStructure.t.exists_triangle Y m (m + 1) rfl
  have hX' : X.IsLE m := ⟨hX⟩
  have hZ' : Z.IsGE (m + 1) := ⟨hZ⟩
  have hX₁ : X.IsGE m := by
    rw [isGE_iff]
    intro i hi
    exact (HomologySequence.exact₁ _ hT (i - 1) i).isZero_of_both_zeros
      ((isZero_of_isGE Z (m + 1) (i - 1) (by lia)).eq_of_src _ _)
      ((isZero_of_isGE Y m i hi).eq_of_tgt _ _)
  have hm : Mono ((homologyFunctor V m).map f) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT (m - 1) m).mpr
      ((isZero_of_isGE Z (m + 1) (m - 1) (by lia)).eq_of_src _ _)
  have he : Epi ((homologyFunctor V m).map f) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ hT m).mpr
      ((isZero_of_isGE Z (m + 1) m (by lia)).eq_of_tgt _ _)
  have hi : IsIso ((homologyFunctor V m).map f) := isIso_of_mono_of_epi _
  obtain ⟨N, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X m
  refine ⟨N, (asIso ((homologyFunctor V m).map f)).symm ≪≫ (homologyFunctor V m).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso V m).app N, ?_, ?_⟩
  · intro W q hq
    apply (singleFunctor V m).map_injective
    rw [Functor.map_zero]
    have h₀ : ((singleFunctor V m).map q ≫ e.inv) ≫ f = 0 := hq _
    obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₁ _ hT ((((singleFunctor V m).map q ≫ e.inv))⟦(1 :
        ℤ)⟧') (by
      change _ ≫ f⟦(1 : ℤ)⟧' = 0
      rw [← Functor.map_comp, h₀, Functor.map_zero])
    have h₁ : r = 0 := by
      have := TStructure.t.isLE_shift ((singleFunctor V m).obj W) m 1 (m - 1)
      exact TStructure.t.zero_of_isLE_of_isGE r (m - 1) (m + 1) (by lia) this hZ'
    rw [h₁, zero_comp] at hr
    have h₂ : (singleFunctor V m).map q ≫ e.inv = 0 :=
      (shiftFunctor (DerivedCategory V) (1 : ℤ)).map_injective (hr.trans (Functor.map_zero _ _
          _).symm)
    rw [← cancel_mono e.inv, h₂, zero_comp]
  · intro hN
    have : IsZero X := ((singleFunctor V m).map_isZero hN).of_iso e
    have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).mp this
    exact TStructure.t.isGE_of_iso (asIso g).symm (m + 1)

private theorem isZero_of_steps (Y : DerivedCategory V) (n : ℤ) (hn : Y.IsGE n)
    (step : ∀ m : ℤ, Y.IsGE m → Y.IsGE (m + 1)) : IsZero Y := by
  have all (k : ℕ) : Y.IsGE (n + k) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, add_zero] using hn
    | succ k ih => simpa only [Nat.cast_succ, add_assoc] using step _ ih
  have hh (i : ℤ) : IsZero ((homologyFunctor _ i).obj Y) := by
    have := all (i - n + 1).toNat
    exact isZero_of_isGE Y (n + (i - n + 1).toNat) i (by lia)
  have hl : Y.IsLE (n - 1) := (isLE_iff _ _).mpr fun i _ => hh i
  exact TStructure.t.isZero Y (n - 1) n

/-- A bounded below complex vanishes if it receives no maps from the shifts of an object
which detects zero objects. -/
private theorem isZero_of_probe (X : V) (Y : DerivedCategory V) (hY : TStructure.t.plus Y)
    (hX : ∀ N : V, (∀ g : X ⟶ N, g = 0) → IsZero N)
    (h : ∀ (m : ℤ) (f : (singleFunctor V m).obj X ⟶ Y), f = 0) : IsZero Y := by
  obtain ⟨n, hn⟩ := hY
  refine isZero_of_steps Y n hn fun m hm => ?_
  obtain ⟨N, _, hN, hs⟩ := exists_lowest Y m
  exact hs (hX N fun g => hN X g (h m))

end Lowest

section Local

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] (K : GrothendieckTopology B)

/-- Every section of the presheaf vanishes on a covering sieve. -/
@[expose] def LocallyZero (F : Bᵒᵖ ⥤ ModuleCat.{1} A) : Prop :=
  ∀ (b : B) (x : F.obj (op b)), ∃ S ∈ K b, ∀ ⦃V⦄ (f : V ⟶ b), S f → F.map f.op x = 0

variable {K}

theorem LocallyZero.of_iso {F G : Bᵒᵖ ⥤ ModuleCat.{1} A} (h : LocallyZero K F) (e : F ≅ G) :
    LocallyZero K G := by
  intro b x
  obtain ⟨S, hS, h⟩ := h b (e.inv.app (op b) x)
  refine ⟨S, hS, fun V f hf => ?_⟩
  have n := congrArg (fun q => q x) (e.inv.naturality f.op)
  have hi : Function.Injective (e.inv.app (op V)) :=
    (ConcreteCategory.bijective_of_isIso (e.inv.app (op V))).1
  apply hi
  exact n.trans ((h f hf).trans (map_zero _).symm)

/-- A bounded below complex of presheaves which satisfies descent and has locally zero
cohomology vanishes. -/
theorem isZero_of_descent {𝒮 : ∀ b : B, Set (Sieve b)} (h𝒮 : Generates A K 𝒮)
    (Y : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A))
    (hY : TStructure.t.plus Y) (hd : HasSieveDescent A 𝒮 Y)
    (hz : ∀ m, LocallyZero K ((homologyFunctor _ m).obj Y)) : IsZero Y := by
  obtain ⟨n, hn⟩ := hY
  have step (m : ℤ) (hm : Y.IsGE m) : Y.IsGE (m + 1) := by
    obtain ⟨N, e, hN, hs⟩ := exists_lowest Y m
    apply hs
    have hl := (hz m).of_iso e
    apply (Functor.isZero_iff _).mpr
    rintro ⟨b⟩
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => ?_⟩
    suffices h : ∀ x : N.obj (op b), x = 0 from (h x).trans (h y).symm
    intro x
    obtain ⟨S, hS, h⟩ := hl b x
    refine h𝒮.separated N (fun b S hS x h => ?_) b S hS x h
    obtain ⟨g, rfl⟩ := sieveQuotient_desc x h
    have hg : g = 0 := by
      apply hN
      intro f
      let i := ((singleFunctors (Bᵒᵖ ⥤ ModuleCat.{1} A)).shiftIso m 0 m (add_zero m)).app
        (sieveQuotient A S)
      have h₀ := hd b S hS m (i.inv ≫ f⟦m⟧')
      have h₁ : f⟦m⟧' = 0 := by
        rw [← cancel_epi i.inv, h₀, comp_zero]
      exact (shiftFunctor _ m).map_injective (h₁.trans (Functor.map_zero _ _ _).symm)
    rw [hg]
    rfl
  exact isZero_of_steps Y n hn step

end Local

section Sheaves

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] (K : GrothendieckTopology B)

local notation "L" => Functor.mapDerivedCategory
  (presheafToSheaf K (ModuleCat A : Type 2))
local notation "T" => totalRightDerived (sheafToPresheaf K (ModuleCat A : Type 2))

theorem sieveQuotient_sheaf {b : B} {S : Sieve b} (hS : S ∈ K b) (F : Sheaf K (ModuleCat.{1} A))
    (g : sieveQuotient A S ⟶ F.obj) : g = 0 := by
  apply sieveQuotient_hom_eq_zero
  intro x hx
  let q (y : F.obj.obj (op b)) : ModuleCat.of A A ⟶ F.obj.obj (op b) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton A _ y)
  have h : q x = q 0 := by
    apply F.property.hom_ext ⟨S, hS⟩
    rintro ⟨V, f, hf⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change F.obj.map f.op (a • x) = F.obj.map f.op (a • 0)
    rw [map_smul, hx f hf, smul_zero, smul_zero, map_zero]
  have h₁ := congrArg (fun r => r (1 : A)) h
  change (1 : A) • x = (1 : A) • 0 at h₁
  simpa only [one_smul] using h₁

theorem sieveQuotient_isZero {b : B} {S : Sieve b} (hS : S ∈ K b) :
    IsZero ((presheafToSheaf K (ModuleCat.{1} A)).obj (sieveQuotient A S)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((sheafificationAdjunction K (ModuleCat.{1} A)).homEquiv _ _).injective
  exact (sieveQuotient_sheaf K hS _ _).trans (sieveQuotient_sheaf K hS _ _).symm

/-- The derived sections of a complex of sheaves satisfy descent for every covering sieve. -/
theorem derivedSections_descent {b : B} {S : Sieve b} (hS : S ∈ K b)
    (X : DerivedCategory (Sheaf K (ModuleCat.{1} A))) (n : ℤ)
    (f : (singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).obj (sieveQuotient A S) ⟶
      ((T).obj X)⟦n⟧) : f = 0 := by
  let Q := (singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).obj (sieveQuotient A S)
  have hQ : IsZero ((L).obj (Q⟦-n⟧)) := by
    have h : IsZero ((L).obj Q) :=
      ((singleFunctor _ 0).map_isZero (sieveQuotient_isZero K hS)).of_iso
        (((presheafToSheaf K (ModuleCat.{1} A)).mapDerivedCategorySingleFunctor 0).app
          (sieveQuotient A S))
    exact ((shiftFunctor _ (-n)).map_isZero h).of_iso (((L).commShiftIso (-n)).app Q)
  let i := (shiftFunctorCompIsoId (DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)) n (-n)
    (add_neg_cancel n)).app ((T).obj X)
  have h : f⟦-n⟧' ≫ i.hom = 0 :=
    ((derivedSheafificationAdj K A).homEquiv _ _).symm.injective (hQ.eq_of_src _ _)
  have h₁ : f⟦-n⟧' = 0 := by rw [← cancel_mono i.hom, h, zero_comp]
  exact (shiftFunctor _ (-n)).map_injective (h₁.trans (Functor.map_zero _ _ _).symm)

/-- The sections of a presheaf with zero sheafification are locally zero. -/
theorem locallyZero_of_isZero (F : Bᵒᵖ ⥤ ModuleCat.{1} A)
    (h : IsZero ((presheafToSheaf K (ModuleCat.{1} A)).obj F)) : LocallyZero K F := by
  intro b x
  let u := (sheafificationAdjunction K (ModuleCat.{1} A)).unit.app F
  have hi : Presheaf.IsLocallyInjective K u :=
    Presheaf.isLocallyInjective_toSheafify'.{1} K F
  have hu : u = 0 := by
    let i := sheafToPresheaf K (ModuleCat.{1} A)
    have h₀ : 𝟙 ((presheafToSheaf K (ModuleCat.{1} A)).obj F) = 0 := h.eq_of_src _ _
    calc u = u ≫ i.map (𝟙 ((presheafToSheaf K (ModuleCat.{1} A)).obj F)) :=
          ((congrArg (u ≫ ·) (i.map_id _)).trans (Category.comp_id _)).symm
      _ = u ≫ 0 := congrArg (u ≫ ·) ((congrArg i.map h₀).trans (i.map_zero _ _))
      _ = 0 := comp_zero
  refine ⟨Presheaf.equalizerSieve (F := F) x 0, Presheaf.equalizerSieve_mem K u x 0 ?_, ?_⟩
  · rw [hu]
    rfl
  · intro V f hf
    exact hf.trans (map_zero _)

end Sheaves

section Counit

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {A : Type 1} [CommRing A]

private theorem derivedCounit_isIso (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    IsIso ((derivedSheafificationAdj J A).counit.app X) := by
  rw [derivedSheafificationAdj_eq]
  have h := retractionModel_eq_counit (presheafToSheaf J (ModuleCat.{1} A))
    (sheafToPresheaf J (ModuleCat.{1} A)) (sheafificationAdjunction J (ModuleCat.{1} A))
  exact (NatTrans.congr_app h X) ▸ inferInstanceAs (IsIso
    ((retractionModel (sheafToPresheaf J (ModuleCat.{1} A))
      (presheafToSheaf J (ModuleCat.{1} A))
      (asIso (sheafificationAdjunction J _).counit)).hom.app X))

end Counit

section Basis

variable {B C : Type 1} [Category.{0} B] [Category.{0} C] {A : Type 1} [CommRing A]
  (K : GrothendieckTopology B) (J : GrothendieckTopology C) (u : B ⥤ C) [u.IsContinuous K J]
  [RepresentablyFlat u] [u.IsCocontinuous K J]

local notation "L" => Functor.mapDerivedCategory
  (presheafToSheaf J (ModuleCat A : Type 2))
local notation "T" => totalRightDerived (sheafToPresheaf J (ModuleCat A : Type 2))
local notation "res" => Functor.mapDerivedCategory
  (Functor.obj (Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat A : Type 2)) (Functor.op u))

/-- Paper: BMS Proposition 9.14, pp. 77–80. Suppose that the restriction to a basis of a bounded
below complex of presheaves satisfies descent for a class of coverings which suffices to
test separatedness. Then its value on every object of the basis is
the value of the derived sections of its sheafification. -/
theorem isIso_unit_of_descent {𝒮 : ∀ b : B, Set (Sieve b)} (h𝒮 : Generates A K 𝒮)
    (P : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A))
    (hP : TStructure.t.plus P) (hd : HasSieveDescent A 𝒮 ((res).obj P)) (b : B) :
    IsIso (((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op (u.obj b))).mapDerivedCategory.map
      ((derivedSheafificationAdj J A).unit.app P)) := by
  let η := (derivedSheafificationAdj J A).unit.app P
  obtain ⟨Q, g, h, hT⟩ := distinguished_cocone_triangle η
  have hL : IsIso ((L).map η) := by
    have := derivedCounit_isIso J ((L).obj P)
    have h₀ := (derivedSheafificationAdj J A).left_triangle_components P
    have : IsIso ((L).map η ≫ (derivedSheafificationAdj J A).counit.app ((L).obj P)) := by
      rw [h₀]
      exact IsIso.id ((L).obj P)
    exact IsIso.of_isIso_comp_right _ ((derivedSheafificationAdj J A).counit.app ((L).obj P))
  have hLQ : IsZero ((L).obj Q) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((L).map_distinguished _ hT)).mpr hL
  have hQ : TStructure.t.plus Q := by
    refine ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hP ?_
    exact rightBound (sheafToPresheaf J (ModuleCat.{1} A)) _
      ((presheafToSheaf J (ModuleCat.{1} A)).mapDerivedCategoryPlus.obj ⟨P, hP⟩).property
  have hR := (res).map_distinguished _ hT
  have hz : IsZero ((res).obj Q) := by
    refine isZero_of_descent h𝒮 _ ?_ ?_ ?_
    · exact (((Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj
        u.op).mapDerivedCategoryPlus.obj ⟨Q, hQ⟩).property
    · intro b S hS n f
      have hTn := Triangle.shift_distinguished _ hR n
      have h₃ : f ≫ ((Triangle.shiftFunctor _ n).obj
          ((res).mapTriangle.obj (Triangle.mk η g h))).mor₃ = 0 := by
        let i := (shiftFunctorAdd' (DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)) n 1 (n + 1)
          rfl).app ((res).obj P)
        rw [← cancel_mono i.inv, zero_comp]
        exact hd b S hS (n + 1) _
      obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₃ _ hTn f h₃
      let e := (sectionsReindex K J A u).app ((L).obj P)
      have h₂ : r = 0 := by
        have h₀ := derivedSections_descent K (h𝒮.covering b S hS) ((derivedPush K J A u).obj
            ((L).obj P)) n
          (r ≫ e.inv⟦n⟧')
        rw [← cancel_mono (e.inv⟦n⟧'), h₀, zero_comp]
      rw [hr, h₂, zero_comp]
    · intro m b x
      let e := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
        ((Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj u.op) m).app Q
      have hl : LocallyZero J ((homologyFunctor _ m).obj Q) :=
        locallyZero_of_isZero J _ (((homologyFunctor _ m).map_isZero hLQ).of_iso
          ((StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
            (presheafToSheaf J (ModuleCat.{1} A)) m).app Q).symm)
      refine LocallyZero.of_iso (F := ((Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj
        u.op).obj ((homologyFunctor _ m).obj Q)) (fun b x => ?_) e.symm b x
      obtain ⟨S, hS, hx⟩ := hl (u.obj b) x
      exact ⟨S.functorPullback u, u.cover_lift K J hS, fun V f hf => hx (u.map f) hf⟩
  have hi : IsIso ((res).map η) := (Triangle.isZero₃_iff_isIso₁ _ hR).mp hz
  exact (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso
    ((Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj u.op)
    ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b))) η).mp (by
      rw [Functor.comp_map]
      infer_instance)

/-- A map of complexes of presheaves which is invertible on every object is invertible. -/
theorem isIso_of_evaluation {X Y : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)} (f : X ⟶ Y)
    (h : ∀ b : B, IsIso (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj
      (op b)).mapDerivedCategory.map f)) : IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨b⟩
  have := h b
  exact (NatIso.isIso_map_iff (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
    ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)) n) f).mp (by
      rw [Functor.comp_map]
      infer_instance)

/-- Paper: BMS Proposition 9.14, pp. 77–80. The converse of `isIso_unit_of_descent`. If the
values on the basis are derived sections of the sheafification, then descent holds along all
coverings. -/
theorem hasSieveDescent_of_isIso_unit {𝒮 : ∀ b : B, Set (Sieve b)}
    (h𝒮 : ∀ b, ∀ S ∈ 𝒮 b, S ∈ K b) (P : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A))
    (h : ∀ b : B, IsIso (((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj
      (op (u.obj b))).mapDerivedCategory.map ((derivedSheafificationAdj J A).unit.app P))) :
    HasSieveDescent A 𝒮 ((res).obj P) := by
  intro b S hS n f
  have hi : IsIso ((res).map ((derivedSheafificationAdj J A).unit.app P)) := by
    apply isIso_of_evaluation
    intro b
    exact (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso
      ((Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj u.op)
      ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b))) _).mpr (h b)
  let e := asIso ((res).map ((derivedSheafificationAdj J A).unit.app P)) ≪≫
    ((sectionsReindex K J A u).app ((L).obj P)).symm
  have h₀ := derivedSections_descent K (h𝒮 b S hS) ((derivedPush K J A u).obj ((L).obj P)) n
    (f ≫ e.hom⟦n⟧')
  rw [← cancel_mono (e.hom⟦n⟧'), h₀, zero_comp]

end Basis

section Empty

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] (b : B)

local notation "ev" => Functor.obj (evaluation Bᵒᵖ (ModuleCat A : Type 2)) (op b)
local notation "Lb" => evaluationLeftAdjoint (ModuleCat A : Type 2) (op b)

private theorem sumsExact (I : Type) :
    PreservesFiniteLimits (Functor.const (Discrete I) ⋙
      (colim : (Discrete I ⥤ ModuleCat.{1} A) ⥤ _)) := by
  have : HasExactColimitsOfShape (Discrete I) (ModuleCat.{1} A) :=
    HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence Equiv.ulift.{1})
  have : PreservesFiniteLimits (Functor.const (Discrete I) :
      ModuleCat.{1} A ⥤ (Discrete I ⥤ ModuleCat.{1} A)) := by
    apply preservesFiniteLimits_of_evaluation
    intro i
    exact preservesFiniteLimits_of_natIso
      (Iso.refl (𝟭 (ModuleCat.{1} A)) : 𝟭 (ModuleCat.{1} A) ≅ Functor.const (Discrete I) ⋙
        (evaluation (Discrete I) (ModuleCat.{1} A)).obj i)
  exact comp_preservesFiniteLimits _ _

private theorem leftExact : PreservesFiniteLimits (Lb) := by
  apply preservesFiniteLimits_of_evaluation
  intro c
  have := sumsExact (A := A) (op b ⟶ c)
  let e : (Lb) ⋙ (evaluation Bᵒᵖ (ModuleCat.{1} A)).obj c ≅
      Functor.const (Discrete (op b ⟶ c)) ⋙ colim :=
    NatIso.ofComponents (fun X => HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _))
      (fun f => by
        apply Sigma.hom_ext
        intro i
        dsimp [evaluationLeftAdjoint]
        simp)
  exact preservesFiniteLimits_of_natIso e.symm

private theorem leftExists : Nonempty ((Lb).obj (ModuleCat.of A A) ≅
    sieveQuotient A (⊥ : Sieve b)) := by
  let ad := evaluationAdjunctionRight (ModuleCat.{1} A) (op b)
  let y : ModuleCat.of A A ⟶ (sieveQuotient A (⊥ : Sieve b)).obj (op b) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton A _ (sieveOne ⊥))
  let g := (ad.homEquiv _ _).symm y
  obtain ⟨k, hk⟩ := sieveQuotient_desc (S := (⊥ : Sieve b))
    (F := (Lb).obj (ModuleCat.of A A)) (ad.unit.app (ModuleCat.of A A) (1 : A))
    (fun V f hf => hf.elim)
  have hg : ad.unit.app (ModuleCat.of A A) ≫ g.app (op b) = y :=
    (ad.homEquiv_unit (f := g)).symm.trans ((ad.homEquiv _ _).apply_symm_apply y)
  have h₁ : g.app (op b) (ad.unit.app (ModuleCat.of A A) (1 : A)) = sieveOne ⊥ :=
    (congrArg (fun q => q (1 : A)) hg).trans (one_smul A _)
  refine ⟨g, k, ?_, ?_⟩
  · apply (ad.homEquiv _ _).injective
    rw [ad.homEquiv_unit, ad.homEquiv_unit]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change k.app (op b) (g.app (op b) (ad.unit.app (ModuleCat.of A A) (1 : A))) = _
    rw [h₁, hk]
    rfl
  · apply sieveQuotient_ext
    change g.app (op b) (k.app (op b) (sieveOne ⊥)) = _
    rw [hk, h₁]
    rfl

/-- Maps from a shift of the free presheaf on `b` to a complex are classes of its value on
`b`. Hence they vanish when the value on `b` vanishes. -/
theorem descent_bot (Y : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A))
    (h : IsZero ((ev).mapDerivedCategory.obj Y)) (n : ℤ)
    (f : (singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).obj (sieveQuotient A (⊥ : Sieve b)) ⟶
      Y⟦n⟧) : f = 0 := by
  have := leftExact (A := A) b
  have ad := evaluationAdjunctionRight (ModuleCat.{1} A) (op b)
  have := ad.isLeftAdjoint
  have := ad.left_adjoint_additive
  obtain ⟨e⟩ := leftExists (A := A) b
  let i := ((Lb).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of A A) ≪≫
    (singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).mapIso e
  have hz : IsZero ((ev).mapDerivedCategory.obj (Y⟦n⟧)) :=
    ((shiftFunctor _ n).map_isZero h).of_iso (((ev).mapDerivedCategory.commShiftIso n).app Y)
  have h₀ : i.hom ≫ f = 0 :=
    (ad.mapDerivedCategory.homEquiv _ _).injective (hz.eq_of_tgt _ _)
  rw [← cancel_epi i.hom, h₀, comp_zero]

/-- A bounded below complex which satisfies descent for the empty sieve on `b` has the value
zero on `b`. -/
theorem isZero_of_descent_bot (Y : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A))
    (hY : TStructure.t.plus Y)
    (h : ∀ (n : ℤ) (f : (singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).obj
      (sieveQuotient A (⊥ : Sieve b)) ⟶ Y⟦n⟧), f = 0) :
    IsZero ((ev).mapDerivedCategory.obj Y) := by
  have := leftExact (A := A) b
  have ad := evaluationAdjunctionRight (ModuleCat.{1} A) (op b)
  have := ad.isLeftAdjoint
  have := ad.left_adjoint_additive
  obtain ⟨e⟩ := leftExists (A := A) b
  refine isZero_of_probe (ModuleCat.of A A) _
    ((ev).mapDerivedCategoryPlus.obj ⟨Y, hY⟩).property (fun N hN => ?_) (fun m f => ?_)
  · apply ModuleCat.isZero_iff_subsingleton.mpr
    suffices h : ∀ x : N, x = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
    intro x
    have h₁ := congrArg (fun q => q (1 : A))
      (hN (ModuleCat.ofHom (LinearMap.toSpanSingleton A N x)))
    exact (one_smul A x).symm.trans h₁
  · let i := ((Lb).mapDerivedCategorySingleFunctor m).app (ModuleCat.of A A) ≪≫
      (singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) m).mapIso e
    apply (ad.mapDerivedCategory.homEquiv _ _).symm.injective
    have h₀ : i.inv ≫ (ad.mapDerivedCategory.homEquiv _ _).symm f = 0 := by
      let j := ((singleFunctors (Bᵒᵖ ⥤ ModuleCat.{1} A)).shiftIso m 0 m (add_zero m)).app
        (sieveQuotient A (⊥ : Sieve b))
      have h₁ := h m (j.inv ≫ (i.inv ≫ (ad.mapDerivedCategory.homEquiv _ _).symm f)⟦m⟧')
      have h₂ : (i.inv ≫ (ad.mapDerivedCategory.homEquiv _ _).symm f)⟦m⟧' = 0 := by
        rw [← cancel_epi j.inv, h₁, comp_zero]
      exact (shiftFunctor _ m).map_injective (h₂.trans (Functor.map_zero _ _ _).symm)
    have h₃ : (ad.mapDerivedCategory.homEquiv _ _).symm f = 0 := by
      rw [← cancel_epi i.inv, h₀, comp_zero]
    exact h₃.trans (((ad.mapDerivedCategory.homEquiv _ _).symm_apply_eq).mpr
      (by rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero])).symm

end Empty

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
