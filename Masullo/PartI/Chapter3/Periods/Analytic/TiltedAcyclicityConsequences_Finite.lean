module

public import TauCeti.Algebra.Category.Ring.WittVector
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite_Imports

/-!
# Finite Witt dévissage for cohomology over an object

The coefficient action on the kernel of restriction from length `1 + n`
to length `n` is twisted by the n-th Frobenius. We work with the induced
endomorphisms on right derived sections of abelian sheaves. This allows
the zero ring as a section ring throughout.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite TruncatedWittVector
open Stacks.Cohomology.RightDerivedDelta

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}

local instance tiltedAbGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (J : GrothendieckTopology D) [HasSheafify J AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}

/-- Cohomology over an object as the right derived functors of evaluation. -/
@[expose] def objectCohomology (J : GrothendieckTopology D) (U : D) (i : ℕ) :
    Sheaf J AddCommGrpCat.{1} ⥤ AddCommGrpCat.{1} :=
  ((sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U))).rightDerived i

/-- Degree zero is ordinary evaluation, naturally in the coefficient sheaf. -/
def objectCohomologyZero (J : GrothendieckTopology D) (U : D) :
    objectCohomology J U 0 ≅ (sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U)) :=
  ((sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U))).rightDerivedZeroIsoSelf

/-- Underlying additive sheaf of a sheaf of commutative rings. -/
@[expose] def additiveSheaf (F : Sheaf J CommRingCat.{1}) : Sheaf J AddCommGrpCat.{1} where
  obj := F.obj ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat)).mpr
    exact (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).mp F.property

/-- The truncated Witt sheaf, computed on sections. -/
@[expose] def finiteWitt (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Sheaf J CommRingCat.{1}) :
    Sheaf J CommRingCat.{1} where
  obj := F.obj ⋙ CommRingCat.truncatedWittVector p n
  property := Presheaf.isSheaf_comp_of_isSheaf _ _ _ F.property

section

variable {R : Type} [CommRing R] {F : Sheaf J CommRingCat.{1}}
  (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} R)) ⟶ F.obj)

/-- The endomorphism induced by a global scalar on the underlying abelian sheaf. -/
@[expose] def scalarAction (x : R) : additiveSheaf F ⟶ additiveSheaf F where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((a.app U).hom (ULift.up x)))
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro y
        change F.obj.obj U at y
        have h := a.naturality f
        erw [Functor.const_obj_map, Category.id_comp] at h
        change (a.app V).hom (ULift.up x) * (F.obj.map f).hom y =
          (F.obj.map f).hom ((a.app U).hom (ULift.up x) * y)
        rw [map_mul]
        exact congrArg (· * (F.obj.map f).hom y)
          (ConcreteCategory.congr_hom h (ULift.up x)) }

variable (p : ℕ) [Fact p.Prime]

/-- Multiplication by the Teichmüller lift of a scalar on the truncated Witt sheaf. -/
@[expose] def finiteTeichAction (n : ℕ) (x : R) :
    additiveSheaf (finiteWitt p n F) ⟶ additiveSheaf (finiteWitt p n F) where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft
        (teichmuller p n ((a.app U).hom (ULift.up x))))
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro y
        change TruncatedWittVector p n (F.obj.obj U) at y
        have h := a.naturality f
        erw [Functor.const_obj_map, Category.id_comp] at h
        change teichmuller p n ((a.app V).hom (ULift.up x)) *
          TruncatedWittVector.map n (F.obj.map f).hom y =
          TruncatedWittVector.map n (F.obj.map f).hom
            (teichmuller p n ((a.app U).hom (ULift.up x)) * y)
        rw [map_mul, map_teichmuller]
        exact congrArg (fun z => teichmuller p n z * TruncatedWittVector.map n (F.obj.map f).hom y)
          (ConcreteCategory.congr_hom h (ULift.up x)) }

end

section

private theorem sectionwise (S : ShortComplex (Sheaf J AddCommGrpCat.{1}))
    (hf : ∀ X, Function.Injective (S.f.hom.app X))
    (hg : ∀ X, Function.Surjective (S.g.hom.app X))
    (hex : ∀ X x, S.g.hom.app X x = 0 → ∃ y, S.f.hom.app X y = x) :
    S.ShortExact := by
  have hm : Mono S.f := by
    have : ∀ X, Mono (((sheafToPresheaf J _).map S.f).app X) :=
      fun X => (AddCommGrpCat.mono_iff_injective _).mpr (hf X)
    have : Mono ((sheafToPresheaf J _).map S.f) := NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf J _).mono_of_mono_map this
  have he : Epi S.g := by
    have := Presheaf.isLocallySurjective_of_surjective J S.g.hom hg
    exact Sheaf.epi_of_isLocallySurjective S.g
  refine ShortComplex.ShortExact.mk' ?_ hm he
  rw [ShortComplex.exact_iff_epi_toCycles]
  have hi : ∀ X, Function.Injective (S.iCycles.hom.app X) := fun X => by
    have : Mono ((sheafToPresheaf J _).map S.iCycles) := inferInstance
    exact (AddCommGrpCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp this X)
  have : Presheaf.IsLocallySurjective J S.toCycles.hom :=
    Presheaf.isLocallySurjective_of_surjective J S.toCycles.hom fun X c => by
      obtain ⟨x, hx⟩ := hex X (S.iCycles.hom.app X c) (by
        change (S.iCycles ≫ S.g).hom.app X c = 0
        rw [S.iCycles_g]
        rfl)
      refine ⟨x, hi X ?_⟩
      change (S.toCycles ≫ S.iCycles).hom.app X x = _
      rw [S.toCycles_i]
      exact hx
  exact Sheaf.epi_of_isLocallySurjective S.toCycles

private theorem extension_zero {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    (G : C ⥤ AddCommGrpCat.{1}) [G.Additive] (S : ShortComplex C) (h : S.ShortExact) (i : ℕ)
    (u : S.X₁ ⟶ S.X₁) (v w : S.X₂ ⟶ S.X₂) (z : S.X₃ ⟶ S.X₃)
    (hf : S.f ≫ w = u ≫ S.f) (hg : v ≫ S.g = S.g ≫ z)
    (hu : (G.rightDerived i).map u = 0) (hz : (G.rightDerived i).map z = 0) :
    (G.rightDerived i).map (v ≫ w) = 0 := by
  obtain ⟨_, _, hδ⟩ := exists_delta_exact_composableArrows₅ h G
  have := Stacks.DerivedLinear.rightDerived_additive G i
  have he : (S.map (G.rightDerived i)).Exact := (hδ i).exact 0
  let H := G.rightDerived i
  have h₁ : H.map S.f ≫ H.map w = 0 := by
    rw [← H.map_comp, hf, H.map_comp, hu, zero_comp]
  have h₂ : H.map v ≫ H.map S.g = 0 := by
    rw [← H.map_comp, hg, H.map_comp, hz, comp_zero]
  rw [Functor.map_comp]
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp he (H.map v x)
    (ConcreteCategory.congr_hom h₂ x)
  change H.map w (H.map v x) = 0
  rw [← hy]
  exact ConcreteCategory.congr_hom h₁ y

end

section Exact

variable (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1}) (n : ℕ)

local notation "W" k:max => additiveSheaf (finiteWitt p k F)

private def lastCoord {A : Type 1} [CommRing A] :
    A →+ TruncatedWittVector p (1 + n) A :=
  (iterateVerschiebung 1 n).comp (oneEquiv p A).symm.toAddEquiv.toAddMonoidHom

private theorem lastCoord_map {A B : Type 1} [CommRing A] [CommRing B] (f : A →+* B)
    (x : A) : TruncatedWittVector.map (1 + n) f (lastCoord p n x) = lastCoord p n (f x) := by
  change TruncatedWittVector.map _ _ (iterateVerschiebung 1 n ((oneEquiv p A).symm x)) =
    iterateVerschiebung 1 n ((oneEquiv p B).symm (f x))
  rw [map_iterateVerschiebung]
  apply congrArg (iterateVerschiebung 1 n)
  apply (oneEquiv p B).injective
  rw [RingEquiv.apply_symm_apply, oneEquiv_apply, TruncatedWittVector.map_coeff,
    oneEquiv_symm_apply_coeff]

private theorem lastCoord_scalar {A : Type 1} [CommRing A] (x y : A) :
    teichmuller p (1+n) x * lastCoord p n y = lastCoord p n (x ^ p ^ n * y) := by
  change teichmuller p (1+n) x * iterateVerschiebung 1 n ((oneEquiv p A).symm y) =
    iterateVerschiebung 1 n ((oneEquiv p A).symm (x ^ p ^ n * y))
  ext i
  rw [teichmuller_mul_coeff]
  by_cases h : i.val < n
  · rw [iterateVerschiebung_coeff_of_lt _ _ _ _ h, mul_zero,
      iterateVerschiebung_coeff_of_lt _ _ _ _ h]
  · have e : i = (0 : Fin 1).addNat n :=
      Fin.ext (by simp only [Fin.val_addNat, Fin.val_zero]; omega)
    rw [e, iterateVerschiebung_coeff_addNat, iterateVerschiebung_coeff_addNat,
      oneEquiv_symm_apply_coeff, oneEquiv_symm_apply_coeff, Fin.val_addNat, Fin.val_zero,
      Nat.zero_add]

private theorem lastCoord_range {A : Type 1} [CommRing A] (x : TruncatedWittVector p (1+n) A) :
    TruncatedWittVector.truncate (Nat.le_add_left n 1) x = 0 ↔ ∃ y, lastCoord p n y = x := by
  rw [← RingHom.mem_ker, ← SetLike.mem_coe, ker_truncate_eq_range_iterateVerschiebung]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨oneEquiv p A y, congrArg (iterateVerschiebung 1 n)
      ((oneEquiv p A).symm_apply_apply y)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨(oneEquiv p A).symm y, rfl⟩

private def insertLast : additiveSheaf F ⟶ W (1+n) where
  hom :=
    { app := fun X => AddCommGrpCat.ofHom (lastCoord p n (A := F.obj.obj X))
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro x
        exact (lastCoord_map p n (F.obj.map f).hom x).symm }

private def dropLast : W (1+n) ⟶ W n where
  hom :=
    { app := fun _ => AddCommGrpCat.ofHom
        (TruncatedWittVector.truncate (Nat.le_add_left n 1)).toAddMonoidHom
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro x
        exact (TruncatedWittVector.map_truncate (Nat.le_add_left n 1) (F.obj.map f).hom x).symm }

private def finiteSequence : ShortComplex (Sheaf J AddCommGrpCat.{1}) :=
  ShortComplex.mk (insertLast p F n) (dropLast p F n) (by
    ext X x
    exact (lastCoord_range p n (A := F.obj.obj X) _).mpr ⟨x,rfl⟩)

private theorem finiteSequence_exact : (finiteSequence p F n).ShortExact := by
  apply sectionwise
  · intro X
    exact (iterateVerschiebung_injective (p := p) (R := F.obj.obj X) 1 n).comp
      (oneEquiv p (F.obj.obj X)).symm.injective
  · intro X
    exact TruncatedWittVector.truncate_surjective (p := p) (R := F.obj.obj X) (Nat.le_add_left n 1)
  · exact fun X x => (lastCoord_range p n (A := F.obj.obj X) x).mp

end Exact

section Devissage

variable {R : Type} [CommRing R] {F : Sheaf J CommRingCat.{1}}
  (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} R)) ⟶ F.obj)
  (p : ℕ) [hp : Fact p.Prime]

private theorem last_equivariant (n : ℕ) (x : R) :
    insertLast p F n ≫ finiteTeichAction a p (1+n) x =
      scalarAction a (x ^ p ^ n) ≫ insertLast p F n := by
  ext X y
  let g := (a.app X).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom
  change teichmuller p (1+n) (g x) * lastCoord p n (A := F.obj.obj X) y =
    lastCoord p n (A := F.obj.obj X) (g (x ^ p ^ n) * (show F.obj.obj X from y))
  rw [map_pow]
  exact lastCoord_scalar p n _ _

private theorem restrict_equivariant (n : ℕ) (x : R) :
    finiteTeichAction a p (1+n) x ≫ dropLast p F n =
      dropLast p F n ≫ finiteTeichAction a p n x := by
  ext X y
  let z := (a.app X).hom (ULift.up x)
  change TruncatedWittVector.truncate (Nat.le_add_left n 1)
    (teichmuller p (1+n) z * (show TruncatedWittVector p (1+n) (F.obj.obj X) from y)) =
    teichmuller p n z * TruncatedWittVector.truncate (Nat.le_add_left n 1) y
  rw [map_mul, truncate_teichmuller]

private theorem finiteTeich_mul (n : ℕ) (x y : R) :
    finiteTeichAction a p n (x * y) =
      finiteTeichAction a p n y ≫ finiteTeichAction a p n x := by
  ext X z
  let g := (a.app X).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom
  change TruncatedWittVector p n (F.obj.obj X) at z
  change teichmuller p n (g (x * y)) * z =
    teichmuller p n (g x) * (teichmuller p n (g y) * z)
  rw [map_mul, map_mul, mul_assoc]

/-- Nonunits in characteristic p split as products of two nonunits by taking p-th roots. -/
theorem tilted_nonunit_factors [CharP R p] [PerfectRing R p] (x : R) (hx : ¬ IsUnit x) :
    ∃ y z : R, x = y * z ∧ ¬ IsUnit y ∧ ¬ IsUnit z := by
  obtain ⟨y, hy⟩ := surjective_frobenius R p x
  change y ^ p = x at hy
  have hn : ¬ IsUnit y := fun h => hx (hy ▸ h.pow p)
  refine ⟨y, y ^ (p-1), ?_, hn, fun h => hn ((isUnit_pow_iff ?_).mp h)⟩
  · rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, hy]
  · exact Nat.sub_ne_zero_of_lt hp.out.one_lt

/-- Paper: BMS Lemma 5.5, p. 46. Dévissage by the last Witt coordinate.
Over a perfect local base of characteristic p, annihilation by the maximal
ideal on the additive sheaf passes to its Teichmüller lifts at every length. -/
theorem finiteWitt_annihilation [CharP R p] [PerfectRing R p] (U : D) (i : ℕ)
    (h : ∀ x : R, ¬ IsUnit x → (objectCohomology J U i).map (scalarAction a x) = 0)
    (n : ℕ) (x : R) (hx : ¬ IsUnit x) :
    (objectCohomology J U i).map (finiteTeichAction a p n x) = 0 := by
  let G := sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U)
  induction n generalizing x with
  | zero =>
    have he : finiteTeichAction a p 0 x = 0 := by
      ext X y
      apply TruncatedWittVector.ext (p := p) (n := 0) (R := F.obj.obj X)
      exact fun i => Fin.elim0 i
    have := Stacks.DerivedLinear.rightDerived_additive G i
    rw [he]
    exact (G.rightDerived i).map_zero _ _
  | succ n ih =>
    obtain ⟨y,z,rfl,hy,hz⟩ := tilted_nonunit_factors p x hx
    rw [Nat.add_comm, finiteTeich_mul]
    exact extension_zero G (finiteSequence p F n) (finiteSequence_exact p F n) i
      (scalarAction a (y ^ p ^ n)) _ _ (finiteTeichAction a p n z)
      (last_equivariant a p n y) (restrict_equivariant a p n z)
      (h _ (fun e => hy ((isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp e))) (ih z hz)

end Devissage

end Masullo.Foundations.PrismaticSite.AOmega
