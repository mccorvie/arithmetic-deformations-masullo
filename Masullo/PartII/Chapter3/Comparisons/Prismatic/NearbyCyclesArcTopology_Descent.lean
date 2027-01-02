module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Recovery
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import StacksFrontier.Homology.DerivedIndexing.Extend

/-!
# Descent for punctured étale cochains with finite coefficients

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

`puncturedConstant p m` is the complex of presheaves on rings whose value at `R` is the complex of
étale cochains of `Spec (R^[1/p])` with coefficients `ℤ/m`, where `R^` is the `p`-adic completion.
It is the right derived functor of restriction applied to the constant étale sheaf. We prove that it
satisfies derived descent for finite punctured arc covers (`puncturedConstant_local`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex DerivedCategory
open AlgebraicGeometry Pretriangulated
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.PrimeComparison.EtaleCoefficients
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large Big.enough

universe u

local notation "N" => ComplexShape.up ℕ

section Pointwise

variable {C A : Type*} [Category* C] [Category* A] [Abelian A]

private theorem quasi_pointwise {K L : CochainComplex (C ⥤ A) ℕ} (f : K ⟶ L)
    (h : ∀ X, QuasiIso ((((evaluation C A).obj X).mapHomologicalComplex N).map f)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let r := (shortComplexFunctor _ N n).map f
  have (X : C) : IsIso ((ShortComplex.homologyMap r).app X) := by
    let E := (evaluation C A).obj X
    have h₁ : ShortComplex.QuasiIso (E.mapShortComplex.map r) :=
      (quasiIsoAt_iff _ n).mp ((quasiIso_iff _).mp (h X) n)
    rw [ShortComplex.quasiIso_iff] at h₁
    exact ((MorphismProperty.isomorphisms A).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso E)).app
        (Arrow.mk r))).mp h₁
  exact NatIso.isIso_of_isIso_app (ShortComplex.homologyMap r)

variable (m : ℕ)

private def torsionEval (X : C) :
    torsion m (C ⥤ A) ⋙ (evaluation C A).obj X ≅ (evaluation C A).obj X ⋙ torsion m A :=
  have e (F : C ⥤ A) : ((evaluation C A).obj X).map (m • 𝟙 F) = m • 𝟙 (F.obj X) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  NatIso.ofComponents (fun F ↦ PreservesKernel.iso ((evaluation C A).obj X) (m • 𝟙 F) ≪≫
    kernelIsoOfEq (e F)) (fun {F G} a ↦ by
      have h (F : C ⥤ A) : (PreservesKernel.iso ((evaluation C A).obj X) (m • 𝟙 F) ≪≫
          kernelIsoOfEq (e F)).hom ≫ kernel.ι (m • 𝟙 (F.obj X)) =
            ((evaluation C A).obj X).map (kernel.ι (m • 𝟙 F)) := by
        rw [Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι, PreservesKernel.iso_hom,
          kernelComparison_comp_ι]
      apply (cancel_mono (kernel.ι (m • 𝟙 (G.obj X)))).mp
      have n₁ := part_natural m (a.app X)
      have n₂ : ((torsion m (C ⥤ A)).map a).app X ≫ (kernel.ι (m • 𝟙 G)).app X =
          (kernel.ι (m • 𝟙 F)).app X ≫ a.app X :=
        congrArg (fun k ↦ NatTrans.app k X) (part_natural m a)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h G)).trans (n₂.trans ?_))
      refine (congrArg (· ≫ a.app X) (h F).symm).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₁.symm).trans
        (Category.assoc _ _ _).symm))

private theorem torsion_pointwise {K L : CochainComplex (C ⥤ A) ℕ} (f : K ⟶ L)
    (h : ∀ X, QuasiIso ((part m A).map
      ((((evaluation C A).obj X).mapHomologicalComplex N).map f))) :
    QuasiIso ((part m (C ⥤ A)).map f) := by
  refine quasi_pointwise _ fun X ↦ ?_
  let e := NatIso.mapHomologicalComplex (torsionEval (C := C) (A := A) m X) N
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).mpr (h X)
  exact Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality f).symm

private theorem divisible_pointwise (K : CochainComplex (C ⥤ A) ℕ)
    (h : ∀ X, Divisible m ((((evaluation C A).obj X).mapHomologicalComplex N).obj K)) :
    Divisible m K := by
  intro i
  refine (NatTrans.epi_iff_epi_app _).mpr fun X ↦ ?_
  have e : (m • 𝟙 (K.X i)).app X = m • 𝟙 ((K.X i).obj X) := by
    change ((evaluation C A).obj X).map (m • 𝟙 (K.X i)) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [e]
  exact h X i

end Pointwise

section Coefficients

private def reduce (m : ℕ) : ULift.{u+1} (ZMod 0) →+ ULift.{u+1} (ZMod m) :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((Int.castAddHom (ZMod m)).comp (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)

private theorem multiple_apply {A : AddCommGrpCat.{u}} (m : ℕ) (x : A) :
    (m • 𝟙 A) x = m • x := by
  change (m • 𝟙 A).hom x = m • x
  rw [AddCommGrpCat.hom_nsmul]
  rfl

private theorem reduce_multiple (m : ℕ) (x : ULift.{u+1} (ZMod 0)) : reduce.{u} m (m • x) = 0 := by
  rw [map_nsmul]
  exact ULift.ext (ZModModule.char_nsmul_eq_zero m (reduce.{u} m x).down)

private def coefficientSequence (m : ℕ) : ShortComplex AddCommGrpCat.{u+1} :=
  ShortComplex.mk (m • 𝟙 (AddCommGrpCat.of (ULift.{u+1} (ZMod 0))))
    (AddCommGrpCat.ofHom (reduce.{u} m)) (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
      (congrArg (reduce.{u} m) (multiple_apply m x)).trans (reduce_multiple m x)))

private theorem coefficientSequence_exact (m : ℕ) (hm : m ≠ 0) :
    (coefficientSequence.{u} m).ShortExact := by
  have hm' : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let d : ULift.{u+1} (ZMod 0) → ℤ := fun x ↦ x.down
  have hd (x y : ULift.{u+1} (ZMod 0)) (h : d x = d y) : x = y := ULift.ext h
  have down (x : ULift.{u+1} (ZMod 0)) : d (m • x) = (m : ℤ) * d x := nsmul_eq_mul m (d x)
  have hr (x : ULift.{u+1} (ZMod 0)) : (reduce.{u} m x).down = (d x : ZMod m) := rfl
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).2 ?_)
    ((AddCommGrpCat.mono_iff_injective _).2 ?_) ((AddCommGrpCat.epi_iff_surjective _).2 ?_)
  · intro (x : ULift.{u+1} (ZMod 0)) (hx : reduce.{u} m x = 0)
    have h : (d x : ZMod m) = 0 := (hr x).symm.trans (congrArg ULift.down hx)
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    exact ⟨(ULift.up y : ULift.{u+1} (ZMod 0)),
      (multiple_apply m _).trans (hd _ _ ((down _).trans hy.symm))⟩
  · refine (injective_iff_map_eq_zero (m • 𝟙 (AddCommGrpCat.of (ULift.{u+1} (ZMod 0)))).hom).2
      fun (x : ULift.{u+1} (ZMod 0)) hx ↦ ?_
    have h : m • x = 0 := (multiple_apply (A := AddCommGrpCat.of (ULift.{u+1} (ZMod 0)))
      m x).symm.trans hx
    have h' : (m : ℤ) * d x = 0 := (down x).symm.trans (congrArg d h)
    exact hd _ _ ((mul_eq_zero.mp h').resolve_left hm')
  · intro (y : ULift.{u+1} (ZMod m))
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective y.down
    exact ⟨(ULift.up a : ULift.{u+1} (ZMod 0)), ULift.ext ha⟩

private theorem map_multiple {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (F : A ⥤ B) [F.Additive] (m : ℕ) (X : A) :
    F.map (m • 𝟙 X) = m • 𝟙 (F.obj X) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

end Coefficients

section Constant

variable (p : ℕ)

/-- Sections of étale sheaves on the punctured completion of a ring, as presheaves on rings. -/
@[expose] def puncturedSections : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} ⥤
    (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  sheafToPresheaf _ _ ⋙ restrictPresheaf ((Big.punctured.{u} p).op ⋙ Scheme.Spec)

instance instPuncturedSectionsAdditive : (puncturedSections.{u} p).Additive := by
  unfold puncturedSections
  infer_instance

/-- The constant étale sheaf with value `ℤ/m`. -/
@[expose] def constantCoefficients (m : ℕ) : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} :=
  (constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))

/-- Étale cochains of the punctured completion with coefficients `ℤ/m`, as a complex of presheaves
on rings. -/
@[expose] def puncturedConstant (m : ℕ) :
    DerivedCategory (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  (derivedValue (puncturedSections p)).obj (constantCoefficients m)

private def assemble (W : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) :
    CochainComplex (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ where
  X i := unopUnop _ ⋙ W ⋙ eval _ (.up ℕ) i
  d i j :=
    { app := fun U ↦ (W.obj U.unop.unop).d i j
      naturality := fun _ _ f ↦ (W.map f.unop.unop).comm i j }
  shape i j h := NatTrans.ext (funext fun U ↦ (W.obj U.unop.unop).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U ↦ (W.obj U.unop.unop).d_comp_d i j k)

private theorem presheaves_eq : ArcResolution.presheaves.{u} p =
    ((puncturedSections p).mapHomologicalComplex N).obj Generic.integers.{u}.cocomplex :=
  (congrArg (fun W ↦ assemble (Big.punctured p ⋙ opOp _ ⋙ Scheme.Spec.op ⋙ W))
    (Big.evaluate_asFunctor Generic.integers.{u}.cocomplex) :)

private theorem underlying_local {I : CochainComplex (Sheaf (familyTopology.{u} p)
    AddCommGrpCat.{u+1}) ℕ} (hI : ∀ n, Injective (I.X n)) :
    IsLocalComplex (presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1})
      (Q.obj ((underlying I).extend ComplexShape.embeddingUpNat)) := by
  let J : CochainComplex (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) ℤ :=
    I.extend ComplexShape.embeddingUpNat
  have (n : ℤ) : Injective (J.X n) := by
    by_cases hi : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = n
    · obtain ⟨k, hk⟩ := hi
      exact Injective.of_iso (I.extendXIso ComplexShape.embeddingUpNat hk).symm (hI k)
    · exact (I.isZero_extend_X ComplexShape.embeddingUpNat n fun k h ↦ hi ⟨k, h⟩).injective
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J 0
  let U := sheafToPresheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}
  refine local_congr _ (U.rightDerivedFunctorObjIso J ≪≫ Q.mapIso
    ((Stacks.DerivedIndexing.mapExtendNatIso U ComplexShape.embeddingUpNat).app I).symm)
    (local_of_derived_inclusion (sheafificationAdjunction (familyTopology.{u} p)
      AddCommGrpCat.{u+1}) _)

/-- Étale cochains of the punctured completion with coefficients `ℤ/m` have derived descent for
finite punctured arc covers. -/
theorem puncturedConstant_local (m : ℕ) [NeZero m] :
    IsLocalComplex (presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1})
      (puncturedConstant.{u} p m) := by
  obtain ⟨I, hI, v, hv⟩ := exists_family_resolution.{u} p
  have hm := NeZero.ne m
  let c := constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  have : PreservesFiniteLimits c := by
    change PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf _ _)
    infer_instance
  have : PreservesFiniteColimits c := by
    change PreservesFiniteColimits (Functor.const _ ⋙ presheafToSheaf _ _)
    infer_instance
  have : c.Additive := c.additive_of_preserves_binary_products
  have hc : ((coefficientSequence.{u} m).map c).ShortExact :=
    (coefficientSequence_exact m hm).map_of_exact c
  have hT := derivedTriangle_distinguished (puncturedSections p) hc
  have : (derivedValue (puncturedSections.{u} p)).Additive := by
    unfold derivedValue
    infer_instance
  let e : (derivedValue (puncturedSections p)).obj (constantCoefficients.{u} 0) ≅
      Q.obj ((ArcResolution.presheaves.{u} p).extend ComplexShape.embeddingUpNat) :=
    (resolutionIso (puncturedSections p) Generic.integers.{u}).symm ≪≫
      eqToIso (by rw [presheaves_eq])
  refine local_cone _ m v (divisible_pointwise m _ fun X ↦ generic_divisible p m hm X.unop.unop)
    (divisible_pointwise m _ fun X ↦ ?_) (torsion_pointwise m v fun X ↦
      torsion_recovery v hv m hm X.unop.unop) (underlying_local p hI) _ hT e e ?_
  · have (n : ℕ) : Injective (((toSingle.{u} (p := p)).mapHomologicalComplex N).obj I |>.X n) :=
      single_injective (I.X n)
    exact arc_divisible (I := (toSingle.mapHomologicalComplex _).obj I) m hm X.unop.unop
  · refine (congrArg (· ≫ e.hom) (map_multiple (c ⋙ derivedValue (puncturedSections p)) m
      (AddCommGrpCat.of (ULift.{u+1} (ZMod 0))))).trans ?_
    rw [Preadditive.comp_nsmul, Category.comp_id]
    exact (Preadditive.nsmul_comp _ _ _).trans (congrArg (m • ·) (Category.id_comp _))

end Constant

end Masullo.Foundations.PrismaticSite.ArcTopology
