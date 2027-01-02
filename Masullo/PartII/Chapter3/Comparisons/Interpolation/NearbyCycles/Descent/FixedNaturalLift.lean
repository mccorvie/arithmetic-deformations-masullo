module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryResult
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives


/-! Complete II.3.8.4.1, p. 211. Common refinements of strict lifts via resolutions with a monoid action. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


section
variable {C : Type*} [Category.{u} C] [Abelian C] {M : C} (g : M ⟶ M)
local notation "D" => (SingleObj (Multiplicative ℕ))ᵒᵖ
local notation "pt" => op (SingleObj.star (Multiplicative ℕ))
local notation "ev" => CategoryTheory.Functor.obj (evaluation (D) C) pt

private def powers : D ⥤ C where
  obj _ := M
  map f := ((End.of g) ^ Multiplicative.toAdd f.unop).asHom
  map_id _ := congrArg End.asHom (pow_zero (End.of g))
  map_comp f k := by
    change ((End.of g) ^ (Multiplicative.toAdd f.unop + Multiplicative.toAdd k.unop)).asHom = _
    rw [add_comm, pow_add]
    rfl

private def equivariant {N : C} (b : N ⟶ N) (t : M ⟶ N) (h : g ≫ t = t ≫ b) :
    powers g ⟶ powers b where
  app _ := t
  naturality _ _ f := by
    suffices ∀ n : ℕ, ((End.of g) ^ n).asHom ≫ t = t ≫ ((End.of b) ^ n).asHom from this _
    intro n
    induction n with
    | zero => simp only [pow_zero, End.one_asHom, id_comp, comp_id]
    | succ n ih =>
      rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, assoc, ih, ← assoc]
      exact (congrArg (· ≫ _) h).trans (assoc _ _ _)

private theorem exactAtPoint (s : ShortComplex (D ⥤ C)) (h : (s.map (ev)).Exact) : s.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun _ ↦ ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).mp h).of_iso (s.mapHomologyIso (ev)).symm

variable {g} {I : InjectiveResolution M} (v : InjectiveResolution.Hom I I g)

private def system : CochainComplex (D ⥤ C) ℕ where
  X n := powers (v.hom.f n)
  d i j := equivariant _ _ _ (v.hom.comm i j)
  shape i j h := NatTrans.ext (funext fun _ ↦ I.cocomplex.shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun _ ↦ I.cocomplex.d_comp_d i j k)

private def start : powers g ⟶ (system v).X 0 :=
  equivariant _ _ (I.ι.f 0) (by
    have h := v.ι_f_zero_comp_hom_f_zero
    erw [single₀_map_f_zero] at h
    exact h.symm)

private theorem refine_into (R : InjectiveResolution (powers g)) :
    ∃ z : system v ⟶ R.cocomplex, start v ≫ z.f 0 = R.ι.f 0 := by
  have : Mono (start v) := (NatTrans.mono_iff_mono_app _).mpr fun _ ↦
    inferInstanceAs (Mono (I.ι.f 0))
  let K := system v
  have a := exactAtPoint (ShortComplex.mk (start v) (K.d 0 1)
    (NatTrans.ext (funext fun _ ↦ I.ι_f_zero_comp_complex_d))) I.exact₀
  let t := Injective.factorThru (R.ι.f 0) (start v)
  have ht : start v ≫ t = R.ι.f 0 := Injective.comp_factorThru _ _
  have h : start v ≫ (t ≫ R.cocomplex.d 0 1) = 0 := by
    rw [← assoc, ht, R.ι_f_zero_comp_complex_d]
  refine ⟨CochainComplex.mkHom K R.cocomplex t (a.descToInjective _ h)
    (a.comp_descToInjective _ h) (fun n ⟨x, y, w⟩ ↦ ?_), ht⟩
  have b := exactAtPoint (ShortComplex.mk _ _ (K.d_comp_d n (n+1) (n+2))) (I.exact_succ n)
  have z : K.d n (n+1) ≫ (y ≫ R.cocomplex.d (n+1) (n+2)) = 0 := by
    rw [← assoc, w, assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact ⟨b.descToInjective _ z, b.comp_descToInjective _ z⟩

variable [IsGrothendieckAbelian.{u} C]

private theorem evalInj : (ev).PreservesInjectiveObjects := by
  have : HasCoproducts.{0} C := has_smallest_coproducts_of_hasCoproducts
  have : (evaluationLeftAdjoint C pt).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : D) : Mono (((evaluationLeftAdjoint C pt).map f).app j) := by
      let J := Discrete (pt ⟶ j)
      let a := (Functor.const J).map f
      have : Mono a := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := J) (C := C)).map a))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight C pt)

/-- A single strict lift accepting equivariant maps from every ordinary lift. -/
theorem refinement (g : M ⟶ M) :
    ∃ (J : InjectiveResolution M) (w : InjectiveResolution.Hom J J g),
      ∀ (I : InjectiveResolution M) (v : InjectiveResolution.Hom I I g),
        ∃ x : I.cocomplex ⟶ J.cocomplex, I.ι ≫ x = J.ι ∧ v.hom ≫ x = x ≫ w.hom := by
  have : HasCoproducts.{0} C := has_smallest_coproducts_of_hasCoproducts
  have : AB5OfSize.{u,u} (D ⥤ C) := ⟨fun _ _ _ ↦ inferInstance⟩
  have : HasSeparator (D ⥤ C) := Presheaf.hasSeparator _ C
  have : IsGrothendieckAbelian.{u} (D ⥤ C) := {}
  have : EnoughInjectives (D ⥤ C) := IsGrothendieckAbelian.enoughInjectives.{u}
  have := evalInj (C := C)
  let R := InjectiveResolution.of (powers g)
  let J : InjectiveResolution M :=
    { cocomplex := ((ev).mapHomologicalComplex _).obj R.cocomplex
      injective := fun n ↦ inferInstanceAs (Injective ((ev).obj (R.cocomplex.X n)))
      ι := (singleMapHomologicalComplex (ev) (.up ℕ) 0).inv.app (powers g) ≫
        ((ev).mapHomologicalComplex _).map R.ι
      quasiIso := by
        have := (quasiIso_iff_evaluation R.ι).mp R.quasiIso pt
        exact quasiIso_comp ((singleMapHomologicalComplex (ev) (.up ℕ) 0).inv.app (powers g))
          _ (hφ' := this) }
  let t : pt ⟶ pt := Quiver.Hom.op (Multiplicative.ofAdd 1 : Multiplicative ℕ)
  have ht : (powers g).map t = g := congrArg End.asHom (pow_one (End.of g))
  have he : J.ι.f 0 = (R.ι.f 0).app pt := by
    dsimp only [J, comp_f]
    exact id_comp _
  let w : InjectiveResolution.Hom J J g :=
    ⟨R.cocomplex.asFunctor.map t, by
      erw [he, single₀_map_f_zero]
      exact ((R.ι.f 0).naturality t).symm.trans (congrArg (· ≫ (R.ι.f 0).app pt) ht)⟩
  refine ⟨J, w, fun I v ↦ ?_⟩
  obtain ⟨z, hz⟩ := refine_into v R
  refine ⟨((ev).mapHomologicalComplex _).map z, from_single_hom_ext ?_, ?_⟩
  · exact (NatTrans.congr_app hz pt).trans he.symm
  · apply HomologicalComplex.hom_ext
    intro n
    have h := (z.f n).naturality t
    have h₀ : (system v |>.X n).map t = v.hom.f n :=
      congrArg End.asHom (pow_one (End.of (v.hom.f n)))
    rw [h₀] at h
    exact h

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
