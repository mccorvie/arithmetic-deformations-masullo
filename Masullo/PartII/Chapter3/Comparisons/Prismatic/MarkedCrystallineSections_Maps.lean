module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Triangle
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseStep
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Homology.DerivedCategory.InverseSystem.SurjectiveTowerDifference

/-!
# Towers of diagrams and semilinear section maps

Complete, Theorem II.3.8.2.1, pp. 208–209.

A diagram of modules which on every object is the inverse limit of a tower with surjective
transitions has the usual resolution by products. Exactness is tested on
objects of the index category, so no condition on the index category is needed.

We also record that `sectionMap`, the map of derived sections induced by a semilinear map of
diagrams, is natural for linear maps of diagrams in the source and in the target.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

universe u

section Exact

variable {V : Type u} [CommRing V] {C : Type u} [SmallCategory C]

private theorem shortExact_of_values (T : ShortComplex (C ⥤ ModuleCat.{u} V))
    (h : ∀ i, (T.map ((evaluation C (ModuleCat.{u} V)).obj i)).ShortExact) : T.ShortExact := by
  have hm : Mono T.f := by
    have (i : C) : Mono (T.f.app i) := (h i).mono_f
    exact NatTrans.mono_of_mono_app T.f
  have he : Epi T.g := by
    have (i : C) : Epi (T.g.app i) := (h i).epi_g
    exact NatTrans.epi_of_epi_app T.g
  refine ⟨?_⟩
  rw [T.exact_iff_isZero_homology, Functor.isZero_iff]
  intro i
  exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h i).exact)
    (T.mapHomologyIso ((evaluation C (ModuleCat.{u} V)).obj i)).symm

/-- A value of a product of diagrams is given by its projections. -/
theorem product_value_bijective (Y : ℕ → C ⥤ ModuleCat.{u} V) (i : C) :
    Function.Bijective (fun (z : (∏ᶜ Y).obj i) (n : ℕ) => (Pi.π Y n).app i z) := by
  let H := (evaluation C (ModuleCat.{u} V)).obj i
  let e := asIso (piComparison H Y) ≪≫ ModuleCat.piIsoPi (fun n => H.obj (Y n))
  have he : (fun (z : (∏ᶜ Y).obj i) (n : ℕ) => (Pi.π Y n).app i z) = e.hom := by
    funext z n
    have h₁ := ConcreteCategory.congr_hom (piComparison_comp_π H Y n) z
    have h₂ := ConcreteCategory.congr_hom
      (ModuleCat.piIsoPi_hom_ker_subtype (fun n => H.obj (Y n)) n) (piComparison H Y z)
    exact h₁.symm.trans h₂.symm
  rw [he]
  exact e.toLinearEquiv.bijective

/-- Let `X` be a diagram over a tower `Yₙ` with surjective transitions such that on every object of
the index category `X` is the inverse limit. Then `0 → X → ∏ Yₙ → ∏ Yₙ → 0` is exact. -/
theorem tower_shortExact {X : C ⥤ ModuleCat.{u} V} {Y : ℕ → C ⥤ ModuleCat.{u} V}
    (s : ∀ n, Y (n+1) ⟶ Y n) (a : ∀ n, X ⟶ Y n) (hs : ∀ n, a (n+1) ≫ s n = a n)
    (onto : ∀ n i, Function.Surjective ((s n).app i))
    (separated : ∀ i (x : X.obj i), (∀ n, (a n).app i x = 0) → x = 0)
    (glue : ∀ i (y : ∀ n, (Y n).obj i), (∀ n, (s n).app i (y (n+1)) = y n) →
      ∃ x : X.obj i, ∀ n, (a n).app i x = y n) :
    ∃ w : Pi.lift a ≫ milnorMap Y s = 0, (ShortComplex.mk _ _ w).ShortExact := by
  have w : Pi.lift a ≫ milnorMap Y s = 0 := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, milnorMap_π, Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      hs, sub_self, zero_comp]
  refine ⟨w, shortExact_of_values _ fun i => ?_⟩
  have hf (x : X.obj i) (n : ℕ) : (Pi.π Y n).app i ((Pi.lift a).app i x) = (a n).app i x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π a n) i) x
  have hg (z : (∏ᶜ Y).obj i) (n : ℕ) : (Pi.π Y n).app i ((milnorMap Y s).app i z) =
      (Pi.π Y n).app i z - (s n).app i ((Pi.π Y (n+1)).app i z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (milnorMap_π Y s n) i) z
  have hp := product_value_bijective Y i
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    obtain ⟨x, hx⟩ := glue i (fun n => (Pi.π Y n).app i z) (fun n => by
      have h := hg z n
      rw [show (milnorMap Y s).app i z = 0 from hz, map_zero] at h
      exact (sub_eq_zero.mp h.symm).symm)
    exact ⟨x, hp.injective (funext fun n => (hf x n).trans (hx n))⟩
  · refine (ModuleCat.mono_iff_injective _).mpr ((injective_iff_map_eq_zero _).mpr fun x hx => ?_)
    refine separated i x fun n => (hf x n).symm.trans ?_
    exact (congrArg ((Pi.π Y n).app i) hx).trans (map_zero _)
  · refine (ModuleCat.epi_iff_surjective _).mpr fun y => ?_
    obtain ⟨x, hx⟩ := Stacks.InverseSystem.surjective_pi_sub_shift (fun n => (s n).app i)
      (fun n => onto n i) (fun n => (Pi.π Y n).app i y)
    obtain ⟨z, rfl⟩ := hp.surjective x
    exact ⟨z, hp.injective (funext fun n => (hg z n).trans (congrFun hx n))⟩

end Exact

section Maps

variable {R S : Type u} [CommRing R] [CommRing S] {C : Type u} [SmallCategory C] (q : R →+* S)

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "Ud" r:arg => Functor.obj (Functor.whiskeringRight C _ _) (U r)
local notation:max "V" r:arg => Functor.mapHomologicalComplex (Ud r) (ComplexShape.up ℤ)
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "fac" r:arg => Functor.mapDerivedCategoryFactors (U r)
local notation "limC" => lim.mapHomologicalComplex (ComplexShape.up ℤ)

variable {P P' : C ⥤ ModuleCat.{u} R} {M M' : C ⥤ ModuleCat.{u} S}

/-- Precomposition of a semilinear map of diagrams with a linear map. -/
theorem sectionMap_pre (h : P' ⟶ P) (f : P ⟶ M ⋙ ModuleCat.restrictScalars q)
    {J' : InjectiveResolution P'} {J : InjectiveResolution P} (x : InjectiveResolution.Hom J' J h)
    (K : InjectiveResolution M) :
    Q.map ((limC).map x.hom') ≫ sectionMap q f J K = sectionMap q (h ≫ f) J' K := by
  let := CoefficientReduction.diagram_injectives C R
  let H := InjectiveResolution.of (M ⋙ ModuleCat.restrictScalars q)
  let y : InjectiveResolution.Hom J H f :=
    ⟨InjectiveResolution.desc f H J, congr($(InjectiveResolution.desc_commutes f H J).f 0)⟩
  rw [← sectionBase_natural q H K f J y.hom' y.ι'_comp_hom',
    ← sectionBase_natural q H K (h ≫ f) J' (x.hom' ≫ y.hom') (by
      rw [x.ι'_comp_hom'_assoc, y.ι'_comp_hom', Functor.map_comp, Category.assoc]),
    Functor.map_comp, Functor.map_comp, Category.assoc]

local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation:max "sg" r:arg => HomologicalComplex.singleMapHomologicalComplex (Ud r) (ComplexShape.up ℤ) 0
local notation:max "limRes" r:arg =>
  NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) (U r)) (ComplexShape.up ℤ)

private theorem resolveLimit {K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ} [K.IsStrictlyGE 0]
    [∀ n, Injective (K.X n)] {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} [I.IsStrictlyGE 0]
    [∀ n, Injective (I.X n)] (b : (V q).obj K ⟶ I) [QuasiIso b] :
    QuasiIso ((limC).map b) := by
  let pt : Discrete PUnit.{u+1} := ⟨PUnit.unit⟩
  let π : C ⥤ Discrete PUnit.{u+1} := (Functor.const C).obj pt
  have hb := CoefficientReduction.restriction_sections_quasiIso π pt (U q) K b
  have hp : IsInitial pt := IsInitial.ofUniqueHom
    (fun _ => Discrete.eqToHom (Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  let ev : lim (C := ModuleCat.{u} R) ≅ (evaluation _ _).obj pt :=
    NatIso.ofComponents (fun F =>
      letI : IsIso (limit.π F pt) := (limit.isLimit F).isIso_π_app_of_isInitial pt hp
      asIso (limit.π F pt)) (fun g => limMap_π g pt)
  let e : lim (J := C) (C := ModuleCat.{u} R) ≅ π.ran ⋙ (evaluation _ _).obj pt :=
    π.ranCompLimIso.symm ≪≫ Functor.isoWhiskerLeft π.ran ev
  let ec := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
  rw [← quasiIso_iff_comp_right _ (ec.hom.app I), ec.hom.naturality]
  infer_instance

/-- Composition of a semilinear map of diagrams with a linear map in the target. -/
theorem sectionMap_post (f : P ⟶ M ⋙ ModuleCat.restrictScalars q) (g : M ⟶ M')
    (J : InjectiveResolution P) {K : InjectiveResolution M} {K' : InjectiveResolution M'}
    (y : InjectiveResolution.Hom K K' g) :
    sectionMap q f J K ≫ (res q).map (Q.map ((limC).map y.hom')) =
      sectionMap q (f ≫ Functor.whiskerRight g (ModuleCat.restrictScalars q)) J K' := by
  let := CoefficientReduction.diagram_injectives C R
  let H := InjectiveResolution.of (M' ⋙ ModuleCat.restrictScalars q)
  have := CochainComplex.isKInjective_of_injective H.cochainComplex 0
  -- Extend the restricted resolution of the target to an injective resolution.
  let v := (sg q).inv.app M' ≫ (V q).map K'.ι'
  obtain ⟨b, ⟨hb⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso v H.ι').1
  have hvb : QuasiIso (v ≫ b) := by
    rw [← isIso_Q_map_iff_quasiIso, Q_map_eq_of_homotopy _ hb]
    infer_instance
  have hbq : QuasiIso b := (quasiIso_iff_comp_left v b).mp hvb
  have hlim := resolveLimit q b
  let h := f ≫ Functor.whiskerRight g (U q)
  let a : InjectiveResolution.Hom J H h :=
    ⟨InjectiveResolution.desc h H J, congr($(InjectiveResolution.desc_commutes h H J).f 0)⟩
  have e₀ : J.ι' ≫ a.hom' = (single).map h ≫ H.ι' := a.ι'_comp_hom'
  have h₁ : Homotopy (J.ι' ≫ a.hom')
      (((single).map h ≫ (sg q).inv.app M') ≫ (V q).map K'.ι' ≫ b) :=
    (Homotopy.ofEq e₀).trans ((hb.symm.compLeft ((single).map h)).trans
      (Homotopy.ofEq (by simp only [v, Category.assoc])))
  have h₂ : Homotopy (J.ι' ≫ a.hom')
      (((single).map f ≫ (sg q).inv.app M) ≫ (V q).map K.ι' ≫ (V q).map y.hom' ≫ b) := by
    refine h₁.trans (Homotopy.ofEq ?_)
    have n := (sg q).inv.naturality g
    dsimp only [Functor.comp_map] at n
    rw [← Functor.map_comp_assoc, y.ι'_comp_hom', Functor.map_comp, Category.assoc, Category.assoc,
      Category.assoc, Functor.map_comp, Category.assoc]
    exact congrArg ((single).map f ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (V q).map K'.ι' ≫ b) n).trans (Category.assoc _ _ _)))
  let t := (fac q).hom.app ((limC).obj K'.cochainComplex) ≫
    Q.map ((limRes q).hom.app K'.cochainComplex) ≫ Q.map ((limC).map b)
  have ht : IsIso t := inferInstance
  apply (cancel_mono t).mp
  refine Eq.trans ?_ (sectionMap_fac q h J K' a.hom' b h₁).symm
  refine Eq.trans ?_ (sectionMap_fac q f J K a.hom' ((V q).map y.hom' ≫ b) h₂)
  rw [Category.assoc]
  refine congrArg (sectionMap q f J K ≫ ·) ?_
  have n₁ := (fac q).hom.naturality ((limC).map y.hom')
  have n₂ : (Functor.mapHomologicalComplex (U q) (ComplexShape.up ℤ)).map ((limC).map y.hom') ≫
      (limRes q).hom.app K'.cochainComplex =
        (limRes q).hom.app K.cochainComplex ≫ (limC).map ((V q).map y.hom') :=
    (limRes q).hom.naturality y.hom'
  dsimp only [Functor.comp_map] at n₁
  dsimp only [t]
  rw [reassoc_of% n₁, ← Q.map_comp_assoc, n₂, Q.map_comp, Category.assoc, (limC).map_comp,
    Q.map_comp]

end Maps

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
