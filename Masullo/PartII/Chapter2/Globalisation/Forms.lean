module

public import Masullo.PartII.Chapter2.Globalisation.SmoothDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Forms
public import StacksFrontier.LinearAlgebra.ExteriorPower.Wedge
import StacksFrontier.RingTheory.DeRham.WedgeLeibniz
import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.DeRhamComplexComparison
import StacksFrontier.AlgebraicGeometry.AffineCohomologyGlue.AffineOpenVanishing
import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.AcyclicQuasiIso
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.SectionsOverBaseComplexComparison
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.RestrictScalarsCohomology
import StacksFrontier.AlgebraicGeometry.DeRham.DerivedDirectImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! # The de Rham complexes of smooth algebras and the wedge product (§II.2.3.2, pp. 166–167)

Complete, Part II, §II.2.3.2 'Reduction by the ideal of the base', pp. 166–167. The diagram
`R ↦ Ω^•_{R/B}` on all smooth `B`-algebras, with the pullback of forms, the wedge product, and the
inclusion of the closed forms of degree zero in `R`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ADIV.PrimeComparison.CrystallineTower.Finite (formsFunctor)
open KaehlerDifferential (deRhamDifferential deRhamComplex_d deRhamDifferential_wedgeMul)

universe u

attribute [local instance] HasDerivedCategory.standard

variable {B : Type u} [CommRing B]

/-- The wedge product of forms of degrees `i` and `j`, in degree `n = i + j`, as a `B`-bilinear
map. -/
@[expose] def wedgeForms (R : Type u) [CommRing R] [Algebra B R] {i j n : ℕ} (h : i + j = n) :
    ⋀[R]^i (Ω[R⁄B]) →ₗ[B] ⋀[R]^j (Ω[R⁄B]) →ₗ[B] ⋀[R]^n (Ω[R⁄B]) :=
  LinearMap.mk₂ B (fun x y => exteriorPower.degCongr h (exteriorPower.wedgeMul i j x y))
    (fun x x' y => by rw [LinearMap.map_add₂, map_add])
    (fun b x y => by
      rw [← algebraMap_smul R b x, LinearMap.map_smul₂, map_smul, algebraMap_smul])
    (fun x y y' => by rw [map_add, map_add])
    (fun b x y => by
      rw [← algebraMap_smul R b y, map_smul, map_smul, algebraMap_smul])

/-- The Leibniz rule for the exterior derivative. -/
theorem wedgeForms_leibniz (R : CommAlgCat.{u} B) {i j n : ℕ} (h : i + j = n)
    (x : ((formsFunctor B).obj R).X i) (y : ((formsFunctor B).obj R).X j) :
    (((formsFunctor B).obj R).d n (n + 1)).hom (wedgeForms R h x y) =
      wedgeForms R (show i + 1 + j = n + 1 by omega)
          ((((formsFunctor B).obj R).d i (i + 1)).hom x) y +
        (-1 : ℤ) ^ i • wedgeForms R (show i + (j + 1) = n + 1 by omega) x
          ((((formsFunctor B).obj R).d j (j + 1)).hom y) := by
  subst h
  have e (m : ℕ) (z : ⋀[R]^m (Ω[R⁄B])) : (((formsFunctor B).obj R).d m (m + 1)).hom z =
      deRhamDifferential (A := B) m z :=
    congrArg (fun t => (ModuleCat.Hom.hom t) z) (deRhamComplex_d (A := B) (B := R) m)
  have hs (z : ⋀[R]^(i + j + 1) (Ω[R⁄B])) : (-1 : R) ^ i • z = (-1 : ℤ) ^ i • z := by
    rcases neg_one_pow_eq_or ℤ i with h | h
    · rw [h, one_smul, ← Int.cast_one (R := R), ← Int.cast_neg, ← Int.cast_pow, h, Int.cast_one,
        one_smul]
    · rw [h, ← Int.cast_one (R := R), ← Int.cast_neg, ← Int.cast_pow, h, Int.cast_neg,
        Int.cast_one, neg_smul, neg_smul, one_smul, one_smul]
  have h₁ := deRhamDifferential_wedgeMul (A := B) (R := R) i j x y
  rw [hs] at h₁
  refine (e (i + j) _).trans ((congrArg (deRhamDifferential (A := B) (i + j))
    (Subtype.ext (exteriorPower.coe_degCongr rfl _))).trans (h₁.trans ?_))
  exact congrArg₂ (· + ·)
    (congrArg (fun t => wedgeForms R (show i + 1 + j = i + j + 1 by omega) t y) (e i x).symm)
    (congrArg (fun t => (-1 : ℤ) ^ i • wedgeForms R (show i + (j + 1) = i + j + 1 by omega) x t)
      (e j y).symm)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The wedge product on `Ω^•_{R/B}`. -/
@[expose] def wedgeProduct (R : CommAlgCat.{u} B) : CochainProduct ((formsFunctor B).obj R) where
  mul h := wedgeForms R h
  leibniz := wedgeForms_leibniz R

/-- The de Rham complex of a `B`-algebra, lifted to the universe of the crystalline sections. -/
@[expose] def liftedForms : CommAlgCat.{u} B ⥤ CochainComplex (ModuleCat.{u + 1} B) ℕ :=
  formsFunctor B ⋙ (ModuleCat.uliftFunctor.{u + 1, u} B).mapHomologicalComplex (ComplexShape.up ℕ)

variable (B) in
/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The diagram `R ↦ Ω^•_{R/B}` in `D(B)` on all
smooth `B`-algebras, with the pullback of forms.

Deviation: for affine `U = Spec R` the complex `RΓ(U_Zar, Ω^•_{U/B})` is replaced by the complex of
global forms; the sheaves of forms are quasi-coherent, see `formsDiagram_iso`. -/
@[expose] def formsDiagram : SmoothAlgebra B ⥤ DerivedCategory (ModuleCat.{u + 1} B) :=
  SmoothAlgebra.toAlgebra B ⋙ liftedForms ⋙ representedBy

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The wedge product on de Rham cohomology. -/
@[expose] def wedgeCup (R : SmoothAlgebra B) : CohomologyProduct ((formsDiagram B).obj R) :=
  (wedgeProduct R.ring).lift.cup

section AffineComparison

open Opposite RingedSpaceModuleAdjunction
open Stacks.AlgebraicGeometry.AffineDifferentialsIso
open Stacks.Cohomology.DerivedSectionsOverBase
  (sectionsOver rightAcyclic_sectionsOver_of_isZero_hgroup)

attribute [local instance high]
  GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

/-- The relative differential forms are acyclic for base-linear global sections on an affine. -/
private theorem w356_27_forms_acyclic {T : CommRingCat.{u}} (f : CommRingCat.of B ⟶ T)
    [EnoughInjectives (SheafOfModules.{u} (relativeFormsScalars (Spec.map f)))] (n : ℕ) :
    letI := deRhamSectionsFunctor_additive f
    (deRhamSectionsFunctor f).rightAcyclic ((relativeDeRham (Spec.map f)).X n) := by
  let g := Spec.map f
  let X := RingedSpace.inverseImage (Spec (CommRingCat.of B)).toRingedSpace g.base
  let ρ := (Scheme.Hom.affineBaseRingMap f).hom
  have hX : EnoughInjectives (SheafOfModules.{u} (structureSheafRing X)) :=
    IsGrothendieckAbelian.enoughInjectives
  have hT : EnoughInjectives (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (Spec T).sheaf)) :=
    IsGrothendieckAbelian.enoughInjectives
  have hK : relativeDeRham g = g.deRhamComplex := by rfl
  rw [hK, Scheme.Hom.deRhamComplex_X]
  refine rightAcyclic_sectionsOver_of_isZero_hgroup X ρ _ fun p hp => ?_
  have := Scheme.Hom.isQuasicoherent_relativeDifferentialForms g n
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffine (Spec T) _ p hp).of_iso
    (@Stacks.Cohomology.ModuleComparison.hgroupRestrictScalarsIso _ _ _ _
      (AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap g))
      ⊤ _ _ hX hT p (g.relativeDifferentialForms (n : ℤ)))

/-- Taking sections over the whole space uses the affine base ring map. -/
private def w356_27_top_sections_iso {T : CommRingCat.{u}} (f : CommRingCat.of B ⟶ T) :
    relativeFormsSections (Spec.map f) ⋙ (evaluation _ _).obj (op ⊤) ≅ deRhamSectionsFunctor f := by
  let g := Spec.map f
  let P := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of B)).sheaf
  let h : (⊤ : (Spec T).Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ :=
    fun _ _ => trivial
  have h₁ : (homOfLE h).op = 𝟙 (op (⊤ : (Spec T).Opens)) := Subsingleton.elim _ _
  have h₂ : isTerminalTop.op.to (op (⊤ : (Spec T).Opens)) = 𝟙 _ := Subsingleton.elim _ _
  dsimp only [relativeFormsSections]
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine (ModuleCat.restrictScalarsComp'App _ _ (Scheme.Hom.affineBaseRingMap f).hom ?_ _).symm
    have hP := congrArg CommRingCat.Hom.hom (P.presheaf.map_id (op (⊤ : (Spec T).Opens)))
    have hScalars := congrArg RingCat.Hom.hom
      ((relativeFormsScalars g).obj.map_id (op (⊤ : (Spec T).Opens)))
    simp only [h₁, h₂]
    erw [hScalars, hP]
    rw [CommRingCat.hom_id, RingCat.hom_id]
    exact RingHom.ext fun r => by rfl
  · intro M N a
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. For affine `U = Spec R` the Zariski
hypercohomology of `Ω^•_{U/B}` is the de Rham complex `Ω^•_{R/B}`. -/
theorem formsDiagram_iso (R : SmoothAlgebra B) :
    Nonempty (DerivedCategory.Q.obj (((formsFunctor B).obj R.ring).extend
      ComplexShape.embeddingUpNat) ≅
        zariskiDeRhamCohomology (Spec.map (CommRingCat.ofHom (algebraMap B R.ring)))) := by
  let f := CommRingCat.ofHom (algebraMap B R.ring)
  let g := Spec.map f
  let X := RingedSpace.inverseImage (Spec (CommRingCat.of B)).toRingedSpace g.base
  let ρ := (Scheme.Hom.affineBaseRingMap f).hom
  let F := deRhamSectionsFunctor f
  letI : F.Additive := deRhamSectionsFunctor_additive f
  letI hFzero : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive F
  letI hlim : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} ρ) :=
    (ModuleCat.extendRestrictScalarsAdj.{u,u,u} ρ).rightAdjoint_preservesLimits.{0,0}.preservesFiniteLimits
  letI : PreservesFiniteLimits F :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _
      (SheafOfModules.evaluation.{u} (structureSheafRing X) (op ⊤))
      (ModuleCat.restrictScalars.{u} ρ) inferInstance hlim
  have : EnoughInjectives (SheafOfModules.{u} (relativeFormsScalars g)) :=
    IsGrothendieckAbelian.enoughInjectives
  let L := (exists_deRhamResolution g).choose
  obtain ⟨hL, t, ht⟩ := (exists_deRhamResolution g).choose_spec
  let e := ComplexShape.embeddingUpNat
  let tΓ := (F.mapHomologicalComplex (.up ℕ)).map t
  have hΓ : QuasiIso tΓ :=
    @Stacks.AcyclicQuasiIso.quasiIso_map _ _ _ _ _ _ _ _ _ F ‹_› ‹_› _ _ t ht
      (w356_27_forms_acyclic f)
      (fun n => Stacks.Cohomology.Leray.rightAcyclic_of_injective F _ (hL n))
  letI hQ : IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap tΓ e)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      ((HomologicalComplex.quasiIso_extendMap_iff tΓ e).2 hΓ)
  have hRing : (formsFunctor B).obj R.ring = ringDeRhamComplex f :=
    congrArg (@KaehlerDifferential.deRhamComplex B R.ring _ _) toAlgebra_algebraMap.symm
  letI := relativeFormsSections_preservesZero g
  let F' := relativeFormsSections g ⋙ (evaluation _ _).obj (op ⊤)
  letI hF'zero : F'.PreservesZeroMorphisms := inferInstanceAs
    ((relativeFormsSections g ⋙ (evaluation _ _).obj (op ⊤)).PreservesZeroMorphisms)
  have hSections : (zariskiDeRhamCochains g).obj (op ⊤) =
      (F'.mapHomologicalComplex (.up ℤ)).obj (L.extend e) := by rfl
  let topSections : F ≅ F' := (w356_27_top_sections_iso f).symm
  let comparison := DerivedCategory.Q.mapIso ((e.extendFunctor _).mapIso (deRhamSectionsComplexIso f)) ≪≫
    @asIso _ _ _ _ _ hQ ≪≫
    DerivedCategory.Q.mapIso (
      @HomologicalComplex.mapHomologicalComplexExtendIso _ _ _ _ _ _ _ _ _ _ _ _ F hFzero L e ≪≫
      (@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ F F' hFzero hF'zero topSections (.up ℤ)).app (L.extend e))
  rw [zariskiDeRhamCohomology_def, hRing, hSections]
  exact ⟨comparison⟩


end AffineComparison

/-- The ring `R` as a `B`-module, in the universe of the crystalline sections. -/
@[expose] def liftedRing (R : CommAlgCat.{u} B) : ModuleCat.{u + 1} B :=
  (ModuleCat.uliftFunctor.{u + 1, u} B).obj ((algebraModule B).obj R)

/-- The forms of degree zero are the functions. -/
@[expose] def zeroForms (R : CommAlgCat.{u} B) : (liftedForms.obj R).X 0 ⟶ liftedRing R :=
  (ModuleCat.uliftFunctor.{u + 1, u} B).map
    (ModuleCat.ofHom ((exteriorPower.zeroEquiv R (Ω[R⁄B])).toLinearMap.restrictScalars B))

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The inclusion `H⁰(Ω^•_{R/B}) → R` of the closed
forms of degree zero in the functions. -/
@[expose] def closedFunctions (R : SmoothAlgebra B) :
    (cohomologyAt 0).obj ((formsDiagram B).obj R) ⟶ liftedRing R.ring :=
  zerothCocycle (liftedForms.obj R.ring) ≫ zeroForms R.ring

end Masullo.PartII.Chapter2
