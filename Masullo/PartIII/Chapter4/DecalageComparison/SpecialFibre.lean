module

public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration
public import Masullo.PartIII.Chapter4.FormalGroupDerivative
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Masullo.PartIII.Chapter4.DecalageComparison.CompletionAtPlace
import Masullo.PartIII.Chapter4.DecalageComparison_Imports
import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibre_Imports

/-! Complete, Part III, Chapter 4, §III.4.5.1, pp. 344–345. The special fibre `C_0(R)` of the
integral deformed de Rham complex, the ordinary de Rham complex `Ω•_{R/B}`, the comparison `ε_R`
of (III.4.5.1.5) and the smooth framed charts `(R, g)` used by every theorem of §III.4.5.

This module is the first layer of `Masullo.PartIII.Chapter4.DecalageComparison`; it is split off so
that the later submodules (`IntegralDecomposition`, `GeneralComparison`) can use the charts. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard

section LocalCriterion

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

/-- Paper: Complete §III.4.5.1, p. 344. A smooth `B`-algebra `R` viewed as the smooth affine
`B`-scheme `Spec R`, on which the deformed de Rham complex `GΩ_R` of (III.4.5.1.3) is formed. -/
@[expose] def smoothAffineBScheme (R : (smoothBAlgebras H).FullSubcategory) :
    (smoothBSchemes H).FullSubcategory :=
  ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩

/-- Characterizing equation for `smoothAffineBScheme`. -/
theorem smoothAffineBScheme_def (R : (smoothBAlgebras H).FullSubcategory) :
    smoothAffineBScheme R = ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩ := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. Derived reduction modulo `h` on universe-lifted
`S = B⟦h⟧`-complexes: `− ⊗ᴸ_{ULift S} ULift B` along the constant-term homomorphism. -/
@[expose] def derivedModHLift (B : Type) [CommRing B] :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries B))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} B)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{1, 1, 0}
    (uliftRingHom (PowerSeries.constantCoeff (R := B)))).functor

/-- Characterizing equation for `derivedModHLift`. -/
theorem derivedModHLift_def (B : Type) [CommRing B] :
    derivedModHLift B =
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{1, 1, 0}
        (uliftRingHom (PowerSeries.constantCoeff (R := B)))).functor := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The special fibre `C_0(R) = GΩ_R ⊗ᴸ_S B`
of the integral deformed de Rham complex, as an object of `D(ULift B)`. -/
@[expose] def deformedSpecialFibre (R : (smoothBAlgebras H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  (derivedModHLift (𝓞 H)).obj (deformedDeRham M (smoothAffineBScheme R))

/-- Characterizing equation for `deformedSpecialFibre`. -/
theorem deformedSpecialFibre_def (R : (smoothBAlgebras H).FullSubcategory) :
    deformedSpecialFibre M R =
      (derivedModHLift (𝓞 H)).obj (deformedDeRham M (smoothAffineBScheme R)) := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. The algebraic de Rham complex `Ω•_{R/B}` of a smooth
`B`-algebra, lifted to `D(ULift B)`. -/
@[expose] def liftedDeRham (R : (smoothBAlgebras H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  (moduleCatLift (𝓞 H)).mapDerivedCategory.obj (deRhamDerivedComplex (𝓞 H) R.obj)

/-- Characterizing equation for `liftedDeRham`. -/
theorem liftedDeRham_def (R : (smoothBAlgebras H).FullSubcategory) :
    liftedDeRham R =
      (moduleCatLift (𝓞 H)).mapDerivedCategory.obj (deRhamDerivedComplex (𝓞 H) R.obj) := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. The framed complex `C_{G,g}(R)` of (III.4.5.1.2),
lifted to `D(ULift S)`. -/
@[expose] def liftedFramedDerivedComplex {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  (moduleCatLift S).mapDerivedCategory.obj (M.framedDerivedComplex t)

/-- Characterizing equation for `liftedFramedDerivedComplex`. -/
theorem liftedFramedDerivedComplex_def {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    liftedFramedDerivedComplex M t =
      (moduleCatLift S).mapDerivedCategory.obj (M.framedDerivedComplex t) := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. Ordinary (termwise) reduction modulo `h` on cochain
complexes of `B⟦h⟧`-modules, i.e. the functor whose total left derived functor is
`derivedModHLift B`. -/
@[expose] def modHCochain (B : Type) [CommRing B] :
    CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries B))) ℤ ⥤
      CochainComplex (ModuleCat.{1} (ULift.{1} B)) ℤ :=
  (ModuleCat.extendScalars.{1, 1, 1}
    (uliftRingHom (PowerSeries.constantCoeff (R := B)))).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Characterizing equation for `modHCochain`. -/
theorem modHCochain_def (B : Type) [CommRing B] :
    modHCochain B = (ModuleCat.extendScalars.{1, 1, 1}
      (uliftRingHom (PowerSeries.constantCoeff (R := B)))).mapHomologicalComplex
        (ComplexShape.up ℤ) := by rfl


/-- Paper: Complete §III.4.5.1, p. 344. The derived reduction modulo `h` together with its
comparison with the termwise reduction `modHCochain B`: `derivedModHLift B` is its functor. -/
@[expose] def derivedModHData (B : Type) [CommRing B] :=
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{1, 1, 0}
    (uliftRingHom (PowerSeries.constantCoeff (R := B)))

/-- Characterizing equation for `derivedModHData`: its functor is `derivedModHLift`. -/
theorem derivedModHData_functor (B : Type) [CommRing B] :
    (derivedModHData B).functor = derivedModHLift B := by rfl

section ScalarExtensionNormalization

open CochainComplex.DerivedExtensionScalars

/-- Paper: Complete §III.4.5.1, p. 344. The normalization of a comparison
`κ : (ULift Z) ⊗ᴸ_{ULift S} ULift B ≅ ULift (Z ⊗ᴸ_S B)`: on every cochain model `K` of `S`-modules
(`S = B⟦h⟧`) it is induced by the termwise scalar-extension map `b` — the unique map of complexes
whose adjoint in every degree is the lift of the adjunction unit `K^n → K^n ⊗_S B` — i.e. it is
*ordinary* reduction modulo `h`, so that `κ` and `−κ` are distinguished. -/
@[expose] def normalizedLift {B : Type} [CommRing B]
    (κ : ∀ Z : DerivedCategory (ModuleCat.{0} (PowerSeries B)),
      (derivedModHLift B).obj ((moduleCatLift (PowerSeries B)).mapDerivedCategory.obj Z) ≅
        (moduleCatLift B).mapDerivedCategory.obj ((derivedModH B).obj Z)) : Prop :=
  let q := PowerSeries.constantCoeff (R := B)
  let q' := uliftRingHom q
  let T := totalDerivedExtensionScalars.{0, 0, 0} q
  let T' := totalDerivedExtensionScalars.{1, 1, 0} q'
  let A := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} q
  let A' := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q'
  let E := (ModuleCat.extendScalars.{0, 0, 0} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let E' := (ModuleCat.extendScalars.{1, 1, 1} q').mapHomologicalComplex (ComplexShape.up ℤ)
  let U := (moduleCatLift (PowerSeries B)).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := (moduleCatLift B).mapHomologicalComplex (ComplexShape.up ℤ)
  ∀ K : CochainComplex (ModuleCat.{0} (PowerSeries B)) ℤ,
    ∃ b : E'.obj (U.obj K) ⟶ W.obj (E.obj K),
      (∀ n, A'.homEquiv _ _ (b.f n) = (moduleCatLift (PowerSeries B)).map (A.unit.app (K.X n))) ∧
      (κ (DerivedCategory.Q.obj K)).hom ≫
          (moduleCatLift B).mapDerivedCategory.map (T.comparison.app K) ≫
          ((moduleCatLift B).mapDerivedCategoryFactors.app (E.obj K)).hom =
        T'.functor.map ((moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.app K).hom ≫
          T'.comparison.app (U.obj K) ≫ DerivedCategory.Q.map b

end ScalarExtensionNormalization

section ScalarLiftHelpers

open CochainComplex.DerivedExtensionScalars FormalGroupDerivativeAux

variable {B : Type} [CommRing B]
local notation "S₀" => PowerSeries B
local notation "q₀" => PowerSeries.constantCoeff (R := B)
local notation "q₁" => uliftRingHom q₀
local notation "h₀" => PowerSeries.X (R := B)
local notation "h₁" => ULift.up h₀

private theorem modH_ker : RingHom.ker q₀ = Ideal.span {h₀} := by
  ext x
  exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm

private theorem modHLift_surj : Function.Surjective q₁ := by
  intro b
  obtain ⟨x, hx⟩ := PowerSeries.constantCoeff_surj b.down
  exact ⟨ULift.up x, ULift.ext hx⟩

private theorem modHLift_ker : RingHom.ker q₁ = Ideal.span ({h₁} : Set (ULift.{1} S₀)) := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    have h : q₀ x.down = 0 := congrArg ULift.down hx
    obtain ⟨s, hs⟩ := PowerSeries.X_dvd_iff.mpr h
    exact ⟨ULift.up s, ULift.ext hs⟩
  · rintro ⟨s, hs⟩
    exact ULift.ext (PowerSeries.X_dvd_iff.mp ⟨s.down, congrArg ULift.down hs⟩)

private theorem modHLift_regular : IsRegular (h₁ : ULift.{1} S₀) := by
  apply isLeftRegular_iff_isRegular.mp
  intro a b hab
  exact ULift.ext (PowerSeries.X_mul_injective (congrArg ULift.down hab))

/-- The adjoint of the lifted quotient unit is the canonical comparison of ordinary reductions. -/
private def modHLiftModuleHom (N : ModuleCat.{0} S₀) :
    (ModuleCat.extendScalars.{1, 1, 1} q₁).obj ((moduleCatLift S₀).obj N) ⟶
      (moduleCatLift B).obj ((ModuleCat.extendScalars.{0, 0, 0} q₀).obj N) :=
  ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q₁).homEquiv _ _).symm
    ((moduleCatLift S₀).map ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} q₀).unit.app N))

private theorem modHLiftModuleHom_unit (N : ModuleCat.{0} S₀) :
    (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q₁).homEquiv _ _ (modHLiftModuleHom N) =
      (moduleCatLift S₀).map ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} q₀).unit.app N) :=
  Equiv.apply_symm_apply _ _

private theorem modHLiftModuleHom_naturality {N N' : ModuleCat.{0} S₀} (f : N ⟶ N') :
    (ModuleCat.extendScalars.{1, 1, 1} q₁).map ((moduleCatLift S₀).map f) ≫ modHLiftModuleHom N' =
      modHLiftModuleHom N ≫ (moduleCatLift B).map ((ModuleCat.extendScalars.{0, 0, 0} q₀).map f) := by
  apply ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q₁).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    modHLiftModuleHom_unit, modHLiftModuleHom_unit]
  let L := moduleCatLift S₀
  let A := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} q₀
  change L.map f ≫ L.map (A.unit.app N') =
    L.map (A.unit.app N) ≫ L.map ((ModuleCat.restrictScalars.{0} q₀).map
      ((ModuleCat.extendScalars.{0, 0, 0} q₀).map f))
  rw [← L.map_comp, ← L.map_comp]
  exact congrArg L.map (A.unit.naturality f)

/-- Both adjunction units are quotients by the image of multiplication by `h`. -/
private theorem modHLiftModuleHom_isIso (N : ModuleCat.{0} S₀) : IsIso (modHLiftModuleHom N) := by
  let u₀ := (fibreAdjUnit q₀).app N
  let u₁ := (fibreAdjUnit q₁).app ((moduleCatLift S₀).obj N)
  let b := modHLiftModuleHom N
  obtain ⟨hex₀, hs₀⟩ := fibre_unit_exact q₀ h₀ PowerSeries.constantCoeff_surj modH_ker N
  obtain ⟨hex₁, hs₁⟩ := fibre_unit_exact q₁ h₁ modHLift_surj modHLift_ker
    ((moduleCatLift S₀).obj N)
  have hu (x : N) : b (u₁ (ULift.up x)) = ULift.up (u₀ x) := by
    have he := modHLiftModuleHom_unit N
    rw [Adjunction.homEquiv_unit] at he
    exact congrArg (fun f => f (ULift.up x)) he
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero b.hom).2 ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hs₁ y
    change b (u₁ x) = 0 at hy
    have hx : u₀ x.down = 0 := congrArg ULift.down ((hu x.down).symm.trans hy)
    obtain ⟨z, hz⟩ := (hex₀ x.down).mp hx
    exact (hex₁ x).mpr ⟨ULift.up z, ULift.ext hz⟩
  · intro y
    obtain ⟨x, hx⟩ := hs₀ y.down
    exact ⟨u₁ (ULift.up x), (hu x).trans (ULift.ext hx)⟩

private def modHLiftModuleIso (B : Type) [CommRing B] :
    moduleCatLift (PowerSeries B) ⋙
      (ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom (PowerSeries.constantCoeff (R := B)))) ≅
      (ModuleCat.extendScalars.{0, 0, 0} (PowerSeries.constantCoeff (R := B))) ⋙ moduleCatLift B :=
  NatIso.ofComponents (fun N => let _ := modHLiftModuleHom_isIso N; asIso (modHLiftModuleHom N))
    (fun f => modHLiftModuleHom_naturality f)

/-- A K-flat replacement with flat terms has injective multiplication by `h` in every degree. -/
private theorem modH_regular_resolution (K : CochainComplex (ModuleCat.{0} S₀) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{0} S₀) ℤ) (f : P ⟶ K),
      (∀ i, IsSMulRegular (P.X i) h₀) ∧ QuasiIso f := by
  obtain ⟨P, f, _, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0, 0} K
  refine ⟨P, f, fun i => ?_, hf⟩
  have := hflat i
  exact Module.Flat.isSMulRegular_of_isRegular
    (isLeftRegular_iff_isRegular.mp PowerSeries.X_mul_injective)

private theorem modH_regular_comparison (K : CochainComplex (ModuleCat.{0} S₀) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    IsIso ((totalDerivedExtensionScalars.{0, 0, 0} q₀).comparison.app K) :=
  fibre_quotient_comparison_isIso q₀ h₀ PowerSeries.constantCoeff_surj modH_ker K hK
    (isLeftRegular_iff_isRegular.mp PowerSeries.X_mul_injective)

private theorem modHLift_regular_comparison (K : CochainComplex (ModuleCat.{0} S₀) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    IsIso ((totalDerivedExtensionScalars.{1, 1, 0} q₁).comparison.app
      (((moduleCatLift S₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  apply fibre_quotient_comparison_isIso q₁ h₁ modHLift_surj modHLift_ker _ _ modHLift_regular
  intro i a b hab
  exact ULift.ext (hK i (congrArg ULift.down hab))

end ScalarLiftHelpers

section ResolutionComparison

open LeftDerivedByResolutions

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
variable {D : Type*} [Category* D]

/-- Comparisons invertible on a resolving class induce a natural isomorphism after localization.
The comparison identity on this class extends to each complex by its quasi-isomorphism
from a resolving object. -/
private theorem iso_of_resolving_comparisons
    (P : CochainComplex A ℤ → Prop)
    (hP : ∀ K : CochainComplex A ℤ,
      ∃ (L : CochainComplex A ℤ) (f : L ⟶ K), P L ∧ QuasiIso f)
    (F G : DerivedCategory A ⥤ D) (U : CochainComplex A ℤ ⥤ D)
    (α : DerivedCategory.Q ⋙ F ⟶ U) (β : DerivedCategory.Q ⋙ G ⟶ U)
    (hα : ∀ K, P K → IsIso (α.app K)) (hβ : ∀ K, P K → IsIso (β.app K)) :
    ∃ e : F ≅ G, ∀ K, e.hom.app (DerivedCategory.Q.obj K) ≫ β.app K = α.app K := by
  let Qh := DerivedCategory.Qh (C := A)
  let Qt := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let q := DerivedCategory.quotientCompQhIso A
  -- In the homotopy category quasi-isomorphisms admit a right calculus of fractions.
  let PH : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) := fun X => P X.as
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let Φ := inclusionLocalizerMorphism W PH
  have hres : Φ.HasLeftResolutions :=
    (hasLeftResolutions_inclusionLocalizerMorphism_iff W PH).2 (fun X => by
      obtain ⟨K, f, hK, hf⟩ := hP X.as
      exact ⟨Qt.obj K, hK, Qt.map f,
        (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2
          ((HomologicalComplex.mem_quasiIso_iff f).2 hf)⟩)
  have hloc : Φ.IsLocalizedEquivalence := isLocalizedEquivalence_inclusionLocalizerMorphism W PH
  let L := PH.ι ⋙ Qh
  have hL : L.IsLocalization (W.inverseImage PH.ι) :=
    LocalizerMorphism.IsLocalizedEquivalence.isLocalization Φ Qh
  have hαH (X : PH.FullSubcategory) : IsIso (α.app X.obj.as) := hα _ X.property
  have hβH (X : PH.FullSubcategory) : IsIso (β.app X.obj.as) := hβ _ X.property
  let αH (X : PH.FullSubcategory) : (L ⋙ F).obj X ≅ U.obj X.obj.as :=
    F.mapIso (q.app X.obj.as) ≪≫ asIso (α.app X.obj.as)
  let βH (X : PH.FullSubcategory) : (L ⋙ G).obj X ≅ U.obj X.obj.as :=
    G.mapIso (q.app X.obj.as) ≪≫ asIso (β.app X.obj.as)
  have hcomp (X Y : PH.FullSubcategory) (s : X ⟶ Y) :
      ∃ f : X.obj.as ⟶ Y.obj.as,
        (L ⋙ F).map s ≫ (αH Y).hom = (αH X).hom ≫ U.map f ∧
        (L ⋙ G).map s ≫ (βH Y).hom = (βH X).hom ≫ U.map f := by
    obtain ⟨f, hf⟩ := Qt.map_surjective (PH.ι.map s)
    refine ⟨f, ?_, ?_⟩
    · change F.map (Qh.map (PH.ι.map s)) ≫ F.map (q.hom.app Y.obj.as) ≫ α.app Y.obj.as = _
      rw [← hf, ← F.map_comp_assoc, DerivedCategory.quotientCompQhIso_hom_naturality,
        F.map_comp_assoc]
      change F.map (q.hom.app X.obj.as) ≫ F.map (DerivedCategory.Q.map f) ≫ α.app Y.obj.as =
        (F.map (q.hom.app X.obj.as) ≫ α.app X.obj.as) ≫ U.map f
      rw [Category.assoc, show F.map (DerivedCategory.Q.map f) ≫ α.app Y.obj.as =
        α.app X.obj.as ≫ U.map f from α.naturality f]
    · change G.map (Qh.map (PH.ι.map s)) ≫ G.map (q.hom.app Y.obj.as) ≫ β.app Y.obj.as = _
      rw [← hf, ← G.map_comp_assoc, DerivedCategory.quotientCompQhIso_hom_naturality,
        G.map_comp_assoc]
      change G.map (q.hom.app X.obj.as) ≫ G.map (DerivedCategory.Q.map f) ≫ β.app Y.obj.as =
        (G.map (q.hom.app X.obj.as) ≫ β.app X.obj.as) ≫ U.map f
      rw [Category.assoc, show G.map (DerivedCategory.Q.map f) ≫ β.app Y.obj.as =
        β.app X.obj.as ≫ U.map f from β.naturality f]
  -- Descend the comparison on the full subcategory of resolving objects.
  let i : L ⋙ F ≅ L ⋙ G := NatIso.ofComponents (fun X => αH X ≪≫ (βH X).symm) (by
    intro X Y s
    obtain ⟨f, hf, hg⟩ := hcomp X Y s
    apply (cancel_mono (βH Y).hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, hg]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hf])
  let e := Localization.liftNatIso L (W.inverseImage PH.ι) (L ⋙ F) (L ⋙ G) F G i
  have he (K : CochainComplex A ℤ) (hK : P K) :
      e.hom.app (DerivedCategory.Q.obj K) ≫ β.app K = α.app K := by
    let X : PH.FullSubcategory := ⟨Qt.obj K, hK⟩
    have hi : e.hom.app (L.obj X) = i.hom.app X := by
      simp only [e, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
        Localization.Lifting.iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
        Category.id_comp, Category.comp_id]
    apply (cancel_epi (F.map (q.hom.app K))).mp
    rw [← Category.assoc, e.hom.naturality (q.hom.app K), Category.assoc]
    change e.hom.app (L.obj X) ≫ G.map (q.hom.app K) ≫ β.app K = _
    rw [hi]
    change ((αH X).hom ≫ (βH X).inv) ≫ (βH X).hom = (αH X).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Precompose with a resolution to obtain the identity at an arbitrary complex.
  refine ⟨e, fun K => ?_⟩
  obtain ⟨K', f, hK', hf⟩ := hP K
  have := hf
  apply (cancel_epi (F.map (DerivedCategory.Q.map f))).mp
  rw [← Category.assoc, e.hom.naturality (DerivedCategory.Q.map f), Category.assoc]
  rw [show G.map (DerivedCategory.Q.map f) ≫ β.app K = β.app K' ≫ U.map f from β.naturality f,
    ← Category.assoc, he K' hK']
  exact (α.naturality f).symm

end ResolutionComparison

section ScalarExtensionComparison

open CochainComplex.DerivedExtensionScalars Functor

/-- Paper: Complete §III.4.5.1, p. 344. Universe-lifting commutes with derived reduction modulo
`h`: for every `Z ∈ D(S)` there is an isomorphism
`(ULift Z) ⊗ᴸ_{ULift S} ULift B ≅ ULift (Z ⊗ᴸ_S B)`, natural in `Z` and **normalized** to be
ordinary reduction modulo `h` (`normalizedLift`; without it `−κ` satisfies the same naturality). -/
theorem exists_derivedModHLift_lift_iso (B : Type) [CommRing B] :
    ∃ κ : ∀ Z : DerivedCategory (ModuleCat.{0} (PowerSeries B)),
      (derivedModHLift B).obj ((moduleCatLift (PowerSeries B)).mapDerivedCategory.obj Z) ≅
        (moduleCatLift B).mapDerivedCategory.obj ((derivedModH B).obj Z),
      (∀ {Z Z' : DerivedCategory (ModuleCat.{0} (PowerSeries B))} (φ : Z ⟶ Z'),
        (derivedModHLift B).map ((moduleCatLift (PowerSeries B)).mapDerivedCategory.map φ) ≫
            (κ Z').hom =
          (κ Z).hom ≫ (moduleCatLift B).mapDerivedCategory.map ((derivedModH B).map φ)) ∧
        normalizedLift κ := by
  let q := PowerSeries.constantCoeff (R := B)
  let q' := uliftRingHom q
  let T := totalDerivedExtensionScalars.{0, 0, 0} q
  let T' := totalDerivedExtensionScalars.{1, 1, 0} q'
  let E := (ModuleCat.extendScalars.{0, 0, 0} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let E' := (ModuleCat.extendScalars.{1, 1, 1} q').mapHomologicalComplex (ComplexShape.up ℤ)
  let U := (moduleCatLift (PowerSeries B)).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := (moduleCatLift B).mapHomologicalComplex (ComplexShape.up ℤ)
  let Ud := (moduleCatLift (PowerSeries B)).mapDerivedCategory
  let Wd := (moduleCatLift B).mapDerivedCategory
  let b : U ⋙ E' ≅ E ⋙ W := NatIso.mapHomologicalComplex (modHLiftModuleIso B) (ComplexShape.up ℤ)
  let F := Ud ⋙ T'.functor
  let G := T.functor ⋙ Wd
  let V := E ⋙ W ⋙ DerivedCategory.Q
  -- Compare both derived functors to the same termwise model.
  let α : DerivedCategory.Q ⋙ F ⟶ V :=
    (Functor.associator _ _ _).inv ≫
      whiskerRight (moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.hom _ ≫
      (Functor.associator _ _ _).hom ≫ whiskerLeft U T'.comparison ≫
      (Functor.associator _ _ _).inv ≫ whiskerRight b.hom _ ≫ (Functor.associator _ _ _).hom
  let β : DerivedCategory.Q ⋙ G ⟶ V :=
    (Functor.associator _ _ _).inv ≫ whiskerRight T.comparison Wd ≫
      (Functor.associator _ _ _).hom ≫ whiskerLeft E (moduleCatLift B).mapDerivedCategoryFactors.hom
  have hαapp (K : CochainComplex (ModuleCat.{0} (PowerSeries B)) ℤ) :
      α.app K = T'.functor.map ((moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.app K).hom ≫
        T'.comparison.app (U.obj K) ≫ DerivedCategory.Q.map (b.hom.app K) := by
    change 𝟙 _ ≫ T'.functor.map ((moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.app K).hom ≫
      𝟙 _ ≫ T'.comparison.app (U.obj K) ≫ 𝟙 _ ≫ DerivedCategory.Q.map (b.hom.app K) ≫ 𝟙 _ = _
    simp only [Category.id_comp]
    exact congrArg (fun f => T'.functor.map
      ((moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.app K).hom ≫
        T'.comparison.app (U.obj K) ≫ f) (Category.comp_id (DerivedCategory.Q.map (b.hom.app K)))
  have hβapp (K : CochainComplex (ModuleCat.{0} (PowerSeries B)) ℤ) :
      β.app K = Wd.map (T.comparison.app K) ≫
        ((moduleCatLift B).mapDerivedCategoryFactors.app (E.obj K)).hom := by
    change 𝟙 _ ≫ Wd.map (T.comparison.app K) ≫ 𝟙 _ ≫
      ((moduleCatLift B).mapDerivedCategoryFactors.app (E.obj K)).hom = _
    simp only [Category.id_comp]
    exact congrArg (Wd.map (T.comparison.app K) ≫ ·)
      (Category.id_comp ((moduleCatLift B).mapDerivedCategoryFactors.app (E.obj K)).hom)
  obtain ⟨κ, hκ⟩ := iso_of_resolving_comparisons
    (fun K : CochainComplex (ModuleCat.{0} (PowerSeries B)) ℤ =>
      ∀ i, IsSMulRegular (K.X i) PowerSeries.X)
    modH_regular_resolution F G V α β
    (fun K hK => by
      rw [hαapp]
      have ht : IsIso (T'.comparison.app (U.obj K)) := modHLift_regular_comparison K hK
      exact IsIso.comp_isIso'
        (T'.functor.mapIso ((moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.app K)).isIso_hom
        (IsIso.comp_isIso' ht (DerivedCategory.Q.mapIso (b.app K)).isIso_hom))
    (fun K hK => by
      rw [hβapp]
      have ht : IsIso (T.comparison.app K) := modH_regular_comparison K hK
      exact IsIso.comp_isIso' (Wd.map_isIso (T.comparison.app K))
        ((moduleCatLift B).mapDerivedCategoryFactors.app (E.obj K)).isIso_hom)
  refine ⟨fun Z => κ.app Z, fun φ => κ.hom.naturality φ, ?_⟩
  intro K
  refine ⟨b.hom.app K, fun n => ?_, ?_⟩
  · exact modHLiftModuleHom_unit (K.X n)
  · change κ.hom.app (DerivedCategory.Q.obj K) ≫ Wd.map (T.comparison.app K) ≫
      ((moduleCatLift B).mapDerivedCategoryFactors.app (E.obj K)).hom =
        T'.functor.map ((moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.app K).hom ≫
          T'.comparison.app (U.obj K) ≫ DerivedCategory.Q.map (b.hom.app K)
    rw [← hβapp K, ← hαapp K]
    exact hκ K

end ScalarExtensionComparison

/-- Paper: Complete §III.4.5.1, p. 344. The chosen comparison isomorphism of
`exists_derivedModHLift_lift_iso`. -/
@[expose] def derivedModHLiftIso (B : Type) [CommRing B]
    (Z : DerivedCategory (ModuleCat.{0} (PowerSeries B))) :
    (derivedModHLift B).obj ((moduleCatLift (PowerSeries B)).mapDerivedCategory.obj Z) ≅
      (moduleCatLift B).mapDerivedCategory.obj ((derivedModH B).obj Z) :=
  (exists_derivedModHLift_lift_iso B).choose Z

/-- Naturality of `derivedModHLiftIso`. -/
theorem derivedModHLiftIso_naturality (B : Type) [CommRing B]
    {Z Z' : DerivedCategory (ModuleCat.{0} (PowerSeries B))} (φ : Z ⟶ Z') :
    (derivedModHLift B).map ((moduleCatLift (PowerSeries B)).mapDerivedCategory.map φ) ≫
        (derivedModHLiftIso B Z').hom =
      (derivedModHLiftIso B Z).hom ≫
        (moduleCatLift B).mapDerivedCategory.map ((derivedModH B).map φ) :=
  (exists_derivedModHLift_lift_iso B).choose_spec.1 φ

/-- The chosen comparison `derivedModHLiftIso` is the normalized (ordinary) reduction modulo `h`. -/
theorem derivedModHLiftIso_normalized (B : Type) [CommRing B] :
    normalizedLift (derivedModHLiftIso B) :=
  (exists_derivedModHLift_lift_iso B).choose_spec.2

/-- Paper: Complete §III.4.5.1, p. 344. Reduction modulo `h` of the lifted framed complex,
followed by the canonical identification of `C_{G,g}(R) ⊗ᴸ_S B` with `Ω•_{R/B}` of
Theorem III.4.1.2.1: the composite `(C_{G,g}(R))^{ULift} ⊗ᴸ ULift B ⟶ ULift Ω•_{R/B}`. -/
@[expose] def liftedFramedReductionHom {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra.Smooth (𝓞 H) R] {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    (derivedModHLift (𝓞 H)).obj (liftedFramedDerivedComplex M t) ⟶
      (moduleCatLift (𝓞 H)).mapDerivedCategory.obj (deRhamDerivedComplex (𝓞 H) R) :=
  (derivedModHLiftIso (𝓞 H) (M.framedDerivedComplex t)).hom ≫
    (moduleCatLift (𝓞 H)).mapDerivedCategory.map (M.framedDerivedReductionHom t)

/-- Characterizing equation for `liftedFramedReductionHom`. -/
theorem liftedFramedReductionHom_def {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra.Smooth (𝓞 H) R] {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    liftedFramedReductionHom M t =
      (derivedModHLiftIso (𝓞 H) (M.framedDerivedComplex t)).hom ≫
        (moduleCatLift (𝓞 H)).mapDerivedCategory.map (M.framedDerivedReductionHom t) := by rfl

/-! #### Smooth framed charts and the comparison `ρ_g` of Theorem III.4.5.1.1 -/


/-- Paper: Complete §III.4.5.1, (III.4.5.1.2), p. 344. A smooth framed chart `(R, g)`: a smooth
`B`-algebra `R` together with a presentation in `l = dim` coordinates and an étale frame `g`,
i.e. the coordinate-wise Taylor lifts used to define `C_{G,g}(R)`. -/
structure FramedChart (H : Type) [Field H] [NumberField H] : Type 1 where
  /-- The number `l` of coordinates of the frame. -/
  dim : ℕ
  /-- The smooth `B`-algebra `R`. -/
  ring : (smoothBAlgebras H).FullSubcategory
  /-- The chosen presentation `B[x_1, …, x_l] → R`. -/
  pres : MvPolynomial (Fin dim) (𝓞 H) →ₐ[𝓞 H] ring.obj
  /-- The étale frame `g = (g_1, …, g_l)`. -/
  frame : FrameTaylor pres

/-- The underlying algebra of a framed chart is smooth over `B`. -/
instance instSmoothFramedChartRing (ch : FramedChart H) :
    Algebra.Smooth (𝓞 H) ch.ring.obj :=
  ch.ring.property

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The integral deformed de Rham object
`GΩ_R ∈ D(ULift S)` of a framed chart. -/
@[expose] def chartDeformedDeRham (ch : FramedChart H) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  deformedDeRham M (smoothAffineBScheme ch.ring)

/-- Characterizing equation for `chartDeformedDeRham`. -/
theorem chartDeformedDeRham_def (ch : FramedChart H) :
    chartDeformedDeRham M ch = deformedDeRham M (smoothAffineBScheme ch.ring) := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.2), p. 344. The formal-group derivative complex
`C_{G,g}(R) ∈ D(ULift S)` of a framed chart. -/
@[expose] def chartFramedComplex (ch : FramedChart H) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  liftedFramedDerivedComplex M ch.frame

/-- Characterizing equation for `chartFramedComplex`. -/
theorem chartFramedComplex_def (ch : FramedChart H) :
    chartFramedComplex M ch = liftedFramedDerivedComplex M ch.frame := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. The standard framed chart of the polynomial algebra
`P_d = B[x_1, …, x_d]`, framed by the translations `x_i ↦ x_i + z`. -/
@[expose] def polynomialChart (H : Type) [Field H] [NumberField H] (d : ℕ) : FramedChart H where
  dim := d
  ring := ⟨CommAlgCat.of (𝓞 H) (MvPolynomial (Fin d) (𝓞 H)), ⟨inferInstance, inferInstance⟩⟩
  pres := AlgHom.id (𝓞 H) (MvPolynomial (Fin d) (𝓞 H))
  frame := polyFrameTaylor H d

/-- Characterizing equations for `polynomialChart`. -/
theorem polynomialChart_dim (d : ℕ) : (polynomialChart H d).dim = d := by rfl

end LocalCriterion

end Masullo.ADIII
