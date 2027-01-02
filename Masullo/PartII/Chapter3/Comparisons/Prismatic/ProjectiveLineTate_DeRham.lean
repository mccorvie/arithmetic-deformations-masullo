module

public import Masullo.PartII.Chapter2.Globalisation.Classical
public import StacksFrontier.AlgebraicGeometry.DeRham.Functoriality
public import StacksFrontier.AlgebraicGeometry.DeRham.HypercohomologyBridge

/-!
# The Zariski de Rham complex computes relative de Rham cohomology

Complete, §II.2.3.2, p. 166, and Theorem II.3.8.1.2, p. 207 (proof). The object
`zariskiDeRhamCohomology g` of `D(B)` is the complex of global sections of a chosen injective
resolution of `Ω^•_{Y/B}`. We identify its cohomology, as `B`-modules, with the relative de Rham
cohomology of `g` (Stacks, Tag 0FL6), through the resolution and the unit of the derived functor of
global sections (`zariskiDeRhamIso`).
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open Masullo.PartII.Chapter2

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.Cech.Hypercohomology.additive_evaluation_ringSheaf

universe u

section Resolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

private theorem pld_unit (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C)
    (hK : ∀ n, Injective (K.obj.X n)) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨J, n, hn⟩ := K
  have : ∀ n, Injective (J.X n) := hK
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ J inferInstance
  have hL : L.IsStrictlyGE n := by
    rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

/-- The derived functor of `F` at `K` is computed by an injective resolution of `K`. -/
private def pld_derived (F : C ⥤ D) [F.Additive] {K L : CochainComplex.Plus C} (t : K ⟶ L)
    (ht : CochainComplex.Plus.quasiIso C t) (hL : ∀ n, Injective (L.obj.X n)) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L.obj) :=
  haveI := Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) _ ht
  haveI := pld_unit F L hL
  DerivedCategory.Plus.ι.mapIso
    (asIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map t)) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app L)).symm) ≪≫
    (DerivedCategory.Plus.QCompιIso D).app (F.mapCochainComplexPlus.obj L)

private theorem pld_extend_injective {L : CochainComplex C ℕ} (hL : ∀ n, Injective (L.X n))
    (n : ℤ) : Injective ((L.extend embeddingUpNat).X n) := by
  by_cases hn : ∃ i, embeddingUpNat.f i = n
  · obtain ⟨i, hi⟩ := hn
    exact Injective.of_iso (L.extendXIso embeddingUpNat hi).symm (hL i)
  · exact (L.isZero_extend_X embeddingUpNat n fun i hi => hn ⟨i, hi⟩).injective

end Resolution

section Scalars

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]

/-- The cohomology of a complex after restriction of scalars. -/
private def pld_homology (ψ : R →+* S) (χ : S →+* T) (θ : R →+* T) (h : θ = χ.comp ψ)
    (K : CochainComplex (ModuleCat.{u} T) ℤ) (n : ℤ) {M : ModuleCat.{u} T}
    (e : (DerivedCategory.homologyFunctor (ModuleCat.{u} T) n).obj (DerivedCategory.Q.obj K) ≅ M) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars.{u} θ).mapHomologicalComplex (.up ℤ)).obj K)) ≅
      (ModuleCat.restrictScalars.{u} ψ).obj ((ModuleCat.restrictScalars.{u} χ).obj M) :=
  (DerivedCategory.homologyFunctorFactors _ n).app _ ≪≫
    (K.sc n).mapHomologyIso (ModuleCat.restrictScalars.{u} θ) ≪≫
      (ModuleCat.restrictScalars.{u} θ).mapIso
        (((DerivedCategory.homologyFunctorFactors _ n).app K).symm ≪≫ e) ≪≫
        (ModuleCat.restrictScalarsCongr h).app M ≪≫ (ModuleCat.restrictScalarsComp ψ χ).app M

end Scalars

section Scheme

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

/-- The chosen injective resolution of the relative de Rham complex. -/
private def pld_resolution : CochainComplex.Plus
    (_root_.SheafOfModules.{u} (relativeFormsScalars g)) :=
  ⟨(exists_deRhamResolution g).choose.extend embeddingUpNat, 0, inferInstance⟩

private theorem pld_resolution_injective (n : ℤ) : Injective ((pld_resolution g).obj.X n) :=
  pld_extend_injective (exists_deRhamResolution g).choose_spec.1 n

/-- The relative de Rham complex, in nonnegative degrees. -/
private def pld_complex : CochainComplex.Plus
    (_root_.SheafOfModules.{u} (relativeFormsScalars g)) :=
  ⟨(relativeDeRham g).extend embeddingUpNat, 0, inferInstance⟩

private def pld_toResolution : pld_complex g ⟶ pld_resolution g :=
  ObjectProperty.homMk (HomologicalComplex.extendMap
    (exists_deRhamResolution g).choose_spec.2.choose embeddingUpNat)

private theorem pld_toResolution_quasiIso :
    CochainComplex.Plus.quasiIso _ (pld_toResolution g) := by
  have := (exists_deRhamResolution g).choose_spec.2.choose_spec
  exact (HomologicalComplex.mem_quasiIso_iff _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ embeddingUpNat).mpr this)

private def pld_scalarsMap : B →+* (relativeFormsScalars g).obj.obj (op ⊤) :=
  let S := Spec (CommRingCat.of B)
  let B' := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).unit.app S.sheaf
  let h : (⊤ : Y.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ := fun _ _ => trivial
  ((relativeFormsScalars g).obj.map ((isTerminalTop (α := Y.Opens)).op.to (op ⊤))).hom.comp
    (((B'.presheaf.map (homOfLE h).op).hom.comp
      (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom)

private theorem pld_scalarsMap_eq : pld_scalarsMap g =
    (Scheme.Hom.inverseImageGlobalSections g).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom := by
  let S := Spec (CommRingCat.of B)
  let B' := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf
  have h : B'.presheaf.map (𝟙 (op (⊤ : Y.Opens))) = 𝟙 _ := B'.presheaf.map_id _
  refine RingHom.ext fun b => ?_
  let x := (Scheme.Hom.inverseImageGlobalSections g).hom
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b)
  have hx := RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) x
  exact (congrArg (B'.presheaf.map (𝟙 (op (⊤ : Y.Opens)))).hom hx).trans hx

private theorem pld_zariski : zariskiDeRhamCohomology g = DerivedCategory.Q.obj
    (((ModuleCat.restrictScalars.{u} (pld_scalarsMap g)).mapHomologicalComplex (.up ℤ)).obj
      (((_root_.SheafOfModules.evaluation.{u} (relativeFormsScalars g) (op ⊤)).mapHomologicalComplex
        (.up ℤ)).obj (pld_resolution g).obj)) := rfl

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The cohomology of the Zariski de Rham
object `zariskiDeRhamCohomology g` is the relative de Rham cohomology of `g` (Stacks, Tag 0FL6), as
a module over the base ring. The map is induced by the chosen injective resolution of `Ω^•` and
by the unit of the derived functor of global sections. -/
def zariskiDeRhamIso (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).obj (zariskiDeRhamCohomology g) ≅
      (ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).obj
        (Scheme.Hom.deRhamCohomologyBaseModule g n) :=
  eqToIso (congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).obj (pld_zariski g)) ≪≫
    pld_homology (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
      (Scheme.Hom.inverseImageGlobalSections g).hom (pld_scalarsMap g) (pld_scalarsMap_eq g) _ n
      ((DerivedCategory.homologyFunctor _ n).mapIso (pld_derived
          (_root_.SheafOfModules.evaluation.{u} (relativeFormsScalars g) (op ⊤))
          (pld_toResolution g) (pld_toResolution_quasiIso g) (pld_resolution_injective g)).symm ≪≫
        AlgebraicGeometry.SheafOfModules.hypercohomologyIsoDeRhamCohomology
          (Scheme.Hom.deRhamAlgebras g) (AlgebraicGeometry.SheafOfModules.deRhamDifferential
            (Scheme.Hom.deRhamAlgebras g)) n)

end Scheme

end Masullo.ADIV.ProjectiveLineTate
