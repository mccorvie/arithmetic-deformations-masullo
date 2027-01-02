module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.ModelSite
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearUnit

/-! The completed Čech–Alexander complex of a presentation of an affine special fibre computes
the crystalline sections over the divided power base D, as an isomorphism in D(D). -/

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat
  Crystalline.GlobalCrystallineSituation.SmallSite.instWEqualsLocallyBijectiveAddCommGrpCat

attribute [local instance] HasDerivedCategory.standard

public section

noncomputable section

open CategoryTheory Crystalline MvPolynomial DividedPowers AlgebraicGeometry Opposite
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

universe u

namespace Masullo.ADIV.PrimeComparison.ModelSite

open EnvelopeTransport LinearCech Masullo.ADIV.PrimeComparison

variable (p : ℕ) [Fact p.Prime] {D : Type u} [CommRing D] {H : Ideal D} (γ : DividedPowers H)
  [Algebra (IntegersAtPrime p) D] {C : Type u} [CommRing C] {q : D ⧸ H →+* C}
  {Y : Scheme.{u}} {j : Y ⟶ Spec (CommRingCat.of (D ⧸ H))}
  {ε : Y ≅ Spec (CommRingCat.of C)}
  {ι : Type u}

/-- The presentation of the section ring in the same variables. -/
private def sectionPresentation
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C) :
    MvPolynomial ι (affineSituation (site p γ j hY) (nilpotent p γ hY hp)).A
      →ₐ[(affineSituation (site p γ j hY) (nilpotent p γ hY hp)).A]
        (affineSituation (site p γ j hY) (nilpotent p γ hY hp)).C :=
  aeval fun i ↦ (toSections p γ hY hp hj).target (f (X i))

private theorem matched
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C) :
    Matched (toSections p γ hY hp hj) f (sectionPresentation p γ hY hp hj f) where
  prime := rfl
  coords i := aeval_X _ i

private theorem matched_inv
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C) :
    Matched (ofSections p γ hY hp hj) (sectionPresentation p γ hY hp hj f) f where
  prime := rfl
  coords i := (((coords ε).symm_apply_eq).mpr ((matched p γ hY hp hj f).coords i)).symm

private theorem section_surjective
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C)
    (hf : Function.Surjective f) :
    Function.Surjective (sectionPresentation p γ hY hp hj f) := by
  intro c
  obtain ⟨x, hx⟩ := hf ((coords ε).symm c)
  refine ⟨MvPolynomial.map (toSections p γ hY hp hj).base.toRingHom x, ?_⟩
  refine (RingHom.congr_fun (matched_square (matched p γ hY hp hj f)) x).trans ?_
  exact (congrArg (coords ε) hx).trans ((coords ε).apply_symm_apply c)

variable (j) in
/-- D acts on the sections of the site through global sections of Spec D. -/
@[expose] def scalars (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) :
    D →+* Γ((site p γ j hY).S.scheme, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom

private theorem base_ofSections
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j) (d : D) :
    (ofSections p γ hY hp hj).base ((toSections p γ hY hp hj).base d) = d :=
  (Scheme.ΓSpecIso (CommRingCat.of D)).inv_hom_id_apply d

private theorem base_toSections
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j) (a : Γ((site p γ j hY).S.scheme, ⊤)) :
    (toSections p γ hY hp hj).base ((ofSections p γ hY hp hj).base a) = a :=
  (Scheme.ΓSpecIso (CommRingCat.of D)).hom_inv_id_apply a

/-- The completed envelopes in the variables of f, over D. -/
@[expose] def chart (hp : (p : D) ∈ H)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C)
    (hf : Function.Surjective f) : CosimplicialObject (CommAlgCat.{u} D) :=
  completedPDChart (model p γ q hp) f hf

private abbrev presentation
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C)
    (hf : Function.Surjective f) :
    WholeSpacePresentation (site p γ j hY) (nilpotent p γ hY hp) where
  ι := ι
  g := sectionPresentation p γ hY hp hj f
  surjective := section_surjective p γ hY hp hj f hf

private def diagramIso
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C)
    (hf : Function.Surjective f) :
    letI := presentation p γ hY hp hj f hf
    chart p γ hp f hf ⋙ liftedModules D ≅
      (wholeDiagram (nilpotent p γ hY hp) ⋙ liftedModules Γ((site p γ j hY).S.scheme, ⊤)) ⋙
        ModuleCat.restrictScalars (scalars p γ j hY) := by
  letI := presentation p γ hY hp hj f hf
  let W := (wholeDiagram (nilpotent p γ hY hp) ⋙ liftedModules Γ((site p γ j hY).S.scheme, ⊤)) ⋙
    ModuleCat.restrictScalars (scalars p γ j hY)
  let e (n : SimplexCategory) := completedEquiv (matched p γ hY hp hj f)
    (matched_inv p γ hY hp hj f) (base_ofSections p γ hY hp hj) (base_toSections p γ hY hp hj)
    hf (section_surjective p γ hY hp hj f hf) n.len
  let E (n : SimplexCategory) : (chart p γ hp f hf ⋙ liftedModules D).obj n ≃ₗ[D] W.obj n :=
    { toFun x := ULift.up (e n x.down)
      invFun x := ULift.up ((e n).symm x.down)
      left_inv x := congrArg ULift.up ((e n).symm_apply_apply x.down)
      right_inv x := congrArg ULift.up ((e n).apply_symm_apply x.down)
      map_add' x y := congrArg ULift.up ((e n).map_add x.down y.down)
      map_smul' d x := by
        refine congrArg ULift.up ((congrArg (e n) (Algebra.smul_def (R := D)
          (A := (chart p γ hp f hf).obj n) d x.down)).trans (((e n).map_mul _ x.down).trans ?_))
        refine (congrArg (· * e n x.down) (completedMap_scalar (matched p γ hY hp hj f) hf
          (section_surjective p γ hY hp hj f hf) n.len d)).trans ?_
        exact (Algebra.smul_def (R := Γ((site p γ j hY).S.scheme, ⊤))
          (A := (wholeDiagram (nilpotent p γ hY hp)).obj n) (scalars p γ j hY d) (e n x.down)).symm }
  refine NatIso.ofComponents (fun n ↦ (E n).toModuleIso) fun {m n} φ ↦ ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ congrArg ULift.up ?_)
  exact completedMap_natural (matched p γ hY hp hj f) hf
    (section_surjective p γ hY hp hj f hf) φ x.down

/-- The completed Čech–Alexander complex computes the crystalline sections over D. -/
theorem model_comparison
    (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H)
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j)
    (f : MvPolynomial ι (model p γ q hp).A →ₐ[(model p γ q hp).A] (model p γ q hp).C)
    (hf : Function.Surjective f) :
    Nonempty ((ModuleCat.uliftFunctor.{u + 1, u} D).mapDerivedCategory.obj
        (affineComplex (chart p γ hp f hf)) ≅
      (ModuleCat.restrictScalars (scalars p γ j hY)).mapDerivedCategory.obj
        (DerivedCategory.Plus.ι.obj (moduleULiftDerivedGlobalSections (site p γ j hY)
          (SheafOfModules.unit (structureSheaf (site p γ j hY)))))) := by
  let := presentation p γ hY hp hj f hf
  have : IsAffine Y := .of_isIso ε.hom
  have : IsAffine (site p γ j hY).X := this
  have : IsAffine (site p γ j hY).S.scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of D)))
  obtain ⟨a⟩ := derivedCoface_map (ModuleCat.uliftFunctor.{u + 1, u} D) (chart p γ hp f hf ⋙
    forget₂ (CommAlgCat.{u} D) (AlgCat.{u} D) ⋙ forget₂ (AlgCat.{u} D) (ModuleCat.{u} D))
  obtain ⟨b⟩ := derivedCoface_map (ModuleCat.restrictScalars (scalars p γ j hY))
    (wholeDiagram (nilpotent p γ hY hp) ⋙ liftedModules Γ((site p γ j hY).S.scheme, ⊤))
  obtain ⟨c⟩ := unit_comparison (S := site p γ j hY) (nilpotent p γ hY hp)
  exact ⟨a ≪≫ DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
    ((AlgebraicTopology.alternatingCofaceMapComplex _).mapIso
      (diagramIso p γ hY hp hj f hf))) ≪≫ b.symm ≪≫
    (ModuleCat.restrictScalars (scalars p γ j hY)).mapDerivedCategory.mapIso c⟩

end Masullo.ADIV.PrimeComparison.ModelSite
