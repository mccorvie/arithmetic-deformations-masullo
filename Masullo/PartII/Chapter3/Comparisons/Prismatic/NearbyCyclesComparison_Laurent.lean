module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Affine
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The value of the sheaf-level fixed points by the affine formula

Complete, Theorem II.3.8.4.1, p. 211. On the formal target of `Spec R`, mapped to any formal target
`X` over a bounded oriented prism with bijective Frobenius, the derived Frobenius fixed points of
the localized structure sheaf are the finite fixed points of the Laurent Čech–Alexander complex.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CategoryTheory.Limits Simplicial Opposite TauCeti AlgebraicTopology
open ComplexShape HomologicalComplex NearbyCech NearbyFibre
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u

section Mapped

variable {B : Type*} [Category* B] [Abelian B] (F : B ⥤ AddCommGrpCat.{u}) [F.Additive]

/-- An additive functor applied to the alternating complex of a cosimplicial object. -/
private def alternatingIso (Y : CosimplicialObject B) :
    (F.mapHomologicalComplex (.up ℤ)).obj
        (((alternatingCofaceMapComplex B).obj Y).extend embeddingUpNat) ≅
      ((alternatingCofaceMapComplex _).obj (((CosimplicialObject.whiskering _ _).obj F).obj Y)).extend
        embeddingUpNat :=
  (mapHomologicalComplexExtendIso F _ embeddingUpNat).symm ≪≫
    (embeddingUpNat.extendFunctor _).mapIso
      ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).app Y)

private theorem alternatingIso_naturality {Y Z : CosimplicialObject B} (f : Y ⟶ Z) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (extendMap ((alternatingCofaceMapComplex B).map f) embeddingUpNat) ≫ (alternatingIso F Z).hom =
      (alternatingIso F Y).hom ≫ extendMap ((alternatingCofaceMapComplex _).map
        (((CosimplicialObject.whiskering _ _).obj F).map f)) embeddingUpNat := by
  have h₁ := mapHomologicalComplexExtendIso_inv_naturality F _ ((alternatingCofaceMapComplex B).map f)
    embeddingUpNat
  have h₂ := congrArg (embeddingUpNat.extendFunctor _).map
    ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

end Mapped

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
  {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

section Complexes

variable {D : RelativeCech p R} {e : P.obj.carrier} (E : RelativeLaurent D e)

/-- The Laurent Čech–Alexander complex of the affine formula. -/
@[expose] def affineLaurentComplex : CochainComplex AddCommGrpCat.{u} ℤ :=
  ((alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
    (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).extend
      embeddingUpNat

/-- The Frobenius of the affine formula. -/
@[expose] def affineLaurentFrobenius : affineLaurentComplex E ⟶ affineLaurentComplex E :=
  extendMap ((alternatingCofaceMapComplex AddCommGrpCat.{u}).map (Functor.whiskerRight E.frob
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}))) embeddingUpNat

end Complexes

variable (x : target P R ⟶ X) {D : RelativeCech p R} {o : P.obj.prism.Orientation}
  (E : RelativeLaurent D o.gen)

/-- The comparison of the two localizations, before passing to sheaf values. -/
@[expose] def laurentToPre : laurentGroups E ⟶ preDiagram x D where
  app a := AddCommGrpCat.ofHom
    (Y := (preDiagram x D).obj a)
    ((laurentFraction x E a).comp (AddEquiv.ulift : ULift.{u+1} (E.rings.obj a) ≃+ _).toAddMonoidHom)
  naturality _ _ θ := by
    apply AddCommGrpCat.ext
    intro y
    exact laurentFraction_natural x E θ y.down

/-- The comparison of the two localizations, as a map of cosimplicial groups. -/
@[expose] def laurentToSheaf : laurentGroups E ⟶ sheafDiagram x D :=
  laurentToPre x E ≫ diagramUnit x D

theorem laurentToSheaf_frob :
    laurentGroupsFrob E ≫ laurentToSheaf x E = laurentToSheaf x E ≫ sheafDiagramFrob x D := by
  unfold laurentToSheaf
  rw [Category.assoc, ← diagramUnit_frob, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (NatTrans.ext (funext fun a => AddCommGrpCat.ext fun y => ?_))
  exact laurentFraction_frob x E a y.down

private theorem exactMod_iso {G H H' : AddCommGrpCat.{u}} (m : ℕ) (g : G ⟶ H) (e : H ⟶ H') [IsIso e]
    (h : exactMod m g) : exactMod m (g ≫ e) := by
  have hi (z : H') : e (inv e z) = z := by
    rw [← AddCommGrpCat.comp_apply, IsIso.inv_hom_id]
    rfl
  have hj (z : H) : inv e (e z) = z := by
    rw [← AddCommGrpCat.comp_apply, IsIso.hom_inv_id]
    rfl
  refine ⟨fun y => ?_, fun b z hz => ?_, fun b hb h0 => ?_⟩
  · obtain ⟨b, z, hz⟩ := h.1 (inv e y)
    refine ⟨b, e z, ?_⟩
    rw [← hi y, hz, map_add, map_nsmul]
    rfl
  · obtain ⟨s, hs, hs'⟩ := h.2.1 b (inv e z) (by
      have h' := congrArg (inv e) hz
      rw [map_add, map_nsmul, map_zero] at h'
      refine Eq.trans ?_ h'
      exact congrArg (· + _) (hj (g b)).symm)
    exact ⟨s, hs, (congrArg e hs').trans (hi z)⟩
  · refine h.2.2 b hb ?_
    have h' := congrArg (inv e) h0
    rw [map_zero] at h'
    exact (hj (g b)).symm.trans h'

theorem laurentToSheaf_exact (r : ℕ) (a : SimplexCategory) :
    exactMod (p.val ^ r) ((laurentToSheaf x E).app a) := by
  have hu := diagramUnit_isIso x D
  have h := laurentFraction_exact x E a r
  refine exactMod_iso _ _ _ ⟨fun y => ?_, fun b z hz => ?_, fun b hb h0 => ?_⟩
  · obtain ⟨b, z, hz⟩ := h.1 y
    exact ⟨ULift.up b, z, hz⟩
  · obtain ⟨s, hs, hs'⟩ := h.2.1 b.down z hz
    exact ⟨ULift.up s, congrArg ULift.up hs, hs'⟩
  · exact congrArg ULift.up (h.2.2 b.down (congrArg ULift.down hb) h0)

/-- The map from the lifted affine complex to the localized complex of the structure sheaf. -/
def laurentComparison : (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).obj
      (affineLaurentComplex E) ⟶ laurentCechComplex P X (affineModel x) (siteNerve x D) :=
  (alternatingIso AddCommGrpCat.uliftFunctor.{u+1, u} _).hom ≫
    extendMap ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)) embeddingUpNat

theorem laurentComparison_frob :
    (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).map
        (affineLaurentFrobenius E) ≫ laurentComparison x E =
      laurentComparison x E ≫ laurentCechFrobenius P X (affineModel x) (siteNerve x D) := by
  let W := alternatingCofaceMapComplex AddCommGrpCat.{u+1} ⋙ embeddingUpNat.extendFunctor _
  have h₁ := alternatingIso_naturality AddCommGrpCat.uliftFunctor.{u+1, u} (Functor.whiskerRight E.frob
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}))
  have h₂ : W.map (laurentGroupsFrob E) ≫ W.map (laurentToSheaf x E) =
      W.map (laurentToSheaf x E) ≫ W.map (sheafDiagramFrob x D) := by
    rw [← W.map_comp, laurentToSheaf_frob, W.map_comp]
  have h₃ : W.map (sheafDiagramFrob x D) =
      laurentCechFrobenius P X (affineModel x) (siteNerve x D) := W.map_comp _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  rw [h₃]
  exact (Category.assoc _ _ _).symm

theorem quasiIso_laurentComparison (r : ℕ) :
    QuasiIso ((FiniteFixed.reduction (p.val ^ r)).map (laurentComparison x E)) := by
  have h : QuasiIso ((FiniteFixed.reduction (p.val ^ r)).map
      (extendMap ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)) embeddingUpNat)) :=
    quasiIso_mod_extend (p.val ^ r) ((alternatingCofaceMapComplex _).map (laurentToSheaf x E))
      fun i => laurentToSheaf_exact x E r ⦋i⦌
  have e := (FiniteFixed.reduction (p.val ^ r)).map_comp
    (alternatingIso AddCommGrpCat.uliftFunctor.{u+1, u} _).hom
    (extendMap ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)) embeddingUpNat)
  have hi : IsIso ((FiniteFixed.reduction (p.val ^ r)).map
      (alternatingIso AddCommGrpCat.uliftFunctor.{u+1, u} (E.rings ⋙ forget₂ CommRingCat.{u}
        RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).hom) := Functor.map_isIso _ _
  have hq := @quasiIso_of_isIso _ _ _ _ _ _ _ _ hi inferInstance inferInstance
  exact (congrArg (fun f => QuasiIso f) e).mpr ((quasiIso_iff_comp_left (hφ := hq) _ _).mpr h)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Over every bounded oriented prism with bijective
Frobenius, mixed characteristic included, the value of the sheaf-level fixed points on an affine
model over `X` is the finite fixed-point complex of the affine formula. -/
theorem nonempty_affine_value (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    Nonempty (((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj
        (op (affineModel x))).mapDerivedCategory.obj (DerivedCategory.Q.obj (fixedPresheaf P X r)) ≅
      DerivedCategory.Q.obj ((AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).obj
        (finiteFixedPoints (affineLaurentComplex E) (affineLaurentFrobenius E) (p.val ^ r.val)))) := by
  let F := AddCommGrpCat.uliftFunctor.{u+1, u}
  let F' := F.mapHomologicalComplex (.up ℤ)
  let K := affineLaurentComplex E
  let φ := affineLaurentFrobenius E
  let m := p.val ^ r.val
  obtain ⟨a⟩ := nonempty_fixedPresheaf_value P X hp (affineModel x) (siteNerve x D)
    (siteNerve_isNerve x D) r
  have hq := FiniteFixed.quasiIso_finiteMap_of_reduction (F'.map φ)
    (laurentCechFrobenius P X (affineModel x) (siteNerve x D)) (laurentComparison x E)
    (laurentComparison_frob x E) m (quasiIso_laurentComparison x E r.val)
  have hq' := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have hm : F'.map (𝟙 K - φ) = 𝟙 _ - F'.map φ := by
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]
  obtain ⟨b⟩ := nonempty_mapped_cone_iso F (𝟙 K - φ)
  rw [hm] at b
  obtain ⟨c⟩ := nonempty_finiteFibre_iso F (𝟙 K - φ) (𝟙 _ - F'.map φ) b m
  rw [finiteFibre_one_sub, finiteFibre_one_sub] at c
  exact ⟨a ≪≫ (@asIso _ _ _ _ _ hq').symm ≪≫ c.symm ≪≫ F.mapDerivedCategoryFactors.app _⟩

end Masullo.Foundations.PrismaticSite.NearbyLaurent
