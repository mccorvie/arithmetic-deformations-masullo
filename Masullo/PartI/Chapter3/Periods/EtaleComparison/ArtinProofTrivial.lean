module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCompactFamily
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAtlas
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRegion
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact

/-!
# Local triviality of the classical elementary fibration

Use a common étale chart in the base and the local product construction
on the projective compactification. Compactness, connectedness and
separation of individual fibres suffice. Then remove the finite étale
boundary using the supported motion of marked points.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry Topology Filter
open Masullo.ADI.Scholze Masullo.Complete.EtaleToClassicalSite
open scoped TauCeti.PointTopology
local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "C(" s ")" => complexPointSpace s
local notation "sp(" x ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom x))
local notation "P(" A ")" => (A →ₐ[ℂ] ℂ)
local notation "aS(" A ")" => Spec.algebraMap ℂ A
local notation "V(" d ")" => (Fin d → ℂ)

section
variable {D B : Scheme.{0}} (p : D ⟶ B) (t : B ⟶ pt)
local notation "π" => pointMap p (t := t) rfl

/-- The smooth submersion argument on the actual projection of point
spaces, without assuming that the base scheme is separated. -/
theorem smooth_products [Smooth p] [IsSeparated p] [Smooth t]
    (ht : ∀ z, T2Space ((π) ⁻¹' {z})) (hc : ∀ z, ConnectedSpace ((π) ⁻¹' {z}))
    (hk : ∀ z, IsCompact ((π) ⁻¹' {z})) : TrivialAround (π) := by
  intro y
  obtain ⟨A,j,a,d,g,hjo,hj,ha,hg⟩ := base_params t y
  obtain ⟨l,hl,el⟩ := affine_chart t j hj
  obtain ⟨b,hb,_,hb₁⟩ := base_coordinates g hg a
  let e := b.lift_openEmbedding hl
  have hla : l a = y := Subtype.ext ((el a).trans ha)
  have he : y ∈ e.source := ⟨a,hb,hla⟩
  have hr : T2Space ((π) ⁻¹' e.source) := by
    apply separated_region p t A j hj
    rintro _ ⟨w,_,rfl⟩
    exact ⟨w,(el w).symm⟩
  have h (x : ((π) ⁻¹' {y})) : ∃ (n : ℕ)
      (c : OpenPartialHomeomorph C(p ≫ t) (V(d) × V(n))),
      x.val ∈ c.source ∧ Adapted (π) e c ∧ RegularChart (p ≫ t) c :=
    relative_atlas p t A j l hl b hj el hb₁ a hb x.val
      ((show (π) x.val = y from x.property).trans hla.symm)
  choose n c h₁ h₂ h₃ using h
  have hv (z : C(p ≫ t)) (hz : (π) z = y) : ∃ i, z ∈ (c i).source := ⟨⟨z,hz⟩,h₁ _⟩
  obtain ⟨u,hu⟩ := submersion_trivialization (G := fun i => V(n i)) (π) y e c
    (TopCat.Hom.hom _).continuous ht hc he (hk y) h₂ hv
    (fun i j z _ => transition (p ≫ t) (π) e (c i) (c j) (h₂ i) (h₂ j) (h₃ i) (h₃ j) z)
  exact ⟨TopCat.of ((π) ⁻¹' {y}),u,hu⟩

private theorem compact_curve [SmoothOfRelativeDimension 1 p] [GeometricallyIrreducible p]
    [IsProper p] (y : C(t)) :
    T2Space ((π) ⁻¹' {y}) ∧ ConnectedSpace ((π) ⁻¹' {y}) ∧ IsCompact ((π) ⁻¹' {y}) := by
  let f := pullback.snd p y.val
  have := SmoothOfRelativeDimension.smooth 1 f
  have : IrreducibleSpace (pullback p y.val : Scheme) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  have : IsNormal (pullback p y.val) := isNormal_of_smooth_over_field f
  have : IsIntegral (pullback p y.val) := isIntegral_of_irreducibleSpace_of_isReduced _
  have : ConnectedSpace C(f) :=
    { toPreconnectedSpace := preconnected_curve f, toNonempty := nonempty_complexPointSpace f }
  have := t2Space_complexPointSpace f
  have := compactSpace_complexPointSpace f
  obtain ⟨e⟩ := fibre_homeo p t _ f y (.of_hasPullback _ _)
  exact ⟨e.symm.isEmbedding.t2Space,e.surjective.connectedSpace e.continuous,
    isCompact_iff_compactSpace.mpr (e.surjective.compactSpace e.continuous)⟩

end

/-- Smooth projective families with geometrically irreducible curve
fibres are classically locally trivial. -/
theorem compact_families : CompactFamilies := by
  intro D B p t ht hp hpr hg
  have := SmoothOfRelativeDimension.smooth 1 p
  have := isProper_of_isProjectiveMorphism p hpr
  exact smooth_products p t (fun y => (compact_curve p t y).1)
    (fun y => (compact_curve p t y).2.1) (fun y => (compact_curve p t y).2.2)

/-- The projection on complex points of any elementary fibration over
a smooth complex scheme is locally trivial. -/
theorem trivial_families : TrivialFamilies := compact_families.trivial

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
