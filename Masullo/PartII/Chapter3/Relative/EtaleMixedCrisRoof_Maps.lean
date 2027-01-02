module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Basis
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialChange_Nerve

/-!
# Maps between presentation nerves on the global crystalline basis
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}

open PolynomialChange JointForms

local notation "Idx" => SimplexCategory × ℕᵒᵖ

variable {W V : Window g U} [Algebra.FiniteType A W.base.R] [Algebra.FiniteType A V.base.R]
  {c : BaseMap W.base V.base} {P : CrystalPresentation W.base} {Q : CrystalPresentation V.base}
  (p : Change c P Q)

/-- The nerve of a window regarded as a diagram on the global site. -/
@[expose] def onBasis (W : Window g U) [Algebra.FiniteType A W.base.R]
    (P : CrystalPresentation W.base) : Idx ⥤ (Object g U)ᵒᵖ :=
  nerve W.base P.π P.surjective ⋙ W.embed.op

/-- Restriction of the presentation induces a map of diagrams on the site. -/
@[expose] def onBasisMap (h : c.σ = RingHom.id A)
    (hj : Spec.map (CommRingCat.ofHom c.closed) ≫ W.j = V.j) : onBasis W P ⟶ onBasis V Q where
  app i := Quiver.Hom.op {
    ring := {
      __ := siteMap p i
      commutes' := fun a ↦ (siteMap_base p i a).trans
        (congrArg (algebraMap A ((thickenings Q).obj i).B) (RingHom.congr_fun h a)) }
    closed := {
      __ := c.closed
      commutes' := fun a ↦ (c.comm a).trans
        (congrArg (algebraMap A V.base.R) (RingHom.congr_fun h a)) }
    pd := siteMap_pd p i
    comm := AlgHom.ext (siteMap_over p i)
    over := by
      change Spec.map (CommRingCat.ofHom c.closed) ≫ (Spec.map (𝟙 _) ≫ W.j) =
        Spec.map (𝟙 _) ≫ V.j
      rw [Spec.map_id, Spec.map_id, Category.id_comp, Category.id_comp, hj] }
  naturality {i j} t := Quiver.Hom.unop_inj (arrow_ext
    (AlgHom.toRingHom_injective (siteMap_natural p t)))

theorem onBasisMap_id {c₀ : BaseMap W.base W.base} (p₀ : Change c₀ P P)
    (h : c₀.σ = RingHom.id A) (hj : Spec.map (CommRingCat.ofHom c₀.closed) ≫ W.j = W.j)
    (hp : ∀ x, p₀.hom x = x) : onBasisMap p₀ h hj = 𝟙 _ :=
  NatTrans.ext (funext fun i ↦ Quiver.Hom.unop_inj
    (arrow_ext (AlgHom.toRingHom_injective (siteMap_id p₀ hp i))))

theorem onBasisMap_comp {T : Window g U} [Algebra.FiniteType A T.base.R]
    {d : BaseMap V.base T.base} {b : BaseMap W.base T.base} {Z : CrystalPresentation T.base}
    (q : Change d Q Z) (r : Change b P Z)
    (h : c.σ = RingHom.id A) (hj : Spec.map (CommRingCat.ofHom c.closed) ≫ W.j = V.j)
    (k : d.σ = RingHom.id A) (kj : Spec.map (CommRingCat.ofHom d.closed) ≫ V.j = T.j)
    (l : b.σ = RingHom.id A) (lj : Spec.map (CommRingCat.ofHom b.closed) ≫ W.j = T.j)
    (hp : ∀ x, q.hom (p.hom x) = r.hom x) :
    onBasisMap p h hj ≫ onBasisMap q k kj = onBasisMap r l lj :=
  NatTrans.ext (funext fun i ↦ Quiver.Hom.unop_inj
    (arrow_ext (AlgHom.toRingHom_injective (siteMap_comp p q r hp i))))

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
