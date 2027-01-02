module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartIntersection

/-!
# The coefficient pushout on a cartesian mixed chart
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits AlgebraicGeometry
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift ChartIntersection

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C D : Chart g}

/-- The source of the relative smooth morphism changes by pullback. -/
theorem fibre_square (f : X ⟶ Y) (t : C ⟶ D) :
    IsPullback (fibreSourceMap f t) (pullback.snd f D.U.hom) (pullback.snd f C.U.hom)
      (Spec.map t.base.left.unop) := by
  refine IsPullback.of_right ?_ (fibreSourceMap_snd f t) (IsPullback.of_hasPullback f C.U.hom)
  rw [fibreSourceMap_fst, base_w]
  exact IsPullback.of_hasPullback _ _

private theorem spec_pushout {R S B T : CommRingCat.{u}} (σ : R ⟶ S) (u : R ⟶ B) (v : S ⟶ T)
    (p : B ⟶ T) (e : u ≫ p = σ ≫ v)
    (h : IsPullback (Spec.map p) (Spec.map v) (Spec.map u) (Spec.map σ)) :
    IsPushout σ u v p := by
  have he : p.op ≫ u.op = v.op ≫ σ.op := congrArg Quiver.Hom.op e
  exact (IsPullback.of_map Scheme.Spec he h).unop

variable [Smooth g] [Smooth f] {M N : MixedChart g f}
  {a b : SimplexCategory} {n r : ℕ+} (e : M ⟶ N) (θ : a ⟶ b)

/-- Paper: Complete II.3.5.2.2, p. 190. The square of the actual ambient
coordinate rings over compatible sections is a pushout. -/
theorem ambient_pushout
    (hn : r ≤ n) (s : ChartSection M.base a.len n) (v : ChartSection N.base b.len r)
    (h : v.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (he : IsPullback (Spec.map e.pull) N.fibre.U.hom M.fibre.U.hom (fibreSourceMap f e.base)) :
    IsPushout (CommRingCat.ofHom (baseTruncationMap e.base θ hn).toRingHom)
      (CommRingCat.ofHom (chartAmbientStructure M a.len n s).toRingHom)
      (CommRingCat.ofHom (chartAmbientStructure N b.len r v).toRingHom)
      (CommRingCat.ofHom (chartAmbientMap e θ hn s v h).toRingHom) := by
  refine spec_pushout _ _ _ _ (CommRingCat.hom_ext (chartAmbientMap_structure e θ hn s v h)) ?_
  have d : Spec.map (CommRingCat.ofHom (baseTruncationMap e.base θ hn).toRingHom) ≫
      sectionSpec s = sectionSpec v ≫ Spec.map e.base.base.left.unop :=
    (Spec.map_comp _ _).symm.trans
      ((congrArg Spec.map (CommRingCat.hom_ext h.symm)).trans (Spec.map_comp _ _))
  have w : Spec.map (CommRingCat.ofHom (chartAmbientMap e θ hn s v h).toRingHom) ≫
      ambientChartBase M s = ambientChartBase N v ≫
        Spec.map (CommRingCat.ofHom (baseTruncationMap e.base θ hn).toRingHom) :=
    (Spec.map_comp _ _).symm.trans
      ((congrArg Spec.map (CommRingCat.hom_ext (chartAmbientMap_structure e θ hn s v h))).trans
        (Spec.map_comp _ _))
  refine IsPullback.of_right ?_ w (ambientChart_square M s)
  rw [map_fibre e θ hn s v h, d]
  exact (ambientChart_square N v).paste_horiz (he.paste_vert (fibre_square f e.base))

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
