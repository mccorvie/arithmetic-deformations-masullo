module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeDirect
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Site
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Continuity on formal étale sites via levelwise cartesian squares
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

section Pullbacks

variable {U V Z : FormalEt X} (f : U ⟶ V) (k : Z ⟶ V)
local notation "H" => etale a g

@[expose] def proj (U : FormalEt X) (n : ℕ) : ((H).obj U).obj.level n ⟶ U.obj.level n :=
  (chartProjection a g U).app n

theorem proj_square (U : FormalEt X) (n : ℕ) :
    IsPullback (((H).obj U).hom.app n) (proj a g U n) (g.app n) (U.hom.app n) :=
  (IsPullback.of_hasPullback _ _).flip

theorem proj_natural (n : ℕ) : ((H).map f).left.app n ≫ proj a g V n =
    proj a g U n ≫ f.left.app n := chartMap_fst a g f n

/-- The projection is cartesian on every chart arrow. -/
theorem proj_cartesian (n : ℕ) :
    IsPullback (((H).map f).left.app n) (proj a g U n) (proj a g V n) (f.left.app n) := by
  apply IsPullback.of_right _ (proj_natural a g f n) (proj_square a g V n)
  rw [show ((H).map f).left.app n ≫ ((H).obj V).hom.app n = ((H).obj U).hom.app n from
    congrArg (fun l => l.app n) ((H).map f).w,
    show f.left.app n ≫ V.hom.app n = U.hom.app n from congrArg (fun l => l.app n) f.w]
  exact proj_square a g U n

open Masullo.ADIV.PrimeComparison.LineCohomology

private theorem prod_square :
    IsPullback ((H).map (productFst f k)) ((H).map (productSnd f k))
      ((H).map f) ((H).map k) := by
  have e : (H).map (productFst f k) ≫ (H).map f = (H).map (productSnd f k) ≫ (H).map k := by
    rw [← Functor.map_comp, ← Functor.map_comp, product_comm]
  apply isPullback_of_levels _ _ e
  intro n
  apply IsPullback.of_right _ (congrArg (fun l => l.left.app n) e) (proj_cartesian a g f n).flip
  rw [proj_natural, proj_natural]
  exact (proj_cartesian a g (productSnd f k) n).flip.paste_horiz (product_level f k n)

theorem etale_cover : CoverPreserving (JEt X) (JEt Y) (H) where
  cover_preserve {V W} h := by
    intro y
    obtain ⟨U, l, hl, x, hx⟩ := h (proj a g V 0 y)
    obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback y x hx.symm
    refine ⟨(H).obj U, (H).map l, Sieve.image_mem_functorPushforward _ _ hl,
      (proj_cartesian a g l 0).isoPullback.inv t, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
    exact ht

/-- Formal base change is continuous on the small étale sites,
including when the special fibre has no points. -/
theorem etale_continuous : (H).IsContinuous (JEt X) (JEt Y) := by
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ (etale_cover a g)
  intro M V W x hx U Z T i j f k hf hk h
  let q := prod_square a g f k
  have e := hx (productFst f k) (productSnd f k) hf hk (product_comm f k)
  change M.obj.map ((H).map (productFst f k)).op _ =
    M.obj.map ((H).map (productSnd f k)).op _ at e
  have z := congrArg (M.obj.map (q.lift i j h).op) e
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    q.lift_fst, q.lift_snd] at z
  exact z

end Pullbacks

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
