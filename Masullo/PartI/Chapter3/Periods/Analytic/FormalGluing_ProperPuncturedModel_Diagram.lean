module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains

/-!
# The cochain augmentation on ordered intersections

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Keep the entire cosimplicial
restriction map before taking the alternating total. Projection onto a tuple
followed by any affine refinement computes ordinary restriction along the map
from the punctured completion.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants ProperPunctured Support
attribute [local instance] AffineCris.cochainSigns

variable (p : ℕ)

/-- Completion followed by localization. -/
@[expose] def punctured : CommRingCat.{0} ⥤ CommRingCat.{0} := completion p ⋙ away p

/-- The map on functions defining the punctured completion. -/
@[expose] def toPunctured : 𝟭 _ ⟶ punctured p :=
  toAway p ≫ Functor.whiskerRight (unit p) (away p)

section Diagram
variable (m : ℕ) {R : CommRingCat.{0}} {X G : Scheme.{0}}
  {D : SimplexCategory ⥤ CommRingCat.{0}}
  (a : (Functor.const SimplexCategory).obj (op X) ⟶ spectra D)
  {f : X ⟶ Spec R} {j : G ⟶ X} {l : G ⟶ Spec ((away p).obj R)}

/-- The augmented diagram of spectra of the punctured completions. -/
@[expose] def legs (h : IsPullback j l f (Spec.map ((toAway p).app R))) :
    (Functor.const SimplexCategory).obj (op G) ⟶ spectra (D ⋙ punctured p) :=
  fibreAug a (toAway p) h (ArcSupport.epi p R) (away_pushout p) ≫
    Functor.whiskerRight (Functor.whiskerLeft D (Functor.whiskerRight (unit p) (away p)))
      (opOp _ ⋙ Scheme.Spec.op)

/-- The restriction on cochains, including every face and degeneracy. -/
@[expose] def augmentation (h : IsPullback j l f (Spec.map ((toAway p).app R))) :
    (Functor.const SimplexCategory).obj ((sections m).obj (op G)) ⟶
      (D ⋙ completion p) ⋙ away p ⋙ etale m :=
  cechAug (legs p a h) (sections m)

/-- The total of this very augmentation is the comparison of the proper model. -/
theorem augmentation_total (h : IsPullback j l f (Spec.map ((toAway p).app R))) :
    totalAugmentation (augmentation p m a h) = restrictGeneric p m a h := by
  symm
  refine (totalAugmentation_naturality
    (cechAug (fibreAug a (toAway p) h (ArcSupport.epi p R) (away_pushout p)) (sections m))
    (augmentation p m a h) (𝟙 _) (Functor.whiskerRight (Functor.whiskerLeft D (unit p))
      (away p ⋙ etale m)) ?_).trans (Category.id_comp _)
  refine NatTrans.ext (funext fun n ↦ ?_)
  exact ((sections m).map_comp _ _).symm.trans (Category.id_comp _).symm

/-- Each leg lies over its original integral simplex. -/
theorem legs_over (h : IsPullback j l f (Spec.map ((toAway p).app R))) (n : SimplexCategory) :
    ((legs p a h).app n).unop ≫ j =
      Spec.map ((toPunctured p).app (D.obj n)) ≫ (a.app n).unop := by
  let r := (away p).map ((unit p).app (D.obj n))
  let v := (toAway p).app (D.obj n)
  have w := (fibre_cartesian a (toAway p) h (ArcSupport.epi p R) (away_pushout p) n).w
  exact (Category.assoc (Spec.map r) _ _).trans ((congrArg (Spec.map r ≫ ·) w.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (a.app n).unop) (Spec.map_comp v r).symm)))

/-- Uniqueness over the integral model identifies restriction on every affine
refinement, without a choice of presentation for the generic ring. -/
theorem restrict_leg (h : IsPullback j l f (Spec.map ((toAway p).app R)))
    {n : SimplexCategory} {S : CommRingCat.{0}} (r : D.obj n ⟶ S)
    (u : Spec ((punctured p).obj S) ⟶ G)
    (hu : u ≫ j = Spec.map ((toPunctured p).app S) ≫ Spec.map r ≫ (a.app n).unop) :
    (augmentation p m a h).app n ≫ (etale m).map ((punctured p).map r) =
      (sections m).map u.op := by
  have := ArcSupport.epi p R
  have : Mono j := h.mono_fst_of_mono
    (inferInstanceAs (Mono (Scheme.Spec.map ((toAway p).app R).op)))
  have w : Spec.map ((punctured p).map r) ≫ ((legs p a h).app n).unop = u := by
    apply (cancel_mono j).mp
    let q := Spec.map ((punctured p).map r)
    have he : q ≫ Spec.map ((toPunctured p).app (D.obj n)) =
        Spec.map ((toPunctured p).app S) ≫ Spec.map r :=
      (Spec.map_comp _ ((punctured p).map r)).symm.trans
        ((congrArg Spec.map ((toPunctured p).naturality r).symm).trans
          (Spec.map_comp r ((toPunctured p).app S)))
    refine (Category.assoc q _ j).trans ((congrArg (q ≫ ·) (legs_over p a h n)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (a.app n).unop) he).trans
      ((Category.assoc _ _ _).trans hu.symm))
  exact ((sections m).map_comp ((legs p a h).app n)
    (Spec.map ((punctured p).map r)).op).symm.trans (congrArg (sections m).map
      (congrArg Quiver.Hom.op w))

end Diagram

section Tuples
variable {R S : CommRingCat.{0}} {X : Scheme.{0}} (U : Scheme.OpenCover.{0} X)
  [Finite U.I₀] [∀ i, IsAffine (U.X i)] (f : X ⟶ Spec R) [IsSeparated f]
  {n : SimplexCategory} (t : Fin (n.len + 1) → U.I₀)
  (v : Spec S ⟶ X)

/-- Project to an ordered intersection, then restrict to an affine over that open. -/
def projection (hv : Set.range v ⊆ (intersection U t : Set X)) : (chartRings U).obj n ⟶ S :=
  tupleRingMap U t ≫ Spec.preimage (IsOpenImmersion.lift (intersection U t).ι v
    (by rw [Scheme.Opens.range_ι]; exact hv) ≫ (intersection U t).toScheme.toSpecΓ)

/-- The composite with the original level augmentation recovers the given map. -/
theorem projection_over (hv : Set.range v ⊆ (intersection U t : Set X)) :
    Spec.map (projection U t v hv) ≫ ((chartAug U f).app n).unop = v := by
  let w := IsOpenImmersion.lift (intersection U t).ι v (by rw [Scheme.Opens.range_ι]; exact hv)
  let q := w ≫ (intersection U t).toScheme.toSpecΓ
  have he : Spec.map (projection U t v hv) = q ≫ Spec.map (tupleRingMap U t) :=
    (Spec.map_comp _ (Spec.preimage q)).trans
      (congrArg (· ≫ Spec.map (tupleRingMap U t)) (Spec.map_preimage q))
  refine (congrArg (· ≫ ((chartAug U f).app n).unop) he).trans ?_
  refine (Category.assoc q _ _).trans ((Category.assoc w _ _).trans ?_)
  exact (congrArg (w ≫ ·) (tuple_over U f t)).trans (IsOpenImmersion.lift_fac _ _ _)

variable {G : Scheme.{0}} {j : G ⟶ X} {l : G ⟶ Spec ((away p).obj R)}

/-- Restriction of the augmentation to a tuple, including repeated indices. -/
theorem restrict_tuple (hv : Set.range v ⊆ (intersection U t : Set X))
    (h : IsPullback j l f (Spec.map ((toAway p).app R))) (m : ℕ) (u : Spec ((punctured p).obj S) ⟶ G)
    (hu : u ≫ j = Spec.map ((toPunctured p).app S) ≫ v) :
    (augmentation p m (chartAug U f) h).app n ≫
        (etale m).map ((punctured p).map (projection U t v hv)) = (sections m).map u.op := by
  apply restrict_leg
  exact hu.trans (congrArg (Spec.map ((toPunctured p).app S) ≫ ·) (projection_over U f t v hv).symm)

/-- The actual map to the generic fibre on the punctured ring of each tuple. -/
def tupleLeg (h : IsPullback j l f (Spec.map ((toAway p).app R))) :
    Spec ((punctured p).obj Γ((intersection U t).toScheme, ⊤)) ⟶ G :=
  Spec.map ((punctured p).map (tupleRingMap U t)) ≫ ((legs p (chartAug U f) h).app n).unop

/-- Projection to a single tuple is a map of cochain augmentations. -/
theorem augmentation_tuple (h : IsPullback j l f (Spec.map ((toAway p).app R))) (m : ℕ) :
    (augmentation p m (chartAug U f) h).app n ≫
        (etale m).map ((punctured p).map (tupleRingMap U t)) =
      (sections m).map (tupleLeg p U f t h).op :=
  ((sections m).map_comp ((legs p (chartAug U f) h).app n)
    (Spec.map ((punctured p).map (tupleRingMap U t))).op).symm

end Tuples

end Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel
