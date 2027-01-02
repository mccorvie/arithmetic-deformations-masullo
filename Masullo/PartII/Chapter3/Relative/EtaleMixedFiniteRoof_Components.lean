module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Ordinary
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Paired

/-!
# Change of charts and coefficients on ordinary components
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits AlgebraicGeometry
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift ChartIntersection

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C D : Chart g}
  [Smooth g] [Smooth f] {M N : MixedChart g f} {a b : SimplexCategory} {n r : ℕ+}

open Crystalline DividedPowers AmbientForms AmbientChange
attribute [local instance] CrisNerve.finiteType ambientSmooth

private theorem path (e : M ⟶ N) (θ : a ⟶ b)
    {P : MixedChart g f} {c : SimplexCategory} (d : N ⟶ P) (η : b ⟶ c)
    (z : M ⟶ P) (ζ : a ⟶ c) (he : e ≫ d = z) (hθ : θ ≫ η = ζ)
    (s : ChartSection M.base a.len n) (v : ChartSection N.base b.len n)
    (u : ChartSection P.base c.len r) (hn : r ≤ n)
    (h : v.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ (le_refl n)).toRingHom.comp s.hom)
    (j : u.hom.comp (baseChartMap d.base).toRingHom =
      (baseTruncationMap d.base η hn).toRingHom.comp v.hom)
    (l : u.hom.comp (baseChartMap z.base).toRingHom =
      (baseTruncationMap z.base ζ hn).toRingHom.comp s.hom)
    {k : ℕ} (x : (ordinary M a n s).X k) :
    (ordinaryMap d η v u hn j).f k ((ordinaryMap e θ s v (le_refl n) h).f k x) =
      (ordinaryMap z ζ s u hn l).f k x := by
  subst z ζ
  exact ordinaryMap_comp e θ s v d η u (le_refl n) hn h j l x

variable {W : Chart (fibreStructure f C)} {T : Chart (fibreStructure f D)}

/-- First restricting in the fibre, then changing the base, gives precisely
the ordinary scalar pullback of the single mixed chart arrow. -/
theorem mixed_component (t : C ⟶ D) (θ : a ⟶ b) (hn : r ≤ n)
    (s : ChartSection C a.len n) (v : ChartSection D b.len r)
    (h : v.hom.comp (baseChartMap t).toRingHom = (baseTruncationMap t θ hn).toRingHom.comp s.hom)
    (τ : W ⟶ (transport f t).obj T) (k : ℕ) :
    ((diagram f C a n s).map τ).f k ≫ ((baseChange f θ s v t hn h).app T).f k =
      (ordinaryMap (mixed t τ) θ s v hn h).f k := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine (congrArg (fun y ↦ (ordinaryMap ((transportLift f t).app T) θ s v hn h).f k y)
    (fibreMap_apply f C a n s τ x)).trans ?_
  exact path ((fibreInclusion f C).map τ) (𝟙 a) ((transportLift f t).app T) θ
    (mixed t τ) θ (mixed_factor t τ) (Category.id_comp θ) s s v hn
    (identity_square ((fibreInclusion f C).obj W) a s) h h x

/-- Test of the composite at a cartesian vertex of the two covers. -/
theorem mixed_mate (t : C ⟶ D) (θ : a ⟶ b) (hn : r ≤ n)
    (s : ChartSection C a.len n) (v : ChartSection D b.len r)
    (h : v.hom.comp (baseChartMap t).toRingHom = (baseTruncationMap t θ hn).toRingHom.comp s.hom)
    (τ : W ⟶ (transport f t).obj T)
    (he : IsPullback (Spec.map (mixed t τ).pull) T.U.hom W.U.hom (fibreSourceMap f t)) (k : ℕ) :
    IsIso (mate (baseTruncationMap t θ hn).toRingHom
      (((diagram f C a n s).map τ).f k ≫ ((baseChange f θ s v t hn h).app T).f k)) := by
  erw [mixed_component t θ hn s v h τ k]
  exact ordinary_mate (mixed t τ) θ hn s v h he k

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
