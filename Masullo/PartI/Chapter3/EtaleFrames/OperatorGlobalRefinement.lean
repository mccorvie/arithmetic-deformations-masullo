module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalComparison

/-!
# Descent after replacing a cover by a diagram of its opens

Paper: Complete I.3.5.3.1, pp. 102–103. The small cover and the diagram on
which coefficients are compared can have different indexing categories.
On a thin site, the comparison square for the opens is automatic.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory Opposite Stacks.DerivedFunctor
open Masullo.Complete.EInfinity.CechLimit.Restriction
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck
attribute [local instance 10000] directSheafify

variable {I J H L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory H] [SmallCategory L]
  {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) t
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "T" i:max => coverDerivedLimit i R

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (U : GrothendieckTopology C) (V : GrothendieckTopology B)
  (φ : C ⥤ B) [φ.IsContinuous U V] [RepresentablyFlat φ]
  (x : I ⥤ Cᵒᵖ) (y : J ⥤ Bᵒᵖ) (w : J ⥤ I) (θ : w ⋙ x ⋙ φ.op ⟶ y)
  (i : H ⥤ I) (j : L ⥤ J) (k : L ⥤ H)
  (z : H ⥤ Cᵒᵖ) (v : L ⥤ Bᵒᵖ) (a : i ⋙ x ⟶ z) (b : j ⋙ y ⟶ v)
  (s : k ⋙ z ⋙ φ.op ⟶ v)

section

private theorem move_eq [Quiver.IsThin Cᵒᵖ] {l m : H ⥤ I} (e : l = m)
    (u : l ⋙ x ⟶ z) (t : m ⋙ x ⟶ z) (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    limitMove ψ l ((moveIndex A x l z u).app Z) = limitMove ψ m ((moveIndex A x m z t).app Z) := by
  subst m
  rw [Subsingleton.elim u t]

private theorem move_square [Quiver.IsThin Cᵒᵖ]
    (e : j ⋙ w = k ⋙ i) (u : j ⋙ w ⋙ x ⟶ k ⋙ z)
    (M : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    limitMove ψ w (refineRows A U w x (w ⋙ x) (𝟙 _) M) ≫
        limitMove ψ j (refineRows A U j (w ⋙ x) (k ⋙ z) u M) =
      limitMove ψ i (refineRows A U i x z a M) ≫
        limitMove ψ k (refineRows A U k z (k ⋙ z) (𝟙 _) M) := by
  let t : (k ⋙ i) ⋙ x ⟶ k ⋙ z := Functor.whiskerLeft k a
  unfold refineRows
  erw [limitMove_comp ψ x w _ (𝟙 _) j _ u u (fun _ => Subsingleton.elim _ _),
    limitMove_comp ψ x i _ a k _ (𝟙 _) t (fun _ => Subsingleton.elim _ _)]
  exact move_eq ψ x _ e u t _

end

/-- Descent over a diagram with a retraction onto the covering poset. -/
@[expose] def readRefinement
    (hx : PreservesFiniteLimits (x.lan : (I ⥤ ModuleCat.{1} A) ⥤ (Cᵒᵖ ⥤ ModuleCat.{1} A)))
    (lx : ∀ F : Sheaf U (ModuleCat.{1} A), IsIso (limit.pre F.obj x))
    [IsIso a] (d : Retraction i)
    (M : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    (D (ModuleCat.restrictScalars.{1} ψ.toRingHom)).obj ((RΓ U A).obj M) ≅
      (T H).obj ((D (E H)).obj ((sectionsOn A U z).obj M)) :=
  have := derived_pull_inv_of_retraction R d ((D (E I)).obj ((sectionsOn A U x).obj M))
  have := refineRows_isIso i x z a M
  have : IsIso (limitMove ψ i (refineRows A U i x z a M)) := by
    unfold limitMove
    infer_instance
  readCover ψ U x hx lx M ≪≫ asIso (limitMove ψ i (refineRows A U i x z a M))

include θ in
/-- Changing the site and the covering diagram at once. The map inside the
limit is the restriction of the actual coefficient map on the new opens. -/
theorem readRefinement_change
    (hx : PreservesFiniteLimits (x.lan : (I ⥤ ModuleCat.{1} A) ⥤ (Cᵒᵖ ⥤ ModuleCat.{1} A)))
    (lx : ∀ F : Sheaf U (ModuleCat.{1} A), IsIso (limit.pre F.obj x))
    (hy : PreservesFiniteLimits (y.lan : (J ⥤ ModuleCat.{1} A) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A)))
    (ly : ∀ F : Sheaf V (ModuleCat.{1} A), IsIso (limit.pre F.obj y))
    [Quiver.IsThin Cᵒᵖ] [Quiver.IsThin Bᵒᵖ] [IsIso a] [IsIso b]
    (di : Retraction i) (dj : Retraction j) (e : j ⋙ w = k ⋙ i)
    {M : DerivedCategory (Sheaf U (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf V (ModuleCat.{1} A))}
    (f : M ⟶ (derivedPush U V A φ).obj N) :
    (D (ModuleCat.restrictScalars.{1} ψ.toRingHom)).map (sectionsMap U V A φ f) ≫
        (readRefinement ψ V y j v b hy ly dj N).hom =
      (readRefinement ψ U x i z a hx lx di M).hom ≫
        limitMove ψ k (refineRows A U k z (k ⋙ z) (𝟙 _) M ≫
          sectionsAcross U V φ (k ⋙ z) v s f) := by
  let u : j ⋙ w ⋙ x ⟶ k ⋙ z :=
    Functor.whiskerRight (eqToHom e) x ≫ Functor.whiskerLeft k a
  have ha := limitMove_natural ψ j _ _ _ _
    (sectionsAcross_refine φ j (w ⋙ x) y (k ⋙ z) v θ s u b f (fun _ => Subsingleton.elim _ _))
  have hb := move_square ψ U x w i j k z a e u M
  have hc := readCover_change ψ U V φ x w y θ hx lx hy ly f
  simp only [readRefinement, Iso.trans_hom, asIso_hom]
  erw [← Category.assoc, hc]
  simp only [Category.assoc]
  erw [ha, ← Category.assoc (limitMove ψ w _), hb]
  unfold limitMove
  simp only [Category.assoc, Functor.map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
