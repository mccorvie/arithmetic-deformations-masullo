module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialChange
public import Masullo.PartII.Chapter3.Relative.EtaleMixedTotalChange
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientChange

/-!
# A common comparison complex for mixed charts

Complete II.3.5.2.2, pp. 189–190, GB 5.2.1 and 6.2.1. The tensor powers
give a single complex independent of the lift. On the ring side we pass
back to the chosen nerve, while on the side of forms we evaluate the
one-block presentation on a lift.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof

open CategoryTheory Limits AffineCris PolynomialChange JointForms
open ModuleCat (restrictScalars)
open scoped Simplicial

universe u

local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainSigns ModuleCat.hasLimitsOfShape

section Cech

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  {X Y : Idx ⥤ ModuleCat.{u} R} {U V : Idx ⥤ ModuleCat.{u} S}

private theorem cech_square (f : X ⟶ U ⋙ restrictScalars σ) (g : Y ⟶ V ⋙ restrictScalars σ)
    (i : X ⟶ Y) (j : U ⟶ V)
    (h : ∀ k, i.app k ≫ g.app k = f.app k ≫ (restrictScalars.{u} σ).map (j.app k)) :
    (cechAlexander _).map i ≫ TotalChange.cechMap (restrictScalars.{u} σ) g =
      TotalChange.cechMap (restrictScalars.{u} σ) f ≫
        ((restrictScalars.{u} σ).mapHomologicalComplex upN).map ((cechAlexander _).map j) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply TotalChange.tower_ext (restrictScalars.{u} σ) ((Functor.curry.obj V).obj ⦋q⦌)
  intro k
  let a := (Functor.curry.map i).app ⦋q⦌
  let b := (Functor.curry.map j).app ⦋q⦌
  change (lim.map a ≫ _) ≫ _ =
    ((TotalChange.cechMap (restrictScalars.{u} σ) f).f q ≫ (restrictScalars.{u} σ).map (lim.map b)) ≫ _
  erw [Category.assoc, TotalChange.cechMap_apply, ← Category.assoc, limit.map_π a,
    Category.assoc, h, Category.assoc, ← Functor.map_comp, limit.map_π b, Functor.map_comp,
    ← Category.assoc ((TotalChange.cechMap (restrictScalars.{u} σ) f).f q),
    TotalChange.cechMap_apply, Category.assoc]
  rfl

end Cech

section Presentations

open VerticalForms
variable {A B : DividedPowerRing.{u}} {S : CrisBase A} {U : CrisBase B}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType B U.R]
  {c : BaseMap S U} {P : CrystalPresentation S} {Q : CrystalPresentation U}
  (p : Change c P Q)

local notation "N(" T ")" => HorizontalForms.levels (CrystalPresentation.π T)
  (CrystalPresentation.surjective T)

/-- The Čech–Alexander complex on the chosen site objects, in small modules. -/
@[expose] def alternating (P : CrystalPresentation S) : CochainComplex (ModuleCat.{u} A) ℕ :=
  (cechAlexander _).obj (thickenings P ⋙ rings S)

/-- The total complex of the polynomial nerve, with form degree first. -/
@[expose] def middle (P : CrystalPresentation S) : CochainComplex (ModuleCat.{u} A) ℕ :=
  (totalAlexander _).obj (VerticalTotal.K P)

/-- Evaluation in form degree zero, expressed in the chosen nerve. -/
@[expose] def left (P : CrystalPresentation S) : middle P ⟶ alternating P :=
  HorizontalTotal.projection N(P) ≫
    (cechAlexander _).map (Functor.whiskerRight (toLevels P).inv (rings S))

/-- The comparison to the alternating complex is a quasi-isomorphism. -/
theorem left_quasiIso (P : CrystalPresentation S) : QuasiIso (left P) := by
  let i := (cechAlexander _).mapIso (Functor.isoWhiskerRight (toLevels P) (rings S))
  exact quasiIso_comp _ _ (hφ := HorizontalTotal.projection_quasiIso P.π P.surjective)
    (hφ' := (inferInstance : QuasiIso i.inv))

/-- Semilinear substitution on the alternating complex. -/
@[expose] def alternatingMap : alternating P ⟶ (restrict c.σ).obj (alternating Q) :=
  TotalChange.cechMap (restrictScalars.{u} c.σ) (siteRings p)

/-- Semilinear substitution on the total complex. -/
@[expose] def middleMap : middle P ⟶ (restrict c.σ).obj (middle Q) :=
  TotalChange.map c.σ (powerForms p)

private theorem evaluate_square (i : Idx) :
    ((powerForms p).app i).f 0 ≫ (restrictScalars.{u} c.σ).map
        (((evaluation U).app ((N(Q)).obj i)).f 0) =
      ((evaluation S).app ((N(P)).obj i)).f 0 ≫ (powerRings p).app i := by
  apply word_ext _ 0
  intro m w
  let b := power p (𝟙 i.1)
  exact (congrArg (((evaluation U).app ((N(Q)).obj i)).f 0) (b.levels_word i.2 m w)).trans
    ((evaluation_word _ _ _).trans (congrArg ((powerRings p).app i) (evaluation_word _ m w)).symm)

private theorem ring_square (i : Idx) :
    (rings S).map ((toLevels P).inv.app i) ≫ (siteRings p).app i =
      (powerRings p).app i ≫ (restrictScalars.{u} c.σ).map ((rings U).map ((toLevels Q).inv.app i)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let u := (toLevels P).app i
  let v := ((toLevels Q).inv.app i).hom
  let b := (power p (𝟙 i.1)).level i.2.unop
  exact congrArg (v.toRingHom.comp b) (congrArg (fun f ↦ Cris.Hom.hom f x) u.inv_hom_id)

/-- Paper: Complete II.3.5.2.2, p. 189. The projection to the ring complex
is natural for simultaneous substitution and change of PD base. -/
theorem left_square :
    left P ≫ alternatingMap p = middleMap p ≫ (restrict c.σ).map (left Q) := by
  let i := Functor.whiskerRight (toLevels P).inv (rings S)
  let j := Functor.whiskerRight (toLevels Q).inv (rings U)
  have h := cech_square c.σ (powerRings p) (siteRings p) i j (ring_square p)
  have t := TotalChange.horizontal c.σ (N := N(P)) (M := N(Q)) (powerForms p)
    (powerRings p) (evaluate_square p)
  unfold left alternatingMap middleMap
  erw [Category.assoc, h, ← Category.assoc, ← t, Category.assoc]

/-- The other projection is natural for the same substitution, with target
the limit of the one-block tower. -/
theorem vertical_square :
    VerticalTotal.projection P ≫ p.change =
      middleMap p ≫ (restrict c.σ).map (VerticalTotal.projection Q) := by
  have t := TotalChange.vertical c.σ (P := P) (Q := Q) (powerForms p) p.levels
    (fun k ↦ (oneSlot_forms p k).symm)
  have : PreservesLimitsOfShape ℕᵒᵖ (restrict c.σ) := by
    unfold restrict
    infer_instance
  have e : p.change = TotalChange.towerMap (restrict c.σ) (Y := tower Q) p.levels := by
    apply TotalChange.tower_ext (restrict c.σ) (tower Q)
    intro k
    exact (p.change_apply k).trans
      (TotalChange.towerMap_apply (restrict c.σ) (Y := tower Q) p.levels k).symm
  rw [e]
  exact t.symm

end Presentations

section

private theorem paste {V W : Type*} [Category* V] [Category* W] (F : W ⥤ V)
    {A B C : V} {D E H : W} {i : A ⟶ B} {j : B ⟶ C} {u : D ⟶ E} {v : E ⟶ H}
    {x : A ⟶ F.obj D} {y : B ⟶ F.obj E} {z : C ⟶ F.obj H}
    (h : i ≫ y = x ≫ F.map u) (g : j ≫ z = y ≫ F.map v) :
    (i ≫ j) ≫ z = x ≫ F.map (u ≫ v) := by
  rw [Category.assoc, g, ← Category.assoc, h, Category.assoc, F.map_comp]

end

section Charts

open AlgebraicGeometry Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift
open AmbientForms (polynomial polynomialForms)

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  {M M₁ : MixedChart g f} {a a₁ : SimplexCategory} {n n₁ : ℕ+}

attribute [local instance] CrisNerve.finiteType

/-- Paper: Complete II.3.5.2.2, p. 189. Project onto the one-block complex
and evaluate the polynomial variables on the chosen affine lift. -/
@[expose] def right (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)
    (s : ChartSection M.base a.len n) :
    middle (polynomial M a n) ⟶ AmbientChange.ordinary M a n s :=
  VerticalTotal.projection (polynomial M a n) ≫ polynomialForms M a n s

/-- Both steps to ordinary forms are quasi-isomorphisms. -/
theorem right_quasiIso (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)
    (s : ChartSection M.base a.len n) : QuasiIso (right M a n s) := by
  exact quasiIso_comp _ _ (hφ := TotalChange.polynomial_vertical_quasiIso M a n)
    (hφ' := AmbientForms.polynomialForms_quasiIso M a n s)

/-- Paper: Complete II.3.5.2.2, p. 190. The map on ordinary forms in
the comparison square is pullback along the actual affine lift map. -/
theorem right_square (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (s : ChartSection M.base a.len n) (v : ChartSection M₁.base a₁.len n₁)
    (h : v.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    right M a n s ≫ AmbientChange.ordinaryMap e θ s v hn h =
      middleMap (block e θ hn) ≫ (restrict (PolynomialChange.baseMap e θ hn).σ).map (right M₁ a₁ n₁ v) := by
  have w := AmbientChange.polynomialForms_square e θ s v (PolynomialChange.baseMap e θ hn) (block e θ hn)
    hn rfl h (substitute_X e θ hn)
  exact paste (restrict (PolynomialChange.baseMap e θ hn).σ)
    (vertical_square (block e θ hn)) w

end Charts

end Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof
