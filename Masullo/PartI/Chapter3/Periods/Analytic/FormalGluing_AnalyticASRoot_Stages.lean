module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Cover

/-!
# The completed integral functions on the explicit pro-étale cover

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3; BMS §5. Let `K` be a tower of finite
étale algebras over the ring of an affinoid `D`, with limit ring `T` (`LimitRing`), and let `B` be a
finite étale algebra over a level `Bₘ`. Let `U` be a `T`-algebra identified with `T ⊗ B`.

* `groundStages`: the integral functions on the levels of the tower exhibit `T⁺` as their completed
  colimit.
* `coverStages`: the integral functions on the levels of the explicit cover `coverObject K m B`
  exhibit the integral closure of `T⁺` in `U` as their completed colimit.
* `coverStages_base`: the pullback along the projection `coverMap K m B` of the cover is the structure
  map `T → U`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.LocalizedTower (StageMaps)
open KummerCircle AnalyticCover
open scoped TensorProduct

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] {K : RingTower D} {p : ℕ}
  {T : Type} [CommRing T] (I : LimitRing K p T)

private theorem paste {C : Type*} [Category* C] {a a' b b' c c' : C} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'} (H : f ≫ u' = u ≫ g)
    (H' : g ≫ v' = v ≫ h) : f ≫ u' ≫ v' = (u ≫ v) ≫ h := by
  rw [← Category.assoc, H, Category.assoc, H', Category.assoc]

private theorem paste_leg {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E) {x y : E}
    {a b c : C} {q : x ⟶ y} {l : y ⟶ F.obj b} {l' : y ⟶ F.obj c} {r : x ⟶ F.obj a} {u : a ⟶ b}
    {v : b ⟶ c} (H : q ≫ l = r ≫ F.map u) (H' : l ≫ F.map v = l') :
    q ≫ l' = r ≫ F.map (u ≫ v) := by
  rw [← H', ← Category.assoc, H, Category.assoc, F.map_comp]

private theorem map_square {C : Type*} [Category* C] (F : ℕᵒᵖ ⥤ C) {a b b' c : ℕᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c) : F.map f ≫ F.map g = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (Subsingleton.elim _ _)

private theorem map_op_comp {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{0}) {a b c : C}
    (u : a ⟶ b) (v : b ⟶ c) (x : F.obj (op c)) :
    F.map (u ≫ v).op x = F.map u.op (F.map v.op x) := by
  rw [op_comp, F.map_comp]
  rfl

namespace LimitRing

section Ground

/-- The map from the integral elements of a level to those of the limit. -/
@[expose] def intoPlus (n : ℕ) : integralPart D (K.level n) →+* I.plus :=
  (I.into n).restrict _ _ (I.into_mem n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The integral functions on the levels
of the tower exhibit the integral elements of the limit ring as their completed colimit. -/
@[expose] def groundStages :
    letI := AnalyticEtale.finiteLimits (test_noetherian D)
    StageMaps (S := analyticData D.space (test_noetherian D)) (Y := K.limitSpace)
      (towerStages K.spaces) (analyticPlus D.space) p I.plus :=
  letI := AnalyticEtale.finiteLimits (test_noetherian D)
  { map n := (I.intoPlus n).comp (plusCoord D (K.level n)).toRingHom
    step {m n} g x := by
      have h := plusCoord_natural (K.levelHom (leOfHom g)) x
      have h' : (analyticPlus D.space).map (K.spaces.map g.op).op x =
          (analyticPlus D.space).map (algebraArrow D (K.levelHom (leOfHom g))).op x :=
        congrArg (fun f ↦ (analyticPlus D.space).map (Quiver.Hom.op f) x)
          (spaceMap_eq K (leOfHom g))
      refine (congrArg (fun y ↦ I.intoPlus n (plusCoord D (K.level n) y)) h').trans
        ((congrArg (I.intoPlus n) h).trans (Subtype.ext ?_))
      exact I.into_step (leOfHom g) (plusCoord D (K.level m) x).val
    injective n := fun x y h ↦ (plusCoord D (K.level n)).injective
      (Subtype.ext (I.into_injective n (congrArg Subtype.val h)))
    dvd n k x := by
      rintro ⟨w, hw⟩
      have h := dvd_of_map I.isUnit (I.into n) I.plus (fun x ↦ (I.into_mem_iff n x).mp) k
        (plusCoord D (K.level n) x) w (congrArg Subtype.val hw)
      have h' := map_dvd (plusCoord D (K.level n)).symm h
      rw [map_pow, map_natCast] at h'
      exact h'.trans (dvd_of_eq ((plusCoord D (K.level n)).symm_apply_apply x))
    dense w := by
      obtain ⟨n, x, v, hv, h⟩ := I.approx 1 w.val
      rw [pow_one] at h
      have hx : I.into n x ∈ I.plus := by
        rw [← sub_sub_cancel w.val (I.into n x), h]
        exact sub_mem w.property (mul_mem (natCast_mem _ p) hv)
      refine ⟨n, (plusCoord D (K.level n)).symm ⟨x, (I.into_mem_iff n x).mp hx⟩, ⟨v, hv⟩, ?_⟩
      refine Subtype.ext (Eq.trans ?_ h)
      exact congrArg (fun y : integralPart D (K.level n) ↦ w.val - I.into n y.val)
        ((plusCoord D (K.level n)).apply_symm_apply _) }

end Ground

section Cover
variable {m : ℕ} [Algebra (K.level m) T]
  {B : Type} [CommRing B] [Algebra (K.level m) B] {U : Type} [CommRing U] [Algebra T U]
  (e : T ⊗[K.level m] B ≃ₐ[T] U) [Module.Finite (K.level m) B] [Algebra.Etale (K.level m) B]

/-- The map from the integral elements of a level of the cover to those of `U`. -/
@[expose] def coverIntoPlus (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) : integralPart D (CoverRing K m B k) →+* I.coverPlus U :=
  (I.coverInto e hT k).restrict _ _ fun x ↦ (I.coverInto_mem_iff e hT k x).mpr

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The integral functions on the levels
of the explicit cover given by `B` exhibit the integral elements of `U = T ⊗ B` as their completed
colimit. -/
@[expose] def coverStages (hT : algebraMap (K.level m) T = I.into m) :
    letI := AnalyticEtale.finiteLimits (test_noetherian D)
    StageMaps (S := analyticData D.space (test_noetherian D)) (Y := coverObject K m B)
      (towerStages (coverSpaces K m B)) (analyticPlus D.space) p (I.coverPlus U) :=
  letI := AnalyticEtale.finiteLimits (test_noetherian D)
  { map k := (I.coverIntoPlus e hT k).comp (plusCoord D (CoverRing K m B k)).toRingHom
    step {k l} g x := (congrArg (I.coverIntoPlus e hT l)
      (plusCoord_natural (coverStep K m B (leOfHom g)) x)).trans
        (Subtype.ext (I.coverInto_step e hT (leOfHom g) (plusCoord D (CoverRing K m B k) x).val))
    injective k := fun x y h ↦ (plusCoord D (CoverRing K m B k)).injective
      (Subtype.ext (I.coverInto_injective e hT k (congrArg Subtype.val h)))
    dvd n k x := by
      rintro ⟨w, hw⟩
      have h := dvd_of_map I.isUnit (I.coverInto e hT n) (I.coverPlus U)
        (fun x ↦ (I.coverInto_mem_iff e hT n x).mp) k
        (plusCoord D (CoverRing K m B n) x) w (congrArg Subtype.val hw)
      have h' := map_dvd (plusCoord D (CoverRing K m B n)).symm h
      rw [map_pow, map_natCast] at h'
      exact h'.trans (dvd_of_eq ((plusCoord D (CoverRing K m B n)).symm_apply_apply x))
    dense u := by
      obtain ⟨k, x, w, h⟩ := I.cover_dense e hT u
      refine ⟨k, (plusCoord D (CoverRing K m B k)).symm x, w, Subtype.ext (Eq.trans ?_ h)⟩
      exact congrArg (fun y : integralPart D (CoverRing K m B k) ↦
        u.val - I.coverInto e hT k y.val) ((plusCoord D (CoverRing K m B k)).apply_symm_apply x) }

variable (U) in
/-- The structure map on integral elements. -/
@[expose] def basePlus : I.plus →+* I.coverPlus U :=
  (algebraMap T U).restrict _ _ fun _ ↦ I.algebraMap_mem_coverPlus

variable (K m B) in
/-- The projection of the explicit cover on the levels of the two towers. -/
@[expose] def coverTransition : coverSpaces K m B ⟶ K.spaces where
  app k := levelProjection K m B k.unop ≫ K.spaces.map (homOfLE (Nat.le_add_left k.unop m)).op
  naturality _ j f := by
    exact paste (levelProjection_step K m B f) (map_square K.spaces _ _ _ _)

/-- The projection of the explicit cover is described on the levels by `coverTransition`. -/
theorem coverMap_represents :
    (towerStages (coverSpaces K m B)).Represents (towerStages K.spaces) (coverMap K m B).hom
      (coverTransition K m B) := by
  intro k
  have h := paste_leg (ν_X D.space (test_noetherian D)) (coverMap_leg K m B k.unop)
    (proLeg_step (test_noetherian D) K.spaces K.spaces_transition (Nat.le_add_left k.unop m))
  exact congrArg (fun f ↦ (objects (analyticData D.space (test_noetherian D))).ι.map f) h

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Compatibility with the base.** On
integral functions the pullback along the projection of the explicit cover is the structure map from
`T` to `U`. -/
theorem coverStages_base (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ)
    (x : (analyticPlus D.space).obj (op (K.spaces.obj (op k)))) :
    letI := AnalyticEtale.finiteLimits (test_noetherian D)
    (I.coverStages e hT).map k ((analyticPlus D.space).map ((coverTransition K m B).app (op k)).op x) =
      I.basePlus U (I.groundStages.map k x) := by
  let := AnalyticEtale.finiteLimits (test_noetherian D)
  let y := (analyticPlus D.space).map (K.spaces.map (homOfLE (Nat.le_add_left k m)).op).op x
  have h₁ : (I.coverStages e hT).map k
      ((analyticPlus D.space).map ((coverTransition K m B).app (op k)).op x) =
        (I.coverStages e hT).map k ((analyticPlus D.space).map (levelProjection K m B k).op y) :=
    congrArg _ (map_op_comp (analyticPlus D.space) (levelProjection K m B k) _ x)
  have h₂ : ((I.coverStages e hT).map k
      ((analyticPlus D.space).map (levelProjection K m B k).op y)).val =
        algebraMap T U (I.groundStages.map (m + k) y).val :=
    (congrArg (fun z ↦ I.coverInto e hT k z.val)
      (plusCoord_natural (S := StepRing K m k) (coverLeft K m B k) y)).trans
        (I.coverInto_left e hT k (plusCoord D (K.level (m + k)) y).val)
  have h₃ : I.groundStages.map (m + k) y = I.groundStages.map k x :=
    I.groundStages.step (homOfLE (Nat.le_add_left k m)) x
  exact h₁.trans (Subtype.ext (h₂.trans (congrArg (fun z : I.plus ↦ algebraMap T U z.val) h₃)))

end Cover
end LimitRing

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
