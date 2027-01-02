module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Rational
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# The localized sheaf as a filtered colimit

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 Theorem 9.3. Let `F` be a sheaf of rings
with a global section `s`, and let `F[1/s]` be the sheafification of `U ↦ F(U)[1/s]`.

* `powerMap`: multiplication by `s ^ n` on the additive sheaf of `F`.
* `powerDiagram`: the diagram `F ⟶ F ⟶ F ⟶ ⋯` with all maps equal to multiplication by `s`.
* `powerCocone`, `powerColimit`: the sheaf `F[1/s]` is the colimit of this diagram. The map of the
  `n`-th term takes `x` to `x / s ^ n`.
* `away_derived_zero`: let `H` be a functor which preserves this colimit. If `H` takes
  multiplication by `s` to zero, then `H(F[1/s])` is zero.

No regularity of `s` is assumed.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
open CategoryTheory CategoryTheory.Limits Opposite AnalyticASRoot
open Masullo.Foundations.PrismaticSite.AOmega (additiveSheaf)

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Idx" => (ULift ℕ : Type 1)

variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E}

section Diagram
variable (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj)

/-- Multiplication by the power `s ^ n` of a global section, on the additive sheaf. -/
@[expose] def powerMap (n : ℕ) : additiveSheaf F ⟶ additiveSheaf F where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (s.val U ^ n))
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        change F.obj.obj U at x
        change s.val V ^ n * (F.obj.map f).hom x = (F.obj.map f).hom (s.val U ^ n * x)
        rw [map_mul, map_pow, s.map_val] }

theorem powerMap_apply (n : ℕ) (U : Eᵒᵖ) (x : F.obj.obj U) :
    (show F.obj.obj U from (powerMap F s n).hom.app U x) = s.val U ^ n * x := rfl

theorem powerMap_zero : powerMap F s 0 = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext U x
  change F.obj.obj U at x
  change s.val U ^ 0 * x = x
  rw [pow_zero, one_mul]

theorem powerMap_add (m n : ℕ) : powerMap F s (m + n) = powerMap F s m ≫ powerMap F s n := by
  apply Sheaf.hom_ext
  ext U x
  change F.obj.obj U at x
  change s.val U ^ (m + n) * x = s.val U ^ n * (s.val U ^ m * x)
  rw [pow_add]
  ring

private theorem down_le {i j : Idx} (f : i ⟶ j) : i.down ≤ j.down := by
  have h : i ≤ j := leOfHom f
  exact h

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. The diagram `F ⟶ F ⟶ F ⟶ ⋯` of abelian
sheaves in which all maps are multiplication by `s`. -/
@[expose] def powerDiagram : Idx ⥤ Sheaf J Ab₁ where
  obj _ := additiveSheaf F
  map {i j} _ := powerMap F s (j.down - i.down)
  map_id i := by rw [Nat.sub_self, powerMap_zero]
  map_comp {i j k} f g := by
    have h₁ := down_le f
    have h₂ := down_le g
    rw [← powerMap_add]
    congr 1
    omega

end Diagram

section Presheaf
variable (F : Eᵒᵖ ⥤ CommRingCat.{1}) (s : GlobalSection F)

/-- The inverse of `s ^ n` in the localization. -/
@[expose] def invPower (n : ℕ) (U : Eᵒᵖ) : Localization.Away (s.val U) :=
  IsLocalization.Away.invSelf (s.val U) ^ n

theorem invPower_mul (n : ℕ) (U : Eᵒᵖ) :
    algebraMap (F.obj U) (Localization.Away (s.val U)) (s.val U) ^ n * invPower F s n U = 1 := by
  rw [invPower, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]

theorem invPower_map (n : ℕ) {U V : Eᵒᵖ} (f : U ⟶ V) :
    awayMap F s f (invPower F s n U) = invPower F s n V := by
  have h := congrArg (awayMap F s f) (invPower_mul F s n U)
  rw [map_mul, map_pow, awayMap_algebraMap, s.map_val, map_one] at h
  calc _ = (algebraMap _ _ (s.val V) ^ n * invPower F s n V) * awayMap F s f (invPower F s n U) := by
        rw [invPower_mul, one_mul]
    _ = (algebraMap _ _ (s.val V) ^ n * awayMap F s f (invPower F s n U)) * invPower F s n V := by
        ring
    _ = _ := by rw [h, one_mul]

/-- The presheaf of abelian groups `U ↦ F(U)[1/s]`. -/
@[expose] def awayAdditive : Eᵒᵖ ⥤ Ab₁ :=
  awayPresheaf F s ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

end Presheaf

section Cocone
variable (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj)

/-- The element `x / s ^ n` of the localization. -/
@[expose] def quotientHom (n : ℕ) (U : Eᵒᵖ) :
    F.obj.obj U →+ Localization.Away (s.val U) :=
  (AddMonoidHom.mulRight (invPower F.obj s n U)).comp
    (algebraMap (F.obj.obj U) (Localization.Away (s.val U))).toAddMonoidHom

theorem quotientHom_apply (n : ℕ) (U : Eᵒᵖ) (x : F.obj.obj U) :
    quotientHom F s n U x = algebraMap _ _ x * invPower F.obj s n U := rfl

theorem quotientHom_mul (n m : ℕ) (U : Eᵒᵖ) (x : F.obj.obj U) :
    quotientHom F s (n + m) U (s.val U ^ m * x) = quotientHom F s n U x := by
  rw [quotientHom_apply, quotientHom_apply, map_mul, map_pow]
  have h : invPower F.obj s (n + m) U = invPower F.obj s n U * invPower F.obj s m U := pow_add _ _ _
  rw [h]
  calc _ = (algebraMap (F.obj.obj U) (Localization.Away (s.val U)) (s.val U) ^ m *
        invPower F.obj s m U) * (algebraMap _ _ x * invPower F.obj s n U) := by ring
    _ = _ := by rw [invPower_mul, one_mul]

/-- The maps `x ↦ x / s ^ n` to the localized presheaf. -/
@[expose] def presheafCocone :
    Cocone (powerDiagram F s ⋙ sheafToPresheaf J Ab₁) where
  pt := awayAdditive F.obj s
  ι :=
    { app := fun i ↦
        { app := fun U ↦ AddCommGrpCat.ofHom (quotientHom F s i.down U)
          naturality := by
            intro U V f
            apply ConcreteCategory.hom_ext
            intro x
            change F.obj.obj U at x
            change algebraMap _ _ ((F.obj.map f).hom x) * invPower F.obj s i.down V =
              awayMap F.obj s f (algebraMap _ _ x * invPower F.obj s i.down U)
            rw [map_mul, awayMap_algebraMap, invPower_map] }
      naturality := by
        intro i j f
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro x
        change F.obj.obj U at x
        have h : j.down = i.down + (j.down - i.down) := by
          have h₁ := down_le f
          omega
        change quotientHom F s j.down U (s.val U ^ (j.down - i.down) * x) =
          quotientHom F s i.down U x
        have e := quotientHom_mul F s i.down (j.down - i.down) U x
        rwa [← h] at e }

/-- The elements of a localization are the classes `x / s ^ n`. -/
private theorem exists_quotient (U : Eᵒᵖ) (z : Localization.Away (s.val U)) :
    ∃ (n : ℕ) (x : F.obj.obj U), quotientHom F s n U x = z := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (s.val U) z
  refine ⟨n, x, ?_⟩
  rw [quotientHom_apply, ← hx, mul_assoc]
  exact (congrArg (z * ·) (invPower_mul F.obj s n U)).trans (mul_one z)

/-- An element `x / s ^ n` is zero exactly if a power of `s` kills `x`. -/
private theorem quotient_zero (n : ℕ) (U : Eᵒᵖ) (x : F.obj.obj U) (h : quotientHom F s n U x = 0) :
    ∃ m : ℕ, s.val U ^ m * x = 0 := by
  have h₀ : algebraMap (F.obj.obj U) (Localization.Away (s.val U)) x = 0 := by
    have e := congrArg (· * algebraMap (F.obj.obj U) (Localization.Away (s.val U)) (s.val U) ^ n) h
    simp only [zero_mul, quotientHom_apply, mul_assoc] at e
    rwa [mul_comm (invPower F.obj s n U), invPower_mul, mul_one] at e
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (s.val U)) _ x).mp h₀
  exact ⟨m, hm⟩

private theorem sections_colimit (U : Eᵒᵖ) : Nonempty (IsColimit
    (((evaluation _ Ab₁).obj U).mapCocone (presheafCocone F s))) := by
  have : ReflectsColimitsOfShape Idx (forget Ab₁) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget Ab₁) ?_⟩
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro z
    obtain ⟨n, x, hx⟩ := exists_quotient F s U z
    exact ⟨ULift.up n, x, hx.symm⟩
  · rintro ⟨i⟩ ⟨j⟩ x y h
    change F.obj.obj U at x y
    change quotientHom F s i U x = quotientHom F s j U y at h
    have h' : quotientHom F s (i + j) U (s.val U ^ j * x - s.val U ^ i * y) = 0 := by
      rw [map_sub, quotientHom_mul, add_comm i j, quotientHom_mul, h, sub_self]
    obtain ⟨m, hm⟩ := quotient_zero F s _ U _ h'
    refine ⟨ULift.up (i + j + m), homOfLE (ULift.down_le.mp ?_), homOfLE (ULift.down_le.mp ?_), ?_⟩
    · change i ≤ i + j + m; omega
    · change j ≤ i + j + m; omega
    · change s.val U ^ (i + j + m - i) * x = s.val U ^ (i + j + m - j) * y
      have e₁ : i + j + m - i = m + j := by omega
      have e₂ : i + j + m - j = m + i := by omega
      rw [e₁, e₂, pow_add, pow_add, mul_assoc, mul_assoc]
      rw [mul_sub] at hm
      exact sub_eq_zero.mp hm

/-- The localized presheaf is the colimit of the presheaves in the diagram. -/
theorem presheafColimit : Nonempty (IsColimit (presheafCocone F s)) :=
  ⟨evaluationJointlyReflectsColimits _ fun U ↦ (sections_colimit F s U).some⟩

variable [HasSheafify J CommRingCat.{1}]

/-- The map from the localized presheaf to the additive sheaf of `F[1/s]`. -/
@[expose] def awayUnit : awayAdditive F.obj s ⟶ (additiveSheaf (awaySheaf F s)).obj :=
  Functor.whiskerRight (awayToSheaf F s) (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

theorem awayUnit_apply (U : Eᵒᵖ) (x : Localization.Away (s.val U)) :
    (show (awaySheaf F s).obj.obj U from (awayUnit F s).app U x) =
      ((awayToSheaf F s).app U).hom x := rfl

/-- A map of presheaves of rings which is locally bijective is so on the additive groups. -/
private theorem additive_bijective {P Q : Eᵒᵖ ⥤ CommRingCat.{1}} (α : P ⟶ Q)
    (hi : Presheaf.IsLocallyInjective J α) (hs : Presheaf.IsLocallySurjective J α) :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight α
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)) ∧
      Presheaf.IsLocallySurjective J (Functor.whiskerRight α
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)) :=
  ⟨⟨fun {_} x y h ↦ J.superset_covering (fun _ _ hf ↦ hf) (Presheaf.equalizerSieve_mem J α x y h)⟩,
    ⟨fun {_} z ↦ J.superset_covering (fun _ _ hf ↦ hf) (Presheaf.imageSieve_mem J α z)⟩⟩

/-- Maps from `U ↦ F(U)[1/s]` to abelian sheaves factor uniquely through `F[1/s]`. -/
theorem awayUnit_local [J.WEqualsLocallyBijective CommRingCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}] : J.W (awayUnit F s) := by
  have hi : Presheaf.IsLocallyInjective J (awayToSheaf F s) :=
    Presheaf.isLocallyInjective_toSheafify' _ _
  have hs : Presheaf.IsLocallySurjective J (awayToSheaf F s) :=
    Presheaf.isLocallySurjective_toSheafify' _ _
  exact (J.W_iff_isLocallyBijective _).mpr (additive_bijective (awayToSheaf F s) hi hs)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. The maps `x ↦ x / s ^ n` from the terms of the
diagram to the additive sheaf of `F[1/s]`. -/
@[expose] def powerCocone : Cocone (powerDiagram F s) where
  pt := additiveSheaf (awaySheaf F s)
  ι :=
    { app := fun i ↦ ⟨(presheafCocone F s).ι.app i ≫ awayUnit F s⟩
      naturality := by
        intro i j f
        apply Sheaf.hom_ext
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ awayUnit F s)
          ((presheafCocone F s).w f)).trans (Category.comp_id _).symm) }

/-- The first map of the cocone is the localization map. -/
theorem powerCocone_zero (U : Eᵒᵖ) (x : F.obj.obj U) :
    (show (awaySheaf F s).obj.obj U from ((powerCocone F s).ι.app (ULift.up 0)).hom.app U x) =
      ((toAwaySheaf F s).hom.app U).hom x := by
  have h : quotientHom F s 0 U x = algebraMap (F.obj.obj U) (Localization.Away (s.val U)) x := by
    rw [quotientHom_apply, invPower, pow_zero, mul_one]
  exact congrArg ((awayToSheaf F s).app U).hom h

/-- The `n`-th map of the cocone takes `x` to the section `x / s ^ n`. -/
theorem powerCocone_mul (n : ℕ) (U : Eᵒᵖ) (x : F.obj.obj U) :
    ((toAwaySheaf F s).hom.app U).hom (s.val U) ^ n *
      (show (awaySheaf F s).obj.obj U from ((powerCocone F s).ι.app (ULift.up n)).hom.app U x) =
      ((toAwaySheaf F s).hom.app U).hom x := by
  let u : Localization.Away (s.val U) →+* (awaySheaf F s).obj.obj U := ((awayToSheaf F s).app U).hom
  let i := algebraMap (F.obj.obj U) (Localization.Away (s.val U))
  change u (i (s.val U)) ^ n * u (i x * invPower F.obj s n U) = u (i x)
  rw [← map_pow, ← map_mul, mul_left_comm, invPower_mul, mul_one]

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5; Sch1 Theorem 9.3. **The sheaf `F[1/s]` is the
filtered colimit of `F ⟶ F ⟶ F ⟶ ⋯` along multiplication by `s`**, as a sheaf of abelian groups. -/
theorem powerColimit [J.WEqualsLocallyBijective CommRingCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}] : Nonempty (IsColimit (powerCocone F s)) := by
  obtain ⟨hc⟩ := presheafColimit F s
  have hW := awayUnit_local F s
  refine ⟨IsColimit.ofExistsUnique fun t ↦ ?_⟩
  let d : awayAdditive F.obj s ⟶ t.pt.obj := hc.desc ((sheafToPresheaf J Ab₁).mapCocone t)
  have hd (i : Idx) : (presheafCocone F s).ι.app i ≫ d = (t.ι.app i).hom := hc.fac _ i
  have hb := hW t.pt.obj t.pt.property
  obtain ⟨g, hg⟩ := hb.2 d
  have hg : awayUnit F s ≫ g = d := hg
  refine ⟨⟨g⟩, fun i ↦ ?_, fun m hm ↦ ?_⟩
  · apply Sheaf.hom_ext
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans (hd i))
  · apply Sheaf.hom_ext
    refine hb.1 ?_
    change awayUnit F s ≫ m.hom = awayUnit F s ≫ g
    rw [hg]
    refine hc.hom_ext fun i ↦ ?_
    rw [hd]
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k.hom) (hm i))

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(ii). **Every class dies after one
transition.** If a functor to abelian groups preserves the colimit `F[1/s]` of the diagram and takes
multiplication by `s` to zero, it takes `F[1/s]` to zero. -/
theorem away_derived_zero [J.WEqualsLocallyBijective CommRingCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}] (H : Sheaf J Ab₁ ⥤ Ab₁)
    (hp : PreservesColimit (powerDiagram F s) H) (hz : H.map (powerMap F s 1) = 0) :
    IsZero (H.obj (additiveSheaf (awaySheaf F s))) := by
  obtain ⟨hc⟩ := powerColimit F s
  have hH := isColimitOfPreserves H hc
  refine (IsZero.iff_id_eq_zero _).mpr (hH.hom_ext fun i ↦ ?_)
  let j : Idx := ULift.up (i.down + 1)
  let f : i ⟶ j := homOfLE (ULift.down_le.mp (Nat.le_succ i.down))
  have hf : (powerDiagram F s).map f = powerMap F s 1 :=
    congrArg (powerMap F s) (Nat.add_sub_cancel_left i.down 1)
  have h0 : H.map ((powerCocone F s).ι.app i) = 0 := by
    have e : (powerDiagram F s).map f ≫ (powerCocone F s).ι.app j = (powerCocone F s).ι.app i :=
      (powerCocone F s).w f
    have e' : H.map ((powerDiagram F s).map f) = 0 := (congrArg (fun k ↦ H.map k) hf).trans hz
    rw [← e, H.map_comp, e']
    exact zero_comp
  exact (congrArg (· ≫ 𝟙 _) h0).trans (zero_comp.trans comp_zero.symm)

end Cocone
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
