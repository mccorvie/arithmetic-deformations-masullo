module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Evaluation
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The rational tilted sheaf

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5; Sch1 Theorem 9.3. The tilted structure
sheaf `𝒪̂^♭` is obtained from the tilted integral sheaf `𝒪̂^+♭` by inverting `p♭`. For a sheaf of
rings `F` with a global section `s` we define the presheaf `U ↦ F(U)[1/s]` (`awayPresheaf`) and its
sheafification (`awaySheaf`).

* `rationalEval`: if a ring `R` is the localization at `δ` of a ring `R⁺` with a map `R⁺ → F(Y)`
  which takes `δ` to `s`, the elements of `R` are sections of the localized presheaf.
* `rationalSection`: the same with values in the sheaf.
* `rationalEval_natural`, `rationalSection_natural`: compatibility with restriction.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory CategoryTheory.Limits Opposite

section Away
variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E}

/-- A compatible family of sections of a presheaf of rings. -/
structure GlobalSection (F : Eᵒᵖ ⥤ CommRingCat.{1}) where
  /-- The section over an object. -/
  val (X : Eᵒᵖ) : F.obj X
  map_val {X Y : Eᵒᵖ} (f : X ⟶ Y) : (F.map f).hom (val X) = val Y

variable (F : Eᵒᵖ ⥤ CommRingCat.{1}) (s : GlobalSection F)

/-- The restriction maps of the localized presheaf. -/
@[expose] def awayMap {X Y : Eᵒᵖ} (f : X ⟶ Y) :
    Localization.Away (s.val X) →+* Localization.Away (s.val Y) :=
  IsLocalization.Away.lift (s.val X)
    (g := (algebraMap (F.obj Y) (Localization.Away (s.val Y))).comp (F.map f).hom) (by
      rw [RingHom.comp_apply, s.map_val]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem awayMap_algebraMap {X Y : Eᵒᵖ} (f : X ⟶ Y) (x : F.obj X) :
    awayMap F s f (algebraMap (F.obj X) (Localization.Away (s.val X)) x) =
      algebraMap (F.obj Y) (Localization.Away (s.val Y)) ((F.map f).hom x) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem away_ext {X : Eᵒᵖ} {R : Type*} [CommRing R]
    {a b : Localization.Away (s.val X) →+* R}
    (h : ∀ x, a (algebraMap (F.obj X) _ x) = b (algebraMap (F.obj X) _ x)) : a = b :=
  IsLocalization.ringHom_ext (Submonoid.powers (s.val X)) (RingHom.ext h)

/-- Paper: BMS §5; Sch1 Theorem 9.3. The presheaf `U ↦ F(U)[1/s]`. -/
@[expose] def awayPresheaf : Eᵒᵖ ⥤ CommRingCat.{1} where
  obj X := CommRingCat.of (Localization.Away (s.val X))
  map f := CommRingCat.ofHom (awayMap F s f)
  map_id X := CommRingCat.hom_ext (by
    refine away_ext F s fun x ↦ (awayMap_algebraMap F s _ x).trans ?_
    rw [F.map_id]
    rfl)
  map_comp f g := CommRingCat.hom_ext (by
    refine away_ext F s fun x ↦ (awayMap_algebraMap F s _ x).trans ?_
    refine Eq.trans ?_ (congrArg (awayMap F s g) (awayMap_algebraMap F s f x)).symm
    refine Eq.trans ?_ (awayMap_algebraMap F s g _).symm
    rw [F.map_comp]
    rfl)

/-- The localization map from the given presheaf. -/
@[expose] def toAway : F ⟶ awayPresheaf F s where
  app X := CommRingCat.ofHom (algebraMap (F.obj X) (Localization.Away (s.val X)))
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x ↦ (awayMap_algebraMap F s f x).symm)

section Evaluation
variable {F s} {X Y : Eᵒᵖ} {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {δ : A}
  [IsLocalization.Away δ R] (l : A →+* F.obj X)

private theorem isUnit_image (hl : l δ = s.val X) :
    IsUnit (((algebraMap (F.obj X) (Localization.Away (s.val X))).comp l) δ) := by
  rw [RingHom.comp_apply, hl]
  exact IsLocalization.Away.algebraMap_isUnit _

variable (R) in
/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. A map to the sections of a sheaf of
rings extends to the localizations. -/
def rationalEval (hl : l δ = s.val X) : R →+* Localization.Away (s.val X) :=
  IsLocalization.Away.lift δ (isUnit_image l hl)

theorem rationalEval_algebraMap (hl : l δ = s.val X) (a : A) :
    rationalEval R l hl (algebraMap A R a) =
      algebraMap (F.obj X) (Localization.Away (s.val X)) (l a) :=
  IsLocalization.Away.lift_eq _ _ _

variable {A' R' : Type} [CommRing A'] [CommRing R'] [Algebra A' R'] {δ' : A'}
  [IsLocalization.Away δ' R'] (l' : A' →+* F.obj Y)

/-- The extension to the localizations is compatible with restriction. -/
theorem rationalEval_natural (hl : l δ = s.val X) (hl' : l' δ' = s.val Y)
    (r : X ⟶ Y) (f : A →+* A') (g : R →+* R')
    (hg : ∀ a, g (algebraMap A R a) = algebraMap A' R' (f a))
    (h : ∀ a, (F.map r).hom (l a) = l' (f a)) (x : R) :
    awayMap F s r (rationalEval R l hl x) = rationalEval R' l' hl' (g x) := by
  have e : (awayMap F s r).comp (rationalEval R l hl) = (rationalEval R' l' hl').comp g := by
    refine IsLocalization.ringHom_ext (Submonoid.powers δ) (RingHom.ext fun a ↦ ?_)
    refine (congrArg (awayMap F s r) (rationalEval_algebraMap l hl a)).trans
      ((awayMap_algebraMap F s r (l a)).trans ?_)
    refine Eq.trans ?_ (congrArg (rationalEval R' l' hl') (hg a)).symm
    exact (congrArg _ (h a)).trans (rationalEval_algebraMap l' hl' (f a)).symm
  exact DFunLike.congr_fun e x

end Evaluation

private theorem nat {P Q : Eᵒᵖ ⥤ CommRingCat.{1}} (α : P ⟶ Q) {X Y : Eᵒᵖ} (f : X ⟶ Y) {x : P.obj X}
    {y : P.obj Y} (h : (P.map f).hom x = y) :
    (Q.map f).hom ((α.app X).hom x) = (α.app Y).hom y :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (α.naturality f).symm) x).trans
    (congrArg (α.app Y).hom h)

section Sheaf
variable [HasSheafify J CommRingCat.{1}] (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj)

/-- Paper: BMS §5; Sch1 Theorem 9.3. The sheaf of rings `F[1/s]`. -/
@[expose] def awaySheaf : Sheaf J CommRingCat.{1} :=
  (presheafToSheaf J CommRingCat.{1}).obj (awayPresheaf F.obj s)

/-- The map from the localized presheaf to its sheafification. -/
@[expose] def awayToSheaf : awayPresheaf F.obj s ⟶ (awaySheaf F s).obj :=
  toSheafify J (awayPresheaf F.obj s)

/-- The map from the given sheaf of rings to its localization. -/
@[expose] def toAwaySheaf : F ⟶ awaySheaf F s := ⟨toAway F.obj s ≫ awayToSheaf F s⟩

variable {F s} {X Y : Eᵒᵖ} {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {δ : A}
  [IsLocalization.Away δ R] (l : A →+* F.obj.obj X)

variable (R) in
/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. The elements of the localization as
sections of the localized sheaf. -/
@[expose] def rationalSection (hl : l δ = s.val X) : R →+* (awaySheaf F s).obj.obj X :=
  ((awayToSheaf F s).app X).hom.comp (rationalEval R l hl)

/-- On integral elements the section comes from the given sheaf. -/
theorem rationalSection_algebraMap (hl : l δ = s.val X) (a : A) :
    rationalSection R l hl (algebraMap A R a) = ((toAwaySheaf F s).hom.app X).hom (l a) :=
  congrArg ((awayToSheaf F s).app X).hom (rationalEval_algebraMap l hl a)

variable {A' R' : Type} [CommRing A'] [CommRing R'] [Algebra A' R'] {δ' : A'}
  [IsLocalization.Away δ' R'] (l' : A' →+* F.obj.obj Y)

/-- The sections given by elements of the localizations are compatible with restriction. -/
theorem rationalSection_natural (hl : l δ = s.val X) (hl' : l' δ' = s.val Y)
    (r : X ⟶ Y) (f : A →+* A') (g : R →+* R')
    (hg : ∀ a, g (algebraMap A R a) = algebraMap A' R' (f a))
    (h : ∀ a, (F.obj.map r).hom (l a) = l' (f a)) (x : R) :
    ((awaySheaf F s).obj.map r).hom (rationalSection R l hl x) = rationalSection R' l' hl' (g x) :=
  nat (awayToSheaf F s) r (rationalEval_natural l l' hl hl' r f g hg h x)

end Sheaf
end Away

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
