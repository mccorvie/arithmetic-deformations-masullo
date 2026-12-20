module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham
public import Masullo.GeneralBases.Sec6
public import Mathlib.Algebra.Category.ModuleCat.AB
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Crystalline_Imports

/-! # Crystalline cohomology over `ℤ` (Complete §I.3.1.1, pp. 73–74)

The object `RΓ((X/ℤ)_cris, 𝒪_cris)` of Theorem I.3.1.1.1, for the zero ideal of `ℤ` with its trivial
divided powers, as a complex of `ℤ`-modules.

* `crystallineModules X` is the derived global sections of the sheaf of `ℤ`-modules `𝒪_cris` on the
  crystalline site of GB §6.1 over `(ℤ, 0)`; `crystallineModules_forget` relates it to the abelian
  groups of GB Theorem 6.2.1.
* `crystallineCohomology` is the functor `X ↦ RΓ((X/ℤ)_cris, 𝒪_cris)` on smooth schemes, in the model
  of `PointSections` on the category of affine divided power thickenings (GB Definition 2.2.1) over
  `(ℤ, 0)`. `crystallineCohomology_site` identifies its values with `crystallineModules`.
* `crystallineToFunctions` and `deRhamToFunctions` are the maps to the cohomology of the structure
  sheaf of `X`, by restriction to the trivial thickenings and by projection to forms of degree zero.
-/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### Thickenings over `(ℤ, 0)` -/

/-- The trivial divided powers on the zero ideal extend along every homomorphism. -/
theorem extends_of_eq_bot {A R : Type*} [CommRing A] [CommRing R] {I : Ideal A}
    (γ : DividedPowers I) (hI : I = ⊥) (f : A →+* R) : γ.Extends f := by
  have he : I.map f = ⊥ := (congrArg (Ideal.map f) hI).trans Ideal.map_bot
  let ε : DividedPowers (I.map f) := he.symm ▸ dividedPowersBot R
  refine ⟨ε, ?_⟩
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨le_rfl, fun n hn x hx => ?_⟩
  have hx0 : x = 0 := by rwa [hI, Ideal.mem_bot] at hx
  rw [hx0, map_zero, ε.dpow_eval_zero hn, γ.dpow_eval_zero hn, map_zero]

/-- A ring as a base of the affine crystalline category of GB §2.2 over `(ℤ, 0)`. -/
@[expose] def integralCrisBase (R : CommRingCat.{0}) : CrisBase (Crystalline.botDPRing ℤ) where
  R := R
  alg := inferInstanceAs (Algebra ℤ R)
  extends_pd := extends_of_eq_bot (Crystalline.botDPRing ℤ).dividedPowers rfl _

/-- Paper: Complete Theorem I.3.1.1.1, p. 73 (GB Definition 2.2.1). An affine divided power thickening
over `(ℤ, 0)`: a ring `R` and an object `D` of the affine crystalline category of `R`. -/
structure Thickening where
  R : CommRingCat.{0}
  D : Cris (integralCrisBase R)

namespace Thickening

/-- A map of thickenings, in the direction of rings: a divided power map `D → D'` over a ring
homomorphism `R → R'`. -/
@[ext] structure Hom (T T' : Thickening) where
  base : T.R ⟶ T'.R
  ring : T.D.B →ₐ[Crystalline.botDPRing ℤ] T'.D.B
  pd : DividedPowers.IsDPMorphism T.D.B.dividedPowers T'.D.B.dividedPowers ring.toRingHom
  aug (x : T.D.B) : T'.D.augmentation (ring x) = base.hom (T.D.augmentation x)

/-- Affine divided power thickenings over `(ℤ, 0)` form a category. -/
instance instCategoryThickening : Category.{0} Thickening where
  Hom := Hom
  id T := ⟨𝟙 _, AlgHom.id _ _, (DividedPowers.DPMorphism.id T.D.B.dividedPowers).isDPMorphism,
    fun _ => rfl⟩
  comp g h := ⟨g.base ≫ h.base, h.ring.comp g.ring, h.pd.comp _ g.pd,
    fun x => (h.aug (g.ring x)).trans (congrArg h.base.hom (g.aug x))⟩

/-- The ring `R` of a thickening of `Spec R`. -/
@[expose] def closedRing : Thickening ⥤ CommRingCat.{0} where
  obj T := T.R
  map g := Hom.base g

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The structure sheaf `𝒪_cris` on affine thickenings, with
values in `ℤ`-modules: the ring `D`. -/
@[expose] def structureModules : Thickening ⥤ ModuleCat.{0} ℤ where
  obj T := ModuleCat.of ℤ T.D.B
  map g := ModuleCat.ofHom (Hom.ring g).toRingHom.toAddMonoidHom.toIntLinearMap

end Thickening

/-- Paper: Complete §I.3.1.1, p. 73. The functor of points of a smooth scheme `X` on thickenings: a point
over `(R, D)` is a map `Spec R ⟶ X`. -/
@[expose] def crystallinePoints : SmSch ⥤ Thickening ⥤ Type :=
  ObjectProperty.ι _ ⋙ yoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (Thickening.closedRing ⋙ Scheme.Spec.rightOp)

theorem crystallinePoints_obj (X : SmSch) (T : Thickening) :
    (crystallinePoints.obj X).obj T = (Spec T.R ⟶ X.obj) := by rfl

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The functor `X ↦ RΓ((X/ℤ)_cris, 𝒪_cris)` on smooth schemes
over `ℤ` with its pullback maps, as complexes of `ℤ`-modules: the derived sections of
`(R, D) ↦ D` over the points `Spec R ⟶ X` of affine divided power thickenings over `(ℤ, 0)`.
`crystallineCohomology_site` identifies it with the cohomology of the crystalline site. -/
@[expose] def crystallineCohomology : SmSchᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} ℤ) :=
  crystallinePoints.op ⋙
    pointSections (Thickening.structureModules ⋙ CochainComplex.single₀ (ModuleCat.{0} ℤ))

/-- Characterizing lemma for `crystallineCohomology`. -/
theorem crystallineCohomology_def : crystallineCohomology = crystallinePoints.op ⋙
    pointSections (Thickening.structureModules ⋙ CochainComplex.single₀ (ModuleCat.{0} ℤ)) := by rfl

/-! ### The crystalline site -/

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The crystalline situation of GB §6.1 for a scheme `X` over
`Spec ℤ`, where the base carries the zero ideal with its trivial divided powers. -/
@[expose] def integralSituation (X : Scheme.{0}) : GlobalCris.Situation.{0} where
  S := Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ))
  X := X
  f := specZIsTerminal.from X
  extends_pd V _ _ := by
    let A := (Crystalline.trivialDividedPowerScheme
      (Spec (CommRingCat.of ℤ))).dividedPowers.toDividedPowerRing (op V.1)
    have hA : A.ideal = ⊥ := SheafOfModules.Submodule.bot_obj _ _
    exact extends_of_eq_bot _ hA _

section Site

variable (X : Scheme.{0})

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The structure presheaf `T ↦ D_T` of the crystalline site of
`X` over `(ℤ, 0)` as a presheaf of `ℤ`-modules, in the universe of the sections of GB §6.2. -/
@[expose] def crystallinePresheaf :
    (GlobalCris.Object (integralSituation X))ᵒᵖ ⥤ ModuleCat.{1} ℤ where
  obj T := liftModules.obj (ModuleCat.of ℤ T.unop.D.B)
  map v := liftModules.map (ModuleCat.ofHom v.unop.ring.toAddMonoidHom.toIntLinearMap)

/-- The structure presheaf of `ℤ`-modules is a sheaf: its underlying presheaf of abelian groups is
that of the structure crystal. -/
theorem crystallinePresheaf_isSheaf :
    Presheaf.IsSheaf (GlobalCris.zariski (integralSituation X)) (crystallinePresheaf X) := by
  have h := GlobalCris.lifted_isSheaf (GlobalCris.structureCrystal (integralSituation X))
  rw [GlobalCris.coefficients_structureCrystal] at h
  exact Presheaf.isSheaf_of_isSheaf_comp _ _
    (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}) h

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The structure sheaf `𝒪_cris` of the crystalline site of `X`
over `(ℤ, 0)`, as a sheaf of `ℤ`-modules. -/
@[expose] def crystallineSheaf :
    Sheaf (GlobalCris.zariski (integralSituation X)) (ModuleCat.{1} ℤ) :=
  ⟨crystallinePresheaf X, crystallinePresheaf_isSheaf X⟩

attribute [local instance] ModuleCat.hasLimitsOfShape

/-- Sheafification of `ℤ`-modules on the crystalline site. -/
theorem hasSheafify_crystalline (H : GlobalCris.Situation.{0}) :
    HasSheafify (GlobalCris.zariski H) (ModuleCat.{1} ℤ) := by
  have : ∀ T : GlobalCris.Object H, PreservesColimitsOfShape ((GlobalCris.zariski H).Cover T)ᵒᵖ
      (forget (ModuleCat.{1} ℤ)) := fun T =>
    comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}) (forget AddCommGrpCat.{1})
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

attribute [local instance] hasSheafify_crystalline

/-- Sheaves of `ℤ`-modules on the crystalline site have enough injectives. -/
theorem enoughInjectives_crystalline (H : GlobalCris.Situation.{0}) :
    EnoughInjectives (Sheaf (GlobalCris.zariski H) (ModuleCat.{1} ℤ)) := by
  have : AB5 (ModuleCat.{1} ℤ) := ⟨fun J _ _ =>
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})⟩
  have : IsGrothendieckAbelian.{1} (ModuleCat.{1} ℤ) := {}
  have : IsGrothendieckAbelian.{1} (Sheaf (GlobalCris.zariski H) (ModuleCat.{1} ℤ)) := {}
  infer_instance

attribute [local instance] enoughInjectives_crystalline
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The crystalline cohomology `RΓ((X/ℤ)_cris, 𝒪_cris)` over
`(ℤ, 0)` as an object of `D⁺(ℤ)`: the derived global sections of the sheaf of `ℤ`-modules `𝒪_cris`
on the crystalline site. -/
@[expose] def crystallineModules : DerivedCategory.Plus (ModuleCat.{1} ℤ) :=
  (sheafToPresheaf (GlobalCris.zariski (integralSituation X)) (ModuleCat.{1} ℤ) ⋙
    lim).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (crystallineSheaf X))

section ForgetSections

attribute [local instance] GlobalCris.enoughInjectives GlobalCris.hasSheafify ModuleCat.hasLimitsOfShape

private theorem forgetSections (H : GlobalCris.Situation.{0})
    (S : Sheaf (GlobalCris.zariski H) (ModuleCat.{1} ℤ)) :
    Nonempty ((forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}).rightDerivedFunctorPlus.obj
      ((sheafToPresheaf (GlobalCris.zariski H) (ModuleCat.{1} ℤ) ⋙ lim).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj S)) ≅
      (sheafToPresheaf (GlobalCris.zariski H) AddCommGrpCat.{1} ⋙ lim).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((sheafCompose (GlobalCris.zariski H) (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})).obj S))) := by
  let J := GlobalCris.zariski H
  let V := forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}
  let U := sheafCompose J V
  let P := sheafToPresheaf J (ModuleCat.{1} ℤ) ⋙ lim
  let Q := sheafToPresheaf J AddCommGrpCat.{1} ⋙ lim
  let E := V.asEquivalence
  have : U.EssSurj := ⟨fun F => ⟨(sheafCompose J E.inverse).obj F,
    ⟨ObjectProperty.isoMk _ (Functor.isoWhiskerLeft F.obj E.counitIso ≪≫
      Functor.rightUnitor F.obj)⟩⟩⟩
  have : U.IsEquivalence := {}
  have : U.PreservesInjectiveObjects := inferInstance
  let e : P ⋙ V ≅ U ⋙ Q :=
    (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft (sheafToPresheaf J _) (preservesLimitNatIso V) ≪≫
      (Functor.associator _ _ _).symm
  let e₁ := Functor.rightDerivedFunctorPlusCompIsoOfExact P V (U ⋙ Q) e
  let e₂ := Functor.rightDerivedFunctorPlusCompIso U Q
  let e₃ := Functor.rightDerivedFunctorPlusObjSingleIso U S
  exact ⟨(e₁ ≪≫ e₂).app _ ≪≫ Q.rightDerivedFunctorPlus.mapIso e₃⟩

private theorem forgetCrystal (X : Scheme.{0}) :
    Nonempty ((forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}).rightDerivedFunctorPlus.obj
        (crystallineModules X) ≅
      (GlobalCris.crystallineSections (integralSituation X)).obj
        (GlobalCris.structureCrystal (integralSituation X))) := by
  let H := integralSituation X
  let U := sheafCompose (GlobalCris.zariski H) (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})
  let Q := sheafToPresheaf (GlobalCris.zariski H) AddCommGrpCat.{1} ⋙ lim
  have he : (U.obj (crystallineSheaf X)).obj =
      ((GlobalCris.coefficients H).obj (GlobalCris.structureCrystal H)).presheaf ⋙
        AddCommGrpCat.uliftFunctor.{1} := by
    rw [GlobalCris.coefficients_structureCrystal]
    rfl
  let e : U.obj (crystallineSheaf X) ≅
      ⟨_, GlobalCris.lifted_isSheaf (GlobalCris.structureCrystal H)⟩ :=
    ObjectProperty.isoMk _ (eqToIso he)
  obtain ⟨i⟩ := forgetSections H (crystallineSheaf X)
  rw [GlobalCris.crystallineSections_obj]
  exact ⟨i ≪≫ Q.rightDerivedFunctorPlus.mapIso ((DerivedCategory.Plus.singleFunctor _ 0).mapIso e)⟩

end ForgetSections

/-- Paper: Complete Theorem I.3.1.1.1, p. 73 (GB Theorem 6.2.1). The underlying complex of abelian
groups of `crystallineModules` is the crystalline cohomology of the structure crystal of GB
§6.2. -/
theorem crystallineModules_forget :
    Nonempty ((forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}).rightDerivedFunctorPlus.obj
        (crystallineModules X) ≅
      (GlobalCris.crystallineSections (integralSituation X)).obj
        (GlobalCris.structureCrystal (integralSituation X))) := by
  exact forgetCrystal X

end Site

/-! ### Comparison with the affine charts of the crystalline site

The category of elements of the point functor includes all affine closed parts over
`X`. At each prime we can shrink a given thickening so that the closed part lands in
an affine chart of `X`. Pulling back the augmentation to that chart gives a common
factorization of any finite family of maps from charts. This is the lifting criterion
for comparing derived limits in `Crystalline_Descent`.
-/

section CompareSites
open scoped Pointwise
local notation "Zpd" => Crystalline.botDPRing ℤ

section
private theorem botCompatible {A B : DividedPowerRing.{0}} (f : A →+* B) (h : A.ideal = ⊥) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have he : B.ideal + A.ideal.map f = B.ideal := by rw [h, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  unfold Crystalline.DividedPowerRing.IsCompatible
  generalize hx : B.ideal + A.ideal.map f = I at he ⊢
  clear hx
  subst I
  exact ⟨B.dividedPowers, DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim),
    (DividedPowers.DPMorphism.id B.dividedPowers).isDPMorphism⟩

end

section
variable {P B C : Type} [CommRing P] [CommRing B] [CommRing C]
  {I : Ideal B} (δ : DividedPowers I) (j : P →+* B) (π : P →+* C)

/-- A pair of ring maps jointly detecting equality transports the divided powers
when the first projection identifies the kernel of the second with the PD ideal. -/
private theorem pairPD
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hj : ∀ x, π x = 0 → j x ∈ I)
    (hs : ∀ b ∈ I, ∃ x, j x = b ∧ π x = 0) :
    ∃ ε : DividedPowers (RingHom.ker π), ε.IsDPMorphism δ j := by
  classical
  let κ := dividedPowersBot C
  have ex (n : ℕ) (x : P) (hx : x ∈ RingHom.ker π) :
      ∃ y, j y = δ.dpow n (j x) ∧ π y = κ.dpow n (π x) := by
    have h : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
    by_cases hn : n = 0
    · subst n
      exact ⟨1, (map_one _).trans (δ.dpow_zero (hj x hx)).symm,
        (map_one _).trans (κ.dpow_zero h).symm⟩
    rw [Ideal.mem_bot.mp (κ.dpow_mem hn h)]
    exact hs _ (δ.dpow_mem hn (hj x hx))
  let d (n : ℕ) (x : P) := if hx : x ∈ RingHom.ker π then (ex n x hx).choose else 0
  have dj (n) {x} (hx : x ∈ RingHom.ker π) : j (d n x) = δ.dpow n (j x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.1
  have dp (n) {x} (hx : x ∈ RingHom.ker π) : π (d n x) = κ.dpow n (π x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.2
  have hp (x) (hx : x ∈ RingHom.ker π) : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
  have hd {n x} (hn : n ≠ 0) (hx : x ∈ RingHom.ker π) : d n x ∈ RingHom.ker π :=
    RingHom.mem_ker.mpr ((dp _ hx).trans (Ideal.mem_bot.mp (κ.dpow_mem hn (hp x hx))))
  refine ⟨{ dpow := d
            dpow_null := fun h => dite_eq_right h
            dpow_zero := ?_
            dpow_one := ?_
            dpow_mem := hd
            dpow_add := ?_
            dpow_mul := ?_
            mul_dpow := ?_
            dpow_comp := ?_ }, ?_⟩
  · intro x hx
    apply he <;> rw [map_one]
    · rw [dj _ hx, δ.dpow_zero (hj x hx)]
    · rw [dp _ hx, κ.dpow_zero (hp x hx)]
  · intro x hx
    exact he _ _ ((dj _ hx).trans (δ.dpow_one (hj x hx)))
      ((dp _ hx).trans (κ.dpow_one (hp x hx)))
  · intro n x y hx hy
    apply he
    · simp only [dj _ (Ideal.add_mem _ hx hy), map_add, δ.dpow_add (hj x hx) (hj y hy),
        map_sum, map_mul, dj _ hx, dj _ hy]
    · simp only [dp _ (Ideal.add_mem _ hx hy), map_add, κ.dpow_add (hp x hx) (hp y hy),
        map_sum, map_mul, dp _ hx, dp _ hy]
  · intro n a x hx
    apply he
    · rw [dj _ (Ideal.mul_mem_left _ a hx), map_mul, δ.dpow_mul (hj x hx), map_mul, map_pow, dj _ hx]
    · rw [dp _ (Ideal.mul_mem_left _ a hx), map_mul, κ.dpow_mul (hp x hx), map_mul, map_pow, dp _ hx]
  · intro m n x hx
    apply he
    · rw [map_mul, dj _ hx, dj _ hx, δ.mul_dpow (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [map_mul, dp _ hx, dp _ hx, κ.mul_dpow (hp x hx), map_mul, map_natCast, dp _ hx]
  · intro m n x hn hx
    apply he
    · rw [dj _ (hd hn hx), dj _ hx, δ.dpow_comp hn (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [dp _ (hd hn hx), dp _ hx, κ.dpow_comp hn (hp x hx), map_mul, map_natCast, dp _ hx]
  · rw [DividedPowers.isDPMorphism_iff]
    exact ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => hj x hx), fun n _ x hx => (dj n hx).symm⟩

private theorem pairBound (ε : DividedPowers (RingHom.ker π))
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hd : ε.IsDPMorphism δ j) (m n : ℕ+) (hb : ((m : ℕ) : B) • δ.pdFiltration n = ⊥) :
    ((m : ℕ) : P) • ε.pdFiltration n = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  apply Ideal.mem_bot.mpr
  apply he
  · rw [smul_eq_mul, map_mul, map_natCast, map_zero]
    apply Ideal.mem_bot.mp
    rw [← hb]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨j y, hd.map_pdFiltration_le n (Ideal.mem_map_of_mem _ hy), rfl⟩
  · rw [smul_eq_mul, map_mul, RingHom.mem_ker.mp (ε.pdFiltration_le_self n.ne_zero hy),
      mul_zero, map_zero]
end

section
variable {A : DividedPowerRing.{0}} (S : CrisBase A) (T : Thickening) (v : S.R →+* T.R)

/-- The pullback ring of the augmentation and the map on closed parts
gives a bounded thickening with the same divided power kernel. -/
private theorem changeClosed (hA : A.ideal = ⊥) (u : A →+* T.D.B)
    (hu : T.D.augmentation.toRingHom.comp u = v.comp (algebraMap A S.R)) :
    ∃ (D : Cris S) (i : D.B →+* T.D.B),
      D.B.dividedPowers.IsDPMorphism T.D.B.dividedPowers i ∧
      T.D.augmentation.toRingHom.comp i = v.comp D.augmentation.toRingHom ∧
      (∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y) ∧
      ∀ (C : Type) [CommRing C] (f : C →+* T.D.B) (g : C →+* S.R),
        T.D.augmentation.toRingHom.comp f = v.comp g →
        ∃ l : C →+* D.B, i.comp l = f ∧ D.augmentation.toRingHom.comp l = g := by
  let B := T.D.B
  let w := T.D.augmentation.toRingHom
  let P := (w.comp (RingHom.fst B S.R)).eqLocus (v.comp (RingHom.snd B S.R))
  let a := (u.prod (algebraMap A S.R)).codRestrict P (RingHom.congr_fun hu)
  let : Algebra A P := a.toAlgebra
  let j := (RingHom.fst B S.R).comp P.subtype
  let π : P →ₐ[A] S.R := { __ := (RingHom.snd B S.R).comp P.subtype, commutes' := fun _ => rfl }
  have hπ : Function.Surjective π := fun x => by
    obtain ⟨b, hb⟩ := T.D.surjective (v x)
    exact ⟨⟨(b, x), hb⟩, rfl⟩
  have he (x y : P) (hj : j x = j y) (hp : π x = π y) : x = y := Subtype.ext (Prod.ext hj hp)
  have hj (x : P) (hx : π x = 0) : j x ∈ B.ideal := by
    rw [show B.ideal = RingHom.ker w from T.D.ker_eq.symm]
    exact RingHom.mem_ker.mpr (x.property.trans ((congrArg v hx).trans (map_zero v)))
  have hs (b : B) (hb : b ∈ B.ideal) : ∃ x : P, j x = b ∧ π x = 0 := by
    have hw : w b = 0 := RingHom.mem_ker.mp (T.D.ker_eq.symm ▸ hb)
    exact ⟨⟨(b, 0), hw.trans (map_zero v).symm⟩, rfl, rfl⟩
  obtain ⟨δ, hd⟩ := pairPD B.dividedPowers j π.toRingHom he hj hs
  obtain ⟨m, n, hb⟩ := T.D.bounded
  let D : Cris S := {
    B := .of P _ δ
    compatible := botCompatible _ hA
    augmentation := π
    surjective := hπ
    ker_eq := rfl
    bounded := ⟨m, n, pairBound B.dividedPowers j π.toRingHom δ he hd m n hb⟩ }
  exact ⟨D, j, hd, RingHom.ext fun x => x.property, he, fun _ _ f g h =>
    ⟨(f.prod g).codRestrict P (RingHom.congr_fun h), rfl, rfl⟩⟩

private theorem pairMap {D : Cris S} {C : DividedPowerRing.{0}} (i : D.B →+* T.D.B)
    (hi : D.B.dividedPowers.IsDPMorphism T.D.B.dividedPowers i)
    (he : ∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y)
    (l : C →+* D.B) (hl : ∀ x ∈ C.ideal, D.augmentation (l x) = 0)
    (hd : C.dividedPowers.IsDPMorphism T.D.B.dividedPowers (i.comp l)) :
    C.dividedPowers.IsDPMorphism D.B.dividedPowers l := by
  have h (x : C) (hx : x ∈ C.ideal) : l x ∈ D.B.ideal :=
    D.ker_eq ▸ RingHom.mem_ker.mpr (hl x hx)
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x => h x), fun n hn x hx => he _ _ ?_ ?_⟩
  · exact (hi.dpow_comp _ (h x hx)).symm.trans (hd.dpow_comp _ hx)
  · exact (RingHom.mem_ker.mp (D.ker_eq.symm ▸ D.B.dividedPowers.dpow_mem hn (h x hx))).trans
      (hl _ (C.dividedPowers.dpow_mem hn hx)).symm
end

section
private def zalg {R S : Type} [CommRing R] [CommRing S] [Algebra Zpd R] [Algebra Zpd S]
    (f : R →+* S) : R →ₐ[Zpd] S where
  __ := f
  commutes' n := by
    have hh : f.comp (algebraMap Zpd R) = algebraMap Zpd S :=
      @Subsingleton.elim (ℤ →+* S) _ _ _
    exact RingHom.congr_fun hh n

/-- Localize the ambient ring at `b` and the closed ring at its augmentation.
The localized divided powers retain the same filtration bound. -/
private def loc (T : Thickening) (b : T.D.B) : Thickening := by
  let B := T.D.B
  let L := Localization.Away b
  let l := algebraMap B L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  let a := T.D.augmentation
  let aL : L →ₐ[Zpd] Localization.Away (a b) := IsLocalization.Away.mapₐ _ _ a b
  refine ⟨CommRingCat.of (Localization.Away (a b)), {
    B := .of L _ δ
    alg := inferInstanceAs (Algebra Zpd (Localization.Away b))
    compatible := botCompatible _ rfl
    augmentation := @zalg L _ _ _ (inferInstanceAs (Algebra Zpd (Localization.Away b)))
      (integralCrisBase (CommRingCat.of (Localization.Away (a b)))).alg aL.toRingHom
    surjective := ?_
    ker_eq := ?_
    bounded := ?_ }⟩
  · have hh : Function.Surjective aL := IsLocalization.Away.mapₐ_surjective_of_surjective (Aₚ := L)
      (Bₚ := Localization.Away (a b)) b T.D.surjective
    exact hh
  · have he := IsLocalization.ker_map (S := L) (Localization.Away (a b)) a.toRingHom
      (Submonoid.map_powers a.toRingHom b)
    exact he.trans (congrArg (Ideal.map l) T.D.ker_eq)
  · obtain ⟨m, n, hb⟩ := T.D.bounded
    have hd := B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
    refine ⟨m, n, ?_⟩
    have he := hd.map_pdFiltration_eq rfl n
    rw [← he, ← map_natCast l, ← Ideal.map_pointwise_smul, hb, Ideal.map_bot]

private def locMap (T : Thickening) (b : T.D.B) : Thickening.Hom T (loc T b) where
  base := CommRingCat.ofHom (algebraMap (integralCrisBase T.R).R (Localization.Away (T.D.augmentation b)))
  ring := zalg (algebraMap T.D.B (Localization.Away b))
  pd := T.D.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  aug x := by
    let a := T.D.augmentation
    exact IsLocalization.map_eq (S := Localization.Away b)
      (Q := Localization.Away (a b)) (g := a.toRingHom)
      (M := .powers b) (T := .powers (a b))
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, (map_pow a.toRingHom b n).symm⟩) x

private theorem thickExt {T U : Thickening} {f g : Thickening.Hom T U}
    (e : ∀ x, f.ring x = g.ring x) : f = g := by
  refine Thickening.Hom.ext ?_ (AlgHom.ext e)
  ext y
  obtain ⟨x, rfl⟩ := T.D.surjective y
  exact (f.aug x).symm.trans ((congrArg U.D.augmentation (e x)).trans (g.aug x))

private theorem locEpi (T : Thickening) (b : T.D.B) : Epi (show T ⟶ loc T b from locMap T b) where
  left_cancellation {U} f g h := by
    apply thickExt
    have he : (Thickening.Hom.ring f).toRingHom = (Thickening.Hom.ring g).toRingHom := by
      apply IsLocalization.ringHom_ext (.powers b) (S := Localization.Away b)
      exact congrArg (fun k : Thickening.Hom T U => k.ring.toRingHom) h
    exact RingHom.congr_fun he

private theorem locFactor {T U : Thickening} (f : Thickening.Hom T U)
    (b : T.D.B) (h : IsUnit (f.ring b)) : ∃ g : loc T b ⟶ U, (show T ⟶ _ from locMap T b) ≫ g = f := by
  let a := T.D.augmentation
  let l := algebraMap T.D.B (Localization.Away b)
  let r : Localization.Away b →+* U.D.B :=
    IsLocalization.Away.lift b (g := f.ring.toRingHom) h
  have hr : r.comp l = f.ring.toRingHom :=
    RingHom.ext (IsLocalization.Away.lift_eq b (g := f.ring.toRingHom) h)
  have hu : IsUnit (f.base.hom (a b)) := f.aug b ▸ h.map U.D.augmentation
  let v : Localization.Away (a b) →+* U.R :=
    IsLocalization.Away.lift (a b) (g := f.base.hom) hu
  have hd : (loc T b).D.B.dividedPowers.IsDPMorphism U.D.B.dividedPowers r := by
    apply (DividedPowers.isDPMorphism_mapOfIsLocalization_iff T.D.B.dividedPowers
      (.powers b) (Localization.Away b) _ r).mpr
    exact hr.symm ▸ f.pd
  have hc : U.D.augmentation.toRingHom.comp r =
      v.comp (loc T b).D.augmentation.toRingHom := by
    apply IsLocalization.ringHom_ext (.powers b)
    ext x
    exact (congrArg U.D.augmentation (RingHom.congr_fun hr x)).trans ((f.aug x).trans
      ((IsLocalization.Away.lift_eq (S := Localization.Away (a b)) (g := f.base.hom)
        (a b) hu (a x)).symm.trans (congrArg v ((locMap T b).aug x).symm)))
  exact ⟨(show Thickening.Hom (loc T b) U from ⟨CommRingCat.ofHom v, zalg r, hd,
    RingHom.congr_fun hc⟩), thickExt (RingHom.congr_fun hr)⟩

variable (X : SmSch)
local notation "Pts" => Functor.Elements (crystallinePoints.obj X)
local notation "Sml" => GlobalCris.Object (integralSituation X.obj)

private def pointRings : Pts ⥤ CommRingCat.{0} where
  obj t := CommRingCat.of t.obj.D.B
  map f := CommRingCat.ofHom f.hom.ring.toRingHom

private def locPt (t : Pts) (a : t.obj.D.B) : Pts :=
  (crystallinePoints.obj X).elementsMk (loc t.obj a) (Spec.map (locMap t.obj a).base ≫ t.val)

private def locPtMap (t : Pts) (a : t.obj.D.B) : t ⟶ locPt X t a :=
  ⟨locMap t.obj a, rfl⟩

private def principalPoints : PrincipalOpens (pointRings X) where
  obj := locPt X
  res := locPtMap X
  away t a := by
    let b : t.obj.D.B := a
    change @IsLocalization.Away t.obj.D.B _ b (Localization.Away b) _
      (algebraMap t.obj.D.B (Localization.Away b)).toAlgebra
    rw [toAlgebra_algebraMap]
    infer_instance
  epi t a := by
    constructor
    intro c f g h
    apply Functor.Elements.Hom.ext
    have := locEpi t.obj a
    exact (cancel_epi (show t.obj ⟶ _ from locMap t.obj a)).mp
      (congrArg (fun k : t ⟶ c => k.hom) h)
  factor {t u} f a h := by
    obtain ⟨g, hg⟩ := locFactor f.hom a h
    refine ⟨⟨g, ?_⟩, Functor.Elements.Hom.ext hg⟩
    exact (ConcreteCategory.congr_hom ((crystallinePoints.obj X).map_comp
      (show t.obj ⟶ _ from locMap t.obj a) g).symm t.val).trans
        ((congrArg (fun k => (crystallinePoints.obj X).map k t.val) hg).trans f.map_val)

private def unbase (t : Sml) : Thickening where
  R := CommRingCat.of t.chart.base.R
  D := {
    B := t.D.B
    alg := inferInstanceAs (Algebra ℤ t.D.B)
    compatible := botCompatible _ rfl
    augmentation := @zalg _ _ _ _ (inferInstanceAs (Algebra ℤ t.D.B))
      (integralCrisBase (CommRingCat.of t.chart.base.R)).alg t.D.augmentation.toRingHom
    surjective := t.D.surjective
    ker_eq := t.D.ker_eq
    bounded := t.D.bounded }

/-- A chart gives a point of `X` on its closed affine scheme. Restricting
the base scalars to the integers leaves the ambient ring unchanged. -/
private def chartPoints : (Sml)ᵒᵖ ⥤ Pts where
  obj t := (crystallinePoints.obj X).elementsMk (unbase X t.unop) t.unop.chart.U.2.fromSpec
  map {s t} f := ⟨(show Thickening.Hom (unbase X s.unop) (unbase X t.unop) from
    ⟨X.obj.presheaf.map (homOfLE f.unop.openLE).op, zalg f.unop.ring, f.unop.pd, f.unop.aug_comm⟩),
      s.unop.chart.U.2.map_fromSpec t.unop.chart.U.2 _⟩
  map_id _ := Functor.Elements.Hom.ext (thickExt fun _ => rfl)
  map_comp _ _ := Functor.Elements.Hom.ext (thickExt fun _ => rfl)

/-- A prime contains the augmentation ideal. Indeed, a sufficiently high
factorial kills the divided power of each element of that ideal. -/
private theorem closedSurjective (T : Thickening) :
    Function.Surjective (PrimeSpectrum.comap T.D.augmentation.toRingHom) := by
  intro q
  change q ∈ Set.range _
  rw [range_comap_of_surjective _ _ T.D.surjective]
  intro x hx
  have hx' : x ∈ T.D.B.ideal := T.D.ker_eq ▸ hx
  obtain ⟨m, n, h⟩ := T.D.bounded
  let r := max (m : ℕ) (n : ℕ)
  have hd : T.D.B.dividedPowers.dpow r x ∈ T.D.B.dividedPowers.pdFiltration n :=
    T.D.B.dividedPowers.pdFiltration_antitone (show n.val ≤ r from le_max_right _ _)
      (T.D.B.dividedPowers.dpow_mem_pdFiltration hx')
  obtain ⟨d, he⟩ := Nat.dvd_factorial m.pos (show (m : ℕ) ≤ r from le_max_left _ _)
  have hz : ((m : ℕ) : T.D.B) * T.D.B.dividedPowers.dpow r x = 0 := by
    apply Ideal.mem_bot.mp
    rw [← h]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hd, rfl⟩
  apply q.isPrime.mem_of_pow_mem r
  rw [← T.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx', he, Nat.cast_mul,
    mul_comm _ (d : T.D.B), mul_assoc, hz, mul_zero]
  exact q.asIdeal.zero_mem

private theorem refineCharts {H : GlobalCris.Situation.{0}} {J : Type} [Finite J]
    (s : J → GlobalCris.Object H) (x : H.X) (hx : ∀ j, x ∈ (s j).chart.U.1) :
    ∃ c : GlobalCris.Chart H, x ∈ c.U.1 ∧ ∀ j, c.U.1 ≤ (s j).chart.U.1 ∧
      c.V.1 ≤ (s j).chart.V.1 := by
  let V := ⋂ j, ((s j).chart.V.1 : Set H.S.scheme)
  have hV : IsOpen V := isOpen_iInter_of_finite fun j => (s j).chart.V.1.isOpen
  have hv : H.f x ∈ V := Set.mem_iInter.mpr fun j => (s j).chart.over (hx j)
  obtain ⟨_, ⟨W, hw, rfl⟩, hxw, hwv⟩ := H.S.scheme.isBasis_affineOpens.exists_subset_of_mem_open hv hV
  let U := ⋂ j, ((s j).chart.U.1 : Set H.X)
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => (s j).chart.U.1.isOpen
  have hu : x ∈ U ∩ (H.f ⁻¹ᵁ W : Set H.X) := ⟨Set.mem_iInter.mpr hx, hxw⟩
  obtain ⟨_, ⟨Y, hy, rfl⟩, hxy, hyu⟩ := H.X.isBasis_affineOpens.exists_subset_of_mem_open
    hu (hU.inter (H.f ⁻¹ᵁ W).isOpen)
  exact ⟨⟨⟨W, hw⟩, ⟨Y, hy⟩, fun _ h => (hyu h).2⟩, hxy, fun j =>
    ⟨fun _ h => Set.mem_iInter.mp (hyu h).1 j, fun _ h => Set.mem_iInter.mp (hwv h) j⟩⟩

private theorem liftToOpen {Y : Scheme.{0}} (U : Y.affineOpens) (R : CommRingCat.{0})
    (f : Spec R ⟶ Y) (hf : ∀ x, f x ∈ U.1) :
    ∃ g : Γ(Y, U.1) ⟶ R, Spec.map g ≫ U.2.fromSpec = f := by
  have h : Set.range f ⊆ Set.range U.2.fromSpec := by
    rw [U.2.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact hf x
  have := U.2.isOpenImmersion_fromSpec
  obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ h)
  exact ⟨g, (congrArg (· ≫ U.2.fromSpec) hg).trans (IsOpenImmersion.lift_fac _ _ h)⟩

private theorem baseUnique (c : GlobalCris.Chart (integralSituation X.obj))
    {R : Type} [CommRing R] (f g : c.A →+* R) : f = g := by
  have := c.V.2.isOpenImmersion_fromSpec
  have he : CommRingCat.ofHom f = CommRingCat.ofHom g := by
    apply Spec.map_injective
    apply (cancel_mono c.V.2.fromSpec).mp
    exact specZIsTerminal.hom_ext _ _
  exact congrArg CommRingCat.Hom.hom he

private theorem pointRange {b : Pts} {T : Sml} (f : (chartPoints X).obj (op T) ⟶ b)
    (q : Spec b.obj.R) : (show Spec b.obj.R ⟶ X.obj from b.val) q ∈ T.chart.U.1 := by
  have he : Spec.map f.hom.base ≫ T.chart.U.2.fromSpec = b.val := f.map_val
  rw [← he]
  change T.chart.U.2.fromSpec _ ∈ (T.chart.U.1 : Set (integralSituation X.obj).X)
  rw [← T.chart.U.2.range_fromSpec]
  exact Set.mem_range_self _

/-- On a principal neighbourhood of the chosen prime, the closed point map
lands in an affine open refining all the given charts. -/
private theorem shrinkPoint (b : Pts) (q : PrimeSpectrum b.obj.D.B)
    (J : Type) [Finite J] (s : J → (Sml)ᵒᵖ) (f : ∀ j, (chartPoints X).obj (s j) ⟶ b) :
    ∃ a : b.obj.D.B, a ∉ q.asIdeal ∧
      ∃ c : GlobalCris.Chart (integralSituation X.obj),
        (∀ j, c.U.1 ≤ (s j).unop.chart.U.1 ∧ c.V.1 ≤ (s j).unop.chart.V.1) ∧
        ∀ x, (show Spec (loc b.obj a).R ⟶ X.obj from (locPt X b a).val) x ∈ c.U.1 := by
  obtain ⟨p, rfl⟩ := closedSurjective b.obj q
  let g : Spec b.obj.R ⟶ X.obj := b.val
  obtain ⟨c, hc, hs⟩ := refineCharts (H := integralSituation X.obj)
    (fun j => (s j).unop) (g p) (fun j => pointRange X (f j) p)
  let V := g ⁻¹ᵁ c.U.1
  have hv : p ∈ (V : Set (Spec b.obj.R)) := hc
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, hrV⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := b.obj.R)).exists_subset_of_mem_open hv V.isOpen
  obtain ⟨a, rfl⟩ := b.obj.D.surjective r
  refine ⟨a, hr, c, hs, fun x => hrV ?_⟩
  let w := b.obj.D.augmentation a
  change PrimeSpectrum.comap (algebraMap _ (Localization.Away w)) x ∈
    (PrimeSpectrum.basicOpen w : Set (PrimeSpectrum (integralCrisBase b.obj.R).R))
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away w) w]
  exact Set.mem_range_self _

/-- The ambient spectrum maps into the base open because the closed
spectrum maps there and covers all its points. -/
private theorem baseMap (b : Pts) (c : GlobalCris.Chart (integralSituation X.obj))
    (hc : ∀ x, (show Spec b.obj.R ⟶ X.obj from b.val) x ∈ c.U.1) :
    Nonempty (c.A →+* b.obj.D.B) := by
  let g := specZIsTerminal.from (Spec (CommRingCat.of b.obj.D.B))
  have hv : ∀ x, g x ∈ c.V.1 := by
    intro x
    obtain ⟨p, rfl⟩ := closedSurjective b.obj x
    have he : Spec.map (CommRingCat.ofHom b.obj.D.augmentation.toRingHom) ≫ g =
        (show Spec b.obj.R ⟶ X.obj from b.val) ≫ (integralSituation X.obj).f :=
      specZIsTerminal.hom_ext _ _
    have hx := congrArg (fun l : Spec b.obj.R ⟶ _ => l p) he
    exact (congrArg (fun y => y ∈ c.V.1) hx).mpr (c.over (hc p))
  obtain ⟨u, _⟩ := liftToOpen c.V _ g hv
  exact ⟨u.hom⟩

private theorem chartRestriction {c : GlobalCris.Chart (integralSituation X.obj)}
    {t : Sml} (h : c.U.1 ≤ t.chart.U.1)
    (b : Pts) (v : Γ((integralSituation X.obj).X, c.U.1) ⟶ b.obj.R)
    (hv : Spec.map v ≫ c.U.2.fromSpec = b.val)
    (f : (chartPoints X).obj (op t) ⟶ b) :
    (integralSituation X.obj).X.presheaf.map (homOfLE h).op ≫ v = f.hom.base := by
  have := t.chart.U.2.isOpenImmersion_fromSpec
  apply Spec.map_injective
  apply (cancel_mono t.chart.U.2.fromSpec).mp
  erw [Spec.map_comp, Category.assoc]
  exact (congrArg (Spec.map v ≫ ·) (t.chart.U.2.map_fromSpec c.U.2 _)).trans
    (hv.trans f.map_val.symm)

/-- Map to the ring of pairs using the given ambient map and the ordinary
restriction of sections on the closed part. -/
private theorem chartFactor {c : GlobalCris.Chart (integralSituation X.obj)}
    {t : Sml} (h : c.U.1 ≤ t.chart.U.1) (k : c.V.1 ≤ t.chart.V.1)
    (b : Pts) (v : Γ((integralSituation X.obj).X, c.U.1) ⟶ b.obj.R)
    (hv : Spec.map v ≫ c.U.2.fromSpec = b.val)
    (D : Cris c.base) (i : D.B →+* b.obj.D.B)
    (hi : D.B.dividedPowers.IsDPMorphism b.obj.D.B.dividedPowers i)
    (he : ∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y)
    (lift : ∀ (C : Type) [CommRing C] (f : C →+* b.obj.D.B) (g : C →+* c.base.R),
        b.obj.D.augmentation.toRingHom.comp f = v.hom.comp g →
        ∃ l : C →+* D.B, i.comp l = f ∧ D.augmentation.toRingHom.comp l = g)
    (f : (chartPoints X).obj (op t) ⟶ b) :
    ∃ l : GlobalCris.Hom (GlobalCris.Object.mk c D) t, i.comp l.ring = f.hom.ring.toRingHom := by
  let u := (integralSituation X.obj).X.presheaf.map (homOfLE h).op
  let g := u.hom.comp t.D.augmentation.toRingHom
  have hg : b.obj.D.augmentation.toRingHom.comp f.hom.ring.toRingHom = v.hom.comp g := by
    apply RingHom.ext
    intro x
    exact (f.hom.aug x).trans
      (ConcreteCategory.congr_hom (chartRestriction X h b v hv f).symm (t.D.augmentation x))
  obtain ⟨l, hl, hl'⟩ := lift t.D.B f.hom.ring.toRingHom g hg
  have hd : t.D.B.dividedPowers.IsDPMorphism D.B.dividedPowers l := by
    apply pairMap c.base b.obj (D := D) i hi he l
    · intro x hx
      have hz : t.D.augmentation x = 0 := RingHom.mem_ker.mp (t.D.ker_eq.symm ▸ hx)
      exact (RingHom.congr_fun hl' x).trans ((congrArg u.hom hz).trans (map_zero _))
    · rw [hl]
      exact f.hom.pd
  let r := (integralSituation X.obj).S.scheme.presheaf.map (homOfLE k).op
  have hr := baseUnique X t.chart (l.comp (algebraMap t.chart.A t.D.B))
    ((algebraMap c.A D.B).comp r.hom)
  exact ⟨⟨k, h, l, hd, RingHom.congr_fun hr, RingHom.congr_fun hl'⟩, hl⟩

private theorem chartMono {T : Sml} {b : Pts} (w : (chartPoints X).obj (op T) ⟶ b)
    (he : ∀ x y, w.hom.ring x = w.hom.ring y → T.D.augmentation x = T.D.augmentation y → x = y)
    (u : (Sml)ᵒᵖ) (g h : u ⟶ op T)
    (hh : (chartPoints X).map g ≫ w = (chartPoints X).map h ≫ w) : g = h := by
  apply Quiver.Hom.unop_inj
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  apply he
  · exact congrArg (fun l : (chartPoints X).obj u ⟶ b => l.hom.ring x) hh
  · exact (g.unop.aug_comm x).trans (h.unop.aug_comm x).symm

private theorem liftsPoints : (principalPoints X).Lifts (chartPoints X) := by
  intro b q J _ s f
  obtain ⟨a, ha, c, hc, hr⟩ := shrinkPoint X b q J s f
  let p := locPt X b a
  obtain ⟨v, hv⟩ := liftToOpen c.U p.obj.R p.val hr
  obtain ⟨u⟩ := baseMap X p c hr
  have hA : c.A.ideal = ⊥ := SheafOfModules.Submodule.bot_obj _ _
  obtain ⟨D, i, hi, hw, he, hl⟩ := changeClosed c.base p.obj v.hom hA u
    (baseUnique X c _ _)
  let T := GlobalCris.Object.mk c D
  let w : (chartPoints X).obj (op T) ⟶ p := ⟨(show Thickening.Hom (unbase X T) p.obj from
    ⟨v, zalg i, hi, RingHom.congr_fun hw⟩), hv⟩
  refine ⟨a, ha, op T, w, ?_, chartMono X w he⟩
  intro j
  obtain ⟨l, h⟩ := chartFactor X (hc j).1 (hc j).2 p v hv D i hi he hl (f j ≫ locPtMap X b a)
  exact ⟨Quiver.Hom.op (show T ⟶ (s j).unop from l),
    Functor.Elements.Hom.ext (thickExt (RingHom.congr_fun h))⟩

end

/-! The point complex is the Roos complex of the diagram on the category of
elements. For coefficients concentrated in degree zero we first remove the
other columns of the total complex. -/

open AlgebraicTopology HomologicalComplex₂ Preadditive
local notation "ModOne" => (ModuleCat ℤ : Type 2)
local notation "upN" => ComplexShape.up ℕ
local notation "QOne" => ComplexShape.embeddingUpNat.extendFunctor ModOne ⋙ DerivedCategory.Q
attribute [local instance] ModuleCat.hasLimitsOfShape
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance] hasSheafify_crystalline enoughInjectives_crystalline
attribute [local instance] AffineCris.cochainSigns

section
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  (B : HomologicalComplex₂ V upN upN)

private theorem singleColumn (hz : ∀ p, p ≠ 0 → IsZero (B.X p)) :
    Nonempty (B.total upN ≅ B.X 0) := by
  let t : B.X 0 ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => B.ιTotal upN 0 q q (Nat.zero_add q)) (fun q => by
      symm
      rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
        B.d₁_eq upN (show (upN).Rel 0 1 from rfl) q (q+1) (Nat.add_comm 1 q),
        B.d₂_eq upN 0 (show (upN).Rel q (q+1) from rfl) (q+1) (Nat.zero_add _),
        (hz 1 one_ne_zero).eq_of_tgt (B.d 0 1) 0, HomologicalComplex.zero_f, zero_comp,
        smul_zero, zero_add]
      exact one_smul ℤˣ _)
  have : IsIso t := by
    apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
    intro n
    let r (p q : ℕ) (h : p + q = n) : (B.X p).X q ⟶ (B.X 0).X n :=
      if hp : p = 0 then eqToHom (by rw [hp, show q = n by omega]) else 0
    change IsIso (B.ιTotal upN 0 n n (Nat.zero_add n))
    refine ⟨B.totalDesc r, ?_, ?_⟩
    · rw [ι_totalDesc]
      simp only [r, dite_true, eqToHom_refl]
    · apply total.hom_ext upN
      intro p q h
      rw [← Category.assoc, ι_totalDesc, Category.comp_id]
      by_cases hp : p = 0
      · subst p
        have : q = n := (Nat.zero_add q).symm.trans h
        subst q
        simp only [r, dite_true, eqToHom_refl, Category.id_comp]
      · exact ((HomologicalComplex.eval _ upN q).map_isZero (hz p hp)).eq_of_src _ _
  exact ⟨(asIso t).symm⟩
end

section
variable {T : Type 1} [Category.{0} T] (P : T ⥤ Type) (F : T ⥤ ModuleCat.{0} ℤ)
private theorem pointSingle :
    Nonempty ((pointSections (F ⋙ CochainComplex.single₀ _)).obj (op P) ≅
      DerivedCategory.Q.obj (((pointComplex P).obj F).extend ComplexShape.embeddingUpNat)) := by
  let K := termDiagrams (F ⋙ CochainComplex.single₀ _)
  let B := (pointBicomplex (F ⋙ CochainComplex.single₀ _)).obj (op P)
  have hz (p : ℕ) (hp : p ≠ 0) : IsZero (K.X p) :=
    (Functor.isZero_iff _).mpr fun t => HomologicalComplex.isZero_single_obj_X upN 0 (F.obj t) p hp
  obtain ⟨e⟩ := singleColumn B (fun p hp => (pointComplex P).map_isZero (hz p hp))
  let i : K.X 0 ≅ F := Functor.isoWhiskerLeft F
    (HomologicalComplex.singleCompEvalIsoSelf _ upN 0) ≪≫ F.rightUnitor
  exact ⟨(ComplexShape.embeddingUpNat.extendFunctor ModOne ⋙ DerivedCategory.Q).mapIso
    (e ≪≫ (pointComplex P).mapIso i)⟩
end

section
variable {T : Type 1} [Category.{0} T] (P : T ⥤ Type)

private def underlying : ULiftHom.{1} P.Elements ⥤ T := ULiftHom.down ⋙ Functor.Elements.π P

/-- A string in the category of elements is determined by the underlying
string together with a point at its first vertex. -/
private def liftChain {n : ℕ} (σ : ComposableArrows T n) (p : P.obj (σ.obj 0)) :
    Fin (n + 1) ⥤ ULiftHom.{1} P.Elements where
  obj i := ULiftHom.objUp (P.elementsMk (σ.obj i) (P.map (σ.map (homOfLE (Fin.zero_le i))) p))
  map {i j} f := ⟨⟨σ.map f, by
    have hc : σ.map (homOfLE (Fin.zero_le i)) ≫ σ.map f = σ.map (homOfLE (Fin.zero_le j)) :=
      (σ.map_comp _ _).symm
    exact ConcreteCategory.congr_hom ((P.map_comp _ _).symm.trans (congrArg P.map hc)) p⟩⟩
  map_id i := by
    apply ULift.ext
    apply Functor.Elements.Hom.ext
    exact σ.map_id i
  map_comp f g := by
    apply ULift.ext
    apply Functor.Elements.Hom.ext
    exact σ.map_comp f g

private theorem lifted_project {n : ℕ} (τ : Fin (n+1) ⥤ ULiftHom.{1} P.Elements) :
    liftChain P (τ ⋙ underlying P) (τ.obj 0).objDown.val = τ := by
  let e (i : Fin (n + 1)) :
      (liftChain P (τ ⋙ underlying P) (τ.obj 0).objDown.val).obj i = τ.obj i := by
    apply ULiftHom.objEquiv.symm.injective
    refine Functor.Elements.ext _ _ (by rfl) ?_
    erw [eqToHom_refl, P.map_id]
    exact (τ.map (homOfLE (Fin.zero_le i))).down.map_val
  refine CategoryTheory.Functor.ext e (fun i j f => ?_)
  have : (underlying P).Faithful := ⟨fun e => ULift.ext (Functor.Elements.Hom.ext e)⟩
  apply (underlying P).map_injective
  rw [(underlying P).map_comp, (underlying P).map_comp, eqToHom_map, eqToHom_map]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private def coefficient (F : T ⥤ ModuleCat.{0} ℤ) :
    ULiftHom.{1} P.Elements ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
  underlying P ⋙ F ⋙ liftModules ⋙ ModuleCat.restrictScalars ULift.ringEquiv.toRingHom

private def cochainsEquiv (F : T ⥤ ModuleCat.{0} ℤ) (a : SimplexCategory) :
    PointCochain P F a ≃+ Masullo.Roos.Cochains (coefficient P F) a.len where
  toFun x τ := ULift.up (x (τ ⋙ underlying P) (τ.obj 0).objDown.val)
  invFun x σ p := (x (liftChain P σ p)).down
  left_inv x := by
    funext σ p
    have hp : (P.map (σ.map (homOfLE (Fin.zero_le (0 : Fin (a.len + 1))))) p) = p := by
      rw [show homOfLE (Fin.zero_le (0 : Fin (a.len + 1))) = 𝟙 _ from rfl, σ.map_id, P.map_id]
      rfl
    exact congrArg (x σ) hp
  right_inv x := by
    funext τ
    have he := lifted_project P τ
    -- Values have the same underlying last vertex.
    have hh {u v : Fin (a.len + 1) ⥤ ULiftHom.{1} P.Elements} (e : u = v) :
        HEq (x u) (x v) := by cases e; rfl
    exact eq_of_heq (hh he)
  map_add' x y := rfl

private def forgetLift : ModuleCat.{1} (ULift.{1} ℤ) ⥤ ModuleCat.{1} ℤ :=
  ModuleCat.restrictScalars ULift.ringEquiv.symm.toRingHom

private def cosimpIso (F : T ⥤ ModuleCat.{0} ℤ) :
    pointCochains P F ≅ Masullo.Roos.cosimp (coefficient P F) ⋙ forgetLift :=
  NatIso.ofComponents (fun a => (cochainsEquiv P F a).toIntLinearEquiv.toModuleIso) (by
    intro a b θ
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : PointCochain P F a) => funext fun
      (τ : Fin (b.len+1) ⥤ ULiftHom.{1} P.Elements) => ?_)
    have e := (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).down.map_val
    exact congrArg (fun p => ULift.up (F.map (chainLast θ (τ ⋙ underlying P))
      (x (chainMap θ (τ ⋙ underlying P)) p))) e)

end

section
private local instance forgetLift_equiv : forgetLift.IsEquivalence :=
  inferInstanceAs (ModuleCat.restrictScalars
    (ULift.ringEquiv.{0,1} (R := ℤ)).symm.toRingHom).IsEquivalence

variable {J : Type 1} [Category.{1} J]

/-- The Roos comparison uses a coefficient ring in the universe of the
diagram. Transport its resolution along the ring equivalence to `ℤ`. -/
private theorem roosLift (G : J ⥤ ModuleCat.{1} (ULift.{1} ℤ)) :
    ∃ I : InjectiveResolution (G ⋙ forgetLift), Nonempty
      ((QOne).obj ((forgetLift.mapHomologicalComplex upN).obj (Roos.complexFunctor.obj G)) ≅
       (QOne).obj ((lim.mapHomologicalComplex upN).obj I.cocomplex)) := by
  obtain ⟨K, ⟨e⟩⟩ := Roos.exists_injectiveResolution_roos_iso G
  let W := (Functor.whiskeringRight J _ _).obj forgetLift
  have : W.IsEquivalence := inferInstanceAs ((Functor.whiskeringRight J _ _).obj forgetLift).IsEquivalence
  let I : InjectiveResolution (W.obj G) :=
    { cocomplex := (W.mapHomologicalComplex upN).obj K.cocomplex
      injective := fun n => W.injective_obj_of_injective (K.injective n)
      ι := (HomologicalComplex.singleMapHomologicalComplex W upN 0).inv.app G ≫
        (W.mapHomologicalComplex upN).map K.ι }
  refine ⟨I, ?_⟩
  let r := ComplexShape.embeddingUpNat
  let l := (lim : (J ⥤ ModuleCat.{1} (ULift.{1} ℤ)) ⥤ ModuleCat.{1} (ULift.{1} ℤ))
  let i := e ≪≫ DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso l K.cocomplex r)
  let t := forgetLift.mapDerivedCategoryFactors
  let b := Roos.complexFunctor.obj G
  let a := (l.mapHomologicalComplex upN).obj K.cocomplex
  let v := (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := J) forgetLift) upN).app K.cocomplex
  exact ⟨DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso forgetLift b r).symm ≪≫
    (t.app (b.extend r)).symm ≪≫ forgetLift.mapDerivedCategory.mapIso i ≪≫ t.app (a.extend r) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso forgetLift a r) ≪≫ (QOne).mapIso v⟩

variable {T : Type 1} [Category.{0} T] (P : T ⥤ Type) (F : T ⥤ ModuleCat.{0} ℤ)

private theorem pointResolution :
    ∃ I : InjectiveResolution (underlying P ⋙ F ⋙ liftModules), Nonempty
      ((QOne).obj ((pointComplex P).obj F) ≅
       (QOne).obj ((lim.mapHomologicalComplex upN).obj I.cocomplex)) := by
  obtain ⟨I, ⟨i⟩⟩ := roosLift (coefficient P F)
  let e := (alternatingCofaceMapComplex _).mapIso (cosimpIso P F) ≪≫
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      forgetLift).symm.app (Roos.cosimp (coefficient P F))
  exact ⟨I, ⟨(QOne).mapIso e ≪≫ i⟩⟩
end

/-! On the site of affine charts, evaluation of the resolution of a crystal is
exact by GB §6. Consequently its underlying presheaf resolution computes the
same derived limit. -/

section
variable (X : Scheme.{0})
private theorem evalResolution (I : InjectiveResolution (crystallineSheaf X)) :
    let G := sheafToPresheaf (GlobalCris.zariski (integralSituation X)) ModOne
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
  intro G
  let H := integralSituation X
  let F := GlobalCris.structureCrystal H
  have e : ∃ e : ∀ T, (crystallineSheaf X).obj.obj (op T) ≃+
      ((GlobalCris.coefficients H).obj F).obj (op T),
      ∀ T T' (f : T ⟶ T') m,
        e T ((crystallineSheaf X).obj.map f.op m) =
          ((GlobalCris.coefficients H).obj F).map f.op (e T' m) := by
    rw [GlobalCris.coefficients_structureCrystal]
    exact ⟨fun _ => AddEquiv.ulift, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ := e
  exact (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun t =>
    GlobalCris.crystal_resolution_sections F (crystallineSheaf X) e he I t.unop

private theorem smallResolution :
    ∃ I : InjectiveResolution (crystallinePresheaf X), Nonempty
      ((QOne).obj ((lim.mapHomologicalComplex upN).obj I.cocomplex) ≅
       DerivedCategory.Plus.ι.obj (crystallineModules X)) := by
  let J := GlobalCris.zariski (integralSituation X)
  let G := sheafToPresheaf J ModOne
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction J ModOne)
  let I := InjectiveResolution.of (crystallineSheaf X)
  have : QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := evalResolution X I
  let K : InjectiveResolution (G.obj (crystallineSheaf X)) :=
    { cocomplex := (G.mapHomologicalComplex upN).obj I.cocomplex
      injective := fun n => G.injective_obj_of_injective (I.injective n)
      ι := (HomologicalComplex.singleMapHomologicalComplex G upN 0).inv.app (crystallineSheaf X) ≫
        (G.mapHomologicalComplex upN).map I.ι }
  exact ⟨K, ⟨DerivedCategory.Q.mapIso
    (HomologicalComplex.mapExtendIso (G ⋙ lim) I.cocomplex ComplexShape.embeddingUpNat).symm ≪≫
      I.toRightDerivedIso (G ⋙ lim)⟩⟩
end

/-- After taking the limit, changing resolutions is a homotopy equivalence. -/
private def changeResolution {B : Type 1} [Category.{0} B] {G : B ⥤ ModOne}
    (I J : InjectiveResolution G) :
    (QOne).obj ((lim.mapHomologicalComplex upN).obj I.cocomplex) ≅
      (QOne).obj ((lim.mapHomologicalComplex upN).obj J.cocomplex) := by
  let k := (lim : (B ⥤ ModOne) ⥤ ModOne).mapHomotopyEquiv (I.homotopyEquiv J)
  have : IsIso ((QOne).map k.hom) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff k.hom _).mpr k.quasiIso_hom)
  exact asIso ((QOne).map k.hom)

/-- The restriction of the structure modules along `chartPoints` is
definitionally the structure presheaf on affine charts. -/
private theorem comparePoints (X : SmSch) :
    ∃ (I : InjectiveResolution
          (Functor.Elements.π (crystallinePoints.obj X) ⋙ Thickening.structureModules ⋙ liftModules))
      (J : InjectiveResolution (crystallinePresheaf X.obj)),
      Nonempty ((lim.mapHomologicalComplex upN).obj I.cocomplex ≅
        (lim.mapHomologicalComplex upN).obj J.cocomplex) := by
  let F := Functor.Elements.π (crystallinePoints.obj X) ⋙ Thickening.structureModules ⋙ liftModules
  exact (principalPoints X).compare (chartPoints X) (liftsPoints X) F
    (fun _ => AddEquiv.ulift) (fun _ _ => rfl)

end CompareSites

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. For a smooth scheme `X` the value of the functor
`crystallineCohomology` is the cohomology of `𝒪_cris` on the crystalline site of `X` over `(ℤ, 0)`,
`ℤ`-linearly. The thickenings of affine opens of `X` and the thickenings of all affine schemes over
`X` give the same topos-theoretic sections, and `𝒪_cris` has no higher cohomology on affine
thickenings. -/
theorem crystallineCohomology_site (X : SmSch) :
    Nonempty (crystallineCohomology.obj (op X) ≅
      DerivedCategory.Plus.ι.obj (crystallineModules X.obj)) := by
  let h := crystallinePoints.obj X
  let F := Thickening.structureModules
  obtain ⟨e⟩ := pointSingle h F
  obtain ⟨I, ⟨r⟩⟩ := pointResolution h F
  obtain ⟨J, ⟨u⟩⟩ := restrictResolutionULiftHom (Functor.Elements.π h ⋙ F ⋙ liftModules) I
  obtain ⟨K, L, ⟨s⟩⟩ := comparePoints X
  obtain ⟨M, ⟨v⟩⟩ := smallResolution X.obj
  let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{1} ℤ) ⋙ DerivedCategory.Q
  exact ⟨e ≪≫ r ≪≫ Q.mapIso u ≪≫ changeResolution J K ≪≫ Q.mapIso s ≪≫
    changeResolution L M ≪≫ v⟩

/-! ### The maps to the cohomology of the structure sheaf -/

private theorem i3111_pd_of_bot {B C : DividedPowerRing.{0}} (f : B →+* C) (h : B.ideal = ⊥) :
    B.dividedPowers.IsDPMorphism C.dividedPowers f :=
  DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim)

/-- The trivial thickening of a ring by the zero ideal (GB §2.2). -/
@[expose] def trivialObject {A : DividedPowerRing.{0}} (T : CrisBase A) : Cris T where
  B := .of T.R ⊥ (dividedPowersBot T.R)
  alg := T.alg
  compatible := by
    obtain ⟨δ, hδ⟩ := T.extends_pd
    generalize hI : A.ideal.map (algebraMap A T.R) = J at δ hδ
    have heq : (⊥ : Ideal T.R) + A.ideal.map (algebraMap A T.R) = J := by
      rw [Ideal.add_eq_sup, bot_sup_eq, hI]
    clear hI
    subst J
    exact ⟨δ, hδ, i3111_pd_of_bot (B := .of T.R ⊥ (dividedPowersBot T.R))
      (C := .of T.R _ δ) (RingHom.id T.R) rfl⟩
  augmentation := AlgHom.id _ _
  surjective := Function.surjective_id
  ker_eq := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  bounded := ⟨1, 1, by
    dsimp only
    rw [PNat.one_coe, DividedPowers.pdFiltration_one]
    exact Submodule.smul_bot' _⟩

/-- The trivial thickenings `(A, A)` of smooth `ℤ`-algebras. -/
@[expose] def trivialThickening : SmoothZ ⥤ Thickening where
  obj A := ⟨A.obj, trivialObject (integralCrisBase A.obj)⟩
  map f :=
    { base := f.hom
      ring := { f.hom.hom with commutes' := fun n => map_intCast f.hom.hom n }
      pd := by exact i3111_pd_of_bot _ rfl
      aug := fun _ => rfl }

/-- The structure sheaf on smooth `ℤ`-algebras, `A ↦ A` with values in `ℤ`-modules. -/
@[expose] def functions : SmoothZ ⥤ ModuleCat.{0} ℤ :=
  trivialThickening ⋙ Thickening.structureModules

theorem functions_obj (A : SmoothZ) : functions.obj A = ModuleCat.of ℤ A.obj := by rfl

/-- Paper: Complete §I.3.1.1, pp. 73–74. The functor `X ↦ RΓ(X, 𝒪_X)` on smooth schemes over `ℤ`, as
complexes of `ℤ`-modules: the derived sections of `A ↦ A` over the points of `X` with values in
smooth `ℤ`-algebras. -/
@[expose] def functionCohomology : SmSchᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} ℤ) :=
  smoothPoints.op ⋙ pointSections (functions ⋙ CochainComplex.single₀ (ModuleCat.{0} ℤ))

/-- A point with values in a smooth algebra, as a point over its trivial thickening. -/
@[expose] def trivialPoints :
    smoothPoints ⟶ crystallinePoints ⋙ (Functor.whiskeringLeft _ _ _).obj trivialThickening where
  app X := { app := fun A => ↾fun x => x.hom }

/-- Paper: Complete §I.3.1.1, pp. 73–74. The map `RΓ((X/ℤ)_cris, 𝒪_cris) ⟶ RΓ(X, 𝒪_X)`, natural in `X`:
restriction of sections to the trivial thickenings. -/
@[expose] def crystallineToFunctions : crystallineCohomology ⟶ functionCohomology where
  app X := (pointSectionsRestrict trivialThickening
      (Thickening.structureModules ⋙ CochainComplex.single₀ _)).app (op (crystallinePoints.obj X.unop)) ≫
    (pointSections (functions ⋙ CochainComplex.single₀ _)).map (trivialPoints.app X.unop).op
  naturality X X' f := by
    let n₁ := Functor.whiskerLeft crystallinePoints.op (pointSectionsRestrict trivialThickening
      (Thickening.structureModules ⋙ CochainComplex.single₀ _))
    let n₂ := Functor.whiskerRight (NatTrans.op trivialPoints)
      (pointSections (functions ⋙ CochainComplex.single₀ _))
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ n₂.app X') (n₁.naturality f))).trans
      ((Category.assoc _ _ _).trans ((congrArg (n₁.app X ≫ ·) (n₂.naturality f)).trans
        (Category.assoc _ _ _).symm))

/-- Forms of degree zero on a smooth algebra are its elements. -/
@[expose] def degreeZero (A : SmoothZ) : (deRham.obj A).X 0 ⟶ functions.obj A :=
  ModuleCat.ofHom
    ((exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj)).toLinearMap.restrictScalars ℤ)

/-- The projection `Ω^•_{A/ℤ} ⟶ A` to forms of degree zero. -/
@[expose] def formsToFunctions : deRham ⟶ functions ⋙ CochainComplex.single₀ (ModuleCat.{0} ℤ) where
  app A := (CochainComplex.toSingle₀Equiv _ _).symm (degreeZero A)
  naturality A B f := by
    refine (CochainComplex.toSingle₀Equiv _ _).injective ?_
    have h : (deRhamMap f).f 0 ≫ degreeZero B = degreeZero A ≫ functions.map f := by
      refine ModuleCat.hom_ext (LinearMap.ext fun (ω : ⋀[A.obj]^0 (KaehlerDifferential ℤ A.obj)) => ?_)
      obtain ⟨a, rfl⟩ := (exteriorPower.zeroEquiv A.obj
        (KaehlerDifferential ℤ A.obj)).symm.surjective ω
      have hω (C : SmoothZ) (c : C.obj) (v : Fin 0 → KaehlerDifferential ℤ C.obj) :
          exteriorPower.zeroEquiv C.obj (KaehlerDifferential ℤ C.obj)
            (c • exteriorPower.ιMulti C.obj 0 v) = c := by
        rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
      have hs : (exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj)).symm a =
          a • exteriorPower.ιMulti A.obj 0 (fun i : Fin 0 => KaehlerDifferential.D ℤ A.obj i.elim0) :=
        (LinearEquiv.symm_apply_eq _).mpr (hω A a _).symm
      rw [hs]
      exact ((congrArg (exteriorPower.zeroEquiv B.obj (KaehlerDifferential ℤ B.obj))
        (deRhamMap_smul_ιMulti_D f 0 a fun i => i.elim0)).trans (hω B _ _)).trans
          (congrArg f.hom.hom (hω A a _)).symm
    exact (congrArg ((deRhamMap f).f 0 ≫ ·)
      (CochainComplex.toSingle₀Equiv_symm_apply_f_zero (degreeZero B))).trans (h.trans
        (congrArg₂ (· ≫ ·) (CochainComplex.toSingle₀Equiv_symm_apply_f_zero (degreeZero A))
          (CochainComplex.single₀_map_f_zero (functions.map f))).symm)

/-- Paper: Complete §I.3.1.1, pp. 73–74. The map `RΓ_dR(X/ℤ) ⟶ RΓ(X, 𝒪_X)`, natural in `X`: projection to
forms of degree zero. -/
@[expose] def deRhamToFunctions : deRhamCohomology ⟶ functionCohomology :=
  Functor.whiskerLeft smoothPoints.op (pointSectionsMap formsToFunctions)

end Masullo.Complete.UncompletedCrystalline
