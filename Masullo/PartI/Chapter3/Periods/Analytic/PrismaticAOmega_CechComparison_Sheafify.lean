module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Cochains
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Frobenius

/-!
# From Witt vectors of the tilt to the Witt sheaf, on the whole site

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(v)–(vi), p. 46, and Proposition 9.14.
The sheaf `tiltedSheaf` is the inverse limit, along Frobenius, of the sheafifications of the
reductions modulo `p`. The presheaf `U ↦ 𝔸_inf(Ĉ(U))` is formed before any sheafification. We
construct the natural map from this presheaf to the Witt sheaf on all objects of the site.

* `tiltToSheaf`, `tiltToSheaf_proj`: the map on tilts and its components.
* `wittToSheaf`, `wittToSheaf_coeff`: the map on Witt vectors.
* `wittToSheaf_evaluation`: where `p` is not a unit this is `wittEvaluation`.

Scope: the map is not claimed to be injective or surjective. The tilt `specialTilt` is defined for all
rings, so no condition on `p` is needed, and objects with zero sections are included.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale LocalizedTower
open scoped NormedField Valued

section Tilt

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (p : ℕ) [hp : Fact p.Prime]

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "Ĉ" => completedColimit S Γ p

/-- The reduction modulo `p` of the completed sections is the reduction of the sections. -/
def completedReduction : Ĉ ⋙ reduction p ⟶ integralPresheaf S Γ ⋙ reduction p where
  app X := CommRingCat.ofHom (completionMod p ((integralPresheaf S Γ).obj X)).toRingHom
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x =>
    completionMod_natural p ((integralPresheaf S Γ).map f) x)

theorem completedReduction_apply (X : Dᵒᵖ) (x : ModP ((Ĉ).obj X) p) :
    ((completedReduction S Γ p).app X).hom x =
      completionMod p ((integralPresheaf S Γ).obj X) x := by rfl

/-- The component of level `n` of the map from the tilt to the tilted sheaf, before
sheafification. -/
def tiltLevel (n : ℕ) : Ĉ ⋙ specialTilt p ⟶ integralPresheaf S Γ ⋙ reduction p :=
  Functor.whiskerLeft (Ĉ) (tiltProjection p n) ≫ completedReduction S Γ p

theorem tiltLevel_apply (n : ℕ) (X : Dᵒᵖ) (x : SpecialTilt p ((Ĉ).obj X)) :
    ((tiltLevel S Γ p n).app X).hom x =
      completionMod p ((integralPresheaf S Γ).obj X) (tiltCoeff n x) :=
  congrArg (completionMod p ((integralPresheaf S Γ).obj X)) (tiltProjection_apply p n ((Ĉ).obj X) x)

theorem tiltLevel_frob (n : ℕ) :
    tiltLevel S Γ p (n + 1) ≫ Functor.whiskerLeft (integralPresheaf S Γ) (specialFrob p) =
      tiltLevel S Γ p n := by
  refine NatTrans.ext (funext fun X => CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  let e := completionMod p ((integralPresheaf S Γ).obj X)
  have h := (congrArg (· ^ p) (tiltLevel_apply S Γ p (n + 1) X x)).trans
    ((map_pow e (tiltCoeff (n + 1) x) p).symm.trans (congrArg e (tiltCoeff_pow n x)))
  exact (specialFrob_apply p ((integralPresheaf S Γ).obj X) _).trans
    (h.trans (tiltLevel_apply S Γ p n X x).symm)

/-- The compatible maps from the sheafification of the tilt to the Frobenius tower. -/
def tiltSheafCone : Cone (tiltTower S Γ p) where
  pt := (presheafToSheaf _ _).obj ((Ĉ ⋙ specialTilt p) ⋙ liftRing)
  π := NatTrans.ofOpSequence (G := tiltTower S Γ p) (fun n => (presheafToSheaf _ _).map
    (Functor.whiskerRight (tiltLevel S Γ p n) liftRing)) (by
      intro n
      simp only [tiltTower, Functor.ofOpSequence_map_homOfLE_succ]
      change 𝟙 _ ≫ _ = _ ≫ (presheafToSheaf _ _).map
        (Functor.whiskerRight (Functor.whiskerLeft (integralPresheaf S Γ) (specialFrob p)) liftRing)
      rw [Category.id_comp, ← Functor.map_comp, ← Functor.whiskerRight_comp, tiltLevel_frob])

/-- Paper: BMS Definition 5.4(v), p. 46. The natural map from the tilt of the completed sections to the
tilted sheaf. It is the unit of sheafification followed by the map to the inverse limit. -/
def tiltToSheaf : (Ĉ ⋙ specialTilt p) ⋙ liftRing ⟶ (tiltedSheaf S Γ p).obj :=
  toSheafify (ProEtaleSite S) ((Ĉ ⋙ specialTilt p) ⋙ liftRing) ≫
    (limit.lift _ (tiltSheafCone S Γ p)).hom

/-- The components of the map to the tilted sheaf. -/
theorem tiltToSheaf_proj (X : Dᵒᵖ) (x : SpecialTilt p ((Ĉ).obj X)) (n : ℕ) :
    ((limit.π (tiltTower S Γ p) (op n)).hom.app X).hom
        (((tiltToSheaf S Γ p).app X).hom (ULift.up x)) =
      ((toSheafify (ProEtaleSite S) ((integralPresheaf S Γ ⋙ reduction p) ⋙ liftRing)).app X).hom
        (ULift.up (completionMod p ((integralPresheaf S Γ).obj X) (tiltCoeff n x))) := by
  let a := Functor.whiskerRight (tiltLevel S Γ p n) liftRing
  have e := congrArg (fun t => t.hom.app X) (limit.lift_π (tiltSheafCone S Γ p) (op n))
  have he := NatTrans.congr_app (toSheafify_naturality (ProEtaleSite S) a) X
  let u := (toSheafify (ProEtaleSite S) ((Ĉ ⋙ specialTilt p) ⋙ liftRing)).app X
  have h := congrArg (fun t => u ≫ t) e
  refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h.trans he.symm)) (ULift.up x)).trans ?_
  exact congrArg (fun w => ((toSheafify (ProEtaleSite S)
    ((integralPresheaf S Γ ⋙ reduction p) ⋙ liftRing)).app X).hom (ULift.up w))
      (tiltLevel_apply S Γ p n X x)

/-- Two sections of the tilted sheaf with the same components are equal. -/
theorem tiltedSheaf_ext (X : Dᵒᵖ) {x y : (tiltedSheaf S Γ p).obj.obj X}
    (h : ∀ n : ℕ, ((limit.π (tiltTower S Γ p) (op n)).hom.app X).hom x =
      ((limit.π (tiltTower S Γ p) (op n)).hom.app X).hom y) : x = y := by
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)
      (limit.isLimit (tiltTower S Γ p)))
  rintro ⟨n⟩
  exact h n

/-- The map to the tilted sheaf on the sections over one object. -/
def tiltSheafHom (X : Dᵒᵖ) : SpecialTilt p ((Ĉ).obj X) →+* (tiltedSheaf S Γ p).obj.obj X :=
  ((tiltToSheaf S Γ p).app X).hom.comp ULift.ringEquiv.symm.toRingHom

theorem tiltSheafHom_proj (X : Dᵒᵖ) (x : SpecialTilt p ((Ĉ).obj X)) (n : ℕ) :
    ((limit.π (tiltTower S Γ p) (op n)).hom.app X).hom (tiltSheafHom S Γ p X x) =
      ((toSheafify (ProEtaleSite S) ((integralPresheaf S Γ ⋙ reduction p) ⋙ liftRing)).app X).hom
        (ULift.up (completionMod p ((integralPresheaf S Γ).obj X) (tiltCoeff n x))) :=
  tiltToSheaf_proj S Γ p X x n

/-- Restriction along every map of the site. -/
theorem tiltSheafHom_map {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : SpecialTilt p ((Ĉ).obj X)) :
    ((tiltedSheaf S Γ p).obj.map f).hom (tiltSheafHom S Γ p X x) =
      tiltSheafHom S Γ p Y (tiltMap p ((Ĉ).map f).hom x) :=
  (ConcreteCategory.congr_hom ((tiltToSheaf S Γ p).naturality f) (ULift.up x)).symm

/-- Paper: BMS Definition 5.4(vi), p. 46. The natural map from the Witt vectors of the tilt, before
sheafification, to the Witt sheaf. It is defined on all objects of the site and for all restriction
maps. -/
def wittToSheaf : (Ĉ ⋙ specialTilt p ⋙ fullWitt p) ⋙ liftRing ⟶
    (wittSheaf p (tiltedSheaf S Γ p)).obj where
  app X := CommRingCat.ofHom ((WittVector.map (tiltSheafHom S Γ p X)).comp
    (ULift.ringEquiv (R := WittVector p (SpecialTilt p ((Ĉ).obj X)))).toRingHom)
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x => WittVector.ext fun i =>
    (tiltSheafHom_map S Γ p f (WittVector.coeff x.down i)).symm)

/-- The Witt coordinates of the map. -/
theorem wittToSheaf_coeff (X : Dᵒᵖ) (x : WittVector p (SpecialTilt p ((Ĉ).obj X))) (i : ℕ) :
    WittVector.coeff (((wittToSheaf S Γ p).app X).hom (ULift.up x) :
      WittVector p ((tiltedSheaf S Γ p).obj.obj X)) i = tiltSheafHom S Γ p X (x.coeff i) := by rfl

theorem wittToSheaf_apply (X : Dᵒᵖ) (x : WittVector p (SpecialTilt p ((Ĉ).obj X))) :
    ((wittToSheaf S Γ p).app X).hom (ULift.up x) = WittVector.map (tiltSheafHom S Γ p X) x := by rfl

end Tilt

section Evaluation

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime]

local notation "q" => (p : ℕ)
local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "Ĉ" => completedColimit S Γ (p : ℕ)

/-- The components of an element of the tilt `PreTilt`. -/
theorem tiltCoeff_symm {R : Type} [CommRing R] [Fact ¬IsUnit (p.val : R)] (n : ℕ) (x : PreTilt R q) :
    tiltCoeff n ((tiltEquiv q R).symm x) = PreTilt.coeff n x :=
  (coeff_tiltEquiv n _).symm.trans (congrArg (PreTilt.coeff n) ((tiltEquiv q R).apply_symm_apply x))

/-- Where `p` is not a unit in the completed sections, the map on the tilt is `tiltEvaluation`. -/
theorem tiltSheafHom_evaluation (X : Dᵒᵖ) [hn : Fact ¬IsUnit (p.val : ((Ĉ).obj X : CommRingCat))]
    (x : PreTilt ((Ĉ).obj X) q) :
    tiltSheafHom S Γ q X ((tiltEquiv q ((Ĉ).obj X)).symm x) =
      @tiltEvaluation _ _ _ S p hp Γ X ((Ĉ).obj X : CommRingCat) _ hn
        (completionMod q ((integralPresheaf S Γ).obj X)) x := by
  refine tiltedSheaf_ext S Γ q X fun n => (tiltSheafHom_proj S Γ q X _ n).trans
    (Eq.trans ?_ (@tiltEvaluation_coeff _ _ _ S p hp Γ X ((Ĉ).obj X : CommRingCat) _ hn _ x n).symm)
  exact congrArg (fun w => ((toSheafify (ProEtaleSite S)
    ((integralPresheaf S Γ ⋙ reduction q) ⋙ liftRing)).app X).hom
      (ULift.up (completionMod q ((integralPresheaf S Γ).obj X) w))) (tiltCoeff_symm n x)

/-- Paper: BMS Definition 5.4(vi), p. 46, and Proposition 9.14. Where `p` is not a unit in the completed
sections, the map from the presheaf to the Witt sheaf is `wittEvaluation`. -/
theorem wittToSheaf_evaluation (X : Dᵒᵖ) [hn : Fact ¬IsUnit (p.val : ((Ĉ).obj X : CommRingCat))]
    (x : WittVector q (PreTilt ((Ĉ).obj X) q)) :
    ((wittToSheaf S Γ q).app X).hom (ULift.up
        (WittVector.map (tiltEquiv q ((Ĉ).obj X)).symm.toRingHom x)) =
      @wittEvaluation _ _ _ S p hp Γ X ((Ĉ).obj X : CommRingCat) _ hn
        (completionMod q ((integralPresheaf S Γ).obj X)) x := by
  refine Eq.trans ?_ (DFunLike.congr_fun (@wittEvaluation_eq _ _ _ S p hp Γ X
    ((Ĉ).obj X : CommRingCat) _ hn (completionMod q ((integralPresheaf S Γ).obj X))) x).symm
  exact WittVector.ext fun i => tiltSheafHom_evaluation S Γ X (x.coeff i)

variable (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

/-- The constants from `𝒪_C` in the completed sections over any object of the site. -/
@[expose] def siteCompletedBase (X : Dᵒᵖ) : 𝒪[c.C] →+* (Ĉ).obj X :=
  (algebraMap _ (AdicCompletion (Ideal.span {(q : (integralPresheaf S Γ).obj X)})
    ((integralPresheaf S Γ).obj X))).comp ((integralBase S Γ c b).app X).hom

/-- The constants from `𝔸_inf(𝒪_C)` over any object of the site. -/
@[expose] def siteAinfBase (X : Dᵒᵖ) : WittVector q (PreTilt 𝒪[c.C] q) →+*
    (Ĉ ⋙ specialTilt q ⋙ fullWitt q).obj X :=
  WittVector.map ((tiltMap q (siteCompletedBase S Γ c b X)).comp (tiltEquiv q 𝒪[c.C]).symm.toRingHom)

/-- The map on the tilt respects the constants. -/
theorem tiltSheafHom_base (X : Dᵒᵖ) (z : PreTilt 𝒪[c.C] q) :
    tiltSheafHom S Γ q X (tiltMap q (siteCompletedBase S Γ c b X) ((tiltEquiv q 𝒪[c.C]).symm z)) =
      ((tiltBase S Γ c b).app X).hom (ULift.up z) := by
  refine tiltedSheaf_ext S Γ q X fun n => (tiltSheafHom_proj S Γ q X _ n).trans
    (Eq.trans ?_ (tiltBase_proj S Γ c b X z n).symm)
  refine congrArg (fun w => ((toSheafify (ProEtaleSite S)
    ((integralPresheaf S Γ ⋙ reduction q) ⋙ liftRing)).app X).hom (ULift.up w)) ?_
  refine (congrArg (completionMod q ((integralPresheaf S Γ).obj X)) ((tiltCoeff_map _ n _).trans
    (congrArg (ModP.map q (siteCompletedBase S Γ c b X)) (tiltCoeff_symm n z)))).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n z)
  rw [← hy]
  refine (congrArg (completionMod q ((integralPresheaf S Γ).obj X))
    (ModP.map_mk q (siteCompletedBase S Γ c b X) y)).trans ?_
  exact (completionMod_of q _ _).trans (ModP.map_mk q ((integralBase S Γ c b).app X).hom y).symm

/-- Paper: BMS Definition 5.4(vi), p. 46. The map to the Witt sheaf carries the constants from
`𝔸_inf(𝒪_C)` to the scalars `wittBase`. So it is linear for the actual scalar map. -/
theorem wittToSheaf_base (X : Dᵒᵖ) (w : Ainf c) :
    ((wittToSheaf S Γ q).app X).hom (ULift.up (siteAinfBase S Γ c b X w)) =
      ((wittBase S Γ c b).app X).hom (ULift.up w) :=
  WittVector.ext fun i => (tiltSheafHom_base S Γ c b X (WittVector.coeff w i)).trans
    (wittBase_coeff S Γ c b X w i).symm

end Evaluation

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
