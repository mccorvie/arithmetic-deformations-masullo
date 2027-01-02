module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Tilt_Circle
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_AlgToAn

/-!
# The comparison map on the perfectoid Kummer cover of the circle

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3; BS §9. Let `C` be complete and
algebraically closed with ring of integers `𝒪`. Write `Aₘ = 𝒪⟨T^{±1/pᵐ}⟩` and `Bₘ = Aₘ[1/p]` for the
finite levels of the Kummer tower of the circle, `R∞` for the union of the `Aₘ`, `B∞⁺` for its
completion, `B∞ = B∞⁺[1/p]`, and `U∞` for the limit of the adic spaces of the `Bₘ` on the pro-étale
site of the circle.

* `circleUnion_henselian`, `circleLimit_colimit`, `circleLimit_restrict_isIso`: the pair `(R∞, (p))`
  is henselian, and the étale cohomology of `Spec B∞` is the colimit of that of the `Spec Bₘ`.
* `circleLimit_isZero`: the groups `H^n(Spec B∞, ℤ/p)` vanish for `n ≥ 2`.
* `circleAlpha`: the comparison map `H^n(Spec B∞, ℤ/r) → H^n(U∞, ℤ/r)`. It is induced by the
  comparison maps of the levels, and compatible with `fibreComparison` and with `algToAn`.
* `circleAlpha_zero_isIso`, `circleAlpha_one_mono`: the map is an isomorphism in degree zero and
  injective in degree one. With `ℤ/p` coefficients it is injective in all degrees.

Surjectivity in degree one, and vanishing of `H^n(U∞, ℤ/p)` for `n ≥ 2`, are not proved here.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec)
open scoped KummerTorus NormedField Valued
attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "O" => 𝒪[Cyclo.C c]
local notation "q" => (p : ℕ)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

section Algebraic

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `B∞ = B∞⁺[1/p]` of the perfectoid Kummer cover
of the circle. -/
@[expose] def circleLimit : CommRingCat.{0} := (away q).obj (limitRing q 1 O)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pair `(R∞, (p))` for the Kummer tower of the circle
is henselian. -/
theorem circleUnion_henselian :
    HenselianPair (unionRing q 1 O) (Ideal.span {(p.val : unionRing q 1 O)}) :=
  union_henselian q 1 O

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusions of the rings `Bₘ` in `B∞`. -/
@[expose] def circleCocone : Cocone (circleRings c) := limitCocone q 1 O

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale cohomology of `Spec B∞` with coefficients
`ℤ/r` is the colimit of the étale cohomology of the `Spec Bₘ` along the restriction maps. -/
def circleLimit_colimit (r : ℕ) [NeZero r] (n : ℕ) :
    IsColimit ((affineEtale r n).mapCocone (circleCocone c)) :=
  (limitEtaleColimit q 1 O r n).some

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The restriction from `Spec R∞[1/p]` to `Spec B∞` is an
isomorphism on étale cohomology with coefficients `ℤ/r`. -/
theorem circleLimit_restrict_isIso (r : ℕ) [NeZero r] (n : ℕ) :
    IsIso ((affineEtale r n).map ((away q).map (unionToLimit q 1 O))) :=
  union_limit_isIso q 1 O r n

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The étale cohomology
of `Spec B∞` with coefficients `ℤ/p` vanishes in all degrees at least two. -/
theorem circleLimit_isZero (n : ℕ) (hn : 2 ≤ n) : IsZero ((affineEtale q n).obj (circleLimit c)) :=
  circle_isZero c 1 (Localization.Away (p.val : Torus(q, O, KummerTorus.lattice q 1))) n hn

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The étale cohomology
of `Spec B∞` and `Spec B∞♭` with coefficients `ℤ/p` agree in every degree. -/
theorem circleLimit_tilting (n : ℕ) : Nonempty ((affineEtale q n).obj (circleLimit c) ≃+
    (affineEtale q n).obj (CommRingCat.of (Localization.Away (flatPrime c 1)))) :=
  circle_tilting c 1 (Localization.Away (p.val : Torus(q, O, KummerTorus.lattice q 1))) n

end Algebraic

section Alpha
variable [PeriodPair c]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The perfectoid Kummer cover `U∞` of the circle, as an
object of the pro-étale site of its adic space: the limit of the adic spaces of the rings `Bₘ`. -/
@[expose] def circleCover : ProEtale.AnalyticProEtale (fibreTest c circleRing).space
    (test_noetherian (fibreTest c circleRing)) :=
  (circleTower c).limitSpace

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pro-étale cohomology `H^n(U∞, ℤ/r)`. -/
@[expose] def circleCohomology (r n : ℕ) : AddCommGrpCat.{2} := (circleTower c).limitCohomology r n

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map
`α∞ : H^n(Spec B∞, ℤ/r) → H^n(U∞, ℤ/r)` for the perfectoid Kummer cover of the circle. The source is
the colimit of the groups `H^n(Spec Bₘ, ℤ/r)`. -/
def circleAlpha (r : ℕ) [NeZero r] (n : ℕ) :
    (affineEtale r n).obj (circleLimit c) ⟶ circleCohomology c r n :=
  towerAlpha (circleTower c) (fibreTest_uniformizer c circleRing) r n (circleCocone c)
    (circleLimit_colimit c r n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On classes of a level `Spec Bₘ` the map `α∞` is the
comparison map of the level, followed by the pullback to `U∞`. -/
theorem circleAlpha_level (r : ℕ) [NeZero r] (n m : ℕ)
    (x : (affineEtale r n).obj ((circleRings c).obj m)) :
    circleAlpha c r n ((affineEtale r n).map ((circleCocone c).ι.app m) x) =
      (circleTower c).levelToPro (fibreTest_uniformizer c circleRing) m n (Zm r) x :=
  towerAlpha_level (circleTower c) (fibreTest_uniformizer c circleRing) r n (circleCocone c)
    (circleLimit_colimit c r n) m x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The map `α∞` is the only map which restricts to the
comparison maps of the levels. -/
theorem circleAlpha_unique (r : ℕ) [NeZero r] (n : ℕ)
    (f : (affineEtale r n).obj (circleLimit c) ⟶ circleCohomology c r n)
    (h : ∀ (m : ℕ) (x : (affineEtale r n).obj ((circleRings c).obj m)),
      f ((affineEtale r n).map ((circleCocone c).ι.app m) x) =
        (circleTower c).levelToPro (fibreTest_uniformizer c circleRing) m n (Zm r) x) :
    f = circleAlpha c r n :=
  (circleLimit_colimit c r n).hom_ext fun m ↦ AddCommGrpCat.ext fun x ↦
    (h m x).trans (circleAlpha_level c r n m x).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The map of rings from the ring of the circle to
`B∞`. -/
@[expose] def circleToLimit : CommRingCat.of (fibreTest c circleRing).R ⟶ circleLimit c :=
  CommRingCat.ofHom (circleBase c).toRingHom ≫ (circleCocone c).ι.app 0

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pullback from the analytic étale site of the circle
to `U∞`. -/
@[expose] def circleToCover (r n : ℕ) :
    (siteH (AnalyticEtale.topology (affineGeneric c circleRing)) n).obj (Zm r) ⟶
      circleCohomology c r n :=
  AddCommGrpCat.ofHom ((circleTower c).baseToPro n (Zm r))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The map `α∞` is compatible with the
comparison map of the circle. -/
theorem circleAlpha_square (r : ℕ) [NeZero r] (n : ℕ) :
    (affineEtale r n).map (circleToLimit c) ≫ circleAlpha c r n =
      (fibreComparison c circleRing n).app (Zm r) ≫ circleToCover c r n := by
  refine AddCommGrpCat.ext fun x ↦ ?_
  have e : CommRingCat.ofHom (algebraMap (fibreTest c circleRing).R ((circleTower c).level 0)) =
      CommRingCat.ofHom (circleBase c).toRingHom :=
    CommRingCat.hom_ext (RingHom.ext fun y ↦
      ConcreteCategory.congr_hom ((circleRings c).map_id 0) (circleBase c y))
  have h₁ : (affineEtale r n).map (circleToLimit c) x =
      (affineEtale r n).map ((circleCocone c).ι.app 0)
        ((affineEtale r n).map (CommRingCat.ofHom (circleBase c).toRingHom) x) :=
    ConcreteCategory.congr_hom ((affineEtale r n).map_comp _ _) x
  have h₂ : (affineEtale r n).map (CommRingCat.ofHom (circleBase c).toRingHom) x =
      (IntegralEtale.finiteEtaleMap (sp (algebraMap (fibreTest c circleRing).R
        ((circleTower c).level 0))) n).app (Zm r) x :=
    (congrArg (fun g ↦ (affineEtale r n).map g x) e.symm).trans <|
      (EtaleComparison.finiteEtaleMap_apply _ n _ x).trans
        (finiteEtaleMap_eq_constantPullback _ n _ x).symm
  refine (congrArg (circleAlpha c r n) h₁).trans ((circleAlpha_level c r n 0 _).trans ?_)
  refine (congrArg ((circleTower c).levelToPro _ 0 n (Zm r)) h₂).trans ?_
  refine ((circleTower c).levelToPro_base (fibreTest_uniformizer c circleRing) 0 n (Zm r) x).trans
    (congrArg ((circleTower c).baseToPro n (Zm r)) ?_)
  exact (affinoidComparison_apply (fibreTest c circleRing) _ n (Zm r) x).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreComparison_def c circleRing n) (Zm r))
      x).symm

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The map `α∞` is compatible with
the global comparison map `algToAn`: let `Y` be a scheme over `C` with an affine cover, and let
`f` be a morphism over `C` from the algebraic circle to `Y`. The pullback of a class of `Y` to
`Spec B∞`, followed by `α∞`, is the pullback of its analytification to `U∞`. -/
theorem circleAlpha_algToAn (D : SchemeCover (genericStructure c circleRing)) {Y : Scheme.{0}}
    {t : Y ⟶ Spec (CommRingCat.of c.C)} (E : SchemeCover t)
    (f : Spec (CommRingCat.of (Period.coordinates c circleRing).D) ⟶ Y)
    (hf : f ≫ t = genericStructure c circleRing) (r : ℕ) [NeZero r] (n : ℕ) :
    (IntegralEtale.finiteEtaleMap f n ≫
        IntegralEtale.finiteEtaleMap (sp (fibrePoint c circleRing)) n).app (Zm r) ≫
          (affineEtale r n).map (circleToLimit c) ≫ circleAlpha c r n =
      (algToAn E n ≫ analyticRestriction (locallyNoetherian E) (fibre_noetherian c circleRing)
        (fibreChart c circleRing D ≫ D.map E f hf) n).app (Zm r) ≫ circleToCover c r n := by
  have h := congrArg (fun g ↦ NatTrans.app g (Zm r))
    (algToAn_chart_square_unconditional c circleRing D E f hf n)
  refine (congrArg (_ ≫ ·) (circleAlpha_square c r n)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ circleToCover c r n) h)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3 in degree zero. The map `α∞` is an
isomorphism in degree zero. -/
theorem circleAlpha_zero_isIso (r : ℕ) [NeZero r] : IsIso (circleAlpha c r 0) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (towerAlpha_zero_bijective (circleTower c) (fibreTest_uniformizer c circleRing) r
      (circleCocone c) (circleLimit_colimit c r 0))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3 in degree one. The map `α∞` is
injective in degree one. -/
theorem circleAlpha_one_mono (r : ℕ) [NeZero r] : Mono (circleAlpha c r 1) :=
  (AddCommGrpCat.mono_iff_injective _).mpr
    (towerAlpha_one_injective (circleTower c) (fibreTest_uniformizer c circleRing) r
      (circleCocone c) (circleLimit_colimit c r 1))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. With coefficients `ℤ/p` the map `α∞`
is injective in every degree, since its source vanishes in degrees at least two. -/
theorem circleAlpha_mono (n : ℕ) :
    letI : NeZero q := ⟨hp.out.ne_zero⟩
    Mono (circleAlpha c q n) := by
  let : NeZero q := ⟨hp.out.ne_zero⟩
  match n with
  | 0 =>
    have := circleAlpha_zero_isIso c q
    infer_instance
  | 1 => exact circleAlpha_one_mono c q
  | n + 2 =>
    exact ⟨fun f g _ ↦ (circleLimit_isZero c (n + 2) (Nat.le_add_left 2 n)).eq_of_tgt f g⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. In degrees at least two the map `α∞`
with coefficients `ℤ/p` is an isomorphism exactly if `H^n(U∞, ℤ/p)` vanishes. -/
theorem circleAlpha_isIso_iff (n : ℕ) (hn : 2 ≤ n) :
    letI : NeZero q := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c q n) ↔ IsZero (circleCohomology c q n) := by
  let : NeZero q := ⟨hp.out.ne_zero⟩
  have h := circleLimit_isZero c n hn
  exact ⟨fun _ ↦ h.of_iso (asIso (circleAlpha c q n)).symm,
    fun h' ↦ isIso_of_isInitial h.isInitial h'.isInitial _⟩

end Alpha

end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
