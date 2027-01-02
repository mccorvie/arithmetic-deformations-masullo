module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.NerveRoos
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.PrismaticNerve
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Residues
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge

/-! Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Construction 4.17,
p. 42. The Čech–Alexander diagrams of R over P and of its base change over Q, as nerves on the
two prismatic sites, together with the map between them over the change of tests. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.PrismaticPoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite

universe u

section Equivalence

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D] {F : SimplexCategory ⥤ C}

/-- An equivalence preserves nerves of weakly initial objects. -/
theorem isNerve_comp (hF : ChaoticNerve.IsNerve F) (Φ : C ⥤ D) [Φ.IsEquivalence] :
    ChaoticNerve.IsNerve (F ⋙ Φ) where
  weak d := (hF.weak (Φ.objPreimage d)).map fun s => Φ.map s ≫ (Φ.objObjPreimageIso d).hom
  glue n d v := by
    let e := Φ.objObjPreimageIso d
    obtain ⟨g, hg, hu⟩ := hF.glue n (Φ.objPreimage d) fun i => Φ.preimage (v i ≫ e.inv)
    refine ⟨Φ.map g ≫ e.hom, fun i => ?_, fun g' hg' => ?_⟩
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom)
        ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map (hg i)).trans (Φ.map_preimage _)))).trans ?_)
      rw [Category.assoc, e.inv_hom_id]
      exact Category.comp_id _
    · refine (Iso.comp_inv_eq e).mp ?_
      refine (Φ.map_preimage _).symm.trans (congrArg Φ.map (hu _ fun i => Φ.map_injective ?_))
      refine (Φ.map_comp _ _).trans ((congrArg (Φ.map _ ≫ ·) (Φ.map_preimage _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) (hg' i)).trans
          (Φ.map_preimage _).symm)))

end Equivalence

section SiteEquivalence

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {X Y : PadicFormalTarget P}

/-- An isomorphism of targets is an equivalence of the sites of pointed tests. -/
theorem siteMap_isEquivalence (e : X ≅ Y) : (siteMap e.hom).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (siteMap e.hom) (siteMap e.inv)
    (eqToIso (by rw [← siteMap_comp, e.hom_inv_id, siteMap_id]))
    (eqToIso (by rw [← siteMap_comp, e.inv_hom_id, siteMap_id]))).isEquivalence_functor

end SiteEquivalence

variable {p : Nat.Primes} [Fact p.val.Prime] {P Q : BP.{u} p.val} (f : P ⟶ Q)
  {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {Y : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal)}

/-- The map u exhibits Spec Y as the pullback of Spec R along the residue map of f. -/
@[expose] def IsTwist (u : R →+* Y) : Prop :=
  IsPullback (Spec.map (CommRingCat.ofHom u)) (structureMap Q Y) (structureMap P R)
    (Spec.map (CommRingCat.ofHom (residueMap f)))

variable {f} {u : R →+* Y}

private theorem source_cartesian (hu : IsTwist f u) (n : ℕ) :
    IsPullback (toSpec Q Y n ≫ Spec.map (CommRingCat.ofHom u)) ((target Q Y).proj n)
      (structureMap P R) (baseMap Q n ≫ Spec.map (CommRingCat.ofHom (residueMap f))) :=
  (IsPullback.of_hasPullback (structureMap Q Y) (baseMap Q n)).paste_horiz hu

variable (f R) in
private theorem bc_cartesian (n : ℕ) :
    IsPullback (bcFst f (target P R) n ≫ toSpec P R n) ((bc f (target P R)).proj n)
      (structureMap P R) (baseMap Q n ≫ Spec.map (CommRingCat.ofHom (residueMap f))) := by
  rw [← Prismatic.level_square]
  exact (IsPullback.of_hasPullback ((target P R).proj n) (baseChangeLevel f n)).paste_horiz
    (IsPullback.of_hasPullback (structureMap P R) (baseMap P n))

private theorem source_step (n : ℕ) :
    (target Q Y).step n ≫ toSpec Q Y (n + 1) ≫ Spec.map (CommRingCat.ofHom u) =
      toSpec Q Y n ≫ Spec.map (CommRingCat.ofHom u) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toSpec_step Q Y n))

variable (f R) in
private theorem bc_step (n : ℕ) :
    (bc f (target P R)).step n ≫ bcFst f (target P R) (n + 1) ≫ toSpec P R (n + 1) =
      bcFst f (target P R) n ≫ toSpec P R n := by
  rw [← Category.assoc, bcFst_step, Category.assoc, toSpec_step]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The formal target of the base changed ring is the
base change of the formal target. -/
def twistIso (hu : IsTwist f u) : target Q Y ≅ bc f (target P R) where
  hom := Prismatic.sameFibre (structureMap P R) _ _ (source_cartesian hu) (bc_cartesian f R)
    source_step (bc_step f R)
  inv := Prismatic.sameFibre (structureMap P R) _ _ (bc_cartesian f R) (source_cartesian hu)
    (bc_step f R) source_step
  hom_inv_id := PadicFormalTarget.Hom.ext (funext fun n =>
    (IsPullback.isoIsPullback _ _ (source_cartesian hu n) (bc_cartesian f R n)).hom_inv_id)
  inv_hom_id := PadicFormalTarget.Hom.ext (funext fun n =>
    (IsPullback.isoIsPullback _ _ (bc_cartesian f R n) (source_cartesian hu n)).hom_inv_id)

theorem twistIso_fst (hu : IsTwist f u) (n : ℕ) :
    (twistIso hu).hom.app n ≫ bcFst f (target P R) n ≫ toSpec P R n =
      toSpec Q Y n ≫ Spec.map (CommRingCat.ofHom u) :=
  IsPullback.isoIsPullback_hom_fst _ _ (source_cartesian hu n) (bc_cartesian f R n)

/-- The point of the source site under a point of the base changed ring. -/
theorem residue_project (hu : IsTwist f u) {U : Under Q} (x : testPoint Q (target Q Y) U) (n : ℕ) :
    residue P R ((projectPoint f (target P R)).app U
      ((pointMap (twistIso hu).hom).app U x)) n = (residue Q Y x n).comp u := by
  refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_)
  refine (residue_spec P R ((projectPoint f (target P R)).app U
    ((pointMap (twistIso hu).hom).app U x)) n).trans ?_
  refine Eq.trans ?_ (Spec.map_comp (CommRingCat.ofHom u) (CommRingCat.ofHom (residue Q Y x n))).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (residue_spec Q Y x n).symm)
  refine (Category.assoc (x.app n ≫ (twistIso hu).hom.app n) (bcFst f (target P R) n) _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (x.app n ≫ ·) (twistIso_fst hu n)).trans (Category.assoc _ _ _).symm

section Nerves

/-- The nerve of E on the site of its target, with the variance of coefficients. -/
@[expose] def siteNerve (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (E : RelativeCech p R) : SimplexCategory ⥤ (Site P (target P R))ᵒᵖ :=
  nerve P E hP ⋙ (opOpEquivalence (Pointed P R)).inverse

theorem siteNerve_isNerve (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (E : RelativeCech p R) : ChaoticNerve.IsNerve (siteNerve hP E) :=
  @isNerve_comp _ (Site P (target P R))ᵒᵖ _ _ _ (nerve_isNerve P E hP) _
    (opOpEquivalence (Pointed P R)).isEquivalence_inverse

/-- The nerve of E' on the site of the base changed target. -/
@[expose] def twistNerve (hu : IsTwist f u)
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)}) (E' : RelativeCech p Y) :
    SimplexCategory ⥤ (Site Q (bc f (target P R)))ᵒᵖ :=
  siteNerve hQ E' ⋙ (siteMap (twistIso hu).hom).op

theorem twistNerve_isNerve (hu : IsTwist f u)
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)}) (E' : RelativeCech p Y) :
    ChaoticNerve.IsNerve (twistNerve hu hQ E') := by
  have := siteMap_isEquivalence (twistIso hu)
  exact isNerve_comp (siteNerve_isNerve hQ E') _

/-- A map of the diagrams over f, compatible with δ-structures and points. -/
structure Lift (f : P ⟶ Q) (u : R →+* Y) (E : RelativeCech p R) (E' : RelativeCech p Y) where
  map (a : SimplexCategory) : E.rings.obj a →+* E'.rings.obj a
  base (a : SimplexCategory) (t : P.obj.carrier) : map a (algebraMap P.obj.carrier (E.rings.obj a) t) =
    algebraMap Q.obj.carrier (E'.rings.obj a) (f.hom.toRingHom t)
  delta (a : SimplexCategory) (x : E.rings.obj a) :
    map a ((E.point a).delta.delta x) = (E'.point a).delta.delta (map a x)
  mark (a : SimplexCategory) (r : R) (x : E.rings.obj a) :
    (E.point a).mark r = Ideal.Quotient.mk _ x →
      (E'.point a).mark (u r) = Ideal.Quotient.mk _ (map a x)
  natural {a b : SimplexCategory} (θ : a ⟶ b) (x : E.rings.obj a) :
    map b ((E.rings.map θ).hom x) = (E'.rings.map θ).hom (map a x)

variable {E : RelativeCech p R} {E' : RelativeCech p Y}

/-- The map of tests underlying one degree of the lift. -/
@[expose] def liftTest (j : Lift f u E E') (a : SimplexCategory) :
    testOf P (E.point a) ⟶ (Under.map f).obj (testOf Q (E'.point a)) :=
  homOf P (E.point a) (U := (Under.map f).obj (testOf Q (E'.point a))) (j.map a)
    (fun t => (j.base a t).trans
      (Prism.Hom.comp_apply (testOf Q (E'.point a)).hom.hom f.hom t).symm) (j.delta a)

theorem liftTest_point (hu : IsTwist f u)
    (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)}) (j : Lift f u E E') (a : SimplexCategory) :
    (points P (target P R)).map (liftTest j a) (pointOf P (E.point a)) =
      (projectPoint f (target P R)).app (testOf Q (E'.point a))
        ((pointMap (twistIso hu).hom).app _ (pointOf Q (E'.point a))) := by
  refine homOf_point P _ _ _ _ hP _ fun r y h => ?_
  let U := testOf Q (E'.point a)
  have e : residue Q Y (pointOf Q (E'.point a)) 0 (u r) =
      Ideal.Quotient.mk (testIdeal U.right 0) (j.map a y) :=
    (quot hQ U 0).injective (markHom_pointOf Q (E'.point a) hQ (j.mark a r y h))
  exact congrArg (quot hP ((Under.map f).obj U) 0)
    ((DFunLike.congr_fun (residue_project hu (pointOf Q (E'.point a)) 0) r).trans e)

/-- The map of nerves over the change of tests. -/
@[expose] def nerveLift (hu : IsTwist f u)
    (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)}) (j : Lift f u E E') :
    siteNerve hP E ⟶ twistNerve hu hQ E' ⋙ changeTestsSite f (target P R) where
  app a := Quiver.Hom.op (Quiver.Hom.op (ULift.up (Functor.Elements.homMk (liftTest j a)
    (liftTest_point hu hP hQ j a))))
  naturality a b θ := by
    apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
    apply Functor.Elements.hom_ext
    refine test_hom_ext P _ fun x => ?_
    refine (Prism.Hom.comp_apply (liftTest j b).right.hom (testMapOf P E θ).right.hom x).trans
      (Eq.trans ?_ (Prism.Hom.comp_apply ((Under.map f).map (testMapOf Q E' θ)).right.hom
        (liftTest j a).right.hom x).symm)
    exact j.natural θ x

end Nerves

end Masullo.ADIV.PrimeComparison.PrismaticPoints
