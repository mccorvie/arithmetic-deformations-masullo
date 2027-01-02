module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Spectra
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionBC_Quotient
import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# Crystalline quotient tests on the marked diagram

Complete, Theorem II.3.8.2.1, pp. 208–209, display (II.3.8.2.3).
We work on pairs of charts and simplices. First use the marked points on the
Adams diagonals themselves. The universal arrows to tests over the crystalline
projection then descend all substitutions, including those that change charts.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open Prismatic ProjectionBC HodgeTateChart MarkedDescent

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π₀" => crystallineProjection p N
local notation "Y₀" => adamsOver p N f
local notation "L" => DiagonalChart f × SimplexCategory

section Source

local notation "aff" C:arg => @affineDiagram A _ G N p _
  (Finite.sections C) _ _ (Finite.chart N C) (IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f)
  (base_map C) (M.diagram C)
local notation "push" C:arg => @pushTests A _ G X (Spec (CommRingCat.of (Finite.sections C)))
  f (IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f) N p _
  (IsAffineOpen.fromSpec (DiagonalChart.affine C)) rfl

/-- The marked refinement preserves the δ-structure and the point at each precision. -/
@[expose] def chartArrow {C D : DiagonalChart f} (g : C ⟶ D) (a : SimplexCategory) :
    ((aff C) ⋙ (push C)).obj a ⟶ ((aff D) ⋙ (push D)).obj a :=
  let d := (@affineMap A _ G N p _
    (Finite.sections C) _ _ (Finite.chart N C) (Finite.sections D) _ _ (Finite.chart N D)
    (C.affine.fromSpec ≫ f) (D.affine.fromSpec ≫ f) (base_map C) (base_map D)
    (Finite.restriction g) (specMap_over g)
    (M.diagram C) (M.diagram D) (M.refine g) (by
      obtain ⟨_, hr, hd⟩ := M.refine_restricts g
      exact isRestriction_of_restricts hr hd)).app a
  { ring := d.ring
    delta := d.delta
    point := fun n => by
      refine Eq.trans (congrArg (((aff D).obj a).point n ≫ ·) (specMap_inclusion g).symm) ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ C.affine.fromSpec) (d.point n)).trans (Category.assoc _ _ _)) }

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Regard the marked points as points
of the whole scheme by composing with the chart inclusions. -/
@[expose] def fixedTests : L ⥤ FixedSpaceTest f N p where
  obj i := ((aff i.1) ⋙ (push i.1)).obj i.2
  map {i j} g := M.chartArrow g.1 i.2 ≫ ((aff j.1) ⋙ (push j.1)).map g.2
  map_id i := FixedSpaceTest.Hom.ext (M.algebras.map_id i)
  map_comp g h := FixedSpaceTest.Hom.ext (M.algebras.map_comp g h)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The marked diagram evaluated in
pointed tests of the Adams pullback over the completed prism. -/
@[expose] def adamsTests : L ⥤ (Site 𝐏 Y₀)ᵒᵖ :=
  M.fixedTests ⋙ (chosenTestIdentification f N p).equivalence.inverse

/-- The coefficient identification carries the prism maps to the marked substitutions. -/
@[expose] def adamsTestsIso : M.adamsTests ⋙ deltaRings 𝐏 Y₀ ≅ M.algebras :=
  Functor.isoWhiskerLeft M.fixedTests
    (Iso.inverseCompIso (chosenTestIdentification f N p).ringIso)

end Source

section Reflection

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (φ : P ⟶ Q)
  {Z : PadicFormalTarget P} {J : Type u} [SmallCategory J]
  (F : J ⥤ (Site P Z)ᵒᵖ)

private theorem kernel_le {T : Under P} {V : Under Q} (q : T ⟶ (Under.map φ).obj V) :
    fibreIdeal φ T ≤ RingHom.ker q.right.hom.toRingHom := by
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  have h := congrArg (fun k : P ⟶ V.right => k.hom.toRingHom a) (Under.w q)
  refine (Prism.Hom.comp_apply q.right.hom T.hom.hom a).symm.trans (h.trans ?_)
  refine (Prism.Hom.comp_apply V.hom.hom φ.hom a).trans ?_
  exact (congrArg V.hom.hom.toRingHom (RingHom.mem_ker.mp ha)).trans (map_zero _)

local notation "U" => toUnder P Z
local notation "Φ" => changeTestsSite φ Z
local notation "T" i:arg => Functor.obj (U) (F.obj i)
local notation "q" τ:arg i:arg => CategoryTheory.Functor.map (U) (NatTrans.app τ i)

/-- The reflection argument of CrystallineProjectionBC_Nerve with the entire
index category in place of a single cosimplicial direction. -/
private theorem reflectTests (hs : Function.Surjective φ.hom.toRingHom)
    (hQ : Q.obj.prism.ideal = Ideal.span {(l : Q.obj.carrier)})
    (h : ∀ i, IsLeftRegular (l : (T i).right.obj.carrier ⧸ fibreIdeal φ (T i)) ∧
      IsAdicComplete (Ideal.span {(l : (T i).right.obj.carrier ⧸ fibreIdeal φ (T i))})
        ((T i).right.obj.carrier ⧸ fibreIdeal φ (T i))) :
    ∃ (D : J ⥤ (Site Q (bc φ Z))ᵒᵖ) (τ : F ⟶ D ⋙ Φ), ∀ i,
      IsReflection Φ (τ.app i) ∧ Function.Surjective (q τ i).right.hom.toRingHom ∧
      RingHom.ker (q τ i).right.hom.toRingHom = fibreIdeal φ (T i) := by
  choose V r hr hk using fun i => exists_quotientTest φ (T i) hs hQ (h i).1 (h i).2
  let x (i : J) : testPoint P Z (T i) := (ULift.down (F.obj i).unop.unop).2
  let y (i : J) := siteObj (bc φ Z) (V i) (pushPoint φ (r i) (x i))
  let a (i : J) : F.obj i ⟶ (Φ).obj (y i) := pushArrow φ (r i) (x i)
  have hu (i : J) : IsReflection Φ (a i) :=
    pushArrow_isReflection φ (r i) hs (hr i) (hk i) (x i)
  let m {i j : J} (g : i ⟶ j) := (hu i (y j) (F.map g ≫ a j)).exists.choose
  have hm {i j : J} (g : i ⟶ j) : a i ≫ (Φ).map (m g) = F.map g ≫ a j :=
    (hu i (y j) (F.map g ≫ a j)).exists.choose_spec
  let D : J ⥤ (Site Q (bc φ Z))ᵒᵖ :=
    { obj := y
      map := m
      map_id := fun i => (hu i).hom_ext (by
        rw [hm, F.map_id, (Φ).map_id, Category.id_comp, Category.comp_id])
      map_comp := fun {i j k} g b => (hu i).hom_ext (by
        rw [hm, F.map_comp, (Φ).map_comp, ← Category.assoc, hm, Category.assoc,
          Category.assoc, hm]) }
  exact ⟨D, ⟨a, fun _ _ g => (hm g).symm⟩, fun i =>
    ⟨hu i, hr i, le_antisymm (fun t ht => hk i t ht) (kernel_le φ (r i))⟩⟩

end Reflection

section Conditions

private theorem transportConditions {R W : Type u} [CommRing R] [CommRing W]
    (e : R ≃+* W) (n : ℕ) (hr : IsLeftRegular (n : W))
    (hc : IsAdicComplete (Ideal.span {(n : W)}) W) :
    IsLeftRegular (n : R) ∧ IsAdicComplete (Ideal.span {(n : R)}) R := by
  constructor
  · intro x y h
    exact e.injective (hr (by simpa only [map_mul, map_natCast] using congrArg e h))
  · refine (IsAdicComplete.congr_ringEquiv (Ideal.span {(n : R)}) e).mp ?_
    rwa [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem fibreIdeal_eq (T : Under 𝐏) :
    fibreIdeal π₀ T = (IB).map T.hom.hom.toRingHom :=
  congrArg (Ideal.map T.hom.hom.toRingHom) (Ideal.mk_ker (I := IB))

local notation "T" i:arg => CategoryTheory.Functor.obj (toUnder 𝐏 Y₀)
  (CategoryTheory.Functor.obj (adamsTests M) i)

/-- Adaptation of the private test_conditions in CrystallineProjectionBC.
For marked Adams terms the completed ordinary PD envelopes supply both inputs. -/
private theorem markedConditions (i : L) :
    IsLeftRegular (p.val : (T i).right.obj.carrier ⧸ fibreIdeal π₀ (T i)) ∧
    IsAdicComplete (Ideal.span {(p.val : (T i).right.obj.carrier ⧸ fibreIdeal π₀ (T i))})
      ((T i).right.obj.carrier ⧸ fibreIdeal π₀ (T i)) := by
  let e := (cartierFibre IB).mapIso (M.adamsTestsIso.app i) ≪≫ M.fibreIso.app i
  let k : (T i).right.obj.carrier ⧸ fibreIdeal π₀ (T i) ≃+* completedPD p N i.1 i.2.len :=
    (Ideal.quotEquivOfEq (fibreIdeal_eq (T i))).trans (CommAlgCat.algEquivOfIso e).toRingEquiv
  exact transportConditions k p.val (completedPD_regular p N i.1 i.2.len)
    (completedPD_complete p i.1 i.2.len)

end Conditions

local notation "Z" => bc π₀ Y₀

variable (f p N) in
/-- The Frobenius twist over the residue of the crystalline prism. -/
@[expose] def twistedTarget : PadicFormalTarget 𝐐 :=
  twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
    (crystallineBP_isCrystalline p N)
    (pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))))

local notation "W" => twistedTarget f p N
local notation "Φ" => changeTestsSite π₀ Y₀

/-- The marked diagram with the points forgotten, before reduction. -/
@[expose] def completedTests : L ⥤ Under 𝐏 := M.adamsTests ⋙ toUnder 𝐏 Y₀

private theorem hasQuotients :
    ∃ (D : L ⥤ (Site 𝐐 Z)ᵒᵖ) (τ : M.adamsTests ⟶ D ⋙ Φ), ∀ i,
      IsReflection Φ (τ.app i) ∧
      Function.Surjective ((toUnder 𝐏 Y₀).map (τ.app i)).right.hom.toRingHom ∧
      RingHom.ker ((toUnder 𝐏 Y₀).map (τ.app i)).right.hom.toRingHom =
        fibreIdeal π₀ (M.completedTests.obj i) :=
  reflectTests π₀ M.adamsTests (Ideal.Quotient.mk_surjective (I := IB)) rfl M.markedConditions

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Pointed quotient tests on the
base change of the Adams pullback, functorial in both indices. -/
def pointedQuotientTests : L ⥤ (Site 𝐐 Z)ᵒᵖ := M.hasQuotients.choose

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The natural square over the actual
change of pointed tests along the projection of prisms. -/
def changeTestsSquare : M.adamsTests ⟶ M.pointedQuotientTests ⋙ Φ :=
  M.hasQuotients.choose_spec.choose

/-- Every component is universal among arrows to pointed tests over the projection. -/
theorem changeTestsSquare_universal (i : L) :
    IsReflection Φ (M.changeTestsSquare.app i) :=
  (M.hasQuotients.choose_spec.choose_spec i).1

/-- The quotient tests as prisms under the crystalline base. -/
@[expose] def quotientTests : L ⥤ Under 𝐐 := M.pointedQuotientTests ⋙ toUnder 𝐐 Z

/-- Quotient arrows in the category under the completed base. -/
@[expose] def quotientArrows : M.completedTests ⟶ M.quotientTests ⋙ Under.map π₀ :=
  Functor.whiskerRight M.changeTestsSquare (toUnder 𝐏 Y₀)

theorem quotientArrows_surjective (i : L) :
    Function.Surjective (M.quotientArrows.app i).right.hom.toRingHom :=
  (M.hasQuotients.choose_spec.choose_spec i).2.1

/-- The kernel is exactly the extension of IB to the given marked test. -/
theorem quotientArrows_ker (i : L) :
    RingHom.ker (M.quotientArrows.app i).right.hom.toRingHom =
      (IB).map (M.completedTests.obj i).hom.hom.toRingHom :=
  (M.hasQuotients.choose_spec.choose_spec i).2.2.trans (fibreIdeal_eq _)

/-- Projecting the quotient point at any precision gives the original point
precomposed with the map of spectra induced by the quotient arrow. -/
theorem changeTestsSquare_point (i : L) (n : ℕ) :
    (ULift.down (M.pointedQuotientTests.obj i).unop.unop).2.app n ≫ bcFst π₀ Y₀ n =
      testMap (M.quotientArrows.app i).right n ≫
        (ULift.down (M.adamsTests.obj i).unop.unop).2.app n :=
  congrArg (fun z => testPoint.app z n)
    (ULift.down (M.changeTestsSquare.app i).unop.unop).map_val.symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Transport the quotient points
through the geometric identification with the twisted special fibre. -/
@[expose] def twistedTests : L ⥤ (Site 𝐐 W)ᵒᵖ :=
  M.pointedQuotientTests ⋙ (siteMap (P := 𝐐) (X := Z) (Y := W) (adamsTwistIso p N f).hom).op

section Forget

private theorem forgetPost {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
    {V V₁ : PadicFormalTarget P} {J : Type u} [SmallCategory J]
    (D : J ⥤ (Site P V)ᵒᵖ) (v : V ⟶ V₁) :
    (D ⋙ (siteMap v).op) ⋙ toUnder P V₁ = D ⋙ toUnder P V := rfl

end Forget

/-- The twisted points have the very same quotient prisms. -/
theorem twistedTests_under : M.twistedTests ⋙ toUnder 𝐐 W = M.quotientTests :=
  forgetPost (P := 𝐐) (V := Z) (V₁ := W) M.pointedQuotientTests (adamsTwistIso p N f).hom

section Algebra

variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem quotientIso_exists (D : CommAlgCat.{u} R) (E : CommAlgCat.{u} (R ⧸ I))
    (q : D →+* E) (hs : Function.Surjective q)
    (hk : RingHom.ker q = I.map (algebraMap R D))
    (hb : ∀ r, q (algebraMap R D r) = algebraMap (R ⧸ I) E (Ideal.Quotient.mk I r)) :
    ∃ e : E ≅ (cartierFibre I).obj D, ∀ x : D,
      e.hom.hom (q x) = Ideal.Quotient.mk (I.map (algebraMap R D)) x := by
  let k := (RingHom.quotientKerEquivOfSurjective hs).symm.trans (Ideal.quotEquivOfEq hk)
  have h (x : D) : k (q x) = Ideal.Quotient.mk (I.map (algebraMap R D)) x :=
    (congrArg (Ideal.quotEquivOfEq hk)
      (RingHom.quotientKerEquivOfSurjective_symm_apply hs x)).trans (Ideal.quotEquivOfEq_mk hk x)
  let e : E ≃ₐ[R ⧸ I] (cartierFibre I).obj D :=
    AlgEquiv.ofCommutes k fun s => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact (congrArg k (hb r).symm).trans (h _)
  exact ⟨CommAlgCat.isoMk e, h⟩

private theorem quotientDiagramIso_exists {J : Type u} [SmallCategory J]
    (D : J ⥤ CommAlgCat.{u} R) (E : J ⥤ CommAlgCat.{u} (R ⧸ I))
    (q : ∀ i, D.obj i →+* E.obj i) (hs : ∀ i, Function.Surjective (q i))
    (hk : ∀ i, RingHom.ker (q i) = I.map (algebraMap R (D.obj i)))
    (hb : ∀ i r, q i (algebraMap R (D.obj i) r) =
      algebraMap (R ⧸ I) (E.obj i) (Ideal.Quotient.mk I r))
    (hn : ∀ {i j} (g : i ⟶ j) (x : D.obj i), (E.map g).hom (q i x) = q j ((D.map g).hom x)) :
    ∃ e : E ≅ D ⋙ cartierFibre I, ∀ i (x : D.obj i),
      (e.hom.app i).hom (q i x) = Ideal.Quotient.mk (I.map (algebraMap R (D.obj i))) x := by
  choose k h using fun i => quotientIso_exists I _ _ (q i) (hs i) (hk i) (hb i)
  refine ⟨NatIso.ofComponents k ?_, h⟩
  intro i j g
  refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := hs i y
  exact (congrArg (k j).hom.hom (hn g x)).trans ((h j _).trans
    ((cartierFibre_map_mk I (D.map g) x).symm.trans
      (congrArg ((cartierFibre I).map (D.map g)).hom (h i x).symm)))

end Algebra

local notation "src" => adamsTests M ⋙ deltaRings 𝐏 Y₀
local notation "tgt" => quotientTests M ⋙ underAlgebras 𝐐

private theorem fibreIso_exists :
    ∃ e : tgt ≅ M.fibre, ∀ i (x : (src).obj i),
      (e.hom.app i).hom ((M.quotientArrows.app i).right.hom.toRingHom x) =
        markedClass (M.diagram i.1) i.2 ((M.adamsTestsIso.hom.app i).hom x) := by
  obtain ⟨e, he⟩ := quotientDiagramIso_exists IB (src) (tgt)
    (fun i => (M.quotientArrows.app i).right.hom.toRingHom)
    M.quotientArrows_surjective M.quotientArrows_ker
    (fun i b => (Prism.Hom.comp_apply (M.quotientArrows.app i).right.hom
      (M.completedTests.obj i).hom.hom b).symm.trans
      ((congrArg (fun a : 𝐏 ⟶ (M.quotientTests.obj i).right => a.hom.toRingHom b)
        (Under.w (M.quotientArrows.app i))).trans
        (Prism.Hom.comp_apply (M.quotientTests.obj i).hom.hom (π₀).hom b)))
    (fun {i j} g x => (Prism.Hom.comp_apply (M.quotientTests.map g).right.hom
      (M.quotientArrows.app i).right.hom x).symm.trans
      ((congrArg (fun a : M.completedTests.obj i ⟶
        (Under.map π₀).obj (M.quotientTests.obj j) => a.right.hom.toRingHom x)
        (M.quotientArrows.naturality g).symm).trans
        (Prism.Hom.comp_apply (M.quotientArrows.app j).right.hom
          (M.completedTests.map g).right.hom x)))
  refine ⟨e ≪≫ Functor.isoWhiskerRight M.adamsTestsIso (cartierFibre IB), fun i x => ?_⟩
  exact (congrArg ((cartierFibre IB).map (M.adamsTestsIso.hom.app i)).hom (he i x)).trans
    (cartierFibre_map_mk IB (M.adamsTestsIso.hom.app i) x)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The structure algebras of the
quotient prisms are the marked fibres, naturally for all substitutions. -/
def quotientTestsIso : M.quotientTests ⋙ underAlgebras 𝐐 ≅ M.fibre :=
  M.fibreIso_exists.choose

/-- The comparison takes the quotient arrow to the actual class map modulo IB. -/
theorem quotientTestsIso_apply (i : L) (x : (src).obj i) :
    (M.quotientTestsIso.hom.app i).hom ((M.quotientArrows.app i).right.hom.toRingHom x) =
      markedClass (M.diagram i.1) i.2 ((M.adamsTestsIso.hom.app i).hom x) :=
  M.fibreIso_exists.choose_spec i x

/-- The same comparison on the pointed tests of the twisted special fibre. -/
@[expose] def twistedTestsIso : M.twistedTests ⋙ deltaRings 𝐐 W ≅ M.fibre := M.quotientTestsIso

section Strings

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The coefficient comparison
on all strings of chart refinements and simplex maps. The universe lift matches
the category of pointed tests used by the cosimplicial replacement. -/
@[expose] def quotientStringsIso :
    replacement ((AsSmall.down : AsSmall.{u + 1} (L) ⥤ L) ⋙ M.twistedTests ⋙ deltaRings 𝐐 W) ≅
      replacement ((AsSmall.down : AsSmall.{u + 1} (L) ⥤ L) ⋙ M.fibre) :=
  replacementMapIso (Functor.isoWhiskerLeft (AsSmall.down : AsSmall.{u + 1} (L) ⥤ L)
    M.twistedTestsIso)

/-- At each string the comparison acts on the algebra of its last vertex. -/
theorem quotientStringsIso_apply (a : SimplexCategory)
    (x : (replacement ((AsSmall.down : AsSmall.{u + 1} (L) ⥤ L) ⋙
      M.twistedTests ⋙ deltaRings 𝐐 W)).obj a)
    (s : Fin (a.len + 1) ⥤ AsSmall.{u + 1} (L)) :
    (M.quotientStringsIso.hom.app a).hom x s =
      (M.quotientTestsIso.hom.app (ULift.down (s.obj (Fin.last a.len)))).hom (x s) := rfl

end Strings

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily
