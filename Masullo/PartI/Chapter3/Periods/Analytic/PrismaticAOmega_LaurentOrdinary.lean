module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentOrdinary_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentOrdinary_Colimit

/-!
# Laurent localization of the integral presheaf

Paper: Complete I.3.5.3.1, pp. 102–103. In the rational case of Sch1,
Lemma 4.5 the same coordinate at one finite stage tests extensions to
all later stages and hence to the three integral colimits.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber AdicSpace AnalyticSite
open LocalizedTower ProEtale
open scoped nonZeroDivisors Classical

open ProEtaleAcyclicity

variable {E : Type} [CommRing E] {I : Type} [SmallCategory I] [IsCofiltered I]

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {U V : (objects S).FullSubcategory}
  {B : Stages U.obj I} {i : I} {J : Stages V.obj (Over i)} {f : V ⟶ U}
  {a : J.F ⟶ (B.reindex (Over.forget i)).F}

private theorem overStages (ha : J.Represents (B.reindex (Over.forget i)) f.hom a)
    (test : (Γ.obj (op (B.F.obj i)) →+* E) → Prop)
    (hu : ∀ j : Over i, Universal (Γ.map (a.app j).op).hom
      (fun g : Γ.obj (op (B.F.obj j.left)) →+* E => test (g.comp (Γ.map (B.F.map j.hom).op).hom))) :
    Universal ((integralPresheaf S Γ).map f.op).hom
      (fun g : (integralPresheaf S Γ).obj (op U) →+* E =>
        test (g.comp (stageMap S Γ (leg S B i)).hom)) := by
  have hh := universalStages (Γ := Γ) (f := f) ha
    (fun j g => test (g.comp (Γ.map (B.F.map j.hom).op).hom)) hu
  apply hh.congr
  intro g
  have eq (j : Over i) : (stageMap S Γ (leg S (B.reindex (Over.forget i)) j)).hom.comp
      (Γ.map (B.F.map j.hom).op).hom = (stageMap S Γ (leg S B i)).hom := by
    change (stageMap S Γ (leg S B j.left)).hom.comp _ = _
    rw [← CommRingCat.hom_comp, stageMap_target, leg_comp]
  constructor
  · intro h
    specialize h (Over.mk (𝟙 i))
    erw [RingHom.comp_assoc, eq] at h
    exact h
  · intro h j
    erw [RingHom.comp_assoc, eq]
    exact h

private theorem composeStages {W : (objects S).FullSubcategory} {T : Stages W.obj (Over i)}
    {l : W ⟶ V} {s : T.F ⟶ J.F} (hs : T.Represents J l.hom s)
    (ha : J.Represents (B.reindex (Over.forget i)) f.hom a) :
    T.Represents (B.reindex (Over.forget i)) (l ≫ f).hom (s ≫ a) := by
  intro j
  rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, ha j, ← Category.assoc,
    hs j, Category.assoc, NatTrans.comp_app, Functor.map_comp]

end

section

open ValuationSpectrum
variable {A : TateChart.{0}} {p : ℕ}

/-- The ordinary Laurent domains give a pointwise cover even when h is a nonunit. -/
theorem Side.cover (h : A.R) (x : A.space.obj) :
    x ∈ Side.left.domain A h ∨ x ∈ Side.right.domain A h := by
  let y := ofPairHomeomorph A.pair A.sheaf x
  let v := y.val.toValuativeRel
  have h1 : v.vle 1 1 := or_self_iff.mp (v.vle_total 1 1)
  have mem (T : Finset A.R) (s : A.R) :
      x ∈ locus A T s ↔ y.val ∈ rationalSubset A.pair.plus T s := mem_spaBasicOpen
  simp only [Side.domain, Side.nums, Side.den, mem, mem_rationalSubset_iff,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  rcases v.vle_total h 1 with hl | hr
  · exact .inl ⟨y.property, ⟨h1, hl⟩, v.not_vle_one_zero⟩
  · exact .inr ⟨y.property, hr, fun hn => v.not_vle_one_zero (v.vle_trans hr hn)⟩

/-- Existence of a strongly noetherian ordinary localization with the
specified image and the universal property on integral functions. -/
theorem Side.existsDomain [IsStronglyNoetherian A.R] [Fact p.Prime]
    [IsAdicComplete (Ideal.span {(p : E)}) E] [IsIntegrallyClosedIn E (GenericRing p E)]
    (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰) (k : Side) (h : A.R) :
    ∃ (B : TateChart.{0}) (i : B.space ⟶ A.space), IsStronglyNoetherian B.R ∧
      Presents i (k.domain A h) ∧ Universal (adicPlus.map i.op).hom
        (fun f : adicPlus.obj (op A.space) →+* E => k.Test p E ((extend hp f).toRingHom h)) := by
  obtain ⟨B, i, hn, ho, he, hu⟩ := existsRational hp hr _ _ (k.open_span h)
  exact ⟨B, i, hn, ⟨ho, he⟩, hu.congr fun f => k.fractions hr h (extend hp f).toRingHom⟩

end

section

variable {Y : AdicSpace.{0}} {A : TateChart.{0}} {p : ℕ}
local notation "O" Y:max => adicPlus.obj (op Y)
local notation "pull" i:max => CommRingCat.Hom.hom (adicPlus.map (Quiver.Hom.op i))

/-- An element of the localization of the actual stage sections gives
a coordinate of its chosen Tate chart. -/
def coordinate (hp : IsPseudoUniformizer (p : A.R)) (e : Y ≅ A.space) :
    Localization.Away (p : O Y) →+* A.R :=
  IsLocalization.Away.lift _ (g := A.pair.plus.subtype.comp
    ((chartPlus A).toRingHom.comp (pull e.inv))) (by rw [map_natCast]; exact hp.isUnit)

theorem coordinate_apply (hp : IsPseudoUniformizer (p : A.R)) (e : Y ≅ A.space)
    (x : O Y) :
    coordinate hp e (algebraMap _ _ x) = (chartPlus A (adicPlus.map e.inv.op x)).val :=
  IsLocalization.Away.lift_eq _ _ _

/-- Evaluation of a localized coordinate is precisely localization of the
given map on integral functions, independently of chart coordinates. -/
theorem extend_coordinate (hp : IsPseudoUniformizer (p : A.R)) (e : Y ≅ A.space)
    (f : O Y →+* E) :
    (extend hp (f.comp (pull e.hom))).toRingHom.comp (coordinate hp e) =
      KummerTorus.localMap p (Localization.Away (p : O Y)) (GenericRing p E) f := by
  refine IsLocalization.ringHom_ext (.powers (p : O Y)) (RingHom.ext fun x => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coordinate_apply, extend_apply,
    KummerTorus.localMap_apply]
  have he : (pull e.hom).comp (pull e.inv) = RingHom.id (O Y) := by
    rw [pull_comp, Iso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact congrArg ((algebraMap E (GenericRing p E)).comp f) (DFunLike.congr_fun he x)

end

section

variable {X : AdicSpace.{0}} [HasFiniteLimits (AnalyticEtale X)]
  {S : Data (AnalyticEtale X)} {U V : (objects S).FullSubcategory}
  {B : Stages U.obj I} {i : I} {A : TateChart.{0}}
  {p : ℕ} [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : E)}) E]
  [IsIntegrallyClosedIn E (GenericRing p E)]

local notation "D" => AnalyticEtale.toAdic X
local notation "F" => integralPresheaf S (analyticPlus X)
local notation "pull" i:max => CommRingCat.Hom.hom (adicPlus.map (Quiver.Hom.op i))

/-- Test just the element of the indicated ordinary stage on a map from
the full integral presheaf. -/
@[expose] def stageTest (hp : IsPseudoUniformizer (p : A.R))
    (b : (D).obj (B.F.obj i) ⟶ A.space) (h : A.R) (k : Side)
    (g : (F).obj (op U) →+* E) : Prop :=
  k.Test p E ((extend hp ((g.comp (stageMap S (analyticPlus X) (leg S B i)).hom).comp (pull b))).toRingHom h)

/-- A localized stage element can be tested entirely on the given plus map. -/
theorem stageTest_coordinate (hp : IsPseudoUniformizer (p : A.R))
    (e : (D).obj (B.F.obj i) ≅ A.space)
    (z : Localization.Away (p : (analyticPlus X).obj (op (B.F.obj i)))) (k : Side)
    (g : (F).obj (op U) →+* E) :
    stageTest (B := B) (i := i) hp e.hom (coordinate hp e z) k g ↔
      k.Test p E (KummerTorus.localMap p _ (GenericRing p E)
        (g.comp (stageMap S (analyticPlus X) (leg S B i)).hom) z) := by
  unfold stageTest
  erw [← RingHom.comp_apply, extend_coordinate]
  exact Iff.rfl

private theorem single {J : Stages V.obj (Over i)} {f : V ⟶ U}
    {a : J.F ⟶ (B.reindex (Over.forget i)).F}
    (ha : J.Represents (B.reindex (Over.forget i)) f.hom a)
    (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰)
    (b : (D).obj (B.F.obj i) ⟶ A.space) (h : A.R) (k : Side)
    (charts : ∀ j : Over i, ∃ C : TateChart.{0}, IsStronglyNoetherian C.R ∧
      Nonempty ((D).obj (B.F.obj j.left) ≅ C.space))
    (opens : ∀ j, Presents ((D).map (a.app j))
      (((D).map (B.F.map j.hom)).hom.base ⁻¹' b.hom.base ⁻¹' k.domain A h)) :
    Universal ((F).map f.op).hom (stageTest (B := B) (i := i) (E := E) hp b h k) := by
  refine overStages (Γ := analyticPlus X) (f := f) ha
    (fun g => k.Test p E ((extend hp (g.comp (pull b))).toRingHom h)) ?_
  intro j
  obtain ⟨C, hc, ⟨e⟩⟩ := charts j
  have hh := Presents.universal hp hr k h ((D).map (B.F.map j.hom) ≫ b) e (opens j)
  apply hh.congr
  intro g
  erw [← pull_comp, ← RingHom.comp_assoc]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. On a binary Laurent cover
the three restrictions represent, respectively, integrality of h, integrality
of its inverse, and invertibility in E. Each assertion includes uniqueness
among all ring maps on the actual integral presheaf. -/
theorem binary (hX : X.IsLocallyNoetherianAnalytic)
    {L R : AnalyticEtale X} {d : L ⟶ B.F.obj i} {e : R ⟶ B.F.obj i}
    (Q : BinaryStages S B i d e)
    (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰)
    (b : (D).obj (B.F.obj i) ⟶ A.space) (h : A.R)
    (charts : ∀ j : Over i, ∃ C : TateChart.{0}, IsStronglyNoetherian C.R ∧
      Nonempty ((D).obj (B.F.obj j.left) ≅ C.space))
    (hl : Presents ((D).map d) (b.hom.base ⁻¹' Side.left.domain A h))
    (hright : Presents ((D).map e) (b.hom.base ⁻¹' Side.right.domain A h)) :
    let test := stageTest (B := B) (i := i) (E := E) hp b h
    Universal ((F).map Q.f.op).hom (test .left) ∧
    Universal ((F).map Q.g.op).hom (test .right) ∧
    Universal ((F).map (Q.l ≫ Q.f).op).hom (test .meet) := by
  have := AnalyticEtale.toAdic_preservesPullbacks hX
  have left (j : Over i) : Presents ((D).map (Q.a.app j))
      (((D).map (B.F.map j.hom)).hom.base ⁻¹' b.hom.base ⁻¹' Side.left.domain A h) := by
    obtain ⟨u, sq⟩ := Q.leftLevel j
    exact hl.baseChange (sq.map D)
  have right (j : Over i) : Presents ((D).map (Q.b.app j))
      (((D).map (B.F.map j.hom)).hom.base ⁻¹' b.hom.base ⁻¹' Side.right.domain A h) := by
    obtain ⟨u, sq⟩ := Q.rightLevel j
    exact hright.baseChange (sq.map D)
  refine ⟨single (f := Q.f) Q.ha hp hr b h .left charts left,
    single (f := Q.g) Q.hb hp hr b h .right charts right,
    single (f := Q.l ≫ Q.f) (composeStages (l := Q.l) (f := Q.f) Q.hs Q.ha)
      hp hr b h .meet charts ?_⟩
  intro j
  rw [NatTrans.comp_app, Functor.map_comp, Side.meet_domain]
  exact (left j).inter (right j) ((Q.meetLevel j).map D)

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary
