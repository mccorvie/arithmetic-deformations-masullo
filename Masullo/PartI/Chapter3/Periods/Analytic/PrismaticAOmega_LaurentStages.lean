module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalResidue
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SharpResidue
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalResidue_Localization
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Huber.Normed

/-!
# Laurent covers on the ordinary stage diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Work with the presheaf before
sheafification. The mixed chart maps, their approximation and detection
properties, and the tilted identifications are separate geometric inputs.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber SharpResidue
open scoped NormedField Valued Topology

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {U V W Z : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I]
  {p : Nat.Primes} [hp : Fact p.val.Prime]

local notation "F" => integralPresheaf S Γ
local notation "M" => modPresheaf S Γ p.val
local notation "cls" Y:max => modClass S Γ p.val (op Y)

section Charts

/-- A completed mixed chart with its integral comparison. Only a neighbourhood
of zero is required in the closure, allowing a denominator in approximation. -/
structure StageChart (S : Data C) (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (q : ℕ)
    {V : (objects S).FullSubcategory} (J : Stages V.obj I) where
  mixed : MixedPair q
  toPlus : (integralPresheaf S Γ).obj (op V) →+* mixed.pair.plus
  neighborhood : ((mixed.pair.plus.subtype.comp toPlus).range.topologicalClosure :
    Set mixed.carrier) ∈ 𝓝 0
  detects : DetectsPowers S Γ J q mixed.pair.plus toPlus

namespace StageChart

variable {J : Stages V.obj I} {K : Stages Z.obj I} (X : StageChart S Γ p.val J)
  (Y : StageChart S Γ p.val K)

/-- The pullback of an ordinary integral section to the completed chart. -/
@[expose] def atStage (i : I) : Γ.obj (op (J.F.obj i)) →+* X.mixed.pair.plus :=
  X.toPlus.comp (stageMap S Γ (leg S J i)).hom

/-- Use boundedness and the neighbourhood
in the image closure to clear a common denominator, then descend divisibility. -/
theorem bijective (n : ℕ) : Function.Bijective (ModP.map (p.val ^ n) X.toPlus) := by
  have h := X.mixed.pair.isRingOfIntegralElements
  obtain ⟨N, hN⟩ := boundedApproximation _ X.toPlus h.isOpen h.isBounded p.val
    (isPseudoUniformizer_iff.mpr ⟨X.mixed.unit, X.mixed.nil.out⟩) X.neighborhood
  refine mixedResidue S Γ J p.val _ X.toPlus X.mixed.unit X.detects ?_ n
  intro m x
  obtain ⟨y, hy⟩ := hN (m + N) x
  obtain ⟨i, z, rfl⟩ := stage_exists S Γ J y
  exact ⟨N, i, z, hy⟩

/-- Invert the lifted colimit comparison at precision p. -/
def inverse : ModP X.mixed.pair.plus p.val ≃+* (M).obj (op V) :=
  have h : Function.Bijective (ModP.map p.val X.toPlus) := by
    have h := X.bijective 1
    rw [Nat.pow_one] at h
    exact h
  (RingEquiv.ofBijective _ h).symm.trans ULift.ringEquiv.symm

/-- Evaluation of the inverse on every section of the integral colimit. -/
theorem inverse_apply (x : (F).obj (op V)) :
    X.inverse (Ideal.Quotient.mk _ (X.toPlus x)) = (cls V) x := by
  apply X.inverse.symm.injective
  rw [RingEquiv.symm_apply_apply]
  exact (ModP.map_mk p.val X.toPlus x).symm

/-- The inverse comparison on every representative of every stage. -/
theorem inverse_stage (i : I) (x : Γ.obj (op (J.F.obj i))) :
    X.inverse (Ideal.Quotient.mk _ (X.atStage i x)) = (cls V) (stageMap S Γ (leg S J i) x) :=
  X.inverse_apply _

variable (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

/-- Scalars induced by the structural map of the actual colimit. -/
@[expose] def scalar : 𝒪[c.C] →+* X.mixed.pair.plus :=
  X.toPlus.comp ((integralBase S Γ c b).app (op V)).hom

/-- Any stage computes the scalar map by pullback from the terminal object. -/
theorem scalar_stage (i : I) (x : 𝒪[c.C]) :
    X.scalar c b x = X.atStage i (Γ.map (terminal.from (J.F.obj i)).op (b x)) := by
  change X.toPlus (((integralBase S Γ c b).app (op V)).hom x) =
    X.toPlus (stageMap S Γ (leg S J i) _)
  rw [integralBase_constant, constantAt_stage_apply]

/-- Scalar multiplication commutes with the inverse comparison on all residues. -/
theorem inverse_mul (x : 𝒪[c.C]) (z : ModP X.mixed.pair.plus p.val) :
    X.inverse (Ideal.Quotient.mk _ (X.scalar c b x) * z) =
      ((residueScalars S Γ c b).app (op V)).hom (ULift.up x) * X.inverse z := by
  rw [map_mul]
  exact congrArg (· * X.inverse z) (X.inverse_apply _)

/-- Invert the restriction square on the colimit. The hypothesis involves
only ordinary sections on the two diagrams representing the given arrow. -/
theorem inverse_restrict (l : Z ⟶ V) (d : K.F ⟶ J.F) (hd : K.Represents J l.hom d)
    (r : X.mixed.pair.plus →+* Y.mixed.pair.plus)
    (h : ∀ i x, r (X.atStage i x) = Y.atStage i (Γ.map (d.app i).op x))
    (z : ModP X.mixed.pair.plus p.val) :
    Y.inverse (ModP.map p.val r z) = (M).map l.op (X.inverse z) := by
  have he := compareRestriction S Γ J p.val _ X.toPlus K l d hd Y.toPlus r h 1
  rw [Nat.pow_one] at he
  apply Y.inverse.symm.injective
  rw [RingEquiv.symm_apply_apply]
  have e := RingHom.congr_fun he (X.inverse z).down
  erw [RingHom.comp_apply, RingHom.comp_apply] at e
  change ModP.map p.val r (X.inverse.symm (X.inverse z)) = _ at e
  rw [RingEquiv.symm_apply_apply] at e
  exact e

open Perfectoid uniformTilt

/-- Identification of a completed characteristic p plus ring with the integral
tilt of the mixed chart. No comparison with sections is included here. -/
structure Tilt {A : Type*} [CommRing A] [TopologicalSpace A] (D : Subring A) where
  equiv : D ≃+* plusSubring p.val X.mixed.pair.isRingOfIntegralElements
  continuous : Continuous equiv
  continuousInv : Continuous equiv.symm

variable {A H : Type*} [CommRing A] [TopologicalSpace A] [CommRing H] [TopologicalSpace H]
  {D : Subring A} {E : Subring H}

/-- Combine the tilted identification with the inverse mixed comparison. -/
@[expose] def comparison (t : X.Tilt D) : Comparison p.val D ((M).obj (op V)) where
  mixed := X.mixed
  tilt := t.equiv
  continuous := t.continuous
  continuousInv := t.continuousInv
  compare := X.inverse.toRingHom

/-- The witnesses in the stage square are precisely the reduced chart maps. -/
theorem stageSquare (t : X.Tilt D) : StageSquare S Γ J (X.comparison t) :=
  fun i => ⟨(Ideal.Quotient.mk _).comp (X.atStage i), X.inverse_stage i⟩

/-- Compatibility data before reducing modulo p. The first equation is on
ordinary stages and the second is on the completed tilted plus rings. -/
structure Arrow (t : X.Tilt D) (v : Y.Tilt E) (d : K.F ⟶ J.F) (u : A →+* H) where
  hom : Huber.Pair.Hom X.mixed.pair Y.mixed.pair
  stages : ∀ i x, hom.toRingHom.restrict _ _ hom.map_mem_plus (X.atStage i x) =
    Y.atStage i (Γ.map (d.app i).op x)
  tilt : ∀ a : D, (v.equiv.symm (tiltMap hom (t.equiv a)) : H) = u a

/-- Both squares for reduced sharp follow from the two unreduced equations. -/
def restriction {t : X.Tilt D} {v : Y.Tilt E} {d : K.F ⟶ J.F} {u : A →+* H}
    {l : Z ⟶ V} (hd : K.Represents J l.hom d) (a : X.Arrow Y t v d u) :
    (X.comparison t).Restriction (Y.comparison v) u ((M).map l.op).hom where
  mixedMap := a.hom
  tiltSquare := a.tilt
  residueSquare := X.inverse_restrict Y l d hd _ a.stages

end StageChart
end Charts

section Presentations

variable (B : Stages U.obj I) (i : I) {L R : C} (d : L ⟶ B.F.obj i) (e : R ⟶ B.F.obj i)

local notation "base" => B.reindex (Over.forget i)

/-- A binary cover pulled back from a fixed stage. All four pro-arrows
are represented over the same over-category. The last three fields record
the inherited transitions needed to test divisibility on points. -/
structure BinaryStages (S : Data C) {U : (objects S).FullSubcategory}
    (B : Stages U.obj I) (i : I) {L R : C} (d : L ⟶ B.F.obj i) (e : R ⟶ B.F.obj i) where
  cover : ∀ x : (ProEtale.points S).obj (B.F.obj i),
    x ∈ Set.range ((ProEtale.points S).map d) ∨ x ∈ Set.range ((ProEtale.points S).map e)
  left : (objects S).FullSubcategory
  right : (objects S).FullSubcategory
  meet : (objects S).FullSubcategory
  fst : left ⟶ (ν S).obj L
  snd : right ⟶ (ν S).obj R
  f : left ⟶ U
  g : right ⟶ U
  l : meet ⟶ left
  r : meet ⟶ right
  openLeft : IsPullback fst f ((ν S).map d) (leg S B i)
  openRight : IsPullback snd g ((ν S).map e) (leg S B i)
  overlap : IsPullback l r f g
  J : Stages left.obj (Over i)
  K : Stages right.obj (Over i)
  T : Stages meet.obj (Over i)
  a : J.F ⟶ (B.reindex (Over.forget i)).F
  b : K.F ⟶ (B.reindex (Over.forget i)).F
  s : T.F ⟶ J.F
  t : T.F ⟶ K.F
  ha : J.Represents (B.reindex (Over.forget i)) f.hom a
  hb : K.Represents (B.reindex (Over.forget i)) g.hom b
  hs : T.Represents J l.hom s
  ht : T.Represents K r.hom t
  leftLevel : ∀ j : Over i, ∃ u, IsPullback u (a.app j) d (B.F.map j.hom)
  rightLevel : ∀ j : Over i, ∃ u, IsPullback u (b.app j) e (B.F.map j.hom)
  meetLevel : ∀ j, IsPullback (s.app j) (t.app j) (a.app j) (b.app j)
  leftTransition : ∀ {j k} (u : j ⟶ k), S.transition (J.F.map u)
  rightTransition : ∀ {j k} (u : j ⟶ k), S.transition (K.F.map u)
  meetTransition : ∀ {j k} (u : j ⟶ k), S.transition (T.F.map u)

section

private theorem openCartesian [Mono d] {J : Over i ⥤ C} (a : J ⟶ (base).F)
    (h : ∀ j : Over i, ∃ v, IsPullback v (a.app j) d (B.F.map j.hom))
    {j k : Over i} (u : j ⟶ k) :
    IsPullback (J.map u) (a.app j) (a.app k) ((base).F.map u) := by
  obtain ⟨v, hv⟩ := h j
  obtain ⟨w, hw⟩ := h k
  have hbase : (base).F.map u ≫ B.F.map k.hom = B.F.map j.hom := by
    change B.F.map u.left ≫ _ = _
    rw [← Functor.map_comp, Over.w]
  have hvw : J.map u ≫ w = v := by
    apply (cancel_mono d).mp
    erw [Category.assoc, hw.w, ← Category.assoc, a.naturality, Category.assoc, hbase, hv.w]
  apply IsPullback.of_right _ (a.naturality u) hw
  rw [hbase, hvw]
  exact hv

private theorem meetCartesian {J K T D : I ⥤ C} {a : J ⟶ D} {b : K ⟶ D}
    {s : T ⟶ J} {t : T ⟶ K}
    (h : ∀ j, IsPullback (s.app j) (t.app j) (a.app j) (b.app j))
    {j k : I} (u : j ⟶ k) (ha : IsPullback (J.map u) (a.app j) (a.app k) (D.map u)) :
    IsPullback (T.map u) (t.app j) (t.app k) (K.map u) := by
  apply IsPullback.of_right _ (t.naturality u) (h k)
  rw [s.naturality, b.naturality]
  exact (h j).paste_horiz ha

end

/-- Pull back two ordinary opens and form their intersection. The ordinary
squares are cartesian along each transition, so all three presentations
still have finite étale surjective transitions. -/
theorem binaryStages (G : Geometry S) [Mono d] [Mono e]
    (hB : ∀ {j k} (u : j ⟶ k), S.transition (B.F.map u))
    (cover : ∀ x : (ProEtale.points S).obj (B.F.obj i),
      x ∈ Set.range ((ProEtale.points S).map d) ∨ x ∈ Set.range ((ProEtale.points S).map e)) :
    Nonempty (BinaryStages S B i d e) := by
  obtain ⟨V, v, f, J, a, hf, pf, ha, hJ⟩ := openStages S G B i d
  obtain ⟨W, w, g, K, b, hg, _, hb, hK⟩ := openStages S G B i e
  obtain ⟨Z, l, r, T, s, t, hz, hs, ht, hT⟩ :=
    overlapStages S G f g pf J K (base) a b ha hb
  have := G.products.closure.base
  have hright : ∀ {j k} (u : j ⟶ k), S.transition (K.F.map u) :=
    fun u => MorphismProperty.of_isPullback (openCartesian B i e b hK u).flip (hB u.left)
  refine ⟨⟨cover, V, W, Z, v, w, f, g, l, r, hf, hg, hz, J, K, T, a, b, s, t, ha, hb,
    hs, ht, hJ, hK, hT, ?_, hright, ?_⟩⟩
  · exact fun u => MorphismProperty.of_isPullback (openCartesian B i d a hJ u).flip (hB u.left)
  · exact fun u => MorphismProperty.of_isPullback
      (meetCartesian hT u (openCartesian B i d a hJ u)).flip (hright u)

end Presentations

section Analytic

open AnalyticSite

/-- If the points of the pro-object
are realized in the completed chart over the projections, each ordinary
projection is surjective. This supplies the cofinal test with j equal to i. -/
theorem detectsOnChart (c : Cyclo p) {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (D : MixedPair p.val) :
    letI := AnalyticEtale.finiteLimits hX
    let S := ProEtale.analyticData X hX
    let Γ := analyticPlus X
    ∀ {V : AnalyticProEtale X hX} (J : Stages V.obj I),
      (∀ {i j} (f : i ⟶ j), S.transition (J.F.map f)) →
      ∀ (a : (integralPresheaf S Γ).obj (op V) →+* D.pair.plus)
        (Y : AdicSpace.{0}) (v : D.pair.plus →+* adicPlus.obj (op Y))
        (π : ∀ i, Y ⟶ (AnalyticEtale.toAdic X).obj (J.F.obj i)),
      (∀ z : (proPoints S).obj V, ∃ y : Y.obj, ∀ i,
        (π i).hom.base y = project S (leg S J i) z) →
      (∀ i x, v (a (stageMap S Γ (leg S J i) x)) = adicPlus.map (π i).op x) →
      DetectsPowers S Γ J p.val D.pair.plus a := by
  let := AnalyticEtale.finiteLimits hX
  intro S Γ V J hJ a Y v π realize pull
  apply detectsOfPoints hX p.val D.pair.plus J a
  intro i
  refine ⟨i, ⟨𝟙 i⟩, ?_, Y, π i, v, ?_, pull i⟩
  · exact Specialization.scalar_unit (K := c.C) ((J.F.obj i).π ≫ u) p.val
      (prime_field_ne_zero c)
  · intro x
    obtain ⟨z, hz⟩ := project_onto S (analyticGeometry X hX) J hJ i x
    obtain ⟨y, hy⟩ := realize z
    exact ⟨y, (hy i).trans hz⟩

end Analytic

section Continuity

private theorem adicPlusTopology {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] [IsUniform A] {D : Subring A}
    (h : IsRingOfIntegralElements D) (q : ℕ) (hu : IsUnit (q : A))
    (hn : IsTopologicallyNilpotent (q : A)) : IsAdic (Ideal.span {(q : D)}) := by
  have he : IsPseudoUniformizer ((q : D) : A) := by
    rw [Subring.coe_natCast, isPseudoUniformizer_iff]
    exact ⟨hu, hn⟩
  exact D.isAdic_span_singleton_of_isOpen_of_isBounded h.isOpen h.isBounded he (q : D).property

/-- Every structural map into a mixed plus ring is continuous for the
given topologies, since both are p-adic. -/
theorem continuousScalar (c : Cyclo p) (D : MixedPair p.val)
    (a : 𝒪[c.C] →+* D.pair.plus) : Continuous a := by
  have hn : IsTopologicallyNilpotent ((p.val : 𝒪[c.C]) : c.C) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (lt_of_le_of_ne (Valued.integer.norm_le_one (p.val : 𝒪[c.C]))
        (fun h => c.nonunit.out (Valued.integer.isUnit_iff_norm_eq_one.mpr h)))
  rw [Subring.coe_natCast] at hn
  have h := adicPlusTopology (isRingOfIntegralElements_integer c.C) p.val
    (isUnit_iff_ne_zero.mpr (prime_field_ne_zero c)) hn
  apply h.continuous_of_map_le_radical
    (adicPlusTopology D.pair.isRingOfIntegralElements p.val D.unit D.nil.out)
    (Submodule.fg_span_singleton _)
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact Ideal.le_radical

end Continuity

namespace BinaryStages

variable {B : Stages U.obj I} {i : I} {L₀ R₀ : C} {d₀ : L₀ ⟶ B.F.obj i} {e₀ : R₀ ⟶ B.F.obj i}
  (Q : BinaryStages S B i d₀ e₀) (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "m" Y:max => CommRingCat.Hom.hom (NatTrans.app (residueScalars S Γ c b) (op Y))

/-- The middle assertion on the residue rings of this binary diagram. -/
@[expose] def Middle : Prop :=
  ∀ x : 𝒪[c.C], ¬ IsUnit x → ∀ (a : (M).obj (op Q.left)) (y : (M).obj (op Q.right)),
    (M).map Q.l.op a = (M).map Q.r.op y →
    ∃ z, (M).map Q.f.op z = (m Q.left) (ULift.up x) * a ∧
      (M).map Q.g.op z = (m Q.right) (ULift.up x) * y

/-- The two ordinary inputs to the bounded proof, on the displayed ordinary
pullbacks. Only the exponent has to be uniform in the stage. -/
@[expose] def OrdinaryGluing (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (q : ℕ) : Prop :=
  (∀ j (x : Γ.obj (op (Q.J.F.obj j))) (y : Γ.obj (op (Q.K.F.obj j))),
    Γ.map (Q.s.app j).op x = Γ.map (Q.t.app j).op y →
    ∃ z, Γ.map (Q.a.app j).op z = x ∧ Γ.map (Q.b.app j).op z = y) ∧
  ∃ N : ℕ, ∀ j (z : Γ.obj (op (Q.T.F.obj j))), ∃ (k : Over i) (u : k ⟶ j), ∃ x y,
    (q : Γ.obj (op (Q.T.F.obj k))) ^ N * Γ.map (Q.T.F.map u).op z =
      Γ.map (Q.s.app k).op x - Γ.map (Q.t.app k).op y

/-- Ordinary integral gluing and a uniform bound at later stages suffice for
gluing residues. Neither condition is imposed on the integral pro-sections. -/
theorem glue (diff : Difference c S Γ b Q.l Q.r)
    (ordinary : Q.OrdinaryGluing Γ p.val) : Q.Middle c b := by
  obtain ⟨glue, N, bound⟩ := ordinary
  exact glueResidues c S Γ b Q.f Q.g Q.l Q.r
    (glueStages S Γ (f := Q.f) (g := Q.g) (l := Q.l) (r := Q.r) Q.ha Q.hb Q.hs Q.ht glue)
    diff N (boundStages S Γ (l := Q.l) (r := Q.r) Q.hs Q.ht p.val N bound)

section Laurent

open UniformSpace
open scoped Classical

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (B₀ : Subring A) (f : A)
  (L R H : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away f R]
  [CommRing H] [Algebra A H] [IsLocalization.Away f H]

local notation "T₀" => ({1, f * f} : Finset A)
local notation "Tl" => (Singleton.singleton f : Finset A)
local notation "Tr" => ({1} : Finset A)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The Laurent difference on the
actual pro-intersection. Only the unreduced chart diagrams and the identifications
of the three completed tilted plus rings enter the comparison. -/
theorem difference [PerfectRing A p.val] (hp0 : (p.val : A) = 0)
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ B₀)
    (hb : ∀ ⦃a⦄, a ∈ B₀ → IsPowerBounded a)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr f R)
    (w : P.HasDenominatorPower T₀ f H)
    (X : StageChart S Γ p.val Q.J) (Y : StageChart S Γ p.val Q.K)
    (Z : StageChart S Γ p.val Q.T) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.locUniformSpace Tr f R e
    letI := P.isUniformAddGroup_locUniformSpace Tr f R e
    letI := P.isTopologicalRing_locUniformSpace Tr f R e
    letI := P.locUniformSpace T₀ f H w
    letI := P.isUniformAddGroup_locUniformSpace T₀ f H w
    letI := P.isTopologicalRing_locUniformSpace T₀ f H w
    let left := P.restrictionRingHom Tl 1 L d T₀ f H w f (one_mul f).symm (by simp)
    let right := P.restrictionRingHom Tr f R e T₀ f H w 1 (mul_one f).symm (by simp)
    ∀ (x : X.Tilt (P.completedPlusSubring B₀ Tl 1 L d))
      (y : Y.Tilt (P.completedPlusSubring B₀ Tr f R e))
      (z : Z.Tilt (P.completedPlusSubring B₀ T₀ f H w)),
      X.Arrow Z x z Q.s left → Y.Arrow Z y z Q.t right → Difference c S Γ b Q.l Q.r := by
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr f R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr f R e
  have _ := P.isTopologicalRing_locUniformSpace Tr f R e
  let _ := P.locUniformSpace T₀ f H w
  have _ := P.isUniformAddGroup_locUniformSpace T₀ f H w
  have _ := P.isTopologicalRing_locUniformSpace T₀ f H w
  intro left right x y z a h
  exact differenceOfSharpResidue c S Γ b P B₀ f L R H hp0 hI hb d e w Q.l Q.r Q.T
    (X.comparison x) (Y.comparison y) (Z.comparison z)
    (X.restriction Z (l := Q.l) Q.hs a) (Y.restriction Z (l := Q.r) Q.ht h)
    (Z.scalar c b) (continuousScalar c Z.mixed _) (fun _ => Z.inverse_apply _)
    (Z.stageSquare z)

end Laurent

end BinaryStages

namespace StageChart

variable {J : Stages V.obj I} {K : Stages Z.obj I} (X : StageChart S Γ p.val J)
  (Y : StageChart S Γ p.val K)

/-- Reduction to the actual presheaf of residues from the mixed plus ring. -/
def reduce : X.mixed.pair.plus →+* (M).obj (op V) :=
  X.inverse.toRingHom.comp (Ideal.Quotient.mk _)

theorem reduce_apply (x : (F).obj (op V)) : X.reduce (X.toPlus x) = (cls V) x :=
  X.inverse_apply x

theorem reduce_eq (x y : X.mixed.pair.plus) :
    X.reduce x = X.reduce y ↔ (p.val : X.mixed.pair.plus) ∣ x - y := by
  change X.inverse (Ideal.Quotient.mk _ x) = X.inverse (Ideal.Quotient.mk _ y) ↔ _
  rw [X.inverse.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem reduce_onto : Function.Surjective X.reduce := by
  intro x
  obtain ⟨a, rfl⟩ := modClass_surjective S Γ p.val (op V) x
  exact ⟨_, X.reduce_apply a⟩

variable (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

theorem reduce_mul (x : 𝒪[c.C]) (z : X.mixed.pair.plus) :
    X.reduce (X.scalar c b x * z) =
      ((residueScalars S Γ c b).app (op V)).hom (ULift.up x) * X.reduce z := by
  rw [map_mul]
  exact congrArg (· * X.reduce z) (X.reduce_apply _)

/-- An integral chart map inducing a specified ordinary restriction. -/
structure Map (d : K.F ⟶ J.F) where
  hom : X.mixed.pair.plus →+* Y.mixed.pair.plus
  stages : ∀ i x, hom (X.atStage i x) = Y.atStage i (Γ.map (d.app i).op x)

variable {X Y} {d : K.F ⟶ J.F} (u : X.Map Y d)

theorem Map.reduce_restrict {l : Z ⟶ V} (hd : K.Represents J l.hom d)
    (x : X.mixed.pair.plus) : Y.reduce (u.hom x) = (M).map l.op (X.reduce x) := by
  have h := X.inverse_restrict Y l d hd u.hom u.stages (Ideal.Quotient.mk _ x)
  rw [ModP.map_mk] at h
  exact h

theorem Map.scalar_restrict (x : 𝒪[c.C]) : u.hom (X.scalar c b x) = Y.scalar c b x := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  rw [X.scalar_stage c b i, Y.scalar_stage c b i, u.stages, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp, terminal.comp_from]

end StageChart

namespace BinaryStages

variable {B : Stages U.obj I} {i : I} {L₀ R₀ : C} {d₀ : L₀ ⟶ B.F.obj i} {e₀ : R₀ ⟶ B.F.obj i}
  (Q : BinaryStages S B i d₀ e₀) (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  {X : StageChart S Γ p.val Q.J} {Y : StageChart S Γ p.val Q.K}
  {Z : StageChart S Γ p.val Q.T}
  (l : X.Map Z Q.s) (r : Y.Map Z Q.t)

section

private theorem oneStep (diff : Difference c S Γ b Q.l Q.r)
    (x : 𝒪[c.C]) (hx : ¬ IsUnit x) (z : Z.mixed.pair.plus) :
    ∃ a y w, Z.scalar c b x * z = l.hom a - r.hom y + p.val * w := by
  obtain ⟨a, y, he⟩ := diff x hx (Z.reduce z)
  obtain ⟨a, rfl⟩ := X.reduce_onto a
  obtain ⟨y, rfl⟩ := Y.reduce_onto y
  have h : Z.reduce (Z.scalar c b x * z) = Z.reduce (l.hom a - r.hom y) := by
    rw [Z.reduce_mul, map_sub, l.reduce_restrict (l := Q.l) Q.hs, r.reduce_restrict (l := Q.r) Q.ht]
    exact he
  obtain ⟨w, hw⟩ := (Z.reduce_eq _ _).mp h
  exact ⟨a, y, w, (sub_eq_iff_eq_add.mp hw).trans (add_comm _ _)⟩

end

/-- The alternative completed proof needs only exact integral gluing on the
completed charts. Successive approximation takes place there, and the inverse
comparisons bring the result back to the original residue presheaf. -/
theorem glueCompleted (diff : Difference c S Γ b Q.l Q.r)
    {D : StageChart S Γ p.val (B.reindex (Over.forget i))}
    (f : D.Map X Q.a) (g : D.Map Y Q.b)
    (glue : ∀ a y, l.hom a = r.hom y → ∃ t, f.hom t = a ∧ g.hom t = y) :
    Q.Middle c b := by
  have := X.mixed.pair.isRingOfIntegralElements.isAdicComplete_span_natCast p.val X.mixed.nil.out
  have := Y.mixed.pair.isRingOfIntegralElements.isAdicComplete_span_natCast p.val Y.mixed.nil.out
  have := Z.mixed.pair.isRingOfIntegralElements.isAdicComplete_span_natCast p.val Z.mixed.nil.out
  intro x hx a y he
  obtain ⟨a, rfl⟩ := X.reduce_onto a
  obtain ⟨y, rfl⟩ := Y.reduce_onto y
  rw [← l.reduce_restrict (l := Q.l) Q.hs, ← r.reduce_restrict (l := Q.r) Q.ht,
    Z.reduce_eq] at he
  obtain ⟨z, hz, hw⟩ := completedMiddle p.val l.hom r.hom (X.scalar c b) (Y.scalar c b)
    (Z.scalar c b) f.hom g.hom glue (l.scalar_restrict c b) (r.scalar_restrict c b)
    (fun _ => integer_nonunit_factors c) (Q.oneStep c b l r diff) x hx a y he
  refine ⟨D.reduce z, ?_, ?_⟩
  · rw [← f.reduce_restrict (l := Q.f) Q.ha, ← X.reduce_mul]
    exact ((X.reduce_eq _ _).mpr hz).symm
  · rw [← g.reduce_restrict (l := Q.g) Q.hb, ← Y.reduce_mul]
    exact ((Y.reduce_eq _ _).mpr hw).symm

end BinaryStages

section AnalyticRow

open AnalyticSite

/-- On the analytic site these two restrictions detect equality, including
when one member of the cover is empty. -/
theorem BinaryStages.injective (c : Cyclo p) {X : AdicSpace.{0}}
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space) :
    letI := AnalyticEtale.finiteLimits hX
    let S := ProEtale.analyticData X hX
    let N := modPresheaf S (analyticPlus X) p.val
    ∀ {U : AnalyticProEtale X hX} {B : Stages U.obj I} {i : I} {L R : AnalyticEtale X}
      {d : L ⟶ B.F.obj i} {e : R ⟶ B.F.obj i} (Q : BinaryStages S B i d e)
      (x y : N.obj (op U)), N.map Q.f.op x = N.map Q.f.op y →
      N.map Q.g.op x = N.map Q.g.op y → x = y := by
  let := AnalyticEtale.finiteLimits hX
  intro S N U B i L R d e Q x y hf hg
  let W : Bool → AnalyticEtale X := Bool.rec L R
  let a : ∀ j, W j ⟶ B.F.obj i := Bool.rec d e
  let V : Bool → AnalyticProEtale X hX := Bool.rec Q.left Q.right
  let v : ∀ j, V j ⟶ (ν S).obj (W j) := Bool.rec Q.fst Q.snd
  let q : ∀ j, V j ⟶ U := Bool.rec Q.f Q.g
  refine stageInjective c hX u (leg S B i) a ?_ v q ?_ x y ?_
  · intro z
    rcases Q.cover z with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · exact Bool.rec Q.openLeft Q.openRight
  · exact Bool.rec hf hg

end AnalyticRow

namespace BinaryStages

variable {B : Stages U.obj I} {i : I} {L₀ R₀ : C} {d₀ : L₀ ⟶ B.F.obj i} {e₀ : R₀ ⟶ B.F.obj i}
  (Q : BinaryStages S B i d₀ e₀)

/-- The completed route instead uses the base chart and exact integral
gluing on the mixed plus rings along the two specified maps. -/
@[expose] def CompletedGluing {X : StageChart S Γ p.val Q.J} {Y : StageChart S Γ p.val Q.K}
    {Z : StageChart S Γ p.val Q.T} (l : X.Map Z Q.s) (r : Y.Map Z Q.t) : Prop :=
  ∃ (D : StageChart S Γ p.val (B.reindex (Over.forget i))) (f : D.Map X Q.a) (g : D.Map Y Q.b),
    ∀ a y, l.hom a = r.hom y → ∃ t, f.hom t = a ∧ g.hom t = y

end BinaryStages

section Assembly

open AnalyticSite UniformSpace
open scoped Classical

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (B₀ : Subring A) (f : A)
  (L R H : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away f R]
  [CommRing H] [Algebra A H] [IsLocalization.Away f H]

local notation "T₀" => ({1, f * f} : Finset A)
local notation "Tl" => (Singleton.singleton f : Finset A)
local notation "Tr" => ({1} : Finset A)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The analytic binary residue row
for the geometric scalar map. The two gluing options distinguish a bound
on ordinary sections from exact gluing on completed mixed charts. In the
second option the overlap maps are those used for the tilted comparisons. -/
theorem analyticLaurentRow (c : Cyclo p) {Y₀ : AdicSpace.{0}}
    (hY : Y₀.IsLocallyNoetherianAnalytic) (u : Y₀ ⟶ (Analytification.ground c.C).space)
    [PerfectRing A p.val] (hp0 : (p.val : A) = 0)
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ B₀)
    (hb : ∀ ⦃a⦄, a ∈ B₀ → IsPowerBounded a)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr f R)
    (w : P.HasDenominatorPower T₀ f H) :
    letI := AnalyticEtale.finiteLimits hY
    let S := ProEtale.analyticData Y₀ hY
    let Γ := analyticPlus Y₀
    let b := analyticScalars c (geometricScalars c u) hY
    let N := modPresheaf S Γ p.val
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.locUniformSpace Tr f R e
    letI := P.isUniformAddGroup_locUniformSpace Tr f R e
    letI := P.isTopologicalRing_locUniformSpace Tr f R e
    letI := P.locUniformSpace T₀ f H w
    letI := P.isUniformAddGroup_locUniformSpace T₀ f H w
    letI := P.isTopologicalRing_locUniformSpace T₀ f H w
    let left := P.restrictionRingHom Tl 1 L d T₀ f H w f (one_mul f).symm (by simp)
    let right := P.restrictionRingHom Tr f R e T₀ f H w 1 (mul_one f).symm (by simp)
    ∀ {U : AnalyticProEtale Y₀ hY} {B : Stages U.obj I} {i : I} {V W : AnalyticEtale Y₀}
      {a : V ⟶ B.F.obj i} {g : W ⟶ B.F.obj i} (Q : BinaryStages S B i a g)
      (X : StageChart S Γ p.val Q.J) (Y : StageChart S Γ p.val Q.K)
      (Z : StageChart S Γ p.val Q.T)
      (x : X.Tilt (P.completedPlusSubring B₀ Tl 1 L d))
      (y : Y.Tilt (P.completedPlusSubring B₀ Tr f R e))
      (z : Z.Tilt (P.completedPlusSubring B₀ T₀ f H w))
      (l : X.Arrow Z x z Q.s left) (r : Y.Arrow Z y z Q.t right),
      Q.OrdinaryGluing Γ p.val ∨ Q.CompletedGluing (X := X) (Y := Y) (Z := Z)
        ⟨l.hom.toRingHom.restrict _ _ l.hom.map_mem_plus, l.stages⟩
        ⟨r.hom.toRingHom.restrict _ _ r.hom.map_mem_plus, r.stages⟩ →
      (∀ s t : N.obj (op U), N.map Q.f.op s = N.map Q.f.op t →
        N.map Q.g.op s = N.map Q.g.op t → s = t) ∧
      Q.Middle c b ∧ Difference c S Γ b Q.l Q.r := by
  let := AnalyticEtale.finiteLimits hY
  intro S Γ b N
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr f R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr f R e
  have _ := P.isTopologicalRing_locUniformSpace Tr f R e
  let _ := P.locUniformSpace T₀ f H w
  have _ := P.isUniformAddGroup_locUniformSpace T₀ f H w
  have _ := P.isTopologicalRing_locUniformSpace T₀ f H w
  intro left right U B i V W a g Q X Y Z x y z l r h
  have diff := Q.difference c b P B₀ f L R H hp0 hI hb d e w X Y Z x y z l r
  refine ⟨BinaryStages.injective c hY u Q, ?_, diff⟩
  rcases h with ordinary | ⟨D, v, t, glue⟩
  · exact Q.glue c b diff ordinary
  · let ls : X.Map Z Q.s := ⟨l.hom.toRingHom.restrict _ _ l.hom.map_mem_plus, l.stages⟩
    let rs : Y.Map Z Q.t := ⟨r.hom.toRingHom.restrict _ _ r.hom.map_mem_plus, r.stages⟩
    exact Q.glueCompleted c b ls rs diff v t glue

end Assembly

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
