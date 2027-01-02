module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains

/-!
# Frames and completed comparison on ordered intersections

Paper: Complete I.3.5.3.2–3, pp. 103–104. Separatedness supplies the unit
generators on intersections. The coordinates come from the first chart.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticModel

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ArcSupport LiftConstants ProperPunctured
open scoped NormedField Valued TensorProduct

attribute [local instance] HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Binary
open VerySmallFrame

private theorem closed_map {P X Y Z S : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y}
    {i : X ⟶ Z} {j : Y ⟶ Z} (h : IsPullback a b i j) (q : Z ⟶ S) [IsSeparated q]
    {u : X ⟶ S} {v : Y ⟶ S} (hu : u = i ≫ q) (hv : v = j ≫ q)
    (l : P ⟶ pullback u v) (hl : l ≫ pullback.fst _ _ = a)
    (hr : l ≫ pullback.snd _ _ = b) : IsClosedImmersion l := by
  subst u v
  have e : l = h.isoPullback.hom ≫ pullback.mapDesc i j q := by
    apply pullback.hom_ext
    · rw [hl, Category.assoc, pullback.mapDesc, pullback.map_fst, Category.comp_id,
        h.isoPullback_hom_fst]
    · rw [hr, Category.assoc, pullback.mapDesc, pullback.map_snd, Category.comp_id,
        h.isoPullback_hom_snd]
  rw [e]
  infer_instance

private theorem onto {A B : CommRingCat.{0}} (f : A ⟶ B) [IsClosedImmersion (Spec.map f)] :
    Function.Surjective f.hom := by
  intro b
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2 b
  obtain ⟨y, rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2 x
  exact ⟨_, (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f).symm y).trans hx⟩

variable {A B C : CommRingCat.{0}} (a : A ⟶ C) (b : B ⟶ C)

private def multiply : A ⊗[ℤ] B →ₐ[ℤ] C :=
  Algebra.TensorProduct.lift a.hom.toIntAlgHom b.hom.toIntAlgHom (fun _ _ => Commute.all _ _)

private theorem onto_tensor {Z : Scheme.{0}} [Z.IsSeparated]
    {i : Spec A ⟶ Z} {j : Spec B ⟶ Z}
    (h : IsPullback (Spec.map a) (Spec.map b) i j) :
    Function.Surjective (multiply a b) := by
  let f := CommRingCat.ofHom (multiply a b).toRingHom
  let e := pullbackSpecIso ℤ A B
  have hc : IsClosedImmersion (Spec.map f ≫ e.inv) := by
    refine closed_map h (specZIsTerminal.from Z) (specZIsTerminal.hom_ext _ _)
      (specZIsTerminal.hom_ext _ _) _ ?_ ?_
    · rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      refine RingHom.ext fun x => ?_
      change multiply a b (x ⊗ₜ[ℤ] 1) = a.hom x
      rw [multiply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      refine RingHom.ext fun y => ?_
      change multiply a b (1 ⊗ₜ[ℤ] y) = b.hom y
      rw [multiply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
  rw [MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion] at hc
  exact onto f

private theorem image_mem (F : VerySmallFrame A) (U : Finset Cˣ)
    (h : unitImage a.hom F.units ⊆ U) (x : A) :
    a.hom x ∈ Algebra.adjoin ℤ (Units.val '' (U : Set Cˣ)) := by
  let T := Algebra.adjoin ℤ (Units.val '' (U : Set Cˣ))
  have he : Algebra.adjoin ℤ (Units.val '' (F.units : Set Aˣ)) ≤ T.comap a.hom.toIntAlgHom := by
    apply Algebra.adjoin_le
    rintro _ ⟨u, hu, rfl⟩
    exact Algebra.subset_adjoin ⟨_, h (unitImage_mem a.hom hu), rfl⟩
  rw [F.generate] at he
  exact he (show x ∈ (⊤ : Subalgebra ℤ A) from trivial)

private def combine (F : VerySmallFrame A) (G : VerySmallFrame B)
    (ha : a.hom.Etale) (hs : Function.Surjective (multiply a b)) : VerySmallFrame C := by
  classical
  let U := unitImage a.hom F.units ∪ unitImage b.hom G.units
  refine ⟨F.d, a.hom.comp F.x, RingHom.Etale.stableUnderComposition _ _ F.etale ha, U, ?_, ?_⟩
  · intro i
    obtain ⟨u, hu, he⟩ := F.coord_mem i
    exact ⟨_, Finset.mem_union_left _ (unitImage_mem a.hom hu), congrArg a.hom he⟩
  · apply top_unique
    intro x hx
    clear hx
    obtain ⟨y, rfl⟩ := hs x
    let T := Algebra.adjoin ℤ (Units.val '' (U : Set Cˣ))
    induction y using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add]; exact T.add_mem h k
    | tmul x y =>
      rw [multiply, Algebra.TensorProduct.lift_tmul]
      exact T.mul_mem (image_mem a F U Finset.subset_union_left x)
        (image_mem b G U Finset.subset_union_right y)

end Binary

section Opens
variable {Z : Scheme.{0}} [Z.IsSeparated] {U V T : Z.Opens}

private theorem open_restriction (hU : IsAffineOpen U) (hT : IsAffineOpen T) (e : T ≤ U) :
    IsOpenImmersion (Spec.map (Z.presheaf.map (homOfLE e).op)) := by
  refine @IsOpenImmersion.of_comp _ _ _ _ hU.fromSpec inferInstance ?_
  rw [hU.map_fromSpec hT]
  infer_instance

private def infFrame (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hT : IsAffineOpen T)
    (e : T = U ⊓ V) (F : VerySmallFrame Γ(Z, U)) (G : VerySmallFrame Γ(Z, V)) :
    VerySmallFrame Γ(Z, T) := by
  let a := Z.presheaf.map (homOfLE (show T ≤ U from e.le.trans inf_le_left)).op
  let b := Z.presheaf.map (homOfLE (show T ≤ V from e.le.trans inf_le_right)).op
  have ha : IsOpenImmersion (Spec.map a) := open_restriction hU hT _
  have hb : IsOpenImmersion (Spec.map b) := open_restriction hV hT _
  have ea : Spec.map a ≫ hU.fromSpec = hT.fromSpec := hU.map_fromSpec hT _
  have eb : Spec.map b ≫ hV.fromSpec = hT.fromSpec := hV.map_fromSpec hT _
  have hp : IsPullback (Spec.map a) (Spec.map b) hU.fromSpec hV.fromSpec := by
    refine IsOpenImmersion.isPullback _ _ _ _ (eb.trans ea.symm) ?_
    apply (IsOpenImmersion.opensEquiv hV.fromSpec).injective
    apply Subtype.ext
    change hV.fromSpec ''ᵁ (hV.fromSpec ⁻¹ᵁ hU.fromSpec.opensRange) =
      hV.fromSpec ''ᵁ (Spec.map b).opensRange
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.opensRange_comp,
      hU.opensRange_fromSpec, hV.opensRange_fromSpec, inf_comm, ← e]
    exact TopologicalSpace.Opens.ext ((congrArg (fun f : Spec Γ(Z, T) ⟶ Z => Set.range f) eb).trans
      hT.range_fromSpec).symm
  exact combine a b F G ((HasRingHomProperty.Spec_iff (P := @Etale.{0})).mp
    (inferInstanceAs (Etale (Spec.map a)))) (onto_tensor a b hp)

end Opens

section Meets
variable {Z : Scheme.{0}} (W : FiniteAffines Z)

/-- Paper: Complete I.3.5.3.2, p. 103. Every meet of a nonempty set of
framed labels has a frame, even if the open itself is empty. -/
theorem framed_meet (hw : ∀ i, Nonempty (VerySmallFrame Γ(Z, W.opens i)))
    (s : W.intersections) : Nonempty (VerySmallFrame Γ(Z, W.meet s)) := by
  have := W.separated
  obtain ⟨t, ht⟩ := s
  induction t, Set.toFinite t using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ht).elim
  | @insert i t _ _ ih =>
    let r : W.intersections := ⟨insert i t, ht⟩
    by_cases h : t.Nonempty
    · let v : W.intersections := ⟨t, h⟩
      have e : W.meet r = W.opens i ⊓ W.meet v := by
        refine le_antisymm (le_inf (W.meet_le r (Set.mem_insert ..))
          (W.le_meet fun j hj => W.meet_le r (Set.mem_insert_of_mem _ hj))) (W.le_meet ?_)
        rintro j (rfl | hj)
        · exact inf_le_left
        · exact inf_le_right.trans (W.meet_le v hj)
      exact ⟨infFrame (W.affine i) (W.affine_meet v) (W.affine_meet r) e
        (hw i).some (ih h).some⟩
    · have e : W.meet r = W.opens i := by
        refine le_antisymm (W.meet_le r (Set.mem_insert ..)) (W.le_meet ?_)
        rintro j (rfl | hj)
        · exact le_rfl
        · exact (h ⟨j, hj⟩).elim
      exact e.symm ▸ hw i

/-- The support of an ordered simplex. Repeated labels give the same meet. -/
@[expose] def labels {n : SimplexCategory} (t : Fin (n.len + 1) → W.ι) : W.intersections :=
  ⟨Set.range t, ⟨_, 0, rfl⟩⟩

/-- Pull the coordinates back from vertex zero. The full meet supplies
the remaining unit generators, independently of the order of the labels. -/
def tupleFrame (hw : ∀ i, Nonempty (VerySmallFrame Γ(Z, W.opens i)))
    {n : SimplexCategory} (t : Fin (n.len + 1) → W.ι) :
    VerySmallFrame Γ(Z, W.meet (labels W t)) := by
  have := W.separated
  have e := W.meet_le (labels W t) (i := t 0) (show t 0 ∈ Set.range t from ⟨0, rfl⟩)
  exact infFrame (W.affine (t 0)) (W.affine_meet (labels W t)) (W.affine_meet (labels W t))
    (inf_eq_right.mpr e).symm (hw (t 0)).some (framed_meet W hw (labels W t)).some

/-- The étale coordinates on an ordered intersection are restrictions
of the chosen coordinates at vertex zero. -/
theorem tupleFrame_coordinates (hw : ∀ i, Nonempty (VerySmallFrame Γ(Z, W.opens i)))
    {n : SimplexCategory} (t : Fin (n.len + 1) → W.ι) :
    ∃ e : (tupleFrame W hw t).d = (hw (t 0)).some.d, ∀ i,
      (tupleFrame W hw t).x (MvPolynomial.X i) =
        Z.presheaf.map (homOfLE (W.meet_le (labels W t) (i := t 0)
          (show t 0 ∈ Set.range t from ⟨0, rfl⟩))).op
            ((hw (t 0)).some.x (MvPolynomial.X (Fin.cast e i))) :=
  ⟨rfl, fun _ => rfl⟩

end Meets

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))
local notation "Sm" => smoothZ.FullSubcategory
variable {N : ℕ+} {Z : Scheme.{0}} (g : Z ⟶ Base(N))
  {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  (s : Smooth g) (W : FiniteAffines Z)
local notation "O" => 𝒪[ℂ_[p.val]]
local notation "c" => cyclo d
local notation "π" => pullback.fst g (ProperBetaBMS57.base d)
local notation "raw(" A ")" => CommRingCat.of (O ⊗[ℤ] CommRingCat.carrier
  (ObjectProperty.FullSubcategory.obj (A : Sm)))
local notation "R(" i ")" => integralRing g s (W.affine i)
local notation "J(" i ")" => modelChart g d (A := R(i)) (IsAffineOpen.fromSpec (W.affine i))

/-- Paper: Complete I.3.5.3.2, p. 103. The same finite atlas covers the
completed space and supplies framed smooth integral rings in every degree. -/
theorem framed_atlas_intersections [IsProper g] :
    ∃ C : FiniteAffines Z, (∀ i, Nonempty (VerySmallFrame Γ(Z, C.opens i))) ∧
      (∀ x : (model d g s).rigid.obj, ∃ i, x ∈ Set.range (completedChart g d
        (A := integralRing g s (C.affine i)) (C.affine i).fromSpec s).hom.base) ∧
      ∀ (n : SimplexCategory) (t : Fin (n.len+1) → C.ι),
        Nonempty (VerySmallFrame (integralRing g s (C.affine_meet (labels C t))).obj) := by
  obtain ⟨C, hc, h⟩ := framed_atlas g d s
  exact ⟨C, hc, h, fun _ t => ⟨tupleFrame C hc t⟩⟩

/-- The finite open cover of the actual integral model by the base extensions. -/
@[expose] def modelCover : Scheme.OpenCover.{0} (pullback g (ProperBetaBMS57.base d)) where
  I₀ := W.ι
  X i := Spec (raw(R(i)))
  f i := J(i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => @modelChart_open _ _ g _ _ d R(i)
      (W.affine i).fromSpec (W.affine i).isOpenImmersion_fromSpec⟩
    obtain ⟨i, hi⟩ := W.covers (π x)
    refine ⟨i, ?_⟩
    change x ∈ Set.range (J(i))
    erw [@modelChart_range _ _ g _ _ d R(i) (W.affine i).fromSpec
      (W.affine i).isOpenImmersion_fromSpec, (W.affine i).range_fromSpec]
    exact hi

instance modelCoverFinite : Finite (modelCover g d s W).I₀ := W.finite

instance modelCoverAffine (i : (modelCover g d s W).I₀) : IsAffine ((modelCover g d s W).X i) :=
  inferInstanceAs (IsAffine (Spec (raw(R(i)))))

private theorem mem_tuple {X : Scheme.{0}} (C : Scheme.OpenCover.{0} X)
    {n : SimplexCategory} (r : Fin (n.len+1) → C.I₀) (x : X) :
    x ∈ (intersection C r : Set X) ↔ ∀ i, x ∈ Set.range (C.f (r i)) := by
  rw [intersection, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

variable {n : SimplexCategory} (t : Fin (n.len + 1) → W.ι)
local notation "U" => modelCover g d s W
local notation "H" => W.affine_meet (labels W t)
local notation "T" => integralRing g s H
local notation "j" => IsAffineOpen.fromSpec H
local notation "V" => intersection U t

/-- On the completed model the range is the ordered intersection
of the ranges of the individual vertices. -/
theorem tuple_completed_range [IsProper g] (x : (model d g s).rigid.obj) :
    x ∈ Set.range (completedChart g d (A := T) j s).hom.base ↔
      ∀ i, x ∈ Set.range (completedChart g d (A := R(t i)) (W.affine (t i)).fromSpec s).hom.base := by
  refine (completed_overlap g d s W (labels W t) x).trans ⟨?_, ?_⟩
  · exact fun h i => h ⟨t i, i, rfl⟩
  · rintro h ⟨_, i, rfl⟩
    exact h i

/-- The ordered intersection on the base change is the image of the
base-changed meet. This equality also holds for the empty open. -/
theorem tuple_range : Set.range (modelChart g d (A := T) j) = (V : Set _) := by
  erw [@modelChart_range _ _ g _ _ d T j (IsAffineOpen.isOpenImmersion_fromSpec H),
    IsAffineOpen.range_fromSpec]
  ext x
  rw [Set.mem_preimage, FiniteAffines.meet, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter,
    mem_tuple U t]
  have e (i : W.ι) : x ∈ Set.range ((U).f i) ↔ π x ∈ W.opens i := by
    change x ∈ Set.range (J(i)) ↔ _
    erw [@modelChart_range _ _ g _ _ d R(i) (W.affine i).fromSpec
      (W.affine i).isOpenImmersion_fromSpec, (W.affine i).range_fromSpec]
    rfl
  constructor
  · exact fun h i => (e _).mpr (h ⟨t i, i, rfl⟩)
  · rintro h ⟨_, i, rfl⟩
    exact (e _).mp (h i)

private def tupleIso : Spec (raw(T)) ≅ (V).toScheme := by
  have hi := @modelChart_open _ _ g _ _ d T j (IsAffineOpen.isOpenImmersion_fromSpec H)
  exact IsOpenImmersion.isoOfRangeEq (modelChart g d (A := T) j) (V).ι
    ((tuple_range g d s W t).trans (Scheme.Opens.range_ι _).symm)

/-- The actual ring of the tuple in the Čech cover, in tensor coordinates. -/
def tupleRingIso : Γ((V).toScheme, ⊤) ≅ raw(T) :=
  Scheme.Γ.mapIso (tupleIso g d s W t).op ≪≫ Scheme.ΓSpecIso _

/-- Projection from the entire level ring to tensor coordinates. -/
@[expose] def tupleProjection : (chartRings U).obj n ⟶ raw(T) :=
  tupleRingMap U t ≫ (tupleRingIso g d s W t).hom

section Proper
variable [IsProper g]

/-- The tuple projection induces exactly the indicated map into the model. -/
theorem tupleProjection_over :
    Spec.map (tupleProjection g d s W t) ≫ ((chartAug U (structureMap d g)).app n).unop =
      modelChart g d (A := T) j := by
  have hi := @modelChart_open _ _ g _ _ d T j (IsAffineOpen.isOpenImmersion_fromSpec H)
  let l := (tupleIso g d s W t).hom
  have e : l ≫ (V).ι = modelChart g d (A := T) j :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ ((tuple_range g d s W t).trans
      (Scheme.Opens.range_ι _).symm)
  change Spec.map (tupleRingMap U t ≫ l.appTop ≫ (Scheme.ΓSpecIso (raw(T))).hom) ≫ _ = _
  rw [Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom,
    ← Scheme.toSpecΓ_naturality]
  erw [Category.assoc, Category.assoc]
  exact (congrArg (l ≫ ·) (tuple_over U (structureMap d g) t)).trans e

end Proper

section Coordinates
variable (E : Sm)
local notation "D(" E ")" => CommRingCat.of (Period.Coordinates.D (Period.coordinates c E))
local notation "B(" E ")" => CommRingCat.of (Test.R (fibreTest c E))

private def locIso (q : ℕ) (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalization.Away (q : R) S] : (away q).obj (CommRingCat.of R) ≅ CommRingCat.of S :=
  (IsLocalization.algEquiv (Submonoid.powers (q : R)) (Localization.Away (q : R))
    S).toRingEquiv.toCommRingCatIso

private theorem locIso_over (q : ℕ) (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalization.Away (q : R) S] :
    (toAway q).app (CommRingCat.of R) ≫ (locIso q R S).hom =
      CommRingCat.ofHom (algebraMap R S) :=
  CommRingCat.hom_ext (RingHom.ext (IsLocalization.algEquiv
    (Submonoid.powers (q : R)) (Localization.Away (q : R)) S).commutes)

/-- Coordinates of the algebraic chart before completion. -/
def genericRingIso : (away p.val).obj (raw(E)) ≅ D(E) :=
  @locIso p.val _ _ _ _ (Period.coordinates c E).integral (Period.coordinates c E).loc

/-- The punctured completion of the tensor ring is the ring of the affinoid. -/
def completedRingIso : (away p.val).obj ((LiftConstants.completion p.val).obj (raw(E))) ≅ B(E) :=
  Iso.refl _

private theorem genericRingIso_over :
    Spec.map (genericRingIso d E).hom ≫ Spec.map ((toAway p.val).app (raw(E))) =
      (chartOpen c E).generic := by
  erw [← Spec.map_comp, genericRingIso, locIso_over]
  exact (Category.comp_id _).symm

/-- The map between the two algebraic corners of the completed chart
square agrees with localization of the completion unit. -/
theorem completion_fibrePoint :
    (away p.val).map ((unit p.val).app (raw(E))) ≫ (completedRingIso d E).hom =
      (genericRingIso d E).hom ≫ CommRingCat.ofHom (fibrePoint c E) := by
  have := ArcSupport.epi p.val (raw(E))
  apply (cancel_epi ((toAway p.val).app (raw(E)))).mp
  rw [← Category.assoc, ← (toAway p.val).naturality, ← Category.assoc, genericRingIso]
  erw [locIso_over]
  exact CommRingCat.hom_ext (RingHom.ext fun x => (fibrePoint_apply c E x).symm)

end Coordinates

local notation "D" => CommRingCat.of (Period.Coordinates.D (Period.coordinates c T))
local notation "B" => CommRingCat.of (Test.R (fibreTest c T))
local notation "L" => Functor.obj (chartRings U) n
local notation "q" => p.val
local notation "P" => tupleProjection g d s W t

/-- The punctured completion of the actual intersection in the base-changed cover. -/
def tupleCompletedIso : (away q).obj ((LiftConstants.completion q).obj Γ((V).toScheme, ⊤)) ≅ B :=
  (away q).mapIso ((LiftConstants.completion q).mapIso (tupleRingIso g d s W t)) ≪≫ completedRingIso d T

/-- The projection to the algebraic generic chart before completion. -/
@[expose] def genericProjection : (away q).obj L ⟶ D :=
  (away q).map P ≫ (genericRingIso d T).hom

/-- The punctured projection lands in the ring used by the affinoid comparison. -/
@[expose] def completedProjection : (away q).obj ((LiftConstants.completion q).obj L) ⟶ B :=
  (away q).map ((LiftConstants.completion q).map (tupleRingMap U t)) ≫ (tupleCompletedIso g d s W t).hom

/-- Completion followed by projection is projection followed by the map of
the completed comparison square. -/
theorem tuple_fibrePoint :
    (away q).map ((unit q).app L) ≫ completedProjection g d s W t =
      genericProjection g d s W t ≫ CommRingCat.ofHom (fibrePoint c T) := by
  have e : completedProjection g d s W t =
      (away q).map ((LiftConstants.completion q).map P) ≫ (completedRingIso d T).hom := by
    rw [tupleProjection, Functor.map_comp, Functor.map_comp, Category.assoc]
    rfl
  rw [e, ← Category.assoc, ← Functor.map_comp, ← (unit q).naturality, Functor.map_comp,
    Category.assoc, completion_fibrePoint, genericProjection, Category.assoc, Functor.id_map]

section Cochains
attribute [local instance] AffineCris.cochainSigns
open Generic Support HomologicalComplex Opposite AnalyticFramedDescent
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable (m : ℕ)

/-- The termwise cochain square with the original tuple projection, the
isomorphism of punctured rings and the map into the affinoid ring. -/
theorem tuple_cochains :
    (away q ⋙ etale m).map (tupleRingMap U t) ≫
      (away q ⋙ etale m).map ((unit q).app Γ((V).toScheme, ⊤)) ≫
      (etale m).map (tupleCompletedIso g d s W t).hom =
    (etale m).map (genericProjection g d s W t) ≫
      (etale m).map (CommRingCat.ofHom (fibrePoint c T)) := by
  have ht := tuple_completion U q t (away q ⋙ etale m)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  let E := etale.{0} m
  refine (congrArg (E.map ((away q).map ((unit q).app L)) ≫ ·)
    (E.map_comp ((away q).map ((LiftConstants.completion q).map (tupleRingMap U t)))
      (tupleCompletedIso g d s W t).hom).symm).trans ?_
  exact (E.map_comp _ (completedProjection g d s W t)).symm.trans
    ((congrArg E.map (tuple_fibrePoint g d s W t)).trans (E.map_comp _ _))

variable [NeZero m]

/-- Comparison on the actual punctured ring of one ordered intersection. -/
@[expose] def tupleComparison (k : ℕ) :
    ((etale m).obj ((away q).obj ((LiftConstants.completion q).obj Γ((V).toScheme, ⊤)))).homology (k+1) →+
      (siteH (AnalyticEtale.topology (affineGeneric c T)) k).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod m))) :=
  ((fibreComparison c T k).app (AddCommGrpCat.of (ULift.{1} (ZMod m)))).hom.comp
    ((bigSmallEquiv.{2} m integers (Spec B) k).toAddMonoidHom.comp
      (homologyMap ((etale m).map (tupleCompletedIso g d s W t).hom) (k+1)).hom)

/-- Paper: Complete I.3.5.3.2, p. 103. Only the comparison on the Kummer
limit of the displayed frame is needed here, and only for nonzero fibres. -/
theorem tupleComparison_bijective (hw : ∀ i, Nonempty (VerySmallFrame Γ(Z, W.opens i)))
    (h : Nontrivial (fibreTest c T).R → ∀ k,
      IsIso (frameAlpha c (E := T) (tupleFrame W hw t) m k)) (k : ℕ) :
    Function.Bijective (tupleComparison g d s W t m k) := by
  have hi := frameFibre_isIso c (E := T) (tupleFrame W hw t) m h k
  exact ((ConcreteCategory.isIso_iff_bijective _).mp hi).comp
    ((bigSmallEquiv.{2} m integers (Spec B) k).bijective.comp (ConcreteCategory.bijective_of_isIso
      (homologyMap ((etale m).map (tupleCompletedIso g d s W t).hom) (k+1))))

end Cochains

section Generic
open Opposite
local notation "η" => sp (Subring.subtype O)
local notation "Y" => pullback (structureMap d g) η
local notation "v" => pullback.fst (structureMap d g) η
local notation "O₀" => CommRingCat.of O

/-- Identify the generic fibre of the integral model used in the completed
square with the fibre over the localization used in punctured descent. -/
def genericBase : Spec (CommRingCat.of ℂ_[q]) ⟶ Spec ((away q).obj O₀) := by
  have : IsLocalization.Away (q : O) ℂ_[q] := field_localization (q : O) (by
    rw [Subring.coe_natCast]
    exact Period.pseudo c)
  exact Spec.map (locIso q O ℂ_[q]).hom

theorem generic_pullback : IsPullback v
    (pullback.snd (structureMap d g) η ≫ genericBase d) (structureMap d g)
    (Spec.map ((toAway q).app O₀)) := by
  have : IsLocalization.Away (q : O) ℂ_[q] := field_localization (q : O) (by
    rw [Subring.coe_natCast]
    exact Period.pseudo c)
  have hi : IsIso (genericBase d) := by
    unfold genericBase
    infer_instance
  have hb : IsPullback η (genericBase d) (𝟙 _) (Spec.map ((toAway q).app O₀)) := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Category.comp_id, genericBase, ← Spec.map_comp, locIso_over]
    rfl
  simpa only [Category.comp_id] using (IsPullback.of_hasPullback (structureMap d g) η).paste_vert hb

variable [IsProper g]
local notation "a" => chartAug U (structureMap d g)

/-- The actual augmentation to the algebraic generic charts in punctured descent. -/
@[expose] def genericAug :
    (Functor.const SimplexCategory).obj (op Y) ⟶ spectra (chartRings U ⋙ away q) :=
  fibreAug a (toAway q) (generic_pullback g d) (ArcSupport.epi q O₀) (away_pushout q)

/-- The localized level map followed by the Čech augmentation is the
algebraic generic chart of the completed square. -/
theorem genericProjection_over :
    Spec.map (genericProjection g d s W t) ≫ ((genericAug g d s W).app n).unop =
      genericChart g d (A := T) j := by
  have := ArcSupport.epi q O₀
  have hv : Mono v := (generic_pullback g d).mono_fst_of_mono
    (inferInstanceAs (Mono (Scheme.Spec.map ((toAway q).app O₀).op)))
  have h := (fibre_cartesian a (toAway q) (generic_pullback g d) (ArcSupport.epi q O₀)
    (away_pushout q) n).w
  have he : (toAway q).app L ≫ (away q).map P = P ≫ (toAway q).app (raw(T)) :=
    ((toAway q).naturality P).symm
  apply (cancel_mono v).mp
  have ee : Spec.map (genericProjection g d s W t) ≫ Spec.map ((toAway q).app L) =
      (chartOpen c T).generic ≫ Spec.map P := by
    rw [← Spec.map_comp, genericProjection, ← Category.assoc, he, Category.assoc,
      Spec.map_comp, Spec.map_comp, genericRingIso_over]
    rfl
  refine (Category.assoc _ _ _).trans ((congrArg (Spec.map (genericProjection g d s W t) ≫ ·)
    h.symm).trans ?_)
  erw [← Category.assoc, ee, Category.assoc]
  exact (congrArg ((chartOpen c T).generic ≫ ·) (tupleProjection_over g d s W t)).trans
    (genericChart_fst g d (A := T) j).symm

open Generic Support HomologicalComplex
attribute [local instance] AffineCris.cochainSigns
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
variable (m : ℕ)

/-- The augmented diagram before taking the total. Each component is
restriction to an algebraic level followed by completion and inversion. -/
@[expose] def puncturedAug :
    (Functor.const SimplexCategory).obj ((sections m).obj (op Y)) ⟶
      (chartRings U ⋙ LiftConstants.completion q) ⋙ away q ⋙ etale m :=
  cechAug (genericAug g d s W) (sections m) ≫
    Functor.whiskerRight (Functor.whiskerLeft (chartRings U) (unit q)) (away q ⋙ etale m)

/-- This diagram gives precisely the map of total complexes in punctured descent. -/
theorem puncturedAug_total :
    totalAugmentation (puncturedAug g d s W m) =
      restrictGeneric q m a (generic_pullback g d) := by
  let b := cechAug (genericAug g d s W) (sections m)
  let u := Functor.whiskerRight (Functor.whiskerLeft (chartRings U) (unit q)) (away q ⋙ etale m)
  have e : b ≫ u = (Functor.const SimplexCategory).map (𝟙 _) ≫ puncturedAug g d s W m := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  exact (Category.id_comp _).symm.trans (totalAugmentation_naturality b _ _ u e).symm

/-- On every simplex the restriction in the augmentation, projected to
one tuple, is pullback along the algebraic side of the completed square. -/
theorem puncturedAug_tuple :
    (puncturedAug g d s W m).app n ≫ (etale m).map (completedProjection g d s W t) =
      (sections m).map (genericChart g d (A := T) j).op ≫
        (etale m).map (CommRingCat.ofHom (fibrePoint c T)) := by
  change ((sections m).map ((genericAug g d s W).app n) ≫
    (etale m).map ((away q).map ((unit q).app L))) ≫ _ = _
  let E := etale.{0} m
  have ht := (E.map_comp _ (completedProjection g d s W t)).symm.trans
    ((congrArg E.map (tuple_fibrePoint g d s W t)).trans (E.map_comp _ _))
  refine (Category.assoc _ _ _).trans ((congrArg ((sections m).map
    ((genericAug g d s W).app n) ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans ?_))
  have e := congrArg Quiver.Hom.op (genericProjection_over g d s W t)
  have he := ((sections m).map_comp ((genericAug g d s W).app n)
    (Spec.map (genericProjection g d s W t)).op).symm.trans (congrArg (sections m).map e)
  exact congrArg (· ≫ E.map (CommRingCat.ofHom (fibrePoint c T))) he

variable [NeZero m]

local notation "Zm" => (AddCommGrpCat.of (ULift (ZMod m)) : (AddCommGrpCat : Type 2))

private theorem section_class {X Z₁ : Scheme.{0}} (f : Z₁ ⟶ X) (k : ℕ)
    (x : ((sections m).obj (op X)).homology (k+1)) :
    (finiteEtaleMap f k).app Zm (bigSmallEquiv.{2} m integers X k x) =
      bigSmallEquiv.{2} m integers Z₁ k (homologyMap ((sections m).map f.op) (k+1) x) :=
  (KummerCircle.finiteEtaleMap_eq_constantPullback f k Zm _).trans
    (bigSmallEquiv_natural.{2} m integers f k x)

private theorem restriction_class {X : Scheme.{0}} {R S : CommRingCat.{0}}
    (f : Spec R ⟶ X) (r : R ⟶ S) (k : ℕ)
    (x : ((sections m).obj (op X)).homology (k+1)) :
    bigSmallEquiv.{2} m integers (Spec S) k
        (homologyMap ((sections m).map f.op ≫ (etale m).map r) (k+1) x) =
      (finiteEtaleMap (Spec.map r) k).app Zm
        ((finiteEtaleMap f k).app Zm (bigSmallEquiv.{2} m integers X k x)) := by
  have e := homologyMap_comp ((sections m).map f.op) ((sections m).map (Spec.map r).op) (k+1)
  refine (congrArg (bigSmallEquiv.{2} m integers (Spec S) k)
    (ConcreteCategory.congr_hom e x)).trans ?_
  exact (section_class m (Spec.map r) k _).symm.trans
    (congrArg ((finiteEtaleMap (Spec.map r) k).app Zm) (section_class m f k x).symm)

/-- Paper: Complete I.3.5.3.2, pp. 103–104. On each ordered tuple the
cohomology class from the augmented diagram maps to the restriction of
the global analytic comparison along the actual completed chart. -/
theorem tuple_square (k : ℕ) (x : ((sections m).obj (op Y)).homology (k+1)) :
    tupleComparison g d s W t m k (homologyMap
      ((puncturedAug g d s W m).app n ≫
        (away q ⋙ etale m).map ((LiftConstants.completion q).map (tupleRingMap U t))) (k+1) x) =
    ((algToAn (model d g s).genericCover k ≫
      analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c T)
        (completedChart g d (A := T) j s ≫ (realization (model d g s)).hom) k).app Zm)
      (bigSmallEquiv.{2} m integers Y k x) := by
  have he : ((puncturedAug g d s W m).app n ≫
      (away q ⋙ etale m).map ((LiftConstants.completion q).map (tupleRingMap U t))) ≫
        (etale m).map (tupleCompletedIso g d s W t).hom =
      (sections m).map (genericChart g d (A := T) j).op ≫
        (etale m).map (CommRingCat.ofHom (fibrePoint c T)) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((puncturedAug g d s W m).app n ≫ ·)
      ((etale m).map_comp ((away q).map ((LiftConstants.completion q).map (tupleRingMap U t)))
        (tupleCompletedIso g d s W t).hom).symm).trans ?_
    exact puncturedAug_tuple g d s W t m
  have hc := restriction_class m (genericChart g d (A := T) j)
    (CommRingCat.ofHom (fibrePoint c T)) k x
  rw [← he, homologyMap_comp] at hc
  exact (congrArg ((fibreComparison c T k).app Zm) hc).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (completed_square g d (A := T) j s k) Zm) _)

end Generic
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticModel
