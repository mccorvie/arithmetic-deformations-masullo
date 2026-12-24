module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Charts
public import Mathlib.Topology.QuasiSeparated
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Qcqs_Imports

/-!
# From affinoid towers to arbitrary qcqs pro-étale objects

Paper: Scholze1, Lemma 3.16, p. 27. Compactness and quasi-separatedness
refer here to the actual inverse limit of topological spaces. We first
descend over quasi-compact open subobjects of a single chart and then over
the finite open cover of the given object.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits Opposite ProEtale

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "H" => proPoints S
local notation "Pts" => ProEtale.points S

local notation "Top" => Pro.space S.space

variable {A : Set C} {U V W : (objects S).FullSubcategory}

section

private theorem compact_limit {I : Type} [SmallCategory I] [IsCofiltered I]
    (X : I ⥤ TopCat.{0}) (c : Cone X) (hc : IsLimit c)
    (hs : ∀ i, SpectralSpace (X.obj i))
    (hm : ∀ {i j} (a : i ⟶ j), IsSpectralMap (X.map a)) : CompactSpace c.pt := by
  have h := TopCat.isTopologicalBasis_cofiltered_limit X c hc
    (fun i => {s : Set (X.obj i) | IsOpen s}) (fun i => TopologicalSpace.isTopologicalBasis_opens)
    (fun _ => isOpen_univ) (fun _ _ _ h k => IsOpen.inter h k)
    (fun _ _ f _ h => IsOpen.preimage (hm f).continuous h)
  constructor
  apply isCompact_of_finite_subcover
  intro ι O ho hO
  choose j hj using fun z : c.pt => Set.mem_iUnion.mp (hO (Set.mem_univ z))
  choose P hP hp hs' using fun z => h.exists_subset_of_mem_open (hj z) (ho (j z))
  obtain ⟨s, h⟩ := finite_subcover (X := X) (isLimitOfPreserves (forget TopCat) hc) hs hm P hp hP
  classical
  refine ⟨s.image j, fun z _ => ?_⟩
  obtain ⟨x, hx, he⟩ := h z
  exact Set.mem_iUnion₂.mpr ⟨j x, Finset.mem_image_of_mem j hx, hs' x he⟩

/-- The limit topology on a chart is quasi-compact. -/
theorem chart_compact (M : Charts S A) (hu : U ∈ charts S A) :
    CompactSpace ((Top).obj U.obj) := by
  obtain ⟨I, _, _, B, _, hb⟩ := hu
  let c : Cone (B.F ⋙ constPro C) := Cone.mk U.obj B.π
  let t : Cocone (B.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone c
  have ht : IsColimit t := isColimitCoconeLeftOpOfCone _ B.lim
  have h : IsLimit ((Top).mapCone c) :=
    Functor.Initial.isLimitWhiskerEquiv (unopUnop I) _ (Pro.isLimitOfPresentation S.space ht)
  let e := Functor.isoWhiskerLeft B.F (Pro.extendConst S.space)
  exact compact_limit (B.F ⋙ S.space) _ ((IsLimit.postcomposeHomEquiv e _).symm h)
    (fun i => M.spectral _ (hb i)) (fun f => M.maps _ (hb _) (hb _))

private theorem image_open (G : Geometry S) (M : Charts S A) (f : V ⟶ U)
    (hf : IsProEtale S f.hom) : IsOpen (Set.range ((Top).map f.hom)) := by
  obtain ⟨X, Y, d, b, e⟩ := image_at_stage S G M.laws f hf
  have h : Continuous (show (Top).obj U.obj → S.space.obj Y from project S b) :=
    ((Pro.extendConst S.space).hom.app Y).hom.continuous.comp ((Top).map b.hom).hom.continuous
  exact e.symm ▸ (M.opens d).isOpen_range.preimage h

private theorem mono_points (G : Geometry S) (f : V ⟶ U) [Mono f]
    (hf : IsProEtale S f.hom) : Function.Injective ((H).map f) := by
  intro x y e
  obtain ⟨hp, hp'⟩ := covering_pullback S G f f hf
  obtain ⟨z, hx, hy⟩ := lift_square S G (p := pullback.fst f f) (q := pullback.snd f f)
    (f := f) (g := f) ((IsPullback.of_hasPullback f f).map (objects S).ι) x y e
  rw [(cancel_mono f).mp (pullback.condition (f := f) (g := f))] at hx
  exact hx.symm.trans hy

end

section

private theorem subcover (G : Geometry S) (M : Charts S A) (f : V ⟶ U) [Mono f]
    (hf : IsProEtale S f.hom) (hc : IsCompact (Set.range ((Top).map f.hom)))
    {Y : (H).obj V → D} (g : ∀ i, Y i ⟶ V) (he : ∀ i, IsProEtale S (g i).hom)
    (hs : ∀ i, i ∈ Set.range ((H).map (g i))) :
    ∃ s : Finset ((H).obj V), ∀ z : (H).obj V, ∃ i ∈ s, z ∈ Set.range ((H).map (g i)) := by
  obtain ⟨s, h⟩ := hc.elim_finite_subcover
    (fun i => Set.range ((Top).map (g i ≫ f).hom))
    (fun i => image_open S G M (g i ≫ f) ((IsProEtale S).comp_mem _ _ (he i) hf))
    (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hs x
      exact Set.mem_iUnion.mpr ⟨x, y, (ConcreteCategory.congr_hom ((H).map_comp (g x) f) y).trans
        (congrArg ((H).map f) hy)⟩)
  refine ⟨s, fun z => ?_⟩
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (h (Set.mem_range_self z))
  exact ⟨i, hi, y, mono_points S G f hf
    ((ConcreteCategory.congr_hom ((H).map_comp (g i) f) y).symm.trans hy)⟩

private theorem qc_image (G : Geometry S) (M : Charts S A) (f : V ⟶ U) [Mono f]
    (hf : IsProEtale S f.hom) (hc : IsCompact (Set.range ((Top).map f.hom))) :
    (ProEtaleSite S).IsQuasiCompactObject V := by
  intro E hE
  choose Y g hg he hs using (refinement S G.products _).mp hE
  obtain ⟨s, h⟩ := subcover S G M f hf hc g he hs
  choose i a ha using fun z => (Sieve.mem_ofArrows_iff _ _ _).mp (hg z)
  let B : PreZeroHypercover.{1} V := ⟨ULift.{1} ↥s, fun z => Y z.down, fun z => g z.down⟩
  refine ⟨B, ⟨fun z => i z.down, fun z => a z.down, fun z => (ha z.down).symm⟩, ?_,
    Set.finite_range _⟩
  apply covers
  refine (family_iff S B.X B.f).mpr ⟨fun z => (arrows_iff S G.products.closure _).mpr
    (he z.down), fun x => ?_⟩
  obtain ⟨z, hz, hzx⟩ := h x
  exact ⟨⟨⟨z, hz⟩⟩, hzx⟩

end

section

open ConstantsArrow

local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "J" => ProEtaleSite S

variable (F : Sheaf (EtaleSite S) Ab) [Injective F]

private def Vanishes (U : D) : Prop :=
  ∀ p : ℕ, 0 < p →
    IsZero ((((sheafSections (J) Ab).obj (op U)).rightDerived p).obj ((inverseImage S).obj F))

private theorem descend (G : Geometry S) (E : PreZeroHypercover.{1} U) [Finite E.I₀]
    (he : ∀ i, IsProEtale S (E.f i).hom)
    (hs : ∀ z : (H).obj U, ∃ i, z ∈ Set.range ((H).map (E.f i)))
    (h : letI := hasProducts S E G he
         ∀ (n : ℕ) (t : Fin (n + 1) → E.I₀),
           let T := (∏ᶜ fun a => Over.mk (E.f (t a))).left
           (J).IsQuasiCompactObject T ∧ Vanishes S F T) : Vanishes S F U := by
  intro p hp
  have := hasProducts S E G he
  have hE : E.sieve₀ ∈ (J) U := covers S ((family_iff S E.X E.f).mpr
    ⟨fun i => (arrows_iff S G.products.closure _).mpr (he i), hs⟩)
  exact Stacks.CechSite.AcyclicOfSize.isZero_rightDerived_of_isZero_cechCohomology.{1,1,0,1}
    (J) E hE _ (fun n t => (h n t).2) p
    (cech_vanishing S E G F he (fun n t => (h n t).1) p hp)

private theorem open_vanishing (G : Geometry S) (M : Charts S A)
    (f : V ⟶ U) [Mono f] (hf : IsProEtale S f.hom)
    (hc : IsCompact (Set.range ((Top).map f.hom)))
    (g : V ⟶ W) [Mono g] (hg : IsProEtale S g.hom) (hw : W ∈ charts S A) :
    Vanishes S F V := by
  obtain ⟨Y, l, hs, he, ht⟩ := refine_mono S G M g hg hw
  have h (z : (H).obj V) : z ∈ Set.range ((H).map (l z)) := by
    obtain ⟨y, hy⟩ := hs z
    rw [Functor.map_comp, ConcreteCategory.comp_apply] at hy
    exact ⟨y, mono_points S G g hg hy⟩
  obtain ⟨s, h'⟩ := subcover S G M f hf hc l he h
  let E : PreZeroHypercover.{1} V := ⟨ULift.{1} ↥s, fun i => Y i.down, fun i => l i.down⟩
  have : Finite E.I₀ := inferInstanceAs (Finite (ULift.{1} ↥s))
  have he' (i : E.I₀) : IsProEtale S (E.f i).hom := he i.down
  refine descend S F G E he' ?_ ?_
  · intro z
    obtain ⟨i, hi, hij⟩ := h' z
    exact ⟨⟨⟨i, hi⟩⟩, hij⟩
  · intro n t
    have := hasProducts S E G he'
    have hT := ht n (fun j => (t j).down)
    exact ⟨chart_qc S G M hT, sections_vanishing S G (chart_basis S G M) F _ hT⟩

end

section

private def Intersection (A : Set C) (Y : Over U) : Prop :=
  IsProEtale S Y.hom.hom ∧ Mono Y.hom ∧ IsCompact (Set.range ((Top).map Y.hom.hom)) ∧
    ∃ (T : D) (g : Y.left ⟶ T), Mono g ∧ IsProEtale S g.hom ∧ T ∈ charts S A

private theorem intersection_iso {Y Z : Over U} (e : Y ≅ Z) (h : Intersection S A Z) :
    Intersection S A Y := by
  obtain ⟨he, hm, hc, T, g, hg, hi, ht⟩ := h
  let i : Y.left ≅ Z.left := (Over.forget U).mapIso e
  have w : i.hom ≫ Z.hom = Y.hom := Over.w e.hom
  have a : IsProEtale S i.hom.hom := iso_isProEtale S (((objects S).ι.mapIso i).hom)
  refine ⟨w ▸ (show IsProEtale S (i.hom ≫ Z.hom).hom from
    (IsProEtale S).comp_mem _ _ a he), w ▸ (inferInstanceAs (Mono (i.hom ≫ Z.hom))),
    ?_, T, i.hom ≫ g, inferInstance, (IsProEtale S).comp_mem _ _ a hi, ht⟩
  let F := (objects S).ι ⋙ Pro.space S.space
  have hs := (ConcreteCategory.bijective_of_isIso (F.map i.hom)).2
  change IsCompact (Set.range (F.map Y.hom))
  rw [← w, Functor.map_comp]
  have h : Set.range (F.map i.hom ≫ F.map Z.hom) = Set.range (F.map Z.hom) := by
    ext x
    constructor
    · exact fun ⟨y, hy⟩ => ⟨F.map i.hom y, hy⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := hs z
      exact ⟨y, rfl⟩
  rw [h]
  exact hc

private theorem compact_intersection (G : Geometry S) (M : Charts S A)
    [QuasiSeparatedSpace ((Top).obj U.obj)] (f : V ⟶ U) (g : W ⟶ U)
    (hf : IsProEtale S f.hom) (hg : IsProEtale S g.hom)
    (hV : V ∈ charts S A) (hc : IsCompact (Set.range ((Top).map g.hom)))
    [HasPullback f g] [PreservesLimit (cospan f g) (objects S).ι] :
    IsCompact (Set.range ((Top).map (pullback.fst f g ≫ f).hom)) := by
  have : CompactSpace ((Top).obj V.obj) := chart_compact S M hV
  have h : Set.range ((H).map (pullback.fst f g ≫ f)) =
      Set.range ((H).map f) ∩ Set.range ((H).map g) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      constructor
      · rw [Functor.map_comp]
        exact ⟨_, rfl⟩
      · rw [pullback.condition, Functor.map_comp]
        exact ⟨_, rfl⟩
    · rintro ⟨⟨y, rfl⟩, z, hz⟩
      obtain ⟨t, ht, _⟩ := lift_square S G (p := pullback.fst f g) (q := pullback.snd f g)
        (f := f) (g := g) ((IsPullback.of_hasPullback f g).map (objects S).ι) y z hz.symm
      exact ⟨t, by rw [Functor.map_comp, ConcreteCategory.comp_apply, ht]⟩
  have h' : Set.range ((Top).map (pullback.fst f g ≫ f).hom) =
      Set.range ((Top).map f.hom) ∩ Set.range ((Top).map g.hom) := h
  rw [h']
  exact QuasiSeparatedSpace.inter_isCompact _ _ (image_open S G M f hf)
    (isCompact_range ((Top).map f.hom).hom.continuous) (image_open S G M g hg) hc

private theorem intersection_product (G : Geometry S) (M : Charts S A)
    [QuasiSeparatedSpace ((Top).obj U.obj)] :
    ∀ (n : ℕ) (Y : Fin (n + 1) → Over U) [HasProduct Y],
      (∀ i, IsProEtale S (Y i).hom.hom) → (∀ i, Mono (Y i).hom) →
      (∀ i, (Y i).left ∈ charts S A) → Intersection S A (∏ᶜ Y) := by
  intro n
  induction n with
  | zero =>
    intro Y _ he hm hc
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    apply intersection_iso S (productUniqueIso Y)
    have h (i) : Intersection S A (Y i) := by
      have := chart_compact S M (hc i)
      exact ⟨he i, hm i, isCompact_range ((Top).map (Y i).hom.hom).hom.continuous,
        (Y i).left, 𝟙 _, inferInstance, (IsProEtale S).id_mem _, hc i⟩
    exact h _
  | succ n ih =>
    intro Y _ he hm hc
    let Z := fun i : Fin (n + 1) => Y i.succ
    have : HasProduct Z := Stacks.Sites.hasProduct_over_fin n Z
      (fun i _ g => (covering_pullback S G _ g (he i.succ)).1)
    let T := ∏ᶜ Z
    obtain ⟨ht, hmt, hct, _⟩ := ih Z (fun i => he i.succ) (fun i => hm i.succ)
      (fun i => hc i.succ)
    let f := (Y 0).hom
    obtain ⟨hp, hp'⟩ := covering_pullback S G f T.hom (he 0)
    have a := pullback.isLimit f T.hom
    have b := extendFanIsLimit Y (productIsProduct Z) a.pullbackConeEquivBinaryFanFunctor
    apply intersection_iso S ((productIsProduct Y).conePointUniqueUpToIso b)
    have hk : IsProEtale S (pullback.fst f T.hom).hom :=
      MorphismProperty.of_isPullback (P := IsProEtale S)
        ((IsPullback.of_hasPullback f T.hom).map (objects S).ι).flip ht
    have : Mono T.hom := hmt
    have : Mono f := hm 0
    exact ⟨(IsProEtale S).comp_mem _ _ hk (he 0), inferInstanceAs (Mono (pullback.fst f T.hom ≫ f)),
      compact_intersection S G M f T.hom (he 0) ht (hc 0) hct,
      (Y 0).left, pullback.fst f T.hom,
      (IsPullback.of_hasPullback f T.hom).mono_fst_of_mono hmt, hk, hc 0⟩

end

section

private theorem chart_near (G : Geometry S) (M : Charts S A) (x : (H).obj U) :
    ∃ (V : D) (g : V ⟶ U), IsProEtale S g.hom ∧ Mono g ∧ V ∈ charts S A ∧
      x ∈ Set.range ((H).map g) := by
  obtain ⟨I, _, _, B, hB⟩ := Stages.of_mem S U.property
  let i : I := Classical.choice IsCofiltered.nonempty
  let b := leg S B i
  obtain ⟨X, d, hx, hd, y, hy⟩ := M.cover (B.F.obj i) (project S b x)
  let a := (ν S).map d
  have he : IsProEtale S a.hom := const_isProEtale S (G.etale d)
  obtain ⟨hp, hp'⟩ := covering_pullback S G a b he
  let p := pullback.fst a b
  let q := pullback.snd a b
  have sq : IsPullback p.hom q.hom a.hom b.hom :=
    (IsPullback.of_hasPullback a b).map (objects S).ι
  have : Mono a := inferInstanceAs (Mono ((ν S).map d))
  refine ⟨_, q, MorphismProperty.of_isPullback sq he, inferInstanceAs (Mono (pullback.snd a b)),
    chart_at_leg S G M B hB i d hx p q sq, ?_⟩
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app X)).2 y
  have h : (H).map a z = (H).map b x := by
    apply (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app _)).1
    exact (ConcreteCategory.congr_hom ((constantPoints S).hom.naturality d) z).trans
      ((congrArg ((Pts).map d) hz).trans hy)
  obtain ⟨t, _, ht⟩ := lift_square S G (p := p) (q := q) (f := a) (g := b) sq z x h
  exact ⟨t, ht⟩

/-- Topological quasi-compactness suffices for site quasi-compactness. -/
theorem qc_of_compact (G : Geometry S) (M : Charts S A)
    [CompactSpace ((Top).obj U.obj)] : (ProEtaleSite S).IsQuasiCompactObject U :=
  qc_image S G M (𝟙 U) ((IsProEtale S).id_mem _) (isCompact_range ((Top).map _).hom.continuous)

open ConstantsArrow
local notation "Ab" => (AddCommGrpCat : Type 2)

/-- Paper: Scholze1, Lemma 3.16, p. 27. Positive-degree vanishing on
any object whose underlying topological space is qcqs. -/
theorem qcqs_vanishing (G : Geometry S) (M : Charts S A)
    (F : Sheaf (EtaleSite S) Ab) [Injective F] (U : D)
    [CompactSpace ((Top).obj U.obj)] [QuasiSeparatedSpace ((Top).obj U.obj)]
    (q : ℕ) (hq : 0 < q) :
    IsZero ((((sheafSections (ProEtaleSite S) Ab).obj (op U)).rightDerived q).obj
      ((inverseImage S).obj F)) := by
  choose Y g he hm hc hs using fun x : (H).obj U => chart_near S G M x
  obtain ⟨s, h⟩ := subcover S G M (𝟙 U) ((IsProEtale S).id_mem _)
    (isCompact_range ((Top).map _).hom.continuous) g he hs
  let E : PreZeroHypercover.{1} U := ⟨ULift.{1} ↥s, fun i => Y i.down, fun i => g i.down⟩
  have : Finite E.I₀ := inferInstanceAs (Finite (ULift.{1} ↥s))
  have he' (i : E.I₀) : IsProEtale S (E.f i).hom := he i.down
  refine descend S F G E he' ?_ ?_ q hq
  · intro z
    obtain ⟨i, hi, hij⟩ := h z
    exact ⟨⟨⟨i, hi⟩⟩, hij⟩
  · intro n t
    have := hasProducts S E G he'
    let Z := fun i => Over.mk (E.f (t i))
    obtain ⟨hf, _, hK, T, a, _, ha, ht⟩ := intersection_product S G M n Z
      (fun i => he' (t i)) (fun i => hm (t i).down) (fun i => hc (t i).down)
    exact ⟨qc_image S G M (∏ᶜ Z).hom hf hK, open_vanishing S F G M (∏ᶜ Z).hom hf hK a ha ht⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
