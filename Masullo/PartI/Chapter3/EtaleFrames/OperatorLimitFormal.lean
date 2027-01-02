module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFormalPieces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipalSpectrum
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleSupport
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Formal
import Masullo.PartI.Chapter3.Periods.Analytic.FormalCoverPullbackCompatibility

/-!
# Formal AΩ descent on the supports of marked principal charts

Paper: Complete I.3.5.3.1, pp. 102–103. Finite intersections on the formal
model give a diagram on the support poset of one atlas. An atlas arrow
reindexes this diagram by direct image of labels before restricting to the
receiving opens. Descent uses the derived category of the whole diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Limits Opposite TopologicalSpace FormalLeg Analytification
open Stacks.DerivedFunctor Masullo.Complete.EInfinity
open Masullo.Foundations.PrismaticSite PullbackClosure

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
variable (X : Atlas)

open scoped NormedField Valued TensorProduct

local notation "baseOf" A:max => Analytification.sp (algebraMap 𝒪[c.C]
  (𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (Atlas.base A))))
local notation "Space" A:max => formalSpace (baseOf A)
local notation "Site" A:max => formalZariski (baseOf A)
local notation "Coeff" => (ULift (Ainf c) : Type 1)
local notation "scalars" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))

/-- The intersection of all marked formal opens indexed by a support. -/
@[expose] def formalMeet (s : X.affineCover.intersections) : Opens (Space X) :=
  ⨅ j : s.val, (X.cover.piece j.val).formalOpen c

theorem formalMeet_le (s : X.affineCover.intersections) {j : X.cover.ι} (hj : j ∈ s.val) :
    X.formalMeet c s ≤ (X.cover.piece j).formalOpen c :=
  iInf_le (fun i : s.val => (X.cover.piece i.val).formalOpen c) ⟨j, hj⟩

theorem formalMeet_antitone : Antitone (X.formalMeet c) := by
  intro s t h
  exact le_iInf fun j => X.formalMeet_le c t (h j.property)

/-- Increasing a support restricts the evaluation object on the formal site. -/
@[expose] def formalSupports : X.affineCover.intersections ⥤ (FormalOpens (Space X))ᵒᵖ where
  obj s := op ⟨X.formalMeet c s⟩
  map h := (homOfLE (X.formalMeet_antitone c (leOfHom h))).op

/-- Singleton supports already cover. A label is chosen only at an actual point. -/
theorem formalSupports_coversTop :
    (Site X).CoversTop fun s => ((X.formalSupports c).obj s).unop := by
  intro W z hz
  have hzTop : z ∈ ⨆ i, (X.cover.piece i).formalOpen c := by
    rw [X.cover.formalOpen_cover c]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hzTop
  let s : X.affineCover.intersections := ⟨{i}, Set.singleton_nonempty _⟩
  have hs : (X.cover.piece i).formalOpen c ≤ X.formalMeet c s := by
    refine le_iInf fun j => ?_
    exact le_of_eq (congrArg (fun k => (X.cover.piece k).formalOpen c)
      (Set.mem_singleton_iff.mp j.property).symm)
  refine ⟨⟨W.down ⊓ X.formalMeet c s⟩, homOfLE inf_le_left, ?_, hz, hs hi⟩
  exact ⟨s, ⟨homOfLE inf_le_right⟩⟩

/-- The union of two supports represents the intersection of their opens. -/
theorem formalSupports_directed (W : (FormalOpens (Space X))ᵒᵖ)
    (i j : X.affineCover.intersections)
    (a : (X.formalSupports c).obj i ⟶ W) (b : (X.formalSupports c).obj j ⟶ W) :
    ∃ (k : X.affineCover.intersections) (_ : i ⟶ k) (_ : j ⟶ k),
      Nonempty ((X.formalSupports c).obj k ⟶ W) := by
  let k : X.affineCover.intersections := ⟨i.val ∪ j.val, i.property.inl⟩
  have ha : W.unop.down ≤ X.formalMeet c i := leOfHom a.unop
  have hb : W.unop.down ≤ X.formalMeet c j := leOfHom b.unop
  have hk : W.unop.down ≤ X.formalMeet c k := by
    refine le_iInf fun x => ?_
    rcases x.property with h | h
    · exact ha.trans (X.formalMeet_le c i h)
    · exact hb.trans (X.formalMeet_le c j h)
  exact ⟨k, homOfLE (Set.subset_union_left : i ≤ k), homOfLE (Set.subset_union_right : j ≤ k),
    ⟨(homOfLE hk).op⟩⟩

/-- Exactness needed to derive restriction to the diagram of intersections. -/
theorem formalSupports_exactLan :
    PreservesFiniteLimits ((X.formalSupports c).lan :
      (X.affineCover.intersections ⥤ ModuleCat.{1} Coeff) ⥤
        ((FormalOpens (Space X))ᵒᵖ ⥤ ModuleCat.{1} Coeff)) :=
  coverLan_exact (X.formalSupports c) Coeff (X.formalSupports_directed c)

/-- Ordinary sheaf descent, including the empty cover and empty special fibre. -/
theorem formalSupports_limit (P : Sheaf (Site X) (ModuleCat.{1} Coeff))
    [HasLimit P.obj] [HasLimit (X.formalSupports c ⋙ P.obj)] :
    IsIso (limit.pre P.obj (X.formalSupports c)) :=
  coverLimit_isIso (Site X) (X.formalSupports c) P.obj P.property
    (X.formalSupports_coversTop c) (X.formalSupports_directed c)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Derived formal AΩ sections on the
intersection diagram of one marked atlas, with scalars returned to A_inf. -/
@[expose] def formalDiagram :
    DerivedCategory (X.affineCover.intersections ⥤ ModuleCat.{1} (Ainf c)) :=
  (coverDerivedSections (Site X) Coeff (X.formalSupports c) scalars).obj
    (AΩ_formal c (smoothModel c X.base))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Descent from global formal AΩ
sections to the derived limit over nonempty supports. -/
@[expose] def formalDescent :
    formalSections c (smoothModel c X.base) ≅
      (coverDerivedLimit X.affineCover.intersections (Ainf c)).obj (X.formalDiagram c) :=
  (coverDescent (Site X) Coeff (X.formalSupports c) scalars (X.formalSupports_exactLan c)
    (fun P => X.formalSupports_limit c P)).app (AΩ_formal c (smoothModel c X.base))

variable {X Y : Atlas}

local notation "φ" f:max => formalOpenMap (smoothModelMap c (Change.ring f))
  (smoothModelMap_over c (Change.ring f))

/-- The support map for an atlas arrow is finite image under the chosen labels. -/
theorem reindex_val (f : X ⟶ Y) (s : Y.affineCover.intersections) :
    ((affineRefinement f).reindex.obj s).val = f.pick '' s.val := rfl

/-- Pull the intersection back along the base change and then restrict to
the receiving intersection. Finiteness lets us test membership in the infimum. -/
theorem formalMeet_refinement (f : X ⟶ Y) (s : Y.affineCover.intersections) :
    Y.formalMeet c s ≤
      ((φ f).obj ⟨X.formalMeet c ((affineRefinement f).reindex.obj s)⟩).down := by
  intro z hz
  change specialMapOf (smoothModelMap c f.ring) (smoothModelMap_over c f.ring) z ∈
    X.formalMeet c ((affineRefinement f).reindex.obj s)
  rw [← SetLike.mem_coe, formalMeet, Opens.coe_iInf, Set.mem_iInter]
  rintro ⟨_, j, hj, rfl⟩
  exact leOfHom ((f.restricts j).formalMap c).unop (Y.formalMeet_le c s hj hz)

/-- The refinement transformation on the formal site, before taking sections. -/
@[expose] def formalRefinement (f : X ⟶ Y) :
    (affineRefinement f).reindex ⋙ X.formalSupports c ⋙ (φ f).op ⟶ Y.formalSupports c where
  app s := (homOfLE (formalMeet_refinement c f s)).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

section Tuples

/-- A labelled factor as an object of the tuple category on its own atlas. -/
@[expose] def factorTuple (T : Tuple.Factor) :
    (TupleSupport.labels T.index.1.cover.ι).Elementsᵒᵖ :=
  op ((TupleSupport.labels T.index.1.cover.ι).elementsMk (op T.index.2) T.label)

/-- The support of a factor records each label once. -/
@[expose] def factorSupport (T : Tuple.Factor) : T.index.1.affineCover.intersections :=
  (TupleSupport.support T.index.1.cover.ι).obj (factorTuple T)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Even with repetitions, evaluating
the formal diagram at the tuple support gives precisely the factor open. -/
theorem formalSupports_factor (T : Tuple.Factor) :
    (T.index.1.formalSupports c).obj (factorSupport T) = T.formalObj c := by
  have h : T.index.1.formalMeet c (factorSupport T) = T.formalOpen c := by
    rw [T.formalOpen_eq_iInf c, formalMeet, iInf_subtype]
    exact iInf_range (g := fun i => (T.index.1.cover.piece i).formalOpen c) (f := T.label)
  exact congrArg (fun U => op (⟨U⟩ : FormalOpens (Space T.index.1))) h

/-- The comparison on arbitrary tuple objects over a fixed atlas. -/
theorem formalSupports_support (X : Atlas) (t : (TupleSupport.labels X.cover.ι).Elementsᵒᵖ) :
    (X.formalSupports c).obj ((TupleSupport.support X.cover.ι).obj t) =
      Tuple.Factor.formalObj c ⟨(X, t.unop.obj.unop), t.unop.val⟩ :=
  formalSupports_factor c ⟨(X, t.unop.obj.unop), t.unop.val⟩

/-- Changing only the atlas sends the tuple support to the support of the
tuple obtained by applying the selected label map in every position. -/
theorem reindex_support (f : X ⟶ Y) (t : (TupleSupport.labels Y.cover.ι).Elementsᵒᵖ) :
    (affineRefinement f).reindex.obj ((TupleSupport.support Y.cover.ι).obj t) =
      (TupleSupport.support X.cover.ι).obj
        (op ((TupleSupport.labels X.cover.ι).elementsMk t.unop.obj (f.pick ∘ t.unop.val))) :=
  Subtype.ext (Set.range_comp f.pick t.unop.val).symm

variable {T U : Tuple.Factor}

/-- A simplex operator can omit labels, so the source support is contained
in the image of the target support under the atlas map. -/
@[expose] def factorSupportMap (g : T ⟶ U) :
    factorSupport T ⟶ (affineRefinement g.move.1).reindex.obj (factorSupport U) :=
  homOfLE (by
    rintro _ ⟨i, rfl⟩
    exact ⟨U.label (g.move.2.toOrderHom i), Set.mem_range_self _, congrFun g.selects i⟩)

/-- The support restriction followed by the refinement agrees with the
geometric map of labelled factors, also for changes of simplex. -/
theorem formalRefinement_factor (g : T ⟶ U) :
    (φ g.move.1).op.map ((T.index.1.formalSupports c).map (factorSupportMap g)) ≫
        (formalRefinement c g.move.1).app (factorSupport U) ≫
          eqToHom (formalSupports_factor c U) =
      (φ g.move.1).op.map (eqToHom (formalSupports_factor c T)) ≫ Tuple.Factor.formalMap c g :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

end Tuples

section Pullback

local notation "pre(" w ")" =>
  Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat (Ainf c) : Type 2)) w

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The transition in the derived
category of diagrams on the receiving atlas. Transpose the coefficient map
to the direct image, reindex derived sections, and restrict along the opens. -/
@[expose] def formalDiagramMap (f : X ⟶ Y) :
    (pre((affineRefinement f).reindex)).mapDerivedCategory.obj (X.formalDiagram c) ⟶
      Y.formalDiagram c :=
  (pre((affineRefinement f).reindex)).mapDerivedCategory.map
    ((coverDerivedSections (Site X) Coeff (X.formalSupports c) scalars).map
      ((formalPullAdjunction Coeff (smoothModelMap c f.ring)
        (smoothModelMap_over c f.ring)).homEquiv _ _
        (AΩ_formal_pullback c (smoothModel c Y.base) (smoothModel c X.base)
          (smoothModelMap c f.ring) (smoothModelMap_over c f.ring)))) ≫
    (coverPushMap (Site X) (Site Y) Coeff (φ f) (X.formalSupports c) (Y.formalSupports c)
      (affineRefinement f).reindex (formalRefinement c f) scalars).app
        (AΩ_formal c (smoothModel c Y.base))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Under descent the formal pullback
is reindexing of the derived limit followed by the limit of the transition
on the receiving atlas. -/
theorem formalDescent_pullback (f : X ⟶ Y) :
    formalSections_pullback c (smoothModel c Y.base) (smoothModel c X.base)
        (smoothModelMap c f.ring) (smoothModelMap_over c f.ring) ≫ (Y.formalDescent c).hom =
      (X.formalDescent c).hom ≫
        (coverDerivedLimitPull (Ainf c) (affineRefinement f).reindex).app (X.formalDiagram c) ≫
        (coverDerivedLimit Y.affineCover.intersections (Ainf c)).map (formalDiagramMap c f) := by
  have h : (formalPullSections Coeff (smoothModelMap c f.ring) (smoothModelMap_over c f.ring)).app
      (AΩ_formal c (smoothModel c X.base)) =
      PullbackFinal.sectionsMap (Site X) (Site Y) Coeff (φ f)
        ((formalPullAdjunction Coeff (smoothModelMap c f.ring) (smoothModelMap_over c f.ring)).unit.app
          (AΩ_formal c (smoothModel c X.base))) := by
    rw [formalPullSections_eq, formalPullAdjunction_eq]
    exact ProperPullback.pullSections_eq_sectionsMap_unit _ _ _ _
      (ProperPullback.derivedPullEq_of_flat _ _ _ _)
      (ProperPullback.siteAdjunctionUnit_of_flat _ _ _ _)
      (ProperPullback.pullSectionsUnit_of_flat _ _ _ _)
      (ProperPullback.sectionsPushUnit_of_flat _ _ _ _) _
  rw [PullbackFinal.formalSections_pullback_eq c _ _ _ _ h]
  exact coverDescent_sectionsMap (Site X) (Site Y) Coeff (φ f)
    (X.formalSupports c) (Y.formalSupports c) (affineRefinement f).reindex
    (formalRefinement c f) scalars (X.formalSupports_exactLan c)
    (fun P => X.formalSupports_limit c P) (Y.formalSupports_exactLan c)
    (fun P => Y.formalSupports_limit c P) _

end Pullback

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
