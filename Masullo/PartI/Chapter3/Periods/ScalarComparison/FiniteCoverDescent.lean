module

public import Masullo.PartI.Chapter3.Periods.ScalarComparison.SiteOverD
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonGlobal
import Masullo.PartI.Chapter3.Periods.ScalarComparison.FiniteCoverDescent_Imports

/-!
# Finite affine descent for the completed site

Paper: Complete Theorem I.3.5.3.2, pp. 103–104, TeX 8014–8026.
The index runs over nonempty subsets of the finite set of charts. Increasing
the subset shrinks the open, so that sections are covariant in this index.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation
  Masullo.Complete.CrystallineSite PairedSite TaylorGlobal

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "Q" => DerivedCategory.Q
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
variable {N : ℕ+}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A finite affine open cover.
The index may be empty. Smoothness and the base are supplied separately. -/
structure FiniteAffines (Y : Scheme.{0}) where
  separated : Y.IsSeparated
  ι : Type
  [finite : Finite ι]
  opens : ι → Y.Opens
  affine : ∀ i, IsAffineOpen (opens i)
  covers : ∀ y : Y, ∃ i, y ∈ opens i

attribute [instance] FiniteAffines.finite

namespace FiniteAffines
section Geometry
variable {X Y Z : Scheme.{0}} (U : FiniteAffines Y)

/-- The empty family covers an empty scheme. -/
@[expose] def empty (Y : Scheme.{0}) [IsEmpty Y] (h : Y.IsSeparated) : FiniteAffines Y :=
  ⟨h, Empty, Empty.elim, fun i => i.elim, fun y => isEmptyElim y⟩

/-- Nonempty finite subsets, ordered by inclusion. -/
@[expose] def intersections : Type := {s : Set U.ι // s.Nonempty}

instance partialOrderIntersections : PartialOrder U.intersections :=
  inferInstanceAs (PartialOrder {s : Set U.ι // s.Nonempty})

instance finiteIntersections : Finite U.intersections :=
  inferInstanceAs (Finite {s : Set U.ι // s.Nonempty})

/-- Intersection with labels in the given subset. -/
@[expose] def meet (s : U.intersections) : Y.Opens := ⨅ i : s.val, U.opens i

theorem meet_le (s : U.intersections) {i : U.ι} (hi : i ∈ s.val) : U.meet s ≤ U.opens i :=
  iInf_le (fun j : s.val => U.opens j) ⟨i, hi⟩

theorem le_meet {W : Y.Opens} {s : U.intersections} (h : ∀ i ∈ s.val, W ≤ U.opens i) :
    W ≤ U.meet s :=
  le_iInf fun i => h i i.property

theorem antitone_meet : Antitone U.meet :=
  fun _ t h => U.le_meet fun _ hi => U.meet_le t (h hi)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Separatedness gives affineness,
including when the intersection of the indicated opens is empty. -/
theorem affine_meet (s : U.intersections) : IsAffineOpen (U.meet s) := by
  have := U.separated
  have : Nonempty s.val := s.property.to_subtype
  exact IsAffineOpen.iInf fun i => U.affine i

include U in
theorem compact : IsCompact (Set.univ : Set Y) := by
  have e : (Set.univ : Set Y) = ⋃ i, (U.opens i : Set Y) :=
    Set.eq_univ_of_forall (fun y => Set.mem_iUnion.mpr (U.covers y)) |>.symm
  rw [e]
  exact isCompact_iUnion fun i => (U.affine i).isCompact

private theorem subordinate (h : Y.IsSeparated) (hc : IsCompact (Set.univ : Set Y))
    (P : Y.Opens → Prop)
    (hp : ∀ y : Y, ∃ W : Y.Opens, IsAffineOpen W ∧ y ∈ W ∧ P W) :
    ∃ V : FiniteAffines Y, ∀ i, P (V.opens i) := by
  choose W ha hy hP using hp
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun y => (W y : Set Y)) (fun y => (W y).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hy y⟩)
  refine ⟨⟨h, ↥t, fun i => W i, fun i => ha i, ?_⟩, fun i => hP i⟩
  intro y
  obtain ⟨z, hz, hzy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  exact ⟨⟨z, hz⟩, hzy⟩

/-- A separated quasi-compact scheme over the affine base admits a finite cover. -/
theorem exists_cover (g : Y ⟶ Base(N)) [IsSeparated g] [CompactSpace Y] :
    Nonempty (FiniteAffines Y) := by
  have h : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from g]
    infer_instance
  suffices ∃ V : FiniteAffines Y, ∀ _ : V.ι, True from ⟨this.choose⟩
  apply subordinate h isCompact_univ (fun _ => True)
  · intro y
    obtain ⟨_, ⟨W, hW, rfl⟩, hy, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨W, hW, hy, trivial⟩

/-- A morphism of covers over a scheme map, specified on the individual opens. -/
structure Refinement {X Y : Scheme.{0}} (V : FiniteAffines X) (U : FiniteAffines Y)
    (f : X ⟶ Y) where
  idx : V.ι → U.ι
  le : ∀ i, V.opens i ≤ f ⁻¹ᵁ U.opens (idx i)

variable {U} {V : FiniteAffines X} {W : FiniteAffines Z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The identity refinement. -/
@[expose] def refl (U : FiniteAffines Y) : Refinement U U (𝟙 Y) :=
  ⟨id, fun _ => le_rfl⟩

/-- Composition of refinements. -/
@[expose] def Refinement.comp (r : Refinement V U f) (s : Refinement U W g) :
    Refinement V W (f ≫ g) :=
  ⟨s.idx ∘ r.idx, fun i => (r.le i).trans (f.preimage_mono (s.le _))⟩

/-- Direct image of labels allows repetitions under a refinement. -/
@[expose] def Refinement.reindex (r : Refinement V U f) : V.intersections ⥤ U.intersections where
  obj s := ⟨r.idx '' s.val, s.property.image r.idx⟩
  map a := homOfLE (Set.image_mono (leOfHom a))

theorem Refinement.meet_le (r : Refinement V U f) (s : V.intersections) :
    V.meet s ≤ f ⁻¹ᵁ U.meet (r.reindex.obj s) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage, ← SetLike.mem_coe, meet, TopologicalSpace.Opens.coe_iInf,
    Set.mem_iInter]
  rintro ⟨_, i, hi, rfl⟩
  exact r.le i (V.meet_le s hi hx)

/-- A finite cover of the source refining both the given cover and the inverse
images of the target cover. The argument also works for an empty source. -/
theorem common (V : FiniteAffines X) (U : FiniteAffines Y) (f : X ⟶ Y) :
    ∃ T : FiniteAffines X, Nonempty (Refinement T V (𝟙 X)) ∧ Nonempty (Refinement T U f) := by
  let P (W : X.Opens) := (∃ i, W ≤ V.opens i) ∧ ∃ j, W ≤ f ⁻¹ᵁ U.opens j
  have hp (x : X) : ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ P W := by
    obtain ⟨i, hi⟩ := V.covers x
    obtain ⟨j, hj⟩ := U.covers (f x)
    let O := V.opens i ⊓ f ⁻¹ᵁ U.opens j
    obtain ⟨_, ⟨W, hW, rfl⟩, hx, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (O : Set X) from ⟨hi, hj⟩) O.isOpen
    exact ⟨W, hW, hx, ⟨i, fun _ hy => (hle hy).1⟩, j, fun _ hy => (hle hy).2⟩
  obtain ⟨T, hT⟩ := subordinate V.separated V.compact P hp
  choose i hi using fun k => (hT k).1
  choose j hj using fun k => (hT k).2
  exact ⟨T, ⟨⟨i, hi⟩⟩, ⟨⟨j, hj⟩⟩⟩

end Geometry

section Intersections
variable {X Y : SmSch} (U : FiniteAffines Y.obj)

/-- The intersection diagram in the affine Zariski basis. -/
@[expose] def basis (Y : SmSch) (U : FiniteAffines Y.obj) :
    U.intersections ⥤ (AffOpens Y)ᵒᵖ where
  obj s := op ⟨U.meet s, U.affine_meet s⟩
  map a := (homOfLE (U.antitone_meet (leOfHom a) :
    (⟨_, U.affine_meet _⟩ : AffOpens Y) ≤ ⟨_, U.affine_meet _⟩)).op

/-- The same diagram in the affine étale site. -/
@[expose] def charts (Y : SmSch) (U : FiniteAffines Y.obj) :
    U.intersections ⥤ Y.obj.AffineEtaleᵒᵖ :=
  basis Y U ⋙ (openChart Y).op

/-- Smooth coordinate rings of the intersections. -/
@[expose] def rings (Y : SmSch) (U : FiniteAffines Y.obj) :
    U.intersections ⥤ SmoothZ :=
  charts Y U ⋙ Descent.chartRings Y

/-- Substitution on coordinate rings, simultaneously on all the intersections. -/
@[expose] def Refinement.ringMap {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (f : X ⟶ Y) (r : Refinement V U f.hom) : r.reindex ⋙ rings Y U ⟶ rings X V where
  app s := ObjectProperty.homMk (f.hom.appLE _ _ (r.meet_le s))
  naturality s t a := by
    apply ObjectProperty.hom_ext
    exact (f.hom.map_appLE (r.meet_le t)
      (homOfLE (U.antitone_meet (leOfHom (r.reindex.map a)))).op).trans
      (f.hom.appLE_map (r.meet_le s) (homOfLE (V.antitone_meet (leOfHom a))).op).symm

theorem Refinement.square {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (f : X ⟶ Y) (r : Refinement V U f.hom) (s : V.intersections) :
    Spec.map ((r.ringMap f).app s).hom ≫ ((charts Y U).obj (r.reindex.obj s)).unop.hom =
      ((charts X V).obj s).unop.hom ≫ f.hom :=
  IsAffineOpen.SpecMap_appLE_fromSpec f.hom (U.affine_meet _) (V.affine_meet _) (r.meet_le s)

private theorem coversBasis :
    (zariski Y).CoversTop (fun i => ((basis Y U).obj i).unop) := by
  intro W x hx
  obtain ⟨i, hi⟩ := U.covers x
  let s : U.intersections := ⟨{i}, Set.singleton_nonempty _⟩
  have hs : U.opens i ≤ U.meet s :=
    U.le_meet fun j hj => le_of_eq (congrArg U.opens (Set.mem_singleton_iff.mp hj).symm)
  obtain ⟨V, hV, hxV, hle⟩ := affine_isOpenBasis Y x (W.val ⊓ U.opens i) ⟨hx, hi⟩
  exact ⟨⟨V, hV⟩, homOfLE (hle.trans inf_le_left : (⟨V, hV⟩ : AffOpens Y) ≤ W),
    ⟨s, ⟨homOfLE ((hle.trans inf_le_right).trans hs :
      (⟨V, hV⟩ : AffOpens Y) ≤ ((basis Y U).obj s).unop)⟩⟩, hxV⟩

-- The category of indices above W is closed under union. In particular it
-- is filtered when inhabited, but it may be empty.
private theorem directedBasis (W : (AffOpens Y)ᵒᵖ) (i j : U.intersections)
    (a : (basis Y U).obj i ⟶ W) (b : (basis Y U).obj j ⟶ W) :
    ∃ (k : U.intersections) (_ : i ⟶ k) (_ : j ⟶ k), Nonempty ((basis Y U).obj k ⟶ W) := by
  let k : U.intersections := ⟨i.val ∪ j.val, i.property.inl⟩
  have h : W.unop.val ≤ U.meet k := by
    refine U.le_meet ?_
    rintro x (hx | hx)
    · exact (show W.unop.val ≤ U.meet i from leOfHom a.unop).trans (U.meet_le i hx)
    · exact (show W.unop.val ≤ U.meet j from leOfHom b.unop).trans (U.meet_le j hx)
  exact ⟨k, homOfLE (Set.subset_union_left : i ≤ k),
    homOfLE (Set.subset_union_right : j ≤ k), ⟨(homOfLE
      (show W.unop ≤ ((basis Y U).obj k).unop from h)).op⟩⟩

/-- Ordinary descent, without a choice of ordering of the cover. -/
theorem limit_basis {A : Type*} [Category* A] (P : (AffOpens Y)ᵒᵖ ⥤ A)
    (hp : Presheaf.IsSheaf (zariski Y) P) [HasLimit P] [HasLimit (basis Y U ⋙ P)] :
    IsIso (limit.pre P (basis Y U)) := by
  let u := basis Y U
  have hc := coversBasis U
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro a b h
    refine hc.ext ⟨P, hp⟩ (limit.isLimit P) fun i => ?_
    have he := congrArg (· ≫ limit.π (u ⋙ P) i) h
    dsimp only at he
    rw [Category.assoc, Category.assoc, limit.pre_π] at he
    exact he
  intro t
  let F := P ⋙ coyoneda.obj (op T)
  let x : Presheaf.FamilyOfElementsOnObjects F (fun i => (u.obj i).unop) :=
    fun i => t ≫ limit.π (u ⋙ P) i
  have hn {i k : U.intersections} (p : i ⟶ k) : x i ≫ P.map (u.map p) = x k :=
    (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (limit.w (u ⋙ P) p))
  have hx : x.IsCompatible := by
    intro W i j a b
    obtain ⟨k, p, q, ⟨z⟩⟩ := directedBasis U (op W) i j a.op b.op
    change x i ≫ P.map a.op = x j ≫ P.map b.op
    rw [show a.op = u.map p ≫ z from Subsingleton.elim _ _,
      show b.op = u.map q ≫ z from Subsingleton.elim _ _,
      P.map_comp, P.map_comp, ← Category.assoc, ← Category.assoc, hn, hn]
  obtain ⟨s, hs, -⟩ := hx.existsUnique_section hc ((isSheaf_iff_isSheaf_of_type _ _).mpr (hp T))
  let c : Cone P := ⟨T, ⟨s.val, fun {i j} a => (Category.id_comp _).trans (s.property a).symm⟩⟩
  refine ⟨limit.lift P c, limit.hom_ext fun i => ?_⟩
  rw [Category.assoc, limit.pre_π, limit.lift_π]
  exact hs i

private theorem exactLan :
    PreservesFiniteLimits ((basis Y U).lan :
      (U.intersections ⥤ ModH) ⥤ ((AffOpens Y)ᵒᵖ ⥤ ModH)) := by
  let u := basis Y U
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro W
  have : HasExactColimitsOfShape (CostructuredArrow u W) ModH := by
    apply Stacks.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer
    · intro _ i j a b
      obtain ⟨k, p, q, ⟨z⟩⟩ := directedBasis U W i.left j.left i.hom j.hom
      exact ⟨CostructuredArrow.mk z, CostructuredArrow.homMk p (Subsingleton.elim _ _),
        CostructuredArrow.homMk q (Subsingleton.elim _ _),
        CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    · exact fun _ j _ _ => ⟨j, 𝟙 _, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim ModH u W).symm

/-- Restriction to the intersection diagram takes injective sheaves to
injective diagrams. This includes the case of an empty index category. -/
theorem injective_basis (E : Sheaf (zariski Y) ModH) (hE : Injective E) :
    Injective (basis Y U ⋙ E.obj) := by
  have := exactLan U
  exact ((basis Y U).lanAdjunction ModH).map_injective _
    ((sheafificationAdjunction (zariski Y) ModH).map_injective E hE)

end Intersections
end FiniteAffines

namespace CoverDiagram
section

variable {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "Qp" => DerivedCategory.Plus.Q
local notation "ιp" => DerivedCategory.Plus.ι
local notation "Lim(" J ")" => (lim : (J ⥤ ModH) ⥤ ModH)
local notation "RL(" J ")" => Functor.rightDerivedFunctorPlus Lim(J)
local notation "pre(" u ")" => Functor.obj (Functor.whiskeringLeft _ _ ModH) u

/-- A restriction of index categories acts on ordinary cones. -/
@[expose] def restrict (u : I ⥤ J) : Lim(J) ⟶ pre(u) ⋙ Lim(I) where
  app F := limit.pre F u
  naturality F G a := by
    apply limit.hom_ext
    intro i
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limit.pre_π G u i)).trans
      ((limMap_π a _).trans ((limit.pre_π_assoc F u i _).symm.trans
        ((congrArg (_ ≫ ·) (limMap_π (Functor.whiskerLeft u a) i).symm).trans
          (Category.assoc _ _ _).symm))))

/-- Bounded-below homotopy limit, using the derived category of diagrams. -/
@[expose] def homotopyLimit (K : DerivedCategory.Plus (J ⥤ ModH)) :
    DerivedCategory ModH :=
  (ιp).obj ((RL(J)).obj K)

/-- A strict map on a reindexed diagram gives a map of homotopy limits. -/
@[expose] def pull (u : I ⥤ J) {K : CochainComplex.Plus (J ⥤ ModH)}
    {L : CochainComplex.Plus (I ⥤ ModH)} (a : (pre(u)).mapCochainComplexPlus.obj K ⟶ L) :
    homotopyLimit ((Qp).obj K) ⟶ homotopyLimit ((Qp).obj L) :=
  (ιp).map ((PairedSite.derivedRestriction (restrict u)).app ((Qp).obj K) ≫
    (RL(I)).map ((exactDerivedFac (pre(u))).hom.app K ≫ (Qp).map a))

/-- The strict map out of the reindexed resolution, as a cochain map. -/
@[expose] def diagramMap (u : I ⥤ J) {G : J ⥤ Cx} {F : I ⥤ Cx}
    (hG : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((G.obj i).X n))
    (hF : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((F.obj i).X n)) (a : u ⋙ G ⟶ F) :
    (pre(u)).mapCochainComplexPlus.obj (diagramPlus G hG) ⟶ diagramPlus F hF :=
  ObjectProperty.homMk (toDiagramComplex (K := diagramComplex (u ⋙ G)) a)

private theorem pull_unit (u : I ⥤ J) {K : CochainComplex.Plus (J ⥤ ModH)}
    {T : CochainComplex.Plus (I ⥤ ModH)} (a : (pre(u)).mapCochainComplexPlus.obj K ⟶ T) :
    (ιp).map ((Lim(J)).rightDerivedFunctorPlusUnit.app K) ≫ pull u a =
      (ιp).map ((Qp).map ((restrict u).mapCochainComplexPlus.app K ≫
        (Lim(I)).mapCochainComplexPlus.map a) ≫ (Lim(I)).rightDerivedFunctorPlusUnit.app T) := by
  have h := (Lim(I)).rightDerivedFunctorPlusUnit.naturality a
  dsimp only [Functor.comp_map] at h
  unfold pull
  erw [← (ιp).map_comp, ← Category.assoc, PairedSite.derivedRestriction_unit, Category.assoc,
    Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc,
    ← h, ← Category.assoc, ← Functor.map_comp]

private theorem pull_lim (u : I ⥤ J) {G : J ⥤ Cx} {F : I ⥤ Cx}
    (hG : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((G.obj i).X n))
    (hF : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((F.obj i).X n)) (a : u ⋙ G ⟶ F) :
    limitToLim G ≫ ((restrict u).mapCochainComplexPlus.app (diagramPlus G hG) ≫
        (Lim(I)).mapCochainComplexPlus.map (diagramMap u hG hF a)).hom =
      (limit.pre G u ≫ limMap a) ≫ limitToLim F := by
  ext1 n
  apply limit.hom_ext
  intro i
  let E := HomologicalComplex.eval ModH (.up ℤ) n
  change (limit.post G E ≫ limit.pre (G ⋙ E) u ≫ limMap (Functor.whiskerRight a E)) ≫
    limit.π (F ⋙ E) i = (E.map (limit.pre G u ≫ limMap a) ≫ limit.post F E) ≫ limit.π _ i
  erw [Category.assoc, Category.assoc, limMap_π, limit.pre_π_assoc,
    limit.post_π_assoc, Category.assoc, limit.post_π,
    ← E.map_comp _ (limit.π F i), Category.assoc, limMap_π, limit.pre_π_assoc, E.map_comp]
  rfl

/-- The augmentation is natural as a map of derived diagrams, including
changes of indexing category. No acyclicity is needed for this equation. -/
theorem naturality (u : I ⥤ J) {G : J ⥤ Cx} {F : I ⥤ Cx}
    (hG : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((G.obj i).X n))
    (hF : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((F.obj i).X n)) (a : u ⋙ G ⟶ F) :
    limitToDerivedLimit G hG ≫ pull u (diagramMap u hG hF a) =
      (Q).map (limit.pre G u ≫ limMap a) ≫ limitToDerivedLimit F hF := by
  unfold limitToDerivedLimit
  erw [Category.assoc, pull_unit, (ιp).map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (((Q).map_comp _ _).symm.trans
    ((congrArg (Q).map (pull_lim u hG hF a)).trans ((Q).map_comp _ _)))

end
end CoverDiagram

namespace FiniteAffines

section Descent
variable {Y : SmSch} {F : (AffOpens Y)ᵒᵖ ⥤ Cx}
  (M : HyperModel (zariski Y) F) (U : FiniteAffines Y.obj)

/-- A single uniform bound, inherited from the sheaf complex. -/
theorem bounded :
    ∃ m : ℤ, ∀ n < m, ∀ i, IsZero (((basis Y U ⋙ M.val).obj i).X n) :=
  M.bounded.imp fun _ h n hn i => h n hn ((basis Y U).obj i)

/-- A single resolution for the entire intersection diagram of a sheaf complex. -/
@[expose] def resolution : CochainComplex.Plus (U.intersections ⥤ ModH) :=
  diagramPlus (basis Y U ⋙ M.val) (bounded M U)

theorem injective_resolution (n : ℤ) : Injective ((resolution M U).obj.X n) :=
  injective_basis U _ (M.injective n)

theorem pre_isIso : IsIso (limit.pre M.val (basis Y U)) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  let E := HomologicalComplex.eval ModH (.up ℤ) n
  have h : IsIso (E.map (limit.pre M.val (basis Y U)) ≫ limit.post (basis Y U ⋙ M.val) E) :=
    (congrArg IsIso (limit.pre_post (basis Y U) M.val E)).mpr
      (IsIso.comp_isIso' (by infer_instance) (limit_basis U _ (M.isSheaf n)))
  exact IsIso.of_isIso_comp_right (E.map (limit.pre M.val (basis Y U))) (limit.post (basis Y U ⋙ M.val) E)

/-- Restriction followed by the unit of the right derived limit. -/
@[expose] def augmentation : M.sections ⟶
    CoverDiagram.homotopyLimit (DerivedCategory.Plus.Q.obj (resolution M U)) :=
  (Q).map (limit.pre M.val (basis Y U)) ≫ limitToDerivedLimit _ (bounded M U)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Descent for any bounded below
injective model on the affine basis, via the full intersection diagram. -/
theorem augmentation_isIso : IsIso (augmentation M U) := by
  have hp := pre_isIso M U
  have hl := limitToLim_isIso (basis Y U ⋙ M.val)
  have hu := limit_unit_isIso (lim : (U.intersections ⥤ ModH) ⥤ _)
    (resolution M U) (injective_resolution M U)
  exact IsIso.comp_isIso' ((Q).map_isIso (limit.pre M.val (basis Y U)))
    (IsIso.comp_isIso' ((Q).map_isIso (limitToLim (basis Y U ⋙ M.val)))
      (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.ι _ hu))

end Descent
end FiniteAffines

namespace CoverDiagram

section Pairs
variable {X Y : SmSch} (M : HabiroModel) (f : X ⟶ Y)
local notation "R(" X ")" => Descent.chartRings X
local notation "Tay" => (taylorCompletionComplex : Cx ⥤ Cx)

-- Transport the natural transformation on the small pair category to the
-- original charts. The compatibility is checked before localization.
private theorem pull_pair (p q : ChartPairs f)
    (a : (pairTarget f).obj p ⟶ (pairTarget f).obj q)
    (b : (pairSource f).obj p ⟶ (pairSource f).obj q)
    (h : (R(Y)).map a ≫ (pairRingMap f).app q = (pairRingMap f).app p ≫ (R(X)).map b) :
    (M.model Y).val.map a ≫ (M.pull f).app q =
      (M.pull f).app p ≫ (M.model X).val.map b := by
  let e := (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).inverse
  let d := (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse
  let i : p.left ⟶ q.left := e.preimage a
  let j : p.right ⟶ q.right := d.preimage b
  have hi : (chartScheme Y).map i = a := e.map_preimage a
  have hj : (chartScheme X).map j = b := d.map_preimage b
  rw [← hi, ← hj] at h ⊢
  have w : (chartsAlong (𝟙 Y)).map i ≫ q.hom = p.hom ≫ (chartsAlong f).map j := by
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    exact h
  exact (M.pull f).naturality (show p ⟶ q from ⟨i, j, w⟩)

variable {I : Type} [SmallCategory I] (T : I ⥤ Y.obj.AffineEtaleᵒᵖ)
  (S : I ⥤ X.obj.AffineEtaleᵒᵖ) (u : T ⋙ R(Y) ⟶ S ⋙ R(X))

private theorem lift_pairs
    (hu : ∀ i, Spec.map (u.app i).hom ≫ (T.obj i).unop.hom = (S.obj i).unop.hom ≫ f.hom) :
    ∃ v : T ⋙ (M.model Y).val ⟶ S ⋙ (M.model X).val,
      (∀ i, M.pullbackComplex f ≫ limit.π (M.model X).val (S.obj i) =
        limit.π (M.model Y).val (T.obj i) ≫ v.app i) ∧
      (∀ i, (M.model Y).unit.app (T.obj i) ≫ v.app i =
        habiroCohomologyComplex.map (u.app i) ≫ (M.model X).unit.app (S.obj i)) := by
  choose p a b h using fun i => exists_chartPair f (S.obj i).unop (T.obj i).unop (u.app i) (hu i)
  let v i := (M.model Y).val.map (a i).inv ≫ (M.pull f).app (p i) ≫
    (M.model X).val.map (b i).hom
  have nat {i j : I} (g : i ⟶ j) :
      (M.model Y).val.map (T.map g) ≫ v j = v i ≫ (M.model X).val.map (S.map g) := by
    let k := (a i).hom ≫ T.map g ≫ (a j).inv
    let l := (b i).hom ≫ S.map g ≫ (b j).inv
    have e : (R(Y)).map k ≫ (pairRingMap f).app (p j) =
        (pairRingMap f).app (p i) ≫ (R(X)).map l := by
      have hn := u.naturality g
      dsimp only [Functor.comp_map] at hn
      apply (cancel_mono ((R(X)).map (b j).hom)).mp
      dsimp only [k, l]
      simp only [Functor.map_comp, Category.assoc, h j, Iso.inv_hom_id_map_assoc,
        Iso.inv_hom_id_map, Category.comp_id, hn]
      rw [← Category.assoc _ ((R(X)).map (b i).hom), h, Category.assoc]
    have hv := pull_pair M f (p i) (p j) k l e
    dsimp only [v, k, l] at hv ⊢
    simp only [Functor.map_comp, Category.assoc] at hv ⊢
    apply (cancel_epi ((M.model Y).val.map (a i).hom)).mp
    have hh := congrArg (· ≫ (M.model X).val.map (b j).hom) hv
    simp only [Category.assoc, Iso.inv_hom_id_map, Category.comp_id] at hh
    rw [Iso.hom_inv_id_map_assoc]
    exact hh
  refine ⟨⟨v, fun _ _ g => nat g⟩, fun i => ?_, fun i => ?_⟩
  · have w := M.pullbackComplex_π f (p i)
    exact (congrArg (M.pullbackComplex f ≫ ·) (limit.w (M.model X).val (b i).hom).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans
        ((Category.assoc _ _ _).trans (limit.w_assoc (M.model Y).val (a i).inv _).symm)))
  · have hi := (M.model Y).unit.naturality (a i).inv
    have hj := (M.model X).unit.naturality (b i).hom
    have he : (R(Y)).map (a i).inv ≫ (pairRingMap f).app (p i) ≫
        (R(X)).map (b i).hom = u.app i := by
      rw [h, Iso.inv_hom_id_map_assoc]
    change _ ≫ v i = _
    dsimp only [v]
    rw [← Category.assoc, ← hi, Category.assoc, ← Category.assoc _ ((M.pull f).app _),
      M.unit_pull_app]
    erw [Category.assoc, ← hj]
    have he' := congrArg habiroCohomologyComplex.map he
    erw [Functor.map_comp, Functor.map_comp] at he'
    have hh := congrArg (· ≫ (M.model X).unit.app (S.obj i)) he'
    erw [Category.assoc, Category.assoc] at hh
    exact hh


/-- The pullback of global sections of the completed model at chain level. -/
@[expose] def sectionsMap : limit (etaleOmega M Y).val ⟶ limit (etaleOmega M X).val :=
  @inv _ _ _ _ (limit.post (M.model Y).val Tay) (completion_post (M.model Y).val) ≫
    (Tay).map (M.pullbackComplex f) ≫ limit.post (M.model X).val Tay

/-- Simultaneous substitution on a diagram of chart pairs. Both the unit
and the projections commute as maps of complexes. -/
theorem substitution
    (hu : ∀ i, Spec.map (u.app i).hom ≫ (T.obj i).unop.hom = (S.obj i).unop.hom ≫ f.hom) :
    ∃ v : T ⋙ (etaleOmega M Y).val ⟶ S ⋙ (etaleOmega M X).val,
      (∀ i, sectionsMap M f ≫ limit.π (etaleOmega M X).val (S.obj i) =
        limit.π (etaleOmega M Y).val (T.obj i) ≫ v.app i) ∧
      (∀ i, (etaleOmega M Y).unit.app (T.obj i) ≫ v.app i =
        (Tay).map (habiroCohomologyComplex.map (u.app i)) ≫ (etaleOmega M X).unit.app (S.obj i)) := by
  obtain ⟨v, hv, hw⟩ := lift_pairs M f T S u hu
  refine ⟨Functor.whiskerRight v Tay, fun i => ?_, fun i => ?_⟩
  · have : IsIso (limit.post (M.model Y).val Tay) := completion_post (M.model Y).val
    apply (cancel_epi (limit.post (M.model Y).val Tay)).mp
    unfold sectionsMap
    erw [← Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, limit.post_π,
      ← Category.assoc, limit.post_π, ← Functor.map_comp, ← Functor.map_comp, hv]
  · exact ((Tay).map_comp _ _).symm.trans
      ((congrArg (Tay).map (hw i)).trans ((Tay).map_comp _ _))

end Pairs
end CoverDiagram

section HabiroDescent

open CoverDiagram FiniteAffines
variable (C : NaturalComparison) (M : HabiroModel) {X Y : SmSch} (f : X ⟶ Y)
  {U : FiniteAffines Y.obj} {V : FiniteAffines X.obj}

/-- The intersection complex on the same resolution as the global sections. -/
@[expose] def resolved (M : HabiroModel) (Y : SmSch) (U : FiniteAffines Y.obj) :
    U.intersections ⥤ Cx :=
  charts Y U ⋙ (etaleOmega M Y).val

/-- The coherent diagram before extending scalars. -/
@[expose] def coverHabiro (M : HabiroModel) (Y : SmSch) (U : FiniteAffines Y.obj) :
    DerivedCategory.Plus (U.intersections ⥤ ModH) :=
  DerivedCategory.Plus.Q.obj (resolution (zariskiOmega M Y) U)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Over the Habiro ring, restrict
the simultaneous model to the finite cover after the completed site comparison. -/
@[expose] def habiroDescent (C : NaturalComparison) (M : HabiroModel) (Y : SmSch)
    (U : FiniteAffines Y.obj) :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology Y) ≅ homotopyLimit (coverHabiro M Y U) :=
  @asIso _ _ _ _ _ (zariskiComparison C M Y).1 ≪≫
    @asIso _ _ _ _ _ (augmentation_isIso (zariskiOmega M Y) U)

variable (r : Refinement V U f.hom)

private theorem exists_pull :
    ∃ v : r.reindex ⋙ resolved M Y U ⟶ resolved M X V,
      (∀ i, sectionsMap M f ≫ limit.π (etaleOmega M X).val ((charts X V).obj i) =
        limit.π (etaleOmega M Y).val ((charts Y U).obj (r.reindex.obj i)) ≫ v.app i) ∧
      (∀ i, (etaleOmega M Y).unit.app ((charts Y U).obj (r.reindex.obj i)) ≫ v.app i =
        taylorCompletionComplex.map (habiroCohomologyComplex.map ((r.ringMap f).app i)) ≫
        (etaleOmega M X).unit.app ((charts X V).obj i)) :=
  substitution M f (r.reindex ⋙ charts Y U) (charts X V) (r.ringMap f) (r.square f)

/-- Strict map of intersection diagrams induced by the paired-site model. -/
def resolvedPull : r.reindex ⋙ resolved M Y U ⟶ resolved M X V :=
  (exists_pull M f r).choose

/-- The square under the strict affine rule, before passing to the derived category. -/
theorem resolvedPull_unit (i : V.intersections) :
    (etaleOmega M Y).unit.app ((charts Y U).obj (r.reindex.obj i)) ≫
        (resolvedPull M f r).app i =
      taylorCompletionComplex.map (habiroCohomologyComplex.map ((r.ringMap f).app i)) ≫
        (etaleOmega M X).unit.app ((charts X V).obj i) :=
  (exists_pull M f r).choose_spec.2 i

/-- The square on global sections at chain level. -/
theorem resolvedPull_sections :
    sectionsMap M f ≫ limit.pre (etaleOmega M X).val (charts X V) =
    limit.pre (etaleOmega M Y).val (charts Y U) ≫
      limit.pre (resolved M Y U) r.reindex ≫ limMap (resolvedPull M f r) := by
  refine limit.hom_ext fun i => ?_
  erw [Category.assoc, limit.pre_π, Category.assoc (limit.pre _ (charts Y U)),
    Category.assoc (limit.pre _ r.reindex), limMap_π, limit.pre_π_assoc, limit.pre_π_assoc]
  exact (exists_pull M f r).choose_spec.1 i

/-- The pullback of homotopy limits induced by the strict map after reindexing. -/
@[expose] def coverHabiroPull :
    homotopyLimit (coverHabiro M Y U) ⟶ homotopyLimit (coverHabiro M X V) :=
  pull r.reindex (diagramMap r.reindex (bounded (zariskiOmega M Y) U)
    (bounded (zariskiOmega M X) V) (resolvedPull M f r))

private theorem descent_fac (Y : SmSch) (U : FiniteAffines Y.obj) :
    (habiroDescent C M Y U).hom =
      siteToOmega C M Y ≫ (Q).map (limit.pre (etaleOmega M Y).val (charts Y U)) ≫
        limitToDerivedLimit (resolved M Y U) (bounded (zariskiOmega M Y) U) := by
  change (siteToOmega C M Y ≫ (Q).map (limit.pre (etaleOmega M Y).val (openChart Y).op)) ≫
    (Q).map (limit.pre (zariskiOmega M Y).val (basis Y U)) ≫ _ = _
  erw [Category.assoc, ← Category.assoc ((Q).map _), ← (Q).map_comp, limit.pre_pre]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Agreement with the actual
completed pullback, for every morphism of covers. -/
theorem habiroDescent_natural :
    DerivedCategory.Plus.ι.map (completedPullback f) ≫ (habiroDescent C M X V).hom =
      (habiroDescent C M Y U).hom ≫ coverHabiroPull M f r := by
  have hn := CoverDiagram.naturality r.reindex (bounded (zariskiOmega M Y) U)
    (bounded (zariskiOmega M X) V) (resolvedPull M f r)
  have h := ((Q).map_comp (CoverDiagram.sectionsMap M f)
    (limit.pre (etaleOmega M X).val (charts X V))).symm.trans
    ((congrArg (Q).map (resolvedPull_sections M f r)).trans
      ((Q).map_comp (limit.pre (etaleOmega M Y).val (charts Y U))
        (limit.pre (resolved M Y U) r.reindex ≫ limMap (resolvedPull M f r))))
  erw [descent_fac, descent_fac, ← Category.assoc, (comparison_natural C M f).1,
    Category.assoc, Category.assoc (siteToOmega C M Y) _ (coverHabiroPull M f r),
    Category.assoc ((Q).map _) _ (coverHabiroPull M f r), hn,
    ← Category.assoc (omegaPullback M f),
    h, Category.assoc ((Q).map (limit.pre (etaleOmega M Y).val (charts Y U)))]
  rfl

end HabiroDescent

namespace CoverDiagram
section Affine

local notation "Tay" => (taylorCompletionComplex : Cx ⥤ Cx)

/-- The intrinsic affine complex compared with the strict completed rule. -/
@[expose] def strictAffine :
    qOmega ≅ habiroCohomologyComplex ⋙ Tay ⋙ Q :=
  Functor.isoWhiskerRight Masullo.Complete.UncompletedCrystalline.strictIso
    taylorCompletionFunctor ≪≫
  NatIso.ofComponents (fun A => taylorCompletionComplexIso (habiroCohomologyComplex.obj A))
    (fun f => taylorCompletionComplexIso_natural (habiroCohomologyComplex.map f))

variable (M : HabiroModel) {X Y : SmSch} (f : X ⟶ Y)
  {U : FiniteAffines Y.obj} {V : FiniteAffines X.obj}
  (r : FiniteAffines.Refinement V U f.hom)

open FiniteAffines

/-- The strict affine rule maps to the simultaneous resolution. -/
@[expose] def unit (Y : SmSch) (U : FiniteAffines Y.obj) :
    rings Y U ⋙ habiroCohomologyComplex ⋙ Tay ⟶ resolved M Y U :=
  Functor.whiskerLeft (charts Y U) (etaleOmega M Y).unit

theorem unit_quasiIso (i : U.intersections) : QuasiIso ((unit M Y U).app i) :=
  qOmegaEt_unit Y (M.model Y) ((charts Y U).obj i)

/-- Comparison for the entire diagram of affine values. -/
def affine (Y : SmSch) (U : FiniteAffines Y.obj) :
    rings Y U ⋙ qOmega ≅ resolved M Y U ⋙ Q :=
  Functor.isoWhiskerLeft (rings Y U) strictAffine ≪≫
    NatIso.ofComponents (fun i =>
      have := unit_quasiIso (Y := Y) (U := U) M i
      asIso ((Q).map ((unit M Y U).app i)))
      (fun a => (Functor.whiskerRight (unit M Y U) (Q)).naturality a)

/-- Refinements commute with the comparison with intrinsic q-de Rham cohomology. -/
theorem affine_natural (i : V.intersections) :
    qOmega.map ((r.ringMap f).app i) ≫ (affine M X V).hom.app i =
      (affine M Y U).hom.app (r.reindex.obj i) ≫ (Q).map ((resolvedPull M f r).app i) := by
  let a := (r.ringMap f).app i
  have hn := strictAffine.hom.naturality a
  have hu : (unit M Y U).app (r.reindex.obj i) ≫ (resolvedPull M f r).app i =
      (Tay).map (habiroCohomologyComplex.map a) ≫ (unit M X V).app i :=
    resolvedPull_unit M f r i
  change qOmega.map a ≫ strictAffine.hom.app _ ≫ (Q).map ((unit M X V).app i) =
    (strictAffine.hom.app _ ≫ (Q).map ((unit M Y U).app (r.reindex.obj i))) ≫ _
  rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← (Q).map_comp, hu, (Q).map_comp]
  rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. On every intersection
use the specified completed crystalline comparison. -/
@[expose] def onAffine (Y : SmSch) (U : FiniteAffines Y.obj) (i : U.intersections) :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothSpec.obj (op ((rings Y U).obj i)))) ≅
      (Q).obj ((resolved M Y U).obj i) :=
  completedCrisAffineIso _ ≪≫ (affine M Y U).app i

/-- The pullback on an intersection is precisely the one in the specified
affine comparison. This includes maps of intersections between distinct covers. -/
theorem onAffine_natural (i : V.intersections) :
    crisPullback ((r.ringMap f).app i) ≫ (onAffine M X V i).hom =
      (onAffine M Y U (r.reindex.obj i)).hom ≫ (Q).map ((resolvedPull M f r).app i) := by
  simp only [onAffine, Iso.trans_hom, Iso.app_hom, ← Category.assoc,
    completedCrisAffineIso_natural]
  rw [Category.assoc, affine_natural, Category.assoc]
  rfl

end Affine
end CoverDiagram

/-! ### Strict change of coefficients

For the derived category of diagrams we need a functor on *complexes*.
On a regular complex which is already derived complete and N-local, it
suffices to localize and complete the terms. The resulting modules carry
their functorial D-action by the coefficient unit of `SiteOverD`.
-/

namespace CoverDiagram
namespace Coefficients
open StacksDraft.DerivedCategoryHomology
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "J" => (Ideal.span {H} : Ideal Habiro)
local notation "U(" N ")" => (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
local notation "loc(" N ")" => algebraMap Habiro (Localization.Away (((N : ℕ+) : ℕ) : Habiro))
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Cℕ" => CochainComplex ModH ℕ
local notation "S₀" => DerivedCategory.singleFunctor ModH 0
local notation "H₀" => DerivedCategory.homologyFunctor ModH 0

section Completion

/-- Termwise completion as a functor over the original coefficient ring. -/
@[expose] def adic : ModH ⥤ ModH where
  obj M := ModuleCat.of Habiro (AdicCompletion J M)
  map f := ModuleCat.ofHom ((AdicCompletion.map J f.hom).restrictScalars Habiro)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x => DFunLike.congr_fun
    (AdicCompletion.map_id J M) x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (AdicCompletion.map_comp_apply J f.hom g.hom x).symm)

instance adic_additive : adic.Additive where
  map_add {_ _} f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (map_add (AdicCompletion.map J) f.hom g.hom) x)

/-- The map from a module to its completion. -/
@[expose] def η : 𝟭 ModH ⟶ adic where
  app M := ModuleCat.ofHom (AdicCompletion.of J M)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (AdicCompletion.map_of J f.hom x).symm)

private theorem adic_reduction (M : ModH) (hM : IsSMulRegular M H) :
    Reduction H (η.app M) := by
  have he := AdicCompletion.pow_smul_top_eq_ker_eval (M := M) (n := 1)
    (Submodule.fg_span_singleton H)
  refine ⟨hM, hM.adicCompletion, fun y => ?_, fun x y hx => ?_⟩
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval J M 1 y)
    let t : AdicCompletion J M := y
    have hy : t - AdicCompletion.of J M x ∈ (AdicCompletion.eval J M 1).ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.eval_of]
      exact hx.symm
    rw [← he, pow_one, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨z, _, hz⟩ := hy
    exact ⟨x, z, hz.symm⟩
  · have hy : AdicCompletion.of J M x ∈ (AdicCompletion.eval J M 1).ker := by
      rw [← he, pow_one, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨y, Submodule.mem_top, hx.symm⟩
    rw [LinearMap.mem_ker, AdicCompletion.eval_of, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, pow_one, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨z, _, hz⟩ := hy
    exact ⟨z, hz.symm⟩

private theorem adic_module (M : ModH) : IsDerivedCompleteModule J (adic.obj M) :=
  (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective Habiro J
    (AdicCompletion J M)).1 (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton H))

private theorem adic_complete (K : Cx) :
    IsDerivedCompleteAt ((Q).obj ((adic.mapHomologicalComplex (.up ℤ)).obj K)) H := by
  let L := (adic.mapHomologicalComplex (.up ℤ)).obj K
  let P : ObjectProperty ModH := fun M => IsDerivedCompleteModule J M
  have hs := AdicWeakSerre.derivedCompleteModules_isWeakSerreClass_and_homology_iff.{0,0} Habiro J
  let : P.IsWeakSerreClass := hs.1
  suffices IsDerivedComplete J ((Q).obj L) from this H (Ideal.mem_span_singleton_self _)
  apply (hs.2 _).mp
  intro i
  apply P.prop_of_iso ((DerivedCategory.homologyFunctorFactors ModH i).app L).symm
  exact P.prop_of_isColimit_cokernelCofork (L.homologyIsCokernel _ i rfl) (adic_module _)
    (P.prop_of_isLimit_kernelFork (L.cyclesIsKernel i _ rfl) (adic_module _) (adic_module _))

private theorem iso_complete {K L : DerivedCategory ModH} (u : K ⟶ L)
    (hK : IsDerivedCompleteAt K H) (hL : IsDerivedCompleteAt L H)
    (hu : IsIso ((derivedReduction H).map u)) : IsIso u := by
  obtain ⟨v, hv : u ≫ _ = 𝟙 _⟩ :=
    (bijective_precomp_of_taylor_reduction hu hK).surjective (𝟙 K)
  refine ⟨v, hv, (bijective_precomp_of_taylor_reduction hu hL).injective ?_⟩
  rw [← Category.assoc, hv, Category.id_comp, Category.comp_id]

private theorem adic_quasi (K : Cℕ) (hr : ∀ i, IsSMulRegular (K.X i) H)
    (hc : IsDerivedCompleteAt ((Q).obj (K.extend upN)) H) :
    QuasiIso ((η.mapHomologicalComplex (.up ℕ)).app K) := by
  let f := (η.mapHomologicalComplex (.up ℕ)).app K
  have hd := DerivedCategory.mappingCone_triangle_distinguished
    (HomologicalComplex.extendMap f upN)
  have he := (Q).mapIso (HomologicalComplex.mapHomologicalComplexExtendIso adic K upN)
  rw [← HomologicalComplex.quasiIso_extendMap_iff _ upN,
    ← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine iso_complete _ hc
    ((DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso he H).mpr
      (adic_complete (K.extend upN))) ?_
  exact (isIso_derivedReduction_map_iff hd
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
    (Reduction.cone (r := H) (g := f) (fun n => adic_reduction _ (hr n)))

end Completion

section Localization

/-- Invert N and forget the added scalars. -/
@[expose] def away (N : ℕ+) : ModH ⥤ ModH :=
  ModuleCat.extendScalars loc(N) ⋙ ModuleCat.restrictScalars loc(N)

instance away_additive (N : ℕ+) : (away N).Additive := by unfold away; infer_instance

/-- Localization unit. -/
@[expose] def awayUnit (N : ℕ+) : 𝟭 ModH ⟶ away N :=
  (ModuleCat.extendRestrictScalarsAdj loc(N)).unit

private theorem invert_map {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    [Preadditive E] (F : C ⥤ E) [F.Additive] {n : ℕ} {K : C} (hk : IsIso (n • 𝟙 K)) :
    IsIso (n • 𝟙 (F.obj K)) := by
  rw [← F.map_id, ← F.map_nsmul]
  infer_instance

private theorem localization_unit {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (M : ModuleCat.{0} R)
    (hm : Function.Bijective (fun x : M => r • x)) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M) := by
  let I := Submonoid.powers r
  have : IsLocalizedModule I (LinearMap.id : M →ₗ[R] M) := by
    apply IsLocalizedModule.Away.mk_of_addCommGroup
    · exact (Module.End.isUnit_iff _).mpr hm
    · exact fun x => ⟨0, _, rfl⟩
    · intro x hx
      change x = 0 at hx
      exact ⟨0, by rw [hx, smul_zero]⟩
  let j := TensorProduct.mk R S M 1
  have : IsLocalizedModule I j := IsLocalization.tensorProduct_isLocalizedModule I S
  have hj : Function.Bijective j := by
    let e := IsLocalizedModule.linearEquiv I (LinearMap.id : M →ₗ[R] M) j
    have he (x : M) : e x = j x := IsLocalizedModule.linearEquiv_apply I _ j x
    rw [← show ⇑e = ⇑j from funext he]
    exact e.bijective
  let X := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  have : IsScalarTower R S X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : X ≃ₗ[S] S := LinearEquiv.refl _ _
  let b := TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl R M)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff' b.bijective _).mp
  exact hj

private theorem away_regular (N : ℕ+) (M : ModH) (hr : IsSMulRegular M H) :
    IsSMulRegular ((away N).obj M) H := by
  let S := Localization.Away (N.val : Habiro)
  let X := (ModuleCat.restrictScalars (algebraMap Habiro S)).obj (ModuleCat.of S S)
  have : IsScalarTower Habiro S X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : X ≃ₗ[S] S := LinearEquiv.refl _ _
  let b := TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl Habiro M)
  have h := IsSMulRegular.of_flat_of_isBaseChange (TensorProduct.isBaseChange Habiro M S) hr
  change IsSMulRegular (TensorProduct Habiro X M) (algebraMap Habiro S H)
  intro x y hxy
  apply b.injective
  apply h
  dsimp only
  rw [← map_smul, ← map_smul]
  exact congrArg b hxy

private theorem away_invert (N : ℕ+) (M : ModH) : IsIso (N.val • 𝟙 ((away N).obj M)) := by
  let S := Localization.Away (N.val : Habiro)
  have hu : IsUnit (N.val : S) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := S) (N.val : Habiro)
  have hb : Function.Bijective (fun x : (ModuleCat.extendScalars loc(N)).obj M =>
      (N.val : S) • x) := hu.smul_bijective
  simp only [Nat.cast_smul_eq_nsmul] at hb
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hb

private theorem away_quasi (N : ℕ+) (K : Cℕ) (hn : QuasiIso (N.val • 𝟙 K)) :
    QuasiIso (((awayUnit N).mapHomologicalComplex (.up ℕ)).app K) := by
  have hf : (loc(N)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : PreservesFiniteLimits (away N) := by unfold away; infer_instance
  have : PreservesFiniteColimits (away N) := by unfold away; infer_instance
  constructor
  intro i
  have hi := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hn.quasiIsoAt i)
  change IsIso ((HomologicalComplex.homologyFunctor ModH (.up ℕ) i).map (N.val • 𝟙 K)) at hi
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hi
  have hb : Function.Bijective (fun x : K.homology i => N.val • x) :=
    ConcreteCategory.bijective_of_isIso (N.val • 𝟙 (K.homology i))
  have hu : IsIso ((awayUnit N).app (K.sc i).homology) := by
    apply localization_unit (N.val : Habiro)
    simp only [Nat.cast_smul_eq_nsmul]
    exact hb
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (ShortComplex.homologyMap ((K.sc i).mapNatTrans (awayUnit N)))
  rw [ShortComplex.homologyMap_mapNatTrans]
  infer_instance

end Localization


section Lift
variable (N : ℕ+)

/-- The D-module associated to a term, using the derived coefficient functor
only on modules in degree zero. -/
@[expose] def lift : ModH ⥤ (ModuleCat D(N) : Type 1) :=
  away N ⋙ adic ⋙ S₀ ⋙ extendCompleteD N ⋙ DerivedCategory.homologyFunctor _ 0

/-- The coefficient unit on a module which has already been localized and completed. -/
@[expose] def action : away N ⋙ adic ⟶ lift N ⋙ U(N) :=
  Functor.whiskerLeft (away N ⋙ adic)
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso ModH 0).inv ≫
      Functor.whiskerLeft (S₀) (Functor.whiskerRight (extendCompleteDUnit N) (H₀)) ≫
      Functor.whiskerLeft (S₀ ⋙ extendCompleteD N) (mapDerivedCategoryHomologyIso U(N) 0).hom)

instance action_iso : IsIso (action N) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro M
  let P := (away N).obj M
  let K := (S₀).obj (adic.obj P)
  have hi : IsIso (N.val • 𝟙 K) :=
    invert_map (S₀) (invert_map adic (away_invert N M))
  have hu := extendCompleteDUnit_isIso N K hi (adic_module P H (Ideal.mem_span_singleton_self _))
  exact IsIso.comp_isIso' ((DerivedCategory.singleFunctorCompHomologyFunctorIso ModH 0).app
    (adic.obj P)).isIso_inv (IsIso.comp_isIso' ((H₀).map_isIso ((extendCompleteDUnit N).app K))
      ((mapDerivedCategoryHomologyIso U(N) 0).app ((extendCompleteD N).obj K)).isIso_hom)

instance lift_additive : (lift N).Additive := by
  have : (lift N ⋙ U(N)).Additive := Functor.additive_of_iso (asIso (action N))
  exact Functor.additive_of_comp_faithful _ U(N)

/-- Unit at the level of modules. -/
@[expose] def changeUnit : 𝟭 ModH ⟶ lift N ⋙ U(N) :=
  awayUnit N ≫ Functor.whiskerLeft (away N) η ≫ action N

/-- A nonnegative regular complex, derived complete at h and with N acting
invertibly on cohomology, is unchanged after the strict coefficient change. -/
theorem change_quasi (K : Cℕ) (hr : ∀ i, IsSMulRegular (K.X i) H)
    (hc : IsDerivedCompleteAt ((Q).obj (K.extend upN)) H)
    (hn : IsIso (N.val • 𝟙 ((Q).obj (K.extend upN)))) :
    QuasiIso (((changeUnit N).mapHomologicalComplex (.up ℕ)).app K) := by
  have hn' : QuasiIso (N.val • 𝟙 K) := by
    rw [← HomologicalComplex.quasiIso_extendMap_iff _ upN,
      ← DerivedCategory.isIso_Q_map_iff_quasiIso]
    let F := (upN).extendFunctor ModH ⋙ Q
    change IsIso (F.map (N.val • 𝟙 K))
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact hn
  let L := ((away N).mapHomologicalComplex (.up ℕ)).obj K
  let a := ((awayUnit N).mapHomologicalComplex (.up ℕ)).app K
  let b := (η.mapHomologicalComplex (.up ℕ)).app L
  let c := ((action N).mapHomologicalComplex (.up ℕ)).app K
  have ha : QuasiIso a := away_quasi N K hn'
  have hq := (HomologicalComplex.quasiIso_extendMap_iff a upN).mpr ha
  have hc' : IsDerivedCompleteAt ((Q).obj (L.extend upN)) H :=
    (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (asIso ((Q).map (HomologicalComplex.extendMap a upN))) H).mp hc
  have hb : QuasiIso b := adic_quasi L (fun i => away_regular N _ (hr i)) hc'
  have : IsIso c := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
    intro i
    exact NatIso.isIso_app_of_isIso (action N) (K.X i)
  exact inferInstanceAs (QuasiIso (a ≫ b ≫ c))

end Lift
end Coefficients

section Rules
open AlgebraicTopology Masullo.ADII.Scholze.RelativeSheafBridge
open scoped Simplicial
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "Alt" => alternatingCofaceMapComplex ModH
local notation "upN" => ComplexShape.embeddingUpNat
local notation "R(" N ")" => (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
local notation "Tay" => (taylorCompletionComplex : Cx ⥤ Cx)

/-- Alternating cochains of the Taylor nerve, in integer degrees. -/
@[expose] def alternating : SmoothZ ⥤ Cx :=
  restrictedNerve ⋙ Alt ⋙ (upN).extendFunctor ModH

/-- A strict rule on smooth rings, including morphisms. -/
@[expose] def dRule (N : ℕ+) : SmoothZ ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ :=
  alternating ⋙ (Coefficients.lift N).mapHomologicalComplex (.up ℤ)

/-- Underlying Habiro complex of the D-linear rule. -/
@[expose] def underlyingRule (N : ℕ+) : SmoothZ ⥤ Cx :=
  dRule N ⋙ (R(N)).mapHomologicalComplex (.up ℤ)

/-- The comparison out of the uncompleted Taylor nerve. -/
@[expose] def scalarUnit (N : ℕ+) : alternating ⟶ underlyingRule N :=
  Functor.whiskerLeft alternating ((Coefficients.changeUnit N).mapHomologicalComplex (.up ℤ))

/-- A strict comparison of the two completed affine rules. -/
@[expose] def compare (N : ℕ+) :
    habiroCohomologyComplex ⋙ Tay ⟶ underlyingRule N ⋙ completions :=
  Functor.whiskerRight
    (Functor.whiskerRight alternatingComparison ((upN).extendFunctor ModH) ≫ scalarUnit N)
    completions

private theorem alternating_complete (A : SmoothZ) :
    IsDerivedCompleteAt ((Q).obj (alternating.obj A)) H :=
  (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (normalizationIso.app A) H).mpr (restrictedCochains_complete A)

private theorem invert_of_iso {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (e : X ≅ Y) (n : ℕ) (hi : IsIso (n • 𝟙 Y)) : IsIso (n • 𝟙 X) := by
  rw [← isIso_comp_right_iff _ e.hom, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id e.hom, ← Preadditive.comp_nsmul]
  infer_instance

private theorem alternating_invert (A : SmoothZ) (g : Spec A.obj ⟶ Base(N)) (hg : Smooth g) :
    IsIso (N.val • 𝟙 ((Q).obj (alternating.obj A))) := by
  let e := normalizationIso.app A ≪≫ (TaylorNatural.completedComparison.app A).symm ≪≫
    (completedCrisAffineIso A).symm ≪≫ @asIso _ _ _ _ (siteDUnit g hg) (siteDUnit_isIso g hg)
  apply invert_of_iso e
  have hu : IsUnit (N.val : D(N)) := by
    have hv := IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)
    simpa only [map_natCast] using hv.map (PowerSeries.C : B(N) →+* D(N))
  have hi : IsIso (N.val • 𝟙 (siteD g hg)) := by
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro i
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have hb : Function.Bijective (fun x : Hmod i (siteD g hg) => (N.val : D(N)) • x) :=
      hu.smul_bijective
    simp only [Nat.cast_smul_eq_nsmul] at hb
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hb
  rw [← (R(N)).mapDerivedCategory.map_id, ← Functor.map_nsmul]
  infer_instance

theorem scalarUnit_quasi (A : SmoothZ) (g : Spec A.obj ⟶ Base(N)) (hg : Smooth g) :
    QuasiIso ((scalarUnit N).app A) := by
  let K := (restrictedNerve ⋙ Alt).obj A
  let u := Coefficients.changeUnit N
  have hi := Coefficients.change_quasi N K (fun n => (taylorNerve_reduction A ⦋n⦌).right)
    (alternating_complete A) (alternating_invert A g hg)
  have he := (HomologicalComplex.quasiIso_extendMap_iff _ upN).mpr hi
  have h := HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor
    (𝟭 ModH) K u upN
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((Q).map ((u.mapHomologicalComplex (.up ℤ)).app (K.extend upN)))
  rw [← isIso_comp_right_iff _ ((Q).map
    (HomologicalComplex.mapHomologicalComplexExtendIso
      (Coefficients.lift N ⋙ R(N)) K upN).inv), ← (Q).map_comp, h, (Q).map_comp]
  infer_instance

/-- The two arrows used between the strict rules are quasi-isomorphisms
over the base. The coefficient unit uses only invertibility on cohomology. -/
theorem compare_quasi (A : SmoothZ) (g : Spec A.obj ⟶ Base(N)) (hg : Smooth g) :
    QuasiIso ((compare N).app A) ∧
    QuasiIso (completionsUnit.app ((underlyingRule N).obj A)) := by
  have hu := scalarUnit_quasi A g hg
  have hc := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (asIso ((Q).map ((scalarUnit N).app A))) H).mp (alternating_complete A)
  refine ⟨completions_map_quasiIso
    (HomologicalComplex.extendMap (alternatingComparison.app A) upN ≫ (scalarUnit N).app A) ?_,
    completionsUnit_quasiIso hc⟩
  have hd := DerivedCategory.mappingCone_triangle_distinguished
    (HomologicalComplex.extendMap (alternatingComparison.app A) upN)
  erw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' ((isIso_derivedReduction_map_iff hd
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
      (alternatingComparison_cone A)) ((derivedReduction H).map_isIso ((Q).map ((scalarUnit N).app A)))

end Rules


section Transport
variable {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "Qp" => DerivedCategory.Plus.Q
local notation "ιp" => DerivedCategory.Plus.ι
local notation "RL(" J ")" => Functor.rightDerivedFunctorPlus (lim : (J ⥤ ModH) ⥤ ModH)
local notation "pre(" u ")" => Functor.obj (Functor.whiskeringLeft _ _ ModH) u

private theorem pull_square (u : I ⥤ J)
    {K K' : CochainComplex.Plus (J ⥤ ModH)} {L L' : CochainComplex.Plus (I ⥤ ModH)}
    (a : (pre(u)).mapCochainComplexPlus.obj K ⟶ L)
    (b : (pre(u)).mapCochainComplexPlus.obj K' ⟶ L') (p : K ⟶ K') (q : L ⟶ L')
    (h : a ≫ q = (pre(u)).mapCochainComplexPlus.map p ≫ b) :
    pull u a ≫ (ιp).map ((RL(I)).map ((Qp).map q)) =
      (ιp).map ((RL(J)).map ((Qp).map p)) ≫ pull u b := by
  unfold pull
  erw [← (ιp).map_comp, ← (ιp).map_comp, Category.assoc, ← (RL(I)).map_comp,
    Category.assoc, ← (Qp).map_comp, h, (Qp).map_comp, ← Category.assoc
      ((exactDerivedFac (pre(u))).hom.app _), ← (exactDerivedFac (pre(u))).hom.naturality,
    Functor.comp_map, Category.assoc ((exactDerived (pre(u))).map _), (RL(I)).map_comp,
    ← Category.assoc, ← (PairedSite.derivedRestriction (restrict u)).naturality, Category.assoc]

/-- A diagram of complexes with a single lower bound. -/
structure Bounded (J : Type) [SmallCategory J] where
  val : J ⥤ Cx
  bound : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((val.obj i).X n)

namespace Bounded
variable (G : Bounded J) (F : Bounded I)

/-- The corresponding bounded below derived diagram. -/
@[expose] def derived : DerivedCategory.Plus (J ⥤ ModH) :=
  (Qp).obj (diagramPlus G.val G.bound)

/-- Map induced by a natural transformation over a reindexing functor. -/
@[expose] def reindex (u : I ⥤ J) (a : u ⋙ G.val ⟶ F.val) :
    homotopyLimit G.derived ⟶ homotopyLimit F.derived :=
  pull u (diagramMap u G.bound F.bound a)

variable {G F} {G' : Bounded J} {F' : Bounded I}

/-- Objectwise quasi-isomorphisms of a strict diagram give an isomorphism
in the derived category of diagrams itself. -/
def iso {G G' : Bounded J} (p : G.val ⟶ G'.val) (hp : ∀ j, QuasiIso (p.app j)) :
    G.derived ≅ G'.derived :=
  let f : diagramPlus G.val G.bound ⟶ diagramPlus G'.val G'.bound :=
    ObjectProperty.homMk (toDiagramComplex (K := diagramComplex G.val) p)
  have h : QuasiIso f.hom := (HomologicalComplex.quasiIso_iff_evaluation f.hom).mpr hp
  have hi : IsIso ((Qp).map f) :=
    Localization.inverts (Qp) (CochainComplex.Plus.quasiIso _) f h
  @asIso _ _ _ _ _ hi

/-- Apply the derived limit to a comparison of diagrams. -/
@[expose] def limIso {K L : DerivedCategory.Plus (J ⥤ ModH)} (e : K ≅ L) :
    homotopyLimit K ≅ homotopyLimit L :=
  ((RL(J)) ⋙ ιp).mapIso e

/-- Transport of a refinement through a strict comparison square. -/
theorem natural (u : I ⥤ J) (a : u ⋙ G.val ⟶ F.val) (b : u ⋙ G'.val ⟶ F'.val)
    (p : G.val ⟶ G'.val) (q : F.val ⟶ F'.val)
    (hp : ∀ j, QuasiIso (p.app j)) (hq : ∀ i, QuasiIso (q.app i))
    (h : ∀ i, a.app i ≫ q.app i = p.app (u.obj i) ≫ b.app i) :
    G.reindex F u a ≫ (limIso (iso (G := F) (G' := F') q hq)).hom =
      (limIso (iso (G := G) (G' := G') p hp)).hom ≫ G'.reindex F' u b := by
  refine pull_square u (diagramMap u G.bound F.bound a) (diagramMap u G'.bound F'.bound b)
    (ObjectProperty.homMk (toDiagramComplex (K := diagramComplex G.val) p))
    (ObjectProperty.homMk (toDiagramComplex (K := diagramComplex F.val) q)) ?_
  apply ObjectProperty.hom_ext
  ext1 n
  exact NatTrans.ext (funext fun i => congrArg (fun z => z.f n) (h i))

end Bounded
end Transport

section IntersectionRules

open FiniteAffines Masullo.ADII.Scholze.RelativeSheafBridge Bounded AlgebraicTopology
local notation "Tay" => (taylorCompletionComplex : Cx ⥤ Cx)
local notation "upN" => ComplexShape.embeddingUpNat

/-- A strictly functorial bounded rule on affine rings. -/
structure Rule where
  val : SmoothZ ⥤ Cx
  bound : ∃ m : ℤ, ∀ A, (val.obj A).IsStrictlyGE m

/-- Strict q-de Rham complexes. -/
@[expose] def qRule : Rule :=
  ⟨habiroCohomologyComplex ⋙ Tay, -2, fun A => by
    have : (habiroCohomologyComplex.obj A).IsStrictlyGE (-1) :=
      cyclotomicCompletionComplex_isStrictlyGE
        (((totalComplexFunctor habiroData).obj A).extend upN) 0
    exact taylorCompletionComplex_isStrictlyGE (habiroCohomologyComplex.obj A) (-1)⟩

/-- The D-linear rule with scalars restricted. -/
@[expose] def resRule (N : ℕ+) : Rule :=
  ⟨underlyingRule N, 0, fun A => by
    let K := (restrictedNerve ⋙ alternatingCofaceMapComplex ModH).obj A
    refine (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => ?_
    exact (Coefficients.lift N ⋙ ModuleCat.restrictScalars (habiroToD N)).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (K.extend upN) 0 n hn)⟩

/-- Common target of the comparison and the unit. -/
@[expose] def commonRule (N : ℕ+) : Rule :=
  ⟨underlyingRule N ⋙ completions, by
    obtain ⟨m, hm⟩ := (resRule N).bound
    exact ⟨m - 2, fun A => have := hm A
                           completions_isStrictlyGE ((resRule N).val.obj A) m⟩⟩

variable {X Y : SmSch} {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}

/-- Evaluate a bounded rule on the entire finite cover. -/
@[expose] def Rule.onCover (T : Rule) (Y : SmSch) (U : FiniteAffines Y.obj) :
    Bounded U.intersections :=
  ⟨rings Y U ⋙ T.val, by
    obtain ⟨m, hm⟩ := T.bound
    exact ⟨m, fun n hn i => (CochainComplex.isStrictlyGE_iff _ _).mp (hm _) n hn⟩⟩

/-- Derived limit map of a strict rule along a refinement. -/
@[expose] def Rule.pull (T : Rule) (f : X ⟶ Y) (r : Refinement V U f.hom) :
    homotopyLimit (T.onCover Y U).derived ⟶ homotopyLimit (T.onCover X V).derived :=
  (T.onCover Y U).reindex (T.onCover X V) r.reindex (Functor.whiskerRight (r.ringMap f) T.val)

variable {S T : Rule} (a : S.val ⟶ T.val)

/-- Apply a strict comparison to all the intersections. -/
def Rule.iso {S T : Rule} (a : S.val ⟶ T.val)
    (ha : ∀ i, QuasiIso (a.app ((rings Y U).obj i))) :
    (S.onCover Y U).derived ≅ (T.onCover Y U).derived :=
  Bounded.iso (G := S.onCover Y U) (G' := T.onCover Y U) (Functor.whiskerLeft (rings Y U) a) ha

theorem Rule.natural (f : X ⟶ Y) (r : Refinement V U f.hom)
    (hY : ∀ i, QuasiIso (a.app ((rings Y U).obj i)))
    (hX : ∀ i, QuasiIso (a.app ((rings X V).obj i))) :
    S.pull f r ≫ (limIso (Rule.iso (S := S) (T := T) (Y := X) (U := V) a hX)).hom =
      (limIso (Rule.iso (S := S) (T := T) (Y := Y) (U := U) a hY)).hom ≫ T.pull f r :=
  Bounded.natural (G := S.onCover Y U) (G' := T.onCover Y U) (F := S.onCover X V)
    (F' := T.onCover X V) r.reindex (Functor.whiskerRight (r.ringMap f) S.val)
    (Functor.whiskerRight (r.ringMap f) T.val) (Functor.whiskerLeft (rings Y U) a)
    (Functor.whiskerLeft (rings X V) a) hY hX (fun i => a.naturality ((r.ringMap f).app i))

/-- Bounded diagram for the simultaneous sheaf resolution. -/
@[expose] def model (M : HabiroModel) (Y : SmSch) (U : FiniteAffines Y.obj) :
    Bounded U.intersections := ⟨resolved M Y U, bounded (zariskiOmega M Y) U⟩

/-- Comparison with the resolution in the derived category of diagrams. -/
def toModel (M : HabiroModel) (Y : SmSch) (U : FiniteAffines Y.obj) :
    (qRule.onCover Y U).derived ≅ coverHabiro M Y U :=
  Bounded.iso (G := qRule.onCover Y U) (G' := model M Y U) (unit M Y U)
    (unit_quasiIso (Y := Y) (U := U) M)

theorem toModel_natural (M : HabiroModel) (f : X ⟶ Y) (r : Refinement V U f.hom) :
    qRule.pull f r ≫ (limIso (toModel M X V)).hom =
      (limIso (toModel M Y U)).hom ≫ coverHabiroPull M f r :=
  Bounded.natural (G := qRule.onCover Y U) (G' := model M Y U) (F := qRule.onCover X V)
    (F' := model M X V) r.reindex (Functor.whiskerRight (r.ringMap f) qRule.val)
    (resolvedPull M f r) (unit M Y U) (unit M X V)
    (unit_quasiIso (Y := Y) (U := U) M) (unit_quasiIso (Y := X) (U := V) M)
    (fun i => (resolvedPull_unit M f r i).symm)

end IntersectionRules

section OverBase
open FiniteAffines Masullo.ADII.Scholze.RelativeSheafBridge Bounded
variable {Y : Scheme.{0}} (g : Y ⟶ Base(N))

/-- Each intersection regarded over the original base. -/
@[expose] def structureMap (hg : Smooth g)
    (U : FiniteAffines (smoothScheme g hg).obj) (i : U.intersections) :
    Spec ((rings (smoothScheme g hg) U).obj i).obj ⟶ Base(N) :=
  (U.affine_meet i).fromSpec ≫ g

theorem smooth_structureMap (hg : Smooth g)
    (U : FiniteAffines (smoothScheme g hg).obj) (i : U.intersections) : Smooth (structureMap g hg U i) :=
  MorphismProperty.comp_mem _ _ _ (by infer_instance : Smooth (U.affine_meet i).fromSpec) hg

/-- Strict comparison from the completed Habiro rule. -/
def forward (hg : Smooth g)
    (U : FiniteAffines (smoothScheme g hg).obj) :
    (qRule.onCover (smoothScheme g hg) U).derived ≅
      ((commonRule N).onCover (smoothScheme g hg) U).derived :=
  Rule.iso (S := qRule) (T := commonRule N) (Y := smoothScheme g hg) (U := U) (compare N)
    (fun i => (compare_quasi _ _ (smooth_structureMap g hg U i)).1)

/-- The two successive completion units on the D-linear rule. -/
def backward (hg : Smooth g)
    (U : FiniteAffines (smoothScheme g hg).obj) :
    ((resRule N).onCover (smoothScheme g hg) U).derived ≅
      ((commonRule N).onCover (smoothScheme g hg) U).derived :=
  Rule.iso (S := resRule N) (T := commonRule N) (Y := smoothScheme g hg) (U := U)
    (Functor.whiskerLeft (underlyingRule N) completionsUnit)
    (fun i => (compare_quasi _ _ (smooth_structureMap g hg U i)).2)

/-- The comparison is a zigzag in the derived category of diagrams. -/
@[expose] def bridge (hg : Smooth g)
    (U : FiniteAffines (smoothScheme g hg).obj) (M : HabiroModel) :
    coverHabiro M (smoothScheme g hg) U ≅ ((resRule N).onCover (smoothScheme g hg) U).derived :=
  (toModel M (smoothScheme g hg) U).symm ≪≫ forward g hg U ≪≫ (backward g hg U).symm

end OverBase

section OverMap
open FiniteAffines Masullo.ADII.Scholze.RelativeSheafBridge Bounded
variable {X Y : Over Base(N)}
local notation "smMap(" s "," t "," f ")" =>
  (ObjectProperty.homMk (Over.Hom.left f) : smoothScheme X.hom s ⟶ smoothScheme Y.hom t)

private theorem reverse_square {C : Type*} [Category* C] {A B A' B' : C}
    (e : A ≅ A') (e' : B ≅ B') {p : A ⟶ B} {q : A' ⟶ B'}
    (h : p ≫ e'.hom = e.hom ≫ q) : q ≫ e'.inv = e.inv ≫ p := by
  rw [← cancel_mono e'.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, h, Iso.inv_hom_id_assoc]

theorem bridge_natural (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y)
    {V : FiniteAffines (smoothScheme X.hom s).obj}
    {U : FiniteAffines (smoothScheme Y.hom t).obj} (r : Refinement V U f.left) (M : HabiroModel) :
    coverHabiroPull M smMap(s, t, f) r ≫ (limIso (bridge X.hom s V M)).hom =
      (limIso (bridge Y.hom t U M)).hom ≫ (resRule N).pull smMap(s, t, f) r := by
  have h₁ := reverse_square _ _ (toModel_natural M smMap(s, t, f) r)
  have h₂ := Rule.natural (S := qRule) (T := commonRule N) (compare N) smMap(s, t, f) r
    (fun i => (compare_quasi _ _ (smooth_structureMap Y.hom t U i)).1)
    (fun i => (compare_quasi _ _ (smooth_structureMap X.hom s V i)).1)
  have h₃ := reverse_square _ _ (Rule.natural (S := resRule N) (T := commonRule N)
    (Functor.whiskerLeft (underlyingRule N) completionsUnit) smMap(s, t, f) r
    (fun i => (compare_quasi _ _ (smooth_structureMap Y.hom t U i)).2)
    (fun i => (compare_quasi _ _ (smooth_structureMap X.hom s V i)).2))
  simp only [bridge, limIso, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_hom,
    Iso.symm_hom]
  erw [← Category.assoc, h₁, Category.assoc, ← Category.assoc (qRule.pull smMap(s, t, f) r), h₂,
    Category.assoc, h₃, Category.assoc _ _ ((resRule N).pull smMap(s, t, f) r),
    Category.assoc _ _ ((resRule N).pull smMap(s, t, f) r)]
  rfl

end OverMap
end CoverDiagram

namespace CoverDiagram
section Resolutions
open Masullo.Roos
variable {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "R(" N ")" => (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
local notation "Rcx(" N ")" => Functor.mapHomologicalComplex R(N) (ComplexShape.up ℤ)

private theorem restricted_acyclic (G : J ⥤ (ModuleCat.{0} D(N))) (hG : Injective G) :
    RoAcyclic (G ⋙ R(N)) := by
  let i := toCoRep G
  let r := Injective.factorThru (𝟙 G) i
  have hr : i ≫ r = 𝟙 G := Injective.comp_factorThru _ _
  refine roAcyclic_of_retract (Functor.whiskerRight i R(N)) (Functor.whiskerRight r R(N))
    ?_ (roAcyclic_coRep (id : J → J) (fun j => (R(N)).obj (Injective.under (G.obj j))))
  exact (Functor.whiskerRight_comp i r R(N)).symm.trans
    ((congrArg (Functor.whiskerRight · R(N)) hr).trans (Functor.whiskerRight_id _))

private theorem acyclic_unit (K : CochainComplex.Plus (J ⥤ ModH))
    (hK : K.obj.IsStrictlyGE 0) (ha : ∀ n, RoAcyclic (K.obj.X n)) :
    IsIso ((lim : (J ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨L, _, hL⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K.obj
  let F := (lim : (J ⥤ ModH) ⥤ ModH)
  let T : CochainComplex.Plus (J ⥤ ModH) := ⟨L.cocomplex, 0, hL⟩
  let w : K ⟶ T := ObjectProperty.homMk L.ι
  have hi := limit_unit_isIso F T L.injective
  have hq : QuasiIso (F.mapCochainComplexPlus.map w).hom := lim_quasiIso L.ι
    (fun n hn => K.obj.isZero_of_isStrictlyGE 0 n hn)
    (fun n hn => L.cocomplex.isZero_of_isStrictlyGE 0 n hn)
    ha (fun _ => roAcyclic_injective _)
  have hp : IsIso (DerivedCategory.Plus.Q.map w) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) w L.quasiIso
  have hv : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map w)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hq
  have h := F.rightDerivedFunctorPlusUnit.naturality w
  dsimp only [Functor.comp_map] at h
  rw [← isIso_comp_right_iff _ (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map w)),
    ← h]
  exact IsIso.comp_isIso' hv hi

/-- A complex of D-linear diagrams from a diagram of complexes. -/
@[expose] def collect (G : J ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ) :
    CochainComplex (J ⥤ ModuleCat.{0} D(N)) ℤ where
  X n := G ⋙ HomologicalComplex.eval _ _ n
  d i j := { app := fun c => (G.obj c).d i j, naturality := fun _ _ g => (G.map g).comm i j }
  shape i j hij := NatTrans.ext (funext fun c => (G.obj c).shape i j hij)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun c => (G.obj c).d_comp_d i j k)

/-- The same construction on morphisms. -/
@[expose] def collectMap {G F : J ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ} (p : G ⟶ F) :
    collect G ⟶ collect F where
  f n := { app := fun j => (p.app j).f n
           naturality := fun _ _ g => congrArg (fun t => t.f n) (p.naturality g) }
  comm' i j _ := NatTrans.ext (funext fun c => (p.app c).comm i j)

/-- One injective replacement in the category of D-linear diagrams. -/
structure Resolution {J : Type} [SmallCategory J] (G : J ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ) where
  val : J ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ
  ge : (collect val).IsStrictlyGE 0
  inj : ∀ n, Injective ((collect val).X n)
  unit : G ⟶ val
  mono : ∀ n, Mono ((collectMap unit).f n)
  quasi : QuasiIso (collectMap unit)

theorem resolution_exists (G : J ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ)
    (hG : ∀ j, (G.obj j).IsStrictlyGE 0) :
    Nonempty (Resolution G) := by
  have h : (collect G).IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (Functor.isZero_iff _).mpr fun j => (CochainComplex.isStrictlyGE_iff _ _).mp (hG j) n hn
  obtain ⟨L, hm, hL⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 (collect G)
  let W := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := J) (V := (ModuleCat.{0} D(N))) (c := ComplexShape.up ℤ)
  exact ⟨⟨L.cocomplex.asFunctor, hL, L.injective, W.map L.ι, hm h, L.quasiIso⟩⟩

namespace Resolution
variable {G : J ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ}
  {F : I ⥤ CochainComplex (ModuleCat.{0} D(N)) ℤ} (P : Resolution G) (T : Resolution F)

/-- The lifted map can be taken strictly under the comparison units. -/
theorem lift_exists (u : I ⥤ J) (a : u ⋙ G ⟶ F) :
    ∃ b : u ⋙ P.val ⟶ T.val, Functor.whiskerLeft u P.unit ≫ b = a ≫ T.unit := by
  let v := collectMap (Functor.whiskerLeft u P.unit)
  let R := (Functor.whiskeringLeft I J (ModuleCat.{0} D(N))).obj u
  have hq : QuasiIso v := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun i =>
    (HomologicalComplex.quasiIso_iff_evaluation _).mp P.quasi (u.obj i)
  have hm (n : ℤ) : Mono (v.f n) := by
    have := P.mono n
    exact inferInstanceAs (Mono (R.map ((collectMap P.unit).f n)))
  have hi := T.inj
  have := T.ge
  have hk := CochainComplex.isKInjective_of_injective (collect T.val) 0
  obtain ⟨d, hd⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso v
    (collectMap (a ≫ T.unit))).2
  let W := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := I) (V := ModuleCat.{0} D(N)) (c := ComplexShape.up ℤ)
  exact ⟨W.map d, (W.map_comp v d).symm.trans (congrArg W.map hd)⟩

end Resolution
end Resolutions

end CoverDiagram

/-- The bounded below derived limit of D-linear diagrams. -/
@[expose] def RlimPlus {J : Type} [SmallCategory J]
    (K : DerivedCategory.Plus (J ⥤ ModuleCat.{0} D(N))) : DerivedCategory (ModuleCat.{0} D(N)) :=
  DerivedCategory.Plus.ι.obj
    ((lim : (J ⥤ ModuleCat.{0} D(N)) ⥤ _).rightDerivedFunctorPlus.obj K)

/-- Derived limit of a connective D-linear diagram. -/
@[expose] def Rlim {J : Type} [SmallCategory J]
    (K : DerivedCategory (J ⥤ ModuleCat.{0} D(N))) [hk : K.IsGE 0] :
    DerivedCategory (ModuleCat.{0} D(N)) :=
  RlimPlus (N := N) (J := J) ⟨K, 0, hk⟩

namespace CoverDiagram
section Limits
variable {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "R(" N ")" => (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
local notation "Rcx(" N ")" => Functor.mapHomologicalComplex R(N) (ComplexShape.up ℤ)
local notation "RD(" N ")" => Functor.mapDerivedCategory R(N)
local notation "Cx(" N ")" => CochainComplex (ModuleCat D(N) : Type 1) ℤ

/-- The limit of a diagram of complexes maps to the complex of the limits in each degree. -/
@[expose] def collectLimit (G : J ⥤ Cx(N)) : limit G ⟶
    ((lim : (J ⥤ ModuleCat.{0} D(N)) ⥤ _).mapHomologicalComplex (.up ℤ)).obj
      (collect G) where
  f n := limit.post G (HomologicalComplex.eval _ _ n)
  comm' i j _ := by
    refine limit.hom_ext fun c => ?_
    have h1 : limit.post G (HomologicalComplex.eval _ _ i) ≫ lim.map ((collect G).d i j) ≫
        limit.π (G ⋙ HomologicalComplex.eval _ _ j) c =
        (limit.π G c).f i ≫ (G.obj c).d i j :=
      (congrArg (_ ≫ ·) (limMap_π _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (G.obj c).d i j) (limit.post_π G (HomologicalComplex.eval _ _ i) c)))
    have h2 : (limit G).d i j ≫ limit.post G (HomologicalComplex.eval _ _ j) ≫
        limit.π (G ⋙ HomologicalComplex.eval _ _ j) c = (limit G).d i j ≫ (limit.π G c).f j :=
      congrArg (_ ≫ ·) (limit.post_π G (HomologicalComplex.eval _ _ j) c)
    exact (Category.assoc _ _ _).trans (h1.trans (((limit.π G c).comm i j).trans
      (h2.symm.trans (Category.assoc _ _ _).symm)))


namespace Resolution
variable {G : J ⥤ Cx(N)} {F : I ⥤ Cx(N)} (P : Resolution G) (T : Resolution F)

/-- The simultaneous resolution as a complex of diagrams. -/
@[expose] def complex : CochainComplex.Plus (J ⥤ ModuleCat.{0} D(N)) :=
  ⟨collect P.val, 0, P.ge⟩

/-- Injectivity of the entire diagram computes its derived limit. -/
def computes : (Q).obj (limit P.val) ≅ RlimPlus (DerivedCategory.Plus.Q.obj P.complex) :=
  have hc : IsIso (collectLimit P.val) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
    intro n
    exact inferInstanceAs (IsIso (limit.post P.val
      (HomologicalComplex.eval (ModuleCat.{0} D(N)) (.up ℤ) n)))
  let hu := limit_unit_isIso (lim : (J ⥤ ModuleCat.{0} D(N)) ⥤ _) P.complex P.inj
  (Q).mapIso (@asIso _ _ _ _ _ hc) ≪≫ DerivedCategory.Plus.ι.mapIso (@asIso _ _ _ _ _ hu)

/-- Restrict the resolved diagram to the Habiro ring. -/
@[expose] def underlying : Bounded J :=
  ⟨P.val ⋙ Rcx(N), 0, fun n hn j => (R(N)).map_isZero
    (((evaluation J (ModuleCat.{0} D(N))).obj j).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp P.ge n hn))⟩

private theorem underlying_unit :
    IsIso (limitToDerivedLimit P.underlying.val P.underlying.bound) := by
  have h : (diagramComplex P.underlying.val).IsStrictlyGE 0 := by
    apply (CochainComplex.isStrictlyGE_iff _ _).mpr
    intro n hn
    exact ((Functor.whiskeringRight J _ _).obj R(N)).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp P.ge n hn)
  have ha := acyclic_unit (diagramPlus P.underlying.val P.underlying.bound)
    h (fun n => restricted_acyclic _ (P.inj n))
  have hl := limitToLim_isIso P.underlying.val
  exact IsIso.comp_isIso' ((Q).map_isIso _) (@Functor.map_isIso _ _ _ _ _ _
    DerivedCategory.Plus.ι _ ha)

/-- Restriction commutes with the derived limit. The restricted injectives
are retracts of products of co-representables and hence Roos-acyclic. -/
def restrictLimit :
    (RD(N)).obj ((Q).obj (limit P.val)) ≅ homotopyLimit P.underlying.derived :=
  (R(N)).mapDerivedCategoryFactors.app (limit P.val) ≪≫
    (Q).mapIso (asIso (limit.post P.val Rcx(N))) ≪≫ @asIso _ _ _ _ _ P.underlying_unit

/-- A substitution of resolved diagrams acts on the derived limit. -/
@[expose] def sectionsPull (u : I ⥤ J) (b : u ⋙ P.val ⟶ T.val) :
    (Q).obj (limit P.val) ⟶ (Q).obj (limit T.val) :=
  (Q).map (limit.pre P.val u ≫ limMap b)

theorem restrictLimit_natural (u : I ⥤ J) (b : u ⋙ P.val ⟶ T.val) :
    (RD(N)).map (P.sectionsPull T u b) ≫ T.restrictLimit.hom =
      P.restrictLimit.hom ≫ P.underlying.reindex T.underlying u
        (Functor.whiskerRight b Rcx(N)) := by
  let v := Functor.whiskerRight b Rcx(N)
  have h : (Rcx(N)).map (limit.pre P.val u ≫ limMap b) ≫ limit.post T.val Rcx(N) =
      limit.post P.val Rcx(N) ≫ limit.pre P.underlying.val u ≫ limMap v := by
    refine limit.hom_ext fun i => ?_
    erw [Category.assoc, limit.post_π, ← Functor.map_comp, Category.assoc, limMap_π,
      limit.pre_π_assoc, Category.assoc, Category.assoc, limMap_π,
      limit.pre_π_assoc, limit.post_π_assoc, Functor.map_comp]
    rfl
  have hn := naturality u P.underlying.bound T.underlying.bound v
  dsimp only [restrictLimit, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, sectionsPull]
  erw [← Category.assoc, (R(N)).mapDerivedCategoryFactors.hom.naturality, Category.assoc,
    Category.assoc, Category.assoc, hn, ← Category.assoc ((Q).map (limit.post P.val Rcx(N))),
    ← (Q).map_comp, ← h, (Q).map_comp, Category.assoc]
  rfl

end Resolution
end Limits

section LinearDescent

open CochainComplex.DerivedExtensionScalars DerivedCompletion StacksDraft.DerivedCategoryHomology
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "R(" N ")" => (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
local notation "RD(" N ")" => Functor.mapDerivedCategory R(N)
local notation "Der(" N ")" => DerivedCategory (ModuleCat D(N) : Type 1)

/-- The completed extension has the expected adjunction against complete
targets. In particular the comparison on restriction determines its D-linear lift. -/
theorem lift_bijective (K : DerivedCategory ModH) (L : Der(N))
    (hc : IsDerivedCompleteAt ((RD(N)).obj L) H) :
    Function.Bijective (fun v : (extendCompleteD N).obj K ⟶ L =>
      (extendCompleteDUnit N).app K ≫ (RD(N)).map v) := by
  have hh := (isIso_oneSubSmulShift_derived_restrictScalars_iff
    Habiro D(N) (habiroToD N) L H).mp hc
  rw [habiroToD_h] at hh
  have ha : IsDerivedComplete (Ideal.span (Set.range ![(PowerSeries.X : D(N))])) L := by
    intro x hx
    apply mem_derivedCompleteIdeal_iff.mp
    refine (Ideal.span_le.mpr ?_ : Ideal.span (Set.range ![(PowerSeries.X : D(N))]) ≤
      derivedCompleteIdeal L) hx
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact mem_derivedCompleteIdeal_iff.mpr hh
  let T := totalDerivedExtensionScalars.{0,0,0} (habiroToD N)
  have h := (T.adjunction.homEquiv K L).bijective.comp
    ((derivedCompletion_isReflection D(N) ![PowerSeries.X]).2 (T.functor.obj K) L ha)
  refine (congrArg Function.Bijective ?_).mp h
  funext v
  change T.adjunction.unit.app K ≫ (RD(N)).map (_ ≫ v) =
    (T.adjunction.unit.app K ≫ (RD(N)).map _) ≫ _
  rw [Functor.map_comp, Category.assoc]
  rfl

private theorem reflects {K L : Der(N)} (v : K ⟶ L) (h : IsIso ((RD(N)).map v)) :
    IsIso v := by
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro i
  have h' : IsIso ((R(N)).map ((DerivedCategory.homologyFunctor _ i).map v)) := by
    rw [map_homologyFunctor_map]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso
    ((R(N)).map ((DerivedCategory.homologyFunctor _ i).map v)))

/-- Lift an isomorphism under the scalar unit to D. -/
theorem lift_iso {K : DerivedCategory ModH} {L : Der(N)}
    (hk : IsDerivedCompleteAt K H) (hu : IsIso ((extendCompleteDUnit N).app K))
    (e : K ≅ (RD(N)).obj L) :
    ∃ d : (extendCompleteD N).obj K ≅ L, (extendCompleteDUnit N).app K ≫
        (RD(N)).map d.hom = e.hom := by
  have hc := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e H).mp hk
  obtain ⟨v, hv : (extendCompleteDUnit N).app K ≫ (RD(N)).map _ = _⟩ :=
    (lift_bijective K L hc).surjective e.hom
  have hi : IsIso ((RD(N)).map v) := by
    rw [← isIso_comp_left_iff ((extendCompleteDUnit N).app K), hv]
    infer_instance
  exact ⟨@asIso _ _ _ _ _ (reflects v hi), hv⟩

end LinearDescent

section Presentations
open FiniteAffines AlgebraicTopology
local notation "R(" N ")" => (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
local notation "Rcx(" N ")" => Functor.mapHomologicalComplex R(N) (ComplexShape.up ℤ)

variable {X Y : SmSch} {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}

/-- Resolve the intersection diagram over D, with a monomorphic comparison. -/
def presentation (N : ℕ+) (Y : SmSch) (U : FiniteAffines Y.obj) :
    Resolution (rings Y U ⋙ dRule N) := by
  apply Classical.choice
  apply resolution_exists
  intro i
  let K := (restrictedNerve ⋙ alternatingCofaceMapComplex ModH).obj ((rings Y U).obj i)
  refine (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => ?_
  exact (Coefficients.lift N).map_isZero
    (CochainComplex.isZero_of_isStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0 n hn)

theorem presentation_quasi (N : ℕ+) (Y : SmSch) (U : FiniteAffines Y.obj)
    (i : U.intersections) :
    QuasiIso ((Rcx(N)).map ((presentation N Y U).unit.app i)) := by
  have : QuasiIso ((presentation N Y U).unit.app i) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mp (presentation N Y U).quasi i
  infer_instance

/-- Comparison with the D-linear resolution after restriction. -/
def toPresentation (N : ℕ+) (Y : SmSch) (U : FiniteAffines Y.obj) :
    ((resRule N).onCover Y U).derived ≅ (presentation N Y U).underlying.derived :=
  Bounded.iso (G := (resRule N).onCover Y U) (G' := (presentation N Y U).underlying)
    (Functor.whiskerRight (presentation N Y U).unit Rcx(N)) (presentation_quasi N Y U)

variable (N : ℕ+) (f : X ⟶ Y) (r : Refinement V U f.hom)

/-- A single D-linear substitution on the two resolved diagrams. -/
def substitutionD : r.reindex ⋙ (presentation N Y U).val ⟶ (presentation N X V).val :=
  ((presentation N Y U).lift_exists (presentation N X V) r.reindex
    (Functor.whiskerRight (r.ringMap f) (dRule N))).choose

theorem substitutionD_unit (i : V.intersections) :
    (presentation N Y U).unit.app (r.reindex.obj i) ≫ (substitutionD N f r).app i =
      (dRule N).map ((r.ringMap f).app i) ≫ (presentation N X V).unit.app i :=
  NatTrans.congr_app ((presentation N Y U).lift_exists (presentation N X V) r.reindex
    (Functor.whiskerRight (r.ringMap f) (dRule N))).choose_spec i

theorem toPresentation_natural :
    (resRule N).pull f r ≫ (Bounded.limIso (toPresentation N X V)).hom =
      (Bounded.limIso (toPresentation N Y U)).hom ≫
        (presentation N Y U).underlying.reindex (presentation N X V).underlying r.reindex
          (Functor.whiskerRight (substitutionD N f r) Rcx(N)) := by
  refine Bounded.natural (G := (resRule N).onCover Y U) (G' := (presentation N Y U).underlying)
    (F := (resRule N).onCover X V) (F' := (presentation N X V).underlying)
    r.reindex (Functor.whiskerRight (r.ringMap f) (resRule N).val)
    (Functor.whiskerRight (substitutionD N f r) Rcx(N))
    (Functor.whiskerRight (presentation N Y U).unit Rcx(N))
    (Functor.whiskerRight (presentation N X V).unit Rcx(N))
    (presentation_quasi N Y U) (presentation_quasi N X V) ?_
  intro i
  exact ((Rcx(N)).map_comp _ _).symm.trans
    ((congrArg (Rcx(N)).map (substitutionD_unit N f r i).symm).trans ((Rcx(N)).map_comp _ _))

end Presentations
end CoverDiagram

/-- Regard the same cover on the scheme bundled with its smoothness over ℤ. -/
@[expose] def FiniteAffines.asSmooth {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (hg : Smooth g) (U : FiniteAffines Y) :
    FiniteAffines (smoothScheme g hg).obj := U

section Site
open CoverDiagram FiniteAffines
variable {Y : Scheme.{0}} (g : Y ⟶ Base(N))
local notation "RD(" N ")" => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The bounded below derived
D-linear diagram of sections on the nonempty intersections. Its representative
is a single injective resolution of the diagram of alternating cochains. -/
@[expose] def coverSections (hg : Smooth g)
    (U : FiniteAffines Y) :
    DerivedCategory (U.intersections ⥤ ModuleCat.{0} D(N)) :=
  (Q).obj (presentation N (smoothScheme g hg) (asSmooth g hg U)).complex.obj

instance coverSections_isGE (hg : Smooth g)
    (U : FiniteAffines Y) : (coverSections g hg U).IsGE 0 := by
  have h : (presentation N (smoothScheme g hg) (asSmooth g hg U)).complex.obj.IsStrictlyGE 0 :=
    (presentation N (smoothScheme g hg) (asSmooth g hg U)).ge
  have hi : (presentation N (smoothScheme g hg) (asSmooth g hg U)).complex.obj.IsGE 0 :=
    inferInstance
  exact (DerivedCategory.isGE_Q_obj_iff _ _).mpr hi

/-- One comparison for all smooth schemes and all refinements. -/
def coverComparison : NaturalComparison := Classical.choice PairedSite.nonempty_naturalComparison

/-- One model for all smooth schemes and all refinements. -/
def coverModel : HabiroModel := Classical.choice PairedSite.nonempty_habiroModel

/-- The whole comparison after forgetting to the Habiro ring. -/
@[expose] def descentUnderlying (hg : Smooth g)
    (U : FiniteAffines Y) :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothScheme g hg)) ≅
      (RD(N)).obj (Rlim (coverSections g hg U)) :=
  habiroDescent coverComparison coverModel (smoothScheme g hg) (asSmooth g hg U) ≪≫
    Bounded.limIso (bridge g hg U coverModel) ≪≫
    Bounded.limIso (toPresentation N (smoothScheme g hg) (asSmooth g hg U)) ≪≫
    (presentation N (smoothScheme g hg) (asSmooth g hg U)).restrictLimit.symm ≪≫
    (RD(N)).mapIso (presentation N (smoothScheme g hg) (asSmooth g hg U)).computes

private theorem descent_exists (hg : Smooth g)
    (U : FiniteAffines Y) :
    ∃ d : siteD g hg ≅ Rlim (coverSections g hg U),
      siteDUnit g hg ≫ (RD(N)).map d.hom = (descentUnderlying g hg U).hom :=
  lift_iso (completedSiteCohomology_isCompletion (smoothScheme g hg)).1 (siteDUnit_isIso g hg)
    (descentUnderlying g hg U)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Descent on a finite
affine cover, with the homotopy limit taken over D itself. -/
def siteDescent (hg : Smooth g)
    (U : FiniteAffines Y) : siteD g hg ≅ Rlim (coverSections g hg U) :=
  (descent_exists g hg U).choose

/-- Characterization by restriction and the scalar unit. -/
theorem siteDescent_unit (hg : Smooth g)
    (U : FiniteAffines Y) :
    siteDUnit g hg ≫ (RD(N)).map (siteDescent g hg U).hom =
      (descentUnderlying g hg U).hom :=
  (descent_exists g hg U).choose_spec

end Site

section Pullbacks
open CoverDiagram FiniteAffines
variable {X Y : Over Base(N)}
local notation "smMap(" s "," t "," f ")" =>
  (ObjectProperty.homMk (Over.Hom.left f) : smoothScheme X.hom s ⟶ smoothScheme Y.hom t)
local notation "RD(" N ")" => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)

/-- The map of derived limits calculated by substitution on the two
simultaneous D-linear resolutions. -/
@[expose] def coverPullback (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y)
    {V : FiniteAffines X.left}
    {U : FiniteAffines Y.left} (r : Refinement V U f.left) :
    Rlim (coverSections Y.hom t U) ⟶ Rlim (coverSections X.hom s V) :=
  let P := presentation N (smoothScheme Y.hom t) (asSmooth Y.hom t U)
  let T := presentation N (smoothScheme X.hom s) (asSmooth X.hom s V)
  P.computes.inv ≫ P.sectionsPull T r.reindex (substitutionD N smMap(s, t, f) r) ≫ T.computes.hom

private theorem compose_square {C : Type*} [Category* C] {A B A' B' A'' B'' : C}
    {f : A ⟶ B} {g : A' ⟶ B'} {k : A'' ⟶ B''} {p : A ⟶ A'} {q : B ⟶ B'}
    {u : A' ⟶ A''} {v : B' ⟶ B''} (h : f ≫ q = p ≫ g) (h' : g ≫ v = u ≫ k) :
    f ≫ q ≫ v = (p ≫ u) ≫ k := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The completed paired-site
pullback is the restriction of the map induced by the refinement. -/
theorem descentUnderlying_natural (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y)
    {V : FiniteAffines X.left}
    {U : FiniteAffines Y.left} (r : Refinement V U f.left) :
    DerivedCategory.Plus.ι.map (completedPullback smMap(s, t, f)) ≫ (descentUnderlying X.hom s V).hom =
      (descentUnderlying Y.hom t U).hom ≫ (RD(N)).map (coverPullback s t f r) := by
  have h₁ := habiroDescent_natural coverComparison coverModel smMap(s, t, f) r
  have h₂ := bridge_natural s t f r coverModel
  have h₃ := toPresentation_natural N smMap(s, t, f) r
  let P := presentation N (smoothScheme Y.hom t) (asSmooth Y.hom t U)
  let T := presentation N (smoothScheme X.hom s) (asSmooth X.hom s V)
  have h₄ := CoverDiagram.reverse_square _ _
    (P.restrictLimit_natural T r.reindex (substitutionD N smMap(s, t, f) r))
  have h₅ : (RD(N)).map (P.sectionsPull T r.reindex (substitutionD N smMap(s, t, f) r)) ≫
      (RD(N)).map T.computes.hom =
      (RD(N)).map P.computes.hom ≫ (RD(N)).map (coverPullback s t f r) := by
    erw [← (RD(N)).map_comp, ← (RD(N)).map_comp]
    exact congrArg (RD(N)).map (Iso.hom_inv_id_assoc P.computes _).symm
  exact compose_square h₁ (compose_square h₂ (compose_square h₃ (compose_square h₄ h₅)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Naturality over D for
every refinement over a morphism of smooth schemes. -/
theorem siteDescent_natural (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y)
    {V : FiniteAffines X.left}
    {U : FiniteAffines Y.left} (r : Refinement V U f.left) :
    siteDPullback s t f ≫ (siteDescent X.hom s V).hom =
      (siteDescent Y.hom t U).hom ≫ coverPullback s t f r := by
  have hc := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (descentUnderlying X.hom s V) (algebraMap (Polynomial ℤ) Habiro h)).mp
      (completedSiteCohomology_isCompletion (smoothScheme X.hom s)).1
  apply (lift_bijective (DerivedCategory.Plus.ι.obj
    (completedSiteCohomology (smoothScheme Y.hom t))) _ hc).injective
  change siteDUnit Y.hom t ≫ (RD(N)).map (siteDPullback s t f ≫ _) =
    siteDUnit Y.hom t ≫ (RD(N)).map (_ ≫ coverPullback s t f r)
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← siteDUnit_naturality,
    Category.assoc, siteDescent_unit, ← Category.assoc, siteDescent_unit]
  exact descentUnderlying_natural s t f r

/-- The induced map is independent of the chosen assignment of labels. -/
theorem coverPullback_eq (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y)
    {V : FiniteAffines X.left}
    {U : FiniteAffines Y.left} (r : Refinement V U f.left)
    (r' : Refinement V U f.left) :
    coverPullback s t f r = coverPullback s t f r' := by
  apply (cancel_epi (siteDescent Y.hom t U).hom).mp
  rw [← siteDescent_natural, ← siteDescent_natural]

/-- Refinements over the identity induce isomorphisms. -/
theorem coverPullback_isIso (s : Smooth X.hom)
    {V : FiniteAffines X.left} {W : FiniteAffines X.left}
    (p : Refinement V W (𝟙 X.left)) : IsIso (coverPullback s s (𝟙 X) p) := by
  have hn := siteDescent_natural s s (𝟙 X) p
  rw [siteDPullback_id, Category.id_comp] at hn
  rw [← isIso_comp_left_iff (siteDescent X.hom s W).hom, ← hn]
  infer_instance

/-- Composition of refinements computes composition on the derived limits. -/
theorem coverPullback_comp (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y)
    {V : FiniteAffines X.left}
    {U : FiniteAffines Y.left} (r : Refinement V U f.left)
    {Z : Over Base(N)} (v : Smooth Z.hom) (k : Y ⟶ Z)
    {W : FiniteAffines Z.left} (p : Refinement U W k.left) :
    coverPullback s v (f ≫ k) (r.comp p) =
      coverPullback t v k p ≫ coverPullback s t f r := by
  apply (cancel_epi (siteDescent Z.hom v W).hom).mp
  refine (siteDescent_natural s v (f ≫ k) (r.comp p)).symm.trans ?_
  rw [siteDPullback_comp s t v f k, Category.assoc, siteDescent_natural s t f r,
    ← Category.assoc, siteDescent_natural t v k p, Category.assoc]

end Pullbacks

namespace CoverDiagram
section Fibre
open FiniteAffines Masullo.ADII.Scholze.RelativeSheafBridge
local notation "R(" N ")" => (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
local notation "Rcx(" N ")" => Functor.mapHomologicalComplex R(N) (ComplexShape.up ℤ)

private def fibreIso (A : SmoothZ) (g : Spec A.obj ⟶ Base(N)) (hg : Smooth g) :
    qOmega.obj A ≅ (Q).obj ((underlyingRule N).obj A) :=
  have h₁ := (compare_quasi A g hg).1
  have h₂ := (compare_quasi A g hg).2
  strictAffine.app A ≪≫ @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h₁) ≪≫
    (@asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h₂)).symm

private theorem fibreIso_natural {A B : SmoothZ} (f : A ⟶ B)
    (g : Spec A.obj ⟶ Base(N)) (hg : Smooth g) (k : Spec B.obj ⟶ Base(N)) (hk : Smooth k) :
    qOmega.map f ≫ (fibreIso B k hk).hom =
      (fibreIso A g hg).hom ≫ (Q).map ((underlyingRule N).map f) := by
  have hn := (Functor.whiskerRight (compare N) (Q)).naturality f
  have hm := (Functor.whiskerRight completionsUnit (Q)).naturality ((underlyingRule N).map f)
  have h₁ := (compare_quasi A g hg).2
  have h₂ := (compare_quasi B k hk).2
  have h := reverse_square (asIso ((Q).map (completionsUnit.app ((underlyingRule N).obj A))))
    (asIso ((Q).map (completionsUnit.app ((underlyingRule N).obj B)))) hm
  exact compose_square (strictAffine.hom.naturality f) (compose_square hn h)

variable {X Y : Over Base(N)}
local notation "smMap(" s "," t "," f ")" =>
  (ObjectProperty.homMk (Over.Hom.left f) : smoothScheme X.hom s ⟶ smoothScheme Y.hom t)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The specified crystalline
comparison on an intersection, followed through to the actual D-linear
resolution, viewed over the Habiro ring. -/
def fibre {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (hg : Smooth g)
    (U : FiniteAffines (smoothScheme g hg).obj) (i : U.intersections) :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology
      (smoothSpec.obj (op ((rings (smoothScheme g hg) U).obj i)))) ≅
    (Q).obj (((presentation N (smoothScheme g hg) U).underlying.val).obj i) :=
  have hi := presentation_quasi N (smoothScheme g hg) U i
  completedCrisAffineIso _ ≪≫ fibreIso _ _ (smooth_structureMap g hg U i) ≪≫
    @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hi)

/-- The affine comparison on the resolved D-linear diagram commutes with substitution. -/
theorem fibre_natural (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y)
    {V : FiniteAffines (smoothScheme X.hom s).obj}
    {U : FiniteAffines (smoothScheme Y.hom t).obj} (r : Refinement V U f.left) (i : V.intersections) :
    crisPullback ((r.ringMap smMap(s, t, f)).app i) ≫ (fibre X.hom s V i).hom =
      (fibre Y.hom t U (r.reindex.obj i)).hom ≫
        (Q).map ((Rcx(N)).map ((substitutionD N smMap(s, t, f) r).app i)) := by
  have h := congrArg (Rcx(N) ⋙ Q).map (substitutionD_unit N smMap(s, t, f) r i)
  rw [Functor.map_comp, Functor.map_comp] at h
  have hn := fibreIso_natural ((r.ringMap smMap(s, t, f)).app i) _ (smooth_structureMap Y.hom t U _)
    _ (smooth_structureMap X.hom s V i)
  exact compose_square (completedCrisAffineIso_natural ((r.ringMap smMap(s, t, f)).app i))
    (compose_square hn h.symm)

end Fibre
end CoverDiagram

end Masullo.Complete.BettiLattices
