module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Descent
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingOnCofinalCoveringsLargeCoefficients
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Cech_Imports

/-!
# Čech cohomology on finite families

Paper: Scholze1, Lemma 3.16, p. 27. We take a common presentation of the
entire family. On each iterated fibre product the map from the filtered
colimit is the one induced by the projections. This identifies the
differentials as well as the individual groups.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Stacks.CechSite

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "Ab" => (AddCommGrpCat : Type 2)

section

variable (F : Sheaf (EtaleSite S) Ab)

local notation "P" => stagePresheaf S F
local notation "M" => Functor.obj (presheafToSheaf (ProEtaleSite S) Ab) (P)
local notation "η" => toSheafify (ProEtaleSite S) (P)

private def sectionsIso (G : Geometry S) : F.obj ≅ (ν S).op ⋙ (M).obj := by
  let α : F.obj ⟶ (ν S).op ⋙ (P) := (ν S).op.lanUnit.app F.obj
  have hi (X : Cᵒᵖ) : IsIso (α.app X) :=
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (ν S).op F.obj
      ((ν S).op.obj X)).isIso_hom_app
  exact NatIso.ofComponents (fun X =>
    (@asIso _ _ _ _ _ (hi X)) ≪≫ (@asIso _ _ _ _ _ (constant_isIso S F G X.unop)))
    (fun f => (α ≫ Functor.whiskerLeft (ν S).op η).naturality f)

variable {I : Type} [SmallCategory I] [IsCofiltered I]
  {T : I ⥤ (objects S).FullSubcategory} (c : Cone T)
  {B : I ⥤ C} (e : B ⋙ ν S ≅ T)

private def asStages (hc : IsLimit ((objects S).ι.mapCone c)) : Stages c.pt.obj I where
  F := B
  π := ((objects S).ι.mapCone c).π ≫ (Functor.isoWhiskerRight e.symm (objects S).ι).hom
  lim := (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerRight e.symm (objects S).ι)
    ((objects S).ι.mapCone c)).symm hc

private def stepIso (G : Geometry S) : B.op ⋙ F.obj ≅ T.op ⋙ (M).obj :=
  (Functor.isoWhiskerLeft B.op (sectionsIso S F G)) ≪≫
    Functor.isoWhiskerRight (NatIso.op e.symm) (M).obj

private theorem step_fac (G : Geometry S) (hc : IsLimit ((objects S).ι.mapCone c))
    (i : Iᵒᵖ) :
    fromStage S F (leg S (U := c.pt) (asStages S c e hc) i.unop) ≫ (η).app (op c.pt) =
      (stepIso S F e G).hom.app i ≫ (M).obj.map (c.π.app i.unop).op := by
  let a := c.π.app i.unop ≫ e.inv.app i.unop
  let α : F.obj ⟶ (ν S).op ⋙ (P) := (ν S).op.lanUnit.app F.obj
  change (α.app (B.op.obj i) ≫ (P).map a.op) ≫ (η).app _ =
    ((α.app (B.op.obj i) ≫ (η).app _) ≫ (M).obj.map (e.inv.app i.unop).op) ≫ _
  rw [Category.assoc, (η).naturality]
  dsimp only [a]
  erw [op_comp, Functor.map_comp, Category.assoc, Category.assoc]

private def sectionsColimit (G : Geometry S) (hc : IsLimit ((objects S).ι.mapCone c))
    (hU : (ProEtaleSite S).IsQuasiCompactObject c.pt)
    (hT : ∀ i, (ν S).essImage (T.obj i)) :
    IsColimit (((M).obj ⋙ forget Ab).mapCocone c.op) := by
  let e := Functor.essImage.liftFunctorCompIso T (ν S) hT
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Ab) :=
    preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 0} _
  refine isColimitOfPreserves (forget Ab) (c := (M).obj.mapCocone c.op) ?_
  refine IsColimit.precomposeHomEquiv (stepIso S F e G) _ ?_
  refine IsColimit.ofIsoColimit (stageColimit S (U := c.pt) (asStages S c e hc) F)
    (Cocone.ext (@asIso _ _ _ _ _ (qc_isIso S F G hU)) ?_)
  exact step_fac S F c e G hc

end

section

variable {U V W : (objects S).FullSubcategory}

/-- Pullbacks along covering maps are calculated in the ambient pro-category. -/
theorem covering_pullback (G : Geometry S) (f : V ⟶ U) (g : W ⟶ U)
    (h : IsProEtale S f.hom) :
    HasPullback f g ∧ PreservesLimit (cospan f g) (objects S).ι := by
  let Z : D := ⟨_, G.products.closure.mem S _
    ((IsProEtale S).pullback_snd f.hom g.hom h) W.property⟩
  let p : Z ⟶ V := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let q : Z ⟶ W := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  have sq : IsPullback ((objects S).ι.map p) ((objects S).ι.map q)
      ((objects S).ι.map f) ((objects S).ι.map g) := IsPullback.of_hasPullback f.hom g.hom
  have r : IsPullback p q f g := IsPullback.of_map (objects S).ι ((objects S).hom_ext sq.w) sq
  exact ⟨r.hasPullback, preservesLimit_of_preserves_limit_cone r.isLimit
    ((isLimitMapConePullbackConeEquiv _ r.w).symm sq.isLimit)⟩

variable (E : PreZeroHypercover.{1} U)

/-- Nonempty Čech products exist for families of eligible maps. -/
theorem hasProducts (G : Geometry S) (he : ∀ i, IsProEtale S (E.f i).hom)
    (n : ℕ) (t : Fin (n + 1) → E.I₀) : HasProduct (fun a => Over.mk (E.f (t a))) :=
  Stacks.Sites.hasProduct_fibreProducts E (fun i _ g =>
    (covering_pullback S G _ g (he i)).1) n t

private theorem preservesProducts (G : Geometry S) (he : ∀ i, IsProEtale S (E.f i).hom)
    (n : ℕ) (t : Fin (n + 1) → E.I₀) :
    PreservesLimit (Discrete.functor fun a => Over.mk (E.f (t a))) (Over.post (objects S).ι) :=
  Stacks.Sites.preservesLimit_fibreProducts_overPost _ E
    (fun i _ g => (covering_pullback S G _ g (he i)).1)
    (fun i _ g => (covering_pullback S G _ g (he i)).2) n t

end

section

variable {V : C} (E : PreZeroHypercover.{1} V)

private theorem constantEligible (G : Geometry S) (i : (E.map (ν S)).I₀) :
    IsProEtale S ((E.map (ν S)).f i).hom :=
  const_isProEtale S (G.etale (E.f i))

variable [∀ (n : ℕ) (t : Fin (n + 1) → (E.map (ν S)).I₀),
  HasProduct (fun a => Over.mk ((E.map (ν S)).f (t a)))]

private theorem productComparison (n : ℕ) (t : Fin (n + 1) → E.I₀) :
    IsIso (cechProductMapOfFunctor (ν S) E n t) := by
  have := Stacks.Sites.preservesLimit_fibreProducts_overPost (ν S) E
    (fun _ _ _ => inferInstance) (fun _ _ _ => inferInstance) n t
  exact isIso_cechProductMapOfFunctor _ _ n t

private theorem productConstant (n : ℕ) (t : Fin (n + 1) → (E.map (ν S)).I₀) :
    (ν S).essImage (∏ᶜ fun a => Over.mk ((E.map (ν S)).f (t a))).left := by
  have := productComparison S E n t
  have := isIso_cechProductMapOfFunctor_left (ν S) E n t
  exact ⟨(∏ᶜ fun a => Over.mk (E.f (t a))).left,
    ⟨asIso (cechProductMapOfFunctor (ν S) E n t).left⟩⟩

private theorem constantVanishing (G : Geometry S) (F : Sheaf (EtaleSite S) Ab) [Injective F]
    (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology (E.map (ν S))
      ((presheafToSheaf (ProEtaleSite S) Ab).obj (stagePresheaf S F)).obj p) := by
  refine IsZero.of_iso ?_ (cechCohomologyIsoOfFunctor (ν S) E _ (productComparison S E) p)
  exact IsZero.of_iso (injective_sheaf_cechCohomology_isZero.{1,1,0,1} E F p hp)
    ((HomologicalComplex.homologyFunctor _ _ p).mapIso
      ((Stacks.CechSite.cechComplexFunctor E).mapIso (sectionsIso S F G))).symm

end

section

variable {I : Type} [SmallCategory I] {U : (objects S).FullSubcategory}

private def projections (A : Stages U.obj I) :
    (Functor.const I).obj U ⟶ A.F ⋙ ν S where
  app i := leg S A i
  naturality _ _ f := (Category.id_comp _).trans (leg_comp S A f).symm

variable (E : PreZeroHypercover.{1} U) (B : Stages U.obj I)
    (A : ∀ i, Stages (E.X i).obj I) (d : ∀ i, (A i).F ⟶ B.F)

private def ordinaryFamily (j : I) : PreZeroHypercover.{1} (B.F.obj j) :=
  ⟨E.I₀, fun i => (A i).F.obj j, fun i => (d i).app j⟩

variable [IsCofiltered I] [Finite E.I₀]
  [∀ (n : ℕ) (t : Fin (n + 1) → E.I₀), HasProduct (fun a => Over.mk (E.f (t a)))]

local notation "J" => ProEtaleSite S

private theorem alignedVanishing (G : Geometry S) (F : Sheaf (EtaleSite S) Ab)
    [Injective F] (he : ∀ i, IsProEtale S (E.f i).hom)
    (hd : ∀ i, (A i).Represents B (E.f i).hom (d i))
    (hq : ∀ (n : ℕ) (t : Fin (n + 1) → E.I₀),
      (J).IsQuasiCompactObject (∏ᶜ fun a => Over.mk (E.f (t a))).left) (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology E ((presheafToSheaf (J) Ab).obj (stagePresheaf S F)).obj p) := by
  let L := B.F ⋙ ν S
  let M (i : E.I₀) := (A i).F ⋙ ν S
  let m (i : E.I₀) : M i ⟶ L := Functor.whiskerRight (d i) (ν S)
  let π := fun i => projections S (A i)
  let πB := projections S B
  have hπ (i : E.I₀) (j : I) : (π i).app j ≫ (m i).app j = E.f i ≫ πB.app j :=
    (map_leg S (hd i) j).symm
  let E₀ := ordinaryFamily S E B A d
  have he' (j : I) : ∀ i, IsProEtale S ((stageFamily E L M m j).f i).hom :=
    constantEligible S (E₀ j) G
  have (j : I) (n : ℕ) (t : Fin (n + 1) → (stageFamily E L M m j).I₀) :
      HasProduct (fun a => Over.mk ((stageFamily E L M m j).f (t a))) :=
    hasProducts S _ G (he' j) n t
  have hp' (j : I) (n : ℕ) (t : Fin (n + 1) → ((E₀ j).map (ν S)).I₀) :
      HasProduct (fun a => Over.mk (((E₀ j).map (ν S)).f (t a))) :=
    hasProducts S _ G (he' j) n t
  refine isZero_cechCohomology_of_isColimit E L M m πB π hπ _ (fun n t => ?_) p
    (fun j => constantVanishing S (E₀ j) G F p hp)
  have := preservesProducts S E G he
  have := fun j => preservesProducts S (stageFamily E L M m j) G (he' j)
  have hB : IsLimit ((objects S).ι.mapCone (Cone.mk U πB)) := B.lim
  have hM (i : E.I₀) : IsLimit ((objects S).ι.mapCone (Cone.mk (E.X i) (π i))) := (A i).lim
  exact sectionsColimit S F _ G
    (isLimitMapConeStageFibreProductCone E L M m πB π hπ (objects S).ι hB hM n t)
    (hq n t) (fun j => productConstant S (E₀ j) n t)

/-- Paper: Scholze1, Lemma 3.16, p. 27. Čech vanishing on a finite family
of pro-étale maps with quasi-compact nonempty finite fibre products. -/
theorem cech_vanishing (G : Geometry S) (F : Sheaf (EtaleSite S) Ab)
    [Injective F] (he : ∀ i, IsProEtale S (E.f i).hom)
    (hq : ∀ (n : ℕ) (t : Fin (n + 1) → E.I₀),
      (J).IsQuasiCompactObject (∏ᶜ fun a => Over.mk (E.f (t a))).left) (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology E ((inverseImage S).obj F).obj p) := by
  let e := (sheafToPresheaf (J) Ab).mapIso (inverseImageIsoSheafify S F)
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ p).mapIso
    ((Stacks.CechSite.cechComplexFunctor E).mapIso e))
  obtain ⟨K, _, _, R, T, a, _, ha⟩ := align_family S E.f
  exact alignedVanishing S E R T a G F he ha hq p hp

end

section

local notation "J" => ProEtaleSite S

/-- A finite pro-étale family in the specified collection of objects, with
all its nonempty finite fibre products in the same collection. -/
structure GoodFamily (G : Geometry S) (B : Set D) {U : D}
    (E : PreZeroHypercover.{1} U) : Prop where
  target : U ∈ B
  finite : Finite E.I₀
  eligible : ∀ i, IsProEtale S (E.f i).hom
  members : ∀ i, E.X i ∈ B
  products : letI := hasProducts S E G eligible
             ∀ (n : ℕ) (t : Fin (n + 1) → E.I₀),
               (∏ᶜ fun a => Over.mk (E.f (t a))).left ∈ B

/-- Geometric conditions on the objects used to test cohomology on the
pro-étale site. The refinement property is needed only over those objects. -/
structure Basis (G : Geometry S) (B : Set D) : Prop where
  qc : ∀ U ∈ B, (J).IsQuasiCompactObject U
  refine : ∀ U ∈ B, ∀ R ∈ (J) U, ∃ E : PreZeroHypercover.{1} U,
    E.sieve₀ ∈ (J) U ∧ GoodFamily S G B E ∧ E.sieve₀ ≤ R

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Scholze1, Lemma 3.16, p. 27. On a collection of quasi-compact
objects with cofinal finite covers closed under Čech products, the pullback
of an injective étale sheaf has vanishing higher cohomology. -/
theorem sections_vanishing (G : Geometry S) {B : Set D} (hB : Basis S G B)
    (F : Sheaf (EtaleSite S) Ab) [Injective F] (U : D) (hU : U ∈ B)
    (p : ℕ) (hp : 0 < p) :
    IsZero ((((sheafSections (J) Ab).obj (op U)).rightDerived p).obj ((inverseImage S).obj F)) := by
  let Cov := fun V : D =>
    {E : {E : PreZeroHypercover.{1} V // E.sieve₀ ∈ (J) V} | GoodFamily S G B E.val}
  refine isZero_rightDerived_sheafSections_of_cechCohomology_isZero.{1,1,0,1} (J) B Cov
    (fun E hE => hasProducts S E.val G hE.eligible)
    (fun E hE => ⟨hE.target, hE.members, hE.products⟩) ?_ _ ?_ U hU p hp
  · intro V hV R hR
    obtain ⟨E, he, h, hle⟩ := hB.refine V hV R hR
    exact ⟨⟨E, he⟩, h, hle⟩
  · intro V E hE q hq
    have := hE.finite
    have := hasProducts S E.val G hE.eligible
    exact cech_vanishing S E.val G F hE.eligible (fun n t => hB.qc _ (hE.products n t)) q hq

end

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
