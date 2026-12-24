module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Labels

/-!
# Simultaneous period and small q-envelope nerves

The maps of the two cosimplicial diagrams are the actual substitutions.
We use the block comparison to check their compatibility before
normalization, and identify the restriction on derived sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.PeriodLabels.System

open CategoryTheory Limits Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open scoped Simplicial NormedField Valued
attribute [local instance] HasDerivedCategory.standard

variable {I : Type} [PartialOrder I] (P : System I)

section ChartMaps

private theorem chart_ext {D E : Chart} (f g : PresentationMap D.pres.toAmbient D.pres.J E.pres.toAmbient E.pres.J)
    (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have hh : f = g := PreLambdaHom.ext (RingHom.congr_fun h)
      subst g
      rfl

private theorem chart_comp {D E F : Chart} (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).toRingHom = g.toRingHom.comp f.toRingHom := by
  apply RingHom.ext
  intro x
  change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply, RingHom.comp_apply]

private theorem chart_id (D : Chart) : (PresentationMap.id D.pres.toAmbient D.pres.J).toRingHom = RingHom.id _ := by
  apply RingHom.ext
  intro x
  change PreLambdaHom.id _ x = x
  rw [PreLambdaHom.coe_id, id_eq]

variable {i j k : I}

/-- Each special-fibre map is induced by a single renaming of labels. -/
theorem compatible (f : i ⟶ j) (a : Fin (P.B i).l) :
    ((P.B j).φ.symm.toRingHom.comp ((P.map f).hom.hom.comp (P.B i).φ.toRingHom))
      (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X a))) =
      Ideal.Quotient.mk _ ((P.B j).V.ε (MvPolynomial.X (P.label f a))) :=
  (congrArg (P.B j).φ.symm (P.value f a)).trans ((P.B j).φ.symm_apply_apply _)

/-- The block substitution, in every simplex degree. -/
@[expose] def substitute (f : i ⟶ j) : cech (P.B i).q ⟶ cech (P.B j).q :=
  ToricNerve.substitution (P.B i).q (P.B j).q _ (P.label f) (P.compatible f)

/-- Relabelling by the identity fixes each block. -/
theorem substitute_id (i : I) : P.substitute (𝟙 i) = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply chart_ext (D := (cech (P.B i).q).obj m) (E := (cech (P.B i).q).obj m)
  have hr : relabel (P.label (𝟙 i)) m.len = id := by
    rw [P.label_id]
    funext a
    exact finProdFinEquiv.apply_symm_apply a
  refine Eq.trans ?_ (chart_id ((cech (P.B i).q).obj m)).symm
  erw [onBlock_map (P.B i).q (P.B i).q _ _ (P.compatible (𝟙 i)), hr, MvPolynomial.rename_id]
  rfl

/-- Relabelling twice acts by the composite substitution in every block. -/
theorem substitute_comp (f : i ⟶ j) (g : j ⟶ k) :
    P.substitute (f ≫ g) = P.substitute f ≫ P.substitute g := by
  apply NatTrans.ext
  funext m
  apply chart_ext (D := (cech (P.B i).q).obj m) (E := (cech (P.B k).q).obj m)
  have hr : relabel (P.label (f ≫ g)) m.len =
      relabel (P.label g) m.len ∘ relabel (P.label f) m.len := by
    rw [P.label_comp]
    funext a
    simp only [relabel, Function.comp_apply, Equiv.symm_apply_apply]
  rw [NatTrans.comp_app, chart_comp]
  unfold substitute
  erw [onBlock_map, onBlock_map, onBlock_map, hr]
  exact congrArg AlgHom.toRingHom (MvPolynomial.rename_comp_rename _ _).symm

/-- Paper: Complete I.3.5.3.1, p. 102. The entire labelled Čech diagram,
before applying the period functor or taking normalized cochains. -/
@[expose] def charts : I ⥤ CosimplicialObject Chart where
  obj i := cech (P.B i).q
  map := P.substitute
  map_id := P.substitute_id
  map_comp := P.substitute_comp

end ChartMaps

section Nerves

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "A" => period p c.C c.ε c.roots

local instance nervesNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance nervesComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- The diagram of cosimplicial period algebras. -/
@[expose] def periodNerves : I ⥤ CosimplicialObject (CommAlgCat.{0} (b).ring) :=
  P.charts ⋙ (Functor.whiskeringRight _ _ _).obj A

/-- The presentation of the completed target at each index. -/
@[expose] def presentation (i : I) : QPresentation b (P.B i).A :=
  present c (P.B i).q (P.B i).A (P.B i).φ

/-- Transport the chosen labels using the universal maps of small envelopes. -/
@[expose] def smallMap {i j : I} (f : i ⟶ j) :
    smallNerve b (P.B i).A (P.presentation c i) ⟶
      smallNerve b (P.B j).A (P.presentation c j) :=
  smallNerveSubstitution (t := P.presentation c i) (s := P.presentation c j)
    (P.map f) (P.label f) (present_coord_map c (P.B i).q (P.B i).A (P.B i).φ
      (P.B j).q (P.B j).φ (P.map f) (P.label f) (P.compatible f))

/-- Comparison of the two nerves on the specified presentations. -/
def block (i : I) :
    (P.periodNerves c).obj i ≅ smallNerve b (P.B i).A (P.presentation c i) :=
  blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ

theorem block_natural {i j : I} (f : i ⟶ j) :
    (P.periodNerves c).map f ≫ (P.block c j).hom = (P.block c i).hom ≫ P.smallMap c f :=
  blockNerveIso_substitution c (P.B i).q (P.B i).A (P.B i).φ
    (P.B j).q (P.B j).φ (P.map f) (P.label f) (P.compatible f)

/-- Paper: BS Remark 16.16, p. 113. The actual cosimplicial small
envelopes with their maps, assembled before taking any derived limit. -/
def smallNerves : I ⥤ CosimplicialObject (CommAlgCat.{0} (b).ring) where
  obj i := smallNerve b (P.B i).A (P.presentation c i)
  map := P.smallMap c
  map_id i := by
    apply (cancel_epi (P.block c i).hom).mp
    rw [← P.block_natural, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp {i j k} f g := by
    apply (cancel_epi (P.block c i).hom).mp
    rw [← P.block_natural, CategoryTheory.Functor.map_comp, Category.assoc, P.block_natural,
      ← Category.assoc, P.block_natural, Category.assoc]


/-- Forgetting the points preserves the identity substitution. -/
theorem smallMap_id (i : I) : P.smallMap c (𝟙 i) = 𝟙 _ :=
  (P.smallNerves c).map_id i

/-- The underlying algebra maps remember the composite substitution. -/
theorem smallMap_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    P.smallMap c (f ≫ g) = P.smallMap c f ≫ P.smallMap c g :=
  (P.smallNerves c).map_comp f g

/-- Strict comparison in the category of diagrams of cosimplicial algebras. -/
def nervesIso : P.periodNerves c ≅ P.smallNerves c :=
  NatIso.ofComponents (P.block c) (fun f => P.block_natural c f)

/-- Paper: Complete I.3.5.3.1, p. 102. Normalized cochains of the period
envelopes, still a strict diagram of complexes. -/
@[expose] def normalized : I ⥤ CochainComplex (ModuleCat.{0} (b).ring) ℕ :=
  P.charts ⋙ periodCochains p c.C c.ε c.roots

/-- Normalization preserves the block comparison on the whole diagram. -/
def normalizedIso :
    P.normalized c ≅ P.smallNerves c ⋙
      (Functor.whiskeringRight _ _ _).obj (modules (b).ring) ⋙
        Hab.PeriodNormalization.moduleNormalization (b).ring :=
  Functor.isoWhiskerRight (P.nervesIso c)
    ((Functor.whiskeringRight _ _ _).obj (modules (b).ring) ⋙
      Hab.PeriodNormalization.moduleNormalization (b).ring)

/-- The comparison with the derived limit of each small nerve uses
the specified normalization of the original block comparison. -/
def normalizedTotal :
    P.normalized c ⋙ liftComplex (b).ring ≅ P.smallNerves c ⋙ nerveTotalFunctor (b).ring :=
  NatIso.ofComponents (fun i => labelledN c (P.B i).q (P.B i).A (P.B i).φ)
    (fun {i j} f => labelledN_substitution c (P.B i).q (P.B i).A (P.B i).φ
      (P.B j).q (P.B j).φ (P.map f) (P.label f) (P.compatible f))

/-- The restriction to small envelopes. The comparison with the full
site supplied by BS Remark 16.16 enters at this step. -/
def restriction : P.rings ⋙ qSections b ≅ P.smallNerves c ⋙ nerveTotalFunctor (b).ring :=
  NatIso.ofComponents
    (fun i => @asIso _ _ _ _ _ (smallRes_isIso_period c (P.B i).A (P.presentation c i)))
    (fun {i j} f => smallRes_substitution (t := P.presentation c i) (s := P.presentation c j)
      (P.map f) (P.label f) (present_coord_map c (P.B i).q (P.B i).A (P.B i).φ
        (P.B j).q (P.B j).φ (P.map f) (P.label f) (P.compatible f)))

/-- After evaluating at any chart this square is the affine comparison
of Taylor sections with the q-crystalline site. -/
theorem restriction_square (i : I) :
    (taylorQ c).hom.app (P.B i).A ≫ (P.restriction c).hom.app i =
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (P.normalizedTotal c).hom.app i :=
  taylorQ_restrict c (P.B i)

/-- Pointwise value of `smallNerves` at an index `i`. -/
theorem smallNerves_obj (i : I) :
    (P.smallNerves c).obj i = smallNerve b (P.B i).A (P.presentation c i) := by
  rfl

/-- Pointwise defining formula of `normalizedTotal` at an index `i`. -/
theorem normalizedTotal_hom_app (i : I) :
    (P.normalizedTotal c).hom.app i ≫
        (nerveTotalFunctor (b).ring).map (eqToHom (P.smallNerves_obj c i)) =
      (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
  change (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
      (nerveTotalFunctor (b).ring).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- Pointwise defining formula of `restriction` at an index `i`. -/
theorem restriction_hom_app (i : I) :
    (P.restriction c).hom.app i ≫
        (nerveTotalFunctor (b).ring).map (eqToHom (P.smallNerves_obj c i)) =
      smallRes (.period c) (P.B i).A (P.presentation c i) := by
  change smallRes (.period c) (P.B i).A (P.presentation c i) ≫
      (nerveTotalFunctor (b).ring).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- Defining formula of `block` (additive, task 2464). -/
theorem block_eq (i : I) : P.block c i = blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ := by rfl

/-- Components of `nervesIso` (additive, task 2464). -/
theorem nervesIso_hom_app (i : I) :
    (P.nervesIso c).hom.app i ≫ eqToHom (P.smallNerves_obj c i) = (P.block c i).hom := by
  exact Category.comp_id _

/-- Components of `normalizedIso` (additive, task 2464). -/
theorem normalizedIso_hom_app (i : I) :
    (P.normalizedIso c).hom.app i =
      ((Functor.whiskeringRight _ _ _).obj (modules (b).ring) ⋙
        Hab.PeriodNormalization.moduleNormalization (b).ring).map ((P.nervesIso c).hom.app i) := by
  rfl

end Nerves
end Masullo.Foundations.PrismaticSite.PeriodLabels.System
