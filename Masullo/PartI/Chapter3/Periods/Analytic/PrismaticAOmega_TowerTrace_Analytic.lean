module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Stages

/-!
# Integral transfers on the analytic étale site

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry

open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite AnalyticEtale

section Coordinates

-- The coordinate identifications in KummerNerveIdentification_Charts are private.
-- Here both charts can vary and the arrow need not be a Kummer transition.
private def presIso (A : TateChart.{0}) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) :
    globalFunctions.obj (op (ofPresentation A.pair P h (A.sheaf.isSheaf P h))) ≅
      CommRingCat.of A.R :=
  (forget₂ TopCommRingCat CommRingCat).mapIso (presentationLimitPreAdicSpaceTopIso P
    A.pair.plus A.pair.isRingOfIntegralElements.isPowerBounded_of_mem h)

private theorem presNat (A B : TateChart.{0}) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) (Q : PairOfDefinition B.R)
    (k : Q.ringOfDefinition ≤ B.pair.plus) (φ : Pair.Hom A.pair B.pair) :
    globalFunctions.map (comapOfPresentation A.pair P h (A.sheaf.isSheaf P h)
      B.pair Q k (B.sheaf.isSheaf Q k) φ).op ≫ (presIso B Q k).hom =
        (presIso A P h).hom ≫ CommRingCat.ofHom φ.toRingHom := by
  apply (cancel_epi (presIso A P h).inv).mp
  rw [Iso.inv_hom_id_assoc]
  have e := congrArg Pair.Hom.toRingHom
    (presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap
      P Q A.pair B.pair h k (B.sheaf.isSheaf Q k) φ)
  rw [presentationLimitHomPairHom_toRingHom, presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitAppTop_eq_appTop_comp] at e
  apply CommRingCat.hom_ext
  change _ = φ.toRingHom
  simp only [globalFunctions, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    Quiver.Hom.unop_op, comapOfPresentation_hom]
  exact e

/-- The actual sections of a complete Tate chart, identified with the chart ring. -/
private def sectionCoordinates (A : TateChart.{0}) :
    globalFunctions.obj (op A.space) ≅ CommRingCat.of A.R :=
  globalFunctions.mapIso (ofPairIsoOfPresentation A.pair A.sheaf
    A.sheaf.exists_compatible_isSheaf.choose A.sheaf.exists_compatible_isSheaf.choose_spec.1).symm.op ≪≫
    presIso A A.sheaf.exists_compatible_isSheaf.choose A.sheaf.exists_compatible_isSheaf.choose_spec.1

private theorem sectionCoordinates_naturality {A B : TateChart.{0}} (φ : Pair.Hom A.pair B.pair) :
    globalFunctions.map (comapOfPair A.sheaf B.sheaf φ).op ≫ (sectionCoordinates B).hom =
      (sectionCoordinates A).hom ≫ CommRingCat.ofHom φ.toRingHom := by
  let P := A.sheaf.exists_compatible_isSheaf.choose
  let Q := B.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  have k : Q.ringOfDefinition ≤ B.pair.plus := B.sheaf.exists_compatible_isSheaf.choose_spec.1
  change _ ≫ globalFunctions.map (ofPairIsoOfPresentation B.pair B.sheaf Q k).inv.op ≫
      (presIso B Q k).hom =
    (globalFunctions.map (ofPairIsoOfPresentation A.pair A.sheaf P h).inv.op ≫
      (presIso A P h).hom) ≫ _
  rw [Category.assoc, ← presNat A B P h Q k]
  erw [← globalFunctions.map_comp_assoc, ← globalFunctions.map_comp_assoc,
    ← op_comp, ← op_comp, comapOfPresentation_ofPairIsoOfPresentation_inv]

private theorem chart_mem (A : TateChart.{0}) (x : globalFunctions.obj (op A.space)) :
    (sectionCoordinates A).hom x ∈ A.pair.plus ↔ x ∈ A.space.obj.plusSubring ⊤ := by
  let T := A.sheaf.exists_compatible_isSheaf.choose
  have h : T.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  let e := ofPairIsoOfPresentation A.pair A.sheaf T h
  let y := globalFunctions.map e.inv.op x
  let w := A.pair.isRingOfIntegralElements
  have := w.isIntegrallyClosedIn
  change (presIso A T h).hom y ∈ A.pair.plus ↔ _
  constructor
  · intro hx
    have z := presentationLimitAppTop_mem_plus T A.pair.plus w.isPowerBounded_of_mem h
      (𝟙 _) hx
    rw [presentationLimitAppTop_id] at z
    have hy : (presIso A T h).inv ((presIso A T h).hom y) ∈
        (ofPresentation A.pair T h (A.sheaf.isSheaf T h)).obj.plusSubring ⊤ := z
    rw [← ConcreteCategory.comp_apply, ConcreteCategory.congr_hom (presIso A T h).hom_inv_id y,
      ConcreteCategory.id_apply] at hy
    have ht : globalFunctions.map e.hom.op (globalFunctions.map e.inv.op x) ∈
        A.space.obj.plusSubring ⊤ := e.hom.hom.appTop_mem_plusSubring hy
    have heq : globalFunctions.map e.hom.op (globalFunctions.map e.inv.op x) = x :=
      ConcreteCategory.congr_hom (globalFunctions.mapIso e.symm.op).hom_inv_id x
    exact heq ▸ ht
  · intro hx
    exact presentationLimitPreAdicSpaceTopIso_hom_mem T A.pair.plus w.isPowerBounded_of_mem h
      w.isOpen (e.inv.hom.appTop_mem_plusSubring hx)

variable {A B : TateChart.{0}} {X Y : AdicSpace.{0}}

/-- The embedding of integral sections into the generic ring of any chosen chart. -/
def place (a : A.space ≅ X) : adicPlus.obj (op X) →+* A.R :=
  (sectionCoordinates A).hom.hom.comp ((A.space.obj.plusSubring ⊤).subtype.comp
    (adicPlus.map a.hom.op).hom)

theorem place_mem (a : A.space ≅ X) (z : adicPlus.obj (op X)) :
    place a z ∈ A.pair.plus :=
  (chart_mem A _).mpr (show A.space.obj.plusSubring ⊤ from adicPlus.map a.hom.op z).property

theorem place_inj (a : A.space ≅ X) : Function.Injective (place a) := by
  intro z w h
  apply (ConcreteCategory.bijective_of_isIso (adicPlus.map a.hom.op)).injective
  exact Subtype.ext ((ConcreteCategory.bijective_of_isIso (sectionCoordinates A).hom).injective h)

theorem place_surj (a : A.space ≅ X) (x : A.R) (hx : x ∈ A.pair.plus) :
    ∃ z, place a z = x := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (sectionCoordinates A).hom).surjective x
  let t : A.space.obj.plusSubring ⊤ := ⟨y, (chart_mem A _).mp hx⟩
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (adicPlus.map a.hom.op)).surjective t
  refine ⟨z, ?_⟩
  exact congrArg (fun u : A.space.obj.plusSubring ⊤ => (sectionCoordinates A).hom u.val) hz

private theorem place_chart (f : B.space ⟶ A.space) (z : adicPlus.obj (op A.space)) :
    place (Iso.refl B.space) (adicPlus.map f.op z) =
      coord f (place (Iso.refl A.space) z) := by
  have h := sectionCoordinates_naturality (A := A) (B := B) (ofPairHomEquiv A.sheaf B.sheaf f)
  erw [comapOfPair_ofPairHomEquiv] at h
  have hi {T : TateChart.{0}} (y : adicPlus.obj (op T.space)) :
      place (Iso.refl T.space) y = (sectionCoordinates T).hom
        (show T.space.obj.plusSubring ⊤ from y).val := by
    unfold place
    erw [Iso.refl_hom, op_id, adicPlus.map_id]
    rfl
  erw [hi, hi, adicPlus_val f (show A.space.obj.plusSubring ⊤ from z)]
  exact ConcreteCategory.congr_hom h (show A.space.obj.plusSubring ⊤ from z).val

theorem place_map (a : A.space ≅ X) (b : B.space ≅ Y)
    (f : Y ⟶ X) (g : B.space ⟶ A.space) (h : g ≫ a.hom = b.hom ≫ f)
    (z : adicPlus.obj (op X)) :
    place b (adicPlus.map f.op z) = coord g (place a z) := by
  have hi {T : TateChart.{0}} {W : AdicSpace.{0}} (e : T.space ≅ W) (y : adicPlus.obj (op W)) :
      place e y = place (Iso.refl T.space) (adicPlus.map e.hom.op y) := by
    unfold place
    erw [Iso.refl_hom, op_id, adicPlus.map_id]
    rfl
  rw [hi b, hi a, ← place_chart, ← adicPlus.map_comp_apply, ← adicPlus.map_comp_apply,
    ← op_comp, ← op_comp, h]

end Coordinates

section Maps

variable {X Y Z W : AdicSpace.{0}} {f : Y ⟶ X} {q : W ⟶ Z}

private structure ChartMap (f : Y ⟶ X) where
  A : TateChart.{0}
  B : TateChart.{0}
  a : A.space ≅ X
  b : B.space ≅ Y
  g : B.space ⟶ A.space
  strong : IsStronglyNoetherian A.R
  fin : FiniteChart g
  comm : g ≫ a.hom = b.hom ≫ f

private theorem chartsExist (hf : AffinoidFiniteEtale f) (hx : Affinoid X) :
    Nonempty (ChartMap f) := by
  obtain ⟨A, ha, ⟨a⟩⟩ := hx
  obtain ⟨B, g, b, sq, hg⟩ := hf A ha a.hom
  have := sq.isIso_snd_of_isIso
  exact ⟨⟨A, B, a, asIso b, g, ha, hg, sq.w⟩⟩

private theorem liftTrace (c : ChartMap f) :
    ∃ F : adicPlus.obj (op Y) →+ adicPlus.obj (op X),
      ∀ z, place c.a (F z) = chartTrace c.fin (place c.b z) := by
  choose F h using fun z => place_surj c.a _ (chartTrace_mem c.fin (place_mem c.b z))
  refine ⟨AddMonoidHom.mk' F ?_, h⟩
  intro z w
  apply place_inj c.a
  rw [h, map_add (place c.a), h, h, map_add (place c.b), map_add]

private def direct (c : ChartMap f) : adicPlus.obj (op Y) →+ adicPlus.obj (op X) :=
  (liftTrace c).choose

private theorem direct_place (c : ChartMap f) (z : adicPlus.obj (op Y)) :
    place c.a (direct c z) = chartTrace c.fin (place c.b z) :=
  (liftTrace c).choose_spec z

private theorem direct_proj (c : ChartMap f) (z : adicPlus.obj (op Y)) (w : adicPlus.obj (op X)) :
    direct c (z * adicPlus.map f.op w) = direct c z * w := by
  apply place_inj c.a
  rw [direct_place, map_mul (place c.a), map_mul (place c.b), direct_place, place_map c.a c.b f c.g c.comm,
    chartTrace_proj]

private theorem direct_change (c : ChartMap f) (e : ChartMap q)
    {l : W ⟶ Y} {g : Z ⟶ X} (sq : IsPullback l q f g) (z : adicPlus.obj (op Y)) :
    direct e (adicPlus.map l.op z) = adicPlus.map g.op (direct c z) := by
  let u := e.b.hom ≫ l ≫ c.b.inv
  let v := e.a.hom ≫ g ≫ c.a.inv
  have hu : u ≫ c.b.hom = e.b.hom ≫ l := by simp only [u, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv : v ≫ c.a.hom = e.a.hom ≫ g := by simp only [v, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : IsPullback u e.g c.g v :=
    sq.of_iso e.b.symm c.b.symm e.a.symm c.a.symm
      (by simp only [u, Iso.symm_hom, Iso.inv_hom_id_assoc])
      (by rw [Iso.symm_hom, Iso.symm_hom, ← cancel_mono e.a.hom, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, Category.assoc, e.comm, Iso.inv_hom_id_assoc])
      (by rw [Iso.symm_hom, Iso.symm_hom, ← cancel_mono c.a.hom, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, Category.assoc, c.comm, Iso.inv_hom_id_assoc])
      (by simp only [v, Iso.symm_hom, Iso.inv_hom_id_assoc])
  have := e.strong
  apply place_inj e.a
  rw [direct_place, place_map c.a e.a g v hv, direct_place, place_map c.b e.b l u hu]
  exact chartTrace_change h.flip c.fin e.fin _

end Maps

section Analytic

variable {X : AdicSpace.{0}}

private def chosen (hX : X.IsLocallyNoetherianAnalytic) {V U : AnalyticEtale X} (f : V ⟶ U)
    (hf : (ProEtale.analyticData X hX).transition f) (hu : U ∈ affinoids X) :
    ChartMap ((toAdic X).map f) :=
  (chartsExist hf.1 hu).some

/-- Ordinary transfers on the actual integral analytic presheaf, computed by
finite projective traces in affinoid coordinates. -/
def ordinary (hX : X.IsLocallyNoetherianAnalytic) :
    Transfers (ProEtale.analyticData X hX) (analyticPlus X) (affinoids X) where
  tr f hf hu := direct (chosen hX f hf hu)
  proj f hf hu z w := direct_proj (chosen hX f hf hu) z w
  change := by
    intro W Z V U l q f g sq hf hu hq hz z
    have := toAdic_preservesPullbacks hX
    exact direct_change (chosen hX f hf hu) (chosen hX q hq hz) (sq.map (toAdic X)) z

/-- Compute the ordinary integral transfer in any compatible affinoid presentations.
The source is required to be the entire finite inverse image. -/
theorem ordinary_in_chart (hX : X.IsLocallyNoetherianAnalytic) {U V : AnalyticEtale X}
    (f : V ⟶ U) (hf : (ProEtale.analyticData X hX).transition f) (hu : U ∈ affinoids X)
    {A B : TateChart.{0}} (a : A.space ≅ (toAdic X).obj U)
    (b : B.space ≅ (toAdic X).obj V) (g : B.space ⟶ A.space)
    (ha : IsStronglyNoetherian A.R) (hg : FiniteChart g) (he : g ≫ a.hom = b.hom ≫ (toAdic X).map f)
    (z : (analyticPlus X).obj (op V)) :
    place a ((ordinary hX).tr f hf hu z) = chartTrace hg (place b z) := by
  let c : ChartMap ((toAdic X).map f) := ⟨A, B, a, b, g, ha, hg, he⟩
  have e := direct_change c (chosen hX f hf hu) (IsPullback.of_id_fst (f := (toAdic X).map f)) z
  erw [op_id, adicPlus.map_id, ConcreteCategory.id_apply, op_id, adicPlus.map_id,
    ConcreteCategory.id_apply] at e
  exact (congrArg (place a) e).trans (direct_place c z)

/-- A fixed degree can be checked on any presentation of the ordinary arrow. -/
@[expose] def Degree {U V : AnalyticEtale X} (f : V ⟶ U) (n : ℕ) : Prop :=
  ∃ (A B : TateChart.{0}) (a : A.space ≅ (toAdic X).obj U)
    (b : B.space ≅ (toAdic X).obj V) (g : B.space ⟶ A.space),
    IsStronglyNoetherian A.R ∧ FiniteChart g ∧ g ≫ a.hom = b.hom ≫ (toAdic X).map f ∧
      (letI := (coord g).toAlgebra
       Module.rankAtStalk (R := A.R) B.R = n)

/-- No division by the degree. -/
theorem ordinary_one (hX : X.IsLocallyNoetherianAnalytic) {U V : AnalyticEtale X} (f : V ⟶ U)
    (hf : (ProEtale.analyticData X hX).transition f) (hu : U ∈ affinoids X)
    {n : ℕ} (h : Degree f n) : (ordinary hX).tr f hf hu 1 = n := by
  obtain ⟨A, B, a, b, g, ha, hg, he, hn⟩ := h
  apply place_inj a
  erw [ordinary_in_chart hX f hf hu a b g ha hg he, map_one, map_natCast]
  exact chartTrace_one hg hn

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
