module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.AffineRestriction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointwiseKan_Imports

/-! # Testing descent by sections at one object

A single injective replacement on the subcategory restricts to an injective
replacement over each object. Evaluating its pointwise right Kan extension
therefore computes the derived limit in the test for that object.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.AffineRestriction

open CategoryTheory Limits Opposite HomologicalComplex
variable {J A : Type 1} [Category.{0} J] [Category.{0} A] (i : A ⥤ J)
local notation "BMod" => (ModuleCat ℤ : Type 2)
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" => CochainComplex BMod ℤ
local notation "π(" j ")" => StructuredArrow.proj j i

attribute [local instance] ModuleCat.hasLimitsOfSize

private theorem int_ab5 : AB5 (ModuleCat.{1} ℤ) := ⟨fun D _ _ =>
  HasExactColimitsOfShape.domain_of_functor D (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})⟩

/- The projection from the category of arrows is a discrete opfibration.
Its left Kan extension is exact since each indexing category has a final
discrete subcategory. Compare the fibre argument of Stacks Tag 03F3. -/
section Fibres

variable (j : J) (a : A)

@[implicit_reducible]
private def fibre : Discrete (j ⟶ i.obj a) ⥤ CostructuredArrow π(j) a :=
  Discrete.functor fun x => CostructuredArrow.mk (Y := StructuredArrow.mk x) (𝟙 a)

private theorem component {d : CostructuredArrow π(j) a} {x : j ⟶ i.obj a}
    (f : d ⟶ (fibre i j a).obj ⟨x⟩) : f.left.right = d.hom :=
  (Category.comp_id f.left.right).symm.trans (CostructuredArrow.w f)

private theorem fibre_final : (fibre i j a).Final := by
  constructor
  intro d
  let p := d.left.hom ≫ i.map d.hom
  let z : StructuredArrow d (fibre i j a) :=
    StructuredArrow.mk (Y := Discrete.mk p)
      (CostructuredArrow.homMk (StructuredArrow.homMk d.hom rfl) (Category.comp_id _))
  refine isConnected_of_isInitial _ (x := z) ?_
  refine IsInitial.ofUniqueHom (fun w => ?_) (fun _ _ => StructuredArrow.hom_ext _ _
    (Subsingleton.elim _ _))
  obtain ⟨⟨⟨⟩⟩, ⟨x⟩, f⟩ := w
  have h : x = p :=
    (StructuredArrow.w f.left).symm.trans
      (congrArg (fun g => d.left.hom ≫ i.map g) (component i j a (x := x) f))
  subst x
  refine StructuredArrow.homMk (𝟙 _) ?_
  exact (Category.comp_id _).trans (CostructuredArrow.hom_ext _ _
    (StructuredArrow.hom_ext _ _ (component i j a (x := p) f).symm))

open _root_.Stacks.Sites.LocalizationShriek

private theorem on_arrows (I : A ⥤ BMod) (hi : Injective I) :
    Injective (π(j) ⋙ I) := by
  let P := π(j)
  have := int_ab5
  have : HasFiniteBiproducts BMod := Abelian.hasFiniteBiproducts
  have : AB4 BMod := AB4.of_AB5 _
  have : AB4OfSize.{0} BMod := AB4OfSize_shrink.{0, 1} _
  have (b : A) := fibre_final i j b
  have (Q : StructuredArrow j i ⥤ BMod) : P.HasPointwiseLeftKanExtension Q :=
    fun _ => inferInstance
  have : PreservesFiniteLimits (P.lan :
      (StructuredArrow j i ⥤ BMod) ⥤ (A ⥤ BMod)) := by
    apply preservesFiniteLimits_of_evaluation
    intro b
    have : HasExactColimitsOfShape (CostructuredArrow P b) BMod :=
      hasExactColimitsOfShape_of_final BMod (fibre i j b)
    have : PreservesFiniteLimits (colim (J := CostructuredArrow P b) (C := BMod)) :=
      HasExactColimitsOfShape.preservesFiniteLimits
    exact preservesFiniteLimits_of_natIso (lanCompEvaluationIsoColim (E := BMod) P b).symm
  exact (P.lanAdjunction BMod).map_injective I hi

end Fibres

section Local

private theorem local_of_kan {H : J ⥤ BMod} {I : A ⥤ BMod}
    (c : i ⋙ H ⟶ I) [IsIso c] [H.IsRightKanExtension c] (hi : Injective I) :
    LocalTerm i H where
  injective := Injective.of_iso (asIso c).symm hi
  restrict G := by
    let e := H.homEquivOfIsRightKanExtension c G
    constructor
    · intro f g hfg
      apply e.injective
      exact congrArg (· ≫ c) hfg
    · intro t
      refine ⟨e.symm (t ≫ c), (cancel_mono c).mp ?_⟩
      exact e.apply_symm_apply _

private theorem kan_terms {H : J ⥤ Cx} {I : A ⥤ Cx}
    (c : i ⋙ H ⟶ I) [IsIso c]
    (h : (Functor.RightExtension.mk H c).IsPointwiseRightKanExtension)
    (n : ℤ) (hi : Injective (I ⋙ HomologicalComplex.eval _ _ n)) :
    LocalTerm i (H ⋙ HomologicalComplex.eval _ _ n) := by
  let E := HomologicalComplex.eval BMod upZ n
  let b : i ⋙ H ⋙ E ⟶ I ⋙ E := Functor.whiskerRight c E
  have : IsIso b := inferInstanceAs (IsIso (Functor.whiskerRight c E))
  have h' : (Functor.RightExtension.mk (H ⋙ E) b).IsPointwiseRightKanExtension := by
    intro j
    refine IsLimit.ofIsoLimit (isLimitOfPreserves E (h j)) (Cone.ext (Iso.refl _) ?_)
    intro g
    exact (E.map_comp (H.map g.hom) (c.app g.right)).trans (Category.id_comp _).symm
  have : (H ⋙ E).IsRightKanExtension b := h'.isRightKanExtension
  exact local_of_kan i b hi

private theorem injective_model (F : A ⥤ Cx) (hd : ∀ a, (F.obj a).IsStrictlyGE 0) :
    ∃ (I : A ⥤ Cx) (t : F ⟶ I), (∀ a, QuasiIso (t.app a)) ∧
      (∀ n, Injective (I ⋙ HomologicalComplex.eval _ _ n)) ∧
      ∀ n < (0 : ℤ), ∀ a, IsZero ((I.obj a).X n) := by
  have := int_ab5
  have : IsGrothendieckAbelian.{1} (ModuleCat.{1} ℤ) := {}
  let e := equivSmallModel.{1} Aᵒᵖ
  have : IsGrothendieckAbelian.{1} ((SmallModel.{1} Aᵒᵖ)ᵒᵖ ⥤ BMod) :=
    IsGrothendieckAbelian.of_equivalence (sheafBotEquivalence (C := SmallModel.{1} Aᵒᵖ) BMod)
  have : IsGrothendieckAbelian.{1} (A ⥤ BMod) :=
    IsGrothendieckAbelian.of_equivalence (e.rightOp.congrLeft (E := BMod)).symm
  have : ((collectTerms A BMod).obj F).IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr
    fun n hn => (Functor.isZero_iff _).mpr fun a => (F.obj a).isZero_of_isStrictlyGE 0 _ hn
  obtain ⟨L, t, ht, hI, hl⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective ((collectTerms A BMod).obj F) 0
  refine ⟨L.asFunctor, complexOfFunctorsToFunctorToComplex.map t,
    (quasiIso_iff_evaluation t).mp ht, hI, fun n hn a => ?_⟩
  exact (Functor.isZero_iff _).mp (L.isZero_of_isStrictlyGE 0 _ hn) a

end Local

/-- For a single object, restrict its sections along every arrow to the
chosen subcategory. The target is an arbitrary resolution on these arrows. -/
@[expose] public def restrictionCone (F : J ⥤ Cx) (j : J)
    {I : StructuredArrow j i ⥤ Cx} (t : π(j) ⋙ i ⋙ F ⟶ I) : Cone I where
  pt := F.obj j
  π :=
    { app x := F.map x.hom ≫ t.app x
      naturality x y g := by
        have h := t.naturality g
        change F.map (i.map g.right) ≫ t.app y = _ at h
        erw [Category.id_comp, Category.assoc, ← h, ← Category.assoc, ← F.map_comp,
          StructuredArrow.w g] }

/-- At one object it suffices to exhibit a single K-injective model on
its points with the specified restriction map on sections. -/
@[expose] public def ComputesSections (F : J ⥤ Cx) (j : J) : Prop :=
  ∃ (I : StructuredArrow j i ⥤ Cx) (t : π(j) ⋙ i ⋙ F ⟶ I), (∀ a, QuasiIso (t.app a)) ∧
    ((collectTerms _ BMod).obj I).IsKInjective ∧
    QuasiIso (limit.lift I (restrictionCone i F j t))

section
open DerivedCategory CochainComplex
attribute [local instance] HasDerivedCategory.standard

local notation "T" => (collectTerms A BMod)

private theorem plus_injective (I : A ⥤ Cx) (hi : ∀ n, Injective (I ⋙ HomologicalComplex.eval _ _ n))
    (hz : ∀ n < (0 : ℤ), ∀ a, IsZero ((I.obj a).X n)) : ((T).obj I).IsKInjective := by
  have : ((T).obj I).IsStrictlyGE 0 := (isStrictlyGE_iff _ _).mpr
    fun n hn => (Functor.isZero_iff _).mpr (hz n hn)
  have (n : ℤ) : Injective (((T).obj I).X n) := hi n
  exact isKInjective_of_injective _ 0

private theorem compare_limits {P I G : A ⥤ Cx} (a : P ⟶ I) (b : P ⟶ G)
    (ha : ∀ x, QuasiIso (a.app x)) (hb : ∀ x, QuasiIso (b.app x))
    (hi : ((T).obj I).IsKInjective) (hg : ((T).obj G).IsKInjective) :
    ∃ e : Q.obj (limit I) ≅ Q.obj (limit G), Q.map (limMap a) ≫ e.hom = Q.map (limMap b) := by
  have : QuasiIso ((T).map a) := (quasiIso_iff_evaluation _).mpr ha
  have h : QuasiIso ((T).map b) := (quasiIso_iff_evaluation _).mpr hb
  obtain ⟨f, ⟨kf⟩⟩ := (IsKInjective.exists_factorization_of_quasiIso
    ((T).map a) ((T).map b)).1
  have hf : QuasiIso f := by
    rw [← quasiIso_iff_comp_left ((T).map a), ← isIso_Q_map_iff_quasiIso (A ⥤ BMod),
      Q_map_eq_of_homotopy _ kf]
    exact (isIso_Q_map_iff_quasiIso _ _).mpr h
  obtain ⟨e, he⟩ := (IsKInjective.quasiIso_iff _).mp hf
  let L : (A ⥤ BMod) ⥤ BMod := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let E := L.mapHomologicalComplex upZ
  have hq : QuasiIso (E.map f) := by
    rw [← he]
    exact (L.mapHomotopyEquiv e).quasiIso_hom
  let d (B : A ⥤ Cx) : limit B ≅ E.obj ((T).obj B) :=
    (limit.isLimit B).conePointUniqueUpToIso (isLimitConeOfHasLimitEval B)
  have hn {B D : A ⥤ Cx} (g : B ⟶ D) :
      limMap g ≫ (d D).hom = (d B).hom ≫ E.map ((T).map g) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval BMod upZ n)).hom.naturality g
  let w := @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).mpr hq)
  refine ⟨Q.mapIso (d I) ≪≫ w ≪≫ (Q.mapIso (d G)).symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc,
    Iso.comp_inv_eq]
  change (Q.map (limMap a) ≫ Q.map (d I).hom) ≫ Q.map (E.map f) =
    Q.map (limMap b) ≫ Q.map (d G).hom
  rw [← Q.map_comp, ← Q.map_comp (limMap b), hn, hn, Q.map_comp, Q.map_comp (d P).hom,
    Category.assoc, ← Q.map_comp, ← E.map_comp, Q_map_eq_of_homotopy _ (L.mapHomotopy kf)]

private theorem independent {F : J ⥤ Cx} {j : J} (h : ComputesSections i F j)
    {G : StructuredArrow j i ⥤ Cx} (b : π(j) ⋙ i ⋙ F ⟶ G) (hb : ∀ x, QuasiIso (b.app x))
    (hg : ((collectTerms _ BMod).obj G).IsKInjective) :
    QuasiIso (limit.lift G (restrictionCone i F j b)) := by
  obtain ⟨I, a, ha, hi, hq⟩ := h
  obtain ⟨e, he⟩ := compare_limits a b ha hb hi hg
  let P := π(j) ⋙ i ⋙ F
  let l := limit.lift P (restrictionCone i F j (𝟙 P))
  have fac {D : StructuredArrow j i ⥤ Cx} (u : P ⟶ D) :
      limit.lift D (restrictionCone i F j u) = l ≫ limMap u := by
    apply limit.hom_ext
    intro x
    dsimp only [l]
    erw [limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc]
    exact (congrArg (· ≫ u.app x) (Category.comp_id (F.map x.hom))).symm
  erw [← isIso_Q_map_iff_quasiIso BMod, fac a, Q.map_comp] at hq
  erw [← isIso_Q_map_iff_quasiIso BMod, fac b, Q.map_comp, ← he, ← Category.assoc]
  exact IsIso.comp_isIso' hq e.isIso_hom

/-- If the object is in the essential image, the point category has
an initial object and its restriction cone computes the derived limit. -/
public theorem computes_of_iso (h : i.FullyFaithful) (F : J ⥤ Cx)
    (hd : ∀ a, (F.obj (i.obj a)).IsStrictlyGE 0) {j : J} {a : A} (e : j ≅ i.obj a) :
    ComputesSections i F j := by
  let P := π(j) ⋙ i ⋙ F
  obtain ⟨I, t, ht, hi, hz⟩ := injective_model P (fun x => hd x.right)
  refine ⟨I, t, ht, plus_injective I hi hz, ?_⟩
  let x : StructuredArrow j i := StructuredArrow.mk e.hom
  let hx : IsInitial x := by
    refine IsInitial.ofUniqueHom (fun y => StructuredArrow.homMk
      (h.preimage (e.inv ≫ y.hom)) ?_) ?_
    · change e.hom ≫ _ = _
      rw [h.map_preimage, e.hom_inv_id_assoc]
    · intro y g
      apply StructuredArrow.hom_ext
      apply h.map_injective
      change i.map g.right = i.map (h.preimage (e.inv ≫ y.hom))
      rw [h.map_preimage, ← cancel_epi e.hom, e.hom_inv_id_assoc]
      exact StructuredArrow.w g
  have : IsIso (limit.π I x) := (limit.isLimit I).isIso_π_app_of_isInitial _ hx
  rw [← quasiIso_iff_comp_right _ (limit.π I x), limit.lift_π]
  change QuasiIso (F.map e.hom ≫ t.app x)
  rw [quasiIso_iff_comp_left]
  exact ht x

end

private theorem section_map {F : J ⥤ Cx} {I : A ⥤ Cx} (t : i ⋙ F ⟶ I)
    (ht : ∀ a, QuasiIso (t.app a)) (hi : ∀ n, Injective (I ⋙ HomologicalComplex.eval _ _ n))
    (hz : ∀ n < (0 : ℤ), ∀ a, IsZero ((I.obj a).X n)) (j : J) (hj : ComputesSections i F j)
    [i.HasPointwiseRightKanExtension I] :
    QuasiIso (((i.pointwiseRightKanExtensionIsPointwiseRightKanExtension I).homTo
      (Functor.RightExtension.mk F t)).left.app j) := by
  let b := Functor.whiskerLeft π(j) t
  have hq := independent i hj b (fun x => ht x.right)
    (plus_injective _ (fun n => on_arrows i j _ (hi n)) (fun n hn x => hz n hn x.right))
  let H := i.pointwiseRightKanExtensionIsPointwiseRightKanExtension I
  let r := H.homTo (Functor.RightExtension.mk F t)
  have e : r.left.app j = limit.lift _ (restrictionCone i F j b) := by
    apply limit.hom_ext
    intro x
    erw [limit.lift_π]
  change QuasiIso (r.left.app j)
  rwa [e]

/-- Assemble the objectwise tests into a single strict resolution whose
terms admit unique extension of transformations from the subcategory. -/
public theorem kan_model (h : i.FullyFaithful) (F : J ⥤ Cx)
    (hd : ∀ a, (F.obj (i.obj a)).IsStrictlyGE 0)
    (hc : ∀ j, ComputesSections i F j) :
    ∃ (G : J ⥤ Cx) (u : F ⟶ G), (∀ j, QuasiIso (u.app j)) ∧
      (∀ j, (G.obj j).IsStrictlyGE 0) ∧ ∀ n, LocalTerm i (G ⋙ HomologicalComplex.eval _ _ n) := by
  obtain ⟨I, t, ht, hi, hz⟩ := injective_model (i ⋙ F) hd
  let : i.Full := h.full
  let : i.Faithful := h.faithful
  have : i.HasPointwiseRightKanExtension I := fun _ => inferInstance
  let c := i.pointwiseRightKanExtensionCounit I
  let H := i.pointwiseRightKanExtensionIsPointwiseRightKanExtension I
  have : IsIso c := H.isIso_hom
  refine ⟨_, (H.homTo (Functor.RightExtension.mk F t)).left,
    fun j => section_map i t ht hi hz j (hc j), fun j => ?_, fun n => kan_terms i c H n (hi n)⟩
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro n hn
  let D := π(j) ⋙ I
  let E := HomologicalComplex.eval BMod upZ n
  apply IsZero.of_iso _ (preservesLimitIso E D)
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  intro x
  exact (hz n hn x.right).eq_of_tgt _ _

end Masullo.Complete.UncompletedCrystalline.AffineRestriction
