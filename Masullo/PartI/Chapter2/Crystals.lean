module

public import Masullo.PartI.Chapter2.Crystals.Stratifications
public import Masullo.PartI.Chapter2.Crystals.Sections
public import Masullo.PartI.Chapter2.Crystals.Series
public import Masullo.PartI.Chapter2.Crystals.Systems
import Masullo.PartI.Chapter2.Crystals_Imports

/-! # Crystals and connections (Complete §I.2.2, pp. 57–62)

Proposition I.2.2.1.1: finite locally free `q`-crystals are the same as compatible
stratifications. Theorem I.2.2.3.3: they are the same as systems with `h`-factorially
quasi-nilpotent `q`-connections.

Stopping point: Example I.2.2.3.4 (p. 63) lies beyond the digested pages; only its scalar
identity `b_6 = Φ_6` (`bScalar_six`) is available. The proof of Theorem I.2.2.3.3 (equations
(I.2.2.3.6)–(I.2.2.3.7), p. 61) is not formalized here; its general statements are in
`Series.lean` (`last_extract` evaluates a general jet, `last_ext` tests equality), and the
two derivative identities (I.2.2.3.6)–(I.2.2.3.7) themselves are `taylor_derivatives` below. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory MonoidalCategory DerivedCategory Masullo.ADII Masullo.ADII.Site
  Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels

open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

variable {C : Type} [SmallCategory C] (R : C ⥤ smoothRings.FullSubcategory)

/-- Paper: Complete §I.2.2.1, p. 57. The category of finite locally free `q`-crystals: Cartesian
modules over the chart diagram `chartRings R` whose values are finite projective.

Deviation: sheaves on the `q`-crystalline site are modelled by Cartesian presheaves of modules on
the affine chart diagram (as in `crystal_affine_diagram`); see `REPORT.md`. -/
@[expose] def Crys (R : C ⥤ smoothRings.FullSubcategory) : Type _ := (finiteCartesian (chartRings R)).FullSubcategory

instance instCategoryCrys : Category (Crys R) :=
  inferInstanceAs (Category (finiteCartesian (chartRings R)).FullSubcategory)

instance instMonoidalCategoryCrys : MonoidalCategory (Crys R) :=
  inferInstanceAs (MonoidalCategory (finiteCartesian (chartRings R)).FullSubcategory)

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. Finite locally free `q`-crystals form a
symmetric monoidal category (tensor product of Cartesian modules). -/
instance instSymmetricCategoryCrys : SymmetricCategory (Crys R) :=
  inferInstanceAs (SymmetricCategory (finiteCartesian (chartRings R)).FullSubcategory)

theorem Crys_def : Crys R = (finiteCartesian (chartRings R)).FullSubcategory := rfl

/-- The presheaf of modules underlying a crystal. -/
@[expose] def Crys.toPresheaf : Crys R ⥤ PresheafOfModulesOfCommRing.{0} (chartRings R) :=
  ObjectProperty.ι _

variable {R}

/-- The object of a crystal. -/
@[expose] def Crys.obj' (X : Crys R) : PresheafOfModulesOfCommRing.{0} (chartRings R) := X.1

/-- Paper: Complete Proposition I.2.2.1.1 (i), p. 57. The restriction of a presheaf of modules
on the chart diagram to the degree zero rings `B^0_c`. -/
@[expose] def degZero (R : C ⥤ smoothRings.FullSubcategory) :
    PresheafOfModulesOfCommRing.{0} (chartRings R) ⥤
      PresheafOfModulesOfCommRing.{0} (chartRings0 R) :=
  PresheafOfModules.pushforward₀OfCommRingCat (chartIncl R) (chartRings R)

variable (R)

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The comparison of finite locally free
`q`-crystals with compatible stratifications.

There is a symmetric monoidal equivalence `E : Crys R ≌ Stratified R` (a braided equivalence
functor `E.functor`, whose strong monoidal structure includes the coherence of the tensor
comparison and of the unit comparison with the symmetry), whose underlying module in degree zero
is `M_c = M(c, 0)` (the isomorphism `e`), and which carries the two Cartesian identifications
`p_i^* M_c ≅ M_{c_i}` to the isomorphism `ε₀₁` (the square: the crystal identifies its two
pullbacks along `p_0, p_1 : B^0_c → B^1_c` through the Cartesian maps `p_0, p_1`, and this is the
`ε₀₁` of the stratified module `E X`).

Deviation: the equivalence is stated for the canonical symmetric monoidal structures: the
inherited tensor product of Cartesian modules on `Crys R`, and `Stratified.tensor`,
`Stratified.unit` on `Stratified R` (`instSymmetricCategoryStratified`). The sheaf-theoretic
description (étale sheaves on the charts, quasi-coherent modules) is replaced by Cartesian
modules on the affine chart diagram; its comparison with sheaves on the specified site is
`crystals_site_comparison`.
Forward proof: to be proved from the Čech–Alexander description in the proof on p. 57 (the two
identifications of the module in degree one with the pullbacks from degree zero give `ε₀₁`). -/
@[expose] def TransportConclusion : Prop :=
  ∃ E : Crys R ≌ Stratified R, Nonempty E.functor.Braided ∧
    ∃ e : E.functor ⋙ Stratified.forgetM ≅ Crys.toPresheaf R ⋙ degZero R,
    ∀ (X : Crys R) (c : Chart R),
      let p := fun i : Fin 2 =>
        cartIso X.2.1 (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op
      let f := (e.hom.app X).app (Opposite.op c)
      ((E.functor.obj X).strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 f ≫ (p 0).hom =
        pullMap (B := cosimp R c) 1 f ≫ (p 1).hom

theorem TransportConclusion_def : TransportConclusion R = (∃ E : Crys R ≌ Stratified R,
    Nonempty E.functor.Braided ∧
    ∃ e : E.functor ⋙ Stratified.forgetM ≅ Crys.toPresheaf R ⋙ degZero R,
    ∀ (X : Crys R) (c : Chart R),
      let p := fun i : Fin 2 =>
        cartIso X.2.1 (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op
      let f := (e.hom.app X).app (Opposite.op c)
      ((E.functor.obj X).strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 f ≫ (p 0).hom =
        pullMap (B := cosimp R c) 1 f ≫ (p 1).hom) := by rfl

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. Finite locally free `q`-crystals are
equivalent to compatible stratifications, as symmetric monoidal categories, compatibly with the
module in degree zero and with the isomorphism `ε₀₁`.
Forward proof: `Masullo.PartI.Chapter2.Crystals`, from the Čech–Alexander description. -/
theorem crystals_stratifications : TransportConclusion R := by
  exact stratification_comparison R

section DerivedSections
open Limits HomologicalComplex Opposite AlgebraicTopology Stacks.RightDerivedComp
attribute [local instance] diagram_injectives_ab
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
local notation "Gr" => (AddCommGrpCat : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "embN" => ComplexShape.embeddingUpNat

section
variable {A B : CommRingCat.{0}} (f : A ⟶ B) (M : ModuleCat.{0} A)

private theorem generator_surjective (hf : Function.Surjective f) :
    Function.Surjective (Masullo.PartII.Chapter2.pullGen f.hom M) := by
  intro y
  refine Masullo.PartII.Chapter2.pull_induction f.hom M (P := fun y =>
    ∃ x, Masullo.PartII.Chapter2.pullGen f.hom M x = y) ?_ ?_ y
  · intro b v
    obtain ⟨a, ha⟩ := hf b
    refine ⟨a • v, ?_⟩
    rw [map_smulₛₗ]
    exact congrArg (· • Masullo.PartII.Chapter2.pullGen f.hom M v) ha
  · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩

end

section
variable {D : Type} [SmallCategory D] {B : Dᵒᵖ ⥤ CommRingCat.{0}}
  {M : PresheafOfModulesOfCommRing.{0} B}

private theorem cart_map_surjective (hM : Cartesian B M) {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (hf : Function.Surjective (B.map f)) : Function.Surjective (M.map f) := by
  intro y
  let e := cartIso hM f
  obtain ⟨x, hx⟩ := generator_surjective (B.map f) (M.obj X) hf (e.inv y)
  have he : e.hom (Masullo.PartII.Chapter2.pullGen (B.map f).hom (M.obj X) x) = M.map f x :=
    congrArg (fun a => a x) (((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv
      (M.obj X) (M.obj Y)).apply_symm_apply (M.map f))
  refine ⟨x, he.symm.trans ?_⟩
  exact (congrArg e.hom hx).trans (ConcreteCategory.congr_hom e.inv_hom_id y)

end

section
variable {R}

private theorem precision_surjective (X : Crys R) (p : Label R × SimplexCategory)
    {r s : (ℕ+)ᵒᵖ} (f : r ⟶ s) :
    Function.Surjective (((Functor.curry.obj (sectionsDiagram X.1)).obj p).map f) := by
  let g : (⟨⟨p.1, s.unop⟩, p.2⟩ : Index R) ⟶ ⟨⟨p.1, r.unop⟩, p.2⟩ :=
    ⟨⟨𝟙 p.1, f.unop.le⟩, 𝟙 p.2⟩
  have hs : Function.Surjective (Index.ringMap g) := by
    intro y
    obtain ⟨x, rfl⟩ := Index.res_surjective (⟨⟨p.1, s.unop⟩, p.2⟩ : Index R) y
    exact ⟨(⟨⟨p.1, r.unop⟩, p.2⟩ : Index R).res x,
      Index.ringMap_precision p.1 p.2 f.unop.le x⟩
  exact cart_map_surjective X.2.1 g.op hs

end

section Reindex

private theorem index_equivalence : (indexFunctor R).IsEquivalence where
  full := ⟨fun {_ _} f => ⟨((f.unop.chart.arrow, f.unop.θ), (homOfLE f.unop.chart.precision).op), rfl⟩⟩
  faithful := ⟨fun {_ _} _ _ h => Prod.ext (Prod.ext
    (congrArg (fun k => k.unop.chart.arrow) h) (congrArg (fun k => k.unop.θ) h)) (Subsingleton.elim _ _)⟩
  essSurj := ⟨fun i => ⟨((i.unop.chart.label, i.unop.a), op i.unop.chart.r), ⟨Iso.refl i⟩⟩⟩

end Reindex

section Fubini
variable {J K : Type} [SmallCategory J] [SmallCategory K]

private def fubini_iso : (lim (J := J × K) (C := Gr)) ≅
    Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim ⋙ lim :=
  NatIso.ofComponents (fun D => limitIsoLimitCurryCompLim D) (by
    intro D E f
    refine limit.hom_ext (fun L => limit.hom_ext (fun i => ?_))
    let g := Functor.whiskerRight (Functor.curry.map f) lim
    change ((lim.map f ≫ (limitIsoLimitCurryCompLim E).hom) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _ =
      (((limitIsoLimitCurryCompLim D).hom ≫ lim.map g) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _
    simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limit.map_π]
    change _ = _ ≫ _ ≫ lim.map ((Functor.curry.map f).app L) ≫ _
    rw [limit.map_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
    rfl)

end Fubini

section
variable {J K : Type} [SmallCategory J] [SmallCategory K]

private def resolved_limit {D : J ⥤ Gr} (I : InjectiveResolution D) :
    Q.obj (((lim.mapHomologicalComplex upN).obj I.cocomplex).extend embN) ≅ Rlim D :=
  Q.mapIso (mapHomologicalComplexExtendIso lim I.cocomplex embN) ≪≫ I.toRightDerivedIso lim

-- An equivalence preserves the resolution and the limit of each term.
private def reindex_limit (e : K ⥤ J) [e.IsEquivalence] (D : J ⥤ Gr) :
    Rlim D ≅ Rlim (e ⋙ D) := by
  let W := (Functor.whiskeringLeft K J Gr).obj e
  let I := injectiveResolution D
  let T : InjectiveResolution (e ⋙ D) :=
    { cocomplex := (W.mapHomologicalComplex upN).obj I.cocomplex
      ι := (singleMapHomologicalComplex W upN 0).inv.app D ≫
        (W.mapHomologicalComplex upN).map I.ι
      injective := fun n => W.injective_obj_of_injective (I.injective n) }
  exact (I.toRightDerivedIso lim).symm ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex (Functor.Initial.limIso e).symm (.up ℤ)).app
      I.cochainComplex) ≪≫
    Q.mapIso (lim.mapHomologicalComplex (.up ℤ) |>.mapIso
      (mapHomologicalComplexExtendIso W I.cocomplex embN).symm) ≪≫ T.toRightDerivedIso lim

private theorem curry_equiv :
    (Functor.curry : (J × K ⥤ Gr) ⥤ _).IsEquivalence :=
  Functor.currying.isEquivalence_inverse

attribute [local instance] curry_equiv

private theorem eval_preserves (j : J) :
    ((evaluation J (K ⥤ Gr)).obj j).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (K ⥤ Gr) j).PreservesMonomorphisms := by
    constructor
    intro M N g hg
    have (k : J) : Mono (((evaluationLeftAdjoint (K ⥤ Gr) j).map g).app k) := by
      let t := (Functor.const (Discrete (j ⟶ k))).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := Discrete (j ⟶ k)) (C := K ⥤ Gr)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ j)

private def at_label {D : J × K ⥤ Gr} (I : InjectiveResolution D) (j : J) :
    InjectiveResolution ((Functor.curry.obj D).obj j) := by
  let E := (evaluation J (K ⥤ Gr)).obj j
  let V := (Functor.curry : (J × K ⥤ Gr) ⥤ _) ⋙ E
  have : E.PreservesInjectiveObjects := eval_preserves j
  have : V.Additive := ⟨by intros; rfl⟩
  exact
    { cocomplex := (V.mapHomologicalComplex _).obj I.cocomplex
      ι := (singleMapHomologicalComplex V (.up ℕ) 0).inv.app D ≫
        (V.mapHomologicalComplex _).map I.ι
      injective := fun n => V.injective_obj_of_injective (I.injective n) }

private theorem at_label_zero {D : J × K ⥤ Gr} (I : InjectiveResolution D) (j : J) :
    (at_label I j).ι.f 0 = (Functor.curry.map (I.ι.f 0)).app j := by
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

private def firstLimit (J K : Type) [SmallCategory J] [SmallCategory K] :
    (J × K ⥤ Gr) ⥤ (J ⥤ Gr) :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim

private theorem firstLimit_add : (firstLimit J K).Additive :=
  ⟨fun {_ _} a b => NatTrans.ext (funext fun i =>
    Functor.map_add (lim (J := K) (C := Gr))
      (f := (Functor.curry.map a).app i) (g := (Functor.curry.map b).app i))⟩

attribute [local instance] firstLimit_add

private theorem firstLimit_quasi {D : J × ℕᵒᵖ ⥤ Gr} (I : InjectiveResolution D)
    (hs : ∀ (j : J) {m n : ℕᵒᵖ} (f : m ⟶ n),
      Function.Surjective (((Functor.curry.obj D).obj j).map f)) :
    QuasiIso (mapι (firstLimit J ℕᵒᵖ) I) := by
  rw [quasiIso_iff_evaluation]
  intro j
  let L := lim (J := ℕᵒᵖ) (C := Gr)
  let T := at_label I j
  have hq : QuasiIso (mapι L T) := quasiIso_mapι L T
    (_root_.Rlim.isZero_rightDerived_lim_of_isMittagLeffler _
      (Functor.isMittagLeffler_of_surjective _ fun _ _ f => hs j f))
  let E := (evaluation J Gr).obj j
  let φ := (E.mapHomologicalComplex _).map (mapι (firstLimit J ℕᵒᵖ) I)
  have e : mapι L T =
      (singleMapHomologicalComplex E (.up ℕ) 0).inv.app _ ≫ φ := by
    apply from_single_hom_ext
    rw [mapι_f_zero, comp_f, singleMapHomologicalComplex_inv_app_self]
    dsimp only [φ, T, Functor.mapHomologicalComplex_map_f]
    rw [mapι_f_zero, at_label_zero]
    change _ = (𝟙 _ ≫ 𝟙 _) ≫ _
    erw [Category.id_comp]
    rfl
  rw [e] at hq
  exact quasiIso_of_comp_left (hφφ' := hq) ((singleMapHomologicalComplex E (.up ℕ) 0).inv.app
    ((firstLimit J ℕᵒᵖ).obj D)) φ

-- Pointwise Mittag–Leffler vanishing makes the partial limit a resolution.
private def precision_nat (D : J × ℕᵒᵖ ⥤ Gr)
    (hs : ∀ (j : J) {m n : ℕᵒᵖ} (f : m ⟶ n),
      Function.Surjective (((Functor.curry.obj D).obj j).map f)) :
    Rlim D ≅ Rlim (Functor.curry.obj D ⋙ lim) := by
  let I := injectiveResolution D
  let T := firstLimit J ℕᵒᵖ
  have hi (n : ℕ) : Injective (Functor.curry.obj (I.cocomplex.X n)) :=
    Functor.curry.injective_obj_of_injective (I.injective n)
  let P : InjectiveResolution (T.obj D) :=
    { cocomplex := (T.mapHomologicalComplex upN).obj I.cocomplex
      ι := mapι T I
      quasiIso := firstLimit_quasi I hs
      injective := fun n => ((constLimAdj (J := ℕᵒᵖ) (C := Gr)).whiskerRight J).map_injective _
        (hi n) }
  let a := (NatIso.mapHomologicalComplex (fubini_iso (J := J) (K := ℕᵒᵖ)) upN).app I.cocomplex
  exact (resolved_limit I).symm ≪≫
    Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor Gr).mapIso a) ≪≫ resolved_limit P

private def precision_limit (D : J × (ℕ+)ᵒᵖ ⥤ Gr)
    (hs : ∀ (j : J) {m n : (ℕ+)ᵒᵖ} (f : m ⟶ n),
      Function.Surjective (((Functor.curry.obj D).obj j).map f)) :
    Rlim D ≅ Rlim (Functor.curry.obj D ⋙ lim) := by
  let e := OrderIso.pnatIsoNat.symm.equivalence.op
  let W := (CategoryTheory.Equivalence.refl : J ≌ J).prod e
  let a : Functor.curry.obj (W.functor ⋙ D) ⋙ lim ≅ Functor.curry.obj D ⋙ lim :=
    Functor.isoWhiskerLeft (Functor.curry.obj D) (Functor.Initial.limIso (E := Gr) e.functor)
  let L := Plus.singleFunctor (J ⥤ Gr) 0 ⋙
    (lim (J := J) (C := Gr)).rightDerivedFunctorPlus ⋙ Plus.ι
  exact reindex_limit W.functor D ≪≫
    precision_nat (W.functor ⋙ D) (fun j {_ _} f => hs j (e.functor.map f)) ≪≫ L.mapIso a

end

section
variable {J : Type} [SmallCategory J]

private theorem alternating_d {V : Type*} [Category* V] [Abelian V]
    (D : SimplexCategory ⥤ V) (n : ℕ) :
    ((alternatingCofaceMapComplex V).obj D).d n (n+1) =
      AlternatingCofaceMapComplex.objD D n :=
  CochainComplex.of_d (fun k => D.obj ⦋k⦌) _ n

private def alternating_flip (D : J ⥤ SimplexCategory ⥤ Gr) :
    (alternatingCofaceMapComplex (J ⥤ Gr)).obj D.flip ≅
      diagramComplexAb (D ⋙ alternatingCofaceMapComplex Gr) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  intro i j h
  obtain rfl : i + 1 = j := h
  erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  refine NatTrans.ext (funext fun x => ?_)
  change ((alternatingCofaceMapComplex Gr).obj (D.obj x)).d i (i+1) =
    (((alternatingCofaceMapComplex (J ⥤ Gr)).obj D.flip).d i (i+1)).app x
  rw [alternating_d, alternating_d]
  exact (NatTrans.app_sum Finset.univ x
    (fun k : Fin (i + 2) => (-1 : ℤ) ^ k.val • CosimplicialObject.δ D.flip k)).symm

-- Keep the label maps when computing the cosimplicial limit.
private def simplexEquiv (J : Type) [SmallCategory J] :
    (J × SimplexCategory ⥤ Gr) ≌ (SimplexCategory ⥤ J ⥤ Gr) :=
  Functor.currying.symm.trans Functor.flipping

private def simplexLimit (J : Type) [SmallCategory J] :
    (J × SimplexCategory ⥤ Gr) ⥤ J ⥤ Gr :=
  (simplexEquiv J).functor ⋙ lim

private theorem simplex_add : (simplexLimit J).Additive := by
  have : (simplexEquiv J).functor.Additive := ⟨by intros; rfl⟩
  exact inferInstanceAs ((simplexEquiv J).functor ⋙ lim).Additive

private theorem simplex_inj : (simplexLimit J).PreservesInjectiveObjects := by
  have : (lim (J := SimplexCategory) (C := J ⥤ Gr)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms constLimAdj
  exact inferInstanceAs ((simplexEquiv J).functor ⋙ lim).PreservesInjectiveObjects

attribute [local instance] simplex_add simplex_inj

private def simplex_fubini : lim ≅ simplexLimit J ⋙ lim :=
  fubini_iso ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft Functor.curry limCompFlipIsoWhiskerLim.symm) lim

private def simplex_resolve {D : J × SimplexCategory ⥤ Gr} (I : InjectiveResolution D) :
    InjectiveResolution ((simplexEquiv J).functor.obj D) := by
  let W := (simplexEquiv J).functor
  have : W.Additive := ⟨by intros; rfl⟩
  have := quasiIso_map_of_preservesHomology I.ι W
  exact
    { cocomplex := (W.mapHomologicalComplex _).obj I.cocomplex
      ι := (singleMapHomologicalComplex W upN 0).inv.app D ≫
        (W.mapHomologicalComplex upN).map I.ι
      injective := fun n => W.injective_obj_of_injective (I.injective n) }

private def simplex_derived (D : J × SimplexCategory ⥤ Gr) :
    (simplexLimit J).rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj D) ≅
      diagramPlusAb (Functor.curry.obj D ⋙ alternatingCofaceMapComplex Gr) := by
  let I := injectiveResolution D
  let T := simplex_resolve I
  have : ∀ n, Injective (T.cocomplex.X n) := T.injective
  let e := (Masullo.ADIV.Interpolation.HodgeTateSpectral.cosimplicialResolution T.ι).some
  exact ObjectProperty.isoMk _ ((I.toRightDerivedIso (simplexLimit J)).symm ≪≫
    Q.mapIso (mapHomologicalComplexExtendIso (simplexLimit J) I.cocomplex embN).symm ≪≫
    e.symm ≪≫ Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (alternating_flip (Functor.curry.obj D))))

private def simplex_limit (D : J × SimplexCategory ⥤ Gr) :
    Rlim D ≅ RlimComplex (Functor.curry.obj D ⋙ alternatingCofaceMapComplex Gr) := by
  let L := lim (J := J) (C := Gr)
  let X := (Plus.singleFunctor _ 0).obj D
  exact Plus.ι.mapIso ((Functor.rightDerivedFunctorPlusNatIso simplex_fubini).app X ≪≫
    Functor.rightDerivedFunctorPlusCompObjIso (simplexLimit J) L X ≪≫
    L.rightDerivedFunctorPlus.mapIso (simplex_derived D))

end
end DerivedSections

/-- Paper: Complete Proposition I.2.2.1.1, equation (I.2.2.1.1), p. 57 (the diagram form).
The derived sections of the sheaf attached to a Cartesian module on the whole chart diagram
`(Index R)ᵒᵖ` are `R lim_{(U,V)} Tot (a ↦ lim_r p₀^* M_{(U,V,r)})`: this is the intermediate
calculation from (I.2.1.2.2), p. 56, with the derived limit over the same whole-chart diagram on
the left.

Deviation: this is **not** the comparison with the sheaf on the specified site; for that see
`crystals_site_comparison`. -/
theorem crystals_derived_sections (X : Crys R) :
    Nonempty (crystalSectionsLHS X.1 ≅ crystalSectionsRHS X.1) := by
  have := index_equivalence R
  exact ⟨reindex_limit (indexFunctor R) X.1.presheaf ≪≫
    precision_limit (sectionsDiagram X.1) (precision_surjective X) ≪≫
    simplex_limit (Functor.curry.obj (sectionsDiagram X.1) ⋙ Limits.lim)⟩

/-! ## The sheaf on the étale site of the charts (Proposition I.2.2.1.1, equation (I.2.2.1.1)) -/

section Site

open Limits AlgebraicGeometry

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55, and Proposition I.2.2.1.1, p. 57. An object of
the site of affine étale charts of the chart diagram `R`, keeping the specified index: an index
`i = (U, V, r, a)` of `R`, with `none` selecting the whole thickening (the identity chart) and
`some w` ranging over a small model `w` of the category of affine étale `Spec i.ring`-schemes. -/
structure CrisAffine where
  i : Index R
  w : Option (SmallModel.{0} (Spec i.ring).AffineEtale)

variable {R}

/-- The affine étale chart over `Spec i.ring` specified by an object of `CrisAffine R`. -/
@[expose] def CrisAffine.chart (X : CrisAffine R) : (Spec X.i.ring).AffineEtale :=
  match X.w with
  | none => Scheme.AffineEtale.mk (𝟙 (Spec X.i.ring))
  | some w => (equivSmallModel.{0} (Spec X.i.ring).AffineEtale).inverse.obj w

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55. Morphisms of `CrisAffine R`: a morphism of
indices together with a ring map of the affine étale charts lying over it. -/
@[ext] structure CrisAffine.Hom (X Z : CrisAffine R) where
  base : X.i ⟶ Z.i
  ring : Z.chart.left.unop ⟶ X.chart.left.unop
  over : Spec.map ring ≫ Z.chart.hom = X.chart.hom ≫ Spec.map (Index.ringMap base)

/-- The category structure on `CrisAffine R`. -/
instance instCrisAffineCategory : SmallCategory (CrisAffine R) where
  Hom := CrisAffine.Hom
  id X := ⟨𝟙 _, 𝟙 _, by
    rw [Index.ringMap_id, Spec.map_id, Spec.map_id, Category.id_comp]
    exact (Category.comp_id _).symm⟩
  comp f g := ⟨f.base ≫ g.base, g.ring ≫ f.ring, by
    rw [Index.ringMap_comp, Spec.map_comp, Spec.map_comp, Category.assoc,
      g.over, ← Category.assoc, f.over, Category.assoc]⟩
  id_comp f := CrisAffine.Hom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id f := CrisAffine.Hom.ext (Category.comp_id _) (Category.id_comp _)
  assoc f g k := CrisAffine.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

variable (R)

/-- The inclusion of the whole thickenings (the identity charts) into `CrisAffine R`. -/
@[expose] def allCharts : Index R ⥤ CrisAffine R where
  obj i := ⟨i, none⟩
  map f := ⟨f, Index.ringMap f, by
    change Spec.map _ ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map _
    rw [Category.comp_id, Category.id_comp]⟩
  map_id i := CrisAffine.Hom.ext rfl (Index.ringMap_id i)
  map_comp f g := CrisAffine.Hom.ext rfl (Index.ringMap_comp f g)

/-- The structure presheaf of rings of the site `CrisAffine R`. -/
@[expose] def siteRings : (CrisAffine R)ᵒᵖ ⥤ CommRingCat.{0} where
  obj X := X.unop.chart.left.unop
  map f := f.unop.ring
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. Restriction of a presheaf of modules on the site
`CrisAffine R` to the whole charts, i.e. to a presheaf of modules on the chart diagram. -/
@[expose] def restrictWhole : PresheafOfModulesOfCommRing.{0} (siteRings R) ⥤
    PresheafOfModulesOfCommRing.{0} (chartRings R) :=
  PresheafOfModulesOfCommRing.pushforward₀ (allCharts R) (siteRings R)

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55, and Proposition I.2.2.1.1, p. 57. A
Grothendieck topology on `CrisAffine R` is the chart topology if a sieve covers `X` exactly when
every point of `Spec X.chart.left` is hit by an arrow over the identity of the index (the
precision is kept fixed) belonging to the sieve. -/
@[expose] def isChartTopology (J : GrothendieckTopology (CrisAffine R)) : Prop :=
  ∀ X (s : Sieve X), s ∈ J X ↔ ∀ x : Spec X.chart.left.unop,
    ∃ (Z : CrisAffine R) (e : Z.i = X.i) (f : Z ⟶ X), f.base = eqToHom e ∧
      s f ∧ ∃ z : Spec Z.chart.left.unop, Spec.map f.ring z = x

section WholeSite
open Opposite Masullo.Foundations
local notation "Gr" => (AddCommGrpCat : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "embN" => ComplexShape.embeddingUpNat
attribute [local instance] diagram_injectives_ab
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

private def wholeArrow (X : CrisAffine R) : X ⟶ (allCharts R).obj X.i :=
  ⟨𝟙 _, Spec.preimage X.chart.hom, by
    change Spec.map (Spec.preimage X.chart.hom) ≫ 𝟙 _ = X.chart.hom ≫ Spec.map (Index.ringMap (𝟙 X.i))
    rw [Spec.map_preimage, Index.ringMap_id, Spec.map_id, Category.comp_id]⟩

private theorem into_whole_ext {X : CrisAffine R} {i : Index R}
    {f g : X ⟶ (allCharts R).obj i} (h : f.base = g.base) : f = g := by
  apply CrisAffine.Hom.ext h
  apply Spec.map_injective
  have hf := f.over
  have hg := g.over
  change Spec.map f.ring ≫ 𝟙 _ = X.chart.hom ≫ Spec.map (Index.ringMap f.base) at hf
  change Spec.map g.ring ≫ 𝟙 _ = X.chart.hom ≫ Spec.map (Index.ringMap g.base) at hg
  rw [Category.comp_id] at hf hg
  rw [hf, hg, h]

private theorem finiteCartesian_iff {D : Type} [SmallCategory D] (B : Dᵒᵖ ⥤ CommRingCat.{0})
    (M : PresheafOfModulesOfCommRing.{0} B) : finiteCartesian B M ↔ Masullo.ADIV.FiniteCartesian B M := by
  constructor
  · intro h
    refine ⟨h.2, fun {i j} f => ?_⟩
    rw [Masullo.ADIV.chartPullback_eq]
    exact h.1 f
  · intro h
    refine ⟨fun {i j} f => ?_, h.1⟩
    have hf := h.2 f
    rw [Masullo.ADIV.chartPullback_eq] at hf
    exact hf

private def restrictionFunctor : (finiteCartesian (siteRings R)).FullSubcategory ⥤ Crys R :=
  (finiteCartesian (chartRings R)).lift ((finiteCartesian (siteRings R)).ι ⋙ restrictWhole R)
    (fun X => ⟨fun _ _ f => X.property.1 ((allCharts R).op.map f),
      fun i => X.property.2 ((allCharts R).op.obj i)⟩)


private def indexProjection : CrisAffine R ⥤ Index R where
  obj X := X.i
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

-- An arrow to a whole chart is determined by its index map.
private def wholeAdj : indexProjection R ⊣ allCharts R where
  unit := {
    app := wholeArrow R
    naturality := by
      intro X Z f
      exact into_whole_ext R ((Category.comp_id f.base).trans (Category.id_comp f.base).symm) }
  counit := { app := fun i => 𝟙 i
              naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components i := Category.id_comp _
  right_triangle_components i := into_whole_ext R (Category.id_comp _)

private theorem wholeEquiv : (restrictionFunctor R).IsEquivalence := by
  let V := allCharts R
  let O := siteRings R
  have : V.op.Initial := Functor.initial_of_adjunction (wholeAdj R).op
  have hb (M M' : (finiteCartesian O).FullSubcategory) :
      Function.Bijective ((restrictWhole R).map (X := M.obj) (Y := M'.obj)) :=
    Masullo.ADIV.restriction_bijective V O ((finiteCartesian_iff O _).mp M.property)
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro M M' g h e
    exact ObjectProperty.hom_ext _ ((hb M M').1 (congrArg (fun t => t.hom) e))
  · intro M M' g
    obtain ⟨h, hh⟩ := (hb M M').2 g.hom
    exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh⟩
  · intro M
    have ht : ∀ (Y : (CrisAffine R)ᵒᵖ)
        (F : CostructuredArrow V.op Y ⥤ ModuleCat.{0} (O.obj Y))
        [∀ {i j} (t : i ⟶ j), IsIso (F.map t)],
        ∃ (B : ModuleCat.{0} (O.obj Y)) (e : ∀ i, F.obj i ≅ B),
          ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom := by
      intro Y F _
      let t := mkTerminalOfRightAdjoint (indexProjection R).op (wholeAdj R).op Y
      exact ⟨_, fun i => asIso (F.map (t.from i)), fun {_ _} g =>
        (F.map_comp g _).symm.trans (congrArg F.map (t.hom_ext _ _))⟩
    obtain ⟨E, hE, ⟨e⟩⟩ := Masullo.ADIV.ChartDescent.extend_of_trivial V O
      (M := M.obj) ((finiteCartesian_iff _ _).mp M.property) ht
    exact ⟨⟨E, (finiteCartesian_iff _ _).mpr hE⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

-- Use the pointwise tensor comparison of PushforwardZeroMonoidal explicitly
-- so that the braiding can be checked on pure tensors.
private theorem push_braided {B D : Type} [SmallCategory B] [SmallCategory D]
    (F : B ⥤ D) (O : Dᵒᵖ ⥤ CommRingCat.{0}) :
    Nonempty (PresheafOfModules.pushforward₀OfCommRingCat F O).Braided := by
  open ModuleCat.MonoidalCategory in
    let : (PresheafOfModules.pushforward₀OfCommRingCat F O).Monoidal :=
      Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso _ _ := PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun _ _ _ => tensor_ext fun _ _ => rfl)
          associativity _ _ _ := by ext1; exact tensor_ext₃' fun _ _ _ => rfl
          left_unitality _ := by ext1; exact tensor_ext fun _ _ => rfl
          right_unitality _ := by ext1; exact tensor_ext fun _ _ => rfl }
  refine ⟨{ braided := ?_ }⟩
  intro X Y
  ext1
  exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

private theorem lift_braided {B D : Type*} [Category* B] [Category* D]
    [MonoidalCategory B] [MonoidalCategory D] [BraidedCategory B] [BraidedCategory D]
    (P : ObjectProperty D) [P.IsMonoidal] (F : B ⥤ D) [F.Braided] (h : ∀ X, P (F.obj X)) :
    Nonempty (P.lift F h).Braided := by
  let := Masullo.PartII.Chapter2.liftMonoidal P F h
  exact ⟨{ braided := fun X Y => P.hom_ext (Functor.Braided.braided (F := F) X Y) }⟩

private theorem sub_braided {B D : Type*} [Category* B] [Category* D]
    [MonoidalCategory B] [MonoidalCategory D] [BraidedCategory B] [BraidedCategory D]
    (P : ObjectProperty B) [P.IsMonoidal] (Q : ObjectProperty D) [Q.IsMonoidal]
    (F : B ⥤ D) (b : F.Braided) (h : ∀ X, Q ((P.ι ⋙ F).obj X)) :
    Nonempty (Q.lift (P.ι ⋙ F) h).Braided :=
  lift_braided Q (P.ι ⋙ F) h

private theorem wholeBraided : Nonempty (restrictionFunctor R).Braided := by
  obtain ⟨h⟩ := push_braided (allCharts R) (siteRings R)
  have hb := sub_braided (finiteCartesian (siteRings R))
    (finiteCartesian ((allCharts R).op ⋙ siteRings R))
    (PresheafOfModules.pushforward₀OfCommRingCat (allCharts R) (siteRings R)) h
    (fun X => ((restrictionFunctor R).obj X).property)
  exact hb

-- Transport the topology as in CrystallineSite.Affine, which itself imports this file.
private def CrisAffine.siteChart (X : CrisAffine R) : ChartSite.EtaleChart (chartAlgebras R) :=
  ⟨X.i.toTower, X.chart⟩

private def siteAffineFunctor : CrisAffine R ⥤ ChartSite.EtaleChart (chartAlgebras R) where
  obj X := X.siteChart
  map f := ⟨Index.toTowerMap f.base, f.ring, f.over⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R} in
private def CrisAffine.siteMap {X Z : CrisAffine R}
    (g : (siteAffineFunctor R).obj X ⟶ (siteAffineFunctor R).obj Z) : X ⟶ Z :=
  ⟨Index.ofTowerMap g.indices, g.pullback, g.w⟩

private def siteAffineFullyFaithful : (siteAffineFunctor R).FullyFaithful where
  preimage g := CrisAffine.siteMap g
  map_preimage _ := rfl
  preimage_map _ := rfl

private local instance instFullCrisModel : (siteAffineFunctor R).Full := (siteAffineFullyFaithful R).full

private local instance instFaithfulCrisModel : (siteAffineFunctor R).Faithful :=
  (siteAffineFullyFaithful R).faithful

private local instance instEssSurjCrisModel : (siteAffineFunctor R).EssSurj where
  mem_essImage Y := by
    let i : Index R := ⟨⟨Y.index.1.1, OrderDual.ofDual Y.index.2⟩, Y.index.1.2⟩
    let W : (Spec i.ring).AffineEtale := Y.W
    let E := equivSmallModel.{0} (Spec i.ring).AffineEtale
    exact ⟨⟨i, some (E.functor.obj W)⟩,
      ⟨(ChartSite.EtaleChart.atIndex (chartAlgebras R) Y.index).mapIso (E.unitIso.app W).symm⟩⟩

private local instance instIsEquivalenceCrisModel : (siteAffineFunctor R).IsEquivalence where

private theorem qsite_spec_inv_comp {T : Scheme.{0}} {W V X : T.AffineEtale} (t : W ≅ V)
    (v : V ⟶ X) :
    Spec.map t.inv.left.unop ≫ Spec.map (t.hom ≫ v).left.unop = Spec.map v.left.unop := by
  rw [← Spec.map_comp]
  exact congrArg (fun w : V ⟶ X => Spec.map w.left.unop) (t.inv_hom_id_assoc v)

private def siteTopology : GrothendieckTopology (CrisAffine R) :=
  (siteAffineFunctor R).inducedTopology (ChartSite.EtaleChart.topology (chartAlgebras R))

private theorem mem_siteTopology (X : CrisAffine R) (s : Sieve X) :
    s ∈ siteTopology R X ↔ s.functorPushforward (siteAffineFunctor R) ∈
      ChartSite.EtaleChart.topology (chartAlgebras R) ((siteAffineFunctor R).obj X) :=
  Functor.mem_inducedTopology_iff_of_isCoverDense _ _ s

private local instance instIsDenseSubsiteCrisModel : (siteAffineFunctor R).IsDenseSubsite (siteTopology R)
    (ChartSite.EtaleChart.topology (chartAlgebras R)) :=
  inferInstanceAs ((siteAffineFunctor R).IsDenseSubsite
    ((siteAffineFunctor R).inducedTopology _) _)

private theorem siteTopology_isChartTopology : isChartTopology R (siteTopology R) := by
  intro X s
  rw [mem_siteTopology, ChartSite.EtaleChart.mem_topology]
  constructor
  · intro h x
    obtain ⟨W, v, hv, hx⟩ := h x
    let E := equivSmallModel.{0} (Spec X.i.ring).AffineEtale
    let V : (Spec X.i.ring).AffineEtale := W
    let Z : CrisAffine R := ⟨X.i, some (E.functor.obj V)⟩
    let t : Z.chart ≅ V := (E.unitIso.app V).symm
    let f : Z ⟶ X := CrisAffine.siteMap
      ((ChartSite.EtaleChart.atIndex (chartAlgebras R) X.i.toTower).map (t.hom ≫ v))
    obtain ⟨z, hz⟩ := hx
    refine ⟨Z, rfl, f, rfl, ?_, Spec.map t.inv.left.unop z, ?_⟩
    · have h1 : (siteAffineFunctor R).map f =
          (ChartSite.EtaleChart.atIndex (chartAlgebras R) X.i.toTower).map t.hom ≫
            ((siteAffineFunctor R).obj X).vertical v :=
        (ChartSite.EtaleChart.atIndex (chartAlgebras R) X.i.toTower).map_comp t.hom v
      have h2 : s.functorPushforward (siteAffineFunctor R) ((siteAffineFunctor R).map f) := by
        rw [h1]
        exact Sieve.downward_closed _ hv _
      have h3 := (Sieve.fullyFaithfulFunctorGaloisCoinsertion (siteAffineFunctor R) X).u_l_eq s
      rw [← h3]
      exact h2
    · refine Eq.trans ?_ hz
      exact congrArg (fun w => w.base z) (qsite_spec_inv_comp t v)
  · intro h x
    obtain ⟨⟨i, w⟩, e, f, hf, hs, z, hz⟩ := h x
    obtain rfl : i = X.i := e
    have ho := f.over
    rw [show f.base = 𝟙 X.i from hf, Index.ringMap_id, Spec.map_id] at ho
    refine ⟨(⟨X.i, w⟩ : CrisAffine R).chart, MorphismProperty.CostructuredArrow.homMk f.ring.op
      trivial (ho.trans (Category.comp_id _)), ?_, z, hz⟩
    let F := siteAffineFunctor R
    have hm : ∀ g : F.obj ⟨X.i, w⟩ ⟶ F.obj X, F.map f = g → s.functorPushforward F g := by
      rintro _ rfl
      exact Sieve.image_mem_functorPushforward F s hs
    exact hm _ (ChartSite.EtaleChart.Hom.ext (congrArg Index.toTowerMap hf) rfl)


private theorem site_sheaf (M : (finiteCartesian (siteRings R)).FullSubcategory) :
    Presheaf.IsSheaf (siteTopology R) M.obj.presheaf := by
  let D := chartAlgebras R
  have hs : Presheaf.IsSheaf (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.sections D ⋙ forget CommRingCat) := by
    rw [isSheaf_iff_isSheaf_of_type]
    exact ChartSite.EtaleChart.isSheaf_of_atIndex
      (P := ChartSite.EtaleChart.sections D ⋙ forget CommRingCat)
      fun _ => ChartSite.affineEtaleRings_isSheaf _
  have h : Presheaf.IsSheaf (siteTopology R) (siteRings R ⋙ forget CommRingCat) :=
    (siteAffineFunctor R).op_comp_isSheaf (siteTopology R) (ChartSite.EtaleChart.topology D) ⟨_, hs⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type] at h ⊢
  exact fun _ S hS => Masullo.ADIV.projective_sheafFor M.obj
    ((finiteCartesian_iff _ _).mp M.property) S (h S hS)

open ChartSite
attribute [local instance] siteAtIndexContinuous
-- Adapt the fixed-index Kan extension argument of ChartSite.FibreAcyclicity
-- to sheaves of abelian groups. The module version retains its base ring.
section FibreRestriction
universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)


private local instance siteSheafify {B : Type*} [Category.{u} B] [EssentiallySmall.{u} B]
    (J : GrothendieckTopology B) : HasSheafify J AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} J _

section Geometry

open EtaleChart

private theorem siteAb_vertical {i : I} {U V : (chartScheme D i).AffineEtale}
    (f : (atIndex D i).obj U ⟶ (atIndex D i).obj V) (hf : f.indices = 𝟙 i) :
    ∃ g : U ⟶ V, (atIndex D i).map g = f := by
  have w := f.w
  erw [hf, chartSchemeMap_id D i, Category.comp_id] at w
  exact ⟨MorphismProperty.CostructuredArrow.homMk f.pullback.op trivial w, Hom.ext hf.symm rfl⟩

private theorem siteAb_faithful (i : I) : (atIndex D i).Faithful where
  map_injective h := MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (congrArg Hom.pullback h))

private theorem siteAb_reflect {i : I} {P X Y Z : (chartScheme D i).AffineEtale}
    (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : IsPullback ((atIndex D i).map p) ((atIndex D i).map q)
      ((atIndex D i).map f) ((atIndex D i).map g)) : IsPullback p q f g := by
  let F := atIndex D i
  have : F.Faithful := siteAb_faithful D i
  have w : p ≫ f = q ≫ g := F.map_injective (by rw [F.map_comp, F.map_comp]; exact h.w)
  have lift (s : PullbackCone f g) : ∃ l : s.pt ⟶ P, l ≫ p = s.fst ∧ l ≫ q = s.snd := by
    have e : F.map s.fst ≫ F.map f = F.map s.snd ≫ F.map g := by
      rw [← F.map_comp, ← F.map_comp, s.condition]
    let t := h.lift _ _ e
    have ht : t ≫ F.map p = F.map s.fst := h.lift_fst _ _ e
    have hi : t.indices = 𝟙 i := (Category.id_comp _).symm.trans (congrArg Hom.indices ht)
    obtain ⟨l, hl⟩ := siteAb_vertical D t hi
    refine ⟨l, F.map_injective ?_, F.map_injective ?_⟩
    · rw [F.map_comp, hl]; exact ht
    · rw [F.map_comp, hl]; exact h.lift_snd _ _ e
  choose l hl hr using lift
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _ l hl hr ?_)
  intro s m hm hn
  apply F.map_injective
  apply h.hom_ext
  · exact (F.map_comp _ p).symm.trans ((congrArg F.map (hm.trans (hl s).symm)).trans
      (F.map_comp _ p))
  · exact (F.map_comp _ q).symm.trans ((congrArg F.map (hn.trans (hr s).symm)).trans
      (F.map_comp _ q))

private theorem siteAb_pullbacks (i : I) : PreservesLimitsOfShape WalkingCospan (atIndex D i) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro X Y Z f g _
  obtain ⟨P, q, l, h, _⟩ := exists_isPullback ((atIndex D i).map g) f
  have hi : l.indices = 𝟙 i :=
    (Category.id_comp _).symm.trans ((congrArg Hom.indices h.w).trans (Category.id_comp _))
  obtain ⟨p, rfl⟩ := siteAb_vertical D l hi
  exact ⟨P, p, q, siteAb_reflect D p q f g h, h⟩

private theorem siteAb_cocontinuous (i : I) : (atIndex D i).IsCocontinuous
    (Scheme.AffineEtale.topology _) (topology D) :=
  ⟨fun {_ _} h => (mem_topology_iff _ _).mp h⟩

end Geometry

section ExactColimits
private local instance siteAb_limits {B : Type*} [Category.{u} B] [EssentiallySmall.{u} B] :
    HasLimitsOfShape B AddCommGrpCat.{u} :=
  hasLimitsOfShape_of_essentiallySmall.{u} B _


private local instance siteAb_colimits {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    {B : Type*} [Category.{u} B] [HasColimitsOfSize.{u, u} B] : HasColimitsOfShape C B :=
  hasColimitsOfShape_of_essentiallySmall.{u} C B

-- Use the graph of (a,b) and the diagonal in the fibre product over T.
private theorem siteAb_equalize {C : Type*} [Category* C] [HasPullbacks C]
    {X Y T : C} (a b : X ⟶ Y) (t : Y ⟶ T) (w : a ≫ t = b ≫ t) :
    ∃ (Z : C) (f : Z ⟶ X), f ≫ a = f ≫ b := by
  let g := pullback.lift a b w
  let d := pullback.lift (𝟙 Y) (𝟙 Y) (f := t) (g := t) rfl
  have e := pullback.condition (f := g) (g := d)
  refine ⟨_, pullback.fst g d, ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst t t) e
  have h₂ := congrArg (· ≫ pullback.snd t t) e
  simp only [g, d, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.trans h₂.symm

-- Only the AB5 argument uses a small model. Both sites retain their original categories.
private theorem siteAb_exact {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    [HasPullbacks C] (h : ∀ {X Y : C} (a b : X ⟶ Y), ∃ (T : C) (t : Y ⟶ T), a ≫ t = b ≫ t)
    (B : Type*) [Category.{u} B] [Abelian B] [HasColimitsOfSize.{u, u} B] [AB5OfSize.{u, u} B] :
    HasExactColimitsOfShape Cᵒᵖ B := by
  let e := equivSmallModel.{u} C
  have : HasPullbacks (SmallModel.{u} C) := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasExactColimitsOfShape (SmallModel.{u} C)ᵒᵖ B := by
    apply CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered
    · intro x y z a b
      exact ⟨op (pullback a.unop b.unop), (pullback.fst _ _).op, (pullback.snd _ _).op,
        Quiver.Hom.unop_inj pullback.condition⟩
    · intro x y a b
      obtain ⟨T, t, ht⟩ := h (e.inverse.map a.unop) (e.inverse.map b.unop)
      let s := e.inverse.preimage (t ≫ (e.unitIso.app T).hom)
      have hs : a.unop ≫ s = b.unop ≫ s := by
        apply e.inverse.map_injective
        rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, ← Category.assoc,
          ht, Category.assoc]
      obtain ⟨Z, f, hf⟩ := siteAb_equalize _ _ _ hs
      exact ⟨op Z, f.op, Quiver.Hom.unop_inj hf⟩
  exact HasExactColimitsOfShape.of_domain_equivalence B e.symm.op

private theorem siteAb_terminal {S : CommRingCat.{u}} (X : (Spec S).AffineEtale) :
    ∃ t : X ⟶ AffineEtale.whole S, ∀ {Y} (a b : Y ⟶ X), a ≫ t = b ≫ t := by
  let t : X ⟶ AffineEtale.whole S := MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage X.hom).op trivial ((Category.comp_id _).trans (Spec.map_preimage _))
  refine ⟨t, fun {Y} a b => ?_⟩
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  exact (Category.comp_id _).symm.trans ((EtaleChart.affineEtale_w (a ≫ t)).trans
    ((EtaleChart.affineEtale_w (b ≫ t)).symm.trans (Category.comp_id _)))

private theorem siteAb_comma (i : I) (V : EtaleChart D) :
    HasExactColimitsOfShape (StructuredArrow V (EtaleChart.atIndex D i))ᵒᵖ
      AddCommGrpCat.{u} := by
  have := siteAb_pullbacks D i
  apply siteAb_exact
  intro X Y a b
  obtain ⟨t, ht⟩ := siteAb_terminal (S := CommRingCat.of (D.obj i)) Y.right
  exact ⟨StructuredArrow.mk (Y.hom ≫ (EtaleChart.atIndex D i).map t),
    StructuredArrow.homMk t rfl, StructuredArrow.hom_ext _ _ (ht a.right b.right)⟩

variable [EssentiallySmall.{u} I]

open EtaleChart

private theorem siteAb_exact_and_injective (i : I) :
    let F := (atIndex D i).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Scheme.AffineEtale.topology _) (topology D)
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      ∀ X, Injective X → Injective (F.obj X) := by
  let G := atIndex D i
  let J := Scheme.AffineEtale.topology (chartScheme D i)
  let K := topology D
  have : G.IsContinuous J K := siteAtIndexContinuous D i
  have : G.IsCocontinuous J K := siteAb_cocontinuous D i
  have : ∀ P : (chartScheme D i).AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u},
      G.op.HasPointwiseLeftKanExtension P := fun _ _ => inferInstance
  have : ∀ P : (chartScheme D i).AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u},
      G.op.HasPointwiseRightKanExtension P := fun _ _ => inferInstance
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G AddCommGrpCat.{u} J K
  let adj' := G.sheafAdjunctionCocontinuous AddCommGrpCat.{u} J K
  have := adj.isRightAdjoint
  have := adj'.isLeftAdjoint
  refine ⟨inferInstance, inferInstance, ?_⟩
  -- The span and coequalizer criterion for left Kan extension, with the
  -- universe-general evaluation formula for these essentially small sites.
  have : PreservesFiniteLimits (G.op.lan : (_ ⥤ AddCommGrpCat.{u}) ⥤ _) := by
    apply preservesFiniteLimits_of_evaluation
    intro V
    have : HasExactColimitsOfShape (StructuredArrow V.unop G)ᵒᵖ AddCommGrpCat.{u} :=
      siteAb_comma D i V.unop
    have : HasExactColimitsOfShape (CostructuredArrow G.op V) AddCommGrpCat.{u} :=
      HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence G V.unop)
    exact preservesFiniteLimits_of_natIso
      (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := AddCommGrpCat.{u}) G.op V).symm
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback G AddCommGrpCat.{u} J K) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{u} ⋙
      G.op.lan ⋙ presheafToSheaf K AddCommGrpCat.{u}))
  exact adj.map_injective

end ExactColimits
end FibreRestriction

open ChartSite.EtaleChart HomologicalComplex
open scoped AlgebraicGeometry
private local instance siteSheafifyAb {B : Type*} [Category.{0} B] [EssentiallySmall.{0} B]
    (J : GrothendieckTopology B) : HasSheafify J Gr :=
  hasSheafifyEssentiallySmallSite.{0} J _

private local instance siteGrothAb {B : Type*} [Category.{0} B] [EssentiallySmall.{0} B]
    (J : GrothendieckTopology B) : IsGrothendieckAbelian.{0} (Sheaf J Gr) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J _

section
open TensorProduct
variable {R}
private def smallFibre (i : Index R) :
    SmallModel.{0} (Spec i.ring).AffineEtale ⥤ CrisAffine R where
  obj w := ⟨i, some w⟩
  map g := CrisAffine.siteMap ((atIndex (chartAlgebras R) i.toTower).map
    ((equivSmallModel.{0} (Spec i.ring).AffineEtale).inverse.map g))
  map_id x := by
    apply (siteAffineFunctor R).map_injective
    refine Eq.trans ?_ ((siteAffineFunctor R).map_id _).symm
    exact ((atIndex (chartAlgebras R) i.toTower).congr_map
      ((equivSmallModel.{0} (Spec i.ring).AffineEtale).inverse.map_id x)).trans
        ((atIndex (chartAlgebras R) i.toTower).map_id _)
  map_comp f g := by
    apply (siteAffineFunctor R).map_injective
    refine Eq.trans ?_ ((siteAffineFunctor R).map_comp _ _).symm
    exact ((atIndex (chartAlgebras R) i.toTower).congr_map
      ((equivSmallModel.{0} (Spec i.ring).AffineEtale).inverse.map_comp f g)).trans (Functor.map_comp _ _ _)

-- Identify the two scalar extensions on a fibre via their pure tensors.
private theorem site_component {B : CommRingCat.{0}} (M : ModuleCat.{0} B)
    (U : (Spec B).AffineEtale) {N : ModuleCat.{0} U.left.unop}
    (c : (ModuleCat.extendScalars (Spec.preimage U.hom).hom).obj M ≅ N)
    (v : M → N) (hc : ∀ m, c.hom (Masullo.PartII.Chapter2.pullGen
      (Spec.preimage U.hom).hom M m) = v m) :
    let T := U.left.unop
    let V := (Scheme.AffineEtale.Spec _).obj U
    let s := fun b m => siteQCSection M V ((Scheme.ΓSpecIso T).inv b) m
    ∃ t : (siteQC M).obj.obj (op V) ≅ AddCommGrpCat.of N,
      (∀ b m, t.hom (s b m) = b • v m) ∧
      ∀ (E : Gr) (p q : (siteQC M).obj.obj (op V) ⟶ E),
        (∀ b m, p (s b m) = q (s b m)) → p = q := by
  let T := U.left.unop
  let f := Spec.preimage U.hom
  have : Etale U.hom := U.prop
  let := f.hom.toAlgebra
  obtain ⟨e, h⟩ := siteQC_tensor M f U.hom (Spec.map_preimage _)
  refine ⟨e.symm ≪≫ (forget₂ (ModuleCat T) Gr).mapIso c, ?_, ?_⟩
  · intro b m
    have ht := (ModuleCat.ExtendScalars.smul_tmul (M := M) f.hom b 1 m).trans
      (congrArg (fun y : T => y ⊗ₜ[B] m) (mul_one b))
    exact (congrArg (fun z => c.hom (e.inv z)) (h b m).symm).trans
      ((congrArg c.hom (ConcreteCategory.congr_hom e.hom_inv_id _)).trans
        ((congrArg c.hom ht.symm).trans ((c.hom.hom.map_smul b _).trans
          (congrArg (fun z => b • z) (hc m)))))
  · intro E p q hp
    apply (cancel_epi e.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    induction (z : T ⊗[B] M) using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)
    | tmul b m => exact (congrArg p (h b m)).trans ((hp b m).trans (congrArg q (h b m)).symm)

private theorem cart_generator {B : Type} [SmallCategory B] {O : Bᵒᵖ ⥤ CommRingCat.{0}}
    {M : PresheafOfModulesOfCommRing.{0} O} (h : Cartesian O M) {X Y : Bᵒᵖ} (f : X ⟶ Y)
    (m : M.obj X) :
    (cartIso h f).hom (Masullo.PartII.Chapter2.pullGen (O.map f).hom (M.obj X) m) = M.map f m :=
  congrArg (fun b => b m) (((ModuleCat.extendRestrictScalarsAdj (O.map f).hom).homEquiv
    (M.obj X) (M.obj Y)).apply_symm_apply (M.map f))

private def fibreIso (M : (finiteCartesian (siteRings R)).FullSubcategory) (i : Index R) :
    let E := equivSmallModel.{0} (Spec i.ring).AffineEtale
    let L := M.obj.obj (op ((allCharts R).obj i))
    E.inverse.op ⋙ (Scheme.AffineEtale.Spec _).op ⋙ (siteQC (R := i.ring) L).obj ≅
      (smallFibre i).op ⋙ M.obj.presheaf := by
  intro E L
  let X := (smallFibre i).obj
  let a := fun w => (wholeArrow R (X w)).op
  choose t ht hex using fun w => site_component (B := i.ring) L (E.inverse.obj w)
    (N := M.obj.obj (op (X w))) (cartIso M.property.1 (a w)) (fun m => M.obj.map (a w) m) (cart_generator M.property.1 (a w))
  refine NatIso.ofComponents (fun w => t w.unop) ?_
  intro w z g
  let u := (Scheme.AffineEtale.Spec _).map (E.inverse.map g.unop)
  let f := (E.inverse.map g.unop).left.unop
  let r := (smallFibre i).op.map g
  apply hex w.unop
  intro b m
  have h := siteQCSection_map (R := i.ring) L u ((Scheme.ΓSpecIso (X w.unop).chart.left.unop).inv b) m
  have h' : u.left.appTop ((Scheme.ΓSpecIso (X w.unop).chart.left.unop).inv b) =
      (Scheme.ΓSpecIso (X z.unop).chart.left.unop).inv (f b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) b).symm
  rw [h'] at h
  have hr : a w.unop ≫ r = a z.unop :=
    Quiver.Hom.unop_inj (into_whole_ext R (Category.id_comp _))
  have hm : M.obj.restrictₛₗ r (M.obj.map (a w.unop) m) = M.obj.restrictₛₗ (a z.unop) m :=
    (M.obj.map_comp_apply (a w.unop) r m).symm.trans (M.obj.congr_map_apply hr m)
  refine (congrArg (t z.unop).hom h).trans ((ht z.unop (f b) m).trans ?_)
  refine Eq.trans ?_ (congrArg (M.obj.map r) (ht w.unop b m)).symm
  let scale : M.obj.obj (op (X z.unop)) → M.obj.obj (op (X z.unop)) :=
    fun y => ((siteRings R).map r b) • y
  exact (congrArg scale hm.symm).trans (M.obj.map_smul r b (M.obj.map (a w.unop) m)).symm

end

private def largeSite :
    Sheaf (siteTopology R) Gr ≌ Sheaf (topology (chartAlgebras R)) Gr :=
  ((siteAffineFunctor R).sheafPushforwardContinuous Gr (siteTopology R)
    (topology (chartAlgebras R))).asEquivalence.symm

private def siteFibre (i : Index R) :
    Sheaf (siteTopology R) Gr ⥤ Sheaf (Scheme.AffineEtale.topology (Spec i.ring)) Gr :=
  (largeSite R).functor ⋙ (atIndex (chartAlgebras R) i.toTower).sheafPushforwardContinuous
    Gr (Scheme.AffineEtale.topology _) (topology (chartAlgebras R))

private def siteTransfer (i : Index R) :
    Sheaf (siteTopology R) Gr ⥤ Sheaf (Spec i.ring).smallEtaleTopology Gr :=
  siteFibre R i ⋙ (Scheme.AffineEtale.sheafEquiv (Spec i.ring) Gr).functor

private theorem transfer_exact {A B K L : Type*} [Category* A] [Category* B] [Category* K]
    [Category* L] [Abelian A] [Abelian B] [Abelian K] [Abelian L]
    (e : A ≌ B) (F : B ⥤ K) (d : K ≌ L)
    (h : PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      ∀ X, Injective X → Injective (F.obj X)) :
    let T := (e.functor ⋙ F) ⋙ d.functor
    PreservesFiniteLimits T ∧ PreservesFiniteColimits T ∧ T.PreservesInjectiveObjects := by
  obtain ⟨hl, hc, hi⟩ := h
  have : F.PreservesInjectiveObjects := ⟨fun {X} => hi X⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem transfer_properties (i : Index R) :
    PreservesFiniteLimits (siteTransfer R i) ∧ PreservesFiniteColimits (siteTransfer R i) ∧
      (siteTransfer R i).PreservesInjectiveObjects :=
  transfer_exact (largeSite R)
    ((atIndex (chartAlgebras R) i.toTower).sheafPushforwardContinuous Gr
      (Scheme.AffineEtale.topology _) (topology (chartAlgebras R)))
    (Scheme.AffineEtale.sheafEquiv (Spec i.ring) Gr)
    (siteAb_exact_and_injective (chartAlgebras R) i.toTower)

private local instance siteTransferAdd (i : Index R) : (siteTransfer R i).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ (transfer_properties R i).1

private def smallSheaf (M : (finiteCartesian (siteRings R)).FullSubcategory) :
    Sheaf (siteTopology R) Gr := ⟨M.obj.presheaf, site_sheaf R M⟩

private def transfer_iso (M : (finiteCartesian (siteRings R)).FullSubcategory) (i : Index R) :
    (siteTransfer R i).obj (smallSheaf R M) ≅
      siteQC (R := i.ring) (M.obj.obj (op ((allCharts R).obj i))) := by
  let E := equivSmallModel.{0} (Spec i.ring).AffineEtale
  let e := Scheme.AffineEtale.sheafEquiv (Spec i.ring) Gr
  let G := sheafToPresheaf (Scheme.AffineEtale.topology (Spec i.ring)) Gr ⋙
    (Functor.whiskeringLeft _ _ Gr).obj E.inverse.op
  let H := e.inverse ⋙ G
  let B := smallSheaf R M
  let u := G.mapIso (e.unitIso.app ((siteFibre R i).obj B))
  let v := Functor.isoWhiskerLeft (smallFibre i).op
    ((sheafToPresheaf (siteTopology R) Gr).mapIso ((largeSite R).unitIso.app B))
  exact H.preimageIso (u.symm ≪≫ v.symm ≪≫ (fibreIso M i).symm)

private def siteEvaluation (i : Index R) : Sheaf (siteTopology R) Gr ⥤ Gr :=
  sheafToPresheaf (siteTopology R) Gr ⋙ (evaluation _ _).obj (op ((allCharts R).obj i))

private def transfer_eval (i : Index R) :
    siteEvaluation R i ≅ siteTransfer R i ⋙ sheafToPresheaf _ Gr ⋙
      (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec _).obj
        (ChartSite.AffineEtale.whole i.ring))) := by
  let U := ChartSite.AffineEtale.whole i.ring
  let e := Scheme.AffineEtale.sheafEquiv (Spec i.ring) Gr
  exact Functor.isoWhiskerRight (largeSite R).unitIso (siteEvaluation R i) ≪≫
    Functor.isoWhiskerLeft (siteFibre R i) (Functor.isoWhiskerRight e.unitIso
      (sheafToPresheaf _ Gr ⋙ (evaluation _ _).obj (op U)))

private theorem quasi_transfer {A : Type*} [Category* A] {X Y : A ⥤ CochainComplex Gr ℕ}
    (η : X ≅ Y) {M N : A} (φ : M ⟶ N) (hq : QuasiIso (Y.map φ)) : QuasiIso (X.map φ) := by
  have h : η.hom.app M ≫ Y.map φ ≫ η.inv.app N = X.map φ := by
    rw [← Category.assoc, ← η.hom.naturality φ, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  rw [← h]
  infer_instance

private local instance siteEvaluationAdd (i : Index R) : (siteEvaluation R i).Additive := ⟨by intros; rfl⟩

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem site_quasi (M : (finiteCartesian (siteRings R)).FullSubcategory)
    (I : InjectiveResolution (smallSheaf R M)) (i : Index R) :
    QuasiIso (((siteEvaluation R i).mapHomologicalComplex upN).map I.ι) := by
  let U := (Scheme.AffineEtale.Spec _).obj (ChartSite.AffineEtale.whole i.ring)
  let G := sheafToPresheaf (Spec i.ring).smallEtaleTopology Gr ⋙ (evaluation _ _).obj (op U)
  let T := siteTransfer R i
  obtain ⟨hl, hc, hi⟩ := transfer_properties R i
  have : T.PreservesHomology := T.preservesHomologyOfExact
  have : EnoughInjectives (Sheaf (Spec i.ring).smallEtaleTopology Gr) :=
    IsGrothendieckAbelian.enoughInjectives.{0}
  have : G.Additive := ⟨by intros; rfl⟩
  have hq : G.rightAcyclic (T.obj (smallSheaf R M)) :=
    G.rightAcyclic.prop_of_iso (transfer_iso R M i).symm
      (siteQC_rightAcyclic (R := i.ring) _ U (inferInstanceAs (IsAffine (Spec i.ring))))
  refine quasi_transfer (NatIso.mapHomologicalComplex (transfer_eval R i) upN) I.ι ?_
  exact AffineFibres.quasiIso_map_of_mapInjectiveResolution I T G
    (AffineFibres.quasiIso_map_of_vanishing _ G
      ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mp hq))

private def wholeSections :
    Sheaf (siteTopology R) Gr ⥤ (Index R)ᵒᵖ ⥤ Gr :=
  sheafToPresheaf (siteTopology R) Gr ⋙ (Functor.whiskeringLeft _ _ _).obj (allCharts R).op

-- The same resolution computes both limits by initiality and affine vanishing.
private theorem wholeResolution (M : (finiteCartesian (siteRings R)).FullSubcategory)
    (I : InjectiveResolution (smallSheaf R M)) :
    let Γ := sheafToPresheaf (siteTopology R) Gr ⋙ lim
    let K := (Γ.mapHomologicalComplex upN).obj I.cocomplex
    Nonempty (Q.obj (K.extend embN) ≅ crystalSectionsLHS ((restrictionFunctor R).obj M).1) := by
  let T := wholeSections R
  have : T.Additive := ⟨by intros; rfl⟩
  have : T.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (((wholeAdj R).op.whiskerLeft Gr).comp (sheafificationAdjunction (siteTopology R) Gr))
  have : QuasiIso ((T.mapHomologicalComplex upN).map I.ι) :=
    (quasiIso_iff_evaluation _).mpr (fun i => site_quasi R M I i.unop)
  let P : InjectiveResolution (T.obj (smallSheaf R M)) :=
    { cocomplex := (T.mapHomologicalComplex upN).obj I.cocomplex
      ι := (singleMapHomologicalComplex T upN 0).inv.app _ ≫ (T.mapHomologicalComplex upN).map I.ι
      injective := fun n => T.injective_obj_of_injective (I.injective n) }
  have : (allCharts R).op.Initial := Functor.initial_of_adjunction (wholeAdj R).op
  let a := Functor.isoWhiskerLeft (sheafToPresheaf (siteTopology R) Gr)
    (Functor.Initial.limIso (E := Gr) (allCharts R).op).symm
  exact ⟨Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor Gr).mapIso
    ((NatIso.mapHomologicalComplex a upN).app I.cocomplex)) ≪≫ resolved_limit P⟩

end WholeSite

variable (Y : Descent.smoothSchemes.FullSubcategory)
local notation "RY" => etaleRings Y

/-- Paper: Complete Proposition I.2.2.1.1, equation (I.2.2.1.1), p. 57. The comparison of the
finite locally free `q`-crystals on the charts of `Y` with the sheaves on the site of affine étale
charts `CrisAffine (etaleRings Y)`, with the topology of jointly surjective étale families at fixed
index (`isChartTopology`). There is a topology `J` and an equivalence `E` between the finite
Cartesian modules on `siteRings` that are sheaves for `J` (their presheaf of abelian groups being
a sheaf, for every such module) and `Crys (etaleRings Y)`, such that `E` is braided, restricts
along `restrictWhole` to the underlying presheaf of modules of the crystal, and the global sections
of an injective resolution of the sheaf (computed as the limit over the site) are identified in
the derived category with the right hand side `crystalSectionsRHS` of equation (I.2.2.1.1).

Deviation: the equivalence `E` is taken on the full subcategory of finite Cartesian modules on
`siteRings` (whose presheaves are required to be `J`-sheaves for the sections statement); it
is to be composed with `crystals_stratifications` and `crystals_systems` at `etaleRings Y`. -/
theorem crystals_site_comparison :
    ∃ (J : GrothendieckTopology (CrisAffine RY))
      (E : (finiteCartesian (siteRings RY)).FullSubcategory ≌ Crys RY),
      isChartTopology RY J ∧ Nonempty E.functor.Braided ∧
      Nonempty (E.functor ⋙ Crys.toPresheaf RY ≅
        (finiteCartesian (siteRings RY)).ι ⋙ restrictWhole RY) ∧
      ∀ F : (finiteCartesian (siteRings RY)).FullSubcategory, ∃ (hf : Presheaf.IsSheaf J F.obj.presheaf)
        (I : CochainComplex (Sheaf J AddCommGrpCat.{0}) ℕ)
        (u : (CochainComplex.single₀ _).obj ⟨F.obj.presheaf, hf⟩ ⟶ I),
        QuasiIso u ∧ (∀ n, Injective (I.X n)) ∧
        let Γ := sheafToPresheaf J AddCommGrpCat.{0} ⋙ lim
        let K := (Γ.mapHomologicalComplex (.up ℕ)).obj I
        Nonempty (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) ≅
          crystalSectionsRHS (E.functor.obj F).1) := by
  have := wholeEquiv RY
  let E := (restrictionFunctor RY).asEquivalence
  refine ⟨siteTopology RY, E, siteTopology_isChartTopology RY, wholeBraided RY, ⟨Iso.refl _⟩, ?_⟩
  intro F
  let I := injectiveResolution (smallSheaf RY F)
  exact ⟨site_sheaf RY F, I.cocomplex, I.ι, I.quasiIso, I.injective,
    ⟨(wholeResolution RY F I).some ≪≫ (crystals_derived_sections RY (E.functor.obj F)).some⟩⟩

end Site

variable {R}

/-! ## Criterion for `h`-factorial quasi-nilpotence (Proposition I.2.2.3.2) -/

section Criterion

variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- Paper: Complete Proposition I.2.2.3.2, equation (I.2.2.3.2), p. 60. The condition
`D^ν(v) ∈ b_ν [r]_q! M` for all sufficiently large `|ν|`. -/
@[expose] def QConnection.FactorialCriterion (nab : QConnection M ℓ) : Prop :=
  (∀ (ν : Exps ℓ.generators.val.card) (v : Mlim M ℓ),
    ∃ w : Mlim M ℓ, coeffScalar ℓ ν.b • w = nab.pow ν v) ∧
  ∀ (v : Mlim M ℓ) (r : ℕ+), ∃ N : ℕ, ∀ ν : Exps ℓ.generators.val.card, N ≤ ν.deg →
    ∃ w : Mlim M ℓ, nab.pow ν v = coeffScalar ℓ (ν.b * dScalar r.val) • w

section

open scoped Pointwise TensorProduct

-- The quotient description used in Projectivity.scalar_quotient, specialized to a
-- Cartesian transition. This keeps the proof independent of proper cohomology.
private theorem sw339_36_baseChange {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (hs : Function.Surjective φ) (P : ModuleCat.{0} A) (Q : ModuleCat.{0} B)
    (f : P ⟶ (ModuleCat.restrictScalars φ).obj Q)
    (hf : IsIso (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv P Q).symm f)) :
    Function.Surjective f.hom ∧ ∀ x, f.hom x = 0 →
      x ∈ RingHom.ker φ • (⊤ : Submodule A P) := by
  let T := (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B)
  let a := (RingHom.quotientKerEquivOfSurjective hs).symm
  let b : T ≃ₗ[A] A ⧸ RingHom.ker φ := {
    a.toAddEquiv with
    map_smul' := by
      intro r x
      let y : B := x
      change a (φ r * y) = r • a y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }
  let u : T := (1 : B)
  have hu : b u = 1 := map_one a
  let q := TensorProduct.quotTensorEquivQuotSMul P (RingHom.ker φ)
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let e : (ModuleCat.restrictScalars φ).obj ((ModuleCat.extendScalars φ).obj P) ≃ₗ[A]
      P ⧸ RingHom.ker φ • (⊤ : Submodule A P) :=
    (TensorProduct.congr b (LinearEquiv.refl A P)).trans q
  have he (x : P) : e (adj.unit.app P x) = Submodule.Quotient.mk x := by
    change q (TensorProduct.congr b (LinearEquiv.refl A P) (u ⊗ₜ[A] x)) = _
    rw [TensorProduct.congr_tmul, hu, LinearEquiv.refl_apply]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker φ) x
  let g := (ModuleCat.restrictScalars φ).map ((adj.homEquiv P Q).symm f)
  have hg : Function.Bijective g.hom := ConcreteCategory.bijective_of_isIso g
  have hfg (x : P) : f.hom x = g.hom (adj.unit.app P x) := by
    have eq := (adj.homEquiv P Q).apply_symm_apply f
    rw [Adjunction.homEquiv_apply] at eq
    exact congrArg (fun k => ModuleCat.Hom.hom k x) eq.symm
  constructor
  · intro y
    obtain ⟨z, rfl⟩ := hg.2 y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e z)
    exact ⟨x, (hfg x).trans (congrArg g.hom (e.injective ((he x).trans hx)))⟩
  · intro x hx
    rw [hfg] at hx
    rw [← Submodule.Quotient.mk_eq_zero, ← he, hg.1 (hx.trans (map_zero g.hom).symm), map_zero]

private theorem sw339_36_proj (ℓ : Label R) (r : ℕ+)
    (x : (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).presentation.toAmbient.Bf (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).presentation.J) :
    coeffProj ℓ r ((⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).presentation.toHabiroEnvelope x) = (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).res x := by
  rfl

private theorem sw339_36_proj_scalar (ℓ : Label R) (r : ℕ+) (p : Polynomial ℤ) :
    coeffProj ℓ r (coeffScalar ℓ p) = (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).scalarS p := by
  exact (congrArg (coeffProj ℓ r)
    (((labelPresentation ℓ).blocks 0).toHabiroEnvelope_algebraMap p).symm).trans
      (sw339_36_proj ℓ r _)

private theorem sw339_36_residue {A : Type} [CommRing A] (I J K : Ideal A)
    (d z : A) (hi : I = d • K) (hz : Ideal.Quotient.mk I z = 0) :
    Ideal.Quotient.mk J d ∣ Ideal.Quotient.mk J z := by
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [hi, Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨b, -, hb⟩ := hm
  exact ⟨_, (congrArg (Ideal.Quotient.mk J) hb.symm).trans (map_mul _ d b)⟩

private theorem sw339_36_transition (hM : TowerAt M ℓ) {r s : ℕ+} (hrs : r ≤ s) :
    Function.Surjective (systemTrans M ℓ hrs) ∧
    ∀ x, systemTrans M ℓ hrs x = 0 → ∃ y : systemModule M ℓ s,
      coeffProj ℓ s (coeffScalar ℓ (dScalar r.val)) • y = x := by
  let φ : (chartRings0 R).obj (Opposite.op ⟨ℓ, s⟩) →+* (chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩) :=
    ((chartRings0 R).map (precisionHom ℓ hrs).op).hom
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨z, rfl⟩ := (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).res_surjective x
    exact ⟨(⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R).res z, Index.ringMap_precision ℓ ⦋0⦌ hrs z⟩
  obtain ⟨hs, hk⟩ := sw339_36_baseChange φ hφ (systemModule M ℓ s) (systemModule M ℓ r)
    (M.map (precisionHom ℓ hrs).op) (hM.bc hrs)
  refine ⟨hs, fun x hx => ?_⟩
  have hker : RingHom.ker φ ≤ Ideal.span {coeffProj ℓ s (coeffScalar ℓ (dScalar r.val))} := by
    intro a ha
    rw [Ideal.mem_span_singleton]
    obtain ⟨z, rfl⟩ := (⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R).res_surjective a
    have hz : (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).res z = 0 :=
      (Index.ringMap_precision ℓ ⦋0⦌ hrs z).symm.trans (RingHom.mem_ker.mp ha)
    let U := (labelPresentation ℓ).blocks 0
    let b := algebraMap (MvPolynomial (Fin ((0 + 1) * ℓ.generators.val.card)) (Polynomial ℤ))
      (U.toAmbient.Bf U.J) (algebraMap (Polynomial ℤ) _ (dScalar r.val))
    have hG : U.fractional.G r.val = b • U.fractional.F r.val := by
      obtain ⟨_ | n, hn⟩ := r
      · exact (Nat.lt_irrefl 0 hn).elim
      · rfl
    have hd := sw339_36_residue (A := U.toAmbient.Bf U.J)
      (U.fractional.G r.val) (U.fractional.G s.val) (U.fractional.F r.val) b z hG hz
    exact dvd_trans (dvd_of_eq (sw339_36_proj_scalar ℓ s (dScalar r.val))) hd
  have hm := Submodule.smul_mono hker le_rfl (hk x hx)
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hm
  exact ⟨hm.choose, hm.choose_spec.2⟩

private theorem sw339_36_trans_comp {r s t : ℕ+} (h₁ : r ≤ s) (h₂ : s ≤ t)
    (x : systemModule M ℓ t) :
    systemTrans M ℓ h₁ (systemTrans M ℓ h₂ x) = systemTrans M ℓ (h₁.trans h₂) x := by
  have he : (precisionHom ℓ h₂).op ≫ (precisionHom ℓ h₁).op =
      (precisionHom ℓ (h₁.trans h₂)).op :=
    congrArg Quiver.Hom.op (Chart.Hom.ext (Category.id_comp (𝟙 ℓ)))
  exact (M.map_comp_apply (precisionHom ℓ h₂).op (precisionHom ℓ h₁).op x).symm.trans (M.congr_map_apply he x)

private theorem sw339_36_lift (hM : TowerAt M ℓ) (r : ℕ+) (x : systemModule M ℓ r) :
    ∃ v : Mlim M ℓ, v.1 r = x := by
  let t (n : ℕ) : ℕ+ := ⟨r.val + n, Nat.add_pos_left r.pos _⟩
  have step (n : ℕ) : t n ≤ t (n + 1) := Nat.le_succ _
  choose f hf using fun n => (sw339_36_transition hM (step n)).1
  let y : ∀ n, systemModule M ℓ (t n) := Nat.rec (motive := fun n => systemModule M ℓ (t n)) x f
  have inc (s : ℕ+) : s ≤ t s.val := Nat.le_add_left _ _
  let v : SystemProd M ℓ := fun s => systemTrans M ℓ (inc s) (y s.val)
  have same (s : ℕ+) (m n : ℕ) (h : m ≤ n) (hs : s ≤ t m) :
      systemTrans M ℓ hs (y m) =
        systemTrans M ℓ (hs.trans (show t m ≤ t n from Nat.add_le_add_left h _)) (y n) := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      rw [ih, ← sw339_36_trans_comp (hs.trans (show t m ≤ t n from Nat.add_le_add_left h _))
        (step n), show systemTrans M ℓ (step n) (y (n + 1)) = y n from hf n (y n)]
  have hv : systemCompat M ℓ v := by
    intro i j hij
    dsimp only [v]
    rw [sw339_36_trans_comp]
    exact same i i.val j.val hij (inc i)
  refine ⟨⟨v, hv⟩, (same r 0 r.val (Nat.zero_le _) le_rfl).symm.trans ?_⟩
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (Opposite.op ⟨ℓ, r⟩)) x


-- The scalar kernel times the tower is dense in the kernel of each projection.
private theorem sw339_36_density (hM : TowerAt M ℓ) {r s : ℕ+} (hrs : r ≤ s)
    (v : Mlim M ℓ) (hv : v.val r = 0) :
    ∃ w : Mlim M ℓ, w ∈ RingHom.ker (coeffProj ℓ r) • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ)) ∧
      w.val s = v.val s := by
  let φ := ((chartRings0 R).map (precisionHom ℓ hrs).op).hom
  have hφ : Function.Surjective φ := by
    intro a
    obtain ⟨z, rfl⟩ := (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).res_surjective a
    exact ⟨(⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R).res z, Index.ringMap_precision ℓ ⦋0⦌ hrs z⟩
  obtain ⟨_, hk⟩ := sw339_36_baseChange φ hφ (systemModule M ℓ s) (systemModule M ℓ r)
    (M.map (precisionHom ℓ hrs).op) (hM.bc hrs)
  have hx : systemTrans M ℓ hrs (v.val s) = 0 := (v.property hrs).symm.trans hv
  let I := RingHom.ker (coeffProj ℓ r)
  let P := I • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ))
  refine Submodule.smul_induction_on (p := fun x => ∃ w : Mlim M ℓ, w ∈ P ∧ w.val s = x)
    (hk (v.val s) hx) ?_ ?_
  · intro a ha x _
    obtain ⟨z, hz⟩ := (⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R).res_surjective a
    let b : coeffA ℓ := ((labelPresentation ℓ).blocks 0).toHabiroEnvelope z
    have hb : coeffProj ℓ s b = a := (sw339_36_proj ℓ s z).trans hz
    have hbr : coeffProj ℓ r b = 0 :=
      (sw339_36_proj ℓ r z).trans ((Index.ringMap_precision ℓ ⦋0⦌ hrs z).symm.trans
        ((congrArg φ hz).trans (RingHom.mem_ker.mp ha)))
    obtain ⟨w, hw⟩ := sw339_36_lift hM s x
    exact ⟨b • w, Submodule.smul_mem_smul (RingHom.mem_ker.mpr hbr) Submodule.mem_top,
      congrArg₂ (· • ·) hb hw⟩
  · rintro x y ⟨w, hw, hws⟩ ⟨w', hw', hws'⟩
    exact ⟨w + w', P.add_mem hw hw', congrArg₂ (· + ·) hws hws'⟩

private theorem sw339_36_mul (ℓ : Label R) (p q : Polynomial ℤ) :
    coeffScalar ℓ (p * q) = coeffScalar ℓ p * coeffScalar ℓ q := by
  simp only [coeffScalar, map_mul]

-- Continuous division on the image is stable under products.
private def sw339_36_divisors (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (ℓ : Label R) : Submonoid (Polynomial ℤ) where
  carrier := {p | ∀ r : ℕ+, ∃ s : ℕ+, ∀ x y : Mlim M ℓ,
    (coeffScalar ℓ p • x).1 s = (coeffScalar ℓ p • y).1 s → x.1 r = y.1 r}
  one_mem' := by
    intro r
    refine ⟨r, fun x y hxy => ?_⟩
    simpa only [coeffScalar, map_one, one_smul] using hxy
  mul_mem' := by
    intro a b ha hb r
    obtain ⟨s, hs⟩ := hb r
    obtain ⟨t, ht⟩ := ha s
    refine ⟨t, fun x y hxy => hs x y (ht _ _ ?_)⟩
    rwa [sw339_36_mul, mul_smul, mul_smul] at hxy

private theorem sw339_36_factors (hM : TowerAt M ℓ) (n : ℕ) :
    bScalar n ∈ sw339_36_divisors M ℓ ∧ dScalar n ∈ sw339_36_divisors M ℓ := by
  classical
  have ht (m : ℕ) (hm : m ∈ Finset.Icc 2 n) :
      tm m ^ (n / m) ∈ sw339_36_divisors M ℓ :=
    by
      apply Submonoid.pow_mem
      exact tm_division_continuous_Mlim ℓ hM m (Finset.mem_Icc.mp hm).1
  have hb : bScalar n ∈ sw339_36_divisors M ℓ :=
    by
      rw [bScalar]
      exact Submonoid.prod_mem _ fun m hm => ht m (Finset.mem_filter.mp hm).1
  refine ⟨hb, ?_⟩
  rw [← cScalar_mul_bScalar]
  rw [cScalar]
  exact Submonoid.mul_mem _ (Submonoid.prod_mem _ fun m hm =>
    ht m (Finset.mem_filter.mp hm).1) hb

private theorem sw339_36_b_division (hM : TowerAt M ℓ) (ν : Exps ℓ.generators.val.card) :
    ν.b ∈ sw339_36_divisors M ℓ := by
  rw [Exps.b_def]
  exact Submonoid.prod_mem _ fun j _ => (sw339_36_factors hM (ν j)).1

private theorem sw339_36_down {r s : ℕ+} (hrs : r ≤ s) {x y : Mlim M ℓ}
    (he : x.1 s = y.1 s) : x.1 r = y.1 r := by
  rw [x.property hrs, y.property hrs, he]

private theorem sw339_36_at (a : coeffA ℓ) (x : Mlim M ℓ) (r : ℕ+) :
    (a • x).1 r = coeffProj ℓ r a • x.1 r := by rfl

-- Choose a lift of each finite approximation. Continuous division makes its quotient
-- at precision r independent of the chosen approximation past t r.
private theorem sw339_36_closed {p : Polynomial ℤ} (hp : p ∈ sw339_36_divisors M ℓ)
    (v : Mlim M ℓ) (ha : ∀ s : ℕ+, ∃ x : Mlim M ℓ, (coeffScalar ℓ p • x).1 s = v.1 s) :
    ∃ x : Mlim M ℓ, coeffScalar ℓ p • x = v := by
  choose x hx using ha
  choose t ht using (show ∀ r : ℕ+, ∃ s : ℕ+, ∀ x y : Mlim M ℓ,
    (coeffScalar ℓ p • x).1 s = (coeffScalar ℓ p • y).1 s → x.1 r = y.1 r from hp)
  have same (r s : ℕ+) (h : t r ≤ s) : (x (t r)).1 r = (x s).1 r :=
    ht r _ _ ((hx _).trans (sw339_36_down h (hx s)).symm)
  let y : SystemProd M ℓ := fun r => (x (t r)).1 r
  have hy : systemCompat M ℓ y := by
    intro i j hij
    dsimp only [y]
    rw [same i _ (le_max_left _ (t j)), same j _ (le_max_right (t i) _)]
    exact (x _).property hij
  refine ⟨⟨y, hy⟩, Subtype.ext (funext fun r => ?_)⟩
  rw [sw339_36_at]
  dsimp only [y]
  rw [same r _ (le_max_left _ r), ← sw339_36_at]
  exact sw339_36_down (le_max_right _ _) (hx _)

-- Lift a quotient at r first. The error then lies in the transition kernel,
-- hence is divisible by d_r at each higher precision since G_r = d_r F_r.
private theorem sw339_36_divide (hM : TowerAt M ℓ) (r : ℕ+) (v : Mlim M ℓ)
    (hv : ∃ y : systemModule M ℓ r, v.1 r = coeffProj ℓ r (coeffScalar ℓ (dScalar r.val)) • y) :
    ∃ x : Mlim M ℓ, coeffScalar ℓ (dScalar r.val) • x = v := by
  obtain ⟨y, hy⟩ := hv
  obtain ⟨w, hw⟩ := sw339_36_lift hM r y
  let a := coeffScalar ℓ (dScalar r.val)
  let z := v - a • w
  have hz : z.1 r = 0 := sub_eq_zero.mpr (hy.trans (by rw [sw339_36_at, hw]))
  apply sw339_36_closed (sw339_36_factors hM r.val).2
  intro s
  let t := max s r
  have hr : r ≤ t := le_max_right _ _
  obtain ⟨b, hb⟩ := (sw339_36_transition hM hr).2 (z.1 t) ((z.property hr).symm.trans hz)
  obtain ⟨u, hu⟩ := sw339_36_lift hM t b
  have he : (a • u).1 t = z.1 t := by rw [sw339_36_at, hu]; exact hb
  refine ⟨u + w, sw339_36_down (le_max_left s r) ?_⟩
  rw [smul_add]
  exact (eq_sub_iff_add_eq.mp (show (a • u).1 t = v.1 t - (a • w).1 t from he))

end

/-- Paper: Complete Proposition I.2.2.3.2, p. 60. In the fixed presentation `(U, V)` with the
tower hypothesis `TowerAt M ℓ` (finite projective `M_r`, base change in `r`), the divisibility and
eventual vanishing modulo `d_r M_r` of Definition I.2.2.3.1 are equivalent to `D^ν M ⊆ b_ν M` for all `ν` and, for every
`v ∈ M` and `r ≥ 1`, `D^ν(v) ∈ b_ν [r]_q! M` for all sufficiently large `|ν|`. -/
theorem factorialQN_iff (hM : TowerAt M ℓ) (nab : QConnection M ℓ) :
    nab.IsFactorialQN ↔ nab.FactorialCriterion := by
  constructor
  · intro hq
    refine ⟨hq.divisible, fun v r => ?_⟩
    obtain ⟨N, hN⟩ := hq.eventually_zero v r
    refine ⟨N, fun ν hn => ?_⟩
    obtain ⟨w, hw⟩ := hq.divisible ν v
    obtain ⟨x, hx⟩ := sw339_36_divide hM r w (hN ν hn w hw)
    exact ⟨x, by rw [sw339_36_mul, mul_smul, hx, hw]⟩
  · rintro ⟨hd, he⟩
    refine ⟨hd, fun v r => ?_⟩
    obtain ⟨N, hN⟩ := he v r
    refine ⟨N, fun ν hn w hw => ?_⟩
    obtain ⟨x, hx⟩ := hN ν hn
    obtain ⟨s, hs⟩ := sw339_36_b_division hM ν r
    rw [sw339_36_mul, mul_smul] at hx
    refine ⟨x.1 r, (hs w (coeffScalar ℓ (dScalar r.val) • x) ?_).trans
      (sw339_36_at _ _ _)⟩
    rw [hw, hx]

/-- Paper: Complete Proposition I.2.2.3.2, equation (I.2.2.3.3), p. 60. On the special
fibre the condition reads `D̄^ν(v̄) ∈ r! (M/hM)` for all sufficiently large `|ν|`, expressed in `M`
as `D^ν(v) ∈ r! M + h M`. -/
@[expose] def QConnection.ReducedQN (nab : QConnection M ℓ) : Prop :=
  ∀ (v : Mlim M ℓ) (r : ℕ), ∃ N : ℕ, ∀ ν : Exps ℓ.generators.val.card, N ≤ ν.deg →
    ∃ w y : Mlim M ℓ, nab.pow ν v = (r.factorial : ℤ) • w + coeffScalar ℓ h • y

/-- Paper: Complete Proposition I.2.2.3.2, p. 60. The condition on the iterates of each `D̄_i`
separately: `D̄_i^n(v̄) ∈ r! (M/hM)` for all large `n`. -/
@[expose] def QConnection.ReducedQNSeparately (nab : QConnection M ℓ) : Prop :=
  ∀ (i : Fin ℓ.generators.val.card) (v : Mlim M ℓ) (r : ℕ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ w y : Mlim M ℓ, (nab.op i ^ n) v = (r.factorial : ℤ) • w + coeffScalar ℓ h • y

section CrysCHelpers

private theorem crysC_prod_ofFn_single {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (g : Fin n → G) (i : Fin n), (∀ j, j ≠ i → g j = 1) →
      (List.ofFn g).prod = g i
  | 0, _, i, _ => i.elim0
  | n + 1, g, i, h => by
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have : (List.ofFn fun j : Fin n => g j.succ).prod = 1 :=
        List.prod_eq_one (by
          intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact h _ (Fin.succ_ne_zero j))
      rw [this, mul_one]
    | succ i' =>
      have h0 : g 0 = 1 := h 0 (Fin.succ_ne_zero i').symm
      rw [h0, one_mul]
      exact crysC_prod_ofFn_single (fun j : Fin n => g j.succ) i' (fun j hj =>
        h _ (fun e => hj (Fin.succ_injective _ e)))

private theorem crysC_prod_ofFn_move {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (g : Fin n → G), (∀ i j, Commute (g i) (g j)) → ∀ i : Fin n,
      ∃ L : List G, (∀ x ∈ L, ∃ j, x = g j) ∧ (List.ofFn g).prod = L.prod * g i
  | 0, _, _, i => i.elim0
  | n + 1, g, hc, i => by
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      refine ⟨List.ofFn fun j : Fin n => g j.succ, ?_, ?_⟩
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact ⟨j.succ, rfl⟩
      · exact (Commute.list_prod_right _ _ (by
          intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact (hc 0 j.succ))).eq
    | succ i' =>
      obtain ⟨L, hL, hprod⟩ := crysC_prod_ofFn_move (fun j : Fin n => g j.succ)
        (fun a b => hc _ _) i'
      refine ⟨g 0 :: L, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨0, rfl⟩
        · obtain ⟨j, rfl⟩ := hL x hx
          exact ⟨j.succ, rfl⟩
      · rw [hprod, List.prod_cons, mul_assoc]

private theorem crysC_commute_pow {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    {ℓ : Label R} (nab : QConnection M ℓ) (i j : Fin ℓ.generators.val.card) (a b : ℕ) :
    Commute (nab.op i ^ a) (nab.op j ^ b) := by
  have h : Commute (nab.op i) (nab.op j) := by
    refine AddMonoidHom.ext fun v => ?_
    exact nab.commute i j v
  exact h.pow_pow a b

private theorem crysC_pow_mem {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    {ℓ : Label R} (nab : QConnection M ℓ) (S : Set (Mlim M ℓ))
    (hS : ∀ j x, x ∈ S → nab.D j x ∈ S) (ν : Exps ℓ.generators.val.card)
    (v : Mlim M ℓ) (i : Fin ℓ.generators.val.card) (hi : (nab.op i ^ ν i) v ∈ S) :
    nab.pow ν v ∈ S := by
  have hpow : ∀ (j : Fin ℓ.generators.val.card) (n : ℕ) x, x ∈ S → (nab.op j ^ n) x ∈ S := by
    intro j n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ]
      exact ih _ (hS j x hx)
  obtain ⟨L, hL, hprod⟩ := crysC_prod_ofFn_move
    (fun j : Fin ℓ.generators.val.card => nab.op j ^ ν j)
    (fun a b => crysC_commute_pow nab a b _ _) i
  have hlist : ∀ (L : List (AddMonoid.End (Mlim M ℓ))),
      (∀ x ∈ L, ∃ j, x = nab.op j ^ ν j) → ∀ y ∈ S, L.prod y ∈ S := by
    intro L
    induction L with
    | nil => intro _ y hy; simpa using hy
    | cons a L ih =>
      intro hL y hy
      rw [List.prod_cons]
      obtain ⟨j, rfl⟩ := hL a List.mem_cons_self
      exact hpow j _ _ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) y hy)
  unfold QConnection.pow
  rw [hprod]
  exact hlist L hL _ hi

end CrysCHelpers

/-- Paper: Complete Proposition I.2.2.3.2, p. 61. "It is equivalent to imposing the condition on
the iterates of each `D̄_i` separately": there are finitely many commuting operators, preserving
the multiples of `r!`. The tower hypothesis is the printed setting; the elementary reduction does
not itself use cancellation. -/
theorem reducedQN_iff (hM : TowerAt M ℓ) (nab : QConnection M ℓ) :
    nab.ReducedQN ↔ nab.ReducedQNSeparately := by
  constructor
  · intro hred i v r
    obtain ⟨N, hN⟩ := hred v r
    refine ⟨N, fun n hn => ?_⟩
    let ν : Exps ℓ.generators.val.card := Finsupp.single i n
    have hdeg : ν.deg = n := by
      show ∑ j, (Finsupp.single i n : Fin ℓ.generators.val.card →₀ ℕ) j = n
      simp [Finsupp.single_apply]
    have hpow : nab.pow ν = nab.op i ^ n := by
      unfold QConnection.pow
      rw [crysC_prod_ofFn_single _ i]
      · show nab.op i ^ (Finsupp.single i n : Fin ℓ.generators.val.card →₀ ℕ) i = nab.op i ^ n
        rw [Finsupp.single_eq_same]
      · intro j hj
        have : (Finsupp.single i n : Fin ℓ.generators.val.card →₀ ℕ) j = 0 :=
          Finsupp.single_eq_of_ne hj
        show nab.op j ^ (Finsupp.single i n : Fin ℓ.generators.val.card →₀ ℕ) j = 1
        rw [this, pow_zero]
    have := hN ν (by rw [hdeg]; exact hn)
    rw [hpow] at this
    exact this
  · intro hsep v r
    choose N hN using fun i => hsep i v r
    set N0 : ℕ := ∑ i, N i with hN0
    refine ⟨Fintype.card (Fin ℓ.generators.val.card) * N0 + 1, fun ν hν => ?_⟩
    have hex : ∃ i, N0 < ν i := by
      by_contra hcon
      push Not at hcon
      have : ν.deg ≤ Fintype.card (Fin ℓ.generators.val.card) * N0 := by
        unfold Exps.deg
        calc ∑ i, ν i ≤ ∑ _i : Fin ℓ.generators.val.card, N0 := Finset.sum_le_sum fun i _ => hcon i
          _ = _ := by simp
      omega
    obtain ⟨i, hi⟩ := hex
    let S : Set (Mlim M ℓ) := {x | ∃ w y : Mlim M ℓ,
      x = (r.factorial : ℤ) • w + coeffScalar ℓ h • y}
    have hS : ∀ j x, x ∈ S → nab.D j x ∈ S := by
      rintro j x ⟨w, y, rfl⟩
      refine ⟨nab.D j w, nab.D j y, ?_⟩
      rw [map_add, map_zsmul]
      congr 1
      exact nab.habiro_linear j _ y
    have hmem : (nab.op i ^ ν i) v ∈ S := by
      have hle : N i ≤ ν i := by
        have : N i ≤ N0 := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact hN i (ν i) hle
    exact crysC_pow_mem nab S hS ν v i hmem

section

private theorem sw339_36_eval_b {n : ℕ} (ν : Exps n) : Polynomial.eval 1 ν.b = 1 := by
  rw [Exps.b_def, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun i _ => bScalar_eval_one (ν i)

private theorem sw339_36_special (p : Polynomial ℤ) (x : Mlim M ℓ) :
    ∃ y : Mlim M ℓ, coeffScalar ℓ p • x =
      Polynomial.eval 1 p • x + coeffScalar ℓ h • y := by
  have hd : h ∣ p - Polynomial.C (Polynomial.eval 1 p) := by
    simpa only [h, map_one] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (a := 1) (p := p))
  obtain ⟨q, hq⟩ := hd
  have hp : p = Polynomial.C (Polynomial.eval 1 p) + h * q := by
    rw [← hq, add_sub_cancel]
  refine ⟨coeffScalar ℓ q • x, ?_⟩
  conv_lhs => rw [hp]
  have hc (z : ℤ) : Polynomial.C z = (z : Polynomial ℤ) := by
    simpa only [Int.cast_id] using (map_intCast (Polynomial.C (R := ℤ)) z)
  simp only [coeffScalar, map_add, map_mul, hc, map_intCast,
    add_smul, mul_smul, Int.cast_smul_eq_zsmul]

end

/-- Paper: Complete Proposition I.2.2.3.2, p. 60 and its proof, p. 61. On the special fibre the
divisibility of Definition I.2.2.3.1 is automatic (`b_ν(1) = 1`), and the vanishing of the quotients for large
`|ν|` modulo `r!` is ordinary divided power quasi-nilpotence: every `h`-factorially
quasi-nilpotent connection satisfies the reduced condition, and `D^ν M ⊆ b_ν M + h M` always. -/
theorem factorialQN_special_fibre (hM : TowerAt M ℓ) (nab : QConnection M ℓ) :
    (∀ (ν : Exps ℓ.generators.val.card) (v : Mlim M ℓ),
      ∃ w y : Mlim M ℓ, coeffScalar ℓ ν.b • w + coeffScalar ℓ h • y = nab.pow ν v) ∧
    (nab.IsFactorialQN → nab.ReducedQN) := by
  constructor
  · intro ν v
    let x := nab.pow ν v
    obtain ⟨y, hy⟩ := sw339_36_special ν.b x
    rw [sw339_36_eval_b, one_smul] at hy
    refine ⟨x, -y, ?_⟩
    rw [smul_neg, hy, add_neg_cancel_right]
  · intro hq v r
    cases r with
    | zero =>
      refine ⟨0, fun ν _ => ⟨nab.pow ν v, 0, ?_⟩⟩
      rw [Nat.factorial_zero, Nat.cast_one, one_smul, smul_zero, add_zero]
    | succ r =>
      obtain ⟨N, hN⟩ := ((factorialQN_iff hM nab).mp hq).2 v ⟨r + 1, Nat.succ_pos _⟩
      refine ⟨N, fun ν hn => ?_⟩
      obtain ⟨w, hw⟩ := hN ν hn
      obtain ⟨y, hy⟩ := sw339_36_special (ν.b * dScalar (r + 1)) w
      rw [Polynomial.eval_mul, sw339_36_eval_b, one_mul, ← cScalar_mul_bScalar,
        Polynomial.eval_mul, bScalar_eval_one, mul_one, cScalar_eval_one, cScalar_mul_bScalar] at hy
      exact ⟨w, y, hw.trans hy⟩

end Criterion

/-! ## Crystals and connections (Theorem I.2.2.3.3) -/

section Systems

open scoped Classical

variable {M N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ ℓ' : Label R}

variable (R) in
/-- Paper: Complete Theorem I.2.2.3.3 and the tensor formula (I.2.2.3.8), p. 62. The tensor
product of stratified modules with connections has the connection
`D_i(v ⊗ w) = D_i v ⊗ w + v ⊗ D_i w + h X_i D_i v ⊗ D_i w` on pure tensors, and the tensor unit
has the Jackson derivative `D_i(1) = 0` (so `D_i(a·1) = ∂_{q,i}(a)·1`). -/
@[expose] def TensorUnitRules : Prop :=
  (∀ (P Q T : ConnPair R) (φ : T.X ≅ Stratified.tensor P.X Q.X) (ℓ : Label R)
      (i : Fin ℓ.generators.val.card) (x : Mlim T.X.M ℓ) (v : Mlim P.X.M ℓ) (w : Mlim Q.X.M ℓ),
    MlimMap φ.hom.hom ℓ x = mtmul v w →
      MlimMap φ.hom.hom ℓ ((T.nab ℓ).D i x) =
        mtmul ((P.nab ℓ).D i v) w + mtmul v ((Q.nab ℓ).D i w) +
          coeffHX ℓ i • mtmul ((P.nab ℓ).D i v) ((Q.nab ℓ).D i w)) ∧
  (∀ (T : ConnPair R) (φ : T.X ≅ Stratified.unit R) (ℓ : Label R)
      (i : Fin ℓ.generators.val.card) (x : Mlim T.X.M ℓ),
    MlimMap φ.hom.hom ℓ x = unitOne ℓ → MlimMap φ.hom.hom ℓ ((T.nab ℓ).D i x) = 0)

variable (R) in
/-- Paper: Complete Theorem I.2.2.3.3, p. 61. Crystals and connections, as stated for the
canonical symmetric monoidal structures. The forgetful functor from stratified modules with
connections to stratified modules, and the forgetful functor to systems (forgetting the
stratification), are equivalences; both are braided (strong monoidal with compatibility with the
symmetry) for the structures of `instSymmetricCategoryConnPair`, `instSymmetricCategorySystem`
and `instSymmetricCategoryStratified`; and the tensor connection satisfies the rules of equation
(I.2.2.3.8) (`TensorUnitRules`). A stratification determines the connection through
`D_i(v) = ∂_{q,Y_i} ε₀₁(1 ⊗ v)|_{Y = X}` (equation (I.2.2.3.6)) and, conversely, the Taylor formula
`ε₀₁(1 ⊗ v) = ∑_ν N_ν(X, Y) D^ν(v)/b_ν` (equation (I.2.2.3.5), the `taylor` field of `ConnPair`)
reconstructs the stratification from a system.

Deviation: the symmetric monoidal structures on `System R` and `ConnPair R` are the canonical
ones, induced from presheaves of modules (the tensor connection of equation (I.2.2.3.8) is
obtained from the auxiliary lemma `exists_tensorConnection`, which constructs the connection
on the limit from the pure-tensor formula of the printed proof). -/
@[expose] def ConnectionConclusion : Prop :=
  (ConnPair.toStratified R).IsEquivalence ∧ (ConnPair.toSystem R).IsEquivalence ∧
  Nonempty (ConnPair.toStratified R).Braided ∧ Nonempty (ConnPair.toSystem R).Braided ∧
  TensorUnitRules R

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. Crystals and connections: the equivalences of
stratified modules with connections with stratified modules and with systems, compatibly with
the tensor product, unit and symmetry.
Forward proof: `Masullo.PartI.Chapter2.Crystals`, from the Taylor isomorphism and the Jackson
extraction of `Series.lean` (`last_extract`, `last_ext`), as in the proof on p. 61
(equations (I.2.2.3.6), (I.2.2.3.7)). -/
theorem crystals_connections : ConnectionConclusion R := by
  obtain ⟨hF, hG⟩ := connection_equivalences (R := R)
    (fun _ _ hM r x => sw339_36_lift hM r x)
    (fun _ _ hM _ _ hrs v hv => sw339_36_density hM hrs v hv)
  refine ⟨hF, hG, ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  constructor
  · intro P Q T φ ℓ i x v w h
    have hm := stratified_map_commutes T (ConnPair.tensor P Q) φ.hom ℓ i x
    exact hm.trans ((congrArg (((ConnPair.tensor P Q).nab ℓ).D i) h).trans
      (tensorConn_D (TowerAt.of_finiteCartesian P.X.cart ℓ)
        (TowerAt.of_finiteCartesian Q.X.cart ℓ) (P.nab ℓ) (Q.nab ℓ) i v w))
  · intro T φ ℓ i x h
    have hm := stratified_map_commutes T (ConnPair.unit R) φ.hom ℓ i x
    exact hm.trans ((congrArg (((ConnPair.unit R).nab ℓ).D i) h).trans (unitConn_D ℓ i))

section
open Functor.LaxMonoidal Functor.Monoidal BraidedCategory

private theorem sw339_36_inverse {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    (e : A ≌ B) [e.functor.Braided] : Nonempty e.inverse.Braided := by
  let := e.inverseMonoidal
  refine ⟨{ braided := ?_ }⟩
  intro X Y
  apply e.functor.map_injective
  have hn : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
      e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
    e.counitIso.hom.naturality (β_ X Y).hom
  rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (e.counitIso.hom.app (Y ⊗ X)),
    Category.assoc, Category.assoc, hn, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
    ← Category.assoc, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
    Functor.map_braiding]
  simp only [Category.assoc, μ_δ_assoc]
  exact congrArg (fun f => Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X)
    (e.inverse.obj Y) ≫ f) (braiding_naturality (e.counitIso.hom.app X) (e.counitIso.hom.app Y))

end

variable (R) in
/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The category of finite locally free `q`-crystals is
equivalent to the category of systems, by a symmetric monoidal equivalence (a braided equivalence
functor) compatible with the module in degree zero. -/
theorem crystals_systems : ∃ E : Crys R ≌ System R, Nonempty E.functor.Braided ∧
    Nonempty (E.functor ⋙ System.forgetM ≅ Crys.toPresheaf R ⋙ degZero R) := by
  obtain ⟨E, ⟨bE⟩, e, -⟩ := crystals_stratifications R
  obtain ⟨hF, hG, ⟨bF⟩, ⟨bG⟩, -⟩ := crystals_connections (R := R)
  let F := (ConnPair.toStratified R).asEquivalence
  let G := (ConnPair.toSystem R).asEquivalence
  let : F.functor.Braided := bF
  obtain ⟨bI⟩ := sw339_36_inverse F
  have hb : ((E.functor ⋙ F.inverse) ⋙ ConnPair.toSystem R).Braided := inferInstance
  refine ⟨(E.trans F.symm).trans G, ⟨hb⟩, ⟨?_⟩⟩
  · let H := Stratified.forgetM (R := R)
    have c : (F.inverse ⋙ F.functor) ⋙ H ≅ H :=
      Functor.isoWhiskerRight F.counitIso H ≪≫ H.leftUnitor
    exact Functor.isoWhiskerLeft E.functor c ≪≫ e

/-! ### Joint witnesses -/

section
open Opposite AlgebraicGeometry Masullo.Foundations

private theorem sw339_36_smooth : Descent.smoothSchemes (Spec (CommRingCat.of (Polynomial ℤ))) := by
  show Smooth (specZIsTerminal.from _)
  rw [show specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) from specZIsTerminal.hom_ext _ _,
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.Smooth ℤ (Polynomial ℤ) := ⟨inferInstance, inferInstance⟩
  exact RingHom.smooth_algebraMap.mpr this

-- Use the identity étale chart of the affine line and transport X to the small model.
private theorem sw339_36_line :
    ∃ (Y : Descent.smoothSchemes.FullSubcategory) (ℓ : Label (etaleRings Y)),
      ℓ.generators.val.card = 1 ∧ Nontrivial ((etaleRings Y).obj ℓ.chart).obj ∧
        Nonempty (((etaleRings Y).obj ℓ.chart).obj →+* ℤ) := by
  let Y : Descent.smoothSchemes.FullSubcategory := ⟨_, sw339_36_smooth⟩
  let E := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  let W : Y.obj.AffineEtale := ChartSite.AffineEtale.whole (CommRingCat.of (Polynomial ℤ))
  let c := E.functor.obj (op W)
  let f : (Descent.chartRings Y).obj (op W) ≅ (etaleRings Y).obj c :=
    (Descent.chartRings Y).mapIso (E.unitIso.app (op W))
  let e : Polynomial ℤ ≃+* ((etaleRings Y).obj c).obj :=
    ((ObjectProperty.ι _).mapIso f).commRingCatIsoToRingEquiv
  let V : Finset ((etaleRings Y).obj c).obj := {e Polynomial.X}
  have hV : V ∈ generatingSets ((etaleRings Y).obj c).obj := by
    show Algebra.adjoin ℤ (V : Set ((etaleRings Y).obj c).obj) = ⊤
    rw [show (V : Set ((etaleRings Y).obj c).obj) = e.toIntAlgEquiv.toAlgHom '' {Polynomial.X}
      from (Finset.coe_singleton _).trans Set.image_singleton.symm, ← AlgHom.map_adjoin,
      Polynomial.adjoin_X, Algebra.map_top, AlgHom.range_eq_top]
    exact e.surjective
  exact ⟨Y, ⟨c, ⟨V, hV⟩⟩, Finset.card_singleton _, e.symm.toRingHom.domain_nontrivial,
    ⟨(Polynomial.evalRingHom 0).comp e.symm.toRingHom⟩⟩

end

section
open Scholze.RelativeNerve

private theorem sw339_36_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : Polynomial ℤ) :
    jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a := by
  exact Finsupp.lsum_single (Polynomial ℤ) (fun d : Fin e →₀ ℕ =>
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem sw339_36_partial (ℓ : Label R) (i j : Fin ℓ.generators.val.card) :
    coeffPartial ℓ i (coeffX ℓ j) = if j = i then 1 else 0 := by
  let k := fun u : Fin ℓ.generators.val.card => finProdFinEquiv ((0 : Fin (0 + 1)), u)
  have hj : jacksonPolynomial (k i) (MvPolynomial.X (k j)) =
      if j = i then 1 else 0 := by
    by_cases he : j = i
    · subst j
      rw [ite_eq_left rfl, ← pow_one (MvPolynomial.X (k i) :
        MvPolynomial (Fin ((0 + 1) * ℓ.generators.val.card)) (Polynomial ℤ)), jacksonPolynomial_X_pow]
      simp only [qInt_eq_sum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
        map_one, mul_one]
    · have hn : k j ≠ k i := fun h => he (congrArg Prod.snd (finProdFinEquiv.injective h))
      rw [ite_eq_right he, MvPolynomial.X, sw339_36_monomial, Finsupp.single_eq_of_ne' hn,
        qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
  let U := (labelPresentation ℓ).blocks 0
  have hd := envelopePartial_of U (k i)
    (algebraMap (MvPolynomial (Fin ((0 + 1) * ℓ.generators.val.card)) (Polynomial ℤ))
      (U.toAmbient.Bf U.J) (MvPolynomial.X (k j)))
  rw [fractionPartial_coeff, hj] at hd
  split_ifs at hd ⊢ <;> simp only [map_one, map_zero] at hd <;> exact hd

private theorem sw339_36_DX (ℓ : Label R) (i : Fin ℓ.generators.val.card) :
    (unitConn ℓ).D i (coeffX ℓ i • unitOne ℓ) = unitOne ℓ := by
  rw [QConnection.leibniz, unitConn_D, smul_zero, add_zero, sw339_36_partial, ite_eq_left rfl, one_smul]

end

section
open scoped TensorProduct

private theorem sw339_36_cancel_h {P T : Type} [CommRing P] [Algebra (Polynomial ℤ) P]
    [CommRing T] [Algebra (Polynomial ℤ) T] {U : Presentation P T} {A : CommAlgCat.{0} P}
    (X : OrderRing U A) (r : ℕ+) (x : A)
    (hx : Ideal.Quotient.mk (X.G (r.val + 1)) (parameter A * x) = 0) :
    Ideal.Quotient.mk (X.G r.val) x = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply X.G_colon_pow r 1
  apply Submodule.mem_colon_singleton.mpr
  simpa only [PNat.val_ofNat, pow_one, smul_eq_mul, mul_comm] using
    (Ideal.Quotient.eq_zero_iff_mem.mp hx)

-- If hX vanishes at every precision, the colon formula kills X one step lower.
-- This contradicts D(X) = 1 after augmentation.
private theorem sw339_36_HX (ℓ : Label R) (i : Fin ℓ.generators.val.card)
    (hn : Nontrivial (R.obj ℓ.chart).obj) : ∃ r : ℕ+, coeffProj ℓ r (coeffHX ℓ i) ≠ 0 := by
  by_contra! hz
  let U := (labelPresentation ℓ).blocks 0
  let x : U.toAmbient.Bf U.J := varB (labelPresentation ℓ) 0 0 i
  have hmul : coeffHX ℓ i = U.toHabiroEnvelope (parameter (U.toAmbient.Bf U.J) * x) := by
    exact congrArg U.toHabiroEnvelope (map_mul (algebraMap
      (MvPolynomial (Fin ((0 + 1) * ℓ.generators.val.card)) (Polynomial ℤ)) (U.toAmbient.Bf U.J))
        (MvPolynomial.C h) (MvPolynomial.X (finProdFinEquiv ((0 : Fin (0 + 1)), i))))
  have hx : coeffX ℓ i • unitOne ℓ = 0 := by
    refine Subtype.ext (funext fun r => ?_)
    have hzero := hz (r + 1)
    rw [hmul] at hzero
    have hq : Ideal.Quotient.mk (U.fractional.G (r.val + 1))
        (parameter (U.toAmbient.Bf U.J) * x) = 0 := hzero
    have hxr : coeffProj ℓ r (coeffX ℓ i) = 0 := sw339_36_cancel_h U.fractional r x hq
    rw [sw339_36_at, hxr, zero_smul]
    rfl
  have he := sw339_36_DX ℓ i
  rw [hx, map_zero] at he
  let t : Index R := ⟨⟨ℓ, 1⟩, ⦋0⦌⟩
  have : Nontrivial (R.obj t.chart.label.chart).obj := hn
  have : Nontrivial t.ring := t.augmentation.domain_nontrivial
  exact zero_ne_one (α := t.ring) (congrArg (fun z => z.val (1 : ℕ+)) he)

private theorem sw339_36_tensor_ne {A : Type} [CommRing A] {a : A} (ha : a ≠ 0) :
    a • ((1 : A) ⊗ₜ[A] (1 : A)) ≠ 0 := by
  intro he
  have h := congrArg (TensorProduct.lid A A) he
  rw [map_smul, TensorProduct.lid_tmul, one_smul, smul_eq_mul, mul_one, map_zero] at h
  exact ha h

end

section
open Opposite AlgebraicGeometry Masullo.Foundations

-- Restrict the disjoint union of two lines to its first component.
private theorem sw339_36_projection :
    ∃ (Y : Descent.smoothSchemes.FullSubcategory)
      (c c' : SmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)) (f : c ⟶ c')
      (x y : ((etaleRings Y).obj c).obj),
      x ≠ y ∧ ((etaleRings Y).map f).hom.hom x = ((etaleRings Y).map f).hom.hom y ∧
      Nontrivial ((etaleRings Y).obj c').obj := by
  let A := Polynomial ℤ
  let B := Fin 2 → A
  let p := CommRingCat.ofHom (algebraMap A B)
  let q := CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin 2 => A) 0)
  have het : Algebra.Etale A B := inferInstanceAs (Algebra.Etale (Polynomial ℤ)
    (Fin 2 → Polynomial ℤ))
  have : Etale (Spec.map p) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het)
  let Y : Descent.smoothSchemes.FullSubcategory := ⟨_, sw339_36_smooth⟩
  let U : Y.obj.AffineEtale := Scheme.AffineEtale.mk (Spec.map p)
  let V : Y.obj.AffineEtale := ChartSite.AffineEtale.whole (CommRingCat.of A)
  have hp : Spec.map q ≫ Spec.map p = 𝟙 (Spec (CommRingCat.of A)) := by
    rw [← Spec.map_comp, show p ≫ q = 𝟙 _ from rfl, Spec.map_id]
  let g : V ⟶ U := MorphismProperty.CostructuredArrow.homMk q.op trivial hp
  let E := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  let F := Descent.chartRings Y ⋙ ObjectProperty.ι _
  let e := (F.mapIso (E.unitIso.app (op U))).commRingCatIsoToRingEquiv
  let e' := (F.mapIso (E.unitIso.app (op V))).commRingCatIsoToRingEquiv
  let x : B := fun _ => Polynomial.X
  let y : B := fun t => if t = 0 then Polynomial.X else Polynomial.X + 1
  have hxy : x ≠ y := by
    intro h
    have hw := congrFun h 1
    simp [x, y] at hw
  have he : (F.map g.op).hom x = (F.map g.op).hom y := rfl
  have hw := congrArg F.map (E.unitIso.hom.naturality g.op)
  rw [Functor.map_comp, Functor.map_comp] at hw
  refine ⟨Y, E.functor.obj (op U), E.functor.obj (op V), E.functor.map g.op, e x, e y,
    e.injective.ne hxy, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom hw x).symm.trans
      ((congrArg e' he).trans (ConcreteCategory.congr_hom hw y))
  · have : Nontrivial (F.obj ((𝟭 _).obj (op V))) := inferInstanceAs (Nontrivial (Polynomial ℤ))
    exact e'.symm.toRingHom.domain_nontrivial

private theorem sw339_36_labels {c c' : C} (f : c ⟶ c') (x y : (R.obj c).obj)
    (hxy : x ≠ y) (he : (R.map f).hom.hom x = (R.map f).hom.hom y)
    (hn : Nontrivial (R.obj c').obj) :
    ∃ (ℓ ℓ' : Label R) (g : ℓ ⟶ ℓ') (i j : Fin ℓ.generators.val.card),
      i ≠ j ∧ labelFun g i = labelFun g j ∧ Nontrivial (R.obj ℓ'.chart).obj := by
  obtain ⟨V⟩ := (generatingSets_filtered (R.obj c)).nonempty
  let Z := V.val ∪ {x, y}
  have hle : V.val ⊆ Z := Finset.subset_union_left
  let T : generatingSets (R.obj c).obj := ⟨Z,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono hle))⟩
  obtain ⟨W, hw⟩ := exists_targetStage (R.map f) T
  let a : T.val := ⟨x, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
  let b : T.val := ⟨y, Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))⟩
  refine ⟨⟨c, T⟩, ⟨c', W⟩, ⟨f, hw⟩, T.val.equivFin a, T.val.equivFin b,
    T.val.equivFin.injective.ne (fun h => hxy (congrArg Subtype.val h)), ?_, hn⟩
  show labelMap (R.map f) T W hw (T.val.equivFin a) =
    labelMap (R.map f) T W hw (T.val.equivFin b)
  simp only [labelMap, Equiv.symm_apply_apply]
  exact congrArg W.val.equivFin (Subtype.ext he)

private theorem sw339_36_mixed (g : ℓ ⟶ ℓ') (i j : Fin ℓ.generators.val.card)
    (hij : i ≠ j) (hn : Nontrivial (R.obj ℓ'.chart).obj) :
    coeffHX ℓ' (labelFun g i) • Mmap (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) g
      ((unitConn ℓ).D i ((unitConn ℓ).D j (coeffX ℓ i • coeffX ℓ j • unitOne ℓ))) ≠ 0 := by
  have he : Mmap (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) g (unitOne ℓ) =
      unitOne ℓ' := by
    refine Subtype.ext (funext fun r => ?_)
    exact PresheafOfModules.unit_map_one (R := (chartRings0 R) ⋙ forget₂ _ _)
      (labelChartHom g r).op
  rw [QConnection.leibniz, sw339_36_DX, coeffSigma_def, sw339_36_partial,
    ite_eq_right hij, zero_smul, mul_zero, add_zero, zero_add, sw339_36_DX, he]
  obtain ⟨r, hr⟩ := sw339_36_HX ℓ' (labelFun g i) hn
  intro h
  exact hr ((mul_one _).symm.trans (congrArg (fun z => z.val r) h))

end

/-- Paper: Complete Equation (I.2.2.3.4), p. 61. Joint non-vacuity witness for the change of
presentation: two distinct generators `i ≠ j` with the same image under a map of labels, and a
stratified module with connection for which the mixed correction term `h X'_u D_i D_j v` is
nonzero. (On the product of the two presenting variables the correction is `h X`, nonzero
already modulo `G_2`; the example is two copies of the line over the line with labels `(x, x)` and
`(x, x + 1)` restricted to the first component, with the unit crystal.) -/
theorem collision_witness :
    ∃ (Y : Descent.smoothSchemes.FullSubcategory) (ℓ ℓ' : Label (etaleRings Y))
      (g : ℓ ⟶ ℓ') (i j : Fin ℓ.generators.val.card) (P : ConnPair (etaleRings Y))
      (v : Mlim P.X.M ℓ), i ≠ j ∧ labelFun g i = labelFun g j ∧
      coeffHX ℓ' (labelFun g i) • Mmap P.X.M g
        ((P.nab ℓ).D i ((P.nab ℓ).D j v)) ≠ 0 := by
  obtain ⟨Y, c, c', f, x, y, hxy, he, hn⟩ := sw339_36_projection
  obtain ⟨ℓ, ℓ', g, i, j, hij, hg, hn'⟩ := sw339_36_labels f x y hxy he hn
  refine ⟨Y, ℓ, ℓ', g, i, j, ConnPair.unit _, coeffX ℓ i • coeffX ℓ j • unitOne ℓ,
    hij, hg, ?_⟩
  exact sw339_36_mixed g i j hij hn'

section

private theorem sw339_36_condition (nab : QConnection M ℓ) (hq : nab.IsFactorialQN)
    (x : Mlim M ℓ) (u : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hu : ∀ ν, coeffScalar ℓ ν.b • u ν = nab.pow ν x) : SeriesCondition ℓ u := by
  intro r
  obtain ⟨N, hN⟩ := hq.eventually_zero x r
  exact ⟨N, fun ν hn => hN ν hn _ (hu ν)⟩

private theorem sw339_36_series (hM : TowerAt M ℓ) (nab : QConnection M ℓ)
    (hq : nab.IsFactorialQN) (v : Mlim M ℓ) (i : Fin ℓ.generators.val.card)
    (hd : nab.D i v ≠ 0) :
    ∃ w : Exps ℓ.generators.val.card → Mlim M ℓ, SeriesCondition ℓ w ∧
      (∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v) ∧ ∃ r, seriesAt ℓ w r ≠ 0 := by
  choose w hw using fun ν => hq.divisible ν v
  have hs := sw339_36_condition nab hq v w hw
  refine ⟨w, hs, hw, ?_⟩
  by_contra! hz
  let μ : Exps ℓ.generators.val.card := Finsupp.single i 1
  have he : w μ = 0 := by
    refine Subtype.ext (funext fun r => ?_)
    obtain ⟨s, h⟩ := series_coefficient_continuous ℓ hM μ r
    exact h w _ hs (seriesCondition_zero ℓ) ((hz s).trans (seriesAt_zero ℓ s).symm)
  have hp : nab.pow μ = nab.op i := by
    rw [QConnection.pow_def, crysC_prod_ofFn_single _ i]
    · exact (congrArg (fun n : ℕ => nab.op i ^ n) (show μ i = 1 from Finsupp.single_eq_same)).trans (pow_one _)
    · intro j hj
      have : μ j = 0 := Finsupp.single_eq_of_ne hj
      rw [this, pow_zero]
  have hm := hw μ
  rw [he, smul_zero, hp] at hm
  exact hd hm.symm

end

/-- Paper: Complete Lemma I.2.2.2.2 and Definition I.2.2.3.1, pp. 59–60. Joint non-vacuity
witness on the line: the unit crystal with `v = X`, whose expansion is `X + N_1` and `D(X) = 1`.
There is a nonzero derivative, an admissible family of coefficients whose coefficientwise
`b_ν`-multiples are the iterates of `D`, a nonzero series, the factorial criterion and the
reduced quasi-nilpotence of the separate iterates, jointly on a one-variable label. -/
theorem line_witness :
    ∃ (Y : Descent.smoothSchemes.FullSubcategory) (ℓ : Label (etaleRings Y))
      (i : Fin ℓ.generators.val.card) (P : ConnPair (etaleRings Y)),
      ℓ.generators.val.card = 1 ∧ P.X = Stratified.unit (etaleRings Y) ∧
      ∃ (v : Mlim P.X.M ℓ) (w : Exps ℓ.generators.val.card → Mlim P.X.M ℓ),
        (P.nab ℓ).D i v ≠ 0 ∧ SeriesCondition ℓ w ∧
        (∀ ν, coeffScalar ℓ ν.b • w ν = (P.nab ℓ).pow ν v) ∧
        (∃ r, seriesAt ℓ w r ≠ 0) ∧
        (P.nab ℓ).FactorialCriterion ∧ (P.nab ℓ).ReducedQNSeparately := by
  obtain ⟨Y, ℓ, hc, hn, -⟩ := sw339_36_line
  let i : Fin ℓ.generators.val.card := ⟨0, by rw [hc]; decide⟩
  have h1 : unitOne ℓ ≠ 0 := by
    let t : Index (etaleRings Y) := ⟨⟨ℓ, 1⟩, ⦋0⦌⟩
    have : Nontrivial ((etaleRings Y).obj t.chart.label.chart).obj := hn
    have : Nontrivial t.ring := t.augmentation.domain_nontrivial
    intro he
    exact one_ne_zero (α := t.ring) (congrArg (fun z => z.val (1 : ℕ+)) he)
  let v := coeffX ℓ i • unitOne ℓ
  have hd : (unitConn ℓ).D i v ≠ 0 := (sw339_36_DX ℓ i).symm ▸ h1
  obtain ⟨w, hw, hp, hs⟩ := sw339_36_series (TowerAt.unit ℓ) (unitConn ℓ)
    (unitConn_quasiNilpotent ℓ) v i hd
  exact ⟨Y, ℓ, i, ConnPair.unit _, hc, rfl, v, w, hd, hw, hp, hs,
    (factorialQN_iff (TowerAt.unit ℓ) _).mp (unitConn_quasiNilpotent ℓ),
    (reducedQN_iff (TowerAt.unit ℓ) _).mp
      ((factorialQN_special_fibre (TowerAt.unit ℓ) _).2 (unitConn_quasiNilpotent ℓ))⟩

/-! ### The derivative identities of the proof (equations (I.2.2.3.6)–(I.2.2.3.7)) -/

section

private theorem sw339_36_pure_one (ℓ : Label R) (a : ℕ) (r : ℕ+) (v : systemModule M ℓ r) :
    pureB M ℓ a r 1 v = powUnit M ℓ a r v := by
  exact one_smul ((cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌) (powUnit M ℓ a r v)

private theorem sw339_36_newton_zero (ℓ : Label R) : newtonB (labelPresentation ℓ) 0 = 1 := by
  have h := newtonAt_spec (labelPresentation ℓ) 1 0 1 (by decide) 0
  simp only [Exps.c_zero, map_one, one_mul, newtonNumeratorAt, Exps.zero_apply,
    Finset.range_zero, Finset.prod_empty, Finset.prod_const_one] at h
  exact h

private theorem sw339_36_compat_one (hM : TowerAt M ℓ) (x : Mlim M ℓ) :
    powCompat ℓ hM 1 (fun r => pureB M ℓ 1 r 1 (x.1 r)) := by
  let w : Exps ℓ.generators.val.card → Mlim M ℓ := fun ν => if ν = 0 then x else 0
  have hw : SeriesCondition ℓ w := by
    intro r
    refine ⟨1, fun ν hn => ?_⟩
    have hν : ν ≠ 0 := by
      rintro rfl
      rw [Exps.deg_zero] at hn
      omega
    exact ⟨0, by rw [show w ν = 0 from ite_eq_right hν, smul_zero]; rfl⟩
  have he : seriesAt ℓ w = fun r => pureB M ℓ 1 r 1 (x.1 r) := by
    funext r
    rw [seriesAt, finsum_eq_single _ 0]
    · rw [show w 0 = x from ite_eq_left rfl]
      exact congrArg (fun b => pureB M ℓ 1 r b (x.1 r)) (sw339_36_newton_zero ℓ)
    · intro ν hn
      rw [show w ν = 0 from ite_eq_right hn, newtonTerm]
      have hz : powUnit M ℓ 1 r ((0 : Mlim M ℓ).1 r) = 0 := map_zero _
      rw [hz, smul_zero]
  rw [← he]
  intro r s hrs
  exact seriesAt_compat ℓ hM w hw hrs

end

section
open Scholze.RelativeNerve

private def sw339_36_inc {n : ℕ} (i : Fin n) (ν : Exps n) : Exps n :=
  Finsupp.update (ν : Fin n →₀ ℕ) i (ν i + 1)

private theorem sw339_36_inc_apply {n : ℕ} (i : Fin n) (ν : Exps n) (j : Fin n) :
    sw339_36_inc i ν j = if j = i then ν i + 1 else ν j :=
  Finsupp.update_apply (ν : Fin n →₀ ℕ) i (ν i + 1) j

private theorem sw339_36_dec_inc {n : ℕ} (i : Fin n) (ν : Exps n) :
    (sw339_36_inc i ν).dec i = ν := by
  apply DFunLike.ext
  intro j
  rw [Exps.dec_apply, sw339_36_inc_apply, sw339_36_inc_apply]
  by_cases hj : j = i
  · subst j
    simp only [ite_true, Nat.add_sub_cancel]
  · simp only [hj, ite_false]

private theorem sw339_36_shift_sum {n : ℕ} {A : Type} [AddCommMonoid A] (i : Fin n)
    (f : Exps n → A) (hf : ∀ ν, ν i = 0 → f ν = 0) :
    (∑ᶠ ν, f ν) = ∑ᶠ ν, f (sw339_36_inc i ν) := by
  have hi : Function.Injective (sw339_36_inc i) :=
    (show Function.LeftInverse (fun ν : Exps n => ν.dec i) (sw339_36_inc i) from
      sw339_36_dec_inc i).injective
  rw [← finsum_mem_range hi, finsum_mem_def]
  refine finsum_congr fun ν => ?_
  by_cases h : ν ∈ Set.range (sw339_36_inc i)
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h]
  apply hf
  by_contra hn
  apply h
  refine ⟨ν.dec i, DFunLike.ext _ _ fun j => ?_⟩
  rw [sw339_36_inc_apply, Exps.dec_apply, Exps.dec_apply]
  by_cases he : j = i
  · subst j
    simp only [ite_true, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  · simp only [he, ite_false]

private theorem sw339_36_prod_step {G : Type} [Monoid G] :
    ∀ {n : ℕ} (f g : Fin n → G) (i : Fin n) (a : G), g i = f i * a →
      (∀ j, j ≠ i → g j = f j) → (∀ j, Commute a (f j)) →
      (List.ofFn g).prod = (List.ofFn f).prod * a
  | 0, _, _, i, _, _, _, _ => i.elim0
  | n + 1, f, g, i, a, hi, ho, hc => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_assoc]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => g j.succ) = fun j => f j.succ :=
        funext fun j => ho _ (Fin.succ_ne_zero j)
      rw [ht, hi, mul_assoc]
      congr 1
      exact (Commute.list_prod_right _ _ (by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact hc _)).eq
    | succ i =>
      rw [ho _ (Fin.succ_ne_zero i).symm]
      exact congrArg (f 0 * ·) (sw339_36_prod_step (fun j : Fin n => f j.succ)
        (fun j => g j.succ) i a hi (fun j hj => ho _ (fun h => hj (Fin.succ_injective _ h)))
        (fun _ => hc _))

private theorem sw339_36_pow_inc (nab : QConnection M ℓ) (i : Fin ℓ.generators.val.card)
    (ν : Exps ℓ.generators.val.card) :
    nab.pow (sw339_36_inc i ν) = nab.pow ν * nab.op i := by
  rw [QConnection.pow_def, QConnection.pow_def]
  apply sw339_36_prod_step _ _ i
  · rw [sw339_36_inc_apply, ite_eq_left rfl, pow_succ]
  · intro j hj
    rw [sw339_36_inc_apply, ite_eq_right hj]
  · intro j
    simpa only [pow_one] using crysC_commute_pow nab i j 1 (ν j)

private theorem sw339_36_b_inc {n : ℕ} (i : Fin n) (ν : Exps n) :
    (sw339_36_inc i ν).b = ν.b * bRatio (ν i + 1) := by
  rw [Exps.b_def, Exps.b_def, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => bScalar (ν j)) (Finset.mem_univ i),
    sw339_36_inc_apply, ite_eq_left rfl, bScalar_succ, mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [sw339_36_inc_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]

private theorem sw339_36_coeff_inc (hM : TowerAt M ℓ) (nab : QConnection M ℓ)
    (i : Fin ℓ.generators.val.card) (x : Mlim M ℓ)
    (u w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hu : ∀ ν, coeffScalar ℓ ν.b • u ν = nab.pow ν x)
    (hw : ∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν (nab.D i x))
    (ν : Exps ℓ.generators.val.card) :
    coeffScalar ℓ (bRatio (ν i + 1)) • u (sw339_36_inc i ν) = w ν := by
  refine Subtype.ext (funext fun r => ?_)
  obtain ⟨s, hs⟩ := sw339_36_b_division hM ν r
  apply hs
  rw [← mul_smul, ← sw339_36_mul, ← sw339_36_b_inc, hu, hw, sw339_36_pow_inc]
  rfl

private def sw339_36_res (ℓ : Label R) (r : ℕ+) :
    BV (labelPresentation ℓ) 1 →+* (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ :=
  Ideal.Quotient.mk (show Ideal (BV (labelPresentation ℓ) 1) from
    ((labelPresentation ℓ).blocks 1).fractional.G r.val)

private theorem sw339_36_pure (ℓ : Label R) (r : ℕ+) (b : BV (labelPresentation ℓ) 1)
    (x : Mlim M ℓ) : pureB M ℓ 1 r b (x.1 r) =
      sw339_36_res ℓ r b • powUnit M ℓ 1 r (x.1 r) := by rfl

private theorem sw339_36_trans_smul {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (P : ModuleCat.{0} A) (Q : ModuleCat.{0} B)
    (g : (ModuleCat.extendScalars f).obj P ⟶ Q) (b : A) (x : P) :
    g.hom (((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom (b • x)) =
      f b • g.hom (((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom x) := by
  rw [map_smul, ModuleCat.restrictScalars.smul_def, map_smul]

private theorem sw339_36_compat_pure (hM : TowerAt M ℓ) (b : BV (labelPresentation ℓ) 1)
    (x : Mlim M ℓ) : powCompat ℓ hM 1 (fun r => pureB M ℓ 1 r b (x.1 r)) := by
  intro r s hrs
  have he := sw339_36_compat_one hM x hrs
  dsimp only at he ⊢
  rw [sw339_36_pure_one, sw339_36_pure_one] at he
  rw [sw339_36_pure, sw339_36_pure, he]
  let f := ((cosimpMap R (precisionHom ℓ hrs)).app ⦋1⦌).hom
  have hf : f (sw339_36_res ℓ s b) = sw339_36_res ℓ r b :=
    Index.ringMap_precision ℓ ⦋1⦌ hrs b
  rw [← hf]
  exact (sw339_36_trans_smul f (powModule M ℓ 1 s) (powModule M ℓ 1 r)
    (pullSwap (cosimpMap R (precisionHom ℓ hrs)) (M' := M.obj (Opposite.op ⟨ℓ, s⟩))
      (0 : Fin 2) ≪≫ pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin 2)
        (@asIso _ _ _ _ _ (hM.bc hrs))).hom (sw339_36_res ℓ s b) (powUnit M ℓ 1 s (x.1 s))).symm

-- Cancellation of the factors in the Jackson derivative identity takes place
-- on compatible families over all precisions.
private def sw339_36_cancellable (x : Mlim M ℓ) : Submonoid (Polynomial ℤ) where
  carrier := {p | ∀ b c : BV (labelPresentation ℓ) 1,
    (∀ r, pureB M ℓ 1 r (scalarB (labelPresentation ℓ) 1 p * b) (x.1 r) =
      pureB M ℓ 1 r (scalarB (labelPresentation ℓ) 1 p * c) (x.1 r)) →
    ∀ r, pureB M ℓ 1 r b (x.1 r) = pureB M ℓ 1 r c (x.1 r)}
  one_mem' := by
    intro b c h
    simpa only [map_one, one_mul] using h
  mul_mem' := by
    intro p q hp hq b c he
    apply hq
    apply hp
    simpa only [map_mul, mul_assoc] using he

private theorem sw339_36_cancel_b (hM : TowerAt M ℓ) (x : Mlim M ℓ) (j : ℕ) :
    bScalar j ∈ sw339_36_cancellable x := by
  rw [bScalar]
  refine Submonoid.prod_mem _ fun m hm => Submonoid.pow_mem _ ?_ _
  intro b c he r
  refine congrFun (tm_injective_pow ℓ hM 1 m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    _ _ (sw339_36_compat_pure hM b x) (sw339_36_compat_pure hM c x) ?_) r
  intro s
  have h := he s
  rw [sw339_36_pure, sw339_36_pure, map_mul, map_mul, mul_smul, mul_smul] at h
  exact h

private theorem sw339_36_smul_unit {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (P : ModuleCat.{0} A) (b : A) (x : P) :
    (show (ModuleCat.extendScalars f).obj P from
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom (b • x)) =
      f b • (show (ModuleCat.extendScalars f).obj P from
        ((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom x) :=
  map_smul ((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom b x

private theorem sw339_36_pure_scalar (p : Polynomial ℤ) (b : BV (labelPresentation ℓ) 1)
    (x : Mlim M ℓ) (r : ℕ+) :
    pureB M ℓ 1 r (scalarB (labelPresentation ℓ) 1 p * b) (x.1 r) =
      pureB M ℓ 1 r b ((coeffScalar ℓ p • x).1 r) := by
  let f := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
  have hf : f (coeffProj ℓ r (coeffScalar ℓ p)) =
      sw339_36_res ℓ r (scalarB (labelPresentation ℓ) 1 p) := by
    exact (congrArg f (sw339_36_proj_scalar ℓ r p)).trans
      (Index.ringMap_scalarS (Index.degMap R ⟨ℓ, r⟩ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) p)
  have hu : powUnit M ℓ 1 r ((coeffScalar ℓ p • x).1 r) =
      f (coeffProj ℓ r (coeffScalar ℓ p)) • powUnit M ℓ 1 r (x.1 r) :=
    sw339_36_smul_unit f (systemModule M ℓ r) (coeffProj ℓ r (coeffScalar ℓ p)) (x.1 r)
  rw [sw339_36_pure, sw339_36_pure, hu, hf, map_mul, mul_smul, smul_comm]

private def sw339_36_der (ℓ : Label R) (i : Fin ℓ.generators.val.card)
    (ν : Exps ℓ.generators.val.card) : BV (labelPresentation ℓ) 1 :=
  fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv ((1 : Fin 2), i))
    (newtonB (labelPresentation ℓ) ν)

private theorem sw339_36_der_inc (ℓ : Label R) (i : Fin ℓ.generators.val.card)
    (ν : Exps ℓ.generators.val.card) :
    let U := labelPresentation ℓ
    let F := (U.blocks 1).toHabiroEnvelope
    F (scalarB U 1 (bScalar (ν i)) * sw339_36_der ℓ i (sw339_36_inc i ν)) =
      F (scalarB U 1 (bScalar (ν i)) * (scalarB U 1 (bRatio (ν i + 1)) * newtonB U ν)) := by
  let U := labelPresentation ℓ
  have hν : sw339_36_inc i ν i = ν i + 1 := by rw [sw339_36_inc_apply, ite_eq_left rfl]
  have h := newton_jackson_succ U i (sw339_36_inc i ν) (by rw [hν]; omega)
  rw [hν, Nat.add_sub_cancel, sw339_36_dec_inc, bScalar_succ] at h
  let F : BV U 1 →+* (U.blocks 1).habiroEnvelope := (U.blocks 1).toHabiroEnvelope
  have hd := envelopePartial_of (U.blocks 1) (finProdFinEquiv ((1 : Fin 2), i))
    (newtonB U (sw339_36_inc i ν))
  have he : F (scalarB U 1 (bScalar (ν i))) * F (sw339_36_der ℓ i (sw339_36_inc i ν)) =
      F (scalarB U 1 (bScalar (ν i) * bRatio (ν i + 1))) * F (newtonB U ν) :=
    (congrArg (fun z => F (scalarB U 1 (bScalar (ν i))) * z) hd.symm).trans h
  show F (scalarB U 1 (bScalar (ν i)) * sw339_36_der ℓ i (sw339_36_inc i ν)) =
    F (scalarB U 1 (bScalar (ν i)) * (scalarB U 1 (bRatio (ν i + 1)) * newtonB U ν))
  simp only [map_mul, mul_assoc] at he ⊢
  exact he

private theorem sw339_36_pure_eq (b c : BV (labelPresentation ℓ) 1)
    (h : ((labelPresentation ℓ).blocks 1).toHabiroEnvelope b =
      ((labelPresentation ℓ).blocks 1).toHabiroEnvelope c)
    (x : Mlim M ℓ) (r : ℕ+) :
    pureB M ℓ 1 r b (x.1 r) = pureB M ℓ 1 r c (x.1 r) := by
  let U := (labelPresentation ℓ).blocks 1
  have he : sw339_36_res ℓ r b = sw339_36_res ℓ r c :=
    congrArg (fun z : U.fractional.HSystem.limit =>
      (U.fractional.GHEquiv.symm z).val r.val) h
  rw [sw339_36_pure, sw339_36_pure, he]

private theorem sw339_36_diff_term (L : LastOps M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (ν : Exps ℓ.generators.val.card) (x : Mlim M ℓ) (r : ℕ+) :
    L.diff i r (newtonTerm ℓ ν (r + 1) (x.1 (r + 1))) =
      pureB M ℓ 1 r (sw339_36_der ℓ i ν) (x.1 r) := by
  have he := L.diff_spec i r (newtonB (labelPresentation ℓ) ν) (x.1 (r + 1))
  rw [← (show x.1 r = systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val)
    (x.1 (r + 1)) from x.property _)] at he
  exact he

private theorem sw339_36_diff_zero (L : LastOps M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (ν : Exps ℓ.generators.val.card) (x : Mlim M ℓ) (r : ℕ+) (hν : ν i = 0) :
    L.diff i r (newtonTerm ℓ ν (r + 1) (x.1 (r + 1))) = 0 := by
  have h := newton_jackson_zero (labelPresentation ℓ) i ν hν
  have he : ((labelPresentation ℓ).blocks 1).toHabiroEnvelope (sw339_36_der ℓ i ν) = 0 :=
    (envelopePartial_of ((labelPresentation ℓ).blocks 1) (finProdFinEquiv ((1 : Fin 2), i))
      (newtonB (labelPresentation ℓ) ν)).symm.trans h
  rw [sw339_36_diff_term]
  refine (sw339_36_pure_eq (sw339_36_der ℓ i ν) 0
    (he.trans (map_zero ((labelPresentation ℓ).blocks 1).toHabiroEnvelope).symm) x r).trans ?_
  rw [sw339_36_pure, map_zero, zero_smul]

private theorem sw339_36_diff_inc (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (ν : Exps ℓ.generators.val.card) (x : Mlim M ℓ) (r : ℕ+) :
    L.diff i r (newtonTerm ℓ (sw339_36_inc i ν) (r + 1) (x.1 (r + 1))) =
      newtonTerm ℓ ν r ((coeffScalar ℓ (bRatio (ν i + 1)) • x).1 r) := by
  rw [sw339_36_diff_term]
  have hc := sw339_36_cancel_b hM x (ν i)
  exact (hc (sw339_36_der ℓ i (sw339_36_inc i ν))
    (scalarB (labelPresentation ℓ) 1 (bRatio (ν i + 1)) * newtonB (labelPresentation ℓ) ν)
    (sw339_36_pure_eq _ _ (sw339_36_der_inc ℓ i ν) x) r).trans
      (sw339_36_pure_scalar _ _ x r)

-- Shift the differentiated sum by eᵢ. The ratio b_{j+1}/b_j from differentiating
-- N_{j+1} converts the shifted coefficient into the coefficient of Dᵢ x.
private theorem sw339_36_diff_series (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (nab : QConnection M ℓ) (hq : nab.IsFactorialQN) (i : Fin ℓ.generators.val.card)
    (x : Mlim M ℓ) (u w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hu : ∀ ν, coeffScalar ℓ ν.b • u ν = nab.pow ν x)
    (hw : ∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν (nab.D i x)) (r : ℕ+) :
    L.diff i r (seriesAt ℓ u (r + 1)) = seriesAt ℓ w r := by
  have hs := seriesAt_finite ℓ u (sw339_36_condition nab hq x u hu) (r + 1)
  rw [seriesAt, seriesAt, AddMonoidHom.map_finsum _ hs,
    sw339_36_shift_sum i _ (fun ν => sw339_36_diff_zero L i ν (u ν) r)]
  refine finsum_congr fun ν => ?_
  rw [sw339_36_diff_inc hM L i ν (u (sw339_36_inc i ν)),
    sw339_36_coeff_inc hM nab i x u w hu hw]

private theorem sw339_36_eval_term (L : LastOps M ℓ 0 0) (ν : Exps ℓ.generators.val.card)
    (r : ℕ+) (x : systemModule M ℓ r) :
    L.ev r (newtonTerm ℓ ν r x) = if ν.deg = 0 then powUnit M ℓ 0 r x else 0 := by
  have h := L.ev_spec r ν 1 x
  rw [map_one, one_mul, sw339_36_pure_one] at h
  exact h

private theorem sw339_36_eval_series (L : LastOps M ℓ 0 0)
    (nab : QConnection M ℓ) (hq : nab.IsFactorialQN)
    (x : Mlim M ℓ) (u : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hu : ∀ ν, coeffScalar ℓ ν.b • u ν = nab.pow ν x) (r : ℕ+) :
    L.ev r (seriesAt ℓ u r) = powUnit M ℓ 0 r (x.1 r) := by
  have hs := seriesAt_finite ℓ u (sw339_36_condition nab hq x u hu) r
  rw [seriesAt, AddMonoidHom.map_finsum _ hs, finsum_eq_single _ 0]
  · have hb : (0 : Exps ℓ.generators.val.card).b = 1 := by
      simp [Exps.b_def, Exps.zero_apply, bScalar]
    have hp : nab.pow 0 = 1 := by
      rw [QConnection.pow_def]
      apply List.prod_eq_one
      intro z hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      rw [Exps.zero_apply, pow_zero]
    have hx := hu 0
    rw [hb, coeffScalar, map_one, map_one, one_smul, hp] at hx
    rw [sw339_36_eval_term, Exps.deg_zero, ite_eq_left rfl, hx]
    rfl
  · intro ν hν
    have hd : ν.deg ≠ 0 := by
      intro he
      rw [Exps.deg_def, Finset.sum_eq_zero_iff] at he
      exact hν (DFunLike.ext _ _ fun i => he i (Finset.mem_univ _))
    rw [sw339_36_eval_term, ite_eq_right hd]

end

/-- Paper: Complete Theorem I.2.2.3.3, equations (I.2.2.3.6)–(I.2.2.3.7), p. 61. For a stratified
module with connection `P`, the Jackson extraction `L` applied to the stratification
`E v = ε₀₁(1 ⊗ v)` at precision `r + 1`: the Jackson derivative `L.diff i` of `E v` has, after
the evaluation `L.ev` along the diagonal, the value `D_i(v)` at precision `r`, and the
derivative itself is the stratification of `D_i v` (the recursion before restriction). -/
theorem taylor_derivatives (P : ConnPair R) (ℓ : Label R)
    (L : LastOps P.X.M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (v : Mlim P.X.M ℓ) (r : ℕ+) :
    let E := fun (x : Mlim P.X.M ℓ) (s : ℕ+) =>
      (P.X.strat ⟨ℓ, s⟩).ε.hom.hom (pullUnitOne P.X.M ℓ s (x.1 s))
    let w := (P.nab ℓ).D i v
    L.ev r (L.diff i r (E v (r + 1))) = powUnit P.X.M ℓ 0 r (w.1 r) ∧
      L.diff i r (E v (r + 1)) = E w r := by
  intro E w
  obtain ⟨u, hu, hv⟩ := P.taylor ℓ (r + 1) v
  obtain ⟨z, hz, hw⟩ := P.taylor ℓ r w
  have he : L.diff i r (E v (r + 1)) = E w r :=
    (congrArg (L.diff i r) hv).trans
      ((sw339_36_diff_series (TowerAt.of_finiteCartesian P.X.cart ℓ) L (P.nab ℓ)
        (P.quasiNilpotent ℓ) i v u z hu hz r).trans hw.symm)
  exact ⟨(congrArg (L.ev r) (he.trans hw)).trans
    (sw339_36_eval_series L (P.nab ℓ) (P.quasiNilpotent ℓ) w z hz r), he⟩

/-! ### Joint witnesses for the series, the site and the tensor correction -/

section
open scoped TensorProduct Pointwise

private theorem sw339_36_basis_unit {A B ι : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (N : ι → B)
    (hb : Function.Bijective (fun v : ι →₀ A => v.sum fun j x => f x * N j))
    (d : A) (i : ι) (hd : f d ∣ N i) : d ∣ 1 := by
  obtain ⟨z, hz⟩ := hd
  obtain ⟨v, hv⟩ := hb.2 z
  have he : (Finsupp.single i 1 : ι →₀ A) = d • v := by
    apply hb.1
    dsimp only
    rw [Finsupp.sum_single_index (by rw [map_zero, zero_mul]), map_one, one_mul,
      hz, ← hv, Finsupp.sum_smul_index (fun _ => by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum, Finset.mul_sum, map_mul, mul_assoc]
  refine ⟨v i, ?_⟩
  exact Finsupp.single_eq_same.symm.trans (DFunLike.congr_fun he i)

private theorem sw339_36_init_scalar {n : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T]
    (U : ToricPresentation n T) (a : ℕ) (s : Polynomial ℤ) :
    initMap U a (scalarB U a s) = scalarB U (a + 1) s := by
  have h := fractionalMap_coeff (U := U.blocks a) (V := U.blocks (a + 1))
    (exists_initMap U a).choose (MvPolynomial.C s)
  rw [(exists_initMap U a).choose_spec] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C] at h
  exact h

-- Membership in G₂ would force d₂ to divide the coefficient 1 of this basis vector.
-- Augmentation and the chosen integral point would then give 2 ∣ 1 in ℤ.
private theorem sw339_36_Newton_ne (ℓ : Label R) (χ : (R.obj ℓ.chart).obj →+* ℤ)
    (μ : Exps ℓ.generators.val.card) :
    (⟨⟨ℓ, 2⟩, ⦋2⦌⟩ : Index R).res
      (newtonAt (labelPresentation ℓ) 2 (1 : Fin 2).castSucc (Fin.last 2) μ) ≠ 0 := by
  let U := labelPresentation ℓ
  let N := newtonAt U 2 (1 : Fin 2).castSucc (Fin.last 2)
  let I := (U.blocks 2).fractional.G 2
  intro hz
  have hd : scalarB U 2 (dScalar 2) ∣ N μ := by
    have hm : N μ ∈ (scalarB U 2 (dScalar 2)) •
        (show Ideal (BV U 2) from (U.blocks 2).fractional.F 2) :=
      (Ideal.Quotient.eq_zero_iff_mem (I := (show Ideal (BV U 2) from I)) (a := N μ)).mp hz
    obtain ⟨x, -, hx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
    exact ⟨x, hx.symm⟩
  rw [← sw339_36_init_scalar U 1] at hd
  have hunit := sw339_36_basis_unit (initMap U 1) N (newton_basis_last U 1 1)
    (scalarB U 1 (dScalar 2)) μ hd
  let t : Index R := ⟨⟨ℓ, 2⟩, ⦋1⦌⟩
  let π : BV U 1 →+* t.ring := Ideal.Quotient.mk (show Ideal (BV U 1) from
    (U.blocks 1).fractional.G 2)
  have hdiv : t.scalarS (dScalar 2) ∣ (1 : t.ring) :=
    (map_one π) ▸ map_dvd π hunit
  have h := map_dvd χ (map_dvd t.augmentation hdiv)
  rw [Index.augmentation_scalarS, map_intCast, Int.cast_id, map_one, map_one,
    ← cScalar_mul_bScalar, Polynomial.eval_mul, cScalar_eval_one, bScalar_eval_one, mul_one] at h
  exact (by decide : ¬ ((Nat.factorial 2 : ℤ) ∣ 1)) h

private theorem sw339_36_compat_zero (hM : TowerAt M ℓ) :
    powCompat ℓ hM 1 (fun _ => 0) := by
  have he := funext (seriesAt_zero (M := M) ℓ)
  rw [← he]
  intro r s hrs
  exact seriesAt_compat ℓ hM _ (seriesCondition_zero ℓ) hrs

private theorem sw339_36_base_one_ne {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (b : B) (hb : b ≠ 0) :
    b • (show (ModuleCat.extendScalars f).obj (ModuleCat.of A A) from
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app (ModuleCat.of A A)).hom (1 : A)) ≠ 0 := by
  let := f.toAlgebra
  intro he
  have h : (b * 1) ⊗ₜ[A] (1 : A) = 0 := he
  have ht := congrArg (TensorProduct.rid A B) h
  rw [TensorProduct.rid_tmul, one_smul, mul_one, map_zero] at ht
  exact hb ht

private theorem sw339_36_unit_ne (ℓ : Label R) (a : ℕ) (r : ℕ+)
    (b : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌) (hb : b ≠ 0) :
    b • powUnit (Stratified.unit R).M ℓ a r ((unitOne ℓ).1 r) ≠ 0 :=
  sw339_36_base_one_ne
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom b hb

private theorem sw339_36_section_ne (ℓ : Label R) (χ : (R.obj ℓ.chart).obj →+* ℤ)
    (L : LastOps (Stratified.unit R).M ℓ 1 1) (μ : Exps ℓ.generators.val.card)
    (v : Exps ℓ.generators.val.card → ∀ r, powModule (Stratified.unit R).M ℓ 1 r)
    (y : ∀ r, powModule (Stratified.unit R).M ℓ 2 r)
    (he : LastExpansion L v y)
    (hv : ∀ r, v μ r = pureB (Stratified.unit R).M ℓ 1 r 1 ((unitOne ℓ).1 r))
    (hz : ∀ ν, ν ≠ μ → ∀ r, v ν r = 0) : y 2 ≠ 0 := by
  obtain ⟨s, hs⟩ := he 2
  rw [hs (insert μ s) (Finset.subset_insert _ _), Finset.sum_eq_single_of_mem μ
    (Finset.mem_insert_self _ _)]
  · rw [hv, lastTerm]
    erw [L.inc_spec 2 1 ((unitOne ℓ).1 2), map_one,
      sw339_36_pure_one (M := (Stratified.unit R).M) ℓ 2 2 ((unitOne ℓ).1 2)]
    exact sw339_36_unit_ne ℓ 2 2 _ (sw339_36_Newton_ne ℓ χ μ)
  · intro ν _ hν
    rw [hz ν hν, lastTerm, map_zero, smul_zero]

private theorem sw339_36_jet_ne (ℓ : Label R) (hn : Nontrivial (R.obj ℓ.chart).obj) :
    powScalar ℓ 1 2 (tm 6) (pureB (Stratified.unit R).M ℓ 1 2 1 ((unitOne ℓ).1 2)) ≠ 0 := by
  let t : Index R := ⟨⟨ℓ, 2⟩, ⦋1⦌⟩
  have : Nontrivial (R.obj t.chart.label.chart).obj := hn
  have ht : t.scalarS (tm 6) ≠ 0 := by
    intro he
    have h := congrArg t.augmentation he
    rw [Index.augmentation_scalarS, ← bScalar_six, bScalar_eval_one, Int.cast_one, map_zero] at h
    exact one_ne_zero h
  erw [sw339_36_pure_one (M := (Stratified.unit R).M) ℓ 1 2 ((unitOne ℓ).1 2)]
  exact sw339_36_unit_ne ℓ 1 2 (t.scalarS (tm 6)) ht

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. Joint non-vacuity witness for the Jackson extraction
on the unit crystal over the line: the operations `L`, a compatible higher section `y` at
precision 2, its admissible expansion `v` supported at the single exponent `6` and a nonzero jet.
At precision 2 the degree-six coefficient of `N_6(Y, Z)` on the triple diagonal is 1 modulo
`1 + q`, and the extracted jet is `Φ_6(q)`, nonzero already at `q = 1`. -/
theorem joint_witness :
    ∃ (Y : Descent.smoothSchemes.FullSubcategory) (ℓ : Label (etaleRings Y))
      (i : Fin ℓ.generators.val.card) (L : LastOps (Stratified.unit (etaleRings Y)).M ℓ 1 1),
      ℓ.generators.val.card = 1 ∧
      let M := (Stratified.unit (etaleRings Y)).M
      let ht : TowerAt M ℓ := TowerAt.unit ℓ
      let μ : Exps ℓ.generators.val.card := Finsupp.single i 6
      let x := pureB M ℓ 1
      ∃ (v : Exps ℓ.generators.val.card → ∀ r, powModule M ℓ 1 r)
        (y : ∀ r, powModule M ℓ 2 r),
        LastAdmissible ht 1 v ∧ LastExpansion L v y ∧ powCompat ℓ ht 2 y ∧
        (∀ r, v μ r = x r 1 ((unitOne ℓ).1 r)) ∧
        (∀ ν, ν ≠ μ → ∀ r, v ν r = 0) ∧
        (y 2 ≠ 0 ∧ lastJet L μ y 2 ≠ 0 ∧
          lastJet L μ y 2 = powScalar ℓ 1 2 (tm 6) (v μ 2)) := by
  obtain ⟨Y, ℓ, hc, hn, ⟨χ⟩⟩ := sw339_36_line
  let M := (Stratified.unit (etaleRings Y)).M
  have ht : TowerAt M ℓ := TowerAt.unit ℓ
  obtain ⟨L⟩ := lastOps_exists (M := M) (ℓ := ℓ) 1 1
  let i : Fin ℓ.generators.val.card := ⟨0, by rw [hc]; decide⟩
  let μ : Exps ℓ.generators.val.card := Finsupp.single i 6
  let v := fun (ν : Exps ℓ.generators.val.card) (r : ℕ+) =>
    if ν = μ then pureB M ℓ 1 r 1 ((unitOne ℓ).1 r) else 0
  have hv (r : ℕ+) : v μ r = pureB M ℓ 1 r 1 ((unitOne ℓ).1 r) := ite_eq_left rfl
  have hz (ν) (hν : ν ≠ μ) (r) : v ν r = 0 := ite_eq_right hν
  have ha : LastAdmissible ht 1 v := by
    constructor
    · intro ν
      by_cases h : ν = μ
      · subst ν
        rw [funext hv]
        exact sw339_36_compat_one ht (unitOne ℓ)
      · rw [funext (hz ν h)]
        exact sw339_36_compat_zero ht
    · intro r
      refine ⟨μ.deg + 1, fun ν hν => ⟨0, ?_⟩⟩
      have h : ν ≠ μ := by rintro rfl; omega
      rw [hz ν h, powScalar, smul_zero]
  obtain ⟨y, hy, he⟩ := last_sum ht L v ha
  have hb : μ.b = tm 6 := by
    rw [Exps.b_def, Finset.prod_eq_single i]
    · rw [show μ i = 6 from Finsupp.single_eq_same, bScalar_six]
    · intro j _ hj
      rw [show μ j = 0 from Finsupp.single_eq_of_ne hj]
      simp [bScalar]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hj := last_extract ht L v ha.1 y hy he μ 2
  rw [hb] at hj
  refine ⟨Y, ℓ, i, L, hc, v, y, ha, he, hy, hv, hz,
    sw339_36_section_ne ℓ χ L μ v y he hv hz, ?_, hj⟩
  rw [hj, hv]
  exact sw339_36_jet_ne ℓ hn

/-- Paper: Complete Proposition I.2.2.1.1, equation (I.2.2.1.1), p. 57. Joint non-vacuity witness
for the site comparison: a chart topology `J` on the site, an index with nontrivial ring, the unit
module as a finite Cartesian `J`-sheaf whose restriction to the whole charts is a finite Cartesian
module satisfying the derived-sections comparison. -/
theorem site_witness :
    ∃ (Y : Descent.smoothSchemes.FullSubcategory)
      (J : GrothendieckTopology (CrisAffine (etaleRings Y)))
      (i : Index (etaleRings Y)),
      isChartTopology (etaleRings Y) J ∧ Nontrivial i.ring ∧
      let U := PresheafOfModulesOfCommRing.unit (siteRings (etaleRings Y))
      finiteCartesian (siteRings (etaleRings Y)) U ∧ Presheaf.IsSheaf J U.presheaf ∧
      let V := (restrictWhole (etaleRings Y)).obj U
      finiteCartesian (chartRings (etaleRings Y)) V ∧
      Nonempty (crystalSectionsLHS V ≅ crystalSectionsRHS V) := by
  obtain ⟨Y, ℓ, -, hℓ, -⟩ := sw339_36_line
  let i : Index (etaleRings Y) := ⟨⟨ℓ, 1⟩, ⦋0⦌⟩
  have : Nontrivial ((etaleRings Y).obj i.chart.label.chart).obj := hℓ
  obtain ⟨J, E, hJ, -, -, hsheaf⟩ := crystals_site_comparison Y
  let U := PresheafOfModulesOfCommRing.unit (siteRings (etaleRings Y))
  have hu := unit_cartesian (siteRings (etaleRings Y))
  obtain ⟨hs, -⟩ := hsheaf ⟨U, hu⟩
  let V := (restrictWhole (etaleRings Y)).obj U
  have hv : finiteCartesian (chartRings (etaleRings Y)) V :=
    unit_cartesian (chartRings (etaleRings Y))
  exact ⟨Y, J, i, hJ, i.augmentation.domain_nontrivial, hu, hs, hv,
    crystals_derived_sections (etaleRings Y) ⟨V, hv⟩⟩

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.8), p. 62. Joint non-vacuity witness for
the tensor correction: on the unit crystal the conclusions of Proposition I.2.2.1.1 and Theorem
I.2.2.3.3 hold, `D_i(X_i · 1) = 1` and the correction `h X_i D_i v ⊗ D_i v` is nonzero (on
`X ⊗ X` it is `h X`, since both first derivatives are 1). -/
theorem tensor_witness :
    ∃ (Y : Descent.smoothSchemes.FullSubcategory) (ℓ : Label (etaleRings Y))
      (i : Fin ℓ.generators.val.card),
      TransportConclusion (etaleRings Y) ∧ ConnectionConclusion (etaleRings Y) ∧
      let P := ConnPair.unit (etaleRings Y)
      let v := coeffX ℓ i • unitOne ℓ
      let w := (P.nab ℓ).D i v
      w = unitOne ℓ ∧ coeffHX ℓ i • mtmul w w ≠ 0 := by
  obtain ⟨Y, ℓ, hc, hn, -⟩ := sw339_36_line
  let i : Fin ℓ.generators.val.card := ⟨0, by rw [hc]; decide⟩
  refine ⟨Y, ℓ, i, crystals_stratifications _, crystals_connections, sw339_36_DX ℓ i, ?_⟩
  have hd : ((ConnPair.unit (etaleRings Y)).nab ℓ).D i (coeffX ℓ i • unitOne ℓ) =
      unitOne ℓ := sw339_36_DX ℓ i
  rw [hd]
  obtain ⟨r, hr⟩ := sw339_36_HX ℓ i hn
  intro he
  exact sw339_36_tensor_ne hr (congrArg (fun z => z.val r) he)

end Systems

end Masullo.Complete.Crystals
