module

public import Masullo.AppendixA.Globalisation.ResolutionDirectImage
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Masullo.AppendixA.Globalisation.AffineBasisSections_Limits_Imports

/-! Complete Lemma A.5.8.17, p. 555. Reduction and completeness of coherent limits. -/

noncomputable section
namespace Masullo.ADI.Globalization.SpecialFibre
open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone diagramEquivalences derivedConst)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "Cx" => CochainComplex Mod ℤ
local notation "upZ" => ComplexShape.up ℤ
local notation "D[" J "]" => diagramEquivalences (qis Sh) J
local notation "C[" J "]" => derivedConst (qis Sh) J

section Completeness

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Stacks.DerivedProducts.preservesLimitsOfShape_Q

local notation "Ih" => Ideal.map (algebraMap S Sh) (hIdeal S)

private theorem complete_iff (P : Cx) :
    IsHComplete P ↔ IsDerivedComplete Ih (DerivedCategory.Q.obj P) := by
  let U := ModuleCat.restrictScalars.{0} (algebraMap S Sh)
  rw [IsHComplete, Derived.complete_iff_derivedComplete, ← isDerivedComplete_restrictScalars_iff]
  let e := U.mapDerivedCategoryFactors.app P
  exact ⟨DerivedCompleteRecurrence.isDerivedComplete_of_iso e.symm,
    DerivedCompleteRecurrence.isDerivedComplete_of_iso e⟩

private theorem complete_of_iso {P Q : Cx} (e : (qis Sh).Q.obj P ≅ (qis Sh).Q.obj Q)
    (hP : IsHComplete P) : IsHComplete Q := by
  have hq : (qis Sh).IsInvertedBy DerivedCategory.Q :=
    fun _ _ g hg ↦ (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mpr hg
  let i := eqToIso (Localization.Construction.fac _ hq)
  let u := (i.app P).symm ≪≫ (Localization.Construction.lift _ hq).mapIso e ≪≫ i.app Q
  exact (complete_iff Q).mpr (DerivedCompleteRecurrence.isDerivedComplete_of_iso u
    ((complete_iff P).mp hP))

-- The difference operator is natural for linear functors preserving countable products.
private theorem difference_iff {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear Sh A] [Linear Sh B]
    [HasProductsOfShape ℕ A] [HasProductsOfShape ℕ B]
    (G : A ⥤ B) [G.Additive] [G.Linear Sh] [PreservesLimitsOfShape (Discrete ℕ) G]
    (P : A) (s : Sh) :
    IsIso (G.map (oneSubSmulShift P s)) ↔ IsIso (oneSubSmulShift (G.obj P) s) := by
  let p := piComparison G (fun _ : ℕ ↦ P)
  have e : G.map (oneSubSmulShift P s) ≫ p = p ≫ oneSubSmulShift (G.obj P) s := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    dsimp only [p]
    rw [Category.assoc, piComparison_comp_π, ← G.map_comp, oneSubSmulShift_π, Category.assoc,
      oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π,
      piComparison_comp_π, G.map_sub, G.map_smul]
  rw [← isIso_comp_right_iff _ p, e, isIso_comp_left_iff]

variable {B : Type 1} [Category.{0} B]
local notation "Cd" => CochainComplex (B ⥤ Mod) ℤ

private theorem eval_difference (I : Cd) (hc : ∀ j, IsHComplete (I.asFunctor.obj j))
    (s : Sh) (hs : s ∈ Ih) : QuasiIso (oneSubSmulShift I s) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j ↦ ?_
  let E := (evaluation B Mod).obj j
  have : E.Linear Sh := ⟨fun _ _ ↦ rfl⟩
  let F := E.mapHomologicalComplex upZ
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (difference_iff (F ⋙ DerivedCategory.Q) I s).mpr ((complete_iff _).mp (hc j) s hs)

private theorem complete_limit [HasLimitsOfShape B Mod] (I : Cd) (hi : I.IsKInjective)
    (hc : ∀ j, IsHComplete (I.asFunctor.obj j)) :
    IsHComplete (((lim : (B ⥤ Mod) ⥤ Mod).mapHomologicalComplex upZ).obj I) := by
  let L : (B ⥤ Mod) ⥤ Mod := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have : L.Linear Sh := ⟨fun f r ↦ by
    apply limit.hom_ext
    intro j
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  let F := L.mapHomologicalComplex upZ
  refine (complete_iff _).mpr fun s hs ↦ (difference_iff (F ⋙ DerivedCategory.Q) I s).mp ?_
  let P : Cd := ∏ᶜ fun _ : ℕ ↦ I
  have hp : P.IsKInjective :=
    Stacks.Injectives.KInjectiveProduct.product_mathlib_isKInjective (fun _ : ℕ ↦ I) (fun _ ↦ hi)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (Stacks.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
      L _ hp hp (eval_difference I hc s hs))

end Completeness

section Reduction
open CochainComplex

/-- Scalar multiplication is natural on complexes. -/
public theorem scalar_comm (s : Sh) {P Q : Cx} (g : P ⟶ Q) :
    (s • 𝟙 P) ≫ g = g ≫ (s • 𝟙 Q) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The scalar cone on complexes of completed modules. -/
@[expose] public def scalarCone (s : Sh) : Cx ⥤ Cx where
  obj P := mappingCone (s • 𝟙 P)
  map g := mappingCone.map _ _ g g (scalar_comm s g)
  map_id _ := mappingCone.map_id _
  map_comp _ _ := mappingCone.map_comp _ _ _ _ _ _ _ _ _

variable {A : Type*} [Category* A] [Abelian A] [Linear Sh A]
  (s : Sh) (I : CochainComplex A ℤ)
  (E : A ⥤ Mod) [E.Additive] [E.Linear Sh]

private def compareCone :
    (scalarCone s).obj ((E.mapHomologicalComplex upZ).obj I) ≅
    (E.mapHomologicalComplex upZ).obj (mappingCone (s • 𝟙 I)) :=
  eqToIso (by
    change mappingCone _ = mappingCone ((E.mapHomologicalComplex upZ).map (s • 𝟙 I))
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]) ≪≫ (mappingCone.mapHomologicalComplexIso (s • 𝟙 I) E).symm

private theorem cone_nat_aux {F G : A ⥤ Mod} [F.Additive] [G.Additive] (a : F ⟶ G)
    (p : I ⟶ I) (u : (F.mapHomologicalComplex upZ).obj I ⟶ (F.mapHomologicalComplex upZ).obj I)
    (v : (G.mapHomologicalComplex upZ).obj I ⟶ (G.mapHomologicalComplex upZ).obj I)
    (hu : u = (F.mapHomologicalComplex upZ).map p)
    (hv : v = (G.mapHomologicalComplex upZ).map p)
    (w : u ≫ (a.mapHomologicalComplex upZ).app I = (a.mapHomologicalComplex upZ).app I ≫ v) :
    mappingCone.map u v _ _ w ≫ eqToHom (congrArg (fun z ↦ mappingCone z) hv) ≫
        (mappingCone.mapHomologicalComplexIso p G).inv =
      eqToHom (congrArg (fun z ↦ mappingCone z) hu) ≫ (mappingCone.mapHomologicalComplexIso p F).inv ≫
        (a.mapHomologicalComplex upZ).app (mappingCone p) := by
  subst u v
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  ext n : 1
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq p F n (n+1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq p G n (n+1) rfl,
    mappingCone.ext_from_iff _ (n+1) n rfl]
  constructor <;> simp [mappingCone.map, a.naturality]

private theorem compareCone_nat {F G : A ⥤ Mod} [F.Additive] [G.Additive]
    [F.Linear Sh] [G.Linear Sh] (a : F ⟶ G) :
    (scalarCone s).map ((a.mapHomologicalComplex upZ).app I) ≫ (compareCone s I G).hom =
      (compareCone s I F).hom ≫ (a.mapHomologicalComplex upZ).app (mappingCone (s • 𝟙 I)) := by
  simp only [compareCone, Iso.trans_hom, Category.assoc]
  exact cone_nat_aux I a (s • 𝟙 I) (s • 𝟙 _) (s • 𝟙 _)
    (by rw [Functor.map_smul, CategoryTheory.Functor.map_id]) (by rw [Functor.map_smul, CategoryTheory.Functor.map_id])
    (scalar_comm _ _)

end Reduction

section Resolved
open CochainComplex HomologicalComplex

variable {B : Type 1} [Category.{0} B] [HasLimitsOfShape B Mod]
local notation "Cd" => CochainComplex (B ⥤ Mod) ℤ

private def coneIso (I : Cd) (s : Sh) :
    I.asFunctor ⋙ scalarCone s ≅ (mappingCone (s • 𝟙 I)).asFunctor := by
  have ev (j : B) : ((evaluation B Mod).obj j).Linear Sh := ⟨fun _ _ ↦ rfl⟩
  exact NatIso.ofComponents (fun j ↦ compareCone s I ((evaluation B Mod).obj j))
    (fun f ↦ compareCone_nat s I ((evaluation B Mod).map f))

private theorem reduced_cone (I : Cd) (s : Sh) :
    let c := coneOfHasLimitEval I.asFunctor
    let d := coneOfHasLimitEval (mappingCone (s • 𝟙 I)).asFunctor
    ∃ e : (scalarCone s).obj c.pt ≅ d.pt,
      ((Functor.constComp B c.pt (scalarCone s)).inv ≫ Functor.whiskerRight c.π (scalarCone s)) ≫
          (coneIso I s).hom = (Functor.const B).map e.hom ≫ d.π := by
  let L : (B ⥤ Mod) ⥤ Mod := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have : L.Linear Sh := ⟨fun f r ↦ by
    apply limit.hom_ext
    intro j
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  have ev (j : B) : ((evaluation B Mod).obj j).Linear Sh := ⟨fun _ _ ↦ rfl⟩
  intro c d
  refine ⟨compareCone s I L, NatTrans.ext (funext fun j ↦ ?_)⟩
  simp only [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
  exact compareCone_nat s I (lim.π (C := Mod) j)

end Resolved

open Masullo.ADII.Descent.Coherent
open Masullo.ADII.Higher.IAlgebra (const_inverts)

section Push
variable {A B : Type*} [Category* A] [Category* B]
    {W : MorphismProperty A} {V : MorphismProperty B} {X Y : A}

-- Expose the endpoint identifications used in Definition A.5.8.14.
private theorem push_formula (F : A ⥤ B) (h : W ≤ V.inverseImage F)
    (f : W.Q.obj X ⟶ W.Q.obj Y) :
    let i : W.IsInvertedBy (F ⋙ V.Q) := fun _ _ g hg ↦ V.Q_inverts _ (h g hg)
    let e := eqToIso (Localization.Construction.fac _ i)
    push F h f = (e.app X).inv ≫ (Localization.Construction.lift _ i).map f ≫ (e.app Y).hom := by
  intro i e
  let L := Localization.Construction.lift _ i
  have id' (Z : A) : push F h (𝟙 (W.Q.obj Z)) = 𝟙 _ := by
    rw [← W.Q.map_id, push_map, F.map_id, V.Q.map_id]
  have m {P Q : A} (g : P ⟶ Q) :
      (e.app P).inv ≫ L.map (W.Q.map g) ≫ (e.app Q).hom = V.Q.map (F.map g) := by
    change (e.app P).inv ≫ (W.Q ⋙ L).map g ≫ (e.app Q).hom = _
    rw [Iso.app_hom, e.hom.naturality, Iso.app_inv, Iso.inv_hom_id_app_assoc]
    rfl
  induction f using Localization.Construction.hom_induction_fixed_source with
  | id => erw [id', L.map_id, Category.id_comp, Iso.inv_hom_id]; rfl
  | comp_map g f ih =>
    rw [push_comp, ih, push_map, ← m, L.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  | comp_wInv g hg f ih =>
    let a := Localization.Construction.wIso g hg
    have hv : push F h a.inv ≫ V.Q.map (F.map g) = 𝟙 _ := by
      rw [← push_map F h, ← Localization.Construction.wIso_hom g hg, ← push_comp]
      exact (congrArg (push F h) a.inv_hom_id).trans (id' _)
    have : IsIso (V.Q.map (F.map g)) := V.Q_inverts _ (h g hg)
    rw [← cancel_mono (V.Q.map (F.map g)), push_comp, Category.assoc, hv, Category.comp_id,
      ih, ← m, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← L.map_comp_assoc]
    rw [Category.assoc, ← Localization.Construction.wIso_hom g hg, Localization.Construction.wInv,
      Iso.inv_hom_id, Category.comp_id]

private theorem push_iso (F : A ⥤ B) (h : W ≤ V.inverseImage F)
    (f : W.Q.obj X ⟶ W.Q.obj Y) [IsIso f] : IsIso (push F h f) := by
  rw [push_formula]
  infer_instance
end Push

section Universal
variable {B J : Type 1} [Category.{0} B] [Category.{0} J] {P Q : Cx} {F G : B ⥤ Cx}

/-- The universal property with the constant derived functor as source. -/
@[expose] public def Universal
    (p : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) : Prop :=
  ∀ T : Cx, Function.Bijective (fun g : (qis Sh).Q.obj T ⟶ (qis Sh).Q.obj P ↦
    (C[B]).map g ≫ p)

/-- Endpoint comparison for the localized constant functor. -/
@[expose] public def unitIso (B : Type 1) [Category.{0} B] (P : Cx) :
    (C[B]).obj ((qis Sh).Q.obj P) ≅ (D[B]).Q.obj ((Functor.const B).obj P) :=
  eqToIso (Functor.congr_obj (Localization.Construction.fac _ (const_inverts (qis Sh) B)) P)

private theorem const_rel (B : Type 1) [Category.{0} B] :
    qis Sh ≤ (D[B]).inverseImage (Functor.const B) :=
  fun _ _ _ hg _ ↦ hg

private theorem const_push (g : (qis Sh).Q.obj P ⟶ (qis Sh).Q.obj Q) :
    push (Functor.const B) (const_rel B) g =
      (unitIso B P).inv ≫ (C[B]).map g ≫ (unitIso B Q).hom :=
  by
    rw [push_formula]
    simp only [unitIso, Iso.app_inv, Iso.app_hom, eqToIso, eqToHom_app]
    rfl

/-- A strict cone as a coherent cone. -/
@[expose] public def strict (c : (Functor.const B).obj P ⟶ F) :
    (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F :=
  (unitIso B P).hom ≫ (D[B]).Q.map c

/-- Compare arbitrary universal cones in the localization of diagrams. -/
public theorem uniqueIso
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F)
    (σ : (C[B]).obj ((qis Sh).Q.obj Q) ⟶ (D[B]).Q.obj F)
    (hp : Universal π) (hs : Universal σ) :
    ∃ e : (qis Sh).Q.obj P ≅ (qis Sh).Q.obj Q, ∀ δ, (C[B]).map δ ≫ σ = π ↔ δ = e.hom := by
  obtain ⟨u, hu⟩ := (hs P).surjective π
  obtain ⟨v, hv⟩ := (hp Q).surjective σ
  have hu' : (C[B]).map u ≫ σ = π := hu
  have hv' : (C[B]).map v ≫ π = σ := hv
  have huv : u ≫ v = 𝟙 _ := by
    apply (hp P).injective
    simp only [Functor.map_comp, Category.assoc, hv', hu', CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (hs Q).injective
    simp only [Functor.map_comp, Category.assoc, hu', hv', CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact ⟨⟨u, v, huv, hvu⟩, fun δ ↦ ⟨fun hd ↦ (hs P).injective (hd.trans hu'.symm),
    fun hd ↦ by subst δ; exact hu'⟩⟩

private theorem post_iff (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F)
    (u : (D[B]).Q.obj F ⟶ (D[B]).Q.obj G) [IsIso u] : Universal (π ≫ u) ↔ Universal π := by
  refine forall_congr' fun T ↦ ?_
  let v := (asIso u).homToEquiv (Z := (C[B]).obj ((qis Sh).Q.obj T))
  let a (g : (qis Sh).Q.obj T ⟶ (qis Sh).Q.obj P) := (C[B]).map g ≫ π
  simpa only [v, a, Function.comp_def, Iso.homToEquiv_apply, asIso_hom, Category.assoc] using
    Function.Bijective.of_comp_iff' v.bijective a

private theorem pre_iff (π : (C[B]).obj ((qis Sh).Q.obj Q) ⟶ (D[B]).Q.obj F)
    (u : (qis Sh).Q.obj P ⟶ (qis Sh).Q.obj Q) [IsIso u] :
    Universal ((C[B]).map u ≫ π) ↔ Universal π := by
  refine forall_congr' fun T ↦ ?_
  let v := (asIso u).homToEquiv (Z := (qis Sh).Q.obj T)
  let a (g : (qis Sh).Q.obj T ⟶ (qis Sh).Q.obj Q) := (C[B]).map g ≫ π
  simpa only [v, a, Function.comp_def, Iso.homToEquiv_apply, asIso_hom, Functor.map_comp,
    Category.assoc] using Function.Bijective.of_comp_iff a v.bijective

variable (R : Cx ⥤ Cx)

/-- Postcomposition preserves objectwise quasi-isomorphisms. -/
public theorem post_rel (B : Type 1) [Category.{0} B] (h : qis Sh ≤ (qis Sh).inverseImage R) :
    D[B] ≤ (D[B]).inverseImage ((Functor.whiskeringRight B _ _).obj R) :=
  fun _ _ _ hg j ↦ h _ (hg j)

private def post (h : qis Sh ≤ (qis Sh).inverseImage R)
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) :
    (C[B]).obj ((qis Sh).Q.obj (R.obj P)) ⟶ (D[B]).Q.obj (F ⋙ R) :=
  strict (Functor.constComp B P R).inv ≫ push _ (post_rel R B h) ((unitIso B P).inv ≫ π)

private def constTransformation (B : Type 1) [Category.{0} B] :
    R ⋙ Functor.const B ⟶ Functor.const B ⋙ (Functor.whiskeringRight B _ _).obj R where
  app X := (Functor.constComp B X R).inv
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

private theorem post_pre (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (u : (qis Sh).Q.obj P ⟶ (qis Sh).Q.obj Q)
    (π : (C[B]).obj ((qis Sh).Q.obj Q) ⟶ (D[B]).Q.obj F) :
    post R hR ((C[B]).map u ≫ π) = (C[B]).map (push R hR u) ≫ post R hR π := by
  have hn := push_nat
    (show qis Sh ≤ (D[B]).inverseImage (R ⋙ Functor.const B) from
      fun _ _ g hg ↦ const_rel B _ (hR g hg))
    (show qis Sh ≤ (D[B]).inverseImage _ from
      fun _ _ g hg ↦ post_rel R B hR _ (const_rel B g hg)) (constTransformation R B) u
  erw [← push_push R _ hR (const_rel B), ← push_push _ _ (const_rel B) (post_rel R B hR),
    const_push] at hn
  have hh : (unitIso B P).inv ≫ (C[B]).map u ≫ π =
      push _ (const_rel B) u ≫ (unitIso B Q).inv ≫ π := by
    rw [const_push, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  dsimp only [post, strict]
  rw [hh, push_comp, Category.assoc, ← Category.assoc ((D[B]).Q.map _)]
  dsimp only [constTransformation] at hn
  erw [← hn]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]


private theorem post_post (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F)
    (v : (D[B]).Q.obj F ⟶ (D[B]).Q.obj G) :
    post R hR (π ≫ v) = post R hR π ≫ push _ (post_rel R B hR) v := by
  rw [post, post, ← Category.assoc (unitIso B P).inv, push_comp, Category.assoc]

private theorem post_strict (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (c : (Functor.const B).obj P ⟶ F) :
    post R hR (strict c) = strict ((Functor.constComp B P R).inv ≫ Functor.whiskerRight c R) := by
  simp only [post, strict, Iso.inv_hom_id_assoc, push_map, Category.assoc, Functor.map_comp]
  rfl

private theorem strict_transfer
    (c : (Functor.const B).obj P ⟶ F) (d : (Functor.const B).obj Q ⟶ G)
    (e : P ≅ Q) (α : F ≅ G)
    (he : c ≫ α.hom = (Functor.const B).map e.hom ≫ d)
    (hd : IsHomotopyLimitCone (qis Sh) d) : Universal (strict c) := by
  have h := (pre_iff (strict d) ((qis Sh).Q.map e.hom)).mpr hd
  refine (post_iff _ ((D[B]).Q.map α.hom)).mp ?_
  have hn : (unitIso B P).hom ≫ (D[B]).Q.map ((Functor.const B).map e.hom) =
      (C[B]).map ((qis Sh).Q.map e.hom) ≫ (unitIso B Q).hom := by
    rw [← cancel_epi (unitIso B P).inv, Iso.inv_hom_id_assoc, ← const_push, push_map]
  dsimp only [strict] at h ⊢
  rw [Category.assoc, ← Functor.map_comp, he, Functor.map_comp, ← Category.assoc, hn, Category.assoc]
  exact h

private theorem transfer (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F)
    (u : F ⟶ G) (hu : (D[B]) u) (c : (Functor.const B).obj Q ⟶ G)
    (hp : Universal π) (hc : IsHomotopyLimitCone (qis Sh) c)
    (hq : IsHComplete Q) (hr : Universal (post R hR (strict c))) :
    IsHComplete P ∧ Universal (post R hR π) := by
  let i := Localization.isoOfHom (D[B]).Q (D[B]) u hu
  obtain ⟨e, he⟩ := uniqueIso _ (strict c) ((post_iff π i.hom).mpr hp) hc
  have h := (he e.hom).mpr rfl
  have hi := push_iso _ (post_rel R B hR) i.hom
  have hj := push_iso R hR e.hom
  refine ⟨complete_of_iso e.symm hq, (post_iff _ (push _ (post_rel R B hR) i.hom)).mp ?_⟩
  rw [← post_post, ← h, post_pre]
  exact (pre_iff _ _).mpr hr

end Universal

section Limit
open CochainComplex HomologicalComplex
variable {B : Type 1} [Category.{0} B] [HasLimitsOfShape B Mod]
local notation "Cd" => CochainComplex (B ⥤ Mod) ℤ
local notation "legs" I:arg => Cone.π (coneOfHasLimitEval (HomologicalComplex.asFunctor I))

private theorem resolved (s : Sh) (hR : qis Sh ≤ (qis Sh).inverseImage (scalarCone s))
    (limH : ∀ K : Cd, K.IsKInjective → IsHomotopyLimitCone (qis Sh) (legs K))
    (I : Cd) (hi : I.IsKInjective) :
    Universal (post (scalarCone s) hR (strict (legs I))) := by
  have hinj : (mappingCone (s • 𝟙 I)).IsKInjective := by
    rw [isKInjective_iff_rightOrthogonal] at hi ⊢
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
      (HomotopyCategory.mappingCone_triangleh_distinguished _) hi hi
  obtain ⟨e, he⟩ := reduced_cone I s
  rw [post_strict]
  exact strict_transfer _ _ e (coneIso I s) he (limH _ hinj)

private theorem resolved_limit (s : Sh) (hR : qis Sh ≤ (qis Sh).inverseImage (scalarCone s))
    (limH : ∀ K : Cd, K.IsKInjective → IsHomotopyLimitCone (qis Sh) (legs K))
    {P : Cx} {F : B ⥤ Cx} (I : Cd) (hi : I.IsKInjective) (u : F ⟶ I.asFunctor)
    (hu : (D[B]) u) (hc : ∀ j, IsHComplete (F.obj j))
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) (hp : Universal π) :
    IsHComplete P ∧ Universal (post (scalarCone s) hR π) := by
  have h (j : B) : IsHComplete (I.asFunctor.obj j) :=
    complete_of_iso (Localization.isoOfHom (qis Sh).Q (qis Sh) (u.app j) (hu j)) (hc j)
  exact transfer _ hR π u hu _ hp (limH I hi) (complete_limit I hi h) (resolved s hR limH I hi)
end Limit

section Restriction
variable {B J : Type 1} [Category.{0} B] [Category.{0} J] {P Q : Cx} {F G Z : B ⥤ Cx}
  (b : J ⥤ B)

/-- Restriction preserves objectwise quasi-isomorphisms. -/
public theorem restrict_rel :
    D[B] ≤ (D[J]).inverseImage ((Functor.whiskeringLeft J B Cx).obj b) :=
  fun _ _ _ hg j ↦ hg (b.obj j)

private def pull
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) :
    (C[J]).obj ((qis Sh).Q.obj P) ⟶ (D[J]).Q.obj (b ⋙ F) :=
  (unitIso J P).hom ≫ push _ (restrict_rel b) ((unitIso B P).inv ≫ π)

private theorem pull_pre
    (u : (qis Sh).Q.obj P ⟶ (qis Sh).Q.obj Q)
    (π : (C[B]).obj ((qis Sh).Q.obj Q) ⟶ (D[B]).Q.obj F) :
    pull b ((C[B]).map u ≫ π) = (C[J]).map u ≫ pull b π := by
  have hh : (unitIso B P).inv ≫ (C[B]).map u ≫ π =
      push _ (const_rel B) u ≫ (unitIso B Q).inv ≫ π := by
    rw [const_push, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have he : push _ (restrict_rel b) (push _ (const_rel B) u) = push _ (const_rel J) u := by
    rw [push_push]
    rfl
  rw [pull, pull, hh, push_comp, he, const_push]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem pull_post (R : Cx ⥤ Cx) (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) :
    pull b (post R hR π) = post R hR (pull b π) := by
  simp only [pull, post, strict, Category.assoc, Iso.inv_hom_id_assoc, push_comp, push_map,
    push_push]
  rfl

private theorem pull_roof
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F)
    (l : Z ⟶ F) (hl : (D[B]) l) (r : Z ⟶ G) :
    pull b (π ≫ (Localization.isoOfHom (D[B]).Q (D[B]) l hl).inv ≫ (D[B]).Q.map r) =
      pull b π ≫ (Localization.isoOfHom (D[J]).Q (D[J]) (Functor.whiskerLeft b l)
        (restrict_rel b _ hl)).inv ≫ (D[J]).Q.map (Functor.whiskerLeft b r) := by
  let e := Localization.isoOfHom (D[B]).Q (D[B]) l hl
  let d := Localization.isoOfHom (D[J]).Q (D[J]) (Functor.whiskerLeft b l) (restrict_rel b _ hl)
  have hi : push _ (restrict_rel b) e.inv = d.inv := by
    rw [← cancel_epi d.hom, Iso.hom_inv_id]
    have he : d.hom = push _ (restrict_rel b) e.hom := (push_map _ (restrict_rel b) l).symm
    rw [he, ← push_comp, e.hom_inv_id, ← (D[B]).Q.map_id, push_map, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [pull, pull, ← Category.assoc (unitIso B P).inv, push_comp, push_comp, push_map,
    Category.assoc]
  erw [hi]
  rfl

end Restriction

section Interfaces
variable {B J : Type 1} [Category.{0} B] [Category.{0} J] {P Q : Cx} {F G Z : B ⥤ Cx}
  (b : J ⥤ B)

private theorem push_eq {A T : Type*} [Category* A] [Category* T]
    {W : MorphismProperty A} {V : MorphismProperty T} {X Y : A}
    (H : A ⥤ T) (k : W ≤ V.inverseImage H) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    let i : W.IsInvertedBy (H ⋙ V.Q) := fun _ _ g hg ↦ V.Q_inverts _ (k g hg)
    let e := Localization.Construction.fac _ i
    push H k f = eqToHom (Functor.congr_obj e X).symm ≫
      (Localization.Construction.lift _ i).map f ≫ eqToHom (Functor.congr_obj e Y) := by
  rw [push_formula]
  simp only [Iso.app_inv, Iso.app_hom, eqToIso, eqToHom_app]

/-- Endpoint-corrected action of a relative functor. -/
@[expose] public def action {A T : Type*} [Category* A] [Category* T]
    {W : MorphismProperty A} {V : MorphismProperty T} {X Y : A}
    (H : A ⥤ T) (k : W ≤ V.inverseImage H) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    V.Q.obj (H.obj X) ⟶ V.Q.obj (H.obj Y) :=
  let i : W.IsInvertedBy (H ⋙ V.Q) := fun _ _ g hg ↦ V.Q_inverts _ (k g hg)
  let e := Localization.Construction.fac _ i
  eqToHom (Functor.congr_obj e X).symm ≫
    (Localization.Construction.lift _ i).map f ≫ eqToHom (Functor.congr_obj e Y)

/-- Restrict a coherent cone to another index category. -/
@[expose] public def restrictCone
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) :
    (C[J]).obj ((qis Sh).Q.obj P) ⟶ (D[J]).Q.obj (b ⋙ F) :=
  (unitIso J P).hom ≫ action _ (restrict_rel b) ((unitIso B P).inv ≫ π)

/-- Apply a relative functor to a coherent cone. -/
@[expose] public def applyCone (R : Cx ⥤ Cx) (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) :
    (C[B]).obj ((qis Sh).Q.obj (R.obj P)) ⟶ (D[B]).Q.obj (F ⋙ R) :=
  strict (Functor.constComp B P R).inv ≫ action _ (post_rel R B hR) ((unitIso B P).inv ≫ π)

private theorem applyCone_eq (R : Cx ⥤ Cx) (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) :
    applyCone R hR π = post R hR π := by rw [post, push_eq]; rfl

private theorem restrictCone_eq
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) :
    restrictCone b π = pull b π := by rw [pull, push_eq]; rfl

/-- On strict cones, restriction of a composite is computed before localization. -/
public theorem restrict_strict {N : Cx}
    (c : (Functor.const B).obj Q ⟶ F) (d : (Functor.const J).obj N ⟶ b ⋙ F)
    (g : Q ⟶ N) (hg : Functor.whiskerLeft b c = (Functor.const J).map g ≫ d)
    (u : (qis Sh).Q.obj P ⟶ (qis Sh).Q.obj Q) :
    restrictCone b ((C[B]).map u ≫ strict c) =
      (C[J]).map (u ≫ (qis Sh).Q.map g) ≫ strict d := by
  rw [restrictCone_eq, pull_pre, Functor.map_comp, Category.assoc]
  congr 1
  have hn : (unitIso J Q).hom ≫ (D[J]).Q.map ((Functor.const J).map g) =
      (C[J]).map ((qis Sh).Q.map g) ≫ (unitIso J N).hom := by
    rw [← cancel_epi (unitIso J Q).inv, Iso.inv_hom_id_assoc, ← const_push, push_map]
  simp only [pull, strict, Iso.inv_hom_id_assoc, push_map]
  change (unitIso J Q).hom ≫ (D[J]).Q.map (Functor.whiskerLeft b c) = _
  rw [hg, Functor.map_comp, ← Category.assoc, hn, Category.assoc]

/-- Restriction and reduction commute, including transport across both legs of a roof. -/
public theorem restrict_reduced (R : Cx ⥤ Cx) (hR : qis Sh ≤ (qis Sh).inverseImage R)
    (l : Z ⟶ F ⋙ R) (hl : (D[B]) l) (r : Z ⟶ G)
    {π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F}
    {π' : (C[J]).obj ((qis Sh).Q.obj Q) ⟶ (D[J]).Q.obj (b ⋙ F)}
    {ρ : (qis Sh).Q.obj P ⟶ (qis Sh).Q.obj Q}
    (hρ : (C[J]).map ρ ≫ π' = restrictCone b π) :
    (C[J]).map (action R hR ρ) ≫ applyCone R hR π' ≫
      (Localization.isoOfHom (D[J]).Q (D[J]) (Functor.whiskerLeft b l)
        (restrict_rel b _ hl)).inv ≫ (D[J]).Q.map (Functor.whiskerLeft b r) =
      restrictCone b (applyCone R hR π ≫ (Localization.isoOfHom (D[B]).Q (D[B]) l hl).inv ≫
        (D[B]).Q.map r) := by
  have ha : action R hR ρ = push R hR ρ := (push_eq R hR ρ).symm
  rw [restrictCone_eq] at hρ
  rw [ha, applyCone_eq, applyCone_eq, restrictCone_eq, pull_roof, pull_post, ← hρ,
    post_pre, Category.assoc]

/-- A K-injective resolution of diagrams computes the homotopy limit and its reduction.
The difference operator on countable products tests completeness. -/
public theorem limit_reduction [HasLimitsOfShape B Mod] (s : Sh)
    (hR : qis Sh ≤ (qis Sh).inverseImage (scalarCone s))
    (limH : ∀ K : CochainComplex (B ⥤ Mod) ℤ, K.IsKInjective →
      ∀ c : Cone K.asFunctor, IsLimit c → IsHomotopyLimitCone (qis Sh) c.π)
    (I : CochainComplex (B ⥤ Mod) ℤ) (hi : I.IsKInjective) (u : F ⟶ I.asFunctor)
    (hu : (D[B]) u) (hc : ∀ j, IsHComplete (F.obj j))
    (π : (C[B]).obj ((qis Sh).Q.obj P) ⟶ (D[B]).Q.obj F) (hp : Universal π) :
    IsHComplete P ∧ Universal (applyCone (scalarCone s) hR π) := by
  rw [applyCone_eq]
  exact resolved_limit s hR (fun K hK ↦ limH K hK _
    (HomologicalComplex.isLimitConeOfHasLimitEval K.asFunctor)) I hi u hu hc π hp

end Interfaces

end Masullo.ADI.Globalization.SpecialFibre
