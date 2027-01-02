module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Strict
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity
import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Limits

/-!
# Realizing the actual comparison of two resolutions

Paper: Complete I.1.6.4.3, p. 46. We retain the natural transformation
on the full operator diagram, so that the algebra map realizes the
zigzag of specified augmentations.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory SSet TauCeti SSet.HomotopyCategory
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open CAlgEndpoint OperatorDescent OperatorTuples
attribute [local instance] CochainComplex.symmetricCategory

local notation "B" => nerve (FinPointed : Type 1)
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "hm(" f ")" => HomotopyCategory.mk pt(f)
variable {J : Type 1} [Category.{0} J]

section Realize
open OperatorDescent.Arity

private theorem fixed_id : Fixed (𝟭 FinPointed.{1}) := by
  intro f hf
  refine NatTrans.ext (funext fun x => FinPointed.hom_ext fun i => ?_)
  have h := f.naturality (pick x i)
  change pick x i ≫ f.app x = f.app (FinPointed.mk 1) ≫ pick x i at h
  erw [one_fixed (f.app (FinPointed.mk 1)) inferInstance, Category.id_comp] at h
  exact congrArg (fun g : (FinPointed.mk 1 : FinPointed.{1}) ⟶ x => g.toFun 1) h

private theorem fixed_fst {K : SSet.{1}} (e : Edge pt(fst B K) pt(fst B K))
    (he : e.IsEquivalence) : e.edge = (Edge.id pt(fst B K)).edge := by
  apply Rigid.eval_ext e (Edge.id _) he
  rintro ⟨m,x⟩
  let l := lift (𝟙 B) (SSet.const x)
  let p := (pre l).app B
  have h : p.app _ pt(fst B K) = pt(nerveMap (𝟭 FinPointed.{1})) := by
    dsimp only [p,l]
    rw [pre_app_app_ihomObj₀Equiv_symm, lift_fst]
    rfl
  have h₁ := fixed_edge _ fixed_id ((e.map p).ofEq h h)
    ((Edge.isEquivalence_ofEq_iff _ _).mpr (he.map p))
  have h₂ := fixed_edge _ fixed_id (((Edge.id pt(fst B K)).map p).ofEq h h)
    ((Edge.isEquivalence_ofEq_iff _ _).mpr ((Edge.isEquivalence_id _).map p))
  have heq : (e.map p).edge = ((Edge.id pt(fst B K)).map p).edge :=
    by
      have k := congrArg Edge.edge (h₁.trans h₂.symm)
      exact k
  have hpm : p ≫ evalAt m B = evalAt (m,x) B := by
    unfold p
    rw [SectionLimit.pre_eval]
    congr 1
    refine Prod.ext rfl ?_
    change (SSet.const x : B ⟶ K).app _ m = x
    simp
  rw [← hpm, Edge.map_edge, Edge.map_edge, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  exact congrArg ((evalAt m B).app _) heq

variable {X : SSet.{1}} (q : X ⟶ B) [InnerFibration q]
  (f g : nerve J ⟶ (inertSections q : SSet))

/-- Lift a specified operator equivalence to inert sections, keeping the
whole underlying path, including its dependence on the parameter. -/
theorem realize_edge (e : Edge pt(run q f) pt(run q g)) (he : e.IsEquivalence) :
    ∃ a : Edge pt(f) pt(g), a.IsEquivalence ∧
      (ihomEdgeEquiv f g a).h ≫ includeSections q = restrictedPath (𝟙 (B ⊗ nerve J)) e := by
  have hv : ((ihom (B ⊗ nerve J)).map q).app _ e.edge =
      (Edge.id pt(run q g ≫ q)).edge := by
    let k := (ihom (B ⊗ nerve J)).map q
    have h₀ := (Rigid.post_vertex q _).trans (congrArg (ihomObj₀Equiv _ _).symm (run_over q f))
    have h₁ := (Rigid.post_vertex q _).trans (congrArg (ihomObj₀Equiv _ _).symm (run_over q g))
    have hd := fixed_fst ((e.map k).ofEq h₀ h₁)
      ((Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _))
    rw [run_over]
    exact hd
  let v := restrictedPath (𝟙 (B ⊗ nerve J)) e
  have h₀ : ι₀ ≫ v = f ≫ includeSections q := by
    dsimp only [v]
    rw [restricted_zero, Category.id_comp, run_curry,
      includeSections]
  have h₁ : ι₁ ≫ v = g ≫ includeSections q := by
    dsimp only [v]
    rw [restricted_one, Category.id_comp, run_curry,
      includeSections]
  have hw : Subcomplex.range v ≤ coherentSections q := path_sections e hv
  obtain ⟨H,hH⟩ := lift_inert q f g v h₀ h₁ hw
  refine ⟨(ihomEdgeEquiv f g).symm H,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x => ?_,
    by rw [Equiv.apply_symm_apply]; exact hH⟩
  apply inert_detect
  let j := lift (𝟙 B) (SSet.const x) ≫ (𝟙 (B ⊗ nerve J))
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := e.map ((pre j).app X)) ?_).mpr (he.map _)
  rw [track_edge, hH]
  dsimp only [v]
  rw [restricted_vertex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end Realize

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "A" T:max => TotalLoc.derivedAlgebras T

/-- Pass from the product of nerves to the nerve of the product. -/
@[expose] def flip : B ⊗ nerve J ⟶ nerve (FinPointed.{1} × J) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := rfl

/-- The coherent realization of a family of strict K-flat algebras. -/
@[expose] def realize (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R))) :
    nerve J ⟶ (A R).obj :=
  nerveMap F ≫ strictToCAlg R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2

theorem realize_diagram (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R))) :
    Arity.run (derivedArity R) (realize F) =
      flip ≫ nerveMap (family F) ≫ localizeOp R := by
  erw [Arity.run, ihomOver.homEquiv_apply_coe, realize, Category.assoc,
    Category.assoc, uncurry_natural_left, strictOperator_formula]
  rfl

theorem realize_extended (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R))) :
    Arity.run (derivedArity S) (realize F ≫ extend φ) =
      (flip ≫ nerveMap (family F)) ≫ localizeOp R ≫ (descent φ).map := by
  have h (T : Type) [CommRing T] (u : nerve J ⟶ (A T).obj) :
      Arity.run (derivedArity T) u = B ◁ u ≫ evaluate (derivedArity T) := by
    erw [Arity.run, ← ihomOver.homEquiv_comp_coe]
    rfl
  rw [← Category.assoc _ (localizeOp R), Category.assoc _ (nerveMap _), ← realize_diagram,
    h R (realize F)]
  erw [h S (realize F ≫ extend φ), MonoidalCategory.whiskerLeft_comp, Category.assoc,
    extend_evaluate, Category.assoc]
  rfl

section Path
variable {X K W : SSet.{1}} [X.Quasicategory]

/-- Pull back an operator comparison along its labeling functor. -/
@[expose] def pullIso (u : W ⟶ K) {p q : K ⟶ X} (e : Edge pt(p) pt(q))
    (he : e.IsEquivalence) {f g : W ⟶ X} (a : u ≫ p = f) (b : u ≫ q = g) :
    hm(f) ≅ hm(g) :=
  let z := (e.map ((pre u).app X)).ofEq
    ((pre_app_app_ihomObj₀Equiv_symm u p).trans (congrArg (ihomObj₀Equiv _ _).symm a))
    ((pre_app_app_ihomObj₀Equiv_symm u q).trans (congrArg (ihomObj₀Equiv _ _).symm b))
  @asIso _ _ _ _ (homMk z)
    ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk z).mp
      ((Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _)))

end Path

local notation "inc" T:max => Functor.mapCommMon (ObjectProperty.ι (flatCochains T))

/-- The isomorphism on the full diagram of operations obtained by
localizing the specified quasi-isomorphism of strict algebras. -/
@[expose] def augmentIso
    (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains S)))
    (H : J ⥤ CommMon (CochainComplex (ModuleCat.{0} S) ℤ))
    (a : F ⋙ inc S ⟶ H) (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    hm(Arity.run (derivedArity S) (realize F)) ≅ hm(flip ≫ nerveMap (family H) ≫ localizeAll S) :=
  pullIso (flip ≫ nerveMap (operatorChoices F H a ha)) (comparison S) (comparison_equiv S)
    (by
      rw [realize_diagram, ← choices_source F H a ha]
      rfl)
    rfl

/-- Before the augmentation, the first step is the coherent comparison
from descent of the scalar extension functor. -/
@[expose] def extendIso (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R))) :
    hm(Arity.run (derivedArity S) (realize F ≫ extend φ)) ≅
      hm(Arity.run (derivedArity S) (realize (F ⋙ (flat φ).mapCommMon))) :=
  pullIso (flip ≫ nerveMap (family F)) (descent φ).comparison (descent φ).equiv
    (realize_extended φ F).symm (by
      rw [realize_diagram, ← operators_family]
      rfl)

/-- The prescribed zigzag through the common target in all complexes. -/
@[expose] def spanIso
    (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R)))
    (G : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains S)))
    (H : J ⥤ CommMon (CochainComplex (ModuleCat.{0} S) ℤ))
    (a : (F ⋙ (flat φ).mapCommMon) ⋙ inc S ⟶ H) (b : G ⋙ inc S ⟶ H)
    (ha : ∀ j, QuasiIso (a.app j).hom.hom) (hb : ∀ j, QuasiIso (b.app j).hom.hom) :
    hm(Arity.run (derivedArity S) (realize F ≫ extend φ)) ≅
      hm(Arity.run (derivedArity S) (realize G)) :=
  extendIso φ F ≪≫ augmentIso _ H a ha ≪≫ (augmentIso G H b hb).symm

/-- A representative of a specified map of diagrams of operations. -/
theorem realize_iso {X : SSet.{1}} (q : X ⟶ B) [InnerFibration q]
    (f g : nerve J ⟶ (inertSections q : SSet))
    (i : hm(Arity.run q f) ≅ hm(Arity.run q g)) :
    ∃ a : Edge pt(f) pt(g), a.IsEquivalence ∧
      ∃ e : Edge pt(Arity.run q f) pt(Arity.run q g), homMk e = i.hom ∧
        (ihomEdgeEquiv f g a).h ≫ Arity.includeSections q =
          restrictedPath (𝟙 (B ⊗ nerve J)) e := by
  have := quasicategory_of_innerFibration q
  obtain ⟨e, he⟩ := homMk_surjective i.hom
  obtain ⟨a, ha, h⟩ := realize_edge q f g e
    ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).mpr (by rw [he]; infer_instance))
  exact ⟨a, ha, e, he, h⟩

end Masullo.Complete.EInfinity.AlgebraScalar
