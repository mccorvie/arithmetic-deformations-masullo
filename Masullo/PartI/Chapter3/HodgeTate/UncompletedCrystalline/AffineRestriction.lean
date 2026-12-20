module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.AffineRestriction_Imports

/-! # Restriction of maps into injective diagrams

Restriction computes maps into a bounded below complex if in each degree the
restricted diagram is injective and maps into that term are determined by
restriction. We work in the localization of diagrams of complexes.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.AffineRestriction

open CategoryTheory Limits DerivedCategory HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

variable {J A : Type 1} [Category.{0} J] [Category.{0} A]
  {V : Type 2} [Category.{1} V] [Abelian V]
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" => CochainComplex V ℤ

/-- A term admitting unique extension from the subcategory and injective there. -/
public structure LocalTerm (i : A ⥤ J) (F : J ⥤ V) : Prop where
  restrict (G : J ⥤ V) : Function.Bijective (Functor.whiskerLeft i : (G ⟶ F) → _)
  injective : Injective (i ⋙ F)

section

variable {i : A ⥤ J} {F : J ⥤ V}

/-- A term recovered by right Kan extension from an injective is injective. -/
public theorem LocalTerm.injective_full (h : LocalTerm i F) : Injective F where
  factors {X Y} f u _ := by
    have := h.injective
    have : Mono (Functor.whiskerLeft i u) :=
      (NatTrans.mono_iff_mono_app _).mpr (fun a => (NatTrans.mono_iff_mono_app u).mp inferInstance (i.obj a))
    obtain ⟨g, hg⟩ := (h.restrict Y).surjective
      (Injective.factorThru (Functor.whiskerLeft i f) (Functor.whiskerLeft i u))
    refine ⟨g, (h.restrict X).injective ?_⟩
    rw [Functor.whiskerLeft_comp, hg, Injective.comp_factorThru]

end

/-- Interchange the diagram and cochain indices. -/
@[expose] public def collectTerms (J : Type 1) [Category.{0} J] (V : Type 2) [Category.{1} V]
    [Abelian V] : (J ⥤ CochainComplex V ℤ) ⥤ CochainComplex (J ⥤ V) ℤ where
  obj F :=
    { X n := F ⋙ HomologicalComplex.eval _ _ n
      d n m := Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ n m)
      shape n m h := NatTrans.ext (funext fun j => (F.obj j).shape n m h)
      d_comp_d' n m k _ _ := NatTrans.ext (funext fun j => (F.obj j).d_comp_d n m k) }
  map f :=
    { f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
      comm' n m _ := NatTrans.ext (funext fun j => (f.app j).comm n m) }
  map_id _ := by ext n j; rfl
  map_comp _ _ := by ext n j; rfl

local notation "T(" B ")" => collectTerms B V
local notation "R(" B ")" => (collectTerms B V ⋙ DerivedCategory.Q)

section

variable (W : CategoryTheory.MorphismProperty (J ⥤ CochainComplex V ℤ))

private theorem diagrams_localization
    (hw : ∀ {F G : J ⥤ Cx} (f : F ⟶ G), W f ↔ ∀ j, QuasiIso (f.app j)) :
    (R(J)).IsLocalization W := by
  let e : CochainComplex (J ⥤ V) ℤ ≌ J ⥤ Cx :=
    { functor := complexOfFunctorsToFunctorToComplex
      inverse := T(J)
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := by intro X; exact Category.comp_id _ }
  refine Functor.IsLocalization.of_equivalence_source Q
    (HomologicalComplex.quasiIso (J ⥤ V) upZ) _ W e ?_ ?_ (Iso.refl _)
  · intro F G f hf
    exact W.le_isoClosure _ ((hw _).mpr ((HomologicalComplex.quasiIso_iff_evaluation f).mp hf))
  · intro F G f hf
    exact (isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_iff_evaluation ((T(J)).map f)).mpr ((hw f).mp hf))

private theorem strict_maps (hw : ∀ {F G : J ⥤ Cx} (f : F ⟶ G), W f ↔ ∀ j, QuasiIso (f.app j))
    (G F : J ⥤ Cx) (hF : ((T(J)).obj F).IsKInjective) :
    Function.Surjective (W.Q.map : (G ⟶ F) → _) ∧
    ∀ f g : G ⟶ F, W.Q.map f = W.Q.map g ↔
      Nonempty (Homotopy ((T(J)).map f) ((T(J)).map g)) := by
  let := diagrams_localization W hw
  let e := Localization.homEquiv W W.Q (R(J)) (X := G) (Y := F)
  let P := (T(J)).obj G
  let L := (T(J)).obj F
  let d := quotientCompQhIso (J ⥤ V)
  let q := HomotopyCategory.quotient (J ⥤ V) upZ
  have b := CochainComplex.IsKInjective.Qh_map_bijective (q.obj P) L
  constructor
  · intro f
    obtain ⟨g, hg⟩ := b.surjective (d.hom.app P ≫ e f ≫ d.inv.app L)
    obtain ⟨u, rfl⟩ := q.map_surjective g
    refine ⟨complexOfFunctorsToFunctorToComplex.map u, e.injective ?_⟩
    erw [Localization.homEquiv_map]
    change Q.map u = e f
    apply (cancel_epi (d.hom.app P)).mp
    erw [← d.hom.naturality, Functor.comp_map, hg, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  · intro f g
    rw [← e.injective.eq_iff]
    erw [Localization.homEquiv_map, Localization.homEquiv_map]
    change Q.map ((T(J)).map f) = Q.map ((T(J)).map g) ↔ _
    refine ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ (b.injective ?_)⟩,
      fun ⟨h⟩ => Q_map_eq_of_homotopy _ h⟩
    apply (cancel_mono (d.hom.app L)).mp
    exact (d.hom.naturality ((T(J)).map f)).trans
      ((congrArg (d.hom.app P ≫ ·) h).trans (d.hom.naturality ((T(J)).map g)).symm)

end

section

variable (i : A ⥤ J) (G F : J ⥤ CochainComplex V ℤ)

private theorem lift_map
    (hF : ∀ n, LocalTerm i (((T(J)).obj F).X n)) (v : i ⋙ G ⟶ i ⋙ F) :
    ∃ f : G ⟶ F, Functor.whiskerLeft i f = v := by
  let X := (T(J)).obj G
  let Y := (T(J)).obj F
  let u := (T(A)).map v
  choose a ha using fun n => ((hF n).restrict (X.X n)).surjective (u.f n)
  let f : X ⟶ Y :=
    { f := a
      comm' := fun n m _ => by
        apply ((hF m).restrict (X.X n)).injective
        rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, ha, ha]
        exact u.comm n m }
  refine ⟨complexOfFunctorsToFunctorToComplex.map f, ?_⟩
  exact NatTrans.ext (funext fun x => HomologicalComplex.Hom.ext
    (funext fun n => NatTrans.congr_app (ha n) x))

private theorem lift_homotopy (hF : ∀ n, LocalTerm i (((T(J)).obj F).X n)) (f g : G ⟶ F)
    (h : Homotopy ((T(A)).map (Functor.whiskerLeft i f)) ((T(A)).map (Functor.whiskerLeft i g))) :
    Nonempty (Homotopy ((T(J)).map f) ((T(J)).map g)) := by
  let X := (T(J)).obj G
  choose a ha using fun n m => ((hF m).restrict (X.X n)).surjective (h.hom n m)
  refine ⟨⟨a, fun n m hnm => ((hF m).restrict (X.X n)).injective ?_,
    fun n => ((hF n).restrict (X.X n)).injective ?_⟩⟩
  · rw [ha, h.zero _ _ hnm]
    rfl
  · let c := ComplexShape.up ℤ
    have add {P B : J ⥤ V} (f g : P ⟶ B) : Functor.whiskerLeft i (f + g) =
        Functor.whiskerLeft i f + Functor.whiskerLeft i g := rfl
    change _ = Functor.whiskerLeft i
      (X.d n (c.next n) ≫ a (c.next n) n + a n (c.prev n) ≫
        ((T(J)).obj F).d (c.prev n) n + _)
    rw [add, add,
      Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, ha, ha]
    exact h.comm n

end

private theorem kInjective (F : J ⥤ Cx) (d : ℤ)
    (hd : ∀ j, (F.obj j).IsStrictlyGE d)
    (h : ∀ n, Injective (((T(J)).obj F).X n)) : ((T(J)).obj F).IsKInjective := by
  have : ((T(J)).obj F).IsStrictlyGE d :=
    (CochainComplex.isStrictlyGE_iff _ d).mpr fun n hn =>
      (Functor.isZero_iff _).mpr fun j => (F.obj j).isZero_of_isStrictlyGE d n hn
  exact CochainComplex.isKInjective_of_injective _ d

/-- Restriction induces a bijection of localized Hom sets into a bounded below
complex of local injective terms. The map need only agree with restriction on
strict transformations, since every morphism to this target has a representative. -/
public theorem bijective (i : A ⥤ J) (W : MorphismProperty (J ⥤ Cx))
    (W' : MorphismProperty (A ⥤ Cx))
    (hw : ∀ {F G : J ⥤ Cx} (f : F ⟶ G), W f ↔ ∀ j, QuasiIso (f.app j))
    (hw' : ∀ {F G : A ⥤ Cx} (f : F ⟶ G), W' f ↔ ∀ a, QuasiIso (f.app a))
    (G F : J ⥤ Cx) (d : ℤ) (hd : ∀ j, (F.obj j).IsStrictlyGE d)
    (hF : ∀ n, LocalTerm i (F ⋙ HomologicalComplex.eval _ _ n))
    (r : (W.Q.obj G ⟶ W.Q.obj F) → (W'.Q.obj (i ⋙ G) ⟶ W'.Q.obj (i ⋙ F)))
    (hr : ∀ f : G ⟶ F, r (W.Q.map f) = W'.Q.map (Functor.whiskerLeft i f)) :
    Function.Bijective r := by
  have h := strict_maps W hw G F (kInjective F d hd fun n => (hF n).injective_full)
  have h' := strict_maps W' hw' (i ⋙ G) (i ⋙ F)
    (kInjective _ d (fun a => hd (i.obj a)) fun n => (hF n).injective)
  constructor
  · intro f g he
    obtain ⟨a, rfl⟩ := h.1 f
    obtain ⟨b, rfl⟩ := h.1 g
    rw [hr, hr] at he
    obtain ⟨k⟩ := (h'.2 _ _).mp he
    exact (h.2 a b).mpr (lift_homotopy i G F hF a b k)
  · intro v
    obtain ⟨b, rfl⟩ := h'.1 v
    obtain ⟨a, rfl⟩ := lift_map i G F hF b
    exact ⟨_, hr a⟩

section Sums

open Preadditive

variable {i : A ⥤ J} {F : J ⥤ V}

/-- A vanishing term is local. -/
public theorem LocalTerm.zero (h : ∀ j, IsZero (F.obj j)) : LocalTerm i F := by
  have h₁ := (Functor.isZero_iff F).mpr h
  have h₂ := (Functor.isZero_iff (i ⋙ F)).mpr fun a => h (i.obj a)
  exact ⟨fun _ => ⟨fun _ _ _ => h₁.eq_of_tgt _ _, fun _ => ⟨0, h₂.eq_of_tgt _ _⟩⟩,
    ⟨fun _ _ _ => ⟨0, h₂.eq_of_tgt _ _⟩⟩⟩

/-- Transport the term criterion along a natural isomorphism. -/
public theorem LocalTerm.of_iso {G : J ⥤ V} (e : F ≅ G) (h : LocalTerm i G) :
    LocalTerm i F := by
  let R := (Functor.whiskeringLeft A J V).obj i
  refine ⟨fun X => ?_, Injective.of_iso (R.mapIso e.symm) h.injective⟩
  change Function.Bijective (R.map : (X ⟶ F) → _)
  rw [← Function.Bijective.of_comp_iff' ((R.mapIso e).homToEquiv.bijective)]
  have eq : (R.mapIso e).homToEquiv ∘ (R.map : (X ⟶ F) → _) =
      (R.map : (X ⟶ G) → _) ∘ e.homToEquiv := funext fun f => (R.map_comp f e.hom).symm
  rw [eq]
  exact (h.restrict X).comp e.homToEquiv.bijective

private theorem local_of_sum {ι : Type} [Fintype ι] {B : ι → J ⥤ V}
    (h : ∀ j, LocalTerm i (B j)) (p : ∀ j, F ⟶ B j) (a : ∀ j, B j ⟶ F)
    (w : ∑ j, p j ≫ a j = 𝟙 F) : LocalTerm i F := by
  let R := (Functor.whiskeringLeft A J V).obj i
  have eq {C : Type 2} [Category.{1} C] [Preadditive C] {Y Z : C} {D : ι → C}
      (p : ∀ j, Z ⟶ D j) (a : ∀ j, D j ⟶ Z) (w : ∑ j, p j ≫ a j = 𝟙 Z) (f : Y ⟶ Z) :
      ∑ j, (f ≫ p j) ≫ a j = f := by
    simp only [Category.assoc, ← comp_sum, w, Category.comp_id]
  have w' : ∑ j, R.map (p j) ≫ R.map (a j) = 𝟙 (R.obj F) := by
    simp only [← R.map_comp, ← R.map_sum, w, R.map_id]
  constructor
  · intro X
    change Function.Bijective (R.map : (X ⟶ F) → _)
    constructor
    · intro f g hfg
      have hg (j : ι) : f ≫ p j = g ≫ p j := (h j).restrict X |>.injective <| by
        change R.map _ = R.map _
        rw [R.map_comp, R.map_comp, hfg]
      exact (eq p a w f).symm.trans ((Finset.sum_congr rfl fun j _ =>
        congrArg (· ≫ a j) (hg j)).trans (eq p a w g))
    · intro f
      choose v hv using fun j => ((h j).restrict X).surjective (f ≫ R.map (p j))
      refine ⟨∑ j, v j ≫ a j, ?_⟩
      rw [R.map_sum]
      exact (Finset.sum_congr rfl fun j _ => (R.map_comp _ _).trans
        (congrArg (· ≫ R.map (a j)) (hv j))).trans (eq _ _ w' f)
  · change Injective (R.obj F)
    constructor
    intro X Y f u _
    have (j : ι) : Injective (R.obj (B j)) := (h j).injective
    refine ⟨∑ j, Injective.factorThru (f ≫ R.map (p j)) u ≫ R.map (a j), ?_⟩
    rw [comp_sum]
    exact (Finset.sum_congr rfl fun j _ => Injective.comp_factorThru_assoc _ _ _).trans (eq _ _ w' f)

/-- In a finite total degree the local terms are closed under the direct sum. -/
public theorem LocalTerm.cofan {ι : Type} [Finite ι] {B : ι → J ⥤ V}
    (h : ∀ j, LocalTerm i (B j)) (a : ∀ j, B j ⟶ F) (w : IsColimit (Cofan.mk F a)) :
    LocalTerm i F := by
  let := Fintype.ofFinite ι
  let b := Bicone.ofColimitCocone w
  exact local_of_sum h b.π b.ι (IsBilimit.total (biconeIsBilimitOfColimitCoconeOfIsColimit w))

end Sums
end Masullo.Complete.UncompletedCrystalline.AffineRestriction
