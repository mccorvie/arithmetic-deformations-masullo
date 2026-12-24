module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Order.UpperLower.Basic
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodCoverLimits_Imports

/-!
# Finite gluing in a simultaneous injective resolution

An upper set in the intersection poset contains every further intersection
of each of its members. Sections on such sets glue by ordinary pullbacks
of complexes. Termwise injectivity of the diagram makes the restriction
maps surjective. Consequently these are also homotopy pullbacks, and stay
so under any exact change of coefficients.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.PeriodCoverLimits

open CategoryTheory Limits Pretriangulated

variable {J : Type} [PartialOrder J]

/-- Inclusion of a subdiagram of intersections. -/
@[expose] def incl (s : Set J) : s ⥤ J where
  obj i := i.val
  map f := homOfLE (leOfHom f)

section Limits
variable {C : Type*} [Category* C] [∀ (K : Type) [SmallCategory K], HasLimitsOfShape K C] (F : J ⥤ C)
  {s t : Set J}

/-- Restriction between two parts of the intersection diagram. -/
@[expose] def res (h : s ⊆ t) : limit (incl t ⋙ F) ⟶ limit (incl s ⋙ F) :=
  limit.pre (incl t ⋙ F) (show s ⥤ t from
    { obj := fun i => ⟨i.val, h i.property⟩
      map := fun f => homOfLE (leOfHom f) })

@[reassoc] theorem res_π (h : s ⊆ t) (i : s) :
    res F h ≫ limit.π (incl s ⋙ F) i =
      limit.π (incl t ⋙ F) ⟨i.val, h i.property⟩ :=
  limit.pre_π (incl t ⋙ F) (show s ⥤ t from
    { obj := fun i => ⟨i.val, h i.property⟩
      map := fun f => homOfLE (leOfHom f) }) i

private theorem glue {T : C} (hs : IsUpperSet s) (ht : IsUpperSet t)
    (a : T ⟶ limit (incl s ⋙ F)) (b : T ⟶ limit (incl t ⋙ F))
    (h : a ≫ res F (Set.inter_subset_left (t := t)) =
      b ≫ res F (Set.inter_subset_right (s := s))) :
    ∃ l : T ⟶ limit (incl (s ∪ t) ⋙ F), l ≫ res F Set.subset_union_left = a ∧
      l ≫ res F Set.subset_union_right = b := by
  classical
  let k (i : ↥(s ∪ t)) : T ⟶ F.obj i.val :=
    if hi : i.val ∈ s then a ≫ limit.π (incl s ⋙ F) ⟨_, hi⟩
    else b ≫ limit.π (incl t ⋙ F) ⟨_, i.property.resolve_left hi⟩
  have ks (i : ↥(s ∪ t)) (hi : i.val ∈ s) :
      k i = a ≫ limit.π (incl s ⋙ F) ⟨_, hi⟩ := dite_eq_left hi
  have kt (i : ↥(s ∪ t)) (hi : i.val ∈ t) :
      k i = b ≫ limit.π (incl t ⋙ F) ⟨_, hi⟩ := by
    by_cases hj : i.val ∈ s
    · rw [ks i hj]
      have e := congrArg (· ≫ limit.π (incl (s ∩ t) ⋙ F) ⟨i.val, hj, hi⟩) h
      rwa [Category.assoc, Category.assoc, res_π, res_π] at e
    · exact dite_eq_right hj
  have hn {i j : ↥(s ∪ t)} (f : i ⟶ j) : k i ≫ (incl (s ∪ t) ⋙ F).map f = k j := by
    have hij : i.val ≤ j.val := leOfHom f
    rcases i.property with hi | hi
    · erw [ks i hi, ks j (hs hij hi), Category.assoc]
      exact congrArg (a ≫ ·) (limit.w (incl s ⋙ F)
        (homOfLE (show (⟨i.val, hi⟩ : s) ≤ ⟨j.val, hs hij hi⟩ from hij)))
    · erw [kt i hi, kt j (ht hij hi), Category.assoc]
      exact congrArg (b ≫ ·) (limit.w (incl t ⋙ F)
        (homOfLE (show (⟨i.val, hi⟩ : t) ≤ ⟨j.val, ht hij hi⟩ from hij)))
  let d : Cone (incl (s ∪ t) ⋙ F) :=
    ⟨T, ⟨k, fun i j f => (Category.id_comp _).trans (hn f).symm⟩⟩
  refine ⟨limit.lift _ d, limit.hom_ext (fun i => ?_), limit.hom_ext (fun i => ?_)⟩
  · erw [Category.assoc, res_π, limit.lift_π]
    exact ks ⟨i.val, Or.inl i.property⟩ i.property
  · erw [Category.assoc, res_π, limit.lift_π]
    exact kt ⟨i.val, Or.inr i.property⟩ i.property

/-- Sections on the union of two upper sets form a pullback. -/
theorem square (hs : IsUpperSet s) (ht : IsUpperSet t) :
    IsPullback (res F (Set.subset_union_left (s := s) (t := t)))
      (res F Set.subset_union_right) (res F Set.inter_subset_left)
      (res F Set.inter_subset_right) := by
  refine IsPullback.mk' (limit.hom_ext (fun i => ?_)) ?_ (fun {_} => glue F hs ht)
  · erw [Category.assoc, Category.assoc, res_π, res_π, res_π, res_π]
  · intro T a b ha hb
    refine limit.hom_ext fun i => ?_
    rcases i.property with hi | hi
    · have e := congrArg (· ≫ limit.π (incl s ⋙ F) ⟨i.val, hi⟩) ha
      simp only [Category.assoc, res_π] at e
      exact e
    · have e := congrArg (· ≫ limit.π (incl t ⋙ F) ⟨i.val, hi⟩) hb
      simp only [Category.assoc, res_π] at e
      exact e

end Limits

section Epi
variable {R : Type} [CommRing R] {s t : Set J}
local notation "M" => (ModuleCat R : Type 1)

private def support (hs : IsUpperSet s) : J ⥤ Type where
  obj i := PLift (i ∈ s)
  map f := ↾fun hi => ⟨hs (leOfHom f) hi.down⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private theorem extend (E : J ⥤ M) [Injective E] (hs : IsUpperSet s)
    (a : support hs ⟶ E ⋙ forget M) :
    ∃ b : (Functor.const J).obj PUnit ⟶ E ⋙ forget M,
      ∀ i (hi : i ∈ s), b.app i PUnit.unit = a.app i ⟨hi⟩ := by
  let u : support hs ⟶ (Functor.const J).obj PUnit :=
    { app := fun _ => ↾fun _ => PUnit.unit }
  let L := (Functor.whiskeringRight J _ _).obj (ModuleCat.free R)
  let adj := (ModuleCat.adj R).whiskerRight J
  have hm : Mono (L.map u) := by
    rw [NatTrans.mono_iff_mono_app]
    intro i
    apply (ModuleCat.mono_iff_injective _).mpr
    exact Finsupp.mapDomain_injective (f := fun _ : PLift (i ∈ s) => PUnit.unit)
      (fun _ _ _ => Subsingleton.elim _ _)
  let d := (adj.homEquiv _ E).symm a
  let v := Injective.factorThru d (L.map u)
  refine ⟨adj.homEquiv _ E v, fun i hi => ?_⟩
  have h : u ≫ adj.homEquiv _ E v = a := by
    rw [← adj.homEquiv_naturality_left, show L.map u ≫ v = d from
      Injective.comp_factorThru _ _, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h i) ⟨hi⟩

private theorem epi_mod (E : J ⥤ M) [Injective E] (hs : IsUpperSet s) (h : s ⊆ t) :
    Epi (res E h) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  let a : support hs ⟶ E ⋙ forget M := by
    refine ⟨fun i => ↾fun hi => limit.π (incl s ⋙ E) ⟨i, hi.down⟩ x, ?_⟩
    intro i j f
    ext hi
    let k := homOfLE (show (⟨i, hi.down⟩ : s) ≤ ⟨j, hs (leOfHom f) hi.down⟩ from leOfHom f)
    exact (ConcreteCategory.congr_hom (limit.w (incl s ⋙ E) k) x).symm
  obtain ⟨b, hb⟩ := extend E hs a
  let d : Cone ((incl t ⋙ E) ⋙ forget M) := ⟨PUnit, Functor.whiskerLeft (incl t) b⟩
  let L := isLimitOfPreserves (forget M) (limit.isLimit (incl t ⋙ E))
  refine ⟨L.lift d PUnit.unit, ?_⟩
  let K := isLimitOfPreserves (forget M) (limit.isLimit (incl s ⋙ E))
  apply ((Types.isLimit_iff_bijective_sectionOfCone _).mp ⟨K⟩).injective
  apply Subtype.ext
  funext i
  have hr := ConcreteCategory.congr_hom (res_π E h i) (L.lift d PUnit.unit)
  exact hr.trans ((ConcreteCategory.congr_hom (L.fac d ⟨i.val, h i.property⟩) PUnit.unit).trans
    (hb i.val i.property))

end Epi

section Complex
variable {R : Type} [CommRing R] {s t : Set J}
local notation "M" => (ModuleCat R : Type 1)

variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

private theorem epi_complex (hf : ∀ n : ℤ, Injective (F ⋙ HomologicalComplex.eval M (.up ℤ) n))
    (hs : IsUpperSet s) (h : s ⊆ t) : Epi (res F h) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  let E := HomologicalComplex.eval M (.up ℤ) n
  let u : s ⥤ t := { obj := fun i => ⟨i.val, h i.property⟩
                     map := fun f => homOfLE (leOfHom f) }
  have hi : Injective (F ⋙ E) := hf n
  have he : Epi (limit.pre ((incl t ⋙ F) ⋙ E) u) := epi_mod (F ⋙ E) hs h
  let q := limit.post (u ⋙ incl t ⋙ F) E
  have hq : Epi (E.map (limit.pre (incl t ⋙ F) u) ≫ q) := by
    rw [show q = limit.post (u ⋙ incl t ⋙ F) E from rfl, limit.pre_post]
    infer_instance
  have hw : E.map (limit.pre (incl t ⋙ F) u) =
      (E.map (limit.pre (incl t ⋙ F) u) ≫ q) ≫ inv q := by simp
  change Epi (E.map (limit.pre (incl t ⋙ F) u))
  rw [hw]
  infer_instance

/-- The Mayer–Vietoris sequence on two upper subdiagrams is short exact
on the chosen resolution, before passing to the derived category. -/
theorem shortExact (hf : ∀ n : ℤ, Injective (F ⋙ HomologicalComplex.eval M (.up ℤ) n))
    (hs : IsUpperSet s) (ht : IsUpperSet t) :
    (square F hs ht).shortComplex'.ShortExact := by
  have := epi_complex F hf (hs.inter ht) Set.inter_subset_left
  exact { exact := (square F hs ht).exact_shortComplex'
          mono_f := (square F hs ht).mono_shortComplex'_f
          epi_g := epi_of_epi_fac (biprod.inl_desc _ _) }

end Complex

section Ends
variable {C : Type*} [Category* C] [∀ (K : Type) [SmallCategory K], HasLimitsOfShape K C] (F : J ⥤ C)

/-- Evaluation at the first index computes a principal upper piece. -/
theorem first (i : J) :
    IsIso (limit.π (incl (Set.Ici i) ⋙ F) ⟨i, le_refl i⟩) :=
  isIso_π_of_isInitial (IsInitial.ofUniqueHom (fun j => homOfLE j.property)
    (fun _ _ => Subsingleton.elim _ _)) _

/-- The empty subdiagram has zero sections. -/
theorem empty [HasZeroMorphisms C] : IsZero (limit (incl (∅ : Set J) ⋙ F)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  exact limit.hom_ext fun i => False.elim i.property

/-- All intersections recover the original total complex. -/
theorem all : IsIso (limit.pre F (incl Set.univ)) := by
  let d : Cone F :=
    { pt := limit (incl Set.univ ⋙ F)
      π := { app := fun i => limit.π (incl Set.univ ⋙ F) ⟨i, trivial⟩
             naturality := fun i j f => (Category.id_comp _).trans
               (limit.w (incl Set.univ ⋙ F) (homOfLE (show (⟨i, trivial⟩ : ↥(Set.univ : Set J))
                 ≤ ⟨j, trivial⟩ from leOfHom f))).symm } }
  refine ⟨limit.lift _ d, limit.hom_ext (fun i => ?_), limit.hom_ext (fun i => ?_)⟩
  · rw [Category.assoc, limit.lift_π, Category.id_comp]
    exact limit.pre_π F (incl Set.univ) ⟨i, trivial⟩
  · erw [Category.assoc, limit.pre_π, limit.lift_π, Category.id_comp]
    rfl

end Ends

end Masullo.Foundations.PrismaticSite.PeriodCoverLimits
