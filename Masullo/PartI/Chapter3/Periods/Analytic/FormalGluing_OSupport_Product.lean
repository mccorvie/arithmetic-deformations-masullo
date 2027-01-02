module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeResult
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Product_Imports

/-!
# Sections over products of valuation rings

Paper: Complete Theorem I.3.5.3.2, p. 103. A functor on algebras which takes binary products
to products and commutes with directed colimits has the gluing and ultrafilter properties
used to detect comparisons on absolutely integrally closed valuation rings.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ValuativeDetection ValuativeBoolean
universe v u

/-- A functor on algebras under `B` takes a ring which is the product of two others to the
product of the values. -/
@[expose] public def SplitsPairs {B : CommRingCat.{u}} (F : Under B ⥤ AddCommGrpCat.{v}) : Prop :=
  ∀ {T T₁ T₂ : Under B} (a₁ : T ⟶ T₁) (a₂ : T ⟶ T₂),
    Function.Bijective (fun x : T.right ↦ (a₁.right.hom x, a₂.right.hom x)) →
      Function.Bijective (fun x : F.obj T ↦ ((F.map a₁).hom x, (F.map a₂).hom x))

/-- A functor on algebras under `B` commutes with directed colimits, in terms of elements. -/
@[expose] public def DirectedContinuous {B : CommRingCat.{u}} (F : Under B ⥤ AddCommGrpCat.{v}) :
    Prop :=
  ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] {G : I ⥤ Under B}
    (c : Cocone G), Nonempty (IsColimit ((Under.forget B).mapCocone c)) →
      (∀ y : F.obj c.pt, ∃ i, ∃ x : F.obj (G.obj i), (F.map (c.ι.app i)).hom x = y) ∧
      ∀ i (x y : F.obj (G.obj i)), (F.map (c.ι.app i)).hom x = (F.map (c.ι.app i)).hom y →
        ∃ j, ∃ h : i ⟶ j, (F.map (G.map h)).hom x = (F.map (G.map h)).hom y

section Local
variable {B : CommRingCat.{u}} {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]
    (b : B ⟶ CommRingCat.of (∀ i, A i))

private abbrev sub (s : Set ι) : Under B := Under.mk (b ≫ proj A s)

private def res {s t : Set ι} (h : s ⊆ t) : sub A b t ⟶ sub A b s :=
  Under.homMk (CommRingCat.ofHom (RingHom.pi fun i : s ↦
    Pi.evalRingHom (fun j : t ↦ A j.val) ⟨i.val, h i.property⟩)) rfl

private theorem res_comp {s t : Set ι} (h : s ⊆ t) :
    over A b (proj A t) ≫ res A b h = over A b (proj A s) := rfl

private theorem res_apply (F : Under B ⥤ AddCommGrpCat.{v}) {s t : Set ι} (h : s ⊆ t)
    (x : F.obj (Under.mk b)) :
    (F.map (res A b h)).hom ((F.map (over A b (proj A t))).hom x) =
      (F.map (over A b (proj A s))).hom x :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((F.map_comp _ _).symm.trans (congrArg F.map (res_comp A b h)))) x

variable {A b} {F : Under B ⥤ AddCommGrpCat.{v}}

private theorem comp_apply (F : Under B ⥤ AddCommGrpCat.{v}) {X Y Z : Under B} {f : X ⟶ Y}
    {g : Y ⟶ Z} {k : X ⟶ Z} (e : f ≫ g = k) (x : F.obj X) :
    (F.map g).hom ((F.map f).hom x) = (F.map k).hom x :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((F.map_comp _ _).symm.trans (congrArg F.map e))) x

private theorem empty_eq (hp : SplitsPairs F) (x y : F.obj (sub A b ∅)) : x = y := by
  have hs : Subsingleton (sub A b ∅).right :=
    inferInstanceAs (Subsingleton (∀ i : (∅ : Set ι), A i.val))
  have h := hp (𝟙 (sub A b ∅)) (𝟙 (sub A b ∅))
    ⟨fun _ _ _ ↦ hs.elim _ _, fun z ↦ ⟨z.1, Prod.ext (hs.elim _ _) (hs.elim _ _)⟩⟩
  obtain ⟨z, hz⟩ := h.surjective (x, y)
  exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)

open Classical in
private theorem compl_pair (hp : SplitsPairs F) (s : Set ι) :
    Function.Bijective (fun x : F.obj (Under.mk b) ↦
      ((F.map (over A b (proj A s))).hom x, (F.map (over A b (proj A sᶜ))).hom x)) := by
  refine hp _ _ ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · funext i
    by_cases hi : i ∈ s
    · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
  · refine ⟨fun i ↦ if hi : i ∈ s then z.1 ⟨i, hi⟩ else z.2 ⟨i, hi⟩, Prod.ext ?_ ?_⟩
    · funext i
      exact dite_eq_left i.property
    · funext i
      exact dite_eq_right i.property

open Classical in
private theorem union_pair (hp : SplitsPairs F) {s t : Set ι} (hd : Disjoint s t) :
    Function.Bijective (fun x : F.obj (sub A b (s ∪ t)) ↦
      ((F.map (res A b Set.subset_union_left)).hom x,
        (F.map (res A b Set.subset_union_right)).hom x)) := by
  refine hp _ _ ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · funext i
    rcases i.property with hi | hi
    · exact congrFun (congrArg Prod.fst h) ⟨i.val, hi⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i.val, hi⟩
  · refine ⟨fun i ↦ if hi : i.val ∈ s then z.1 ⟨i.val, hi⟩ else
      z.2 ⟨i.val, i.property.resolve_left hi⟩, Prod.ext ?_ ?_⟩
    · funext i
      exact dite_eq_left i.property
    · funext i
      exact dite_eq_right fun hi ↦ Set.disjoint_left.mp hd hi i.property

end Local

section Ultra
variable {B : CommRingCat.{u}} {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]
    (b : B ⟶ CommRingCat.of (∀ i, A i)) (U : Ultrafilter ι)

private abbrev Members : Type u := {s : Set ι // s ∈ U}ᵒᵈ

private local instance members_nonempty : Nonempty (Members U) :=
  ⟨OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩⟩

private local instance members_directed : IsDirected (Members U) (· ≤ ·) where
  directed s t := ⟨OrderDual.toDual ⟨s.ofDual.val ∩ t.ofDual.val,
    Filter.inter_mem s.ofDual.property t.ofDual.property⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩

private def system : Members U ⥤ Under B where
  obj s := sub A b s.ofDual.val
  map h := res A b (leOfHom h)
  map_id _ := rfl
  map_comp _ _ := rfl

open Classical in
private def zext (s : Set ι) (x : ∀ i : s, A i.val) : ∀ i, A i :=
  fun i ↦ if h : i ∈ s then x ⟨i, h⟩ else 0

private theorem zext_mem (s : Set ι) (x : ∀ i : s, A i.val) (i : s) :
    zext A s x i.val = x i := dite_eq_left i.property

private theorem mk_zext {s : Set ι} (hs : s ∈ U) (x : ∀ i : s, A i.val) (y : ∀ i, A i)
    (h : ∀ i : s, y i.val = x i) :
    Ideal.Quotient.mk (ideal A U) (zext A s x) = Ideal.Quotient.mk (ideal A U) y :=
  (mk_eq_iff A U _ _).mpr (Filter.mem_of_superset hs fun i hi ↦
    (zext_mem A s x ⟨i, hi⟩).trans (h ⟨i, hi⟩).symm)

private def germHom {s : Set ι} (hs : s ∈ U) :
    (∀ i : s, A i.val) →+* (∀ i, A i) ⧸ ideal A U where
  toFun x := Ideal.Quotient.mk _ (zext A s x)
  map_one' := mk_zext A U hs _ 1 fun _ ↦ rfl
  map_zero' := mk_zext A U hs _ 0 fun _ ↦ rfl
  map_mul' x y := (mk_zext A U hs _ (zext A s x * zext A s y) fun i ↦
    congrArg₂ (· * ·) (zext_mem A s x i) (zext_mem A s y i)).trans (map_mul _ _ _)
  map_add' x y := (mk_zext A U hs _ (zext A s x + zext A s y) fun i ↦
    congrArg₂ (· + ·) (zext_mem A s x i) (zext_mem A s y i)).trans (map_add _ _ _)

private theorem germHom_proj {s : Set ι} (hs : s ∈ U) :
    proj A s ≫ CommRingCat.ofHom (germHom A U hs) = quotient A U :=
  CommRingCat.hom_ext (RingHom.ext fun x ↦ mk_zext A U hs _ x fun _ ↦ rfl)

private def germs : Cocone (system A b U) where
  pt := Under.mk (b ≫ quotient A U)
  ι := {
    app := fun s ↦ Under.homMk (CommRingCat.ofHom (germHom A U s.ofDual.property))
      ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (germHom_proj A U s.ofDual.property)))
    naturality := fun s t h ↦ by
      refine Under.UnderMorphism.ext (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
      exact mk_zext A U t.ofDual.property _ _ fun i ↦ zext_mem A s.ofDual.val x ⟨i.val, leOfHom h i.property⟩ }

private theorem germs_colimit :
    Nonempty (IsColimit ((Under.forget B).mapCocone (germs A b U))) := by
  refine ⟨isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _ _ (fun y ↦ ?_) (fun s x y h ↦ ?_))⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩, fun i ↦ y i.val,
      (mk_zext A U Filter.univ_mem _ y fun _ ↦ rfl).symm⟩
  · have h' := (mk_eq_iff A U _ _).mp h
    refine ⟨OrderDual.toDual ⟨_, Filter.inter_mem s.ofDual.property h'⟩,
      homOfLE (fun _ hi ↦ hi.1), funext fun i ↦ ?_⟩
    exact (zext_mem A _ x ⟨i.val, i.property.1⟩).symm.trans
      ((show zext A _ x i.val = zext A _ y i.val from i.property.2).trans
        (zext_mem A _ y ⟨i.val, i.property.1⟩))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The gluing and ultrafilter conditions on a
product of rings hold for every functor which splits binary products and commutes with
directed colimits. -/
public theorem local_data (F : Under B ⥤ AddCommGrpCat.{v}) (hp : SplitsPairs F)
    (hc : DirectedContinuous F) : LocalData A b F where
  empty x y := empty_eq hp _ _
  all x y h := (compl_pair hp Set.univ).injective (Prod.ext h (by
    have e := empty_eq (A := A) (b := b) hp ((F.map (over A b (proj A ∅))).hom x)
      ((F.map (over A b (proj A ∅))).hom y)
    rw [← Set.compl_univ] at e
    exact e))
  sep s t hd x y hs ht := (union_pair hp hd).injective (Prod.ext
    ((res_apply A b F _ x).trans (Eq.trans hs (res_apply A b F _ y).symm))
    ((res_apply A b F _ x).trans (Eq.trans ht (res_apply A b F _ y).symm)))
  glue s t hd x y := by
    obtain ⟨z, hz⟩ := (compl_pair (A := A) (b := b) hp s).surjective
      ((F.map (over A b (proj A s))).hom x, (F.map (over A b (proj A sᶜ))).hom y)
    exact ⟨z, congrArg Prod.fst hz, smaller A b F t sᶜ
      (fun i hi hs ↦ Set.disjoint_left.mp hd hs hi) z y (congrArg Prod.snd hz)⟩
  onto U y := by
    obtain ⟨s, x, hx⟩ := (hc (germs A b U) (germs_colimit A b U)).1 y
    obtain ⟨z, hz⟩ := (compl_pair (A := A) (b := b) hp s.ofDual.val).surjective (x, 0)
    refine ⟨z, Eq.trans ?_ hx⟩
    refine Eq.trans ?_ (congrArg (F.map ((germs A b U).ι.app s)).hom (congrArg Prod.fst hz))
    exact (comp_apply F (f := over A b (proj A s.ofDual.val)) (g := (germs A b U).ι.app s)
      (k := over A b (quotient A U))
      (Under.UnderMorphism.ext (germHom_proj A U s.ofDual.property)) z).symm
  germ U x y h := by
    let i : Members U := OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩
    have e (x : F.obj (Under.mk b)) : (F.map ((germs A b U).ι.app i)).hom
        ((F.map (over A b (proj A Set.univ))).hom x) =
          (F.map (over A b (quotient A U))).hom x :=
      comp_apply F (f := over A b (proj A Set.univ)) (g := (germs A b U).ι.app i)
        (k := over A b (quotient A U))
        (Under.UnderMorphism.ext (germHom_proj A U Filter.univ_mem)) x
    obtain ⟨j, k, hk⟩ := (hc (germs A b U) (germs_colimit A b U)).2 i
      ((F.map (over A b (proj A Set.univ))).hom x) ((F.map (over A b (proj A Set.univ))).hom y)
      ((e x).trans (Eq.trans h (e y).symm))
    exact ⟨j.ofDual.val, j.ofDual.property, (res_apply A b F (leOfHom k) x).symm.trans
      (hk.trans (res_apply A b F (leOfHom k) y))⟩

end Ultra

section Complex
variable {K K₁ K₂ : CochainComplex AddCommGrpCat.{v} ℕ} (f₁ : K ⟶ K₁) (f₂ : K ⟶ K₂)

/-- A complex which is degreewise the product of two others has the product of their
cohomology groups as cohomology. -/
public theorem homology_pair
    (h : ∀ n, Function.Bijective (fun x : K.X n ↦ ((f₁.f n).hom x, (f₂.f n).hom x))) (n : ℕ) :
    Function.Bijective (fun x : (HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (.up ℕ) n).obj K ↦
      (((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (.up ℕ) n).map f₁).hom x,
        ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (.up ℕ) n).map f₂).hom x)) := by
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℕ) n
  have ap {X Y Z : AddCommGrpCat.{v}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (e : f ≫ g = k)
      (x : X) : g.hom (f.hom x) = k.hom x := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x
  have hi : IsIso (biprod.lift f₁ f₂) := by
    have (i : ℕ) : IsIso ((biprod.lift f₁ f₂).f i) := by
      refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
      · apply (h i).injective
        have e₁ := ap (congrArg (·.f i) (biprod.lift_fst f₁ f₂))
        have e₂ := ap (congrArg (·.f i) (biprod.lift_snd f₁ f₂))
        exact Prod.ext ((e₁ x).symm.trans ((congrArg _ hxy).trans (e₁ y)))
          ((e₂ x).symm.trans ((congrArg _ hxy).trans (e₂ y)))
      · obtain ⟨x, hx⟩ := (h i).surjective
          (((biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i).hom z, ((biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i).hom z)
        refine ⟨x, ?_⟩
        have t (w : (K₁ ⊞ K₂).X i) :
            ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i).hom (((biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i).hom w) +
              ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i).hom
                (((biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i).hom w) = w :=
          DFunLike.congr_fun (congrArg (fun q ↦ (q.f i).hom)
            (biprod.total (X := K₁) (Y := K₂))) w
        have e₁ := ap (congrArg (·.f i) (biprod.lift_fst f₁ f₂)) x
        have e₂ := ap (congrArg (·.f i) (biprod.lift_snd f₁ f₂)) x
        refine (t _).symm.trans (Eq.trans (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (t z))
        · exact e₁.trans (congrArg Prod.fst hx)
        · exact e₂.trans (congrArg Prod.snd hx)
    exact HomologicalComplex.Hom.isIso_of_components _
  let g₁ : K₁ ⟶ K := biprod.inl ≫ inv (biprod.lift f₁ f₂)
  let g₂ : K₂ ⟶ K := biprod.inr ≫ inv (biprod.lift f₁ f₂)
  have inv₁ : inv (biprod.lift f₁ f₂) ≫ f₁ = biprod.fst :=
    (IsIso.inv_comp_eq _).mpr (biprod.lift_fst _ _).symm
  have inv₂ : inv (biprod.lift f₁ f₂) ≫ f₂ = biprod.snd :=
    (IsIso.inv_comp_eq _).mpr (biprod.lift_snd _ _).symm
  have h₁₁ : g₁ ≫ f₁ = 𝟙 _ := by simp only [g₁, Category.assoc, inv₁, biprod.inl_fst]
  have h₁₂ : g₁ ≫ f₂ = 0 := by simp only [g₁, Category.assoc, inv₂, biprod.inl_snd]
  have h₂₁ : g₂ ≫ f₁ = 0 := by simp only [g₂, Category.assoc, inv₁, biprod.inr_fst]
  have h₂₂ : g₂ ≫ f₂ = 𝟙 _ := by simp only [g₂, Category.assoc, inv₂, biprod.inr_snd]
  have ht : f₁ ≫ g₁ + f₂ ≫ g₂ = 𝟙 _ := by
    simp only [g₁, g₂, ← Category.assoc]
    rw [← Preadditive.add_comp, ← biprod.lift_eq, IsIso.hom_inv_id]
  have H' {X Y Z : CochainComplex AddCommGrpCat.{v} ℕ} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
      (e : f ≫ g = k) (x : H.obj X) : (H.map g).hom ((H.map f).hom x) = (H.map k).hom x :=
    ap ((H.map_comp f g).symm.trans (congrArg H.map e)) x
  have hz {X Y : CochainComplex AddCommGrpCat.{v} ℕ} (x : H.obj X) :
      (H.map (0 : X ⟶ Y)).hom x = 0 := by rw [H.map_zero]; rfl
  have ho {X : CochainComplex AddCommGrpCat.{v} ℕ} (x : H.obj X) :
      (H.map (𝟙 X)).hom x = x := by rw [H.map_id]; rfl
  have tot (x : H.obj K) : (H.map g₁).hom ((H.map f₁).hom x) +
      (H.map g₂).hom ((H.map f₂).hom x) = x := by
    rw [H' rfl, H' rfl]
    refine Eq.trans ?_ (ho x)
    rw [← ht, H.map_add]
    rfl
  constructor
  · intro x y hxy
    refine (tot x).symm.trans (Eq.trans (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (tot y))
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  · intro z
    refine ⟨(H.map g₁).hom z.1 + (H.map g₂).hom z.2, Prod.ext ?_ ?_⟩
    · refine (map_add _ _ _).trans ?_
      rw [H' h₁₁, H' h₂₁, hz, ho, add_zero]
    · refine (map_add _ _ _).trans ?_
      rw [H' h₁₂, H' h₂₂, hz, ho, zero_add]

end Complex

end Masullo.Complete.BettiLattices.FormalGluing.Support
