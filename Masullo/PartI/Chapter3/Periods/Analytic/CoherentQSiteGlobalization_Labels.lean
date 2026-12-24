module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Diagrams

/-!
# Simultaneous labelled presentations on a finite poset

For each arrow into a chart we keep a separate copy of the original
labels at its source. Composition acts on the chart of origin. Distinct
labels can have the same value in the ring. To handle smooth rings which
need not admit global regular presentations, the original diagram is
exhibited as a strict retract of a diagram of presented rings.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Complete.BettiLattices FiniteAffines

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

namespace PeriodLabels

section Retracts
variable {I : Type} [PartialOrder I] {C : Type*} [Category* C] (D : I ⥤ C)
  (X : I → C) (e : ∀ i, Retract (D.obj i) (X i))

open Classical in
private def liftMap {i j : I} (f : i ⟶ j) : X i ⟶ X j :=
  if h : i = j then eqToHom (congrArg X h) else (e i).r ≫ D.map f ≫ (e j).i

private theorem liftMap_diagonal {i : I} (f : i ⟶ i) : liftMap D X e f = 𝟙 _ := by
  simp only [liftMap, dite_eq_left rfl, eqToHom_refl]

private theorem liftMap_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    liftMap D X e (f ≫ g) = liftMap D X e f ≫ liftMap D X e g := by
  by_cases h : i = j
  · subst j
    rw [liftMap_diagonal, Category.id_comp, Subsingleton.elim (f ≫ g) g]
  by_cases t : j = k
  · subst k
    rw [liftMap_diagonal D X e g, Category.comp_id, Subsingleton.elim (f ≫ g) f]
  have u : i ≠ k := fun r => h (le_antisymm (leOfHom f) (r.symm ▸ leOfHom g))
  simp only [liftMap, dite_eq_right h, dite_eq_right t, dite_eq_right u, D.map_comp, Category.assoc,
    (e j).retract_assoc]

/-- Extend a diagram to its objectwise retract targets. Antisymmetry
ensures a composite of strict inequalities never becomes an identity. -/
private def lift : I ⥤ C where
  obj := X
  map := liftMap D X e
  map_id _ := liftMap_diagonal D X e _
  map_comp := liftMap_comp D X e

/-- The retractions commute with the new transition maps on the nose. -/
private def retract : Retract D (lift D X e) where
  i :=
    { app i := (e i).i
      naturality i j f := by
        change D.map f ≫ (e j).i = (e i).i ≫ liftMap D X e f
        by_cases h : i = j
        · subst j
          rw [Subsingleton.elim f (𝟙 i), D.map_id, liftMap_diagonal, Category.id_comp,
            Category.comp_id]
        simp only [liftMap, dite_eq_right h, (e i).retract_assoc] }
  r :=
    { app i := (e i).r
      naturality i j f := by
        change liftMap D X e f ≫ (e j).r = (e i).r ≫ D.map f
        by_cases h : i = j
        · subst j
          rw [Subsingleton.elim f (𝟙 i), D.map_id, liftMap_diagonal, Category.id_comp,
            Category.comp_id]
        simp only [liftMap, dite_eq_right h, Category.assoc, (e j).retract, Category.comp_id] }
  retract := NatTrans.ext (funext fun i => (e i).retract)

end Retracts

section Finite

variable {I : Type} [PartialOrder I] [Finite I] (B : I → PeriodBasis)

/-- Origin chart and original label. -/
@[expose] def origins (j : I) := Σ i : Set.Iic j, Fin (B i).l

instance finiteOrigins (j : I) : Finite (origins B j) :=
  inferInstanceAs (Finite (Σ i : Set.Iic j, Fin (B i).l))

private def forward {i j : I} (f : i ⟶ j) : origins B i → origins B j :=
  fun x => ⟨⟨x.1.val, le_trans x.1.property (leOfHom f)⟩, x.2⟩

private def codes (j : I) := (Finite.equivFin (origins B j))

local notation "n(" j ")" => Nat.card (origins B j)
local notation "l(" j ")" => PeriodBasis.l (B j)

private def origin (j : I) : Fin (n(j) + l(j)) → origins B j :=
  Fin.append (codes B j).symm (fun a => ⟨⟨j, le_rfl⟩, a⟩)

private def embed (j : I) (x : origins B j) : Fin (n(j) + l(j)) :=
  Fin.castAdd _ (codes B j x)

private theorem origin_embed (j : I) (x : origins B j) : origin B j (embed B j x) = x := by
  erw [origin, embed, Fin.append_left, Equiv.symm_apply_apply]

open Classical in
private def move {i j : I} (f : i ⟶ j) : Fin (n(i) + l(i)) → Fin (n(j) + l(j)) :=
  if h : i = j then Fin.cast (congrArg (fun x => n(x) + l(x)) h)
  else embed B j ∘ forward B f ∘ origin B i

private theorem move_self {i : I} (f : i ⟶ i) : move B f = id := by
  rw [move, dite_eq_left rfl]
  rfl

private theorem move_origin {i j : I} (f : i ⟶ j) (x : Fin (n(i) + l(i))) :
    origin B j (move B f x) = forward B f (origin B i x) := by
  by_cases h : i = j
  · subst j
    rw [move_self]
    rfl
  rw [move, dite_eq_right h, Function.comp_apply, origin_embed]
  rfl

private theorem move_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    move B (f ≫ g) = move B g ∘ move B f := by
  by_cases h : j = k
  · subst k
    rw [move_self B g, Function.id_comp, Subsingleton.elim (f ≫ g) f]
  have h' : i ≠ k := fun r => h (le_antisymm (leOfHom g) (r ▸ leOfHom f))
  funext x
  have step {a b : I} (u : a ⟶ b) (hu : a ≠ b) :
      move B u = embed B b ∘ forward B u ∘ origin B a := by rw [move, dite_eq_right hu]
  rw [Function.comp_apply, step g h, Function.comp_apply, Function.comp_apply,
    move_origin, step (f ≫ g) h']
  rfl

variable (D : I ⥤ SmoothZ) (e : (i : I) → Retract (D.obj i) (B i).A)
local notation "L" => lift D (fun i => PeriodBasis.A (B i)) e

private def value (j : I) (x : origins B j) : (B j).A.obj :=
  ((L).map (homOfLE x.1.property)).hom.hom
    ((B x.1).φ (Ideal.Quotient.mk _ ((B x.1).V.ε (MvPolynomial.X x.2))))

private theorem value_forward {i j : I} (f : i ⟶ j) (x : origins B i) :
    ((L).map f).hom.hom (value B D e i x) = value B D e j (forward B f x) := by
  have eq := (L).map_comp (homOfLE x.1.property) f
  exact congrArg (fun a : (L).obj x.1.val ⟶ (L).obj j => a.hom.hom
    ((B x.1).φ (Ideal.Quotient.mk _ ((B x.1).V.ε (MvPolynomial.X x.2))))) eq.symm

private theorem enlarged (j : I) :
    ∃ V : ToricPresentation (n(j) + l(j)) (B j).R, Nonempty (Equations V) ∧
      ∀ a, (B j).φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X a))) =
        value B D e j (origin B j a) := by
  let y := fun z => (B j).φ.symm (value B D e j ((codes B j).symm z))
  obtain ⟨V, q, hold, hnew⟩ := period_graph_enlargement (B j).q y
  refine ⟨V, q, ?_⟩
  intro a
  refine Fin.addCases (m := n(j)) (n := l(j)) ?_ ?_ a
  · intro i
    erw [hnew, origin, Fin.append_left]
    exact (B j).φ.apply_symm_apply _
  · intro i
    erw [hold, origin, Fin.append_right]
    have he : (L).map (homOfLE (le_refl j)) = 𝟙 _ := (L).map_id j
    unfold value
    erw [he]
    rfl

end Finite

/-- A diagram of regular lifts presented by a strictly functorial system
of labels. Only variables on the special fibres have to correspond. -/
structure System (I : Type) [PartialOrder I] where
  B : I → PeriodBasis
  map : ∀ {i j : I}, (i ⟶ j) → ((B i).A ⟶ (B j).A)
  map_id : ∀ i, map (𝟙 i) = 𝟙 _
  map_comp : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), map (f ≫ g) = map f ≫ map g
  label : ∀ {i j : I}, (i ⟶ j) → Fin (B i).l → Fin (B j).l
  label_id : ∀ i, label (𝟙 i) = id
  label_comp : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), label (f ≫ g) = label g ∘ label f
  value : ∀ {i j : I} (f : i ⟶ j) a,
    (map f).hom.hom ((B i).φ (Ideal.Quotient.mk _ ((B i).V.ε (MvPolynomial.X a)))) =
      (B j).φ (Ideal.Quotient.mk _ ((B j).V.ε (MvPolynomial.X (label f a))))

variable {I : Type} [PartialOrder I]

/-- Underlying smooth ring diagram. -/
@[expose] def System.rings (P : System I) : I ⥤ SmoothZ where
  obj i := (P.B i).A
  map := P.map
  map_id := P.map_id
  map_comp := P.map_comp

section Existence
variable [Finite I] (D : I ⥤ SmoothZ)

private theorem withRetracts (B : I → PeriodBasis) (e : ∀ i, Retract (D.obj i) (B i).A) :
    ∃ P : System I, P.rings = lift D (fun i => (B i).A) e := by
  choose V q hV using enlarged B D e
  let A := lift D (fun i => (B i).A) e
  let B' (i : I) : PeriodBasis := ⟨(B i).A, (B i).R, _, V i, (q i).some, (B i).φ⟩
  refine ⟨⟨B', @A.map, A.map_id, @A.map_comp, @move _ _ _ B, fun i => move_self B (𝟙 i),
    @move_comp _ _ _ B, ?_⟩, rfl⟩
  intro i j f a
  erw [hV, hV, move_origin]
  exact value_forward B D e f _

/-- Paper: Complete I.3.5.3.1, p. 102. All the lifts may be chosen at once.
For nonstandard smooth inputs the retraction is a retraction of entire
diagrams, before applying any cohomology functor. -/
theorem exists_retract : ∃ P : System I, Nonempty (Retract D P.rings) := by
  choose B r using fun i => periodBasis_retract (D.obj i)
  let e (i : I) := (r i).some
  obtain ⟨P, hP⟩ := withRetracts D B e
  exact ⟨P, hP.symm ▸ ⟨retract D _ e⟩⟩

/-- On a diagram already admitting regular lifts the simultaneous
presentation has exactly the given underlying diagram up to isomorphism. -/
theorem exists_iso (hD : ∀ i, ∃ B : PeriodBasis, B.A = D.obj i) :
    ∃ P : System I, Nonempty (D ≅ P.rings) := by
  choose B h using hD
  let u (i : I) : D.obj i ≅ (B i).A := eqToIso (h i).symm
  let e (i : I) : Retract (D.obj i) (B i).A :=
    ⟨(u i).hom, (u i).inv, (u i).hom_inv_id⟩
  obtain ⟨P, hP⟩ := withRetracts D B e
  refine ⟨P, ?_⟩
  rw [hP]
  let r := retract D _ e
  exact ⟨⟨r.i, r.r, r.retract, NatTrans.ext (funext fun i => (u i).inv_hom_id)⟩⟩

end Existence

/-- Simultaneous labelled presentations for every finite affine cover. -/
theorem cover (Y : Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj) :
    ∃ P : System U.intersections, Nonempty (Retract (rings Y U) P.rings) :=
  exists_retract (rings Y U)

end PeriodLabels
end Masullo.Foundations.PrismaticSite
