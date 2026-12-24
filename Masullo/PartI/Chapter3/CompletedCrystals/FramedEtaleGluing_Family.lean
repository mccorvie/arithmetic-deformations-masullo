module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Products
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Affine

/-! # Čech descent for a finite family of diagrams -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII.Site Lifting ListDescent Products
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
variable {K I : Type} [SmallCategory K]

/-- Objectwise Čech squares indexed by the members of the cover. -/
structure Family (A : (Kᵒᵖ ⥤ CommRingCat.{0})) (B : I → (Kᵒᵖ ⥤ CommRingCat.{0})) (D : I → I → (Kᵒᵖ ⥤ CommRingCat.{0})) (T : I → I → I → (Kᵒᵖ ⥤ CommRingCat.{0})) where
  p (i) : A ⟶ B i
  a (i j) : B i ⟶ D i j
  b (i j) : B j ⟶ D i j
  k (i j l) : D i j ⟶ T i j l
  r (i j l) : D i l ⟶ T i j l
  m (i j l) : D j l ⟶ T i j l
  flat (s) : ((tuple p).app s).hom.FaithfullyFlat
  double (s i j) : IsPushout ((p i).app s) ((p j).app s) ((a i j).app s) ((b i j).app s)
  triple (s i j l) : IsPushout ((p i).app s) ((p j).app s ≫ (a j l).app s)
    ((a i j).app s ≫ (k i j l).app s) ((m i j l).app s)
  zero (i j l) : a i l ≫ r i j l = a i j ≫ k i j l
  one (i j l) : b i j ≫ k i j l = a j l ≫ m i j l
  two (i j l) : b i l ≫ r i j l = b j l ≫ m i j l

namespace Family
variable {A : (Kᵒᵖ ⥤ CommRingCat.{0})} {B : I → (Kᵒᵖ ⥤ CommRingCat.{0})} {D : I → I → (Kᵒᵖ ⥤ CommRingCat.{0})} {T : I → I → I → (Kᵒᵖ ⥤ CommRingCat.{0})}
  (c : Family A B D T)

local notation "P" => diagram B
local notation "Q" => diagram (fun i => diagram (D i))
local notation "U" => diagram (fun i => diagram (fun j => diagram (T i j)))

@[expose] def edge (D : I → I → (Kᵒᵖ ⥤ CommRingCat.{0})) (i j : I) :
    diagram (fun i => diagram (D i)) ⟶ D i j :=
  project _ i ≫ project _ j

@[expose] def first : (P) ⟶ (Q) :=
  tuple fun i => tuple fun j => project B i ≫ c.a i j

@[expose] def second : (P) ⟶ (Q) :=
  tuple fun i => tuple fun j => project B j ≫ c.b i j

@[expose] def front : (Q) ⟶ (U) :=
  tuple fun i => tuple fun j => tuple fun l => edge D i j ≫ c.k i j l

@[expose] def outer : (Q) ⟶ (U) :=
  tuple fun i => tuple fun j => tuple fun l => edge D i l ≫ c.r i j l

@[expose] def back : (Q) ⟶ (U) :=
  tuple fun i => tuple fun j => tuple fun l => edge D j l ≫ c.m i j l

variable [Finite I]

/-- The products of the actual overlaps represent the binary and ternary
tensor products for the disjoint union. -/
@[expose] def nerve : Cech A (P) (Q) (U) where
  p := tuple c.p
  i := c.first
  j := c.second
  k := c.front
  l := c.outer
  m := c.back
  flat := c.flat
  double s := (pushout_pi fun i => (pushout_pi fun j => c.double s i j).flip).flip
  triple s := (pushout_pi fun i =>
    (pushout_pi fun j => pushout_pi fun l => c.triple s i j l).flip).flip
  zero := Products.ext fun i => Products.ext fun j => Products.ext fun l =>
    congrArg (project B i ≫ ·) (c.zero i j l)
  one := Products.ext fun i => Products.ext fun j => Products.ext fun l =>
    congrArg (project B j ≫ ·) (c.one i j l)
  two := Products.ext fun i => Products.ext fun j => Products.ext fun l =>
    congrArg (project B l ≫ ·) (c.two i j l)

variable {Y : (i : I) → Cart (B i)} {W : (i j : I) → Cart (D i j)}
  (a : (i j : I) → Move (c.a i j) (Y i) (W i j)) (b : (i j : I) → Move (c.b i j) (Y j) (W i j))

/-- At vertices 1 and 2 use the canonical identifications with edge 12.
The triple equation is agreement on vertex 0. -/
@[expose] def Triple : Prop :=
  ∀ i j l,
    let z := Move.unit (exists_extension (c.m i j l)).some (W j l)
    let u := ((b i j).factor ((a j l).comp z rfl) (c.one i j l)).choose
    let v := ((b i l).factor ((b j l).comp z rfl) (c.two i j l)).choose
    ∀ s x, u.app s ((a i j).app s x) = v.app s ((a i l).app s x)

@[expose] def edgeProjection (W : ∀ i j, Cart (D i j)) (i j) :
    Move (edge D i j) (bundle fun i => bundle (W i)) (W i j) :=
  (projection _ i).comp (projection _ j) rfl

/-- Assemble the component identifications, retaining the triple equation. -/
@[expose] def datum (h : c.Triple a b) : c.nerve.Data := by
  let z (i j l : I) := Move.unit (exists_extension (c.m i j l)).some (W j l)
  let u (i j l : I) := (b i j).factor ((a j l).comp (z i j l) rfl) (c.one i j l)
  let v (i j l : I) := (b i l).factor ((b j l).comp (z i j l) rfl) (c.two i j l)
  let Z (i j l : I) := (exists_extension (c.m i j l)).some.push.obj (W j l)
  refine ⟨bundle Y,bundle (fun i => bundle (W i)),
    assemble _ (fun i => assemble _ fun j => (projection Y i).comp (a i j) rfl),
    assemble _ (fun i => assemble _ fun j => (projection Y j).comp (b i j) rfl),?_⟩
  refine ⟨bundle (fun i => bundle fun j => bundle (Z i j)),
    assemble _ (fun i => assemble _ fun j => assemble _ fun l =>
      (edgeProjection W i j).comp (u i j l).choose rfl),
    assemble _ (fun i => assemble _ fun j => assemble _ fun l =>
      (edgeProjection W i l).comp (v i j l).choose rfl),
    assemble _ (fun i => assemble _ fun j => assemble _ fun l =>
      (edgeProjection W j l).comp (z i j l) rfl),?_,?_,?_⟩
  · exact fun s x => funext fun i => funext fun j => funext fun l => h i j l s (x i)
  · exact fun s x => funext fun i => funext fun j => funext fun l =>
      (u i j l).choose_spec s (x j)
  · exact fun s x => funext fun i => funext fun j => funext fun l =>
      (v i j l).choose_spec s (x l)

/-- The two copies of each generator from the base have the same image.
This forces the ordinary triple equation by scalar extension. -/
theorem triple_of_match {M : Cart A} (d : ∀ i, Move (c.p i) M (Y i))
    (w : ∀ i j s x, (a i j).app s ((d i).app s x) = (b i j).app s ((d j).app s x)) :
    c.Triple a b := by
  intro i j l
  let z := Move.unit (exists_extension (c.m i j l)).some (W j l)
  let u := (b i j).factor ((a j l).comp z rfl) (c.one i j l)
  let v := (b i l).factor ((b j l).comp z rfl) (c.two i j l)
  intro _ _ _ s
  apply ((d i).base s).unique (((a i j).comp u.choose rfl).base s)
    (((a i l).comp v.choose (c.zero i j l)).base s)
  intro x
  exact (congrArg (u.choose.app s) (w i j s x)).trans ((u.choose_spec s _).trans
    ((congrArg (z.app s) (w j l s x)).trans ((v.choose_spec s _).symm.trans
      (congrArg (v.choose.app s) (w i l s x).symm))))

/-- A matching family of scalar extensions presents the comparison object. -/
theorem comparisonDatum (E : Extension c.nerve.p) {M : Cart A}
    (d : ∀ i, Move (c.p i) M (Y i))
    (w : ∀ i j s x, (a i j).app s ((d i).app s x) = (b i j).app s ((d j).app s x)) :
    Nonempty ((c.nerve.comparison E).obj M ≅
      c.datum a b (c.triple_of_match a b d w)) :=
  c.nerve.comparisonIso E _ (assemble Y d) fun s x =>
    funext fun i => funext fun j => w i j s x

end Family
end Masullo.Complete.Crystals.FramedEtale
