module

public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Union

/-! # Base change and passage to the limit

Compatibility is checked on the generators at every simplex and order
at once. This gives a square of functors on the full systems.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.ListDescent
open CategoryTheory Opposite Limits Masullo.ADII.Site Masullo.ADII.Site.Lifting
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation "Δ" => SimplexCategory
local notation "J" => ℕ+ᵒᵖ

section
variable {K : Type} [SmallCategory K] {A B D E : Kᵒᵖ ⥤ CommRingCat.{0}}
  {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ E} {k : E ⟶ D}

/-- Compare two composites by their values on the common source. -/
def exchange (P : Extension f) (Q : Extension g) (R : Extension h) (S : Extension k)
    (w : f ≫ g = h ≫ k) : P.push ⋙ Q.push ≅ R.push ⋙ S.push :=
  compareFunctor (F := 𝟭 _) (f := h ≫ k)
    (fun X => (Move.unit P X).comp (Move.unit Q _) w)
    (fun X => (Move.unit R X).comp (Move.unit S _) rfl)
    (fun l i x => (Q.on_maps (P.push.map l) i _).trans
      (congrArg ((Move.unit Q _).app i) (P.on_maps l i x)))
    (fun l i x => (S.on_maps (R.push.map l) i _).trans
      (congrArg ((Move.unit S _).app i) (R.on_maps l i x)))

private def trivialMove (X : Cart A) : Move (𝟙 A) X X where
  app _ x := x
  base i := ⟨(ModuleCat.extendScalarsId (A.obj i)).app _,
    ModuleCat.extendScalarsId_hom_app_one_tmul _⟩
  nat _ _ := rfl

private def roundtrip {r : B ⟶ A} (P : Extension f) (Q : Extension r) (w : f ≫ r = 𝟙 _) :
    P.push ⋙ Q.push ≅ 𝟭 _ :=
  compareFunctor (F := 𝟭 _) (f := 𝟙 A)
    (fun X => (Move.unit P X).comp (Move.unit Q _) w) trivialMove
    (fun l i x => (Q.on_maps (P.push.map l) i _).trans
      (congrArg ((Move.unit Q _).app i) (P.on_maps l i x))) (fun _ _ _ => rfl)

/-- A change of the representative of a chart is effective. -/
theorem iso_effective (e : A ≅ B) : Effective e.hom := by
  intro P
  let Q := (exists_extension e.inv).some
  exact (CategoryTheory.Equivalence.mk P.push Q.push (roundtrip P Q e.hom_inv_id).symm
    (roundtrip Q P e.inv_hom_id)).isEquivalence_functor

theorem transfer (e : A ≅ E) (d : B ≅ D) (w : f ≫ d.hom = e.hom ≫ k)
    (hk : Effective k) : Effective f := by
  intro P
  let Q := (exists_extension d.hom).some
  let R := (exists_extension e.hom).some
  let S := (exists_extension k).some
  have := iso_effective d Q
  have := iso_effective e R
  have := hk S
  have := Functor.isEquivalence_of_iso (exchange P Q R S w).symm
  exact Functor.isEquivalence_of_comp_right P.push Q.push

/-- Evaluation and extension to a second row agree naturally. -/
def rowChange {I : Type} [SmallCategory I] (F : I × K ⥤ CommRingCat.{0})
    {i j : I} (a : i ⟶ j) (P : Extension ((rows F).map a)) :
    atRow F i ⋙ P.push ≅ atRow F j :=
  compareFunctor (F := atRow F i) (f := (rows F).map a)
    (fun _ => Move.unit P _) (fun X => step X a)
    (fun l => P.on_maps ((atRow F i).map l)) (fun l => step_nat l a)

end

section Tower
variable (B : J ⥤ Δ ⥤ CommRingCat.{0})

/-- Descent to the tower using simultaneous projection of all generators. -/
@[expose] def reduceTo (hs : SurjSteps B) (hn : NilKernels B) :
    Strat (limit B) ≌ Cart (systemRings B) :=
  let P := (exists_extension (piMap B)).some
  letI := reduction_equivalence P hs hn
  (nerveEquiv _).trans (diagonal B ⋙ P.push).asEquivalence

variable {B} {B' : J ⥤ Δ ⥤ CommRingCat.{0}} (u : limit B ⟶ limit B')
  {v : systemRings B ⟶ systemRings B'}

private def commute (P : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u))
    (Q : Extension v) (R : Extension (piMap B)) (S : Extension (piMap B'))
    (w : Functor.whiskerLeft (proj Δ).op (Functor.whiskerLeft (opOpEquivalence Δ).functor u)
      ≫ piMap B' = piMap B ≫ v) :
    P.push ⋙ diagonal B' ⋙ S.push ≅ (diagonal B ⋙ R.push) ⋙ Q.push :=
  compareFunctor (F := diagonal B) (f := piMap B ≫ v)
    (fun X => ((Move.unit P X).pull (proj Δ)).comp (Move.unit S _) w)
    (fun _ => (Move.unit R _).comp (Move.unit Q _) rfl)
    (fun l i x => (S.on_maps ((diagonal B').map (P.push.map l)) i _).trans
      (congrArg ((Move.unit S _).app i) (P.on_maps l ((proj Δ).op.obj i) x)))
    (fun l i x => (Q.on_maps (R.push.map ((diagonal B).map l)) i _).trans
      (congrArg ((Move.unit Q _).app i) (R.on_maps ((diagonal B).map l) i x)))

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Naturality of simultaneous
reduction for a map commuting with the projections to every precision. -/
def towerChange (hs : SurjSteps B) (hn : NilKernels B)
    (hs' : SurjSteps B') (hn' : NilKernels B') (Q : Extension v)
    (w : ∀ (a : Δ) (n : J), u.app a ≫ (limit.π B' n).app a =
      (limit.π B n).app a ≫ v.app (op (op (a,n)))) :
    bc u ⋙ (reduceTo B' hs' hn').functor ≅ (reduceTo B hs hn).functor ⋙ Q.push := by
  let P := (exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)).some
  let S := (exists_extension (piMap B')).some
  let R := (exists_extension (piMap B)).some
  exact Functor.isoWhiskerRight (nerve_bc P) (diagonal B' ⋙ S.push) ≪≫
    Functor.isoWhiskerLeft (nerveEquiv _).functor
      (commute u P Q R S (NatTrans.ext (funext fun i => w i.unop.unop.1 i.unop.unop.2)))

end Tower
end Masullo.Complete.Crystals.ListDescent
