module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Products
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Descent
import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Mark

/-!
# The ordinary algebra on the support poset

Keep the actual product projections and identify their targets by
restriction to the section rings of the corresponding affine opens.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

open Principal.Tuple Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open CechLimit Labelled DerivedCategory
open scoped CategoryTheory.Prod

variable (X : Atlas)
local notation "s" => Functor.obj (Functor.const (Discrete Unit)) X
local notation "j" => (Discrete.mk () : Discrete Unit)
local notation "A₀" => Atlas.base X
local notation "U" => Atlas.affineCover X
local notation "δ" => SimplexCategory
local notation "P" => TupleSupport.labels (Cover.ι (Atlas.cover X))
local notation "v" => supports s j
local notation "r" => rings (Functor.obj smoothSpec (op A₀)) U
local notation "Y" => Factor.rings ⋙ ordinary c
local notation "T" => (ordinary c ⋙ Ev)
local notation "X₀" => CategoryTheory.Prod.sectR X SimplexCategory
local notation "A" => (X₀ ⋙ terms (Y) ⋙ Ev)
local notation "V" => (v ⋙ r ⋙ T)
local notation "Cn" => Functor.obj (Functor.const δ) (Functor.obj T A₀)

@[expose] def atSupport (n : δ) (x : (P).obj (op n)) :
    (A).obj n ⟶ (V).obj (node P n x) :=
  (Ev).map (Tuple.project (Y) (X,n) x) ≫ (T).map (sectionIso s j (n := n) x).inv

theorem atSupport_comm {n m : δ} (f : n ⟶ m) (y : (P).obj (op m)) :
    (A).map f ≫ atSupport c X m y =
    atSupport c X n ((P).map f.op y) ≫ (V).map (Labelled.edge P f rfl) := by
  have h := Rows.pass_square (Ev) (transition_project (Y) (𝟙 X ×ₘ f) y)
  have k := Rows.pass_square (T) (sectionIso_square s j f y)
  erw [atSupport, atSupport, ← Category.assoc, h, Category.assoc, k, ← Category.assoc]

section

@[expose] def replaceFan {C : Type*} [Category* C] {I : Type} {Z₀ : C} {F G : I → C}
    (p₀ : ∀ i, Z₀ ⟶ F i) (q : IsLimit (Fan.mk Z₀ p₀)) (e : ∀ i, F i ≅ G i) :
    IsLimit (Fan.mk Z₀ (fun i => p₀ i ≫ (e i).hom)) := by
  refine Fan.IsLimit.mk _ (fun t => q.lift (Fan.mk t.pt (fun i => t.proj i ≫ (e i).inv))) ?_ ?_
  · intro t i
    erw [← Category.assoc]
    have h : q.lift (Fan.mk t.pt (fun i => t.proj i ≫ (e i).inv)) ≫ p₀ i =
        t.proj i ≫ (e i).inv := q.fac _ ⟨i⟩
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro t m hm
    apply q.hom_ext
    rintro ⟨i⟩
    rw [q.fac]
    exact (Iso.eq_comp_inv _).mpr ((Category.assoc _ _ _).trans (hm i))

end

@[expose] def ordinaryPresentation : Labelled.Presentation P (V) (A) where
  π := atSupport c X
  limit n := replaceFan (fun x => (Ev).map (Tuple.project (Y) (X,n) x))
    (ChainAlgebra.productLevelIsLimit (factor (Y) (X,n)) (FintypeCat.of (Fin 1)))
    (fun x => (T).mapIso (sectionIso s j (n := n) x).symm)
  comm f y := atSupport_comm c X f y

@[expose] def repeated :
    Cn ≅ (X₀ ⋙ (CategoryTheory.Prod.fst Atlas δ ⋙ Atlas.underlying) ⋙ T) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n m f
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (T).map (Atlas.underlying.map (𝟙 X))
    rw [Atlas.underlying.map_id, (T).map_id])

@[expose] def onOpens : Cn ⟶ A :=
  (repeated c X).hom ≫ Functor.whiskerLeft (X₀)
    (Functor.whiskerRight (ordinaryAugmentation c) (Ev))

theorem onOpens_project (n : δ) (x : (P).obj (op n)) :
    (onOpens c X).app n ≫ (ordinaryPresentation c X).π n x =
      (T).map (periodRestriction A₀ U ((v).obj (node P n x))) := by
  have h : (onOpens c X).app n = (Ev).map (augmentAt (ordinary c) (X,n)) :=
    Category.id_comp _
  change _ ≫ atSupport c X n x = _
  erw [h, atSupport, ← Category.assoc _ ((Ev).map (Tuple.project (Y) (X,n) x))]
  exact ((T).map_comp (openPiece (D := (X,n)) x).base (sectionIso s j (n := n) x).inv).symm.trans (congrArg (T).map (piece_base s j (n := n) x))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
