module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Nerve
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Retract
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Zero
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Derived
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Projection onto degree zero in the derived limit

The retractions on doubled simplices pass to the limit over precision.
After restriction to a small model of the chart category, the two faces
then give the vanishing criterion for all positive rows.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDNerve
open CategoryTheory CategoryTheory.Limits Opposite Crystalline AlgebraicGeometry OrderDual
open FactorialTower TransportTests AffineEvaluation ADIV.ChartDescent ADIV.FibreConnection
open ADIV.AllOrders ADIV.CompletionBridge
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice)
local notation "S₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "Grid" => (Pairs) × ℕᵒᵈ
attribute [local instance] ft

variable (F : (IsFacCrystal f N k).FullSubcategory)

open ADIV.Interpolation.HodgeTateSpectral

@[expose] public def ordinary : (Pairs) ⥤ ModuleCat.{u} S₀ :=
  Functor.curry.obj (PDCoefficients.diagram f N k F) ⋙ lim

@[expose] public def invRow (p : ℕ) : (Pairs) ⥤ ModuleCat.{u} S₀ :=
  Functor.curry.obj (row f N k F p) ⋙ lim

private def rows (p : ℕ) :
    limits f N k F ⋙ HomologicalComplex.eval _ _ p ≅ invRow f N k F p :=
  Functor.isoWhiskerLeft (Functor.curry.obj (diagram f N k F))
    (preservesLimitNatIso (J := ℕᵒᵈ) (HomologicalComplex.eval _ _ p))

private def origin : ordinary f N k F ≅ limits f N k F ⋙ HomologicalComplex.eval _ _ 0 :=
  Functor.isoWhiskerRight (Functor.curry.mapIso (degreeZero f N k F)) lim ≪≫ (rows f N k F 0).symm

variable (p : ℕ)
local notation "P" => row f N k F p
local notation "L" => Functor.curry.obj (P)

private def drop (c : Pairs) :
    (invRow f N k F p).obj ((dbl f).obj c) ⟶ (invRow f N k F p).obj c :=
  limit.lift ((L).obj c)
    { pt := limit ((L).obj ((dbl f).obj c))
      π := { app := fun n => limit.π ((L).obj ((dbl f).obj c)) (up.obj n) ≫
                 retract f N k F (c,n) p
             naturality := by
               intro n m g
               erw [Functor.const_obj_map, Category.id_comp, Category.assoc]
               refine Eq.trans ?_ (congrArg (limit.π _ (up.obj n) ≫ ·)
                 (retract_nat f N k F (Prod.mkHom (𝟙 c) g) p).symm)
               have e : (double f).map (Prod.mkHom (𝟙 c) g) =
                   Prod.mkHom (𝟙 ((dbl f).obj c)) (up.map g) :=
                 Prod.ext ((dbl f).map_id c) rfl
               rw [e]
               exact (limit.w_assoc ((L).obj ((dbl f).obj c)) (up.map g)
                 (retract f N k F (c,m) p)).symm } }

@[reassoc] private theorem drop_π (c : Pairs) (n) :
    drop f N k F p c ≫ limit.π ((L).obj c) n =
      limit.π ((L).obj ((dbl f).obj c)) (up.obj n) ≫ retract f N k F (c,n) p :=
  by unfold drop; exact limit.lift_π _ _

private theorem drop_map {c d : Pairs} (g : c ⟶ (dbl f).obj d) (n : ℕᵒᵈ) :
    ((invRow f N k F p).map g ≫ drop f N k F p d) ≫ limit.π ((L).obj d) n =
    limit.π ((L).obj c) (up.obj n) ≫ (P).map (Prod.mkHom g (𝟙 (up.obj n))) ≫ retract f N k F (d,n) p := by
  let a := lim.map ((L).map g)
  exact (Category.assoc a (drop f N k F p d) (limit.π ((L).obj d) n)).trans
    ((congrArg (a ≫ ·) (drop_π f N k F p d n)).trans
     (limit.map_π_assoc ((L).map g) (up.obj n) _))

private def projectRows : dbl f ⋙ invRow f N k F p ⟶ invRow f N k F p where
  app c := drop f N k F p c
  naturality c d g := by
    apply limit.hom_ext
    intro n
    refine (drop_map f N k F p ((dbl f).map g) n).trans ?_
    have e : (double f).map (Prod.mkHom g (𝟙 n)) =
        Prod.mkHom ((dbl f).map g) (𝟙 (up.obj n)) := Prod.ext rfl (up.map_id _)
    have h := retract_nat f N k F (Prod.mkHom g (𝟙 n)) p
    rw [e] at h
    refine (congrArg (limit.π ((L).obj ((dbl f).obj c)) (up.obj n) ≫ ·) h.symm).trans ?_
    symm
    let a := drop f N k F p c
    exact (Category.assoc a (lim.map ((L).map g)) (limit.π ((L).obj d) n)).trans
      ((congrArg (a ≫ ·) (limit.map_π ((L).map g) n)).trans (drop_π_assoc f N k F p c n _))

private theorem left (c : Pairs) :
    (invRow f N k F p).map ((inc f .left).app c) ≫ (projectRows f N k F p).app c = 𝟙 _ := by
  apply limit.hom_ext
  intro n
  refine (drop_map f N k F p ((inc f .left).app c) n).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (limit.π ((L).obj c) (up.obj n) ≫ ·) (retract_left f N k F (c,n) p)).trans
    (limit.w ((L).obj c) (homOfLE (Nat.le_succ (ofDual n))))

private theorem right (hp : 0 < p) (c : Pairs) :
    (invRow f N k F p).map ((inc f .right).app c) ≫ (projectRows f N k F p).app c = 0 := by
  apply limit.hom_ext
  intro n
  refine (drop_map f N k F p ((inc f .right).app c) n).trans (Eq.trans ?_ (zero_comp).symm)
  exact (congrArg (limit.π ((L).obj c) (up.obj n) ≫ ·) (retract_right f N k F (c,n) p hp)).trans
    comp_zero

@[expose] public def smallPairs :
    SmallModel.{u} (Chart f) × SimplexCategory ≌ (Pairs) :=
  (equivSmallModel.{u} (Chart f)).symm.prod (CategoryTheory.Equivalence.refl)

attribute [local instance] diagram_injectives HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

public theorem project_iso :
    Nonempty (derivedRow ((smallPairs f).functor ⋙ ordinary f N k F) ≅
      derivedDiagram ((smallPairs f).functor ⋙ limits f N k F)) := by
  let B := SmallModel.{u} (Chart f)
  let d := (𝟭 B).prod Double.pair
  let s (b : WalkingPair) : 𝟭 (B × SimplexCategory) ⟶ d :=
    { app := fun c => (𝟙 _,Double.incl c.2 b)
      naturality := fun c e g => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Double.side b).naturality g.2) }
  let W := (smallPairs f).functor
  apply PDProjection.projected _ _ (Functor.isoWhiskerLeft W (origin f N k F)) d (s .left) (s .right)
  intro p hp
  let e := Functor.isoWhiskerLeft W (rows f N k F p)
  let r : d ⋙ W ⋙ invRow f N k F p ⟶ W ⋙ invRow f N k F p :=
    Functor.whiskerLeft W (projectRows f N k F p)
  have h (b : WalkingPair) :
      Functor.whiskerRight (s b) (W ⋙ limits f N k F ⋙ HomologicalComplex.eval _ _ p) ≫
        Functor.whiskerLeft d e.hom = e.hom ≫ Functor.whiskerRight (s b) (W ⋙ invRow f N k F p) :=
    NatTrans.ext (funext fun i => e.hom.naturality ((s b).app i))
  have hr (b : WalkingPair) (i : B × SimplexCategory) :
      (Functor.whiskerRight (s b) (W ⋙ invRow f N k F p) ≫ r).app i =
      (invRow f N k F p).map ((inc f b).app (W.obj i)) ≫ (projectRows f N k F p).app (W.obj i) := by
    have hq : W.map ((s b).app i) = (inc f b).app (W.obj i) :=
      Prod.ext ((equivSmallModel.{u} (Chart f)).inverse.map_id _) rfl
    exact congrArg (fun z => (invRow f N k F p).map z ≫ (projectRows f N k F p).app (W.obj i)) hq
  have hl : Functor.whiskerRight (s .left) (W ⋙ invRow f N k F p) ≫ r = 𝟙 _ :=
    NatTrans.ext (funext fun i => (hr _ i).trans (left f N k F p _))
  have ht : Functor.whiskerRight (s .right) (W ⋙ invRow f N k F p) ≫ r = 0 :=
    NatTrans.ext (funext fun i => (hr _ i).trans (right f N k F p hp _))
  refine ⟨Functor.whiskerLeft d e.hom ≫ r ≫ e.inv, ?_, ?_⟩
  · erw [← Category.assoc, h .left, Category.assoc, ← Category.assoc _ r, hl, Category.id_comp]
    exact e.hom_inv_id
  · erw [← Category.assoc, h .right, Category.assoc, ← Category.assoc _ r, ht, zero_comp, comp_zero]

end Masullo.PartII.Chapter2.PDNerve
