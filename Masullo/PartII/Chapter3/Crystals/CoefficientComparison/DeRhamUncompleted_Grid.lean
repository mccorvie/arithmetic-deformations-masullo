module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Sections
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Adic
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Diagram
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.EffectivityUncompleted
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Reconstruction on the completed chart rings

The diagonal in the two precisions is initial. A finite projective module
is recovered from all its finite scalar extensions. The calculation on
generators gives naturality for both chart maps and coefficient maps.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Adic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 AdicComparison CompletionBridge
open Masullo.PartII.Chapter3.EffectivityUncompleted
universe u

local notation "P" => ℕ+ᵒᵈ
local notation "s(" n ")" => OrderDual.toDual (Nat.succPNat n)

section
variable {A : Type u} [CommRing A] (D : P × P ⥤ CommAlgCat.{u} A)
private def diag : ℕᵒᵈ ⥤ P × P :=
  let a := OrderIso.pnatIsoNat.symm.dual.equivalence.functor
  a.prod' a

private theorem diag_initial : diag.Initial := by
  let minimum : P × P ⥤ P :=
    { obj := fun p => p.1 ⊓ p.2
      map := fun g => homOfLE (inf_le_inf (leOfHom g.1) (leOfHom g.2)) }
  let f := minimum ⋙ OrderIso.pnatIsoNat.dual.equivalence.functor
  let adj : diag ⊣ f := Adjunction.mkOfHomEquiv
    { homEquiv := fun n a => {
        toFun := fun g => homOfLE ((OrderIso.pnatIsoNat.symm.dual).le_symm_apply.mpr
          (le_inf (leOfHom g.1) (leOfHom g.2)))
        invFun := fun g =>
          let h := (OrderIso.pnatIsoNat.symm.dual).le_symm_apply.mp (leOfHom g)
          (homOfLE (h.trans inf_le_left), homOfLE (h.trans inf_le_right))
        left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := by intros; exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      homEquiv_naturality_right := by intros; apply Subsingleton.elim }
  let := adj.isLeftAdjoint
  infer_instance

private theorem preserveGrid : PreservesLimitsOfShape (P × P) (forget (CommAlgCat.{u} A)) :=
  inferInstanceAs (PreservesLimitsOfShape (P × P)
    ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))

attribute [local instance] diag_initial preserveGrid

private theorem gridLim (S : Type u) (q : ∀ i, S → D.obj i)
    (hs : ∀ i, Function.Surjective (q i))
    (hw : ∀ {i j} (g : i ⟶ j) x, D.map g (q i x) = q j x) :
    ScalarLimit (A := CommRingCat.of (limit D : CommAlgCat A))
      (B := fun n => CommRingCat.of (D.obj (s(n),s(n))))
      (fun n => (limit.π D (s(n),s(n))).hom.toRingHom) := by
  let c := (forget _).mapCone (limit.cone D)
  have hc : IsLimit c := isLimitOfPreserves (forget _) (limit.isLimit D)
  constructor
  · intro n x
    obtain ⟨a,rfl⟩ := hs (s(n),s(n)) x
    obtain ⟨b,hb,_⟩ := (Types.isLimit_iff _).mp ⟨hc⟩ (fun i => q i a) (fun g => hw g a)
    exact ⟨b,hb _⟩
  · intro z hz
    let a (n : ℕᵒᵈ) := limit.π D (diag.obj n) (z (OrderDual.ofDual n))
    have compat {m n : ℕ} (g : n ≤ m) : D.map (diag.map (homOfLE g :
        OrderDual.toDual m ⟶ OrderDual.toDual n)) (a (OrderDual.toDual m)) = a (OrderDual.toDual n) := by
      induction g with
      | refl => exact ConcreteCategory.congr_hom (D.map_id _ ) _
      | @step m h ih =>
        let u : OrderDual.toDual (m+1) ⟶ OrderDual.toDual m := homOfLE (Nat.le_succ m)
        let v : OrderDual.toDual m ⟶ OrderDual.toDual n := homOfLE h
        have he : D.map (diag.map u) (a (OrderDual.toDual (m+1))) = a (OrderDual.toDual m) :=
          (ConcreteCategory.congr_hom (limit.w D (diag.map u)) (z (m+1))).trans (hz m)
        exact (ConcreteCategory.congr_hom ((diag ⋙ D).map_comp u v) _).trans
          ((congrArg (D.map (diag.map v)) he).trans ih)
    exact (Types.isLimit_iff _).mp ⟨(Functor.Initial.isLimitWhiskerEquiv diag c).symm hc⟩ a
      (fun g => compat (leOfHom g))

end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "Pairs" => Chart f × SimplexCategory
local notation "T" => Pairs × P
local notation "E" => completedAlgebras f N k
local notation "D" => finiteAlgebras f N k

private theorem diagonal (i : Pairs) :
    ScalarLimit (A := CommRingCat.of ((E).obj i))
      (B := fun n => CommRingCat.of ((D).obj ((i,s(n)),s(n))))
      (fun n => (completedProjection f N k ((i,s(n)),s(n))).hom.toRingHom) := by
  let L := (Functor.curry.obj ((CategoryTheory.prod.associativity (Pairs) P P).inverse ⋙
    finiteAlgebras f N k)).obj i
  refine gridLim L _ (fun j => truncationMk N k i.1 i.2.len
    (OrderDual.ofDual j.2) (OrderDual.ofDual j.1))
    (fun _ => truncationMk_surjective _ _ _ _ _ _) ?_
  intro j l g x
  exact truncationMap_mk N k i.1 i.2.len (leOfHom g.2) (leOfHom g.1) x


open ChartDescent ModuleCat
local notation "Cart(" R ")" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "C₀" => Cart(rings f N k)
local notation "B" => finiteRings f N k
local notation "Grid" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Y" => Index f × P
local notation "V" => Functor.op (Functor.op (forgetFactorialOrder f)) ⋙ Functor.op (Functor.op (CategoryTheory.Prod.fst (Pairs) P))

private def point (i : Pairs) (p : Grid) : (Y)ᵒᵖᵒᵖ :=
  op (op ((i, OrderDual.toDual p.1), OrderDual.toDual p.2))

private def projection : (V) ⋙ rings f N k ⟶ B :=
  Functor.whiskerLeft (forgetFactorialOrder f).op.op (reductions f N k) ≫ quotientProjections f N k

private def trunc : C₀ ⥤ Cart(B) := changeSystem (V) (projection f N k)

private def truncIso : trunc f N k ≅ reduce f N k ⋙ truncateStratification f N k :=
  (change_comp _ (reductions f N k) _ (quotientProjections f N k) (projection f N k)
    (fun _ => rfl)).some

/-- The base action on the completed chart algebras. -/
@[expose] public def ringAction :
    Foundations.ChartSite.ScalarAction A (rings f N k ⋙ forget₂ CommRingCat RingCat) where
  hom i := algebraMap A ((E).obj i.unop.unop)
  map {_ _} g := RingHom.ext ((E).map g.unop.unop).hom.commutes

/-- Underlying A-modules of the finite projectives on the completed rings. -/
@[expose] public def values : C₀ ⥤ Pairs ⥤ ModuleCat.{u} A :=
  ObjectProperty.ι (FiniteCartesian (rings f N k)) ⋙ (ringAction f N k).presheaf ⋙
    (Functor.whiskeringLeft _ _ _).obj (opOpEquivalence (Pairs)).inverse

private def grid : C₀ ⥤ Pairs × Grid ⥤ ModuleCat.{u} A :=
  trunc f N k ⋙ ChartComparison.finiteValues f N k ⋙ Precision.byPower (Pairs) A ⋙
    Precision.gridRestriction (Pairs) A

private def fibre (M : C₀) (i : Pairs) : Grid ⥤ ModuleCat.{u} A :=
  (Functor.curry.obj ((grid f N k).obj M)).obj i

private def put (M : C₀) (i : Pairs) (p : Grid) (x : M.obj.obj (op (op i))) :
    ((trunc f N k).obj M).obj.obj (point f i p) :=
  gen ((projection f N k).app (point f i p)).hom x

private theorem put_map (M : C₀) {i j : Pairs} {p q : Grid}
    (g : i ⟶ j) (b : p ⟶ q) (x : M.obj.obj (op (op i))) :
    ((grid f N k).obj M).map (X := (i,p)) («Y» := (j,q)) (g,b)
      (put f N k M i p x) = put f N k M j q (M.obj.map g.op.op x) := by
  let r : Grid := OrderDual.toDual (q.1,p.2)
  let a : point f i p ⟶ point f j r :=
    (show _ ⟶ _ from ((g,homOfLE (leOfHom b).1),𝟙 _)).op.op
  let c : point f j r ⟶ point f j q :=
    (show _ ⟶ _ from ((𝟙 j,𝟙 _),homOfLE (leOfHom b).2)).op.op
  let L := ((trunc f N k).obj M).obj
  refine (congrArg (L.map c) (changeSystem_gen (V) (projection f N k) M a x)).trans ?_
  refine (changeSystem_gen (V) (projection f N k) M c (M.obj.map g.op.op x)).trans ?_
  exact congrArg (put f N k M j q) (M.obj.map_id_apply _ _)

private theorem lift (M : C₀) (i : Pairs) :
    ∃ e : ((values f N k).obj M).obj i ≅ limit (fibre f N k M i),
      ∀ p (x : M.obj.obj (op (op i))),
        limit.π (fibre f N k M i) p (e.hom x) = put f N k M i p x := by
  let d (n : ℕ) : Grid := OrderDual.toDual (n.succPNat,n.succPNat)
  refine CoefficientReduction.limit_of_projective
    (S := (rings f N k).obj (op (op i))) (R := fun p => (B).obj (point f i p))
    (M := M.obj.obj (op (op i))) (N := fun p => ((trunc f N k).obj M).obj.obj (point f i p))
    (fibre f N k M i) (algebraMap A ((E).obj i))
    (fun p => (ChartComparison.finiteAction f N k).hom (point f i p))
    (fun p => ((projection f N k).app (point f i p)).hom)
    (fun p => (completedProjection f N k (point f i p).unop.unop).hom.commutes)
    (M.property.1 _) (fun _ => Iso.refl _) (fun _ => Iso.refl _) ?_ d
    (fun n => homOfLE ⟨Nat.le_succ (n+1),Nat.le_succ (n+1)⟩) ?_ (diagonal f N k i)
  · intro p q g x
    exact (put_map f N k M (𝟙 i) g x).trans
      (congrArg (put f N k M i q) (M.obj.map_id_apply _ _))
  · intro p
    exact ⟨max p.1.val p.2.val, ⟨homOfLE ⟨(le_max_left _ _).trans (Nat.le_succ _),
      (le_max_right _ _).trans (Nat.le_succ _)⟩⟩⟩

private def gridIso : values f N k ≅ grid f N k ⋙ Precision.fibreLimit (Pairs) (Grid) A := by
  refine NatIso.ofComponents (fun M => NatIso.ofComponents (fun i => (lift f N k M i).choose) ?_) ?_
  · intro i j g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let t := (Functor.curry.obj ((grid f N k).obj M)).map g
    refine Concrete.limit_ext (fibre f N k M j) _ _ fun p => ?_
    exact ((lift f N k M j).choose_spec p (M.obj.map g.op.op x)).trans
      ((put_map f N k M g (𝟙 p) x).symm.trans
        ((congrArg (t.app p) ((lift f N k M i).choose_spec p x).symm).trans
          (ConcreteCategory.congr_hom (limMap_π t p) _).symm))
  · intro M L b
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let t := (Functor.curry.map ((grid f N k).map b)).app i
    refine Concrete.limit_ext (fibre f N k L i) _ _ fun p => ?_
    exact ((lift f N k L i).choose_spec p (b.hom.app (op (op i)) x)).trans
      ((AdicComparison.map_gen ((projection f N k).app (point f i p)).hom
        (b.hom.app (op (op i))) x).symm.trans
        ((congrArg (t.app p) ((lift f N k M i).choose_spec p x).symm).trans
          (ConcreteCategory.congr_hom (limMap_π t p) _).symm))

/-- Taking both precision limits of the scalar extensions recovers the
underlying diagram on the completed chart algebras. -/
public def valuesIso : values f N k ≅ reduce f N k ⋙ ChartComparison.completedValues f N k :=
  gridIso f N k ≪≫ Functor.isoWhiskerRight (truncIso f N k)
    (ChartComparison.finiteValues f N k ⋙ Precision.both (Pairs) A)

end Masullo.ADIV.UncompletedCoefficientComparison.Adic
