module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Mapping
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Tuples

/-!
# The total comparison

Transport each vertex of an operator simplex formally to the last arity.
The same rule on all faces defines a map to the relative nerve. Localization
is then applied by functoriality in the diagram.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory SSet TauCeti Opposite
open scoped Simplicial

variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "P" => splitFibres R ⋙ MarkedSSet.forget

section Cone

variable {R} {k : SimplexCategory} {m : FinPointed.{1}}

/-- View all vertices of a chain as formal pushforwards into a common arity. -/
private def cone (x : (nerve (KFlatOp R)).obj (op k))
    (u : ∀ i, (x.obj i).base ⟶ m)
    (h : ∀ {i j} (f : i ⟶ j), (x.map f).base ≫ u j = u i) :
    (nerve (Packet R m)).obj (op k) where
  obj i := ⟨x.obj i, u i⟩
  map f := Packet.induced (x.map f) (h f)
  map_id i := by
    apply Packet.hom_ext
    intro T a φ e
    exact (congrArg (· ≫ φ) (x.map_id i)).trans (Category.id_comp _)
  map_comp f g := by
    apply Packet.hom_ext
    intro T a φ e
    exact (congrArg (· ≫ φ) (x.map_comp f g)).trans (Category.assoc _ _ _)

private theorem cone_eq (x : (nerve (KFlatOp R)).obj (op k))
    (u v : ∀ i, (x.obj i).base ⟶ m)
    (hu hv) (e : ∀ i, u i = v i) : cone x u hu = cone x v hv := by
  obtain rfl := funext e
  rfl

private def atLast (x : (nerve (KFlatOp R)).obj (op k)) :
    (nerve (Packet R (x.obj (Fin.last k.len)).base)).obj (op k) :=
  cone x (fun i ↦ (x.map (homOfLE (Fin.le_last i))).base)
    fun {_i j} f ↦ congrArg CategoryOfOperators.Hom.base (x.map_comp f (homOfLE (Fin.le_last j))).symm

private theorem atLast_map {l : SimplexCategory} (x : (nerve (KFlatOp R)).obj (op k))
    (β : l ⟶ k) :
    (nerve (Packet R (x.obj (Fin.last k.len)).base)).map β.op (atLast x) =
      (nerveMap (Packet.shift R (x.map (homOfLE (Fin.le_last (tip β)))).base)).app _
        (atLast ((nerve (KFlatOp R)).map β.op x)) := by
  let y := (nerve (KFlatOp R)).map β.op x
  let w := (x.map (homOfLE (Fin.le_last (tip β)))).base
  let u := fun i ↦ (x.map (homOfLE (Fin.le_last (β.toOrderHom i)))).base
  let v := fun i ↦ (y.map (homOfLE (Fin.le_last i))).base ≫ w
  have e (i) : u i = v i :=
    congrArg CategoryOfOperators.Hom.base
      (x.map_comp (homOfLE (β.toOrderHom.monotone (Fin.le_last i)))
        (homOfLE (Fin.le_last (tip β))))
  have hu {i j} (f : i ⟶ j) : (y.map f).base ≫ u j = u i :=
    congrArg CategoryOfOperators.Hom.base (x.map_comp
      (homOfLE (β.toOrderHom.monotone (leOfHom f))) (homOfLE (Fin.le_last _))).symm
  have hv {i j} (f : i ⟶ j) : (y.map f).base ≫ v j = v i := by
    rw [← e, ← e, hu]
  exact cone_eq y u v hu hv e

end Cone

/-- The ordinary operator comparison in relative nerve coordinates. -/
def operatorComparison : nerve (KFlatOp R) ⟶ relNerve (P) where
  app _ := ↾fun x ↦ ⟨(nerveMap.{1,1} (arity R)).app _ x, {
    val := fun α ↦ atLast ((nerve (KFlatOp R)).map α.op x)
    compat := fun α β ↦ atLast_map ((nerve (KFlatOp R)).map α.op x) β }⟩
  naturality _ _ _ := rfl

theorem operatorComparison_over :
    operatorComparison R ≫ relNerveProj (P) = nerveMap.{1,1} (arity R) := by rfl

/-- The total map to the relative nerve of the localized diagram. -/
def totalMap : nerve (KFlatOp R) ⟶ relNerve (D R) :=
  operatorComparison R ≫ relMap (localizeFibres R)

theorem totalMap_eq :
    totalMap R = operatorComparison R ≫ relMap (localizeFibres R) := by rfl

theorem totalMap_over : totalMap R ≫ relNerveProj (D R) = nerveMap.{1,1} (arity R) := by rfl

instance totalQuasicategory : Quasicategory (relNerve (D R)) :=
  quasicategory_of_innerFibration (relNerveProj (D R))


open CategoryOfOperators

/-- The operator in the final fibre of a one-simplex. -/
@[expose] def vertical {X Y : KFlatOp R} (f : X ⟶ Y) :
    (Packet.shift R f.base).obj (Packet.pureObj X) ⟶ Packet.pureObj Y :=
  Packet.induced f rfl

private theorem good_of_vertical {X Y : KFlatOp R} (f : X ⟶ Y)
    (h : ((nerve.edgeMk (vertical R f)).map ((localizeFibres R).app Y.base)).IsEquivalence) :
    Good ((totalMap R).app _ (nerve.edgeMk f).edge) := by
  unfold Good
  refine (Edge.isEquivalence_iff_of_edge_eq (e' :=
    (nerve.edgeMk (vertical R f)).map ((localizeFibres R).app Y.base)) ?_).mpr h
  apply congrArg (((localizeFibres R).app Y.base).app _)
  exact (ComposableArrows.mk₁_hom (atLast (R := R) (nerve.edgeMk f).edge)).symm

/-- The canonical tensor operators are carried to coCartesian edges
before any total localization comparison. -/
theorem totalMap_tensor (X : KFlatOp R) (m : FinPointed.{1}) (u : X.base ⟶ m) :
    ((nerve.edgeMk (X.toPushforward u)).map (totalMap R)).IsCoCartesian (relNerveProj (D R)) := by
  apply coCartesian_of_good
  apply good_of_vertical
  apply Edge.IsEquivalence.map
  exact (nerve.isEquivalence_edgeMk_iff _).mpr
    (inferInstanceAs (IsIso (Packet.evaluateIso ((Packet.shift R u).obj (Packet.pureObj X))).hom))

/-- All the prescribed vertical quasi-isomorphisms become equivalences. -/
theorem totalMap_inverts (w : (nerve (KFlatOp R)) _⦋1⦌) (hw : w ∈ operatorMarking R) :
    ((Edge.mk' w).map (totalMap R)).IsEquivalence := by
  obtain ⟨m,X,Y,f,hf,rfl⟩ := hw
  let a := (ι Flat m).map f
  let e := (Edge.mk' (nerve.edgeMk a).edge).map (totalMap R)
  let p := relNerveProj (D R)
  have h : e.IsCoCartesian p := by
    apply coCartesian_of_good
    apply good_of_vertical
    refine (Edge.isEquivalence_iff_of_edge_eq
      (e := (nerve.edgeMk (vertical R a)).map ((localizeFibres R).app m))
      (e' := (Edge.mk' (nerve.edgeMk (vertical R a)).edge).map ((localizeFibres R).app m))
      rfl).mpr ?_
    exact (localizeFibres_isLocalization R m).isEquivalence_map _
      ⟨_,_,vertical R a,⟨X,Y,f,hf,⟨Iso.refl _⟩⟩,rfl⟩
  have he : (e.map p).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := nerve.edgeMk (𝟙 m)) ?_).mpr
      ((nerve.isEquivalence_edgeMk_iff _).2 inferInstance)
    change (totalMap R ≫ relNerveProj (D R)).app _ (nerve.edgeMk a).edge = _
    rw [totalMap_over]
    exact nerveMap_app_mk₁ (arity R) a
  let q := stdSimplex.isTerminalObj₀.from (nerve FinPointed.{1})
  exact (Edge.isEquivalence_iff_isCoCartesian e (p ≫ q) stdSimplex.isTerminalObj₀).2
    (h.comp ((Edge.isEquivalence_iff_isCoCartesian _ q stdSimplex.isTerminalObj₀).1 he))

open Masullo.ADII.Affine.DerivedPilot

/-- The actual strict fibre comparison, with the source identified using
the ordinary tuple description of the operator fibre. -/
@[expose] def totalOnTuples (n : FinPointed.{1}) :
    nerve (Fin n.len → Flat) ⟶ fiber (relNerveProj (D R)) n.vertex :=
  (nerveFiberIso Flat n).hom ≫ fiber.map (totalMap R) (totalMap_over R) n.vertex

theorem totalOnTuples_eq (n : FinPointed.{1}) :
    totalOnTuples R n = (tuples R n ≫ (localizeFibres R).app n) ≫
      (relNerveFibreIso (D R) n).hom := by
  apply (cancel_mono (fiber (relNerveProj (D R)) n.vertex).ι).mp
  unfold totalOnTuples
  erw [Category.assoc, fiber.map_ι, ← Category.assoc, Category.assoc (tuples R n ≫ _)]
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  let y : (nerve (KFlatOp R)).obj k := x ⋙ ι Flat n
  have h : ((nerveFiberIso Flat n).hom ≫
      (fiber (nerveMap.{1,1} (arity R)) n.vertex).ι).app k x = y :=
    nerveFiberIso_hom_app_coe Flat n k x
  erw [NatTrans.comp_app_apply, h, NatTrans.comp_app_apply]
  symm
  refine fibre_inclusion_eq (D R) n _ (((totalMap R).app k y).2) ?_
  intro l α
  exact (ConcreteCategory.congr_hom (((localizeFibres R).app n).naturality α.op)
    ((tuples R n).app k x)).symm

private theorem post_iso {A B C : SSet.{1}} [Quasicategory B]
    {W : Set (A _⦋1⦌)} {f : A ⟶ B} (hf : IsLocalization f W) (e : B ≅ C) :
    IsLocalization (f ≫ e.hom) W := by
  have : Quasicategory C := quasicategory_of_innerFibration e.inv
  let E : (⟨B,inferInstance⟩ : QCat) ≅ ⟨C,inferInstance⟩ := ObjectProperty.isoMk _ e
  exact (IsLocalization.comp_iff (QCat.IsCategoricalEquivalence.of_isIso E.hom)).2 hf

/-- On every strict fibre the total map is the localization at the
original componentwise quasi-isomorphisms. -/
theorem totalOnTuples_isLocalization (n : FinPointed.{1}) :
    IsLocalization (totalOnTuples R n) (marking (tupleQuasiIso R n)) := by
  rw [totalOnTuples_eq]
  exact post_iso (tuples_isLocalization R n) (relNerveFibreIso (D R) n)

/-- The source packet and final arrow of the operator comparison. -/
theorem operatorComparison_arrow {X Y : KFlatOp R} (φ : X ⟶ Y) :
    let a := (operatorComparison R).app _ (nerve.edgeMk φ).edge
    ((⟨a.1.obj 0, (a.2.val (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).obj 0⟩ : Σ n, Packet R n),
      (⟨a.1.obj 1, Arrow.mk (a.2.val (𝟙 ⦋1⦌)).hom⟩ : Σ n, Arrow (Packet R n))) =
    (⟨X.base, Packet.pureObj X⟩, ⟨Y.base, Arrow.mk (vertical R φ)⟩) := by rfl

end Masullo.Complete.EInfinity.RelativeNerve
