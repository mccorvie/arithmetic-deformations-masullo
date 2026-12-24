module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Underlying
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Flat

/-!
# Natural fold maps on Barratt–Eccles algebras

Paper: Complete I.1.6.4.3, p. 46, and HinichRect §4.2, p. 26.
Use K-flat replacement on the inputs and the original action on the output.
The binary and nullary chain maps below use the identity vertices. No
commutativity of the chain-level product is assumed.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory MonoidalCategory HomologicalComplex InjectionBar External TauCeti SSet
open scoped TensorProduct MonObj Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

section Products

open scoped Mixed

variable (A : BEAlgebra R)

-- The total differential computation follows SimplicialReplacementOperad_Tensor,
-- using the internal binary operation and its signed Leibniz identity.
private def mulComponent (p q n : ℤ) (e : p+q = n) :
    (A.X).X p ⊗ (A.X).X q ⟶ (A.X).X n :=
  ModuleCat.ofHom (TensorProduct.lift (A.mul p q)) ≫ ((A.X).XIsoOfEq e).hom

private def mulX (n : ℤ) : (A.X ⊗ A.X).X n ⟶ (A.X).X n :=
  mapBifunctorDesc fun p q (e : p+q = n) ↦ mulComponent A p q n e

@[reassoc]
private theorem ι_mulX (p q n : ℤ) (e : p+q = n) :
    ιTensorObj (A.X) (A.X) p q n e ≫ mulX A n =
      mulComponent A p q n e :=
  ι_mapBifunctorDesc _ _ _ _

private theorem mulX_comm (n : ℤ) :
    mulX A n ≫ (A.X).d n (n+1) =
      (A.X ⊗ A.X).d n (n+1) ≫ mulX A (n+1) := by
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  subst n
  rw [ι_mulX_assoc, ιTensorObj_tensor_d_assoc, Preadditive.add_comp, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, ι_mulX, ι_mulX]
  have h : (p.negOnePow : ℤ) = if Even p then 1 else -1 := by
    split
    · next h => rw [Int.negOnePow_even _ h]; rfl
    · next h => rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h)]; rfl
  rw [h]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact A.laws.leibniz p q x y

/-- The binary operation as a cochain map. -/
def cup (A : BEAlgebra R) : A.X ⊗ A.X ⟶ A.X where
  f := mulX A
  comm' := by rintro n _ rfl; exact mulX_comm A n

theorem cup_apply (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    (cup A).f (p+q) (ιTensorObj A.X A.X p q _ rfl (x ⊗ₜ[R] y)) = A.mul p q x y :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_mulX A p q _ rfl)) (x ⊗ₜ[R] y)

/-- The nullary operation as a cochain map. -/
def unit (A : BEAlgebra R) : 𝟙_ Ch ⟶ A.X :=
  mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ A.one)) (by
    rintro _ rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change A.X.d 0 1 (x • A.one) = 0
    rw [map_smul, A.laws.closed, smul_zero])

theorem unit_apply : (unit A).f 0 (1 : R) = A.one := by
  rw [unit, mkHomFromSingle_f]
  exact one_smul R A.one

variable {A} {B : BEAlgebra R} (f : A ⟶ B)

theorem cup_natural : (f.map ⊗ₘ f.map) ≫ cup B = cup A ≫ f.map := by
  apply Element.tensor_ext (R := R)
  intro x y
  rw [Element.map_comp, Element.tensor, Element.map_comp]
  refine congrArg (Element.mk (x.deg+y.deg)) ?_
  exact (cup_apply B _ _ _ _).trans ((f.mul _ _ x.val y.val).symm.trans
    (congrArg (f.map.f _) (cup_apply A _ _ _ _).symm))

theorem unit_natural : unit A ≫ f.map = unit B := by
  apply (Element.Generates.unit R).ext
  intro _
  exact congrArg (Element.mk 0) ((congrArg (f.map.f 0) (unit_apply A)).trans
    (f.one.trans (unit_apply B).symm))

end Products

section Strict

variable (C : CommMon (ObjectProperty.FullSubcategory (flatCochains R)))

/-- On the strict subcategory the two *chain maps* are the original structure maps. -/
theorem cup_strict : cup ((strictToBE R).obj C) = μ[C.X].hom := by
  apply Element.tensor_ext (R := R) (X := C.X.obj) (Y := C.X.obj)
  intro x y
  have h := cup_apply ((strictToBE R).obj C) x.deg y.deg x.val y.val
  exact congrArg (Element.mk (x.deg+y.deg)) (h.trans (strictToBE_mul R C _ _ _ _))

theorem unit_strict : unit ((strictToBE R).obj C) = η[C.X].hom := by
  apply (Element.Generates.unit R).ext
  intro _
  exact congrArg (Element.mk 0) ((unit_apply _).trans (strictToBE_one R C))

end Strict

section Ordered

variable {I : Type}
local notation "P" => flatReplacement R
local notation "rep" A:max => Functor.obj (P) (BEOperations.X (BEAlgebra.toBEOperations A))
local notation "aug" A:max => NatTrans.app (flatAugmentation R)
  (BEOperations.X (BEAlgebra.toBEOperations A))

/-- Right-associated product on the ordered K-flat inputs. A singleton
uses only the augmentation and right unitor. -/
def multiply (A : BEAlgebra R) (l : List I) :
    (listTensor (fun _ ↦ rep A) l).obj ⟶ A.X :=
  match l with
  | [] => unit A
  | [_] => (ρ_ (rep A).obj).hom ≫ aug A
  | _ :: j :: l => (aug A ⊗ₘ multiply A (j :: l)) ≫ cup A

/-- A fibre with one input uses just the right unitor and the flat augmentation. -/
theorem multiply_single (A : BEAlgebra R) (i : I) :
    multiply A [i] = (ρ_ (rep A).obj).hom ≫ aug A := by
  rw [multiply]

theorem multiply_natural {A B : BEAlgebra R} (f : A ⟶ B) (l : List I) :
    (listTensorMap (fun _ ↦ (P).map f.map) l).hom ≫ multiply B l =
      multiply A l ≫ f.map := by
  have h : ((P).map f.map).hom ≫ aug B = aug A ≫ f.map := (flatAugmentation R).naturality _
  induction l with
  | nil =>
    rw [listTensorMap_nil, multiply, multiply]
    exact (Category.id_comp _).trans (unit_natural f).symm
  | cons i l ih =>
    cases l with
    | nil =>
      rw [listTensorMap_cons, listTensorMap_nil, multiply, multiply]
      change (((P).map f.map).hom ⊗ₘ 𝟙 (𝟙_ Ch)) ≫ _ = _
      rw [← Category.assoc, tensorHom_id, rightUnitor_naturality, Category.assoc, h,
        Category.assoc]
    | cons j l =>
      rw [listTensorMap_cons, multiply, multiply]
      change (((P).map f.map).hom ⊗ₘ (listTensorMap (fun _ ↦ (P).map f.map) (j :: l)).hom) ≫ _ = _
      rw [← Category.assoc, tensorHom_comp_tensorHom, h, ih, ← tensorHom_comp_tensorHom,
        Category.assoc, cup_natural, Category.assoc]

/-- In arity two remove the final unit factor. -/
theorem multiply_pair (A : BEAlgebra R) (i j : I) :
    ((rep A).obj ◁ (ρ_ (rep A).obj).inv) ≫ multiply A [i,j] =
      (aug A ⊗ₘ aug A) ≫ cup A := by
  rw [multiply, multiply]
  erw [whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]

/-- Test the binary operation on cycles from the replacement. -/
theorem multiply_pair_rep (A : BEAlgebra R) (i j : I) (p q : ℤ)
    {x : (rep A).obj.X p} {y : (rep A).obj.X q}
    {a : A.X.homology p} {b : A.X.homology q}
    (hx : Represents (X := A.X) a ((aug A).f p x))
    (hy : Represents (X := A.X) b ((aug A).f q y)) :
    Represents (X := A.X) (A.product p q a b)
      ((((rep A).obj ◁ (ρ_ (rep A).obj).inv) ≫ multiply A [i,j]).f (p+q)
        (ιTensorObj (rep A).obj (rep A).obj p q _ rfl (x ⊗ₜ[R] y))) := by
  rw [multiply_pair]
  have h := Element.tensor (aug A) (aug A) ⟨p,x⟩ ⟨q,y⟩
  have ht := eq_of_heq (Element.mk.inj h).2
  have he : (aug A ⊗ₘ aug A).f (p+q) (ιTensorObj (rep A).obj (rep A).obj p q _ rfl (x ⊗ₜ[R] y)) =
      ιTensorObj A.X A.X p q _ rfl ((aug A).f p x ⊗ₜ[R] (aug A).f q y) := ht
  erw [comp_f, ModuleCat.comp_apply, he, cup_apply]
  exact A.product_rep p q hx hy

theorem multiply_empty_rep (A : BEAlgebra R) :
    Represents (X := A.X) A.unit ((multiply A ([] : List I)).f 0 (1 : R)) := by
  rw [multiply, unit_apply]
  exact A.unit_rep

end Ordered

section Folds
open MonoidalClosed

variable (R) (n : FinPointed.{1})

/-- The repeated K-flat input in any arity. -/
@[expose] def tuple : BEAlgebra R ⥤ (Fin n.len → Flat) where
  obj A _ := (flatReplacement R).obj A.X
  map f _ := (flatReplacement R).map f.map
  map_id _A := funext fun _ ↦ (flatReplacement R).map_id _
  map_comp f g := funext fun _ ↦ (flatReplacement R).map_comp f.map g.map

/-- Precisely the tensor used in the coCartesian lift of the fold. -/
@[expose] def foldInput : BEAlgebra R ⥤ Flat :=
  tuple R n ⋙ tensorTransport R (FinPointed.fold n) ⋙
    CategoryTheory.Pi.eval (fun _ : Fin 1 ↦ Flat) 0

/-- Multiply on that K-flat representative. -/
@[expose] def foldChain : foldInput R n ⋙ (flatCochains R).ι ⟶ BEAlgebra.forget R where
  app A := multiply A ((FinPointed.fold n).fiber 0)
  naturality _ _ f := multiply_natural f _

/-- The whole family of fold maps in the localized singleton fibre. -/
def foldEdge :
    Edge ((ihomObj₀Equiv _ _).symm (nerveMap (foldInput R n ⋙ (flatCochains R).ι) ≫
        toSingleton R))
      ((ihomObj₀Equiv _ _).symm (beUnderlying R)) :=
  mapTransformation (toSingleton R) (foldChain R n)

theorem foldEdge_at (A : BEAlgebra R) :
    ((foldEdge R n).map (evalAt (nerveEquiv.symm A) _)).edge =
      ((nerve.edgeMk (multiply A ((FinPointed.fold n).fiber 0))).map (toSingleton R)).edge :=
  mapTransformation_at _ (foldChain R n) A

open CategoryOfOperators

private def diagonalOne : Flat ⥤ (Fin 1 → Flat) where
  obj X _ := X
  map f _ := f

private theorem diagonalOne_eq :
    nerveMap (diagonalOne R) ≫ onTuples R (FinPointed.mk 1) = onSingleton R := by
  have h : nerveMap (diagonalOne R) ≫ (nerveFiberIso Flat (FinPointed.mk 1)).hom =
      (nerveFiberOneIso Flat).inv := by
    rw [← cancel_mono (nerveFiberOneIso Flat).hom, Iso.inv_hom_id, nerveFiberOneIso_hom,
      Category.assoc, nerveFiberIso_hom_eval]
    rfl
  erw [onTuples, ← Category.assoc, h]
  rfl

private def toTransport :
    (foldInput R n ⋙ (flatCochains R).ι) ⋙ flatReplacement R ⋙ diagonalOne R ⟶
      tuple R n ⋙ tensorTransport R (FinPointed.fold n) where
  app A i := ObjectProperty.homMk ((flatAugmentation R).app ((foldInput R n).obj A).obj) ≫
    eqToHom (congrArg ((tuple R n ⋙ tensorTransport R (FinPointed.fold n)).obj A)
      (Subsingleton.elim 0 i))
  naturality A B f := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    dsimp only [Functor.comp_map, diagonalOne, Pi.comp_apply]
    erw [eqToHom_refl, Category.comp_id, Category.comp_id]
    exact ObjectProperty.hom_ext _ ((flatAugmentation R).naturality
      ((foldInput R n).map f).hom)

private theorem toTransport_equivalence :
    (mapTransformation (onTuples R (FinPointed.mk 1)) (toTransport R n)).IsEquivalence := by
  refine mapTransformation_equivalence _ _ fun A ↦ ?_
  refine (Edge.isEquivalence_iff_of_edge_eq
    (e := (Edge.mk' (nerve.edgeMk ((toTransport R n).app A)).edge).map
      (onTuples R (FinPointed.mk 1)))
    (e' := (nerve.edgeMk ((toTransport R n).app A)).map (onTuples R (FinPointed.mk 1))) rfl).mp
    (onTuples_inverts R (FinPointed.mk 1) (nerve.edgeMk ((toTransport R n).app A)).edge
      ⟨_, _, _, ?_, rfl⟩)
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  dsimp only [toTransport]
  erw [eqToHom_refl, Category.comp_id]
  exact flatAugmentation_quasiIso R _

/-- The source of the fold edge agrees, as an entire diagram, with
coCartesian transport of the repeated K-flat inputs. -/
theorem fold_transport (h : PreservesOperators R) :
    ∃ T : CoCartesianTransport (derivedArity R) (nerve.edgeMk (FinPointed.fold n)),
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm
          ((nerveMap (tuple R n) ≫ onTuples R n) ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm (nerveMap (foldInput R n ⋙ (flatCochains R).ι) ≫
          toSingleton R)), e.IsEquivalence := by
  obtain ⟨T, e, he⟩ := tensorTransport_comparison R h.tensor (FinPointed.fold n)
  refine ⟨T, ?_⟩
  have : IsIso (SSet.HomotopyCategory.homMk e) := he.isIso_homotopyCategoryHomMk
  have i := (mapHomotopyCategory ((MonoidalClosed.pre (nerveMap (tuple R n))).app _)).mapIso
    (asIso (SSet.HomotopyCategory.homMk e))
  simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm] at i
  have j := (SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr
    ⟨_, toTransport_equivalence R n⟩).some
  rw [toSingleton, ← diagonalOne_eq, Category.assoc]
  have : Quasicategory (fiber (derivedArity R) (nerveEquiv.symm (FinPointed.mk 1)) : SSet) :=
    inferInstanceAs (Quasicategory (fiber (derivedArity R) (FinPointed.mk 1).vertex : SSet))
  exact SSet.HomotopyCategory.nonempty_iso_mk_iff.mp ⟨i ≪≫ j.symm⟩

private theorem fold_length (n : FinPointed.{1}) :
    ((FinPointed.fold n).fiber 0).length = n.len := by
  have h := (List.perm_ext_iff_of_nodup ((FinPointed.fold n).nodup_fiber 0)
    (List.nodup_finRange n.len)).mpr (by
      intro i
      rw [FinPointed.Hom.mem_fiber, FinPointed.fold_toFun, ite_eq_right i.succ_ne_zero]
      exact iff_of_true rfl (List.mem_finRange i))
  exact h.length_eq.trans List.length_finRange

/-- The actual nullary edge is the localization of the algebra unit. -/
theorem foldEdge_zero (A : BEAlgebra R) :
    ((foldEdge R (FinPointed.mk 0)).map (evalAt (nerveEquiv.symm A) _)).edge =
      ((nerve.edgeMk (unit A)).map (toSingleton R)).edge := by
  rw [foldEdge_at, List.eq_nil_of_length_eq_zero (fold_length (FinPointed.mk 0)), multiply]

/-- The binary fold has precisely two factors. The repeated inputs
make the particular labels immaterial in this presentation. -/
theorem foldEdge_two (A : BEAlgebra R) :
    ∃ i j : Fin 2, ((foldEdge R (FinPointed.mk 2)).map (evalAt (nerveEquiv.symm A) _)).edge =
      ((nerve.edgeMk (multiply A [i,j])).map (toSingleton R)).edge := by
  obtain ⟨i,j,h⟩ := List.length_eq_two.mp (fold_length (FinPointed.mk 2))
  exact ⟨i,j, by rw [foldEdge_at, h]⟩

end Folds

section Classes
local notation "rep" A:max => Functor.obj (flatReplacement R)
  (BEOperations.X (BEAlgebra.toBEOperations A))
local notation "aug" A:max => NatTrans.app (flatAugmentation R)
  (BEOperations.X (BEAlgebra.toBEOperations A))

/-- Every class may be computed on a closed representative on the K-flat input. -/
theorem exists_flat_rep (A : BEAlgebra R) (p : ℤ) (a : A.X.homology p) :
    ∃ x : (rep A).obj.X p, (rep A).obj.d p (p+1) x = 0 ∧
      Represents (X := A.X) a ((aug A).f p x) := by
  have : QuasiIso (aug A) := flatAugmentation_quasiIso R _
  have e : IsIso (homologyMap (aug A) p) := inferInstance
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap (aug A) p)).mp inferInstance a
  obtain ⟨x,hx⟩ := exists_rep b
  exact ⟨x,hx.closed,hx.map _⟩

/-- Test the localized binary fold on arbitrary cohomology classes,
including those of complexes without a flatness assumption. -/
theorem foldEdge_product (A : BEAlgebra R) (p q : ℤ)
    (a : A.X.homology p) (b : A.X.homology q) :
    ∃ (i j : Fin 2) (x : (rep A).obj.X p) (y : (rep A).obj.X q),
      ((foldEdge R (FinPointed.mk 2)).map (evalAt (nerveEquiv.symm A) _)).edge =
        ((nerve.edgeMk (multiply A [i,j])).map (toSingleton R)).edge ∧
      (rep A).obj.d p (p+1) x = 0 ∧ (rep A).obj.d q (q+1) y = 0 ∧
      Represents (X := A.X) a ((aug A).f p x) ∧ Represents (X := A.X) b ((aug A).f q y) ∧
      Represents (X := A.X) (A.product p q a b)
        ((((rep A).obj ◁ (ρ_ (rep A).obj).inv) ≫ multiply A [i,j]).f (p+q)
          (ιTensorObj (rep A).obj (rep A).obj p q _ rfl (x ⊗ₜ[R] y))) := by
  obtain ⟨i,j,he⟩ := foldEdge_two R A
  obtain ⟨x,hx,hxa⟩ := exists_flat_rep A p a
  obtain ⟨y,hy,hyb⟩ := exists_flat_rep A q b
  exact ⟨i,j,x,y,he,hx,hy,hxa,hyb,multiply_pair_rep A i j p q hxa hyb⟩

end Classes
end Masullo.Complete.EInfinity.CAlgEndpoint
