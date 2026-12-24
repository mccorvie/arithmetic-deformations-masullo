module

public import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Scalars
public import Masullo.AppendixA.Relative.Construction.DeRhamAlgebra

/-! # The nullary and binary operations on the realized special fibre

The inclusion of the singleton is multiplicative on cohomology. The
external product lives at a disjoint union, so we use positive fibrancy
to read the product statement of the strict comparison on the singleton. -/

public section
noncomputable section
namespace Masullo.Complete.Relative.BERealization

open CategoryTheory HomologicalComplex KaehlerDifferential
open Masullo.ADII Higher Scholze
open Masullo.ADI.Scholze Masullo.ADI.Scholze.Construction
open Masullo.Complete.EInfinity External
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "twoI" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "DR(" E ")" => HomologicalComplex.extend (deRhamComplex R
  (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)) emb

/-- Cohomology of a derived morphism in the coordinates of its two complexes. -/
@[expose] def onClasses {X Y : Ch} (f : Q.obj X ⟶ Q.obj Y) (n : ℤ) :
    X.homology n ⟶ Y.homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).inv.app X ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).map f ≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).hom.app Y

/-- The BE unit goes to 1, and the BE product on arbitrary classes goes
to wedge product. The heterogeneous equality only transports along the
coercion of the sum of the two natural degrees to ℤ. -/
@[expose] def WedgeComparison (E : Sm) (X : BEAlgebra (CommRingCat.of R))
    (f : Q.obj X.X ⟶ Q.obj DR(E)) : Prop :=
  IsClassOf (onClasses f 0 X.unit)
    (Form.put R E.obj 0 ⟨1, SetLike.GradedOne.one_mem⟩) ∧
  ∀ (a b : ℕ) (x : X.X.homology a) (y : X.X.homology b)
    (ω : ⋀[E.obj]^a (KaehlerDifferential R E.obj))
    (η : ⋀[E.obj]^b (KaehlerDifferential R E.obj)),
    IsClassOf (onClasses f a x) (Form.put R E.obj a ω) →
    IsClassOf (onClasses f b y) (Form.put R E.obj b η) →
    ∃ z : X.X.homology (↑(a+b : ℕ)), HEq (X.product a b x y) z ∧
      IsClassOf (onClasses f (↑(a+b : ℕ)) z) (Form.put R E.obj (a+b)
        ⟨(ω : ExteriorAlgebra E.obj (KaehlerDifferential R E.obj)) * η,
          SetLike.GradedMul.mul_mem ω.2 η.2⟩)

section Transfer

private theorem onClasses_pre {X Y Z : Ch} (u : X ⟶ Y) (v : Q.obj Y ⟶ Q.obj Z) (n : ℤ) :
    homologyMap u n ≫ onClasses v n = onClasses (Q.map u ≫ v) n := by
  rw [← derived_class_map, onClasses, onClasses, Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

private theorem represents {X : Ch} {n : ℤ} {a : X.homology n} {x : X.X n}
    (h : IsClassOf a x) : Represents (R := CommRingCat.of R) (X := X) a x := by
  obtain ⟨y,rfl,rfl⟩ := h
  exact ConcreteCategory.congr_hom (X.homology_π_ι n) y

private theorem has_rep {X : Ch} {n : ℤ} (a : X.homology n) : ∃ x, IsClassOf a x := by
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (X.homologyπ n)).mp inferInstance a
  exact ⟨_, z, rfl, hz⟩

variable (C : ChainAlgebra (CommRingCat.of R))
local notation "e₀" => (Function.Embedding.mk Fin.elim0 (fun x => Fin.elim0 x) : emptyI ↪ oneI)

private theorem unit_class {z : (C.level oneI).homology 0}
    (h : IsClassOf z (((C.rename e₀).f 0) C.unit)) :
    homologyMap (RealizationBE.singleton C) 0 z = (realizationBEAlgebra C).unit := by
  have e : (e₀) = (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin 1) :=
    Function.Embedding.ext (fun i => Fin.elim0 i)
  rw [e] at h
  have hz : z = singletonUnit C := (represents h).unique ((emptyClass_rep C).map _)
  rw [hz]
  exact RealizationBE.singleton_unit C

private theorem cast_class {p q : ℤ} (e : p = q)
    {a : (C.level oneI).homology p} {b : (C.level oneI).homology q} {x : (C.level twoI).X p}
    (h : Represents (X := C.level twoI) ((inclusionIso C p).hom a) x)
    (g : IsClassOf ((inclusionIso C q).hom b) (((C.level twoI).XIsoOfEq e).hom x)) :
    HEq (homologyMap (RealizationBE.singleton C) p a) (homologyMap (RealizationBE.singleton C) q b) := by
  subst q
  have he : a = b := (inclusionIso C p).toLinearEquiv.injective (h.unique (represents g))
  rw [he]

private theorem product_class (a b : ℕ)
    {u : (C.level oneI).homology a} {v : (C.level oneI).homology b}
    {x : (C.level oneI).X a} {y : (C.level oneI).X b}
    (hx : IsClassOf u x) (hy : IsClassOf v y)
    {z : (C.level oneI).homology (↑(a+b : ℕ))}
    (hz : IsClassOf (homologyMap (C.rename (I := oneI) (J := twoI) Function.Embedding.inl)
      (↑(a+b : ℕ)) z) (((C.level twoI).XIsoOfEq (Nat.cast_add a b).symm).hom
        (C.mul oneI oneI a b x y))) :
    HEq ((realizationBEAlgebra C).product a b (homologyMap (RealizationBE.singleton C) a u)
        (homologyMap (RealizationBE.singleton C) b v))
      (homologyMap (RealizationBE.singleton C) (↑(a+b : ℕ)) z) := by
  rw [← RealizationBE.singleton_product]
  apply cast_class C (Nat.cast_add a b).symm (x := C.mul oneI oneI a b x y)
  · rw [singletonProduct_spec]
    exact mul_rep C oneI oneI a b (represents hx) (represents hy)
  · rw [singletonInclusion]
    exact hz

/-- Transport the precise representative-level assertion of the relative
comparison through the inclusion used to define the cohomology comparison. -/
theorem wedge_of_singleton (E : Sm) (c : Q.obj (C.level oneI) ≅ Q.obj DR(E))
    (f : Q.obj (realizationBEAlgebra C).X ⟶ Q.obj DR(E)) (h : Q.map (RealizationBE.singleton C) ≫ f = c.hom)
    (hc : RespectsProducts E C c) : WedgeComparison E (realizationBEAlgebra C) f := by
  have eq (n : ℤ) (x : (C.level oneI).homology n) :
      onClasses f n (homologyMap (RealizationBE.singleton C) n x) = onClasses c.hom n x :=
    ConcreteCategory.congr_hom ((onClasses_pre (RealizationBE.singleton C) f n).trans (by rw [h])) x
  obtain ⟨⟨z, w, hz, hw, he⟩, hm⟩ := hc
  constructor
  · rw [← unit_class C hz, eq]
    exact (show onClasses c.hom 0 z = w from he).symm ▸ hw
  intro a b x y ω η hx hy
  have hs (n : ℤ) : Function.Surjective (homologyMap (RealizationBE.singleton C) n) :=
    ((singletonBEGraded C).iso n).toLinearEquiv.surjective
  obtain ⟨u,rfl⟩ := hs a x
  obtain ⟨v,rfl⟩ := hs b y
  rw [eq] at hx hy
  obtain ⟨x,hx'⟩ := has_rep u
  obtain ⟨y,hy'⟩ := has_rep v
  obtain ⟨z, _, hz, rfl, w, hw, he⟩ := hm a b x y ω η u v hx' hy' ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
  refine ⟨_, product_class C a b hx' hy' hz, ?_⟩
  rw [eq]
  exact (show onClasses c.hom (↑(a+b : ℕ)) z = w from he).symm ▸ hw

end Transfer
end Masullo.Complete.Relative.BERealization
