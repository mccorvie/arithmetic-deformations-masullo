module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Multiplication on the cohomology of a positive fibrant ℐ-algebra

The external product has target indexed by a disjoint union. We first
descend it to cohomology there, then invert the map from the singleton.
In particular no map of complexes going backwards along an injection is
required.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

namespace External

variable {R : CommRingCat.{0}}

section Representatives

variable {X Y : CochainComplex (ModuleCat.{0} R) ℤ} {i : ℤ}

/-- A homogeneous representative of a cohomology class. -/
@[expose] def Represents (a : X.homology i) (x : X.X i) : Prop :=
  X.homologyι i a = X.pOpcycles i x

theorem exists_rep (a : X.homology i) : ∃ x, Represents (X := X) a x := by
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective (X.pOpcycles i)).mp inferInstance
    (X.homologyι i a)
  exact ⟨x, hx.symm⟩

theorem rep_iff (x : X.X i) :
    (∃ a, Represents (X := X) a x) ↔ X.d i (i+1) x = 0 := by
  let t := ShortComplex.mk _ _ (X.homologyι_comp_fromOpcycles i (i+1))
  have ht : t.Exact := t.exact_of_f_is_kernel
    (X.homologyIsKernel i (i+1) (ComplexShape.next_eq' _ rfl))
  have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht
  refine (e (X.pOpcycles i x)).symm.trans ?_
  change X.fromOpcycles i (i+1) (X.pOpcycles i x) = 0 ↔ _
  rw [← ModuleCat.comp_apply, p_fromOpcycles]

theorem Represents.closed {a : X.homology i} {x : X.X i} (h : Represents (X := X) a x) :
    X.d i (i+1) x = 0 := (rep_iff x).mp ⟨a,h⟩

theorem Represents.map {a : X.homology i} {x : X.X i} (h : Represents (X := X) a x)
    (f : X ⟶ Y) : Represents (X := Y) (homologyMap f i a) (f.f i x) :=
  (ConcreteCategory.congr_hom (homologyι_naturality f i) a).trans
    ((congrArg (opcyclesMap f i).hom h).trans (ConcreteCategory.congr_hom (p_opcyclesMap f i) x))

theorem Represents.unique {a b : X.homology i} {x : X.X i} (h : Represents (X := X) a x)
    (k : Represents (X := X) b x) : a = b :=
  (ModuleCat.mono_iff_injective (X.homologyι i)).mp inferInstance (Eq.trans h (Eq.symm k))

theorem Represents.add {a b : X.homology i} {x y : X.X i} (h : Represents (X := X) a x)
    (k : Represents (X := X) b y) : Represents (X := X) (a+b) (x+y) := by
  unfold Represents at *
  rw [map_add, map_add, h, k]

theorem Represents.smul {a : X.homology i} {x : X.X i} (h : Represents (X := X) a x)
    (c : R) : Represents (X := X) (c • a) (c • x) := by
  unfold Represents at *
  rw [map_smul, map_smul, h]

private theorem boundary (x : X.X (i+1)) (hx : X.pOpcycles (i+1) x = 0) :
    ∃ y : X.X i, X.d i (i+1) y = x := by
  let t := ShortComplex.mk _ _ (X.d_pOpcycles i (i+1))
  have ht : t.Exact := t.exact_of_g_is_cokernel
    (X.opcyclesIsCokernel i (i+1) (ComplexShape.prev_eq' _ rfl))
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht x).mp hx

private theorem cast_boundary {j : ℤ} (h : i = j) (x : X.X i)
    (hx : X.pOpcycles j ((X.XIsoOfEq h).hom x) = 0) : X.pOpcycles i x = 0 := by
  subst j
  exact hx

end Representatives

variable (A : ChainAlgebra R) {B : ChainAlgebra R} (I J : FintypeCat.{0}) (p q : ℤ)

local notation "IJ" => FintypeCat.of (Sum I J)
local notation "XI" => InjectionDiagram.level (ExternalProduct.toInjectionDiagram
  (ChainAlgebra.toExternalProduct A)) I
local notation "Y" => InjectionDiagram.level (ExternalProduct.toInjectionDiagram
  (ChainAlgebra.toExternalProduct A)) J
local notation "Z" => InjectionDiagram.level (ExternalProduct.toInjectionDiagram
  (ChainAlgebra.toExternalProduct A)) IJ

section

private theorem left_zero (x : (XI).X p) (y : (Y).X q) (hx : (XI).pOpcycles p x = 0)
    (hy : (Y).d q (q+1) y = 0) : (Z).pOpcycles (p+q) (A.mul I J p q x y) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p-1, by omega⟩
  obtain ⟨u,rfl⟩ := boundary x hx
  apply cast_boundary (X := Z) (show i+1+q = i+q+1 by omega)
  have hl := A.laws.leibniz I J i q u y
  rw [hy, map_zero, map_zero, smul_zero, add_zero] at hl
  rw [← hl, ← ModuleCat.comp_apply, d_pOpcycles]
  rfl

private theorem right_zero (x : (XI).X p) (y : (Y).X q) (hx : (XI).d p (p+1) x = 0)
    (hy : (Y).pOpcycles q y = 0) : (Z).pOpcycles (p+q) (A.mul I J p q x y) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q-1, by omega⟩
  obtain ⟨v,rfl⟩ := boundary y hy
  apply cast_boundary (X := Z) (show p+(j+1) = p+j+1 by omega)
  have hl := A.laws.leibniz I J p j x v
  rw [hx, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hl
  have e := ConcreteCategory.congr_hom ((Z).d_pOpcycles (p+j) (p+j+1)) (A.mul I J p j x v)
  rw [ModuleCat.comp_apply, hl, map_zsmul] at e
  split at e <;> simpa using e

private theorem exists_mul (a : (XI).homology p) (b : (Y).homology q) :
    ∃ c : (Z).homology (p+q), ∀ x y, Represents (X := XI) a x → Represents (X := Y) b y →
      Represents (X := Z) c (A.mul I J p q x y) := by
  obtain ⟨x, hx⟩ := exists_rep a
  obtain ⟨y, hy⟩ := exists_rep b
  have hc : (Z).d (p+q) (p+q+1) (A.mul I J p q x y) = 0 := by
    rw [A.laws.leibniz, hx.closed, hy.closed]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  obtain ⟨c, h⟩ := (rep_iff _).mpr hc
  refine ⟨c, fun z w hz hw ↦ Eq.trans h ?_⟩
  have l := left_zero A I J p q (x-z) w
    (by rw [map_sub, ← show _ = _ from hx, ← show _ = _ from hz, sub_self]) hw.closed
  have r := right_zero A I J p q x (y-w) hx.closed
    (by rw [map_sub, ← show _ = _ from hy, ← show _ = _ from hw, sub_self])
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at l r
  exact r.trans l

end


/-- The bilinear external multiplication of cohomology classes, for all
integer degrees and all finite indexing sets. -/
def mul : (XI).homology p →ₗ[R] (Y).homology q →ₗ[R] (Z).homology (p+q) := by
  let f := fun a b ↦ (exists_mul A I J p q a b).choose
  have hf (a : (XI).homology p) (b : (Y).homology q)
      {x y} (hx : Represents (X := XI) a x) (hy : Represents (X := Y) b y) :
      Represents (X := Z) (f a b) (A.mul I J p q x y) :=
    (exists_mul A I J p q a b).choose_spec x y hx hy
  refine LinearMap.mk₂ R f ?_ ?_ ?_ ?_
  · intro a a' b
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨x',hx'⟩ := exists_rep a'
    obtain ⟨y,hy⟩ := exists_rep b
    apply (hf _ _ (hx.add hx') hy).unique
    rw [map_add, LinearMap.add_apply]
    exact (hf _ _ hx hy).add (hf _ _ hx' hy)
  · intro c a b
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨y,hy⟩ := exists_rep b
    apply (hf _ _ (hx.smul c) hy).unique
    rw [map_smul, LinearMap.smul_apply]
    exact (hf _ _ hx hy).smul c
  · intro a b b'
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨y,hy⟩ := exists_rep b
    obtain ⟨y',hy'⟩ := exists_rep b'
    apply (hf _ _ hx (hy.add hy')).unique
    rw [map_add]
    exact (hf _ _ hx hy).add (hf _ _ hx hy')
  · intro c a b
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨y,hy⟩ := exists_rep b
    apply (hf _ _ hx (hy.smul c)).unique
    rw [map_smul]
    exact (hf _ _ hx hy).smul c

theorem mul_rep {a : (XI).homology p} {b : (Y).homology q} {x y}
    (hx : Represents (X := XI) a x) (hy : Represents (X := Y) b y) :
    Represents (X := Z) (mul A I J p q a b) (A.mul I J p q x y) :=
  (exists_mul A I J p q a b).choose_spec x y hx hy

theorem mul_natural (f : A ⟶ B) (a : (XI).homology p) (b : (Y).homology q) :
    homologyMap (f.app IJ) (p+q) (mul A I J p q a b) =
      mul B I J p q (homologyMap (f.app I) p a) (homologyMap (f.app J) q b) := by
  obtain ⟨x,hx⟩ := exists_rep a
  obtain ⟨y,hy⟩ := exists_rep b
  apply ((mul_rep A I J p q hx hy).map (f.app IJ)).unique
  rw [f.mul]
  exact mul_rep B I J p q (hx.map _) (hy.map _)

local notation "pt" => FintypeCat.of (Fin 1)
local notation "two" => FintypeCat.of (Fin 1 ⊕ Fin 1)

/-- Invert the positive structure map on cohomology. -/
def inclusionIso : (A.level pt).homology p ≅ (A.level two).homology p :=
  let u : pt ↪ two := Function.Embedding.inl
  letI := A.positive (I := pt) (J := two) u ⟨0⟩
  asIso (homologyMap (A.rename (I := pt) (J := two) u) p)

theorem inclusionIso_natural (f : A ⟶ B) :
    (inclusionIso A p).hom ≫ homologyMap (f.app two) p =
      homologyMap (f.app pt) p ≫ (inclusionIso B p).hom := by
  let u : pt ↪ two := Function.Embedding.inl
  have h := congrArg (fun g ↦ homologyMap g p) (f.natural (I := pt) (J := two) u)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact h

/-- Internal product on singleton cohomology, with no choice of a
chain-level inverse. -/
@[expose] def singletonProduct :
    (A.level pt).homology p →ₗ[R] (A.level pt).homology q →ₗ[R] (A.level pt).homology (p+q) :=
  (mul A pt pt p q).compr₂ (inclusionIso A (p+q)).inv.hom

theorem singletonProduct_spec (a : (A.level pt).homology p) (b : (A.level pt).homology q) :
    (inclusionIso A (p+q)).hom (singletonProduct A p q a b) = mul A pt pt p q a b :=
  (inclusionIso A (p+q)).inv_hom_id_apply _

theorem singletonProduct_natural (f : A ⟶ B)
    (a : (A.level pt).homology p) (b : (A.level pt).homology q) :
    homologyMap (f.app pt) (p+q) (singletonProduct A p q a b) =
      singletonProduct B p q (homologyMap (f.app pt) p a) (homologyMap (f.app pt) q b) := by
  apply (ModuleCat.mono_iff_injective (inclusionIso B (p+q)).hom).mp inferInstance
  rw [← ModuleCat.comp_apply, ← inclusionIso_natural, ModuleCat.comp_apply,
    singletonProduct_spec, singletonProduct_spec]
  exact mul_natural A pt pt p q f a b


/-- All injections give the same map on cohomology. After adjoining a
point they agree on that point, and both inclusions of the point and
of the old target become invertible on cohomology. -/
theorem rename_independent (u v : I ↪ J) :
    homologyMap (A.rename (I := I) (J := J) u) p =
      homologyMap (A.rename (I := I) (J := J) v) p := by
  let I' := FintypeCat.of (Sum I (Fin 1))
  let J' := FintypeCat.of (Sum J (Fin 1))
  let L : I ↪ I' := Function.Embedding.inl
  let T : pt ↪ I' := Function.Embedding.inr
  let j : J ↪ J' := Function.Embedding.inl
  let m (w : I ↪ J) : I' ↪ J' := w.sumMap (Function.Embedding.refl (Fin 1))
  have hm : homologyMap (A.rename (I := I') (J := J') (m u)) p =
      homologyMap (A.rename (I := I') (J := J') (m v)) p := by
    have := A.positive (I := pt) (J := I') T ⟨0⟩
    rw [← cancel_epi (homologyMap (A.rename (I := pt) (J := I') T) p),
      ← homologyMap_comp, ← homologyMap_comp, ← A.rename_comp, ← A.rename_comp]
    congr 2
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [show u = v from Function.Embedding.ext fun i ↦ isEmptyElim (u i)]
  have := A.positive (I := J) (J := J') j hJ
  have step (w : I ↪ J) :
      homologyMap (A.rename (I := I) (J := J) w) p ≫
        homologyMap (A.rename (I := J) (J := J') j) p =
      homologyMap (A.rename (I := I) (J := I') L) p ≫
        homologyMap (A.rename (I := I') (J := J') (m w)) p := by
    rw [← homologyMap_comp, ← homologyMap_comp, ← A.rename_comp, ← A.rename_comp]
    congr 2
  rw [← cancel_mono (homologyMap (A.rename (I := J) (J := J') j) p), step, step, hm]

section Laws

local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "H" i => ModuleCat.carrier (HomologicalComplex.homology (InjectionDiagram.level
  (ExternalProduct.toInjectionDiagram (ChainAlgebra.toExternalProduct A)) pt) i)

/-- Unit class before changing index from the empty set to a point. -/
def emptyClass : (A.level emptyI).homology 0 :=
  ((rep_iff A.unit).mpr A.laws.unit_closed).choose

theorem emptyClass_rep : Represents (X := A.level emptyI) (emptyClass A) A.unit :=
  ((rep_iff A.unit).mpr A.laws.unit_closed).choose_spec

/-- The unit on the singleton is obtained by extension along the unique
injection of the empty set. -/
@[expose] def singletonUnit : H 0 :=
  homologyMap (A.rename (I := emptyI) (J := pt) Function.Embedding.ofIsEmpty) 0 (emptyClass A)

section

variable {A I J p q}

/-- A representative at a positive level of a class at the singleton. -/
private def AtLevel (a : H p) (x : (A.level I).X p) : Prop :=
  ∃ u : pt ↪ I, Represents (X := A.level I) (homologyMap (A.rename (I := pt) (J := I) u) p a) x

private theorem initial {a : H p} {x} (h : Represents (X := A.level pt) a x) :
    AtLevel (A := A) (I := pt) a x := by
  refine ⟨Function.Embedding.refl _, ?_⟩
  rw [A.rename_id, homologyMap_id]
  exact h

private theorem AtLevel.map {a : H p} {x : (A.level I).X p} (h : AtLevel (A := A) a x)
    (u : I ↪ J) : AtLevel (A := A) a ((A.rename (I := I) (J := J) u).f p x) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v.trans u, ?_⟩
  rw [A.rename_comp, homologyMap_comp]
  exact hv.map _

private theorem AtLevel.mul {a : H p} {b : H q} {x : (A.level I).X p} {y : (A.level J).X q}
    (hx : AtLevel (A := A) a x) (hy : AtLevel (A := A) b y) :
    AtLevel (A := A) (singletonProduct A p q a b) (A.mul I J p q x y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  let w : pt ↪ two := Function.Embedding.inl
  refine ⟨w.trans (u.sumMap v), ?_⟩
  rw [A.rename_comp, homologyMap_comp, ModuleCat.comp_apply]
  have he : homologyMap (A.rename (I := pt) (J := two) w) (p+q) (singletonProduct A p q a b) =
      External.mul A pt pt p q a b := singletonProduct_spec _ _ _ _ _
  rw [he]
  obtain ⟨s,hs⟩ := exists_rep a
  obtain ⟨t,ht⟩ := exists_rep b
  have hm := (mul_rep A pt pt p q hs ht).map (A.rename (I := two) (J := IJ) (u.sumMap v))
  rw [A.laws.natural] at hm
  have hh := mul_rep A I J p q (hs.map (A.rename u)) (ht.map (A.rename v))
  rw [hm.unique hh]
  exact mul_rep A I J p q hu hv

private theorem AtLevel.zsmul {a : H p} {x : (A.level I).X p} (h : AtLevel (A := A) a x)
    (c : ℤ) : AtLevel (A := A) (c • a) (c • x) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u, ?_⟩
  unfold Represents at *
  rw [map_zsmul, map_zsmul, map_zsmul, hu]

private theorem AtLevel.heq {a : H p} {b : H q} {x : (A.level I).X p} {y : (A.level I).X q}
    (hx : AtLevel (A := A) a x) (hy : AtLevel (A := A) b y) (h : p = q) (he : HEq x y) :
    HEq a b := by
  subst q
  obtain rfl := eq_of_heq he
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  rw [rename_independent A pt I p v u] at hv
  have := A.positive (I := pt) (J := I) u ⟨0⟩
  exact heq_of_eq ((ModuleCat.mono_iff_injective (homologyMap (A.rename u) p)).mp
    inferInstance (hu.unique hv))

end

/-- Graded commutativity after identifying positive levels in cohomology. -/
theorem singletonProduct_comm (a : H p) (b : H q) :
    HEq (singletonProduct A p q a b)
      ((if Even (p*q) then (1 : ℤ) else -1) • singletonProduct A q p b a) := by
  obtain ⟨x,hx⟩ := exists_rep a
  obtain ⟨y,hy⟩ := exists_rep b
  exact (((initial hx).mul (initial hy)).map (J := two) (Equiv.sumComm pt pt).toEmbedding).heq
    (((initial hy).mul (initial hx)).zsmul _) (add_comm p q) (A.laws.comm pt pt p q x y)

/-- Associativity with the canonical identification of the target degrees. -/
theorem singletonProduct_assoc (r : ℤ) (a : H p) (b : H q) (c : H r) :
    HEq (singletonProduct A (p+q) r (singletonProduct A p q a b) c)
      (singletonProduct A p (q+r) a (singletonProduct A q r b c)) := by
  obtain ⟨x,hx⟩ := exists_rep a
  obtain ⟨y,hy⟩ := exists_rep b
  obtain ⟨z,hz⟩ := exists_rep c
  exact ((((initial hx).mul (initial hy)).mul (initial hz)).map
    (J := FintypeCat.of (Sum pt two)) (Equiv.sumAssoc pt pt pt).toEmbedding).heq
    ((initial hx).mul ((initial hy).mul (initial hz))) (add_assoc p q r)
    (A.laws.assoc pt pt pt p q r x y z)

section

private theorem followed {i j : ℤ} (e : i = j) (u : I ↪ pt) (v : pt ↪ two) (w : I ↪ two)
    (h : u.trans v = w) (x : (A.level I).X i) (y : (A.level pt).X j)
    (he : HEq ((A.rename u).f i x) y) :
    HEq ((A.rename w).f i x) ((A.rename v).f j y) := by
  subst j w
  rw [A.rename_comp, comp_f, ModuleCat.comp_apply, eq_of_heq he]

private theorem unit_at_pt : AtLevel (A := A) (I := pt) (singletonUnit A)
    ((A.rename (I := emptyI) (J := pt) Function.Embedding.ofIsEmpty).f 0 A.unit) :=
  initial ((emptyClass_rep A).map _)

end

theorem singletonProduct_left (a : H p) :
    HEq (singletonProduct A 0 p (singletonUnit A) a) a := by
  obtain ⟨x,hx⟩ := exists_rep a
  let u : emptyI ↪ pt := Function.Embedding.ofIsEmpty
  let v : pt ↪ two := Function.Embedding.inr
  let w : pt ↪ pt := Function.Embedding.refl _
  have h : (Equiv.emptySum (Fin 0) pt).toEmbedding.trans v = u.sumMap w := by
    apply Function.Embedding.ext
    rintro (i|i)
    · exact Fin.elim0 i
    · rfl
  have he := followed A (FintypeCat.of (Sum emptyI pt)) (zero_add p)
    _ v _ h _ _ (A.laws.left_unit pt p x)
  erw [A.laws.natural (I := emptyI) (J := pt) (K := pt) (L := pt) u w] at he
  unfold w at he
  rw [A.rename_id, id_f, ModuleCat.id_apply] at he
  exact ((unit_at_pt A).mul (initial hx)).heq ((initial hx).map (J := two) v) (zero_add p) he

theorem singletonProduct_right (a : H p) :
    HEq (singletonProduct A p 0 a (singletonUnit A)) a := by
  obtain ⟨x,hx⟩ := exists_rep a
  let u : emptyI ↪ pt := Function.Embedding.ofIsEmpty
  let v : pt ↪ two := Function.Embedding.inl
  let w : pt ↪ pt := Function.Embedding.refl _
  have h : (Equiv.sumEmpty pt (Fin 0)).toEmbedding.trans v = w.sumMap u := by
    apply Function.Embedding.ext
    rintro (i|i)
    · rfl
    · exact Fin.elim0 i
  have he := followed A (FintypeCat.of (Sum pt emptyI)) (add_zero p)
    _ v _ h _ _ (A.laws.right_unit pt p x)
  erw [A.laws.natural (I := pt) (J := emptyI) (K := pt) (L := pt) w u] at he
  unfold w at he
  rw [A.rename_id, id_f, ModuleCat.id_apply] at he
  exact ((initial hx).mul (unit_at_pt A)).heq ((initial hx).map (J := two) v) (add_zero p) he

theorem singletonUnit_natural (f : A ⟶ B) :
    homologyMap (f.app pt) 0 (singletonUnit A) = singletonUnit B := by
  let u : emptyI ↪ pt := Function.Embedding.ofIsEmpty
  have hh : homologyMap (f.app emptyI) 0 (emptyClass A) = emptyClass B := by
    apply ((emptyClass_rep A).map (f.app emptyI)).unique
    rw [f.unit]
    exact emptyClass_rep B
  unfold singletonUnit
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, f.natural (I := emptyI) (J := pt) u,
    homologyMap_comp, ModuleCat.comp_apply, hh]

end Laws

end External

end Masullo.Complete.EInfinity
