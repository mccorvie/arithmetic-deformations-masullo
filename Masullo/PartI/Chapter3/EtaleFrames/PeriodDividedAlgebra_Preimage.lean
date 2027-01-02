module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Embedding

/-!
# The inverse image of a strict subalgebra

Paper: Complete I.3.5.3.1, pp. 102–103. Work with the actual inverse image on cochains. Every operation restricts, including arity zero, with no regularity requirement on the source.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

namespace Preimage
variable {A B T : BEAlgebra R} (f : A ⟶ T) (v : B ⟶ T)

/-- The degreewise preimage of the range. -/
@[expose] def term (i : ℤ) : Submodule R (A.X.X i) :=
  (LinearMap.range (v.map.f i).hom).comap (f.map.f i).hom

theorem mem (i : ℤ) (x : A.X.X i) :
    x ∈ term f v i ↔ ∃ y, (v.map.f i).hom y = (f.map.f i).hom x := Iff.rfl

theorem d_mem (i j : ℤ) (x : term f v i) : (A.X.d i j).hom x.val ∈ term f v j := by
  obtain ⟨y,hy⟩ := (mem f v i _).mp x.property
  refine ⟨(B.X.d i j).hom y, ?_⟩
  exact (ConcreteCategory.congr_hom (v.map.comm i j).symm y).trans
    ((congrArg (T.X.d i j).hom hy).trans (ConcreteCategory.congr_hom (f.map.comm i j) x.val))

/-- The subcomplex with its inherited differential. -/
@[expose] def complex : CochainComplex (ModuleCat.{0} R) ℤ where
  X i := ModuleCat.of R (term f v i)
  d i j := ModuleCat.ofHom (((A.X.d i j).hom.comp (term f v i).subtype).codRestrict _
    (d_mem f v i j))
  shape i j h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (A.X.shape i j h) x.val
  d_comp_d' i j k _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (A.X.d_comp_d i j k) x.val

/-- The inclusion on cochains. -/
@[expose] def inclusion : complex f v ⟶ A.X where
  f i := ModuleCat.ofHom (term f v i).subtype
  comm' _ _ _ := rfl

theorem act_mem (p : Fin r → ℤ) (a : ((BE R).obj r).X n) (x : ∀ i, term f v (p i)) :
    A.act p a (fun i => (x i).val) ∈ term f v ((∑ i, p i) - n) := by
  choose y hy using fun i => (mem f v _ _).mp (x i).property
  refine ⟨B.act p a y, ?_⟩
  exact (v.action p a y).trans ((congrArg (T.act p a) (funext hy)).trans
    (f.action p a (fun i => (x i).val)).symm)

theorem mul_mem (p q : ℤ) (x : term f v p) (y : term f v q) :
    A.mul p q x.val y.val ∈ term f v (p+q) := by
  obtain ⟨z,hz⟩ := (mem f v p _).mp x.property
  obtain ⟨w,hw⟩ := (mem f v q _).mp y.property
  refine ⟨B.mul p q z w, ?_⟩
  exact (v.mul p q z w).trans ((congrArg₂ (fun a b => T.mul p q a b) hz hw).trans
    (f.mul p q x.val y.val).symm)

@[expose] def operations : BEOperations R where
  X := complex f v
  act p :=
    { toFun a := ((A.act p a).compLinearMap (fun i => (term f v (p i)).subtype)).codRestrict _
        (act_mem f v p a)
      map_add' a b := MultilinearMap.ext fun x => Subtype.ext (by
        exact DFunLike.congr_fun (map_add (A.act p) a b) (fun i => (x i).val))
      map_smul' t a := MultilinearMap.ext fun x => Subtype.ext (by
        exact DFunLike.congr_fun (map_smul (A.act p) t a) (fun i => (x i).val)) }
  mul p q :=
    { toFun x := (((A.mul p q x.val).comp (term f v q).subtype)).codRestrict _
        (mul_mem f v p q x)
      map_add' x y := LinearMap.ext fun z => Subtype.ext
        (DFunLike.congr_fun (map_add (A.mul p q) x.val y.val) z.val)
      map_smul' t x := LinearMap.ext fun y => Subtype.ext
        (DFunLike.congr_fun (map_smul (A.mul p q) t x.val) y.val) }
  one := ⟨A.one, B.one, v.one.trans f.one.symm⟩

@[expose] def embedding : ActionEmbedding (operations f v) A where
  map := inclusion f v
  inj _ := Subtype.val_injective
  act _ _ _ := rfl
  one := rfl
  mul _ _ _ _ := rfl

/-- The inverse image algebra inherits every operation by restriction. -/
@[expose] def algebra : BEAlgebra R :=
  ⟨operations f v, (embedding f v).laws⟩

@[expose] def fst : algebra f v ⟶ A where
  map := inclusion f v
  action _ _ _ := rfl

end Preimage

end Masullo.Complete.EInfinity.BEDecalage
