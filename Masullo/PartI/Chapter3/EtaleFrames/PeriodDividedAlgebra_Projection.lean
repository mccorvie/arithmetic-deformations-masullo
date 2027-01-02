module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Preimage

/-!
# The second projection from an inverse image

Paper: Complete I.3.5.3.1, pp. 102–103. When the inclusion is degreewise injective the inverse image has a unique strict map to the chosen subalgebra.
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

theorem column_exists (h : ∀ i, Function.Injective (v.map.f i).hom) (i : ℤ) :
    ∃ l : term f v i →ₗ[R] B.X.X i, ∀ x,
      (v.map.f i).hom (l x) = (f.map.f i).hom x.val := by
  let e := LinearEquiv.ofInjective (v.map.f i).hom (h i)
  let u := ((f.map.f i).hom.comp (term f v i).subtype).codRestrict
    (LinearMap.range (v.map.f i).hom) (fun x => x.property)
  exact ⟨e.symm.toLinearMap.comp u, fun x => congrArg Subtype.val (e.apply_symm_apply (u x))⟩

/-- Degreewise projection, defined on the full preimage. -/
def column (h : ∀ i, Function.Injective (v.map.f i).hom) (i : ℤ) : term f v i →ₗ[R] B.X.X i := (column_exists f v h i).choose

theorem column_apply (h : ∀ i, Function.Injective (v.map.f i).hom) (i : ℤ) (x : term f v i) :
    (v.map.f i).hom (column f v h i x) = (f.map.f i).hom x.val :=
  (column_exists f v h i).choose_spec x

@[expose] def projection (h : ∀ i, Function.Injective (v.map.f i).hom) : complex f v ⟶ B.X where
  f i := ModuleCat.ofHom (column f v h i)
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => h j ?_)
    refine (ConcreteCategory.congr_hom (v.map.comm i j).symm (column f v h i x)).trans ?_
    refine (congrArg (T.X.d i j).hom (column_apply f v h i x)).trans ?_
    refine (ConcreteCategory.congr_hom (f.map.comm i j) x.val).trans ?_
    exact (column_apply f v h j (((complex f v).d i j).hom x)).symm

/-- The unique algebra map into the subalgebra over the given ambient map. -/
@[expose] def snd (h : ∀ i, Function.Injective (v.map.f i).hom) : algebra f v ⟶ B where
  map := projection f v h
  action p a x := by
    apply h
    refine (column_apply f v h _ _).trans ?_
    refine (f.action p a (fun i => (x i).val)).trans ?_
    refine Eq.trans ?_ (v.action p a (fun i => column f v h (p i) (x i))).symm
    exact congrArg (T.act p a) (funext fun i => (column_apply f v h (p i) (x i)).symm)

theorem square (h : ∀ i, Function.Injective (v.map.f i).hom) : snd f v h ≫ v = fst f v ≫ f := by
  apply BEAlgebra.Hom.ext
  apply HomologicalComplex.hom_ext
  exact fun i => ModuleCat.hom_ext (LinearMap.ext (column_apply f v h i))

theorem cancel_right {U : BEAlgebra R} {a b : U ⟶ B}
    (he : a ≫ v = b ≫ v) (hv : ∀ i, Function.Injective (v.map.f i).hom) : a = b := by
  apply BEAlgebra.Hom.ext
  apply HomologicalComplex.hom_ext
  intro i
  refine ModuleCat.hom_ext (LinearMap.ext fun x => hv i ?_)
  exact congrArg (fun k : U ⟶ T => (k.map.f i).hom x) he

theorem cancel_left {U : BEAlgebra R} {a b : U ⟶ algebra f v}
    (he : a ≫ fst f v = b ≫ fst f v) : a = b :=
  cancel_right _ he (embedding f v).inj

end Preimage

end Masullo.Complete.EInfinity.BEDecalage
