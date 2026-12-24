module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Strict
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint

/-! # Strict commutative K-flat algebras as Barratt–Eccles algebras -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory HomologicalComplex InjectionBar External
open scoped TensorProduct MonObj
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

namespace StrictBE
section
open scoped Mixed

private theorem koszul (X Y : Ch) :
    (CochainComplex.koszulBraiding X Y).hom = (β_ X Y).hom := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro p q e
  rw [CochainComplex.ιTensorObj_koszulBraiding, Mixed.ι_braiding, Units.smul_def]

-- Fix the source instance to the one used by strictQuasiIso.
local instance (priority := high) flatBraided :
    BraidedCategory (ObjectProperty.FullSubcategory (flatCochains R)) :=
  (flatCochainsSymmetry R).toBraidedCategory

/-- The K-flat inclusion preserves the sign braiding on the nose. -/
@[instance_reducible] def braidedInclusion : (flatCochains R).ι.LaxBraided where
  braided X Y := by
    rw [ObjectProperty.ι_μ, ObjectProperty.ι_μ, Category.id_comp, Category.comp_id]
    exact koszul R X.obj Y.obj

/-- Inclusion of strict commutative monoids, keeping the same cochains. -/
@[expose] def ambient : CommMon Flat ⥤ CommMon Ch :=
  letI := braidedInclusion R
  (flatCochains R).ι.mapCommMon

theorem ambient_one (A : CommMon Flat) :
    η[((ambient R).obj A).X] = η[A.X].hom := by
  exact Category.id_comp η[A.X].hom

theorem ambient_mul (A : CommMon Flat) :
    μ[((ambient R).obj A).X] = μ[A.X].hom := by
  exact Category.id_comp μ[A.X].hom

end
end StrictBE

/-- Paper: Complete I.1.6.4.3, p. 46. Restriction of strict algebras along
the Barratt–Eccles augmentation with no assumption on the characteristic. -/
@[expose] def strictToBE : CommMon Flat ⥤ BEAlgebra R :=
  StrictBE.ambient R ⋙ StrictBE.restrict R

theorem strictToBE_X (A : CommMon Flat) : ((strictToBE R).obj A).X = A.X.obj := rfl

theorem strictToBE_map {A B : CommMon Flat} (f : A ⟶ B) :
    (BEAlgebra.forget R).map ((strictToBE R).map f) = f.hom.hom.hom := rfl

/-- Preservation and reflection of the designated quasi-isomorphisms. -/
theorem strictToBE_quasiIso_iff {A B : CommMon Flat} (f : A ⟶ B) :
    BEQuasiIso R ((strictToBE R).map f) ↔ strictQuasiIso R f := Iff.rfl

variable (A : CommMon (ObjectProperty.FullSubcategory (flatCochains R)))
local notation "K" => ObjectProperty.FullSubcategory.obj (CommMon.X A)
local notation "B₀" => Functor.obj (strictToBE R) A

theorem strictToBE_one : (B₀).one = η[A.X].hom.f 0 (1 : R) := by
  refine (StrictBE.algebra_one ((StrictBE.ambient R).obj A)).trans ?_
  rw [StrictBE.ambient_one]
  rfl

theorem strictToBE_mul (p q : ℤ) (x : (K).X p) (y : (K).X q) :
    (B₀).mul p q x y = μ[A.X].hom.f (p+q) (ιTensorObj K K p q _ rfl (x ⊗ₜ[R] y)) := by
  refine (StrictBE.algebra_mul ((StrictBE.ambient R).obj A) p q x y).trans ?_
  rw [StrictBE.ambient_mul]
  rfl

/-- The graded unit is represented by the original strict unit. -/
theorem strictToBE_graded_one :
    Represents (X := K) (B₀).graded.one (η[A.X].hom.f 0 (1 : R)) := by
  rw [← strictToBE_one]
  exact BEAlgebra.unit_rep _

/-- For every choice of cycle representatives the original strict product
represents the product in the graded cohomology algebra. -/
theorem strictToBE_graded_mul (p q : ℤ) {a : (K).homology p} {b : (K).homology q}
    {x y} (hx : Represents (X := K) a x) (hy : Represents (X := K) b y) :
    Represents (X := K) ((B₀).graded.mul p q a b)
      (μ[A.X].hom.f (p+q) (ιTensorObj K K p q _ rfl (x ⊗ₜ[R] y))) := by
  rw [← strictToBE_mul]
  exact BEAlgebra.product_rep _ _ _ hx hy

section
variable {A} {B : CommMon (ObjectProperty.FullSubcategory (flatCochains R))}
  (f : (strictToBE R).obj A ⟶ (strictToBE R).obj B)

private theorem preserves_unit :
    η[A.X].hom ≫ f.map = η[B.X].hom := by
  apply (Element.Generates.unit R).ext
  intro _
  have h := BEAlgebra.Hom.one f
  rw [strictToBE_one, strictToBE_one] at h
  exact congrArg (Element.mk 0) h

private theorem preserves_product :
    μ[A.X].hom ≫ f.map = (f.map ⊗ₘ f.map) ≫ μ[B.X].hom := by
  apply Element.tensor_ext (R := R) (X := A.X.obj) (Y := A.X.obj)
  intro x y
  have h := BEAlgebra.Hom.mul f x.deg y.deg x.val y.val
  erw [strictToBE_mul, strictToBE_mul] at h
  erw [Element.map_comp, Element.map_comp, Element.tensor]
  exact congrArg (Element.mk _) h

private def liftStrict : A ⟶ B :=
  let g : A.X ⟶ B.X := ObjectProperty.homMk f.map
  have hg : IsMonHom g := {
    one_hom := InducedCategory.hom_ext (preserves_unit R f)
    mul_hom := InducedCategory.hom_ext (preserves_product R f) }
  CommMon.homMk (Mon.Hom.mk g (isMonHom_hom := hg))

end

/-- Commuting with every operation already implies preservation of the two
strict structure maps, so restriction of scalars is fully faithful. -/
def strictToBE_fullyFaithful : (strictToBE R).FullyFaithful where
  preimage f := liftStrict R f
  map_preimage _ := BEAlgebra.Hom.ext rfl
  preimage_map _ := CommMon.hom_ext _ _ (InducedCategory.hom_ext rfl)

end Masullo.Complete.EInfinity
