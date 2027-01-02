module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_KFlat
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution

/-!
# Homogeneous elements and the scalar tensorator

Paper: Complete I.1.6.4.3, p. 46. Extension takes a homogeneous element
to its tensor with one. This is compatible with the total tensor product
and the unit object, without restrictions on the degrees.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory HomologicalComplex InjectionBar
open scoped MonObj TensorProduct
attribute [local instance] CochainComplex.symmetricCategory modAdditive
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R S : CommRingCat.{0}} (φ : R →+* S)
local notation "E" => (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "L" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
variable {X Y : CochainComplex (ModuleCat.{0} R) ℤ}

/-- The image of a homogeneous element under the chain level unit. -/
@[expose] def pure (x : Element (R := R) X) : Element (R := S) ((L).obj X) :=
  letI := φ.toAlgebra
  ⟨x.deg, (1 : S) ⊗ₜ[R] x.val⟩

theorem pure_map (f : X ⟶ Y) (x : Element X) :
    (pure φ x).map ((L).map f) = pure φ (x.map f) := rfl

theorem pure_generates {I : Type} {x : I → Element (R := R) X} (h : Element.Generates x) :
    Element.Generates (fun i => pure φ (x i)) := by
  intro M f g he n
  let a := ModuleCat.extendRestrictScalarsAdj.{0,0,0} φ
  apply (a.homEquiv (X.X n) (M n)).injective
  exact h (fun n => (ModuleCat.restrictScalars φ).obj (M n))
    (fun n => a.homEquiv (X.X n) (M n) (f n))
    (fun n => a.homEquiv (X.X n) (M n) (g n)) he n

theorem pure_one :
    (Element.one S).map (Functor.LaxMonoidal.ε L) = pure φ (Element.one R) := by
  have h : (Functor.LaxMonoidal.ε L).f 0 = Functor.LaxMonoidal.ε (E) := by
    have e := Functor.mapHomologicalComplexUnitIso_hom_f_zero (c := ComplexShape.up ℤ) (E)
    change (Functor.LaxMonoidal.ε L).f 0 ≫ (E).map (𝟙 (𝟙_ (ModuleCat.{0} R))) =
      𝟙 (𝟙_ (ModuleCat.{0} S)) ≫ Functor.LaxMonoidal.ε (E) at e
    erw [(E).map_id (𝟙_ (ModuleCat.{0} R))] at e
    exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))
  let := φ.toAlgebra
  have h₀ : (Functor.LaxMonoidal.ε (E)) (1 : S) = (1 : S) ⊗ₜ[R] (1 : R) := rfl
  change (Element.mk 0 ((Functor.LaxMonoidal.ε L).f 0 (1 : S)) :
    Element (R := S) ((L).obj (𝟙_ (Ch R)))) = _
  erw [h, h₀]
  rfl

private theorem pure_pair_module (M N : ModuleCat.{0} R) (x : M) (y : N) :
    letI := φ.toAlgebra
    Functor.LaxMonoidal.μ (E) M N (((1 : S) ⊗ₜ[R] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y)) =
      (1 : S) ⊗ₜ[R] (x ⊗ₜ[R] y) := by
  let := φ.toAlgebra
  exact ConcreteCategory.congr_hom (Functor.Monoidal.δ_μ (E) M N)
    ((1 : S) ⊗ₜ[R] (x ⊗ₜ[R] y))

theorem pure_pair (x : Element X) (y : Element Y) :
    ((pure φ x).pair (pure φ y)).map (Functor.LaxMonoidal.μ (L) X Y) =
      pure φ (x.pair y) := by
  let := φ.toAlgebra
  have h := Functor.ι_mapHomologicalComplexTensorator_hom (E) X Y x.deg y.deg _ rfl
  let t := ((1 : S) ⊗ₜ[R] x.val) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y.val)
  have e := ConcreteCategory.congr_hom h t
  have w := congrArg (fun z => (E).map (ιTensorObj X Y x.deg y.deg _ rfl) z)
    (pure_pair_module φ (X.X x.deg) (Y.X y.deg) x.val y.val)
  exact congrArg (Element.mk (x.deg + y.deg)) (e.trans w)

open DiscreteResolution

/-- Extension commutes with placing an ordinary module in degree zero. -/
@[expose] def pureZero (M : ModuleCat.{0} R) :
    (L).obj ((degreeZero R).obj M) ≅ (degreeZero S).obj ((E).obj M) :=
  Functor.mapHomologicalComplexSingleIso (E) 0 M

theorem pureZero_basis {M : ModuleCat.{0} R} (x : M) :
    let := φ.toAlgebra
    (pure φ (basis x)).map (pureZero φ M).hom =
      basis (R := S) (M := (E).obj M) ((1 : S) ⊗ₜ[R] x) := by
  have h := Functor.mapHomologicalComplexSingleIso_hom_f_self
    (c := ComplexShape.up ℤ) (E) 0 M
  change (pureZero φ M).hom.f 0 = (E).map (𝟙 M) ≫ 𝟙 ((E).obj M) at h
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  let := φ.toAlgebra
  exact congrArg (Element.mk 0) (ConcreteCategory.congr_hom h ((1 : S) ⊗ₜ[R] x))

end Masullo.Complete.EInfinity.AlgebraScalar
