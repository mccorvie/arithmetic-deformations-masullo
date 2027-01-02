module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Realization
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Elements
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Complex

/-!
# The scalar comparison for diagrams of discrete algebras

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208. The comparison
is represented by the two multiplicative augmentations into the specified
ordinary target. Only the quasi-isomorphism check uses Tor independence.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory HomologicalComplex InjectionBar DiscreteResolution
open SSet SSet.HomotopyCategory DerivedCategory OperatorDescent
open scoped MonObj TensorProduct Simplicial
attribute [local instance] modAdditive
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms
attribute [local instance] HasDerivedCategory.standard

variable {R S : CommRingCat.{0}} {J : Type 1} [Category.{0} J] (φ : R →+* S)
local notation "E" => (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "L" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ

section Koszul
open scoped Mixed

/-- The monoid of a discrete algebra, forgetting just its commutativity proof. -/
@[expose] def zeroMonoid (R : CommRingCat.{0}) : CommAlgCat.{0} R ⥤ Mon (Ch R) where
  obj A := ((discrete R).obj A).toMon
  map f := ((discrete R).map f).hom
  map_id A := congrArg (fun f => f.hom) ((discrete R).map_id A)
  map_comp f g := congrArg (fun f => f.hom) ((discrete R).map_comp f g)

end Koszul
attribute [local instance] CochainComplex.symmetricCategory

/-- Discrete algebras, with the Koszul symmetry used by the operator category. -/
@[expose] def zeroAlgebra (R : CommRingCat.{0}) : CommAlgCat.{0} R ⥤ CommMon (Ch R) where
  obj A :=
    let X := ((zeroMonoid R).obj A).X
    letI : IsCommMonObj X := ⟨by exact koszul_mul_comm ((discrete R).obj A)⟩
    ⟨X⟩
  map f := CommMon.homMk ((zeroMonoid R).map f)
  map_id A := CommMon.hom_ext _ _ (by exact congrArg (fun f => f.hom) ((zeroMonoid R).map_id A))
  map_comp f g := CommMon.hom_ext _ _ (by exact congrArg (fun f => f.hom) ((zeroMonoid R).map_comp f g))

/-- The given ring homomorphisms compute ordinary scalar extension.
The condition on the tensor isomorphism specifies it on all generators. -/
structure Ordinary (F : J ⥤ CommAlgCat.{0} R) (G : J ⥤ CommAlgCat.{0} S) where
  project (j : J) : F.obj j →+* G.obj j
  linear : F ⋙ underlying R ⋙ E ≅ G ⋙ underlying S
  unit (j : J) (x : F.obj j) :
    letI := φ.toAlgebra
    linear.hom.app j ((1 : S) ⊗ₜ[R] x) = project j x

namespace Ordinary
variable {φ} {F : J ⥤ CommAlgCat.{0} R} {G : J ⥤ CommAlgCat.{0} S}
  (a : Ordinary φ F G)

local notation "Z" T:max => DiscreteResolution.degreeZero T
local notation "D" T:max => DiscreteResolution.underlying T

/-- The tensor comparison concentrated in degree zero. -/
@[expose] def zero (j : J) :
    (L).obj (((zeroAlgebra R).obj (F.obj j)).X) ≅ ((zeroAlgebra S).obj (G.obj j)).X :=
  pureZero φ ((D R).obj (F.obj j)) ≪≫ (Z S).mapIso (a.linear.app j)

theorem zero_basis (j : J) (x : F.obj j) :
    (pure φ (basis (R := R) (M := ModuleCat.of R (F.obj j)) x)).map (a.zero j).hom =
      basis (R := S) (M := ModuleCat.of S (G.obj j)) (a.project j x) := by
  erw [zero, Iso.trans_hom, Element.map_comp, pureZero_basis, Functor.mapIso_hom, basis_map]
  exact congrArg (basis (M := ModuleCat.of S (G.obj j))) (a.unit j x)

theorem zero_one (j : J) :
    Functor.LaxMonoidal.ε (L) ≫ (L).map η[((zeroAlgebra R).obj (F.obj j)).X] ≫
      (a.zero j).hom = η[((zeroAlgebra S).obj (G.obj j)).X] := by
  apply (Element.Generates.unit S).ext
  intro _
  erw [Element.map_comp, pure_one, Element.map_comp, pure_map, discrete_one, zero_basis,
    map_one, discrete_one]

private theorem mul_of_generators {U : Ch R} {V : Ch S} (m : U ⊗ U ⟶ U) (n : V ⊗ V ⟶ V)
    (g : (L).obj U ⟶ V) {A C : Type} [Mul A] [Mul C]
    (x : A → Element (R := R) U) (y : C → Element (R := S) V) (p : A → C)
    (hx : Element.Generates x) (hm : ∀ a b, ((x a).pair (x b)).map m = x (a*b))
    (hn : ∀ c d, ((y c).pair (y d)).map n = y (c*d))
    (hg : ∀ a, (pure φ (x a)).map g = y (p a)) (hp : ∀ a b, p (a*b) = p a * p b) :
    Functor.LaxMonoidal.μ (L) U U ≫ (L).map m ≫ g = (g ⊗ₘ g) ≫ n := by
  have h := pure_generates φ hx
  apply (h.pair h).ext
  rintro ⟨u,v⟩
  dsimp only
  rw [Element.map_comp, pure_pair, Element.map_comp, pure_map, hm, hg, hp,
    Element.map_comp, Element.tensor, hg, hg, hn]

theorem zero_mul (j : J) :
    Functor.LaxMonoidal.μ (L) _ _ ≫ (L).map μ[((zeroAlgebra R).obj (F.obj j)).X] ≫
      (a.zero j).hom = ((a.zero j).hom ⊗ₘ (a.zero j).hom) ≫
        μ[((zeroAlgebra S).obj (G.obj j)).X] := by
  exact mul_of_generators (φ := φ) _ _ (a.zero j).hom
    (basis (R := R) (M := ModuleCat.of R (F.obj j)))
    (basis (R := S) (M := ModuleCat.of S (G.obj j))) (a.project j)
    basis_generates (discrete_mul (A := F.obj j)) (discrete_mul (A := G.obj j))
    (a.zero_basis j) (map_mul (a.project j))

theorem zero_natural {i j : J} (f : i ⟶ j) :
    (L).map ((zeroAlgebra R).map (F.map f)).hom.hom ≫ (a.zero j).hom =
      (a.zero i).hom ≫ ((zeroAlgebra S).map (G.map f)).hom.hom := by
  apply (pure_generates φ (basis_generates (R := R) (M := ModuleCat.of R (F.obj i)))).ext
  intro x
  erw [Element.map_comp, pure_map, discrete_map, basis_map, zero_basis, Element.map_comp,
    zero_basis, discrete_map, basis_map]
  let := φ.toAlgebra
  have h := ConcreteCategory.congr_hom (a.linear.hom.naturality f) ((1 : S) ⊗ₜ[R] x)
  apply congrArg (basis (M := ModuleCat.of S (G.obj j)))
  exact (a.unit j (F.map f x)).symm.trans (h.trans (congrArg (G.map f) (a.unit i x)))

end Ordinary

local notation "inc" T:max => Functor.mapCommMon (ObjectProperty.ι (flatCochains T))

/-- The usual polynomial resolution augmentation, in the ambient category. -/
@[expose] def toZero (R : CommRingCat.{0}) :
    resolution R ⋙ inc R ⟶ zeroAlgebra R where
  app A := CommMon.homMk (Mon.Hom.mk ((augmentation R).app A) (isMonHom_hom :=
    { one_hom := by
        change (𝟙 _ ≫ η[((resolution R).obj A).X].hom) ≫ _ = _
        erw [Category.id_comp]
        exact augmentation_one A
      mul_hom := by
        change (𝟙 _ ≫ μ[((resolution R).obj A).X].hom) ≫ _ = _
        erw [Category.id_comp]
        exact augmentation_mul A }))
  naturality A B f := CommMon.hom_ext _ _ ((augmentation R).naturality f)

namespace Ordinary
variable {φ} {F : J ⥤ CommAlgCat.{0} R} {G : J ⥤ CommAlgCat.{0} S}
  (a : Ordinary φ F G)

/-- The actual composite from the extended polynomial resolution into the target. -/
@[expose] def reduction (j : J) :
    (L).obj (((resolution R).obj (F.obj j)).X.obj) ⟶ ((zeroAlgebra S).obj (G.obj j)).X :=
  (L).map ((augmentation R).app (F.obj j)) ≫ (a.zero j).hom

theorem reduction_one (j : J) :
    Functor.LaxMonoidal.ε (L) ≫ (L).map η[((resolution R).obj (F.obj j)).X].hom ≫
      a.reduction j = η[((zeroAlgebra S).obj (G.obj j)).X] := by
  erw [reduction, ← Functor.map_comp_assoc, augmentation_one]
  exact a.zero_one j

private theorem mul_comp {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (T : C ⥤ D) [T.LaxMonoidal]
    {X Y : C} {Z : D} (x : X ⊗ X ⟶ X) (y : Y ⊗ Y ⟶ Y) (z : Z ⊗ Z ⟶ Z)
    (f : X ⟶ Y) (g : T.obj Y ⟶ Z) (hf : x ≫ f = (f ⊗ₘ f) ≫ y)
    (hg : Functor.LaxMonoidal.μ T Y Y ≫ T.map y ≫ g = (g ⊗ₘ g) ≫ z) :
    Functor.LaxMonoidal.μ T X X ≫ T.map x ≫ T.map f ≫ g =
      ((T.map f ≫ g) ⊗ₘ (T.map f ≫ g)) ≫ z := by
  rw [← T.map_comp_assoc, hf, T.map_comp, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_assoc, hg, tensorHom_comp_tensorHom_assoc]

theorem reduction_mul (j : J) :
    Functor.LaxMonoidal.μ (L) _ _ ≫ (L).map μ[((resolution R).obj (F.obj j)).X].hom ≫
      a.reduction j = (a.reduction j ⊗ₘ a.reduction j) ≫ μ[((zeroAlgebra S).obj (G.obj j)).X] := by
  exact mul_comp (L) _ _ _ ((augmentation R).app (F.obj j)) (a.zero j).hom
    (augmentation_mul (F.obj j)) (a.zero_mul j)

/-- The comparison preserves the unit, multiplication and changes of parameter. -/
@[expose] def augment :
    ((F ⋙ resolution R) ⋙ (flat φ).mapCommMon) ⋙ inc S ⟶ G ⋙ zeroAlgebra S where
  app j := CommMon.homMk (Mon.Hom.mk (a.reduction j) (isMonHom_hom :=
    { one_hom := by
        change (𝟙 _ ≫ Functor.LaxMonoidal.ε (L) ≫
          (L).map η[((resolution R).obj (F.obj j)).X].hom) ≫ _ = _
        erw [Category.id_comp, Category.assoc]
        exact a.reduction_one j
      mul_hom := by
        change (𝟙 _ ≫ Functor.LaxMonoidal.μ (L) _ _ ≫
          (L).map μ[((resolution R).obj (F.obj j)).X].hom) ≫ _ = _
        erw [Category.id_comp, Category.assoc]
        exact a.reduction_mul j }))
  naturality i j f := by
    apply CommMon.hom_ext
    change (L).map ((resolution R ⋙ flatUnderlying R).map (F.map f)) ≫ a.reduction j =
      a.reduction i ≫ ((zeroAlgebra S).map (G.map f)).hom.hom
    erw [reduction, reduction, ← Functor.map_comp_assoc, (augmentation R).naturality, Functor.map_comp,
      Category.assoc, Category.assoc, a.zero_natural f]
    rfl


end Ordinary

namespace Ordinary
variable {φ} {F : J ⥤ CommAlgCat.{0} R} {G : J ⥤ CommAlgCat.{0} S}
  (a : Ordinary φ F G)

theorem augment_quasiIso (j : J) (h : IsIso ((derived φ).comparison.app
    (((zeroAlgebra R).obj (F.obj j)).X))) : QuasiIso (a.augment.app j).hom.hom := by
  have hi := quasiIso_map φ ((augmentation R).app (F.obj j)) (augmentation_quasiIso _)
    ((resolution R).obj (F.obj j)).X.property h
  change QuasiIso ((L).map ((augmentation R).app (F.obj j)) ≫ (a.zero j).hom)
  exact quasiIso_comp (hφ := hi) _ (a.zero j).hom

local notation "ops(" f ")" => Arity.run (derivedArity S) (f)
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "hm(" f ")" => HomotopyCategory.mk pt(f)
local notation "sourceDiagram" => nerveMap F ≫ toCAlg R ≫ extend φ
local notation "targetDiagram" => nerveMap G ≫ toCAlg S

/-- The full diagram map specified by the two multiplicative augmentations. -/
@[expose] def comparison (h : ∀ j, IsIso ((derived φ).comparison.app
    (((zeroAlgebra R).obj (F.obj j)).X))) :
    hm(ops(sourceDiagram)) ≅ hm(ops(targetDiagram)) :=
  spanIso φ (F ⋙ resolution R) (G ⋙ resolution S) (G ⋙ zeroAlgebra S)
    a.augment (Functor.whiskerLeft G (toZero S)) (fun j => a.augment_quasiIso j (h j))
    (fun j => augmentation_quasiIso (G.obj j))

/-- Paper: Complete I.1.6.4.3, p. 46. A coherent algebra equivalence
realizing the specified map of operators on a Tor-independent family. -/
theorem discrete_extension (h : ∀ j, IsIso ((derived φ).comparison.app
    (((zeroAlgebra R).obj (F.obj j)).X))) :
    ∃ b : Edge pt(sourceDiagram) pt(targetDiagram), b.IsEquivalence ∧
      ∃ e : Edge pt(ops(sourceDiagram)) pt(ops(targetDiagram)), homMk e = (a.comparison h).hom ∧
        (ihomEdgeEquiv _ _ b).h ≫ Arity.includeSections (derivedArity S) =
          restrictedPath (𝟙 _) e :=
  realize_iso (derivedArity S) (sourceDiagram) (targetDiagram) (a.comparison h)

end Ordinary

end Masullo.Complete.EInfinity.AlgebraScalar
