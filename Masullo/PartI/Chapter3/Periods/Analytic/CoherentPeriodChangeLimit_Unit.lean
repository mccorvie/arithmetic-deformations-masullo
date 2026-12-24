module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Complete
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.SingleHomology
import StacksFrontier.Homology.DerivedComplete.DerivedHomCompletionVanishing
import StacksFrontier.Homology.HomComplex.Basic
import StacksFrontier.Homology.HomComplex.Currying
import StacksFrontier.RingTheory.Cech.Extended
import StacksFrontier.RingTheory.Cech.KFlat
import StacksFrontier.RingTheory.LocalCohomology.CechModel.BoundedTerms

/-!
# The unit of valuewise derived completion on diagrams

For a finite family `f : Fin r → A`, the extended alternating Čech complex `cechCx A f`
carries a canonical chain-level augmentation `cechAugmentation A f` onto the ring in degree
zero. Transposing `(X ◁ cechAugmentation A f) ≫ (ρ_ X).hom` through the tensor–Hom map
`Phi` produces a strict natural transformation `cechHomUnit A f : 𝟭 _ ⟶ cechHom A f` on
cochain complexes of `A`-modules. Precomposing with the functorial K-injective resolution
inclusion yields a strict diagramwise unit `completeValuesUnit I A f`, which localizes to
a natural transformation
`completeDiagramUnit I A f : 𝟭 (DerivedCategory (I ⥤ ModuleCat.{0} A)) ⟶ completeDiagram I A f`.

On any K-injective complex `X`, `cechHomUnit A f` computes the explicit Čech augmentation
unit `cechUnit A f : 𝟭 _ ⟶ derivedCompletionFunctor A f`. Since `cechUnit A f` is an
isomorphism on every derived-complete object, `completeDiagramUnit I A f` is an isomorphism
on every coherent diagram whose evaluations at all indices `i : I` are derived complete.
Moreover, `cechUnit A f` itself exhibits `derivedCompletionFunctor A f` as the reflection
into derived-complete objects, and hence differs from `DerivedCompletion.derivedCompletionUnit`
by a unique canonical natural automorphism of `derivedCompletionFunctor A f`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits DerivedCategory MonoidalCategory StacksDraft.DerivedHom

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ## Chain-level Čech augmentation and strict Hom-complex unit -/

section Augmentation

variable (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The degree-zero term of the extended alternating Čech complex is canonically isomorphic
to the base ring `A`. -/
def cechTermZeroIso : (Cech.cechComplex f A).X 0 ≅ ModuleCat.of A A := by
  classical
  exact ((DirectSum.linearEquivFunOnFintype A _ _).trans
    (ExtendedAlternatingCech.cechZeroEquiv f A)).toModuleIso

/-- Paper: Complete I.3.5.3.1, p. 102 (completion in the coefficient change). The chain-level
augmentation from the extended alternating Čech complex to the base ring concentrated in
degree zero. -/
def cechAugmentation :
    cechCx A f ⟶ (CochainComplex.singleFunctor (ModuleCat.{0} A) 0).obj (ModuleCat.of A A) :=
  HomologicalComplex.mkHomToSingle
    (K := (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat)
    (((Cech.cechComplex f A).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom ≫
      (cechTermZeroIso A f).hom)
    (fun i hi =>
      ((Cech.cechComplex f A).isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => by
        change (n : ℤ) = i at hn
        change i + 1 = (0 : ℤ) at hi
        omega)).eq_of_src _ _)

/-- The chain-level Čech augmentation is an isomorphism in degree zero. -/
theorem isIso_cechAugmentation_f_zero : IsIso ((cechAugmentation A f).f 0) := by
  change IsIso ((HomologicalComplex.mkHomToSingle
    (K := (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat)
    (((Cech.cechComplex f A).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom ≫
      (cechTermZeroIso A f).hom) _).f 0)
  rw [HomologicalComplex.mkHomToSingle_f]
  infer_instance

end Augmentation

section StrictUnit

variable (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

/-- Paper: Complete I.3.5.3.1, p. 102 (completion in the coefficient change). The strict
chain-level unit `X ⟶ Hom^•(Č(f), X)` obtained by transposing the Čech augmentation against
the right unitor of the monoidal category of cochain complexes. -/
def cechHomUnit :
    𝟭 (CochainComplex (ModuleCat.{0} A) ℤ) ⟶ cechHom A f where
  app X :=
    let ε : cechCx A f ⟶ 𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
    Stacks.HomComplex.TensorHomMap.Phi A X (cechCx A f) ≫
      Stacks.HomComplex.TensorHomMap.postcomp A (cechCx A f) (X ⊗ cechCx A f) X
        ((X ◁ ε) ≫ (ρ_ X).hom)
  naturality {X Y} g := by
    let C := cechCx A f
    let ε : C ⟶ 𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
    change g ≫ (Stacks.HomComplex.TensorHomMap.Phi A Y C ≫
        Stacks.HomComplex.TensorHomMap.postcomp A C (Y ⊗ C) Y ((Y ◁ ε) ≫ (ρ_ Y).hom)) =
      (Stacks.HomComplex.TensorHomMap.Phi A X C ≫
        Stacks.HomComplex.TensorHomMap.postcomp A C (X ⊗ C) X ((X ◁ ε) ≫ (ρ_ X).hom)) ≫
      (Stacks.HomComplex.TensorHomMap.precomp A C C X (𝟙 C) ≫
        Stacks.HomComplex.TensorHomMap.postcomp A C X Y g)
    rw [Stacks.HomComplex.TensorHomMap.precomp_id, Category.id_comp, Category.assoc,
      ← Stacks.HomComplex.TensorHomMap.postcomp_comp]
    have hcomm : ((X ◁ ε) ≫ (ρ_ X).hom) ≫ g = (g ▷ C) ≫ ((Y ◁ ε) ≫ (ρ_ Y).hom) := by
      rw [Category.assoc, ← rightUnitor_naturality g, ← Category.assoc, whisker_exchange,
        Category.assoc]
    rw [hcomm, Stacks.HomComplex.TensorHomMap.postcomp_comp A C (g ▷ C) ((Y ◁ ε) ≫ (ρ_ Y).hom),
      ← Category.assoc (Stacks.HomComplex.TensorHomMap.Phi A X C),
      Stacks.HomComplex.TensorHomMap.Phi_natural_K, Category.assoc]

theorem cechHomUnit_app (X : CochainComplex (ModuleCat.{0} A) ℤ) :
    (cechHomUnit A f).app X =
      Stacks.HomComplex.TensorHomMap.Phi A X (cechCx A f) ≫
        Stacks.HomComplex.TensorHomMap.postcomp A (cechCx A f) (X ⊗ cechCx A f) X
          ((X ◁ (cechAugmentation A f : cechCx A f ⟶ 𝟙_ _)) ≫ (ρ_ X).hom) := by
  rfl

/-- Composing the functorial K-injective resolution inclusion with `cechHomUnit` gives a
strict natural transformation `𝟭 _ ⟶ kInjectiveResolutionFunctor ⋙ cechHom A f`. -/
def cechHomResolvedUnit :
    𝟭 (CochainComplex (ModuleCat.{0} A) ℤ) ⟶
      Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A) ⋙ cechHom A f :=
  Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A) ≫
    Functor.whiskerLeft (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A))
      (cechHomUnit A f)

theorem cechHomResolvedUnit_app (M : CochainComplex (ModuleCat.{0} A) ℤ) :
    (cechHomResolvedUnit A f).app M =
      (Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M ≫
        (cechHomUnit A f).app
          ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj M) := by
  rfl

/-- Paper: Complete I.3.5.3.1, p. 102 (completion in the coefficient change). The explicit
Čech completion unit `K ⟶ RHom_A(Č(f), K)` obtained by transposing the Čech augmentation
under the derived tensor–Hom adjunction. -/
def cechUnit :
    𝟭 (DerivedCategory (ModuleCat.{0} A)) ⟶ DerivedCompletion.derivedCompletionFunctor A f where
  app K :=
    let d := derivedHomAdjunction (R := A)
    let ε : (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat ⟶
        𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
    (d.homEquiv K (CechCompletion.extendedCechObject A f) K).symm
      (d.tensor.map (show (K, CechCompletion.extendedCechObject A f) ⟶
          (K, DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ))) from
          (𝟙 K, DerivedCategory.Q.map ε)) ≫
        (d.tensorRightUnitor.app K).hom)
  naturality {X Y} g := by
    let d := derivedHomAdjunction (R := A)
    let C := CechCompletion.extendedCechObject A f
    let ε : (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat ⟶
        𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
    apply (d.homEquiv X C Y).injective
    change d.homEquiv X C Y (g ≫ _) =
      d.homEquiv X C Y (_ ≫ d.hom.map (show (Opposite.op C, X) ⟶ (Opposite.op C, Y) from
        (𝟙 _, g)))
    rw [d.homEquiv_naturality_left, d.homEquiv_naturality_right]
    change d.tensor.map (g, 𝟙 C) ≫
        (d.homEquiv Y C Y) ((d.homEquiv Y C Y).symm _) =
      (d.homEquiv X C X) ((d.homEquiv X C X).symm _) ≫ g
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rw [← Category.assoc, d.tensor_map_comp, Category.comp_id, Category.id_comp]
    have hnat : d.tensor.map (g, 𝟙 (DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ)))) ≫
        (d.tensorRightUnitor.app Y).hom = (d.tensorRightUnitor.app X).hom ≫ g :=
      d.tensorRightUnitor.hom.naturality g
    rw [Category.assoc, ← hnat, ← Category.assoc, d.tensor_map_comp,
      Category.id_comp, Category.comp_id]

theorem homEquiv_cechUnit_app (K : DerivedCategory (ModuleCat.{0} A)) :
    let d := derivedHomAdjunction (R := A)
    let ε : (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat ⟶
        𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
    d.homEquiv K (CechCompletion.extendedCechObject A f) K ((cechUnit A f).app K) =
      d.tensor.map (show (K, CechCompletion.extendedCechObject A f) ⟶
          (K, DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ))) from
          (𝟙 K, DerivedCategory.Q.map ε)) ≫
        (d.tensorRightUnitor.app K).hom := by
  exact ((derivedHomAdjunction (R := A)).homEquiv K
    (CechCompletion.extendedCechObject A f) K).apply_symm_apply _

/-- On any K-injective complex `X`, the strict chain-level unit `cechHomUnit A f` agrees via
the K-injective Hom-complex comparison isomorphism with `cechUnit A f`. -/
theorem Q_map_cechHomUnit (X : CochainComplex (ModuleCat.{0} A) ℤ) [X.IsKInjective] :
    DerivedCategory.Q.map ((cechHomUnit A f).app X) ≫
        ((derivedHomAdjunction (R := A)).homIso (cechCx A f) X).inv =
      (cechUnit A f).app (DerivedCategory.Q.obj X) := by
  let d := derivedHomAdjunction (R := A)
  let C : CochainComplex (ModuleCat.{0} A) ℤ :=
    (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat
  let hC : C.KFlat := Cech.kFlat_extend_cechComplex f
  let ε : C ⟶ 𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
  have h1 := d.homEquiv_symm_map_eq X C X hC ((X ◁ ε) ≫ (ρ_ X).hom)
  change (d.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj C)
      (DerivedCategory.Q.obj X)).symm
      ((d.tensorIso X C hC).hom ≫ DerivedCategory.Q.map ((X ◁ ε) ≫ (ρ_ X).hom)) =
    DerivedCategory.Q.map ((cechHomUnit A f).app X) ≫ (d.homIso C X).inv at h1
  change DerivedCategory.Q.map ((cechHomUnit A f).app X) ≫ (d.homIso C X).inv =
    (d.homEquiv (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj C)
      (DerivedCategory.Q.obj X)).symm
      (d.tensor.map (show (DerivedCategory.Q.obj X, DerivedCategory.Q.obj C) ⟶
          (DerivedCategory.Q.obj X, DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ))) from
          (𝟙 (DerivedCategory.Q.obj X), DerivedCategory.Q.map ε)) ≫
        (d.tensorRightUnitor.app (DerivedCategory.Q.obj X)).hom)
  rw [← h1]
  congr 1
  rw [Functor.map_comp, ← Category.assoc]
  have hnat := d.tensorIso_naturality (𝟙 X) ε hC (DerivedHomData.unit_kFlat (R := A))
  rw [DerivedCategory.Q.map_id, id_tensorHom] at hnat
  rw [← hnat, Category.assoc, ← d.tensorRightUnitor_comparison X]

/-- Transparent local construction of the K-injective resolution comparison for `cechHom`,
matching `cechHomResolved` and carrying an explicit component formula. -/
def cechHomResolvedIso :
    Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A) ⋙ cechHom A f ⋙
        DerivedCategory.Q ≅
      DerivedCategory.Q ⋙ DerivedCompletion.derivedCompletionFunctor A f :=
  NatIso.ofComponents
    (fun M =>
      have : ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj M).IsKInjective :=
        inferInstance
      have : IsIso (DerivedCategory.Q.map
          ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M)) :=
        (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
      ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
          ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj M)).symm ≪≫
        (DerivedCompletion.derivedCompletionFunctor A f).mapIso
          (asIso (DerivedCategory.Q.map
            ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M))).symm)
    (fun {M N} g => by
      let R := Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)
      let ι := Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)
      have : (R.obj M).IsKInjective := inferInstance
      have : (R.obj N).IsKInjective := inferInstance
      have : IsIso (DerivedCategory.Q.map (ι.app M)) :=
        (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
      have : IsIso (DerivedCategory.Q.map (ι.app N)) :=
        (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
      have hhom := (derivedHomAdjunction (R := A)).homIso_naturality (𝟙 (cechCx A f)) (R.map g)
      rw [DerivedCategory.Q.map_id, CategoryTheory.op_id] at hhom
      have hhom' : DerivedCategory.Q.map
          (Stacks.HomComplex.TensorHomMap.precomp A (cechCx A f) (cechCx A f) (R.obj M)
              (𝟙 (cechCx A f)) ≫
            Stacks.HomComplex.TensorHomMap.postcomp A (cechCx A f) (R.obj M) (R.obj N)
              (R.map g)) ≫
          ((derivedHomAdjunction (R := A)).homIso (cechCx A f) (R.obj N)).inv =
        ((derivedHomAdjunction (R := A)).homIso (cechCx A f) (R.obj M)).inv ≫
          (derivedHomAdjunction (R := A)).hom.map
            (𝟙 (Opposite.op (DerivedCategory.Q.obj (cechCx A f))),
              DerivedCategory.Q.map (R.map g)) := by
        rw [Iso.comp_inv_eq, Category.assoc, hhom, Iso.inv_hom_id_assoc]
      have hnat : DerivedCategory.Q.map (ι.app M) ≫ DerivedCategory.Q.map (R.map g) =
          DerivedCategory.Q.map g ≫ DerivedCategory.Q.map (ι.app N) := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg DerivedCategory.Q.map (ι.naturality g).symm
      have hnat' : DerivedCategory.Q.map (R.map g) ≫ inv (DerivedCategory.Q.map (ι.app N)) =
          inv (DerivedCategory.Q.map (ι.app M)) ≫ DerivedCategory.Q.map g := by
        rw [IsIso.comp_inv_eq, Category.assoc, ← hnat, IsIso.inv_hom_id_assoc]
      let kM : DerivedCategory.Q.obj (R.obj M) ⟶ DerivedCategory.Q.obj M :=
        inv (DerivedCategory.Q.map (ι.app M))
      let kN : DerivedCategory.Q.obj (R.obj N) ⟶ DerivedCategory.Q.obj N :=
        inv (DerivedCategory.Q.map (ι.app N))
      let C := Opposite.op (DerivedCategory.Q.obj (cechCx A f))
      change DerivedCategory.Q.map
          (Stacks.HomComplex.TensorHomMap.precomp A (cechCx A f) (cechCx A f) (R.obj M)
              (𝟙 (cechCx A f)) ≫
            Stacks.HomComplex.TensorHomMap.postcomp A (cechCx A f) (R.obj M) (R.obj N)
              (R.map g)) ≫
          (((derivedHomAdjunction (R := A)).homIso (cechCx A f) (R.obj N)).inv ≫
            (derivedHomAdjunction (R := A)).hom.map
              (show (C, DerivedCategory.Q.obj (R.obj N)) ⟶ (C, DerivedCategory.Q.obj N) from
                (𝟙 C, kN))) =
        (((derivedHomAdjunction (R := A)).homIso (cechCx A f) (R.obj M)).inv ≫
          (derivedHomAdjunction (R := A)).hom.map
            (show (C, DerivedCategory.Q.obj (R.obj M)) ⟶ (C, DerivedCategory.Q.obj M) from
              (𝟙 C, kM))) ≫
          (derivedHomAdjunction (R := A)).hom.map
            (show (C, DerivedCategory.Q.obj M) ⟶ (C, DerivedCategory.Q.obj N) from
              (𝟙 C, DerivedCategory.Q.map g))
      rw [← Category.assoc, hhom', Category.assoc, Category.assoc]
      congr 1
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      apply Prod.ext
      · rfl
      · exact hnat')

theorem cechHomResolvedIso_hom_app (M : CochainComplex (ModuleCat.{0} A) ℤ) :
    have : IsIso (DerivedCategory.Q.map
        ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M)) :=
      (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
    (cechHomResolvedIso A f).hom.app M =
      ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
        ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj M)).inv ≫
      (DerivedCompletion.derivedCompletionFunctor A f).map
        (inv (DerivedCategory.Q.map
          ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M))) := by
  rfl

/-- Under `cechHomResolvedIso`, the resolved strict unit `cechHomResolvedUnit` induces
`cechUnit` in the derived category. -/
theorem Q_map_cechHomResolvedUnit_comp (M : CochainComplex (ModuleCat.{0} A) ℤ) :
    DerivedCategory.Q.map ((cechHomResolvedUnit A f).app M) ≫
        (cechHomResolvedIso A f).hom.app M =
      (cechUnit A f).app (DerivedCategory.Q.obj M) := by
  let R := Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)
  let ι := Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)
  let F := DerivedCompletion.derivedCompletionFunctor A f
  have : IsIso (DerivedCategory.Q.map (ι.app M)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  let hinv : DerivedCategory.Q.obj ((cechHom A f).obj (R.obj M)) ⟶
      F.obj (DerivedCategory.Q.obj (R.obj M)) :=
    ((derivedHomAdjunction (R := A)).homIso (cechCx A f) (R.obj M)).inv
  have h1 : (cechHomResolvedIso A f).hom.app M =
      hinv ≫ F.map (inv (DerivedCategory.Q.map (ι.app M))) :=
    cechHomResolvedIso_hom_app A f M
  have h2 : DerivedCategory.Q.map ((cechHomUnit A f).app (R.obj M)) ≫ hinv =
      (cechUnit A f).app (DerivedCategory.Q.obj (R.obj M)) :=
    Q_map_cechHomUnit A f (R.obj M)
  rw [cechHomResolvedUnit_app, Functor.map_comp, h1, Category.assoc,
    ← Category.assoc (DerivedCategory.Q.map ((cechHomUnit A f).app (R.obj M))), h2]
  have hnat : DerivedCategory.Q.map (ι.app M) ≫
        (cechUnit A f).app (DerivedCategory.Q.obj (R.obj M)) =
      (cechUnit A f).app (DerivedCategory.Q.obj M) ≫ F.map (DerivedCategory.Q.map (ι.app M)) :=
    (cechUnit A f).naturality (DerivedCategory.Q.map (ι.app M))
  rw [← Category.assoc, hnat, Category.assoc, ← F.map_comp, IsIso.hom_inv_id,
    F.map_id, Category.comp_id]

end StrictUnit

/-! ## Invertibility of `cechUnit` on derived-complete objects and reflection comparison -/

section CechUnitComplete

private theorem subsingleton_hom_of_iso {C : Type*} [Category* C] {X Y E : C} (e : X ≅ Y)
    [Subsingleton (Y ⟶ E)] : Subsingleton (X ⟶ E) :=
  (Iso.homCongr e (Iso.refl E)).injective.subsingleton

private theorem bijective_precomp_hom {C : Type*} [Category* C] {X Y E : C} (e : X ≅ Y) :
    Function.Bijective (fun g : Y ⟶ E => e.hom ≫ g) :=
  ⟨fun _ _ hab => (cancel_epi e.hom).mp hab, fun a => ⟨e.inv ≫ a, by simp⟩⟩

private theorem subsingleton_restrictScalars_hom_of_isDerivedComplete
    (A : Type) [CommRing A] (J : Ideal A) (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete J E) (g : A) (hg : g ∈ J)
    (L : DerivedCategory (ModuleCat.{0} (Localization.Away g))) :
    Subsingleton (((ModuleCat.restrictScalars (algebraMap A (Localization.Away g))).mapDerivedCategory.obj L) ⟶ E) := by
  have h : ∀ L : DerivedCategory (ModuleCat.{0} (Localization.Away g)),
      Subsingleton (((ModuleCat.restrictScalars (algebraMap A (Localization.Away g))).mapDerivedCategory.obj L) ⟶ E) :=
    ((DerivedHomAway.tfae_ext_localization_vanishing A g E).2.2.out 3 2).mp
      ((isDerivedCompleteAt_iff_exists_isDerivedLimit_isZero E g).mp (hE g hg))
  exact h L

private theorem subsingleton_single_away_hom_of_isDerivedComplete
    (A : Type) [CommRing A] (J : Ideal A) (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete J E) (g : A) (hg : g ∈ J) (n : ℤ) :
    Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{0} A) n).obj
      (ModuleCat.of A (Localization.Away g)) ⟶ E) := by
  let F := ModuleCat.restrictScalars (algebraMap A (Localization.Away g))
  let L := (CochainComplex.singleFunctor (ModuleCat.{0} (Localization.Away g)) n).obj
    (ModuleCat.of (Localization.Away g) (Localization.Away g))
  have : Subsingleton ((DerivedCategory.Q ⋙ F.mapDerivedCategory).obj L ⟶ E) :=
    subsingleton_restrictScalars_hom_of_isDerivedComplete A J E hE g hg (DerivedCategory.Q.obj L)
  let eM : F.obj (ModuleCat.of (Localization.Away g) (Localization.Away g)) ≅
      ModuleCat.of A (Localization.Away g) :=
    (show F.obj (ModuleCat.of (Localization.Away g) (Localization.Away g)) ≃ₗ[A]
      ModuleCat.of A (Localization.Away g) from
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun a x => (@Algebra.smul_def A (Localization.Away g) _ _ _ a x).symm }).toModuleIso
  let e := F.mapDerivedCategoryFactors.app L ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app _) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} A) n).app _).symm ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{0} A) n).mapIso eM
  exact subsingleton_hom_of_iso e.symm

private theorem subsingleton_map_directSum_hom
    {R : Type} [Ring R] {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] (F : ModuleCat.{0} R ⥤ C) [F.Additive]
    {ι : Type} [Finite ι] (M : ι → ModuleCat.{0} R) (E : C)
    (h : ∀ i, Subsingleton (F.obj (M i) ⟶ E)) :
    Subsingleton (F.obj (ModuleCat.of R (DirectSum ι (fun i => (M i : Type)))) ⟶ E) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  intro a b
  apply (cancel_epi (F.mapIso (ModuleCat.coprodIsoDirectSum M)).hom).mp
  apply (isColimitOfPreserves F (coproductIsCoproduct M)).hom_ext
  intro i
  exact (h i.as).elim _ _

private theorem subsingleton_single_cechTerm_hom_of_isDerivedComplete
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E)
    (p : ℕ) (hp : 0 < p) (n : ℤ) :
    Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{0} A) n).obj
      ((Cech.cechComplex f A).X p) ⟶ E) := by
  classical
  change Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{0} A) n).obj
    (ModuleCat.of A (Cech.cechTerm f A p)) ⟶ E)
  refine subsingleton_map_directSum_hom (DerivedCategory.singleFunctor (ModuleCat.{0} A) n)
    (fun s : { s : Finset (Fin r) // s.card = p } =>
      ModuleCat.of A (Cech.cechMod f A s.val)) E ?_
  intro s
  have hs : s.val.Nonempty := Finset.card_pos.mp (by omega)
  have hg : (∏ i ∈ s.val, f i) ∈ Ideal.span (Set.range f) := by
    obtain ⟨i, hi⟩ := hs
    exact (Ideal.span (Set.range f)).mem_of_dvd
      (Finset.dvd_prod_of_mem f hi) (Ideal.subset_span (Set.mem_range_self i))
  have := subsingleton_single_away_hom_of_isDerivedComplete A _ E hE
    (∏ i ∈ s.val, f i) hg n
  exact subsingleton_hom_of_iso ((DerivedCategory.singleFunctor (ModuleCat.{0} A) n).mapIso
    (ExtendedAlternatingCech.mlocREquiv f s.val).toModuleIso)

private theorem extendedCechComplex_isZero_X
    {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A) (i : ℤ)
    (hi : i < 0 ∨ (r : ℤ) + 1 ≤ i) :
    IsZero ((cechCx A f).X i) := by
  by_cases hn : 0 ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by simp [hn]⟩
    have hs : Subsingleton (Cech.cechTerm f A n) := by
      constructor
      intro x y
      apply DirectSum.ext
      intro t
      exact False.elim (by
        have ht := Finset.card_le_univ t.val
        simp only [Fintype.card_fin] at ht
        omega)
    exact (ModuleCat.isZero_iff_subsingleton.mpr hs).of_iso
      ((Cech.cechComplex f A).extendXIso ComplexShape.embeddingUpNat
        (i := n) (i' := (n : ℤ)) (by simp))
  · apply HomologicalComplex.isZero_extend_X
    intro n hn'
    simp only [ComplexShape.embeddingUpNat_f] at hn'
    omega

private theorem subsingleton_single_cechCx_hom
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E)
    (i : ℤ) (hi : i ≠ 0) (q : ℤ) :
    Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{0} A) q).obj
      ((cechCx A f).X i) ⟶ E) := by
  by_cases hn : 0 ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by simp [hn]⟩
    have := subsingleton_single_cechTerm_hom_of_isDerivedComplete A f E hE n (by omega) q
    exact subsingleton_hom_of_iso ((DerivedCategory.singleFunctor (ModuleCat.{0} A) q).mapIso
      ((Cech.cechComplex f A).extendXIso ComplexShape.embeddingUpNat
        (i := n) (i' := (n : ℤ)) (by simp)))
  · exact ⟨fun a b => ((DerivedCategory.singleFunctor (ModuleCat.{0} A) q).map_isZero
      (extendedCechComplex_isZero_X f i (Or.inl (lt_of_not_ge hn)))).eq_of_src a b⟩

private theorem subsingleton_hom_of_bounded
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (K : CochainComplex C ℤ) (E : DerivedCategory C) (a : ℤ) (m : ℕ)
    (hz : ∀ i, i < a ∨ a + m ≤ i → IsZero (K.X i))
    (ht : ∀ i n, Subsingleton ((DerivedCategory.singleFunctor C n).obj (K.X i) ⟶ E)) :
    Subsingleton (DerivedCategory.Q.obj K ⟶ E) := by
  let P : ObjectProperty (DerivedCategory C) := ObjectProperty.leftOrthogonal (fun X => X = E)
  have hP : P (DerivedCategory.Q.obj K) :=
    Stacks.LocalCohomology.prop_Q_obj_of_bounded_terms P m a K hz (fun i n Y f hY => by
      subst Y
      exact (ht i n).elim _ _)
  exact ⟨fun f g => (hP f rfl).trans (hP g rfl).symm⟩

private theorem bijective_precomp_to_single
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (K : CochainComplex C ℤ) (E : DerivedCategory C) (M : C) (n a : ℤ) (m : ℕ)
    (π : K ⟶ (CochainComplex.singleFunctor C n).obj M) [IsIso (π.f n)]
    (hz : ∀ i, i < a ∨ a + m ≤ i → IsZero (K.X i))
    (ht : ∀ i, i ≠ n → ∀ q,
      Subsingleton ((DerivedCategory.singleFunctor C q).obj (K.X i) ⟶ E)) :
    Function.Bijective (fun g : DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor C n).obj M) ⟶ E => DerivedCategory.Q.map π ≫ g) := by
  have hπ : IsIso (π.f n) := inferInstance
  have hS := Stacks.LocalCohomology.toSingleKernelShortComplex_shortExact π hπ
  have hzero : IsZero ((kernel π).X n) :=
    Stacks.LocalCohomology.isZero_kernel_toSingle_X_self π hπ
  have hiso := Stacks.LocalCohomology.isIso_kernel_ι_toSingle_f π hπ
  have hkerzero (i : ℤ) (hi : i < a ∨ a + m ≤ i) : IsZero ((kernel π).X i) := by
    obtain rfl | hin := eq_or_ne i n
    · exact hzero
    · have := hiso i hin
      exact (hz i hi).of_iso (asIso ((kernel.ι π).f i))
  have hkerterm (i q : ℤ) :
      Subsingleton ((DerivedCategory.singleFunctor C q).obj ((kernel π).X i) ⟶ E) := by
    obtain rfl | hin := eq_or_ne i n
    · exact ⟨fun f g => ((DerivedCategory.singleFunctor C q).map_isZero hzero).eq_of_src f g⟩
    · have := hiso i hin
      have := ht i hin q
      exact subsingleton_hom_of_iso ((DerivedCategory.singleFunctor C q).mapIso
        (asIso ((kernel.ι π).f i)))
  have hK : Subsingleton (DerivedCategory.Q.obj (kernel π) ⟶ E) :=
    subsingleton_hom_of_bounded (kernel π) E a m hkerzero hkerterm
  have hshift : Subsingleton ((shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⋙ DerivedCategory.Q).obj
      (kernel π) ⟶ E) := by
    apply subsingleton_hom_of_bounded _ E (a - 1) m
    · intro i hi
      exact hkerzero (i + 1) (by omega)
    · intro i q
      exact hkerterm (i + 1) q
  have hshiftQ : Subsingleton ((DerivedCategory.Q.obj (kernel π))⟦(1 : ℤ)⟧ ⟶ E) :=
    (Iso.homCongr ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app (kernel π)).symm
      (Iso.refl E)).injective.subsingleton
  let T := DerivedCategory.triangleOfSES hS
  have hT := DerivedCategory.triangleOfSES_distinguished hS
  constructor
  · intro f g hfg
    have hfg' : T.mor₂ ≫ (f - g) = 0 := by
      change DerivedCategory.Q.map π ≫ (f - g) = 0
      simpa only [Preadditive.comp_sub, sub_eq_zero] using hfg
    obtain ⟨b, hb⟩ := T.yoneda_exact₃ hT (f - g) hfg'
    apply sub_eq_zero.mp
    have hbzero : b = 0 := hshiftQ.elim b 0
    exact hb.trans (by rw [hbzero, comp_zero]; rfl)
  · intro f
    have hfzero : T.mor₁ ≫ f = 0 := by
      change DerivedCategory.Q.map (kernel.ι π) ≫ f = 0
      exact hK.elim _ _
    obtain ⟨g, hg⟩ := T.yoneda_exact₂ hT f hfzero
    exact ⟨g, hg.symm⟩

private theorem isIso_cofan_inj_of_isZero
    {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
    {F : ι → C} (c : Cofan F) (hc : IsColimit c) (j : ι)
    (hz : ∀ i, i ≠ j → IsZero (F i)) : IsIso (c.inj j) := by
  classical
  let f (i : ι) : F i ⟶ F j := if h : i = j then eqToHom (congrArg F h) else 0
  refine ⟨⟨Cofan.IsColimit.desc hc f, ?_, ?_⟩⟩
  · rw [Cofan.IsColimit.fac]
    simp [f]
  · apply Cofan.IsColimit.hom_ext hc
    intro i
    rw [← Category.assoc, Cofan.IsColimit.fac]
    by_cases hi : i = j
    · subst i; simp [f]
    · exact (hz i hi).eq_of_src _ _

private theorem isIso_ιTensorObj_single_left
    {A : Type} [CommRing A] (M : ModuleCat.{0} A)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) (n i : ℤ) :
    IsIso (HomologicalComplex.ιTensorObj
      ((CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj M) K n (i - n) i
      ((add_comm n (i - n)).trans (sub_add_cancel i n))) := by
  let S := (CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj M
  let Z := ((GradedObject.mapBifunctor (curriedTensor (ModuleCat.{0} A)) ℤ ℤ).obj S.X).obj K.X
  let p : ℤ × ℤ → ℤ := fun x => x.1 + x.2
  change IsIso ((Z.cofanMapObj p i).inj ⟨(n, i - n), (add_comm n (i - n)).trans (sub_add_cancel i n)⟩)
  apply isIso_cofan_inj_of_isZero _ (Z.isColimitCofanMapObj p i)
  intro b hb
  have hbn : b.val.1 ≠ n := by
    intro h
    apply hb
    apply Subtype.ext
    apply Prod.ext
    · exact h
    · have hh := b.property
      change b.val.1 + b.val.2 = i at hh
      change b.val.2 = i - n
      omega
  exact (tensorRight (K.X b.val.2)).map_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M b.val.1 hbn)

private def singleRingTensorXIso
    {A : Type} [CommRing A] (K : CochainComplex (ModuleCat.{0} A) ℤ) (n i : ℤ) :
    ((CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A) ⊗ K).X i ≅
      K.X (i - n) := by
  have := isIso_ιTensorObj_single_left (ModuleCat.of A A) K n i
  exact (asIso (HomologicalComplex.ιTensorObj _ K n (i - n) i
      ((add_comm n (i - n)).trans (sub_add_cancel i n)))).symm ≪≫
    (tensorRight (K.X (i - n))).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (ModuleCat.of A A)) ≪≫
    (λ_ (K.X (i - n)))

private theorem isIso_whiskerLeft_single_f
    {A : Type} [CommRing A] {K L : CochainComplex (ModuleCat.{0} A) ℤ}
    (g : K ⟶ L) (n i : ℤ) [IsIso (g.f (i - n))] :
    IsIso ((((CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)) ◁ g).f i) := by
  let S := (CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)
  have := isIso_ιTensorObj_single_left (ModuleCat.of A A) K n i
  have := isIso_ιTensorObj_single_left (ModuleCat.of A A) L n i
  have h := CochainComplex.ιTensorObj_tensorHom A (𝟙 S) g n (i - n) i
    ((add_comm n (i - n)).trans (sub_add_cancel i n))
  rw [id_tensorHom] at h
  have : IsIso (HomologicalComplex.ιTensorObj S K n (i - n) i
      ((add_comm n (i - n)).trans (sub_add_cancel i n)) ≫ (S ◁ g).f i) := by
    rw [h]
    change IsIso ((𝟙 (S.X n) ⊗ₘ g.f (i - n)) ≫ _)
    rw [id_tensorHom]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (HomologicalComplex.ιTensorObj S K n (i - n) i
      ((add_comm n (i - n)).trans (sub_add_cancel i n))) _

private theorem bijective_precomp_single_whiskerLeft_cechAugmentation
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) (n : ℤ) :
    let S := (CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)
    let ε : (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat ⟶
        𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
    Function.Bijective (fun g : DerivedCategory.Q.obj S ⟶ E =>
      DerivedCategory.Q.map ((S ◁ ε) ≫ (ρ_ S).hom) ≫ g) := by
  let C : CochainComplex (ModuleCat.{0} A) ℤ :=
    (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat
  let S := (CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)
  let ε : C ⟶ 𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
  let π : S ⊗ C ⟶ S := (S ◁ ε) ≫ (ρ_ S).hom
  have hε : IsIso (ε.f (n - n)) := by
    rw [sub_self]
    exact isIso_cechAugmentation_f_zero A f
  have : IsIso ((S ◁ ε).f n) := isIso_whiskerLeft_single_f ε n n
  have : IsIso (π.f n) := by
    dsimp only [π]
    rw [HomologicalComplex.comp_f]
    infer_instance
  apply bijective_precomp_to_single (S ⊗ C) E (ModuleCat.of A A) n n (r + 1) π
  · intro i hi
    exact (extendedCechComplex_isZero_X f (i - n) (by push_cast at hi; omega)).of_iso
      (singleRingTensorXIso C n i)
  · intro i hi q
    have hsub : Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{0} A) q).obj
        (C.X (i - n)) ⟶ E) :=
      subsingleton_single_cechCx_hom A f E hE (i - n) (sub_ne_zero.mpr hi) q
    exact subsingleton_hom_of_iso ((DerivedCategory.singleFunctor (ModuleCat.{0} A) q).mapIso
      (singleRingTensorXIso C n i))

private theorem bijective_postcomp_cechUnit_single
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) (n : ℤ) :
    let S := (CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)
    Function.Bijective (fun a : DerivedCategory.Q.obj S ⟶ E =>
      a ≫ (cechUnit A f).app E) := by
  let d := derivedHomAdjunction (R := A)
  let C : CochainComplex (ModuleCat.{0} A) ℤ :=
    (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat
  let S := (CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)
  let ε : C ⟶ 𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ) := cechAugmentation A f
  let e := d.tensorIso S C (Cech.kFlat_extend_cechComplex f)
  have heq : d.tensor.map (show (DerivedCategory.Q.obj S, DerivedCategory.Q.obj C) ⟶
        (DerivedCategory.Q.obj S, DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ))) from
        (𝟙 (DerivedCategory.Q.obj S), DerivedCategory.Q.map ε)) ≫
      (d.tensorRightUnitor.app (DerivedCategory.Q.obj S)).hom =
      e.hom ≫ DerivedCategory.Q.map ((S ◁ ε) ≫ (ρ_ S).hom) := by
    rw [d.tensorRightUnitor_comparison S, ← Category.assoc]
    have hnat := d.tensorIso_naturality (𝟙 S) ε (Cech.kFlat_extend_cechComplex f)
      (DerivedHomData.unit_kFlat (R := A))
    rw [DerivedCategory.Q.map_id, id_tensorHom] at hnat
    rw [hnat, Category.assoc, ← Functor.map_comp]
  have hbij : Function.Bijective (fun a : DerivedCategory.Q.obj S ⟶ E =>
      d.tensor.map (show (DerivedCategory.Q.obj S, DerivedCategory.Q.obj C) ⟶
          (DerivedCategory.Q.obj S, DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ))) from
          (𝟙 (DerivedCategory.Q.obj S), DerivedCategory.Q.map ε)) ≫
        (d.tensorRightUnitor.app (DerivedCategory.Q.obj S)).hom ≫ a) := by
    have h := bijective_precomp_single_whiskerLeft_cechAugmentation A f E hE n
    convert (bijective_precomp_hom e).comp h using 1
    ext a
    dsimp only [Function.comp_apply]
    rw [← Category.assoc, heq, Category.assoc]
  have hn (a : DerivedCategory.Q.obj S ⟶ E) :
      d.homEquiv (DerivedCategory.Q.obj S) (CechCompletion.extendedCechObject A f) E
        (a ≫ (cechUnit A f).app E) =
      d.tensor.map (show (DerivedCategory.Q.obj S, DerivedCategory.Q.obj C) ⟶
          (DerivedCategory.Q.obj S, DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ))) from
          (𝟙 (DerivedCategory.Q.obj S), DerivedCategory.Q.map ε)) ≫
        (d.tensorRightUnitor.app (DerivedCategory.Q.obj S)).hom ≫ a := by
    let u : E ⟶ d.hom.obj (Opposite.op (CechCompletion.extendedCechObject A f), E) :=
      (cechUnit A f).app E
    change d.homEquiv (DerivedCategory.Q.obj S) (CechCompletion.extendedCechObject A f) E (a ≫ u) = _
    rw [d.homEquiv_naturality_left]
    have hu : d.homEquiv E (CechCompletion.extendedCechObject A f) E u =
        d.tensor.map (show (E, CechCompletion.extendedCechObject A f) ⟶
            (E, DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ))) from
            (𝟙 E, DerivedCategory.Q.map ε)) ≫
          (d.tensorRightUnitor.app E).hom :=
      homEquiv_cechUnit_app A f E
    rw [hu, ← Category.assoc, d.tensor_map_comp, Category.comp_id, Category.id_comp]
    have hnat : d.tensor.map (a, 𝟙 (DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{0} A) ℤ)))) ≫
        (d.tensorRightUnitor.app E).hom =
      (d.tensorRightUnitor.app (DerivedCategory.Q.obj S)).hom ≫ a :=
      d.tensorRightUnitor.hom.naturality a
    rw [← hnat, ← Category.assoc, d.tensor_map_comp, Category.id_comp, Category.comp_id]
  constructor
  · intro a b hab
    apply hbij.injective
    exact (hn a).symm.trans ((congrArg (d.homEquiv _ _ E) hab).trans (hn b))
  · intro b
    obtain ⟨a, ha⟩ := hbij.surjective (d.homEquiv _ _ E b)
    exact ⟨a, (d.homEquiv _ _ E).injective ((hn a).trans ha)⟩

private theorem isZero_of_single_hom_eq_zero
    (A : Type) [Ring A] (E : DerivedCategory (ModuleCat.{0} A))
    (h : ∀ n : ℤ, ∀ g : DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)) ⟶ E,
      g = 0) : IsZero E := by
  let K := DerivedCategory.Q.objPreimage E
  let e := DerivedCategory.Q.objObjPreimageIso E
  have hz (n : ℤ) : IsZero (K.homology n) := by
    have hm (a : ModuleCat.of A A ⟶ K.homology n) : a = 0 := by
      let b := Projective.factorThru a (K.homologyπ n)
      let g := HomologicalComplex.mkHomFromSingle (b ≫ K.iCycles n)
        (by intro i _hi; simp [Category.assoc])
      have hg : DerivedCategory.Q.map g = 0 := by
        apply (cancel_mono e.hom).mp
        simpa using h n (DerivedCategory.Q.map g ≫ e.hom)
      have hh : HomologicalComplex.homologyMap g n = 0 := by
        have hh := DerivedCategory.homologyFunctorFactors_hom_naturality g n
        rw [hg, Functor.map_zero, zero_comp] at hh
        exact (cancel_epi ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) n).hom.app _)).mp
          (by simpa using hh.symm)
      have hb := CechCompletion.singleObjHomologySelfIso_inv_comp_homologyMap_mkHomFromSingle
        K (ModuleCat.of A A) n b
      change (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n
        (ModuleCat.of A A)).inv ≫ HomologicalComplex.homologyMap g n = b ≫ K.homologyπ n at hb
      rw [hh, comp_zero] at hb
      dsimp only [b] at hb
      rw [Projective.factorThru_comp] at hb
      exact hb.symm
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply subsingleton_of_forall_eq 0
    intro x
    have hx := ConcreteCategory.congr_hom
      (hm (ModuleCat.ofHom (LinearMap.toSpanSingleton A (K.homology n) x))) 1
    change (1 : A) • x = 0 at hx
    simpa only [one_smul] using hx
  have hq (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) n).obj
      (DerivedCategory.Q.obj K)) :=
    (hz n).of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) n).app K)
  have : IsIso (0 : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj K) := by
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro n
    rw [Functor.map_zero]
    exact (hq n).isIso (hq n) _
  have hi : 𝟙 (DerivedCategory.Q.obj K) = 0 := by
    simpa only [zero_comp] using
      (IsIso.hom_inv_id (0 : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj K)).symm
  exact ((IsZero.iff_id_eq_zero _).mpr hi).of_iso e.symm

private theorem isIso_of_bijective_single_tests
    (A : Type) [Ring A] {X Y : DerivedCategory (ModuleCat.{0} A)} (u : X ⟶ Y)
    (h : ∀ n : ℤ, Function.Bijective (fun a : DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)) ⟶ X =>
      a ≫ u)) : IsIso u := by
  have hi (n : ℤ) (a : DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)) ⟶ X⟦(1 : ℤ)⟧)
      (ha : a ≫ u⟦(1 : ℤ)⟧' = 0) : a = 0 := by
    let S := (DerivedCategory.singleFunctor (ModuleCat.{0} A) n).obj (ModuleCat.of A A)
    let adj := (shiftEquiv' (DerivedCategory (ModuleCat.{0} A)) (-1) 1 (by omega)).toAdjunction
    have : (shiftEquiv' (DerivedCategory (ModuleCat.{0} A)) (-1) 1 (by omega)).functor.Additive :=
      inferInstanceAs ((shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (-1 : ℤ)).Additive)
    let e := ((DerivedCategory.singleFunctors (ModuleCat.{0} A)).shiftIso (-1) (n + 1) n
      (by omega)).app (ModuleCat.of A A)
    have hh : e.inv ≫ (adj.homEquiv S X).symm a = 0 := by
      apply (h (n + 1)).injective
      change (e.inv ≫ (adj.homEquiv S X).symm a) ≫ u = 0 ≫ u
      rw [Category.assoc, ← adj.homEquiv_naturality_right_symm]
      change e.inv ≫ (adj.homEquiv S Y).symm (a ≫ u⟦(1 : ℤ)⟧') = 0 ≫ u
      rw [ha]
      simp only [adj.homAddEquiv_symm_zero, comp_zero, zero_comp]
    have hh' : (adj.homEquiv S X).symm a = 0 := by
      apply (cancel_epi e.inv).mp
      simpa using hh
    apply (adj.homEquiv S X).symm.injective
    simpa only [adj.homAddEquiv_symm_zero] using hh'
  obtain ⟨Z, g, k, hT⟩ := Pretriangulated.distinguished_cocone_triangle u
  let T := Pretriangulated.Triangle.mk u g k
  apply (Pretriangulated.Triangle.isZero₃_iff_isIso₁ T hT).mp
  apply isZero_of_single_hom_eq_zero A Z
  intro n a
  have hak : a ≫ k = 0 := hi n (a ≫ k) (by
    rw [Category.assoc]
    exact (congrArg (a ≫ ·) (Pretriangulated.comp_distTriang_mor_zero₃₁ T hT)).trans comp_zero)
  obtain ⟨b, hb⟩ := Pretriangulated.Triangle.coyoneda_exact₃ T hT a hak
  obtain ⟨c, hc⟩ := (h n).surjective b
  rw [hb, ← hc, Category.assoc]
  exact (congrArg (c ≫ ·) (Pretriangulated.comp_distTriang_mor_zero₁₂ T hT)).trans comp_zero

/-- Paper: Complete I.3.5.3.1, p. 102 (completion in the coefficient change). The explicit
Čech completion unit is an isomorphism on every derived-complete object. -/
theorem isIso_cechUnit_of_isDerivedComplete
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) :
    IsIso ((cechUnit A f).app E) :=
  isIso_of_bijective_single_tests A _ (bijective_postcomp_cechUnit_single A f E hE)

/-- The reflection unit `derivedCompletionUnit` is invertible on every derived-complete object. -/
private theorem isIso_derivedCompletionUnit_of_isDerivedComplete
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) :
    IsIso ((DerivedCompletion.derivedCompletionUnit A f).app E) := by
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  obtain ⟨r, hr⟩ := (hu E E hE).surjective (𝟙 E)
  dsimp only at hr
  refine ⟨⟨r, hr, (hu E _ (hc E)).injective ?_⟩⟩
  change (DerivedCompletion.derivedCompletionUnit A f).app E ≫
      (r ≫ (DerivedCompletion.derivedCompletionUnit A f).app E) =
    (DerivedCompletion.derivedCompletionUnit A f).app E ≫ 𝟙 _
  rw [← Category.assoc, hr]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The natural transformation from `derivedCompletionFunctor` to itself sending
`derivedCompletionUnit` to `cechUnit`. -/
private def derivedCompletionUnitToCechUnit
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) :
    DerivedCompletion.derivedCompletionFunctor A f ⟶
      DerivedCompletion.derivedCompletionFunctor A f where
  app K :=
    ((DerivedCompletion.derivedCompletion_isReflection A f).2 K _
      ((DerivedCompletion.derivedCompletion_isReflection A f).1 K)).surjective
      ((cechUnit A f).app K) |>.choose
  naturality {K L} g := by
    obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
    let η₀ := DerivedCompletion.derivedCompletionUnit A f
    let F := DerivedCompletion.derivedCompletionFunctor A f
    let α (X) := (hu X (F.obj X) (hc X)).surjective ((cechUnit A f).app X) |>.choose
    have hα (X) : η₀.app X ≫ α X = (cechUnit A f).app X :=
      (hu X (F.obj X) (hc X)).surjective ((cechUnit A f).app X) |>.choose_spec
    apply (hu K (F.obj L) (hc L)).injective
    change η₀.app K ≫ F.map g ≫ α L = η₀.app K ≫ α K ≫ F.map g
    rw [← Category.assoc, ← η₀.naturality g, Category.assoc, hα L,
      ← Category.assoc, hα K, (cechUnit A f).naturality g]

private theorem derivedCompletionUnit_comp_toCechUnit
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) :
    DerivedCompletion.derivedCompletionUnit A f ≫
      derivedCompletionUnitToCechUnit A f = cechUnit A f := by
  ext K
  exact ((DerivedCompletion.derivedCompletion_isReflection A f).2 K _
    ((DerivedCompletion.derivedCompletion_isReflection A f).1 K)).surjective
    ((cechUnit A f).app K) |>.choose_spec

private theorem isIso_derivedCompletionUnitToCechUnit
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) :
    IsIso (derivedCompletionUnitToCechUnit A f) := by
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  let F := DerivedCompletion.derivedCompletionFunctor A f
  let η₀ := DerivedCompletion.derivedCompletionUnit A f
  let α := derivedCompletionUnitToCechUnit A f
  have hcomplete (E : DerivedCategory (ModuleCat.{0} A))
      (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) : IsIso (α.app E) := by
    have h1 : IsIso (η₀.app E) := isIso_derivedCompletionUnit_of_isDerivedComplete A f E hE
    have h2 : IsIso ((cechUnit A f).app E) := isIso_cechUnit_of_isDerivedComplete A f E hE
    have hcomp : η₀.app E ≫ α.app E = (cechUnit A f).app E :=
      congrArg (fun τ => τ.app E) (derivedCompletionUnit_comp_toCechUnit A f)
    have h3 : IsIso (η₀.app E ≫ α.app E) := by rw [hcomp]; exact h2
    exact IsIso.of_isIso_comp_left (η₀.app E) (α.app E)
  have hmap (K : DerivedCategory (ModuleCat.{0} A)) : IsIso (F.map (η₀.app K)) := by
    have heq : F.map (η₀.app K) = η₀.app (F.obj K) := by
      apply (hu K (F.obj (F.obj K)) (hc (F.obj K))).injective
      exact (η₀.naturality (η₀.app K)).symm
    rw [heq]
    exact isIso_derivedCompletionUnit_of_isDerivedComplete A f (F.obj K) (hc K)
  have happ (K : DerivedCategory (ModuleCat.{0} A)) : IsIso (α.app K) := by
    have hnat : F.map (η₀.app K) ≫ α.app (F.obj K) = α.app K ≫ F.map (η₀.app K) :=
      α.naturality (η₀.app K)
    have : IsIso (F.map (η₀.app K)) := hmap K
    have : IsIso (α.app (F.obj K)) := hcomplete (F.obj K) (hc K)
    have hcomp : IsIso (α.app K ≫ F.map (η₀.app K)) := by rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_right (α.app K) (F.map (η₀.app K))
  exact NatIso.isIso_of_isIso_app α

/-- The canonical natural automorphism of `derivedCompletionFunctor A f` intertwining the
explicit Čech completion unit `cechUnit A f` with `DerivedCompletion.derivedCompletionUnit A f`. -/
def cechUnitToDerivedCompletionUnitIso
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) :
    DerivedCompletion.derivedCompletionFunctor A f ≅
      DerivedCompletion.derivedCompletionFunctor A f :=
  (@asIso _ _ _ _ (derivedCompletionUnitToCechUnit A f)
    (isIso_derivedCompletionUnitToCechUnit A f)).symm

/-- Composing `cechUnit A f` with `cechUnitToDerivedCompletionUnitIso A f` recovers
`DerivedCompletion.derivedCompletionUnit A f`. -/
theorem cechUnit_comp_toDerivedCompletionUnitIso
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) :
    cechUnit A f ≫ (cechUnitToDerivedCompletionUnitIso A f).hom =
      DerivedCompletion.derivedCompletionUnit A f := by
  dsimp only [cechUnitToDerivedCompletionUnitIso, Iso.symm_hom, asIso_inv]
  rw [← derivedCompletionUnit_comp_toCechUnit A f, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- There is a unique natural automorphism of `derivedCompletionFunctor A f` carrying
`cechUnit A f` to `DerivedCompletion.derivedCompletionUnit A f`. -/
theorem exists_iso_cechUnit_derivedCompletionUnit
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) :
    ∃! θ : DerivedCompletion.derivedCompletionFunctor A f ≅
      DerivedCompletion.derivedCompletionFunctor A f,
      cechUnit A f ≫ θ.hom = DerivedCompletion.derivedCompletionUnit A f := by
  refine ⟨cechUnitToDerivedCompletionUnitIso A f,
    cechUnit_comp_toDerivedCompletionUnitIso A f, ?_⟩
  intro θ hθ
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  have hinv : θ.inv = derivedCompletionUnitToCechUnit A f := by
    ext K
    apply (hu K _ (hc K)).injective
    have h1 : (DerivedCompletion.derivedCompletionUnit A f).app K ≫ θ.inv.app K =
        (cechUnit A f).app K := by
      have hθK := congrArg (fun τ => τ.app K) hθ
      change (cechUnit A f).app K ≫ θ.hom.app K =
        (DerivedCompletion.derivedCompletionUnit A f).app K at hθK
      rw [← hθK, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have h2 : (DerivedCompletion.derivedCompletionUnit A f).app K ≫
        (derivedCompletionUnitToCechUnit A f).app K = (cechUnit A f).app K :=
      congrArg (fun τ => τ.app K) (derivedCompletionUnit_comp_toCechUnit A f)
    exact h1.trans h2.symm
  apply Iso.ext
  have hhom : θ.inv = (cechUnitToDerivedCompletionUnitIso A f).inv := hinv
  have hcancel : θ.hom ≫ (cechUnitToDerivedCompletionUnitIso A f).inv = 𝟙 _ := by
    rw [← hhom, θ.hom_inv_id]
  simpa only [Category.id_comp] using (Iso.comp_inv_eq _).mp hcancel

/-- The explicit Čech augmentation unit `cechUnit A f` exhibits `derivedCompletionFunctor A f`
as the reflection into the derived-complete objects. -/
theorem cechUnit_isReflection
    (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) :
    (∀ K, IsDerivedComplete (Ideal.span (Set.range f))
      ((DerivedCompletion.derivedCompletionFunctor A f).obj K)) ∧
    ∀ (K E : DerivedCategory (ModuleCat.{0} A)),
      IsDerivedComplete (Ideal.span (Set.range f)) E →
        Function.Bijective
          (fun g : (DerivedCompletion.derivedCompletionFunctor A f).obj K ⟶ E =>
            (cechUnit A f).app K ≫ g) := by
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  refine ⟨hc, fun K E hE => ?_⟩
  let θ := cechUnitToDerivedCompletionUnitIso A f
  have hcomp : (fun g : (DerivedCompletion.derivedCompletionFunctor A f).obj K ⟶ E =>
      (cechUnit A f).app K ≫ g) =
    (fun g => (DerivedCompletion.derivedCompletionUnit A f).app K ≫ g) ∘
      (fun g => θ.inv.app K ≫ g) := by
    funext g
    dsimp only [Function.comp_apply]
    rw [← Category.assoc]
    have h1 : (DerivedCompletion.derivedCompletionUnit A f).app K ≫ θ.inv.app K =
        (cechUnit A f).app K := by
      have h2 := congrArg (fun τ => τ.app K) (cechUnit_comp_toDerivedCompletionUnitIso A f)
      change (cechUnit A f).app K ≫ θ.hom.app K =
        (DerivedCompletion.derivedCompletionUnit A f).app K at h2
      rw [← h2, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [h1]
  rw [hcomp]
  exact (hu K E hE).comp (bijective_precomp_hom (θ.app K).symm)

end CechUnitComplete

/-! ## Diagram-level unit, evaluation formula, and invertibility -/

section DiagramUnit

variable (I : Type) [SmallCategory I] (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (T := I) (c := ComplexShape.up ℤ)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
The strict diagramwise unit from a complex of diagrams to its valuewise resolved Čech Hom
complexes. -/
def completeValuesUnit :
    𝟭 (CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) ⟶ completeValues I A f where
  app K :=
    { f := fun n =>
        { app := fun i => ((cechHomResolvedUnit A f).app ((cofc).obj K |>.obj i)).f n
          naturality := fun {i j} v => by
            have h := congrArg (fun φ => φ.f n)
              ((cechHomResolvedUnit A f).naturality (((cofc).obj K).map v))
            exact h }
      comm' := fun n m _ => by
        ext i : 2
        exact ((cechHomResolvedUnit A f).app (((cofc).obj K).obj i)).comm n m }
  naturality {K L} g := by
    ext n i : 3
    have h := congrArg (fun φ => φ.f n)
      ((cechHomResolvedUnit A f).naturality (((cofc).map g).app i))
    exact h

theorem completeValuesUnit_app_f_app (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ)
    (n : ℤ) (i : I) :
    (((completeValuesUnit I A f).app K).f n).app i =
      ((cechHomResolvedUnit A f).app (((cofc).obj K).obj i)).f n := by
  rfl

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
The unit natural transformation for valuewise derived completion on coherent diagrams. -/
def completeDiagramUnit :
    𝟭 (DerivedCategory (I ⥤ ModuleCat.{0} A)) ⟶ completeDiagram I A f := by
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
      (completeValues I A f ⋙ DerivedCategory.Q) (completeDiagram I A f) :=
    ⟨completeDiagramQ I A f⟩
  exact Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
    DerivedCategory.Q (completeValues I A f ⋙ DerivedCategory.Q)
    (𝟭 _) (completeDiagram I A f)
    (Functor.whiskerRight (completeValuesUnit I A f) DerivedCategory.Q)

/-- On the image of a complex of diagrams, `completeDiagramUnit` is computed by the strict
diagramwise unit `completeValuesUnit` composed with `(completeDiagramQ I A f).inv`. -/
theorem completeDiagramUnit_app_Q (X : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (completeDiagramUnit I A f).app (DerivedCategory.Q.obj X) =
      DerivedCategory.Q.map ((completeValuesUnit I A f).app X) ≫
        (completeDiagramQ I A f).inv.app X := by
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
      (completeValues I A f ⋙ DerivedCategory.Q) (completeDiagram I A f) :=
    ⟨completeDiagramQ I A f⟩
  change (Localization.liftNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
      DerivedCategory.Q (completeValues I A f ⋙ DerivedCategory.Q)
      (𝟭 _) (completeDiagram I A f)
      (Functor.whiskerRight (completeValuesUnit I A f) DerivedCategory.Q)).app
      (DerivedCategory.Q.obj X) = _
  rw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.id_iso, Functor.rightUnitor_hom_app, Functor.whiskerRight_app]
  exact Category.id_comp _

private theorem isDerivedComplete_of_iso {J : Ideal A}
    {K L : DerivedCategory (ModuleCat.{0} A)} (e : K ≅ L)
    (hK : IsDerivedComplete J K) : IsDerivedComplete J L := by
  intro g hg
  have : IsIso (oneSubSmulShift K g) := hK g hg
  have hpi : IsIso (Limits.Pi.map (fun _ : ℕ => e.hom)) :=
    ⟨Limits.Pi.map (fun _ : ℕ => e.inv), by ext n; simp, by ext n; simp⟩
  have hcomp : IsIso (Limits.Pi.map (fun _ : ℕ => e.hom) ≫ oneSubSmulShift L g) := by
    rw [← oneSubSmulShift_naturality g e.hom]
    infer_instance
  exact IsIso.of_isIso_comp_left (Limits.Pi.map (fun _ : ℕ => e.hom)) (oneSubSmulShift L g)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
If every evaluation of a coherent diagram `K` is derived complete along `f`, then the
valuewise completion unit `(completeDiagramUnit I A f).app K` is an isomorphism. -/
theorem isIso_completeDiagramUnit (K : DerivedCategory (I ⥤ ModuleCat.{0} A))
    (hK : ∀ i : I, IsDerivedComplete (Ideal.span (Set.range f))
      (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K)) :
    IsIso ((completeDiagramUnit I A f).app K) := by
  let X := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj X ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have hQ : IsIso ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj X)) := by
    rw [completeDiagramUnit_app_Q]
    suffices hval : IsIso (DerivedCategory.Q.map ((completeValuesUnit I A f).app X)) by
      infer_instance
    rw [isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    change QuasiIso ((cechHomResolvedUnit A f).app (((cofc).obj X).obj i))
    rw [← isIso_Q_map_iff_quasiIso]
    have hcomp : IsDerivedComplete (Ideal.span (Set.range f))
        (DerivedCategory.Q.obj (((cofc).obj X).obj i)) := by
      let ev := ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory
      let iso1 : ev.obj (DerivedCategory.Q.obj X) ≅
          DerivedCategory.Q.obj (((cofc).obj X).obj i) :=
        ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategoryFactors.app X
      exact isDerivedComplete_of_iso A ((ev.mapIso e).symm ≪≫ iso1) (hK i)
    have hunit : IsIso ((cechUnit A f).app (DerivedCategory.Q.obj (((cofc).obj X).obj i))) :=
      isIso_cechUnit_of_isDerivedComplete A f _ hcomp
    have hprod : IsIso (DerivedCategory.Q.map ((cechHomResolvedUnit A f).app (((cofc).obj X).obj i)) ≫
        (cechHomResolvedIso A f).hom.app (((cofc).obj X).obj i)) := by
      rw [Q_map_cechHomResolvedUnit_comp]
      exact hunit
    exact IsIso.of_isIso_comp_right _ ((cechHomResolvedIso A f).hom.app (((cofc).obj X).obj i))
  have hnat := (completeDiagramUnit I A f).naturality e.hom
  change e.hom ≫ (completeDiagramUnit I A f).app K =
    (completeDiagramUnit I A f).app (DerivedCategory.Q.obj X) ≫
      (completeDiagram I A f).map e.hom at hnat
  have hprod : IsIso (e.hom ≫ (completeDiagramUnit I A f).app K) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left e.hom ((completeDiagramUnit I A f).app K)

/-- Transparent local evaluation isomorphism for `completeDiagram`, constructed identically
to `completeDiagramEval` from `cechHomResolvedIso`. -/
def completeDiagramEvalIso :
    completeDiagram I A f ⋙ derivedEval I (ModuleCat.{0} A) ≅
      derivedEval I (ModuleCat.{0} A) ⋙
        (Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ completeDiagram I A f ⋙ derivedEval I (ModuleCat.{0} A))
    (DerivedCategory.Q ⋙ derivedEval I (ModuleCat.{0} A) ⋙
      (Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f)) _ _
    (Functor.isoWhiskerRight (completeDiagramQ I A f) (derivedEval I (ModuleCat.{0} A)) ≪≫
      Functor.isoWhiskerLeft (completeValues I A f) (derivedEvalQ I _) ≪≫
      (Functor.isoWhiskerLeft cofc ((Functor.whiskeringRight I _ _).mapIso
        (cechHomResolvedIso A f)) : _) ≪≫
      Functor.isoWhiskerRight (derivedEvalQ I _).symm
        ((Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f)))

theorem completeDiagramEvalIso_hom_app_Q (X : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (completeDiagramEvalIso I A f).hom.app (DerivedCategory.Q.obj X) =
      (derivedEval I (ModuleCat.{0} A)).map ((completeDiagramQ I A f).hom.app X) ≫
        (derivedEvalQ I (ModuleCat.{0} A)).hom.app ((completeValues I A f).obj X) ≫
        ((Functor.whiskeringRight I _ _).map (cechHomResolvedIso A f).hom).app ((cofc).obj X) ≫
        ((Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f)).map
          ((derivedEvalQ I (ModuleCat.{0} A)).inv.app X) := by
  simp only [completeDiagramEvalIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
Under `completeDiagramEvalIso`, `completeDiagramUnit` evaluates to the explicit Čech
completion unit `cechUnit` on all objects and arrows of the diagram simultaneously. -/
theorem completeDiagramUnit_eval_iso :
    Functor.whiskerRight (completeDiagramUnit I A f) (derivedEval I (ModuleCat.{0} A)) ≫
        (completeDiagramEvalIso I A f).hom =
      Functor.whiskerLeft (derivedEval I (ModuleCat.{0} A))
        ((Functor.whiskeringRight I _ _).map (cechUnit A f)) := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ)) (fun X => ?_)
  let W := (Functor.whiskeringRight I (DerivedCategory (ModuleCat.{0} A))
    (DerivedCategory (ModuleCat.{0} A))).obj (DerivedCompletion.derivedCompletionFunctor A f)
  let m : (cofc ⋙ (Functor.whiskeringRight I _ _).obj DerivedCategory.Q).obj
        ((completeValues I A f).obj X) ⟶
      W.obj ((cofc ⋙ (Functor.whiskeringRight I _ _).obj DerivedCategory.Q).obj X) :=
    ((Functor.whiskeringRight I _ _).map (cechHomResolvedIso A f).hom).app ((cofc).obj X)
  have heval : (completeDiagramEvalIso I A f).hom.app (DerivedCategory.Q.obj X) =
      (derivedEval I (ModuleCat.{0} A)).map ((completeDiagramQ I A f).hom.app X) ≫
        (derivedEvalQ I (ModuleCat.{0} A)).hom.app ((completeValues I A f).obj X) ≫
        m ≫ W.map ((derivedEvalQ I (ModuleCat.{0} A)).inv.app X) :=
    completeDiagramEvalIso_hom_app_Q I A f X
  have hcancel :
      (derivedEval I (ModuleCat.{0} A)).map
          (DerivedCategory.Q.map ((completeValuesUnit I A f).app X) ≫
            (completeDiagramQ I A f).inv.app X) ≫
        (derivedEval I (ModuleCat.{0} A)).map ((completeDiagramQ I A f).hom.app X) =
      (derivedEval I (ModuleCat.{0} A)).map
        (DerivedCategory.Q.map ((completeValuesUnit I A f).app X)) := by
    rw [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg (derivedEval I (ModuleCat.{0} A)).map (Category.comp_id _)
  have hnat :
      (derivedEval I (ModuleCat.{0} A)).map
          (DerivedCategory.Q.map ((completeValuesUnit I A f).app X)) ≫
        (derivedEvalQ I (ModuleCat.{0} A)).hom.app ((completeValues I A f).obj X) =
      (derivedEvalQ I (ModuleCat.{0} A)).hom.app X ≫
        (cofc ⋙ (Functor.whiskeringRight I _ _).obj DerivedCategory.Q).map
          ((completeValuesUnit I A f).app X) :=
    (derivedEvalQ I (ModuleCat.{0} A)).hom.naturality ((completeValuesUnit I A f).app X)
  have hmid :
      (cofc ⋙ (Functor.whiskeringRight I _ _).obj DerivedCategory.Q).map
          ((completeValuesUnit I A f).app X) ≫ m =
      ((Functor.whiskeringRight I _ _).map (cechUnit A f)).app
        ((cofc ⋙ (Functor.whiskeringRight I _ _).obj DerivedCategory.Q).obj X) := by
    ext i
    exact Q_map_cechHomResolvedUnit_comp A f (((cofc).obj X).obj i)
  have hnat2 :
      ((Functor.whiskeringRight I _ _).map (cechUnit A f)).app
          ((cofc ⋙ (Functor.whiskeringRight I _ _).obj DerivedCategory.Q).obj X) ≫
        W.map ((derivedEvalQ I (ModuleCat.{0} A)).inv.app X) =
      (derivedEvalQ I (ModuleCat.{0} A)).inv.app X ≫
        ((Functor.whiskeringRight I _ _).map (cechUnit A f)).app
          ((derivedEval I (ModuleCat.{0} A)).obj (DerivedCategory.Q.obj X)) :=
    (((Functor.whiskeringRight I _ _).map (cechUnit A f)).naturality
      ((derivedEvalQ I (ModuleCat.{0} A)).inv.app X)).symm
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    completeDiagramUnit_app_Q, heval]
  rw [← Category.assoc, hcancel, ← Category.assoc, hnat, Category.assoc,
    ← Category.assoc ((cofc ⋙ (Functor.whiskeringRight I _ _).obj DerivedCategory.Q).map _),
    hmid, hnat2, Iso.hom_inv_id_app_assoc]

/-- Pointwise evaluation isomorphism for `completeDiagram` at an index `i : I`. -/
def completeDiagramEvalAtIso (i : I) :
    completeDiagram I A f ⋙ ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory ≅
      ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory ⋙
        DerivedCompletion.derivedCompletionFunctor A f :=
  Functor.isoWhiskerLeft (completeDiagram I A f) (derivedEvalApp (ModuleCat.{0} A) i).symm ≪≫
    Functor.isoWhiskerRight (completeDiagramEvalIso I A f)
      ((evaluation I (DerivedCategory (ModuleCat.{0} A))).obj i) ≪≫
    Functor.isoWhiskerRight (derivedEvalApp (ModuleCat.{0} A) i)
      (DerivedCompletion.derivedCompletionFunctor A f)

/-- Pointwise evaluation of `completeDiagramUnit` at an index `i : I` recovers `cechUnit`. -/
theorem completeDiagramUnit_eval_at_iso (i : I)
    (K : DerivedCategory (I ⥤ ModuleCat.{0} A)) :
    ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.map
        ((completeDiagramUnit I A f).app K) ≫
      (completeDiagramEvalAtIso I A f i).hom.app K =
    (cechUnit A f).app (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K) := by
  dsimp only [completeDiagramEvalAtIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.symm_hom, evaluation_obj_obj, evaluation_obj_map]
  rw [← Category.assoc]
  have h1 := (derivedEvalApp (ModuleCat.{0} A) i).inv.naturality ((completeDiagramUnit I A f).app K)
  dsimp only [Functor.comp_map, Functor.id_obj, evaluation_obj_map] at h1
  rw [h1, Category.assoc]
  have h2 := congrArg (fun τ => (τ.app K).app i) (completeDiagramUnit_eval_iso I A f)
  change ((derivedEval I (ModuleCat.{0} A)).map ((completeDiagramUnit I A f).app K)).app i ≫
      ((completeDiagramEvalIso I A f).hom.app K).app i =
    (cechUnit A f).app (((derivedEval I (ModuleCat.{0} A)).obj K).obj i) at h2
  rw [reassoc_of% h2]
  have h3 := (cechUnit A f).naturality ((derivedEvalApp (ModuleCat.{0} A) i).hom.app K)
  dsimp only [Functor.id_map, Functor.comp_obj, evaluation_obj_obj] at h3
  rw [← h3, Iso.inv_hom_id_app_assoc]

/-- Composing `completeDiagramEvalAtIso` with the canonical reflection automorphism
`cechUnitToDerivedCompletionUnitIso` evaluates `completeDiagramUnit` to
`DerivedCompletion.derivedCompletionUnit`. -/
theorem completeDiagramUnit_eval_at_derivedCompletionUnit (i : I)
    (K : DerivedCategory (I ⥤ ModuleCat.{0} A)) :
    ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.map
        ((completeDiagramUnit I A f).app K) ≫
      (completeDiagramEvalAtIso I A f i).hom.app K ≫
      (cechUnitToDerivedCompletionUnitIso A f).hom.app
        (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K) =
    (DerivedCompletion.derivedCompletionUnit A f).app
      (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K) := by
  rw [← Category.assoc, completeDiagramUnit_eval_at_iso I A f i K]
  exact congrArg
    (fun τ : 𝟭 (DerivedCategory (ModuleCat.{0} A)) ⟶
        DerivedCompletion.derivedCompletionFunctor A f =>
      τ.app (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K))
    (cechUnit_comp_toDerivedCompletionUnitIso A f)

/-- Pointwise evaluation isomorphism for `completeDiagram` at an index `i : I`, formed from
the upstream `completeDiagramEval`. -/
def completeDiagramEvalAt (i : I) :
    completeDiagram I A f ⋙ ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory ≅
      ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory ⋙
        DerivedCompletion.derivedCompletionFunctor A f :=
  Functor.isoWhiskerLeft (completeDiagram I A f) (derivedEvalApp (ModuleCat.{0} A) i).symm ≪≫
    Functor.isoWhiskerRight (completeDiagramEval I A f)
      ((evaluation I (DerivedCategory (ModuleCat.{0} A))).obj i) ≪≫
    Functor.isoWhiskerRight (derivedEvalApp (ModuleCat.{0} A) i)
      (DerivedCompletion.derivedCompletionFunctor A f)

/-- If the upstream `cechHomResolved` and `completeDiagramEval` satisfy their defining
component formulas, then `completeDiagramEval` equals `completeDiagramEvalIso`. -/
theorem completeDiagramEval_eq_iso_of_app_Q
    (hres : ∀ M : CochainComplex (ModuleCat.{0} A) ℤ,
      (cechHomResolved A f).hom.app M = (cechHomResolvedIso A f).hom.app M)
    (heval : ∀ X : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ,
      (completeDiagramEval I A f).hom.app (DerivedCategory.Q.obj X) =
        (derivedEval I (ModuleCat.{0} A)).map ((completeDiagramQ I A f).hom.app X) ≫
          (derivedEvalQ I (ModuleCat.{0} A)).hom.app ((completeValues I A f).obj X) ≫
          ((Functor.whiskeringRight I _ _).map (cechHomResolved A f).hom).app ((cofc).obj X) ≫
          ((Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f)).map
            ((derivedEvalQ I (ModuleCat.{0} A)).inv.app X)) :
    completeDiagramEval I A f = completeDiagramEvalIso I A f := by
  apply Iso.ext
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ)) (fun X => ?_)
  rw [heval X, completeDiagramEvalIso_hom_app_Q I A f X]
  have hnat : (cechHomResolved A f).hom = (cechHomResolvedIso A f).hom := by
    ext M
    exact hres M
  rw [hnat]

/-- If the upstream `completeDiagramEval` coincides with `completeDiagramEvalIso`, then
`completeDiagramUnit` evaluates to `cechUnit` through `completeDiagramEval` itself. -/
theorem completeDiagramUnit_eval_of_eq
    (heq : completeDiagramEval I A f = completeDiagramEvalIso I A f) :
    Functor.whiskerRight (completeDiagramUnit I A f) (derivedEval I (ModuleCat.{0} A)) ≫
        (completeDiagramEval I A f).hom =
      Functor.whiskerLeft (derivedEval I (ModuleCat.{0} A))
        ((Functor.whiskeringRight I _ _).map (cechUnit A f)) := by
  rw [heq]
  exact completeDiagramUnit_eval_iso I A f

/-- Pointwise evaluation of `completeDiagramUnit` through `completeDiagramEvalAt` when
`completeDiagramEval` coincides with `completeDiagramEvalIso`. -/
theorem completeDiagramUnit_eval_at_of_eq
    (heq : completeDiagramEval I A f = completeDiagramEvalIso I A f) (i : I)
    (K : DerivedCategory (I ⥤ ModuleCat.{0} A)) :
    ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.map
        ((completeDiagramUnit I A f).app K) ≫
      (completeDiagramEvalAt I A f i).hom.app K =
    (cechUnit A f).app (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K) := by
  have hat : completeDiagramEvalAt I A f i = completeDiagramEvalAtIso I A f i := by
    unfold completeDiagramEvalAt completeDiagramEvalAtIso
    rw [heq]
  rw [hat]
  exact completeDiagramUnit_eval_at_iso I A f i K

end DiagramUnit

end Masullo.Foundations.PrismaticSite.CoherentChange
