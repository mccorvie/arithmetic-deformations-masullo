module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Site
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Descent
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComparisonAtTheFibreProducts
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleStandardCoverings
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RestrictScalarsBaseChange
import StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleBaseChangeNaturality
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComplexAlongASliceFunctor
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComplexOverTheTerminalSlice
import StacksFrontier.CategoryTheory.Sites.Continuous.CoveringPullbacks

/-!
# Čech cohomology of forms at finite precision

Complete, Theorem II.3.8.3.1, pp. 209–210. On a finite affine cover of an affine formal étale
chart, the positive Čech cohomology of the sheaf of relative forms on the reductions modulo
`p^(n+1)` vanishes.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.CechSite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- Iterated fibre products of charts over a chart exist. -/
theorem formalEt_hasProduct {V : FormalEt Y} (E : PreZeroHypercover.{u} V) (m : ℕ)
    (i : Fin (m + 1) → E.I₀) : HasProduct (fun a => Over.mk (E.f (i a))) :=
  have := formalEt_hasPullbacks (Y := Y)
  Stacks.Sites.hasProduct_over_fin m _ (fun _ _ _ => inferInstance)

private theorem levelPost_preserves {V : FormalEt Y} (E : PreZeroHypercover.{u} V) (n m : ℕ)
    (i : Fin (m + 1) → E.I₀) :
    PreservesLimit (Discrete.functor (fun a => Over.mk (E.f (i a))))
      (Over.post (X := V) (levelEt Y n)) :=
  have := formalEt_hasPullbacks (Y := Y)
  have := levelEt_preserves (Y := Y) n
  Stacks.Sites.preservesLimit_fibreProducts_overPost (levelEt Y n) E
    (fun _ _ _ => inferInstance) (fun _ _ _ => inferInstance) m i

/-- The iterated fibre products of an affine cover are affine charts. -/
theorem AffineCover.product_mem {V : FormalEt Y} {E : PreZeroHypercover.{u} V}
    (h : AffineCover V E) (m : ℕ) (i : Fin (m + 1) → E.I₀) :
    letI := formalEt_hasProduct E m i
    (∏ᶜ (fun a => Over.mk (E.f (i a)))).left ∈ affineCharts Y := by
  let := formalEt_hasProduct E m i
  intro n
  let v := levelEt Y n
  let A : Fin (m + 1) → Over V := fun a => Over.mk (E.f (i a))
  have : IsAffine (v.obj V) := h.target n
  have : PreservesLimit (Discrete.functor A) (Over.post (X := V) v) := levelPost_preserves E n m i
  have hF : ∀ a, IsAffineHom ((Over.post (X := V) v).obj (A a)).hom := fun a => by
    have : IsAffine ((Over.post (X := V) v).obj (A a)).left := h.source (i a) n
    exact isAffineHom_of_isAffine _
  have : IsAffineHom (∏ᶜ (fun a => (Over.post (X := V) v).obj (A a))).hom :=
    isAffineHom_over_finiteProduct _ hF
  have := isAffine_of_isAffineHom (∏ᶜ (fun a => (Over.post (X := V) v).obj (A a))).hom
  have e : v.obj (∏ᶜ A).left ≅ (∏ᶜ (fun a => (Over.post (X := V) v).obj (A a))).left :=
    (Over.forget (v.obj V)).mapIso (PreservesProduct.iso (Over.post (X := V) v) A)
  have : IsAffine (v.obj (∏ᶜ A).left) := IsAffine.of_isIso e.hom
  exact this

private theorem level_standard {V : FormalEt Y} {E : PreZeroHypercover.{u} V}
    (h : AffineCover V E) (n : ℕ) [IsAffine ((levelEt Y n).obj V)] :
    IsStandardCovering .etale (fun i => (levelEt Y n).obj (E.X i))
      (fun i => (levelEt Y n).map (E.f i)) := by
  refine ⟨h.finite, fun i => h.source i n, ?_, fun i => FormalEt.etale_map (E.f i) n⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, y, hy⟩ := h.surjective_level n x
  exact Set.mem_iUnion.mpr ⟨i, y, hy⟩

section Compare

variable (Y) in
/-- The abelian presheaf of relative forms at one precision. -/
private def levelAb (j n : ℕ) : (FormalEt Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (omegaLevel Y j n).obj ⋙ forget₂ (ModuleCat.{u + 1} C) AddCommGrpCat.{u + 1}

private theorem smul_pull {X X' Z : PadicFormalTarget P} (k : X' ⟶ X) (g : X ⟶ Z) (h : X' ⟶ Z)
    (e : h = k ≫ g) (j n : ℕ) (a : Γ(X.level n, ⊤)) (s : schemeForms (levelBase Z n) j) :
    formsSmul (levelBase X' n) j ((k.app n).appTop.hom a)
        (schemePull j (h.app n) (app_levelBase h n) s) =
      schemePull j (k.app n) (app_levelBase k n)
        (formsSmul (levelBase X n) j a (schemePull j (g.app n) (app_levelBase g n) s)) := by
  subst e
  rw [schemePull_smul]
  exact congrArg (formsSmul (levelBase X' n) j ((k.app n).appTop.hom a))
    (LinearMap.congr_fun (levelPull_comp k g j n) s)

variable (V : FormalEt Y) (j n : ℕ)

private def compareApp [IsAffine ((levelEt Y n).obj V)] (Z : (Over V)ᵒᵖ) :
    letI : Module Γ((levelEt Y n).obj V, ⊤) (schemeForms (levelBase V.obj n) j) := formsModule _ j
    ((Over.post (levelEt Y n)).op ⋙ baseChangeAbelianPresheaf ((levelEt Y n).obj V)
      (schemeForms (levelBase V.obj n) j)).obj Z ⟶ ((Over.forget V).op ⋙ levelAb Y j n).obj Z := by
  let : Module Γ((levelEt Y n).obj V, ⊤) (schemeForms (levelBase V.obj n) j) := formsModule _ j
  let : Module Γ((terminalOver ((levelEt Y n).obj V)).left, ⊤)
    (schemeForms (levelBase V.obj n) j) := formsModule (levelBase V.obj n) j
  let T := terminalOver ((levelEt Y n).obj V)
  let f : Z.unop.left.obj.level n ⟶ V.obj.level n := Z.unop.hom.left.app n
  let e : ULift.{u} Γ(T.left, ⊤) ≃+* Γ(V.obj.level n, ⊤) := ULift.ringEquiv
  let S := ((overAffineAlgΓBase T).obj ((Over.post (levelEt Y n)).obj Z.unop)).unop
  let i : S ≃+* Γ(Z.unop.left.obj.level n, ⊤) := RingEquiv.refl _
  let a := algebraMap (ULift.{u} Γ(T.left, ⊤)) S
  let b := f.appTop.hom
  let : Algebra Γ(V.obj.level n, ⊤) Γ(Z.unop.left.obj.level n, ⊤) := b.toAlgebra
  let := formsModule (levelBase V.obj n) j
  have hs : ∀ t, i (a t) = b (e t) :=
    overAffineAlgΓBase_algebraMap T ((Over.post (levelEt Y n)).obj Z.unop)
  exact AddCommGrpCat.ofHom ((formsBaseChange j f (app_levelBase Z.unop.hom.left n)).comp
    (Stacks.RingSquare.tensorMap a b e i hs Algebra.smul_def (fun _ _ => rfl) (fun _ _ => rfl)))

private theorem compare_bijective [hV : IsAffine ((levelEt Y n).obj V)] (Z : (Over V)ᵒᵖ)
    (h : IsAffine (Z.unop.left.obj.level n)) :
    Function.Bijective (compareApp V j n Z).hom := by
  have : IsAffine (V.obj.level n) := hV
  have := FormalEt.etale_map Z.unop.hom n
  let : Algebra Γ(V.obj.level n, ⊤) Γ(Z.unop.left.obj.level n, ⊤) :=
    (Z.unop.hom.left.app n).appTop.hom.toAlgebra
  let := formsModule (levelBase V.obj n) j
  let : Module Γ((terminalOver ((levelEt Y n).obj V)).left, ⊤)
    (schemeForms (levelBase V.obj n) j) := formsModule (levelBase V.obj n) j
  unfold compareApp
  dsimp only
  exact (formsBaseChange_bijective j _ (app_levelBase Z.unop.hom.left n)).comp
    (Stacks.RingSquare.bijective_tensorMap _ _ _ _ _ _ _ _)

private def compareTensor [IsAffine ((levelEt Y n).obj V)] :
    letI : Module Γ((levelEt Y n).obj V, ⊤) (schemeForms (levelBase V.obj n) j) := formsModule _ j
    (Over.post (levelEt Y n)).op ⋙ baseChangeAbelianPresheaf ((levelEt Y n).obj V)
      (schemeForms (levelBase V.obj n) j) ⟶ (Over.forget V).op ⋙ levelAb Y j n := by
  let : Module Γ((levelEt Y n).obj V, ⊤) (schemeForms (levelBase V.obj n) j) := formsModule _ j
  let : Module Γ((terminalOver ((levelEt Y n).obj V)).left, ⊤)
    (schemeForms (levelBase V.obj n) j) := formsModule (levelBase V.obj n) j
  refine { app := compareApp V j n, naturality := ?_ }
  intro Z Z' f
  apply AddCommGrpCat.hom_ext
  refine Stacks.Sites.addHom_ext_tmul
    (Rr := ULift.{u} Γ((terminalOver ((levelEt Y n).obj V)).left, ⊤)) ?_
  intro a s
  have hg : f.unop.left ≫ Z.unop.hom = Z'.unop.hom := Over.w f.unop
  exact smul_pull f.unop.left.left Z.unop.hom.left Z'.unop.hom.left
    (congrArg FormalEt.Hom.left hg.symm) j n a s

end Compare

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, at finite precision. The positive Čech
cohomology of relative forms vanishes on a finite affine cover of an affine chart. -/
theorem omegaLevel_cech {V : FormalEt Y} {E : PreZeroHypercover.{u} V} (h : AffineCover V E)
    (j n m : ℕ) (hm : 0 < m) :
    letI := fun q i => formalEt_hasProduct E q i
    IsZero (cechCohomology E ((omegaLevel Y j n).obj ⋙
      forget₂ (ModuleCat.{u + 1} C) AddCommGrpCat.{u + 1}) m) := by
  let := fun q i => formalEt_hasProduct E q i
  let X := (levelEt Y n).obj V
  have hV : IsAffine ((levelEt Y n).obj V) := h.target n
  let N := schemeForms (levelBase V.obj n) j
  let : Module Γ(X, ⊤) N := formsModule (levelBase V.obj n) j
  let : Module Γ((terminalOver X).left, ⊤) N := formsModule (levelBase V.obj n) j
  let v : Over V ⥤ Over X := Over.post (levelEt Y n)
  let B := sliceImageFamily E v
  have : ∀ (m : ℕ) (i : Fin (m + 1) → B.I₀), HasProduct (fun a => Over.mk (B.f (i a))) :=
    fun m i => Stacks.Sites.hasProduct_over_fin m _ (fun _ _ _ => inferInstance)
  have : HasFiniteLimits (Over (Over.mk (𝟙 X))) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : ∀ (m : ℕ) (i : Fin (m + 1) → (toTerminalSliceFamily B).I₀),
      HasProduct (fun a => Over.mk ((toTerminalSliceFamily B).f (i a))) :=
    fun _ _ => inferInstance
  have hiso : ∀ (m : ℕ) (i : Fin (m + 1) → E.I₀),
      IsIso (cechProductMapOfSliceFunctor E v m i) := fun m i => by
    have : PreservesLimit (Discrete.functor (fun a => Over.mk (E.f (i a)))) v :=
      levelPost_preserves E n m i
    exact isIso_cechProductMapOfSliceFunctor E v m i
  have hslice := isZero_sliceCechCohomology_of_isZero_of_sliceFunctor E v
    (baseChangeAbelianPresheaf X N) hiso m
    (isZero_sliceCechCohomology_of_isZero_cechCohomology_toTerminalSliceFamily
      B (baseChangeAbelianPresheaf X N) m
      (isZero_cechCohomology_succ_baseChange_of_smallFamily X N .etale
        (toTerminalSliceFamily B) (level_standard h n) m hm))
  refine isZero_cechCohomology_of_isoAtFibreProducts E (compareTensor V j n) ?_ m hslice
  intro q i
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (compare_bijective V j n _ (h.product_mem q i n))

end Masullo.ADIV.PrimeComparison.LineCohomology
