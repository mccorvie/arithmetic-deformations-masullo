module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
public import Masullo.Foundations.ChartSite.RingSheaf
import Masullo.Foundations.ChartSite.Zariski
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.AbelianPullbackExact.LanCriterion
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationShriekExact
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
import StacksFrontier.AlgebraicGeometry.Topologies.FpqcQuasicoherentAffine

/-!
# Derived sections and the Čech–Alexander diagram

Generic form of Complete, Part II, §II.2.1.2, p. 159.

* `derivedGlobalSections`, `derivedLimit`: the right derived functors of global sections on an
  essentially small site and of limits over an essentially small category.
* `siteCohomology`, `sections_over_charts`: cohomology of the structure sheaf of the site of étale
  charts over a diagram `D`, and its description as a derived limit of the rings `D i`.
* `completedLevels`, `cechDiagram`, `projectDegree`, `cochainAt`: for an index category
  `(C × Δ) × ℕ+ᵒᵈ` the limit over the precision `r`, followed by normalized cochains.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite

universe u v w

variable {A : Type u} [CommRing A]

section Derived

open Limits

attribute [local instance] HasDerivedCategory.standard

variable (A) {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C]

/-- Sheafification for `A`-modules on an essentially small site. -/
instance instHasSheafifyModule (J : GrothendieckTopology C) : HasSheafify J (ModuleCat.{u} A) :=
  hasSheafifyEssentiallySmallSite.{u} J (ModuleCat.{u} A)

/-- Limits of `A`-modules over an essentially small category. -/
instance instHasLimitsModule : HasLimitsOfShape C (ModuleCat.{u} A) :=
  hasLimitsOfShape_of_essentiallySmall.{u} C _

/-- Sheaves of `A`-modules form a Grothendieck abelian category. -/
instance instGrothendieckSheaf (J : GrothendieckTopology C) :
    IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J _

/-- Diagrams of `A`-modules form a Grothendieck abelian category. -/
instance instGrothendieckDiagram : IsGrothendieckAbelian.{u} (C ⥤ ModuleCat.{u} A) :=
  IsGrothendieckAbelian.of_equivalence
    ((sheafBotEquivalence (C := Cᵒᵖ) (ModuleCat.{u} A)).trans (opOpEquivalence C).congrLeft)

/-- Limits of `A`-modules are additive. -/
instance instLimAdditive : (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).Additive where
  map_add {F H s t} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Global sections of a sheaf of `A`-modules: the limit
of its values over the whole site (which need not have a final object). -/
@[expose] def globalSections (J : GrothendieckTopology C) :
    Sheaf J (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  sheafToPresheaf J _ ⋙ lim

/-- Global sections are additive. -/
instance instGlobalSectionsAdditive (J : GrothendieckTopology C) :
    (globalSections A J).Additive :=
  inferInstanceAs (sheafToPresheaf J _ ⋙ lim).Additive

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The derived global sections `RΓ` on bounded below
complexes of sheaves of `A`-modules. -/
@[expose] def derivedGlobalSections (J : GrothendieckTopology C) :
    DerivedCategory.Plus (Sheaf J (ModuleCat.{u} A)) ⥤ DerivedCategory.Plus (ModuleCat.{u} A) :=
  (globalSections A J).rightDerivedFunctorPlus

variable (C) in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived limit of bounded below complexes of
diagrams of `A`-modules. -/
@[expose] def derivedLimit :
    DerivedCategory.Plus (C ⥤ ModuleCat.{u} A) ⥤ DerivedCategory.Plus (ModuleCat.{u} A) :=
  (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).rightDerivedFunctorPlus

end Derived

/-! ### Normalized cochains of cosimplicial modules -/

section Normalization

open AlgebraicTopology

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The normalized submodule in degree `a` of a
cosimplicial `A`-module: everything in degree `0`, and the intersection of the kernels of the
codegeneracies in degree `a + 1`. -/
@[expose] def cosimplicialNormSubmodule (M : CosimplicialObject (ModuleCat.{u} A)) :
    (a : ℕ) → Submodule A (M.obj (.mk a))
  | 0 => ⊤
  | a + 1 => ⨅ i : Fin (a + 1), LinearMap.ker (M.map (SimplexCategory.σ i)).hom

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The alternating sum of the cofaces of a
cosimplicial `A`-module. -/
@[expose] def cosimplicialCofaceSum (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ) :
    M.obj (.mk a) →ₗ[A] M.obj (.mk (a + 1)) :=
  ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) • (M.map (SimplexCategory.δ i)).hom

/-- A cochain of positive degree is normalized if all codegeneracies kill it. -/
theorem mem_cosimplicialNormSubmodule_succ (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ)
    (x : M.obj (.mk (a + 1))) : x ∈ cosimplicialNormSubmodule M (a + 1) ↔
      ∀ i : Fin (a + 1), (M.map (SimplexCategory.σ i)).hom x = 0 := by
  simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]

private theorem csite_cofaceSum_eq (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ) :
    cosimplicialCofaceSum M a = (AlternatingCofaceMapComplex.objD M a).hom := by
  simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, CosimplicialObject.δ]

private theorem csite_codegeneracy_coface (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ)
    (x : M.obj (.mk a)) (hx : x ∈ cosimplicialNormSubmodule M a) (i : Fin (a + 2)) (j : Fin (a + 1))
    (h1 : i ≠ j.castSucc) (h2 : i ≠ j.succ) :
    (M.map (SimplexCategory.σ j)).hom ((M.map (SimplexCategory.δ i)).hom x) = 0 := by
  cases a with
  | zero =>
    fin_cases j
    fin_cases i <;> contradiction
  | succ a =>
    obtain ⟨l, m, he⟩ : ∃ (l : Fin (a + 1)) (m : Fin (a + 2)),
        SimplexCategory.δ i ≫ SimplexCategory.σ j =
          SimplexCategory.σ l ≫ SimplexCategory.δ m := by
      simp only [Fin.ne_iff_vne, Fin.val_castSucc, Fin.val_succ] at h1 h2
      rcases lt_or_ge i.val j.val with h | h
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (fun e => by simp [e] at h : j ≠ 0)
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr
          (fun e => by simp only [e, Fin.val_last] at h; omega : i ≠ Fin.last _)
        refine ⟨j, i, SimplexCategory.δ_comp_σ_of_le ?_⟩
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at h ⊢
        omega
      · exact ⟨_, _, SimplexCategory.δ_comp_σ_of_gt' (by
          simp only [Fin.lt_def, Fin.val_succ]
          omega)⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← M.map_comp, he, M.map_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply,
      (mem_cosimplicialNormSubmodule_succ M a x).1 hx, map_zero]

/-- The alternating sum of cofaces preserves normalized cochains. -/
theorem cofaceSum_mem (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ) (x : M.obj (.mk a))
    (hx : x ∈ cosimplicialNormSubmodule M a) :
    cosimplicialCofaceSum M a x ∈ cosimplicialNormSubmodule M (a + 1) := by
  refine (mem_cosimplicialNormSubmodule_succ M a _).2 fun j => ?_
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  let term (i : Fin (a + 2)) :=
    (-1 : ℤ) ^ i.val • (M.map (SimplexCategory.σ j)).hom ((M.map (SimplexCategory.δ i)).hom x)
  change (∑ i, term i) = 0
  rw [← Finset.sum_subset (s₁ := {j.castSucc, j.succ}) (Finset.subset_univ _),
    Finset.sum_pair (ne_of_lt Fin.castSucc_lt_succ)]
  · simp only [term, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← M.map_comp,
      SimplexCategory.δ_comp_σ_self, SimplexCategory.δ_comp_σ_succ, M.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, Fin.val_castSucc, Fin.val_succ,
      pow_succ, Int.mul_neg, mul_one, neg_smul, add_neg_cancel]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [term, csite_codegeneracy_coface M a x hx i j hi.1 hi.2, smul_zero]

/-- The alternating sum of cofaces squares to zero. -/
theorem cofaceSum_cofaceSum (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ)
    (x : M.obj (.mk a)) : cosimplicialCofaceSum M (a + 1) (cosimplicialCofaceSum M a x) = 0 := by
  rw [csite_cofaceSum_eq, csite_cofaceSum_eq]
  exact ConcreteCategory.congr_hom (AlternatingCofaceMapComplex.d_squared M a) x

/-- Maps of cosimplicial modules preserve normalized cochains. -/
theorem normMap_mem {M M' : CosimplicialObject (ModuleCat.{u} A)} (g : M ⟶ M') (a : ℕ)
    (x : M.obj (.mk a)) (hx : x ∈ cosimplicialNormSubmodule M a) :
    (g.app (.mk a)).hom x ∈ cosimplicialNormSubmodule M' a := by
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    refine (mem_cosimplicialNormSubmodule_succ M' a _).2 fun i => ?_
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← g.naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply,
      (mem_cosimplicialNormSubmodule_succ M a x).1 hx, map_zero]

/-- Maps of cosimplicial modules commute with the alternating sum of cofaces. -/
theorem normMap_cofaceSum {M M' : CosimplicialObject (ModuleCat.{u} A)} (g : M ⟶ M') (a : ℕ)
    (x : M.obj (.mk a)) : (g.app (.mk (a + 1))).hom (cosimplicialCofaceSum M a x) =
      cosimplicialCofaceSum M' a ((g.app (.mk a)).hom x) := by
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·)
    (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ i)) x)

variable {D : Type*} [Category* D]

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The totalization `Tot` of a diagram of
cosimplicial `A`-modules by normalized cochains, as a complex of diagrams. In degree `a` it is the
intersection of the kernels of the codegeneracies, with the alternating sum of the cofaces as
differential. -/
@[expose] def normalizedCochains (F : D ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex (D ⥤ ModuleCat.{u} A) ℕ :=
  CochainComplex.of
    (fun a =>
      { obj := fun C => ModuleCat.of A (cosimplicialNormSubmodule (F.obj C) a)
        map := fun g => ModuleCat.ofHom (((F.map g).app (.mk a)).hom.restrict
          (normMap_mem (F.map g) a))
        map_id := fun C => by
          refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
          change ((F.map (𝟙 C)).app (.mk a)).hom x.val = x.val
          rw [F.map_id]
          rfl
        map_comp := fun g h => by
          refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
          change ((F.map (g ≫ h)).app (.mk a)).hom x.val = _
          rw [F.map_comp]
          rfl })
    (fun a =>
      { app := fun C => ModuleCat.ofHom ((cosimplicialCofaceSum (F.obj C) a).restrict
          (cofaceSum_mem (F.obj C) a))
        naturality := fun C C' g => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
          (normMap_cofaceSum (F.map g) a x.val).symm) })
    (fun a => NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x => by
      exact Subtype.ext (cofaceSum_cofaceSum (F.obj C) a x.val))))

end Normalization

section Charts

open Limits

attribute [local instance] HasDerivedCategory.standard

/-- An object as a complex in degree zero. -/
@[expose] def inDegreeZero {C : Type*} [Category* C] [Abelian C] (M : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj M, 0, inferInstance⟩

/-- An `A`-algebra as a module by restriction of scalars along its structure map. -/
@[expose] def restrictSelf (B : CommAlgCat.{u} A) (φ : A →+* B) (h : φ = algebraMap A B) :
    (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) ⟶ ModuleCat.of A B :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a (x : B) => (congrArg (fun t : B => t * x) (RingHom.congr_fun h a)).trans
        (Algebra.smul_def a x).symm }

variable {I : Type v} [Category.{u} I] (D : I ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The diagram `i ↦ D i` of `A`-modules underlying a
diagram of `A`-algebras (in the paper `(U, V, a, r) ↦ B^a_{U,V,r}`). -/
@[expose] def levelModules : I ⥤ ModuleCat.{u} A :=
  D ⋙ forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A)

/-- The map of `A`-modules underlying a map of the diagram of rings. -/
theorem levelModules_map_apply {i j : I} (g : i ⟶ j) (x : D.obj i) :
    (levelModules D).map g x = (D.map g).hom x := by rfl

/-- On `T_i` the structure map of the structure sheaf is that of `D i`. -/
theorem EtaleChart.scalars_whole (i : I) : EtaleChart.scalars D (.whole D i) =
    algebraMap A (D.obj i) := by
  exact RingHom.ext fun a => ConcreteCategory.congr_hom
    (Spec.preimage_id (R := CommRingCat.of (D.obj i)))
      (algebraMap A (D.obj i) a)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The identification of `A`-modules between the
sections of the structure sheaf over `T_i` and `D i`. -/
@[expose] def EtaleChart.sectionsWhole (i : I) :
    (EtaleChart.structureSheaf D).obj.obj (op (.whole D i)) ⟶ (levelModules D).obj i :=
  restrictSelf (D.obj i) (scalars D (.whole D i)) (scalars_whole D i)

variable [EssentiallySmall.{u} I]

/-- The structure sheaf as a complex in degree zero (`O_fac[0]` in the paper). -/
@[expose] def structureComplex :
    CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)) :=
  inDegreeZero (EtaleChart.structureSheaf D)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. (II.2.1.1.1) The cohomology of the site with
coefficients in the structure sheaf, `C_A^fac(X) = RΓ(𝒫_fac(X/A), O_fac)`.

Deviation (generality): the site is the one of an arbitrary diagram `D` of `A`-algebras on an
essentially small index category. -/
@[expose] def siteCohomology : DerivedCategory.Plus (ModuleCat.{u} A) :=
  (derivedGlobalSections A (EtaleChart.topology D)).obj
    (DerivedCategory.Plus.Q.obj (structureComplex D))

/-- The value in `D i` of a global section of the structure sheaf, i.e. of a degree-zero cochain of
the global sections of `structureComplex D`. -/
@[expose] def sectionAt (i : I) :
    ((globalSections A (EtaleChart.topology D)).mapCochainComplexPlus.obj
      (structureComplex D)).obj.X 0 ⟶ (levelModules D).obj i :=
  (globalSections A _).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom ≫
    limit.π (EtaleChart.structureSheaf D).obj (op (EtaleChart.whole D i)) ≫
      EtaleChart.sectionsWhole D i

section ChartComparison

attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
  instGrothendieckDiagram instLimAdditive instGlobalSectionsAdditive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

-- The whole charts form an initial subcategory. Whiskering the adjunction and
-- sheafifying gives the exact left adjoint of evaluation on these charts.
private def ch357_index : (EtaleChart D)ᵒᵖ ⥤ I where
  obj W := W.unop.index
  map f := f.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem ch357_ext {i : I} {Y : EtaleChart D}
    {f g : Y ⟶ EtaleChart.whole D i} (h : f.indices = g.indices) : f = g :=
  EtaleChart.hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))) h

private def ch357_whole : I ⥤ (EtaleChart D)ᵒᵖ where
  obj i := op (EtaleChart.whole D i)
  map f := (EtaleChart.wholeMap D f).op
  map_id _ := Quiver.Hom.unop_inj (ch357_ext D rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (ch357_ext D rfl)

private def ch357_adj : ch357_whole D ⊣ ch357_index D :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ W :=
        { toFun f := f.unop.indices
          invFun g := (W.unop.toWhole ≫ EtaleChart.wholeMap D g).op
          left_inv f := Quiver.Hom.unop_inj (ch357_ext D (Category.comp_id f.unop.indices))
          right_inv g := Category.comp_id g }
      homEquiv_naturality_left_symm f g := Quiver.Hom.unop_inj
        (ch357_ext D ((Category.comp_id (f ≫ g)).trans
          (congrArg (f ≫ ·) (Category.comp_id g).symm)))
      homEquiv_naturality_right _ _ := rfl }

private def ch357_eval : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A) ⥤ I ⥤ ModuleCat.{u} A :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (ch357_whole D)

private instance ch357_add : (ch357_eval D).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

private theorem ch357_injective (X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (hX : Injective X) : Injective ((ch357_eval D).obj X) :=
  ((Adjunction.whiskerLeft (C := ModuleCat.{u} A) (ch357_adj D)).comp
    (sheafificationAdjunction (EtaleChart.topology D) (ModuleCat.{u} A))).map_injective X hX

private def ch357_sections : globalSections A (EtaleChart.topology D) ≅ ch357_eval D ⋙ lim :=
  letI := Functor.initial_of_adjunction (ch357_adj D)
  Functor.isoWhiskerLeft (sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (Functor.Initial.limIso (ch357_whole D)).symm

private theorem ch357_π (X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)) (i : I) :
    (ch357_sections D).hom.app X ≫ limit.π ((ch357_eval D).obj X) i =
      limit.π X.obj (op (EtaleChart.whole D i)) :=
  limit.pre_π X.obj (ch357_whole D) i

private def ch357_levelIso :
    (ch357_eval D).obj (EtaleChart.structureSheaf D) ≅ levelModules D :=
  NatIso.ofComponents (fun i => by
    have h : IsIso (EtaleChart.sectionsWhole D i) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
    exact @asIso _ _ _ _ (EtaleChart.sectionsWhole D i) h)
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

-- Restriction to an affine étale fibre. We need the injective case before the
-- more general results on scalar kernels in FibreAcyclicity.
section Fibre

open scoped AlgebraicGeometry

open EtaleChart

private theorem ch357_vertical {i : I} {U V : (chartScheme D i).AffineEtale}
    (f : (atIndex D i).obj U ⟶ (atIndex D i).obj V) (hf : f.indices = 𝟙 i) :
    ∃ g : U ⟶ V, (atIndex D i).map g = f := by
  have w := f.w
  erw [hf, chartSchemeMap_id D i, Category.comp_id] at w
  exact ⟨MorphismProperty.CostructuredArrow.homMk f.pullback.op trivial w, Hom.ext hf.symm rfl⟩

private theorem ch357_faithful (i : I) : (atIndex D i).Faithful where
  map_injective h := MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (congrArg Hom.pullback h))

private theorem ch357_reflect {i : I} {P X Y Z : (chartScheme D i).AffineEtale}
    (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : IsPullback ((atIndex D i).map p) ((atIndex D i).map q)
      ((atIndex D i).map f) ((atIndex D i).map g)) : IsPullback p q f g := by
  let F := atIndex D i
  have : F.Faithful := ch357_faithful D i
  have w : p ≫ f = q ≫ g := F.map_injective (by rw [F.map_comp, F.map_comp]; exact h.w)
  have lift (s : PullbackCone f g) : ∃ l : s.pt ⟶ P, l ≫ p = s.fst ∧ l ≫ q = s.snd := by
    have e : F.map s.fst ≫ F.map f = F.map s.snd ≫ F.map g := by
      rw [← F.map_comp, ← F.map_comp, s.condition]
    let t := h.lift _ _ e
    have ht : t ≫ F.map p = F.map s.fst := h.lift_fst _ _ e
    have hi : t.indices = 𝟙 i := (Category.id_comp _).symm.trans (congrArg Hom.indices ht)
    obtain ⟨l, hl⟩ := ch357_vertical D t hi
    refine ⟨l, F.map_injective ?_, F.map_injective ?_⟩
    · rw [F.map_comp, hl]; exact ht
    · rw [F.map_comp, hl]; exact h.lift_snd _ _ e
  choose l hl hr using lift
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _ l hl hr ?_)
  intro s m hm hn
  apply F.map_injective
  apply h.hom_ext
  · exact (F.map_comp _ p).symm.trans ((congrArg F.map (hm.trans (hl s).symm)).trans
      (F.map_comp _ p))
  · exact (F.map_comp _ q).symm.trans ((congrArg F.map (hn.trans (hr s).symm)).trans
      (F.map_comp _ q))

private theorem ch357_pullbacks (i : I) : PreservesLimitsOfShape WalkingCospan (atIndex D i) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro X Y Z f g _
  obtain ⟨P, q, l, h, _⟩ := exists_isPullback ((atIndex D i).map g) f
  have hi : l.indices = 𝟙 i :=
    (Category.id_comp _).symm.trans ((congrArg Hom.indices h.w).trans (Category.id_comp _))
  obtain ⟨p, rfl⟩ := ch357_vertical D l hi
  exact ⟨P, p, q, ch357_reflect D p q f g h, h⟩

private local instance ch357_instAtIndexContinuous (i : I) : (atIndex D i).IsContinuous
    (Scheme.AffineEtale.topology _) (topology D) := by
  have : PreservesLimitsOfShape WalkingCospan (atIndex D i) := ch357_pullbacks D i
  have hc : CoverPreserving (Scheme.AffineEtale.topology _) (topology D) (atIndex D i) := by
    constructor
    intro X S hS
    apply (mem_topology_iff _ _).mpr
    exact GrothendieckTopology.superset_covering _ (fun _ _ h =>
      Presieve.image_mem_functorPushforward _ _ h) hS
  have : (atIndex D i).PreservesOneHypercovers.{u + 1} (Scheme.AffineEtale.topology _)
      (topology D) := Functor.PreservesOneHypercovers.of_coverPreserving hc
  exact Functor.isContinuous_of_preservesOneHypercovers.{u + 1} _ _ _

private theorem ch357_cocontinuous (i : I) : (atIndex D i).IsCocontinuous
    (Scheme.AffineEtale.topology _) (topology D) :=
  ⟨fun {_ _} h => (mem_topology_iff _ _).mp h⟩

section ExactColimits

private local instance ch357_colimits {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    {B : Type*} [Category.{u} B] [HasColimitsOfSize.{u, u} B] : HasColimitsOfShape C B :=
  hasColimitsOfShape_of_essentiallySmall.{u} C B

-- Use the graph of (a,b) and the diagonal in the fibre product over T.
private theorem ch357_equalize {C : Type*} [Category* C] [HasPullbacks C]
    {X Y T : C} (a b : X ⟶ Y) (t : Y ⟶ T) (w : a ≫ t = b ≫ t) :
    ∃ (Z : C) (f : Z ⟶ X), f ≫ a = f ≫ b := by
  let g := pullback.lift a b w
  let d := pullback.lift (𝟙 Y) (𝟙 Y) (f := t) (g := t) rfl
  have e := pullback.condition (f := g) (g := d)
  refine ⟨_, pullback.fst g d, ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst t t) e
  have h₂ := congrArg (· ≫ pullback.snd t t) e
  simp only [g, d, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.trans h₂.symm

-- Only the AB5 argument uses a small model. Both sites retain their original categories.
private theorem ch357_exact {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    [HasPullbacks C] (h : ∀ {X Y : C} (a b : X ⟶ Y), ∃ (T : C) (t : Y ⟶ T), a ≫ t = b ≫ t)
    (B : Type*) [Category.{u} B] [Abelian B] [HasColimitsOfSize.{u, u} B] [AB5OfSize.{u, u} B] :
    HasExactColimitsOfShape Cᵒᵖ B := by
  let e := equivSmallModel.{u} C
  have : HasPullbacks (SmallModel.{u} C) := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasExactColimitsOfShape (SmallModel.{u} C)ᵒᵖ B := by
    apply CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered
    · intro x y z a b
      exact ⟨op (pullback a.unop b.unop), (pullback.fst _ _).op, (pullback.snd _ _).op,
        Quiver.Hom.unop_inj pullback.condition⟩
    · intro x y a b
      obtain ⟨T, t, ht⟩ := h (e.inverse.map a.unop) (e.inverse.map b.unop)
      let s := e.inverse.preimage (t ≫ (e.unitIso.app T).hom)
      have hs : a.unop ≫ s = b.unop ≫ s := by
        apply e.inverse.map_injective
        rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, ← Category.assoc,
          ht, Category.assoc]
      obtain ⟨Z, f, hf⟩ := ch357_equalize _ _ _ hs
      exact ⟨op Z, f.op, Quiver.Hom.unop_inj hf⟩
  exact HasExactColimitsOfShape.of_domain_equivalence B e.symm.op

private theorem ch357_terminal {S : CommRingCat.{u}} (X : (Spec S).AffineEtale) :
    ∃ t : X ⟶ AffineEtale.whole S, ∀ {Y} (a b : Y ⟶ X), a ≫ t = b ≫ t := by
  let t : X ⟶ AffineEtale.whole S := MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage X.hom).op trivial ((Category.comp_id _).trans (Spec.map_preimage _))
  refine ⟨t, fun {Y} a b => ?_⟩
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  exact (Category.comp_id _).symm.trans ((EtaleChart.affineEtale_w (a ≫ t)).trans
    ((EtaleChart.affineEtale_w (b ≫ t)).symm.trans (Category.comp_id _)))

private theorem ch357_comma (i : I) (V : EtaleChart D) :
    HasExactColimitsOfShape (StructuredArrow V (EtaleChart.atIndex D i))ᵒᵖ
      (ModuleCat.{u} A) := by
  have := ch357_pullbacks D i
  apply ch357_exact
  intro X Y a b
  obtain ⟨t, ht⟩ := ch357_terminal (S := CommRingCat.of (D.obj i)) Y.right
  exact ⟨StructuredArrow.mk (Y.hom ≫ (EtaleChart.atIndex D i).map t),
    StructuredArrow.homMk t rfl, StructuredArrow.hom_ext _ _ (ht a.right b.right)⟩

open EtaleChart

private theorem ch357_atIndex_exact_and_injective (i : I) :
    let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
      (Scheme.AffineEtale.topology _) (topology D)
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      ∀ X, Injective X → Injective (F.obj X) := by
  let G := atIndex D i
  let J := Scheme.AffineEtale.topology (chartScheme D i)
  let K := topology D
  have : G.IsContinuous J K := ch357_instAtIndexContinuous D i
  have : G.IsCocontinuous J K := ch357_cocontinuous D i
  have : ∀ P : (chartScheme D i).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A,
      G.op.HasPointwiseLeftKanExtension P := fun _ _ => inferInstance
  have : ∀ P : (chartScheme D i).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A,
      G.op.HasPointwiseRightKanExtension P := fun _ _ => inferInstance
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (ModuleCat.{u} A) J K
  let adj' := G.sheafAdjunctionCocontinuous (ModuleCat.{u} A) J K
  have := adj.isRightAdjoint
  have := adj'.isLeftAdjoint
  refine ⟨inferInstance, inferInstance, ?_⟩
  -- The span and coequalizer criterion for left Kan extension, with the
  -- universe-general evaluation formula for these essentially small sites.
  have : PreservesFiniteLimits (G.op.lan : (_ ⥤ ModuleCat.{u} A) ⥤ _) := by
    apply preservesFiniteLimits_of_evaluation
    intro V
    have : HasExactColimitsOfShape (StructuredArrow V.unop G)ᵒᵖ (ModuleCat.{u} A) :=
      ch357_comma D i V.unop
    have : HasExactColimitsOfShape (CostructuredArrow G.op V) (ModuleCat.{u} A) :=
      HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence G V.unop)
    exact preservesFiniteLimits_of_natIso
      (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := ModuleCat.{u} A) G.op V).symm
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback G (ModuleCat.{u} A) J K) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A) ⋙
      G.op.lan ⋙ presheafToSheaf K (ModuleCat.{u} A)))
  exact adj.map_injective

end ExactColimits

private theorem ch357_injective_equiv {B C : Type*} [Category* B] [Category* C]
    (e : B ≌ C) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

section Coefficients

open Stacks.ConstantRingModules Stacks.Cohomology

variable (A) {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J RingCat.{u}] [J.WEqualsLocallyBijective RingCat.{u}]
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u})]

private theorem ch357_forget_exact :
    let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let e := constantModuleSheafEquivalence.{u} A J
  let H := SheafOfModules.toSheaf.{u} (constantRingSheaf A J)
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have h : e.inverse ⋙ H ≅ F :=
    Functor.isoWhiskerRight e.counitIso F
  have : PreservesFiniteColimits H :=
    ObjectSections.toSheaf_preservesFiniteColimits J (constantRingSheaf A J)
  exact ⟨preservesFiniteLimits_of_natIso h, preservesFiniteColimits_of_natIso h⟩

variable [HasSheafify J (ModuleCat.{u} A)]

private theorem ch357_forget_acyclic
    [CategoryTheory.HasExt.{u} (Sheaf J Ab.{u})] [EnoughInjectives (Sheaf J Ab.{u})]
    (U : C) (X : Sheaf J (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})).obj X) := by
  let e := constantModuleSheafEquivalence.{u} A J
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have : Injective (e.inverse.obj X) := ch357_injective_equiv e.symm X hX
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  rintro (_ | q) hp
  · exact (Nat.lt_irrefl _ hp).elim
  exact IsZero.of_iso
    (InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{u}
      J (constantRingSheaf A J) (e.inverse.obj X) U q)
    (((sheafSections J Ab.{u}).obj (op U)).rightDerived (q + 1) |>.mapIso
      (F.mapIso (e.counitIso.app X).symm))

end Coefficients

private local instance ch357_compose (S : Scheme.{u}) :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u}) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{u})
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{u} A)) P hP)

open EtaleChart

private def ch357_fibreTransfer (i : I) :
    Sheaf (topology D) (ModuleCat.{u} A) ⥤ Sheaf (chartScheme D i).smallEtaleTopology Ab.{u} :=
  (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D) ⋙
  (Scheme.AffineEtale.sheafEquiv (chartScheme D i) (ModuleCat.{u} A)).functor ⋙
  sheafCompose (chartScheme D i).smallEtaleTopology (forget₂ (ModuleCat.{u} A) Ab.{u})

/-- The comparison on sections is natural in the input sheaf. -/
private def ch357_fibreTransfer_sections (i : I) (U : (chartScheme D i).AffineEtale) :
    ((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op ((atIndex D i).obj U))) ⋙ forget₂ _ Ab.{u}) ≅
    ch357_fibreTransfer D i ⋙ sheafToPresheaf _ _ ⋙
      (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec _).obj U)) :=
  let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D)
  let e := Scheme.AffineEtale.sheafEquiv (chartScheme D i) (ModuleCat.{u} A)
  Functor.isoWhiskerLeft F (Functor.isoWhiskerRight e.unitIso
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U) ⋙ forget₂ _ Ab.{u}))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Fibre restriction preserves finite limits. -/
private local instance ch357_instFibreTransferLimits (i : I) : PreservesFiniteLimits (ch357_fibreTransfer D i) := by
  have := (ch357_atIndex_exact_and_injective D i).1
  have := (ch357_forget_exact A (chartScheme D i).smallEtaleTopology).1
  dsimp only [ch357_fibreTransfer]
  infer_instance

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Fibre restriction preserves finite colimits. -/
private local instance ch357_instFibreTransferColimits (i : I) : PreservesFiniteColimits (ch357_fibreTransfer D i) := by
  have := (ch357_atIndex_exact_and_injective D i).2.1
  have := (ch357_forget_exact A (chartScheme D i).smallEtaleTopology).2
  dsimp only [ch357_fibreTransfer]
  infer_instance

/-- Fibre transfer is additive. -/
private local instance ch357_instFibreTransferAdditive (i : I) : (ch357_fibreTransfer D i).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ (ch357_instFibreTransferLimits D i)

private theorem ch357_fibreTransfer_injective_rightAcyclic (i : I) (U : (chartScheme D i).Etale)
    (X : Sheaf (topology D) (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf _ Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((ch357_fibreTransfer D i).obj X) := by
  let e := Scheme.AffineEtale.sheafEquiv (chartScheme D i) (ModuleCat.{u} A)
  exact ch357_forget_acyclic A _ U _ (ch357_injective_equiv e _
    ((ch357_atIndex_exact_and_injective D i).2.2 X hX))

section Vanishing

open Stacks.Cohomology Stacks.Cohomology.FreeYonedaUnivLE EtaleChart

private def ch357_fibreQC {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    Sheaf (Spec R).smallEtaleTopology Ab.{u} :=
  ((Scheme.Etale.forget (Spec R)).sheafPushforwardContinuous Ab.{u}
    (Spec R).smallEtaleTopology (Scheme.fpqcTopology.over (Spec R))).obj
    (fpqcOverAssociatedSheaf (Spec R) (tilde M))

private theorem ch357_fibreQC_rightAcyclic {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (U : (Spec R).Etale) (hU : IsAffine U.left) :
    (sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙
      (evaluation _ _).obj (op U)).rightAcyclic (ch357_fibreQC M) := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro p hp
  have h : IsZero (Sheaf.H'.{u} (ch357_fibreQC M) p U) :=
    isZero_sheafCohomology_succ_smallEtaleAffine (Spec R) (tilde M) U hU p hp
  exact h.of_iso (rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
    (Spec R).smallEtaleTopology (ch357_fibreQC M) p U)

end Vanishing

section AffineSections

open TensorProduct Stacks.Sites Stacks.AlgebraicGeometry.SectionsColimit
open scoped ChangeOfRings

variable {R B : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- The section obtained by multiplying the pullback of `m` by the function `r`. -/
private def ch357_fibreQCSection (U : (Spec R).Etale) (r : Γ(U.left, ⊤)) (m : M) :
    (ch357_fibreQC M).obj.obj (op U) :=
  r • sectionsPullbackMap U.hom (tilde M) (tilde.toOpen M ⊤ m)

/-- Restricting a pure tensor pulls back its function coefficient. -/
private theorem ch357_fibreQCSection_map {U V : (Spec R).Etale} (g : V ⟶ U)
    (r : Γ(U.left, ⊤)) (m : M) :
    (ch357_fibreQC M).obj.map g.op (ch357_fibreQCSection M U r m) =
      ch357_fibreQCSection M V (g.left.appTop r) m := by
  have h {S : Scheme.{u}} (F : S.Modules) {X Y : Over S} (f : X ⟶ Y)
      (b : Γ(Y.left, ⊤)) (s : Γ(F, ⊤)) :
      pullbackSectionsMap F f (b • sectionsPullbackMap Y.hom F s) =
        f.left.appTop b • sectionsPullbackMap X.hom F s := by
    rw [pullbackSectionsMap_smul, pullbackSectionsMap_sectionsPullbackMap]
  exact h (tilde M) ((Scheme.Etale.forget (Spec R)).map g) r (tilde.toOpen M ⊤ m)

private theorem ch357_tmul {N : ModuleCat.{u} B} (f : R ⟶ B)
    (e : N ≅ (ModuleCat.extendScalars f.hom).obj M) (b : B) (m : M) (x : N)
    (hx : e.hom x = (1 : B) ⊗ₜ[R, f.hom] m) :
    e.inv (b ⊗ₜ[R, f.hom] m) = b • x := by
  have hu : e.inv ((1 : B) ⊗ₜ[R, f.hom] m) = x :=
    (congrArg (fun y => e.inv y) hx.symm).trans (ConcreteCategory.congr_hom e.hom_inv_id x)
  have ht := (ModuleCat.ExtendScalars.smul_tmul (M := M) f.hom b 1 m).trans
    (congrArg (fun y : B => y ⊗ₜ[R, f.hom] m) (mul_one b))
  exact (congrArg (fun y => e.inv y) ht.symm).trans
    ((e.inv.hom.map_smul b ((1 : B) ⊗ₜ[R, f.hom] m)).trans (congrArg (fun y => b • y) hu))

private theorem ch357_fibreQC_tensor (f : R ⟶ B) (p : Spec B ⟶ Spec R) [Etale p]
    (hp : Spec.map f = p) :
    letI := f.hom.toAlgebra
    ∃ e : AddCommGrpCat.of (B ⊗[R] M) ≅ (ch357_fibreQC M).obj.obj (op (Scheme.Etale.mk p)),
      ∀ b m, e.hom (b ⊗ₜ[R] m) =
        ch357_fibreQCSection M (Scheme.Etale.mk p) ((Scheme.ΓSpecIso B).inv b) m := by
  subst p
  let := f.hom.toAlgebra
  refine ⟨(forget₂ (ModuleCat B) Ab).mapIso (tildeSectionsPullbackIso f M).symm, fun b m => ?_⟩
  exact ch357_tmul M f (tildeSectionsPullbackIso f M) b m
    (specSectionsMap f ((tilde.functor R).obj M) (tilde.adjunction.unit.app M m))
    (tildeSectionsPullbackIso_specSectionsMap f M m)

-- For the structure sheaf the comparison is just b ↦ b ⊗ 1. This description
-- on affine objects also determines its naturality under étale restriction.
private theorem ch357_component (U : (Spec R).AffineEtale) :
    let B := U.left.unop
    let V := (Scheme.AffineEtale.Spec _).obj U
    ∃ t : AddCommGrpCat.of B ≅ (ch357_fibreQC (ModuleCat.of R R)).obj.obj (op V),
      ∀ b : B, t.hom b =
        ch357_fibreQCSection (ModuleCat.of R R) V ((Scheme.ΓSpecIso B).inv b) (1 : R) := by
  let B := U.left.unop
  let f := Spec.preimage U.hom
  have : Etale U.hom := U.prop
  let := f.hom.toAlgebra
  obtain ⟨e, h⟩ := ch357_fibreQC_tensor (ModuleCat.of R R) f U.hom (Spec.map_preimage _)
  let d : AddCommGrpCat.of B ≅ AddCommGrpCat.of (B ⊗[R] R) :=
    AddEquiv.toAddCommGrpIso (TensorProduct.rid R B).symm.toAddEquiv
  exact ⟨d ≪≫ e, fun b => h b (1 : R)⟩

private theorem ch357_affineIso (R : CommRingCat.{u}) :
    Nonempty ((affineEtaleRings (Spec R) ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab) ≅
      (Scheme.AffineEtale.Spec (Spec R)).op ⋙ (ch357_fibreQC (ModuleCat.of R R)).obj) := by
  choose t ht using fun U : (Spec R).AffineEtale => ch357_component U
  refine ⟨NatIso.ofComponents (fun X => t X.unop) ?_⟩
  intro X Y g
  let u := (Scheme.AffineEtale.Spec _).map g.unop
  let f := g.unop.left.unop
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun b => ?_
  have h := ch357_fibreQCSection_map (ModuleCat.of R R) u
    ((Scheme.ΓSpecIso X.unop.left.unop).inv b) (1 : R)
  have h' : u.left.appTop ((Scheme.ΓSpecIso X.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso Y.unop.left.unop).inv (f b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) b).symm
  rw [h'] at h
  exact (ht Y.unop (f b)).trans (h.symm.trans
    (congrArg ((ch357_fibreQC (ModuleCat.of R R)).obj.map u.op) (ht X.unop b).symm))

end AffineSections

private theorem ch357_structureIso (i : I) :
    let R := CommRingCat.of (D.obj i)
    Nonempty ((ch357_fibreTransfer D i).obj (structureSheaf D) ≅
      ch357_fibreQC (ModuleCat.of R R)) := by
  let S := chartScheme D i
  let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D)
  let e := Scheme.AffineEtale.sheafEquiv S (ModuleCat.{u} A)
  let G := sheafToPresheaf (Scheme.AffineEtale.topology S) (ModuleCat.{u} A) ⋙
    (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} A) Ab.{u})
  let H := (Scheme.AffineEtale.sheafEquiv S Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let u := G.mapIso (e.unitIso.app (F.obj (structureSheaf D)))
  obtain ⟨t⟩ := ch357_affineIso (CommRingCat.of (D.obj i))
  exact ⟨H.preimageIso (u.symm ≪≫ t)⟩

private theorem ch357_transport {B E H : Type*} [Category* B] [Category* E] [Category* H]
    [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives E]
    (F : B ⥤ E) [addF : F.Additive] [homF : F.PreservesHomology] (G : E ⥤ H) [addG : G.Additive]
    (T : B ⥤ H) [T.Additive] (e : T ≅ F ⋙ G)
    (hF : ∀ X, Injective X → G.rightAcyclic (F.obj X))
    (M : B) (hM : G.rightAcyclic (F.obj M))
    {X : CochainComplex.Plus B} (i : inDegreeZero M ⟶ X) (hi : QuasiIso i.hom)
    (hX : ∀ n, Injective (X.obj.X n)) :
    QuasiIso ((T.mapHomologicalComplex _).map i.hom) := by
  let k := F.mapCochainComplexPlus.map i
  have hk : QuasiIso k.hom := HomologicalComplex.quasiIso_map_of_preservesHomology i.hom F
  have ha : ∀ n, G.rightAcyclic (F.obj ((inDegreeZero M).obj.X n)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact G.rightAcyclic.prop_of_iso
        (F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).symm hM
    exact hF _ (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).injective
  have hq : QuasiIso (((F ⋙ G).mapHomologicalComplex _).map i.hom) :=
    G.quasiIso_mapHomologicalComplex_of_rightAcyclic k.hom
      (F.mapCochainComplexPlus.obj (inDegreeZero M)).property
      (F.mapCochainComplexPlus.obj X).property ha (fun n => hF _ (hX n))
  let a := NatIso.mapHomologicalComplex e (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso
    ((T.mapHomologicalComplex _).map i.hom)
    (((F ⋙ G).mapHomologicalComplex _).map i.hom)
    (Arrow.isoMk (a.app (inDegreeZero M).obj) (a.app X.obj)
      (a.hom.naturality i.hom).symm)).mpr hq

private def ch357_Γ (R : CommRingCat.{u}) :=
  sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙
    (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 (Spec R))))

private local instance ch357_Γ_add (R : CommRingCat.{u}) : (ch357_Γ R).Additive := by
  dsimp only [ch357_Γ]
  infer_instance

-- Quasi-isomorphisms of diagrams are detected pointwise after forgetting scalars.
private theorem ch357_eval_quasi
    {X : CochainComplex.Plus (Sheaf (topology D) (ModuleCat.{u} A))}
    (i : structureComplex D ⟶ X) (hi : QuasiIso i.hom) (hX : ∀ n, Injective (X.obj.X n)) :
    QuasiIso ((ch357_eval D).mapCochainComplexPlus.map i).hom := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j => ?_
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (ModuleCat.{u} A) Ab.{u})).mp
  let R := CommRingCat.of (D.obj j)
  let U := Scheme.Etale.mk (𝟙 (Spec R))
  let F : Sheaf (topology D) (ModuleCat.{u} A) ⥤
      Sheaf (Spec R).smallEtaleTopology Ab.{u} := ch357_fibreTransfer D j
  have hF : F.Additive := ch357_instFibreTransferAdditive D j
  have hp : F.PreservesHomology := Functor.preservesHomologyOfExact (ch357_fibreTransfer D j)
  let e : ((ch357_eval D ⋙ (evaluation _ _).obj j) ⋙ forget₂ (ModuleCat.{u} A) Ab.{u}) ≅
      F ⋙ ch357_Γ R := ch357_fibreTransfer_sections D j (AffineEtale.whole R)
  have hx : ∀ Y, Injective Y → (ch357_Γ R).rightAcyclic (F.obj Y) :=
    ch357_fibreTransfer_injective_rightAcyclic D j U
  obtain ⟨a⟩ : Nonempty (F.obj (structureSheaf D) ≅ ch357_fibreQC (ModuleCat.of R R)) :=
    ch357_structureIso D j
  exact ch357_transport F (ch357_Γ R) _ (addF := hF) (homF := hp) (addG := ch357_Γ_add R) e hx _
    ((ch357_Γ R).rightAcyclic.prop_of_iso a.symm (ch357_fibreQC_rightAcyclic
      (ModuleCat.of R R) U (inferInstanceAs (IsAffine (Spec R))))) i hi hX

end Fibre

section ResolutionComparison

variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]

variable {H : Type*} [Category* H] [Abelian H]

private theorem ch357_inj_unit (F : B ⥤ H) [F.Additive]
    (I : CochainComplex.Plus B) (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
  let L : CochainComplex (InjectiveObject B) ℤ :=
    HomologicalComplex.liftObjectProperty _ I.obj hI
  obtain ⟨n, hn⟩ := I.property
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hn
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι B).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

private def ch357_res (F : B ⥤ H) [F.Additive]
    {K I : CochainComplex.Plus B} (i : K ⟶ I) (hi : QuasiIso i.hom)
    (hI : ∀ n, Injective (I.obj.X n)) :
    DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) := by
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have := ch357_inj_unit F I hI
  exact asIso (F.rightDerivedFunctorPlusUnit.app I) ≪≫
    (asIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))).symm

private theorem ch357_res_unit (F : B ⥤ H) [F.Additive]
    {K I : CochainComplex.Plus B} (i : K ⟶ I) (hi : QuasiIso i.hom)
    (hI : ∀ n, Injective (I.obj.X n)) :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) ≫
      (ch357_res F i hi hI).hom = F.rightDerivedFunctorPlusUnit.app K := by
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have h : DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) ≫
      F.rightDerivedFunctorPlusUnit.app I = F.rightDerivedFunctorPlusUnit.app K ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) :=
    F.rightDerivedFunctorPlusUnit.naturality i
  dsimp only [ch357_res, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

-- The same resolution computes both derived functors. Naturality at the
-- resolution map identifies the two maps from ordinary sections.
private theorem ch357_compare (F : B ⥤ H) (G : B ⥤ E) (L : E ⥤ H)
    [F.Additive] [G.Additive] [L.Additive] (η : F ≅ G ⋙ L)
    {K X : CochainComplex.Plus B} (i : K ⟶ X) (hi : QuasiIso i.hom)
    (hX : ∀ n, Injective (X.obj.X n))
    (hg : QuasiIso (G.mapCochainComplexPlus.map i).hom)
    (hx : ∀ n, Injective ((G.mapCochainComplexPlus.obj X).obj.X n))
    {M : CochainComplex.Plus E} (p : G.mapCochainComplexPlus.obj K ≅ M) :
    ∃ e : F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
        L.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj M),
      F.rightDerivedFunctorPlusUnit.app K ≫ e.hom =
        DerivedCategory.Plus.Q.map (η.hom.mapCochainComplexPlus.app K ≫
          L.mapCochainComplexPlus.map p.hom) ≫ L.rightDerivedFunctorPlusUnit.app M := by
  let j := G.mapCochainComplexPlus.map i
  let a := ch357_res F i hi hX
  let b := ch357_res L j hg hx
  let t : F.mapCochainComplexPlus.obj X ≅ L.mapCochainComplexPlus.obj
      (G.mapCochainComplexPlus.obj X) :=
    ObjectProperty.isoMk _ ((NatIso.mapHomologicalComplex η (.up ℤ)).app X.obj)
  have ht : F.mapCochainComplexPlus.map i ≫ t.hom =
      η.hom.mapCochainComplexPlus.app K ≫ L.mapCochainComplexPlus.map j :=
    η.hom.mapCochainComplexPlus.naturality i
  have hp : L.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) ≫
      L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map p.hom) =
      DerivedCategory.Plus.Q.map (L.mapCochainComplexPlus.map p.hom) ≫
        L.rightDerivedFunctorPlusUnit.app M :=
    (L.rightDerivedFunctorPlusUnit.naturality p.hom).symm
  refine ⟨a.symm ≪≫ DerivedCategory.Plus.Q.mapIso t ≪≫ b ≪≫
    L.rightDerivedFunctorPlus.mapIso (DerivedCategory.Plus.Q.mapIso p), ?_⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, a, b]
  rw [← ch357_res_unit F i hi hX, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← Functor.map_comp, ht, Functor.map_comp, Category.assoc,
    ← Category.assoc (DerivedCategory.Plus.Q.map (L.mapCochainComplexPlus.map j)),
    ch357_res_unit, hp, Functor.map_comp, Category.assoc]

end ResolutionComparison

private def ch357_singleIso {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (G : B ⥤ E) [G.Additive] {X : B} {Y : E} (e : G.obj X ≅ Y) :
    G.mapCochainComplexPlus.obj (inDegreeZero X) ≅ inDegreeZero Y :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app X ≪≫
    (HomologicalComplex.single E (.up ℤ) 0).mapIso e)

private theorem ch357_single_zero {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] (G : B ⥤ E) [G.Additive] {X : B} {Y : E} (e : G.obj X ≅ Y) :
    (ch357_singleIso G e).hom.hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      G.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ e.hom := by
  have h : (((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app X).f 0 ≫
      ((HomologicalComplex.single E (.up ℤ) 0).map e.hom).f 0) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      G.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ e.hom := by
    simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  exact h

private theorem ch357_projection (i : I) :
    let p := ch357_singleIso (ch357_eval D) (ch357_levelIso D)
    let ν := (ch357_sections D).hom.mapCochainComplexPlus.app (structureComplex D) ≫
      lim.mapCochainComplexPlus.map p.hom
    ν.hom.f 0 ≫ lim.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (levelModules D)).hom ≫
      limit.π (levelModules D) i = sectionAt D i := by
  let f := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf D)).hom
  let p := ch357_singleIso (ch357_eval D) (ch357_levelIso D)
  have h : lim.map (p.hom.hom.f 0) ≫
      lim.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (levelModules D)).hom =
      lim.map ((ch357_eval D).map f) ≫ lim.map (ch357_levelIso D).hom := by
    exact (lim.map_comp _ _).symm.trans ((congrArg lim.map
      (ch357_single_zero (ch357_eval D) (ch357_levelIso D))).trans (lim.map_comp _ _))
  have ht : (ch357_sections D).hom.app ((structureComplex D).obj.X 0) ≫
      lim.map ((ch357_eval D).map f) =
      (globalSections A _).map f ≫ (ch357_sections D).hom.app (EtaleChart.structureSheaf D) :=
    ((ch357_sections D).hom.naturality f).symm
  have s := ch357_π D (EtaleChart.structureSheaf D) i
  dsimp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  erw [Category.assoc, ← Category.assoc (lim.map (p.hom.hom.f 0)), h, Category.assoc,
    ← Category.assoc, ht, Category.assoc, limit.map_π,
    ← Category.assoc ((ch357_sections D).hom.app (EtaleChart.structureSheaf D)), s]
  rfl

end ChartComparison

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. First step of the proof: restriction to the charts
preserves injectives and the affine `T_i` have no higher cohomology, so the cohomology of the site
is the derived limit of the rings `D i` over all indices. The equivalence `e` is compatible with the
restriction `ν` of ordinary global sections to the `T_i`.

Deviation (generality): the statement is for an arbitrary diagram `D`. The paper has `X` smooth over
`A₀` and `D i = B^a_{U,V,r}`, but this step of the proof uses neither. -/
theorem sections_over_charts :
    ∃ (ν : (globalSections A (EtaleChart.topology D)).mapCochainComplexPlus.obj
          (structureComplex D) ⟶
        (lim : (I ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj
          (inDegreeZero (levelModules D)))
      (e : siteCohomology D ≅ (derivedLimit A I).obj (DerivedCategory.Plus.Q.obj
        (inDegreeZero (levelModules D)))),
      (∀ i : I, ν.hom.f 0 ≫
          lim.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (levelModules D)).hom ≫
            limit.π (levelModules D) i = sectionAt D i) ∧
      (globalSections A (EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫ e.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (I ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism _).RightResolution (structureComplex D)))
  let X := (InjectiveObject.ι _).mapCochainComplexPlus.obj r.X₁
  let i : structureComplex D ⟶ X := r.w
  have hX : ∀ n, Injective (X.obj.X n) := fun n => (r.X₁.obj.X n).property
  let p := ch357_singleIso (ch357_eval D) (ch357_levelIso D)
  obtain ⟨e, he⟩ := ch357_compare (globalSections A _) (ch357_eval D) lim (ch357_sections D)
    i r.hw hX (ch357_eval_quasi D i r.hw hX) (fun n => ch357_injective D _ (hX n)) p
  exact ⟨_, e, ch357_projection D, he⟩

end Charts

/-! ### The cosimplicial and precision tower

Here the index category is `(C × Δ) × ℕ+ᵒᵈ`: presentations, cosimplicial degree and precision. -/

section Tower

open Limits

variable {C : Type v} [Category.{u} C]

/-- The indices `(c, [a], r)` form an essentially small category if the indices `c` do. -/
instance instEssentiallySmallTowerIndex [EssentiallySmall.{u} C] :
    EssentiallySmall.{u} ((C × SimplexCategory) × ℕ+ᵒᵈ) := by
  let e := equivSmallModel.{u} C
  rw [essentiallySmall_iff]
  let s (x : (SmallModel.{u} C × ℕ) × ℕ+) : (C × SimplexCategory) × ℕ+ᵒᵈ :=
    ((e.inverse.obj x.1.1, .mk x.1.2), OrderDual.toDual x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton ((C × SimplexCategory) × ℕ+ᵒᵈ)).obj y
  refine ⟨((e.functor.obj i.1.1, i.1.2.len), OrderDual.ofDual i.2), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (Iso.prod (e.unitIso.app i.1.1) (Iso.refl _)) (Iso.refl _)).symm

variable (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. (II.1.6.1.1) The cosimplicial modules
`lim_r D (c, [a], r)`, functorially in `c` (in the paper `D^a_{U,V} = lim_r B^a_{U,V,r}`,
functorially in `(U, V)`). -/
@[expose] def completedLevels : C ⥤ CosimplicialObject (ModuleCat.{u} A) :=
  Functor.curry.obj (Functor.curry.obj (levelModules D) ⋙ lim)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The diagram of complexes
`c ↦ Tot(lim_r D (c, [•], r))`, placed in nonnegative degrees (in the paper
`(U, V) ↦ C_{H_A,V}(Γ(U, O_U))`). -/
@[expose] def cechDiagram : CochainComplex.Plus (C ⥤ ModuleCat.{u} A) :=
  ⟨(normalizedCochains (completedLevels D)).extend ComplexShape.embeddingUpNat,
    0, inferInstance⟩

/-- The projection of the degree-`a` normalized cochains at `c` to the level `r`. -/
@[expose] def projectDegree (c : C) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((cechDiagram D).obj.X (a : ℤ)).obj c ⟶ (levelModules D).obj ((c, .mk a), r) :=
  ((normalizedCochains (completedLevels D)).extendXIso
    ComplexShape.embeddingUpNat (i := a) rfl).hom.app c ≫
    ModuleCat.ofHom (Submodule.subtype _) ≫
    limit.π ((Functor.curry.obj (levelModules D)).obj (c, .mk a)) r

/-- The component at `(c, [0], r)` of a degree-zero cochain in the limit over `c` of the complexes
`cechDiagram D`. -/
@[expose] def cochainAt [EssentiallySmall.{u} C] (c : C) (r : ℕ+) :
    ((lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj
      (cechDiagram D)).obj.X 0 ⟶ (levelModules D).obj ((c, .mk 0), OrderDual.toDual r) :=
  lim.map ((normalizedCochains (completedLevels D)).extendXIso
      ComplexShape.embeddingUpNat (i := 0) rfl).hom ≫
    limit.π _ c ≫ ModuleCat.ofHom (Submodule.subtype _) ≫
      limit.π ((Functor.curry.obj (levelModules D)).obj (c, .mk 0)) (OrderDual.toDual r)

end Tower

end Masullo.Foundations.ChartSite
