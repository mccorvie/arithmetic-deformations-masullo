module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre
public import Masullo.PartII.Chapter2.Globalisation.Restriction
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Descent
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Residue
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Flat
import Masullo.PartII.Chapter2.Globalisation.Functoriality
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteAffine
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso

/-! # Change of generators after prime reduction

Complete II.3.7.1.4, pp. 205–206. Compare the alternating cochains of fractions with the
actual chart levels over the Cartier divisor `dₚ`. This divisor contains the residue
fibre, so the same comparison holds after derived reduction to `(A/I)/p`.

For the uncompleted fractions we can already change generators modulo `I`. Here the
special fibre is the ordinary divided power envelope. Polynomial lifts of a change
of generators act on this envelope, and two choices induce homotopic maps. This
avoids any need to lift arbitrary polynomial substitutions through the Adams operations.

Finally `chart_iso` compares the cohomology diagrams, using the ordinary quotient by
`p` of the divided power envelopes. The projection to the envelopes and the projection
modulo `p` are both natural for all chart substitutions.
-/

noncomputable section
namespace Masullo.PartII.Chapter3.EtaleRestriction.Fractions
open CategoryTheory CategoryTheory.Limits ADIV AllOrders AlgebraicTopology
open Masullo.PartII.Chapter2 CochainComplex.DerivedExtensionScalars
open scoped TensorProduct Simplicial

universe u v
attribute [local instance] HasDerivedCategory.standard

section
variable {A : Type u} [CommRing A]

open Masullo.Foundations.ChartSite (cosimplicialNormSubmodule mem_cosimplicialNormSubmodule_succ
  cosimplicialCofaceSum)
open SimplexCategory DoldKan Opposite
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
variable (X : CosimplicialObject (ModuleCat.{u} A))
-- The dual Dold–Kan projector, as in the private SimplexEdges construction in
-- Foundations.ChartSite.NaturalComparison. We need naturality in a chart arrow here.
private def project (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem project_d (n : ℕ) :
    project X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ project X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm

private theorem project_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    project X n x ∈ cosimplicialNormSubmodule X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_cosimplicialNormSubmodule_succ X n _).mpr
    intro i
    have e : project X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem project_fixed (n : ℕ) (x : cosimplicialNormSubmodule X n) :
    project X n x.val = x.val := by
  let a : ModuleCat.of A (cosimplicialNormSubmodule X n) ⟶ X.obj ⦋n⦌ :=
    ModuleCat.ofHom (cosimplicialNormSubmodule X n).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_cosimplicialNormSubmodule_succ X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ project X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee x

private theorem alt_d (n : ℕ) :
    ((Alt).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n

private def unopIso : (Alt).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

variable {C : Type v} [Category.{u} C] (M : C ⥤ CosimplicialObject (ModuleCat.{u} A)) (c : C)

local notation "N" => Functor.obj (HomologicalComplex.asFunctor (Masullo.Foundations.ChartSite.normalizedCochains M)) c

private theorem norm_d (n : ℕ) (x : (N).X n) :
    (((N).d n (n+1)) x).val = AlternatingCofaceMapComplex.objD (M.obj c) n x.val := by
  dsimp only [HomologicalComplex.asFunctor, Masullo.Foundations.ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d]
  have e : cosimplicialCofaceSum (M.obj c) n =
      (AlternatingCofaceMapComplex.objD (M.obj c) n).hom := by
    simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, CosimplicialObject.δ]
  exact DFunLike.congr_fun e x.val

private def inc : N ⟶ (Alt).obj (M.obj c) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cosimplicialNormSubmodule (M.obj c) n).subtype)
    fun n => by
      rw [alt_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => norm_d M c n x)

private def retractNorm : (Alt).obj (M.obj c) ⟶ N :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((project (M.obj c) n).hom.codRestrict _ (project_mem (M.obj c) n))) fun n => by
      rw [alt_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      exact (ConcreteCategory.congr_hom (project_d (M.obj c) n).symm x).trans
        (norm_d M c n ⟨_, project_mem (M.obj c) n x⟩).symm

private def normEquiv : HomotopyEquiv (N) ((Alt).obj (M.obj c)) where
  hom := inc M c
  inv := retractNorm M c
  homotopyHomInvId := Homotopy.ofEq (by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (project_fixed (M.obj c) n x)))
  homotopyInvHomId := by
    let e := unopIso (M.obj c)
    let H := (((homotopyPInftyToId (M.obj c).op).unop).compLeft e.hom).compRight e.inv
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem inc_quasi : QuasiIso (inc M c) := (normEquiv M c).quasiIso_hom

private theorem of_square {B D : Type*} [Category* B] [Category* D] (F : B ⥤ D)
    {S T U V : B} (a : S ⟶ T) (b : U ⟶ V) (i : S ⟶ U) (j : T ⟶ V)
    (h : a ≫ j = i ≫ b) (hi : IsIso (F.map i)) (hj : IsIso (F.map j)) (hb : IsIso (F.map b)) :
    IsIso (F.map a) := by
  apply (isIso_comp_right_iff (F.map a) (F.map j)).mp
  rw [← F.map_comp, h, F.map_comp]
  infer_instance

private theorem paste {B : Type*} [Category* B] {S T U V W Z : B}
    {a : S ⟶ T} {b : U ⟶ V} {c : W ⟶ Z} {i : S ⟶ U} {j : T ⟶ V} {k : U ⟶ W} {l : V ⟶ Z}
    (h : a ≫ j = i ≫ b) (h' : b ≫ l = k ≫ c) : a ≫ j ≫ l = (i ≫ k) ≫ c := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

local notation "E" => ComplexShape.embeddingUpNat

/-- The canonical inclusion after extension by zero, natural in the chart. -/
private def normToAlt :
    ((normalizedCochains M).extend E).asFunctor ⟶
      M ⋙ (Alt) ⋙ ComplexShape.embeddingUpNat.extendFunctor _ := by
  let K := Masullo.Foundations.ChartSite.normalizedCochains M
  let e (d : C) := HomologicalComplex.mapHomologicalComplexExtendIso
    ((evaluation _ (ModuleCat.{u} A)).obj d) K E
  refine { app := fun c => (e c).inv ≫ HomologicalComplex.extendMap (inc M c) E
           naturality := ?_ }
  intro c c' g
  have he : (K.extend E).asFunctor.map g ≫ (e c').inv =
      (e c).inv ≫ HomologicalComplex.extendMap (K.asFunctor.map g) E :=
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor
      _ K ((evaluation _ (ModuleCat.{u} A)).map g) E
  have hn : K.asFunctor.map g ≫ inc M c' = inc M c ≫ (Alt).map (M.map g) := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hb : HomologicalComplex.extendMap (K.asFunctor.map g) E ≫
      HomologicalComplex.extendMap (inc M c') E =
      HomologicalComplex.extendMap (inc M c) E ≫
        HomologicalComplex.extendMap ((Alt).map (M.map g)) E :=
    (HomologicalComplex.extendMap_comp _ _ E).symm.trans
      ((congrArg (fun f => HomologicalComplex.extendMap f E) hn).trans
        (HomologicalComplex.extendMap_comp _ _ E))
  exact paste he hb

private theorem normToAlt_quasi : QuasiIso ((normToAlt M).app c) := by
  let K := Masullo.Foundations.ChartSite.normalizedCochains M
  let e := HomologicalComplex.mapHomologicalComplexExtendIso
    ((evaluation _ (ModuleCat.{u} A)).obj c) K E
  exact (quasiIso_iff_comp_left e.inv (HomologicalComplex.extendMap (inc M c) E)).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (inc_quasi M c))

/-- The inclusions of normalized cochains are natural quasi-isomorphisms. -/
private theorem of_alternating {c' : C} (g : c ⟶ c') {G : Prism A} (p : Nat.Primes)
    (h : IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      (HomologicalComplex.extendMap ((Alt).map (M.map g)) ComplexShape.embeddingUpNat)))) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((normalizedCochains M).extend ComplexShape.embeddingUpNat |>.asFunctor.map g))) := by
  let F := DerivedCategory.Q ⋙ Residue.reduction G p
  let j := normToAlt M
  have hi (d : C) : IsIso (F.map (j.app d)) := by
    have := normToAlt_quasi M d
    exact (Residue.reduction G p).map_isIso (DerivedCategory.Q.map (j.app d))
  exact of_square F _ _ _ _ (j.naturality g) (hi c) (hi c') h

end

section
variable {A : Type u} [CommRing A] {K L : CochainComplex (ModuleCat.{u} A) ℕ}

private theorem extend_regular {d : A} (h : ∀ n, IsSMulRegular (K.X n) d) (i : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) d := by
  let E := ComplexShape.embeddingUpNat
  by_cases hi : ∃ n, E.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ((K.extendXIso E hn).toLinearEquiv.isSMulRegular_congr d).mpr (h n)
  · push Not at hi
    have := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X E i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

/-- For complexes without torsion at the generator, derived reduction is computed
degree by degree. Include the case where the ideal itself is zero. -/
private theorem derived_of_ordinary (I : Ideal A) (a : K ⟶ L)
    (hI : I = ⊥ ∨ ∃ d : A, IsLeftRegular d ∧ I = Ideal.span {d} ∧
      (∀ n, IsSMulRegular (K.X n) d) ∧ (∀ n, IsSMulRegular (L.X n) d))
    (h : QuasiIso (((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex _).map a)) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk I)).map (DerivedCategory.Q.map
      (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat))) := by
  let E := ComplexShape.embeddingUpNat
  let q := Ideal.Quotient.mk I
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let T := ModuleCat.extendScalars.{u,u,u} q
  let g := HomologicalComplex.extendMap a E
  have hg : QuasiIso ((T.mapHomologicalComplex _).map g) :=
    (HomologicalComplex.quasiIso_mapHomologicalComplex_map_extendMap_iff T E a).mpr h
  have he : IsIso ((extensionOfScalarsComplexGeneral.{u,0,u} q).map g) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
  have hc : IsIso (D.comparison.app (K.extend E)) ∧ IsIso (D.comparison.app (L.extend E)) := by
    rcases hI with hI | ⟨d, hd, hI, hk, hl⟩
    · have hf : q.Flat := RingHom.Flat.of_bijective
        ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
          Ideal.Quotient.mk_surjective⟩
      let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
      let : T.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
      have : T.PreservesHomology := Functor.preservesHomologyOfExact _
      have hinv : (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)).IsInvertedBy
          (extensionOfScalarsComplexGeneral.{u,0,u} q) := by
        intro X Y f hq
        have : QuasiIso f := hq
        exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
          (HomologicalComplex.quasiIso_map_of_preservesHomology f T)
      have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison hinv
      exact ⟨NatIso.isIso_app_of_isIso _ _, NatIso.isIso_app_of_isIso _ _⟩
    · exact ⟨PrimeComparison.isIso_quotientComparison_of_regular I d hI
          (isLeftRegular_iff_isRegular.mp hd) _ (extend_regular hk),
        PrimeComparison.isIso_quotientComparison_of_regular I d hI
          (isLeftRegular_iff_isRegular.mp hd) _ (extend_regular hl)⟩
  have ht : IsIso ((DerivedCategory.Q ⋙ D.functor).map g ≫ D.comparison.app (L.extend E)) := by
    rw [D.comparison.naturality]
    exact IsIso.comp_isIso' hc.1 he
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (D.comparison.app (L.extend E)) hc.2 ht
end
section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

private def quotTensor (d : A) :
    (B ⧸ Ideal.span {algebraMap A B d}) ≃+* (A ⧸ Ideal.span {d}) ⊗[A] B :=
  (Ideal.quotEquivOfEq (show Ideal.span {algebraMap A B d} = (Ideal.span {d}).map (algebraMap A B) by
    rw [Ideal.map_span, Set.image_singleton])).trans
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (Ideal.span {d})).toRingEquiv

private theorem quotTensor_mk (d : A) (x : B) :
    quotTensor (B := B) d (Ideal.Quotient.mk _ x) = 1 ⊗ₜ[A] x := by
  rw [quotTensor, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B (Ideal.span {d}) x
end

section
variable {A R : Type u} [CommRing A] [CommRing R] {G : Prism A} [Algebra (A ⧸ G.I) R]
  {σ : Type u} (U : AllOrders.Presentation G R σ) (N : Normalized G) (k : Choice)

local notation "F" => adams N σ k U.K
local notation "S" => U.system N k

private def toCompletion : letI := FactorialLimit.limitAlgebra S A
    F →ₐ[A] (S).limit :=
  letI := FactorialLimit.limitAlgebra S A
  { (S).of with commutes' := fun _ => rfl }

private theorem cartier_map (p : Nat.Primes) :
    letI := FactorialLimit.limitAlgebra S A
    IsIso ((ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk (Ideal.span {N.d p.val}))).map
      (ModuleCat.ofHom (toCompletion U N k).toLinearMap)) := by
  let := FactorialLimit.limitAlgebra S A
  let d := N.d p.val
  let I : Ideal A := Ideal.span {d}
  let e := toCompletion U N k
  let g : ModuleCat.of A F ⟶ ModuleCat.of A (S).limit := ModuleCat.ofHom e.toLinearMap
  let T := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk I)
  let ef : (F ⧸ Ideal.span {algebraMap A F d}) ≃+* (A ⧸ I) ⊗[A] F :=
    quotTensor (B := F) d
  let ed : ((S).limit ⧸ Ideal.span {(S).of (algebraMap A F d)}) ≃+* (A ⧸ I) ⊗[A] (S).limit :=
    quotTensor (B := (S).limit) d
  have hq : Function.Bijective (quotientLimitMap S (algebraMap A F d)) :=
    Eq.mp (congrArg (fun x : A => Function.Bijective (quotientLimitMap S (algebraMap A F x)))
      (pow_one (N.d p.val))) (U.cartier_bijective N k p.val 1 p.property.one_lt (by decide))
  have heq : (T.map g) ∘ ef = ed ∘ quotientLimitMap S (algebraMap A F d) := by
    funext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h₁ : ef (Ideal.Quotient.mk _ x) = 1 ⊗ₜ[A] x := quotTensor_mk d x
    have h₂ : ed (Ideal.Quotient.mk _ ((S).of x)) = 1 ⊗ₜ[A] (S).of x :=
      quotTensor_mk d ((S).of x)
    exact (congrArg (T.map g) h₁).trans ((ModuleCat.ExtendScalars.map_tmul _ g 1 x).trans
      ((congrArg ed (quotientLimitMap_mk S _ x)).trans h₂).symm)
  have h : Function.Bijective ((T.map g) ∘ ef) := heq ▸ ed.bijective.comp hq
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ((Function.Bijective.of_comp_iff _ ef.bijective).mp h)

end

section ChartLevels
open AlgebraicGeometry Opposite ADIV.UncompletedSiteCompletion
open scoped Simplicial
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
variable (N : Normalized G) (k : Choice)

/-- The polynomial presentation belonging to an affine chart. -/
@[expose] public def chartGenerators (c : Chart f) : Generators G (etaleAlgebra f c.U) where
  elems := c.V
  adjoin := by
    let V : Finset (etaleAlgebra f c.U) := c.V
    have hr : Set.range (Subtype.val : V → etaleAlgebra f c.U) = (↑V : Set (etaleAlgebra f c.U)) :=
      Subtype.range_val
    exact (congrArg (Algebra.adjoin (A ⧸ G.I)) hr).symm ▸ (by
      rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
      exact c.generates : Algebra.adjoin (A ⧸ G.I) (Set.range (Subtype.val : V → etaleAlgebra f c.U)) = ⊤)
  smooth := etaleAlgebra_smooth f c.U

private theorem generatorsChart_chartGenerators (c : Chart f) :
    generatorsChart f c.U (chartGenerators f c) = c := by
  cases c
  rfl

private def fractionModule (i : Chart f × SimplexCategory) : ModuleCat.{u} A :=
  ModuleCat.of A (adams N (i.1.Variables i.2.len) k (i.1.kernel i.2.len))

private def fractionMap {i j : Chart f × SimplexCategory} (g : i ⟶ j) :
    fractionModule f N k i ⟶ fractionModule f N k j :=
  ModuleCat.ofHom (N.adamsMap k (Chart.substitute g.1 g.2) (Chart.kernel_substitute g.1 g.2)).toLinearMap

/-- The uncompleted fraction modules, functorial in the chart and the simplex. -/
private def fractionModules : (Chart f × SimplexCategory) ⥤ ModuleCat.{u} A where
  obj := fractionModule f N k
  map := fractionMap f N k
  map_id i := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (RingHom.congr_fun (N.renameLocalization_id (σ := i.1.Variables i.2.len)) x.val))
  map_comp g h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (RingHom.congr_fun (N.renameLocalization_comp (Chart.substitute g.1 g.2)
      (Chart.substitute h.1 h.2)) x.val))

private def fractionProjection (i : Chart f × SimplexCategory) (r : ℕ+ᵒᵈ) :
    fractionModule f N k i ⟶ ((Functor.curry.obj (levelModules f N k)).obj i).obj r :=
  ModuleCat.ofHom (Ideal.Quotient.mkₐ A (N.factorialLevel k (i.1.ideal_le_kernel i.2.len)
    (OrderDual.ofDual r))).toLinearMap

private theorem fractionProjection_naturality {i j : Chart f × SimplexCategory} (g : i ⟶ j)
    {r s : ℕ+ᵒᵈ} (h : r ⟶ s) :
    fractionProjection f N k i r ≫ (levelModules f N k).map (show ((i,r) : Index f) ⟶ ((j,s) : Index f) from (g,h)) =
    fractionMap f N k g ≫ fractionProjection f N k j s := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Chart.levelMap_mk N k g.1 g.2 (leOfHom h) x

private def fractionCone (i : Chart f × SimplexCategory) :
    Cone ((Functor.curry.obj (levelModules f N k)).obj i) where
  pt := fractionModule f N k i
  π :=
    { app := fractionProjection f N k i
      naturality := fun r s h => by
        have e := fractionProjection_naturality f N k (𝟙 i) h
        have he : fractionMap f N k (𝟙 i) = 𝟙 _ := (fractionModules f N k).map_id i
        rw [he, Category.id_comp] at e
        exact (Category.id_comp _).trans e.symm }

/-- The quotient projections to factorial levels define the comparison with the chosen limit. -/
private def fractionCompletion : fractionModules f N k ⟶ Functor.curry.obj (levelModules f N k) ⋙ lim where
  app i := limit.lift _ (fractionCone f N k i)
  naturality i j g := by
    apply limit.hom_ext
    intro r
    let D := Functor.curry.obj (levelModules f N k)
    let x := limit.lift (D.obj i) (fractionCone f N k i)
    let y := limit.lift (D.obj j) (fractionCone f N k j)
    have hx : x ≫ limit.π (D.obj i) r = fractionProjection f N k i r := limit.lift_π _ _
    have hy : y ≫ limit.π (D.obj j) r = fractionProjection f N k j r := limit.lift_π _ _
    have h₁ : (fractionMap f N k g ≫ y) ≫ limit.π (D.obj j) r =
        fractionMap f N k g ≫ fractionProjection f N k j r :=
      (Category.assoc _ _ _).trans (congrArg (fractionMap f N k g ≫ ·) hy)
    have h₂ : (x ≫ limMap (D.map g)) ≫ limit.π (D.obj j) r =
        fractionProjection f N k i r ≫ (D.map g).app r := by
      rw [Category.assoc, limMap_π, ← Category.assoc, hx]
      rfl
    exact h₁.trans ((fractionProjection_naturality f N k g (𝟙 r)).symm.trans h₂.symm)

private theorem fractionCompletion_π (i : Chart f × SimplexCategory) (r : ℕ+ᵒᵈ) :
    (fractionCompletion f N k).app i ≫ limit.π ((Functor.curry.obj (levelModules f N k)).obj i) r =
      fractionProjection f N k i r := limit.lift_π _ _

/-- Identify the comparison via the specified projections of `datumLevelComparison`. -/
private theorem fraction_cartier_generators (U : X.AffineEtale)
    (V : Generators G (etaleAlgebra f U)) (a : SimplexCategory) (p : Nat.Primes) :
    let c := generatorsChart f U V
    IsSMulRegular (((completedLevels f N k).obj c).obj a) (N.d p.val) ∧
      IsIso ((ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk (Ideal.span {N.d p.val}))).map
        ((fractionCompletion f N k).app (c, a))) := by
  let C := generatorsChart f U V
  let i : Chart f × SimplexCategory := (C, a)
  let P := V.presentation a.len
  let := FactorialLimit.limitAlgebra (P.system N k) A
  let e := (datumLevelComparison f N k U V a).choose
  let g : fractionModule f N k i ⟶ V.completionModule N k a.len :=
    ModuleCat.ofHom (toCompletion P N k).toLinearMap
  have he : (fractionCompletion f N k).app i = g ≫ e.hom := by
    apply limit.hom_ext
    rintro ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    let r := OrderDual.toDual n.succPNat
    have hπ := fractionCompletion_π f N k i r
    refine hπ.trans ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := (datumLevelComparison f N k U V a).choose_spec n ((P.system N k).of x)
    exact h.symm
  have hr : IsSMulRegular (V.completionModule N k a.len) (N.d p.val) := by
    have h := P.cartier_regular N k p.val 1 p.property.one_lt (by decide)
    rw [pow_one] at h
    exact h
  refine ⟨(e.toLinearEquiv.isSMulRegular_congr _).mp hr, ?_⟩
  let T := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk (Ideal.span {N.d p.val}))
  exact (congrArg IsIso ((congrArg T.map he).trans (T.map_comp g e.hom))).mpr
    (IsIso.comp_isIso' (cartier_map P N k p) (T.map_isIso e.hom))

private theorem fraction_cartier (c : Chart f) (a : SimplexCategory) (p : Nat.Primes) :
    IsSMulRegular (((completedLevels f N k).obj c).obj a) (N.d p.val) ∧
      IsIso ((ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk (Ideal.span {N.d p.val}))).map
        ((fractionCompletion f N k).app (c, a))) := by
  have h := fraction_cartier_generators f N k c.U (chartGenerators f c) a p
  rw [generatorsChart_chartGenerators] at h
  exact h

private theorem fraction_regular (c : Chart f) (a : SimplexCategory) (d : A)
    (hd : IsLeftRegular d) : IsSMulRegular (fractionModule f N k (c,a)) d := by
  let σ := c.Variables a.len
  have : Module.Flat A (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)) :=
    inferInstance
  have hs := Module.Flat.isSMulRegular_of_isRegular
    (M := Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms))
    (isLeftRegular_iff_isRegular.mp hd)
  intro x y hxy
  exact Subtype.ext (hs (congrArg Subtype.val hxy))

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "Fr" => Functor.obj Functor.curry (fractionModules f N k)
local notation "cmp" => CategoryTheory.Functor.map Functor.curry (fractionCompletion f N k)

/-- Paper: Complete (II.3.7.1.13), p. 205. The comparison from the fractions to the
chart limit is invertible on alternating cochains after derived residue reduction. -/
private theorem fractionCompletion_isIso (c : Chart f) (p : Nat.Primes) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      (HomologicalComplex.extendMap ((Alt).map ((cmp).app c)) ComplexShape.embeddingUpNat))) := by
  let d := N.d p.val
  let q := Ideal.Quotient.mk (Ideal.span {d})
  let a := (Alt).map ((cmp).app c)
  let g := DerivedCategory.Q.map (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat)
  have h : IsIso ((derivedBaseChange q).map g) := by
    refine derived_of_ordinary _ a (Or.inr ⟨d, N.regular _ p.property.one_lt, rfl,
      fun n => fraction_regular f N k c ⦋n⦌ d (N.regular _ p.property.one_lt),
      fun n => (fraction_cartier f N k c ⦋n⦌ p).1⟩) ?_
    let T := (ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (.up ℕ)
    have hi (n : ℕ) : IsIso ((T.map a).f n) := (fraction_cartier f N k c ⦋n⦌ p).2
    have := HomologicalComplex.Hom.isIso_of_components (T.map a)
    exact inferInstanceAs (QuasiIso (T.map a))
  let red := (residueMap G p).comp (Ideal.Quotient.mk G.I)
  have res : red (N.d p.val) = 0 := by
    have h := N.residue_primePow p 0
    rw [zero_add, pow_one] at h
    change residueMap G p (Ideal.Quotient.mk G.I (N.d p.val)) = 0
    rw [h, residueMap, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let b : (A ⧸ Ideal.span {N.d p.val}) →+* (A ⧸ G.I) ⧸ Ideal.span {(p.val : A ⧸ G.I)} :=
    Ideal.Quotient.lift _ red (by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      simp only [map_mul, res, mul_zero])
  have hEq : b.comp q = red := RingHom.ext fun _ => rfl
  have hh : IsIso (((derivedBaseChange q) ⋙ derivedBaseChange b).map g) :=
    (derivedBaseChange b).map_isIso _
  have hc := (NatIso.isIso_map_iff (totalDerivedExtensionScalarsComp.{u,0} q b) g).mp hh
  have hd : IsIso ((derivedBaseChange (b.comp q)).map g) := hc
  rw [hEq] at hd
  exact (NatIso.isIso_map_iff (totalDerivedExtensionScalarsComp.{u,0}
    (Ideal.Quotient.mk G.I) (residueMap G p)) g).mpr hd

private theorem generators_of_reduction (p : Nat.Primes)
    (U : X.AffineEtale) {V V' : GeneratingSet f U} (g : V ⟶ V')
    (h : QuasiIso (((ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).mapHomologicalComplex _).map
      ((Alt).map ((Fr).map ((GeneratingSet.toChart U).map g))))) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((cechDiagram f N k).obj.asFunctor.map ((GeneratingSet.toChart U).map g)))) := by
  let i := GeneratingSet.toChart (f := f) U
  let u := i.map g
  let F := (Alt) ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    DerivedCategory.Q ⋙ Residue.reduction G p
  let t := Functor.curry.map (fractionCompletion f N k)
  let a := (Fr).map u
  have ha : IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map (DerivedCategory.Q.map
      (HomologicalComplex.extendMap ((Alt).map a) ComplexShape.embeddingUpNat))) := by
    apply derived_of_ordinary _ _ _ h
    rcases N.principal with hI | ⟨s, hs, hI⟩
    · exact Or.inl hI
    · exact Or.inr ⟨s, hs, hI, fun n => fraction_regular f N k (i.obj V) ⦋n⦌ s hs,
        fun n => fraction_regular f N k (i.obj V') ⦋n⦌ s hs⟩
  have hb : IsIso (F.map a) := (derivedBaseChange (residueMap G p)).map_isIso
    ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap ((Alt).map a) ComplexShape.embeddingUpNat)))
  have hi (c : Chart f) : IsIso (F.map (t.app c)) := fractionCompletion_isIso f N k c p
  have hn : IsIso (F.map ((completedLevels f N k).map u)) := by
    apply (isIso_comp_left_iff (F.map (t.app (i.obj V))) _).mp
    have eq := ((F.map_comp _ _).symm.trans (congrArg F.map (t.naturality u).symm)).trans
      (F.map_comp _ _)
    apply (congrArg IsIso eq).mpr
    exact IsIso.comp_isIso' hb (hi _)
  exact of_alternating (completedLevels f N k) (i.obj V) u p hn

end ChartLevels

namespace DividedPower
open Crystalline
open scoped Simplicial
variable {A : Type u} [CommRing A] {G : Prism A}
  {S : Type u} [CommRing S] [Algebra (A ⧸ G.I) S]
  {C D E : Generators G S} {m n l : ℕ}
local notation "R" => A ⧸ G.I
local notation "P[" C "]" => MvPolynomial (Generators.elems C) (R)
local notation "P[" C "," n "]" => MvPolynomial (Fin (n+1) × (Generators.elems C)) (R)
local notation "B[" C "," n "]" => Presentation.pdEnvelope (Generators.presentation C n)

private def ev (C : Generators G S) : P[C] →+* S :=
  MvPolynomial.eval₂Hom (algebraMap (R) S) Subtype.val

private def evalAt (C : Generators G S) (n : ℕ) : P[C,n] →+* S :=
  MvPolynomial.eval₂Hom (algebraMap (R) S) fun i => i.2.val

-- Adapt the slot substitutions and universal property from
-- Relative.DirectImage.GeneratorChange.PD to the ordinary envelope of a presentation.
/-- A polynomial lift of the identity of the algebra presented by both generating sets. -/
private structure Word (C D : Generators G S) where
  poly : P[C] →ₐ[R] P[D]
  fac : (ev D).comp poly.toRingHom = ev C

private theorem res_fac (p : P[C] →ₐ[R] P[D])
    (hp : ∀ x : C.elems, ev D (p (MvPolynomial.X x)) = x.val) :
    (ev D).comp p.toRingHom = ev C := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have hc : p (MvPolynomial.C r) = MvPolynomial.C r := p.commutes r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc, ev,
      MvPolynomial.eval₂Hom_C]
  · intro x
    exact (hp x).trans (MvPolynomial.eval₂Hom_X' _ _ _).symm

private def inclusion (h : C.elems ⊆ D.elems) : Word C D where
  poly := MvPolynomial.rename fun x => ⟨_, h x.property⟩
  fac := res_fac _ (fun x => by
    rw [MvPolynomial.rename_X, ev, MvPolynomial.eval₂Hom_X'])

private theorem generates (D : Generators G S) : Function.Surjective (ev D) := by
  have h := D.adjoin
  rw [← (Subtype.range_val (s := (D.elems : Set S))), Algebra.adjoin_range_eq_range_aeval,
    AlgHom.range_eq_top] at h
  exact h

private def lift (C D : Generators G S) : Word C D where
  poly := MvPolynomial.aeval fun x : C.elems => (generates D x.val).choose
  fac := res_fac _ (fun x => by
    rw [MvPolynomial.aeval_X]
    exact (generates D _).choose_spec)

private def unit (C : Generators G S) : Word C C where
  poly := AlgHom.id _ _
  fac := rfl

private def mul (p : Word C D) (q : Word D E) : Word C E where
  poly := q.poly.comp p.poly
  fac := by
    change (ev E).comp (q.poly.toRingHom.comp p.poly.toRingHom) = _
    rw [← RingHom.comp_assoc, q.fac, p.fac]

private theorem word_ext {p q : Word C D} (e : p.poly = q.poly) : p = q := by
  cases p
  cases q
  cases e
  rfl

private theorem left (w : Word C D) : mul (unit C) w = w := word_ext rfl
private theorem right (w : Word C D) : mul w (unit D) = w := word_ext rfl

private def slot (C : Generators G S) (i : Fin (m+1)) : P[C] →ₐ[R] P[C,m] :=
  MvPolynomial.rename (Prod.mk i)

private def applySlots (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    P[C,m] →ₐ[R] P[D,n] :=
  MvPolynomial.aeval fun x => slot D (u x.1) ((p x.1).poly (MvPolynomial.X x.2))

private theorem apply_slot (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (i : Fin (m+1)) :
    (applySlots u p).comp (slot C i) = (slot D (u i)).comp (p i).poly := by
  apply MvPolynomial.algHom_ext
  intro x
  simp only [AlgHom.comp_apply, slot, MvPolynomial.rename_X, applySlots, MvPolynomial.aeval_X]

private theorem slots_comp (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (v : Fin (n+1) → Fin (l+1)) (q : Fin (n+1) → Word D E) :
    (applySlots v q).comp (applySlots u p) =
      applySlots (v ∘ u) (fun i => mul (p i) (q (u i))) := by
  apply MvPolynomial.algHom_ext
  intro x
  have he := DFunLike.congr_fun (apply_slot v q (u x.1)) ((p x.1).poly (MvPolynomial.X x.2))
  simp only [AlgHom.comp_apply, applySlots, MvPolynomial.aeval_X]
  exact he

private theorem slots_eval (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    (evalAt D n).comp (applySlots u p).toRingHom = evalAt C m := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have hc : applySlots u p (MvPolynomial.C r) = MvPolynomial.C r := (applySlots u p).commutes r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc, evalAt,
      MvPolynomial.eval₂Hom_C]
  · rintro ⟨i,x⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, applySlots,
      MvPolynomial.aeval_X, slot, evalAt, MvPolynomial.eval₂Hom_rename]
    have h := RingHom.congr_fun (p i).fac (MvPolynomial.X x)
    rw [MvPolynomial.eval₂Hom_X']
    simpa only [ev, Function.comp_def, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval₂Hom_X'] using h

section
open DividedPowers
variable {S B : Type u} [CommRing S] [CommRing B]
    {i : botDPRing S →+* B} {J : Ideal B}

/-- Universal property of an ordinary divided power envelope over the zero ideal,
with the structure map to the target determined by the given polynomial map. -/
public theorem unique_lift {hi : (botDPRing S).ideal.map i ≤ J}
    (P : DividedPowerEnvelope (botDPRing S) i J hi) (T : DividedPowerRing.{u})
    (b : B →+* T) (hb : J.map b ≤ T.ideal) :
    ∃! k : P.object →+* T, IsDPMorphism P.object.dividedPowers T.dividedPowers k ∧
      k.comp P.algebraMap.toRingHom = b := by
  have h : IsDPMorphism (botDPRing S).dividedPowers T.dividedPowers (b.comp i) := by
    refine (isDPMorphism_iff _ _ _).mpr ⟨(Ideal.map_bot (f := _)).le.trans bot_le, ?_⟩
    intro n hn x hx
    obtain rfl := Ideal.mem_bot.mp hx
    erw [map_zero, dpow_eval_zero _ hn, (botDPRing S).dividedPowers.dpow_eval_zero hn, map_zero]
  let a := DPMorphism.mk' h
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom i hi) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (P.homEquiv T a).symm t
  have he := congrArg Subtype.val ((P.homEquiv T a).apply_symm_apply t)
  rw [P.homEquiv_apply] at he
  have e : q.val.toRingHom.comp P.algebraMap.toRingHom = b :=
    congrArg IdealPair.Hom.toRingHom he
  refine ⟨q.val.toRingHom, ⟨q.val.isDPMorphism, e⟩, ?_⟩
  intro k hk
  have h' := hk.2.trans e.symm
  refine congrArg DPMorphism.toRingHom (envelopeHom_ext P T (.mk' hk.1) q.val ?_ h')
  apply DPMorphism.ext
  funext x
  change k (P.structureMap.toRingHom x) = q.val.toRingHom (P.structureMap.toRingHom x)
  rw [← P.algebraMap_comp]
  exact RingHom.congr_fun h' (i x)

end

private theorem induced (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    let B := B[C,m]
    let T := B[D,n]
    ∃! k : B.object →+* T.object,
      DividedPowers.IsDPMorphism B.object.dividedPowers T.object.dividedPowers k ∧
      k.comp B.algebraMap.toRingHom = T.algebraMap.toRingHom.comp (applySlots u p).toRingHom := by
  intro B T
  apply unique_lift B T.object
  apply Ideal.map_le_iff_le_comap.mpr
  intro y hy
  apply T.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  change evalAt D n ((applySlots u p).toRingHom y) = 0

  exact (RingHom.congr_fun (slots_eval u p) y).trans hy

private def pdModule (C : Generators G S) (m : ℕ) : ModuleCat.{u} (R) :=
  letI : Algebra (R) (B[C,m]).object := (B[C,m]).structureMap.toRingHom.toAlgebra
  ModuleCat.of (R) (B[C,m]).object

/-- Substitute in each slot of the divided power diagonal. -/
private def action (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    pdModule C m ⟶ pdModule D n :=
  let B := B[C,m]
  let T := B[D,n]
  letI : Algebra (R) B.object := B.structureMap.toRingHom.toAlgebra
  letI : Algebra (R) T.object := T.structureMap.toRingHom.toAlgebra
  let k : B.object →ₐ[R] T.object :=
    { (induced u p).exists.choose with
      commutes' := fun r => by
        change (induced u p).exists.choose (B.structureMap.toRingHom r) =
          T.structureMap.toRingHom r
        have h := RingHom.congr_fun (induced u p).exists.choose_spec.2 (MvPolynomial.C r)
        rw [← B.algebraMap_comp, ← T.algebraMap_comp]
        exact h.trans (congrArg T.algebraMap.toRingHom ((applySlots u p).commutes r)) }
  ModuleCat.ofHom k.toLinearMap

private theorem action_comp (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (v : Fin (n+1) → Fin (l+1)) (q : Fin (n+1) → Word D E) :
    action u p ≫ action v q = action (v ∘ u) (fun i => mul (p i) (q (u i))) := by
  let w := fun i => mul (p i) (q (u i))
  have he : (induced (v ∘ u) w).exists.choose =
      (induced v q).exists.choose.comp (induced u p).exists.choose := by
    refine (induced (v ∘ u) w).unique (induced _ _).exists.choose_spec
      ⟨DividedPowers.IsDPMorphism.comp _ (induced v q).exists.choose_spec.1
        (induced u p).exists.choose_spec.1, ?_⟩
    erw [RingHom.comp_assoc, (induced u p).exists.choose_spec.2, ← RingHom.comp_assoc,
      (induced v q).exists.choose_spec.2, RingHom.comp_assoc]
    dsimp only [w]
    rw [← slots_comp]
    rfl
  exact ModuleCat.hom_ext (LinearMap.ext fun x => RingHom.congr_fun he.symm x)

private theorem action_id (C : Generators G S) (m : ℕ) :
    action (m := m) id (fun _ => unit C) = 𝟙 _ := by
  have h : applySlots (m := m) id (fun _ => unit C) = AlgHom.id _ _ := by
    ext ⟨i,x⟩
    simp only [applySlots, MvPolynomial.aeval_X, unit, AlgHom.id_apply, slot,
      MvPolynomial.rename_X, id]
  have he : (induced (m := m) id (fun _ => unit C)).exists.choose = RingHom.id _ := by
    refine (induced (m := m) id (fun _ => unit C)).unique (induced _ _).exists.choose_spec
      ⟨(DividedPowers.DPMorphism.id _).isDPMorphism, ?_⟩
    rw [h]; rfl
  exact ModuleCat.hom_ext (LinearMap.ext fun x => RingHom.congr_fun he x)
private def diagram (C : Generators G S) : CosimplicialObject (ModuleCat.{u} (R)) where
  obj a := pdModule C a.len
  map θ := action θ.toOrderHom (fun _ => unit C)
  map_id a := action_id C a.len
  map_comp f g := by
    rw [action_comp]
    simp only [left]
    rfl

private def along (p : Word C D) : diagram C ⟶ diagram D where
  app _ := action id (fun _ => p)
  naturality {a b} θ := by
    change action θ.toOrderHom _ ≫ _ = _ ≫ action θ.toOrderHom _
    rw [action_comp, action_comp]
    simp only [left, right, Function.comp_id, Function.id_comp]

private theorem along_unit (C : Generators G S) : along (unit C) = 𝟙 (diagram C) :=
  NatTrans.ext (funext fun a => action_id C a.len)

private theorem along_comp (p : Word C D) (q : Word D E) :
    along p ≫ along q = along (mul p q) := by
  apply NatTrans.ext
  funext a
  exact action_comp id (fun _ => p) id (fun _ => q)

private def cut (j : Fin (n+1)) (p q : Word C D) (i : Fin (n+2)) : Word C D :=
  if i ≤ j.castSucc then p else q

private def prismMap (p q : Word C D) (j : Fin (n+1)) :
    (diagram C).obj ⦋n+1⦌ ⟶ (diagram D).obj ⦋n⦌ :=
  action j.predAbove (cut j p q)

private theorem pre_prism (p q : Word C D) (j : Fin (n+1))
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n+1⦌) :
    (diagram C).map θ ≫ prismMap p q j =
      action (j.predAbove ∘ θ.toOrderHom) (fun i => cut j p q (θ.toOrderHom i)) := by
  exact (action_comp θ.toOrderHom (fun _ => unit C) j.predAbove (cut j p q)).trans
    (by simp only [left])

private theorem post_prism (p q : Word C D) (j : Fin (n+1))
    (θ : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) :
    prismMap p q j ≫ (diagram D).map θ =
      action (θ.toOrderHom ∘ j.predAbove) (cut j p q) := by
  exact (action_comp j.predAbove (cut j p q) θ.toOrderHom (fun _ => unit D)).trans
    (by simp only [right])

private theorem pred_val (j : Fin (n+1)) (i : Fin (n+2)) :
    (j.predAbove i).val = if j.val < i.val then i.val - 1 else i.val := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred]
  split_ifs <;> omega

private theorem succ_val (j : Fin (n+2)) (i : Fin (n+1)) :
    (j.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem delta_val (j : Fin (n+2)) (i : Fin (n+1)) :
    ((SimplexCategory.δ j).toOrderHom i).val = if i.val < j.val then i.val else i.val + 1 :=
  succ_val j i

private theorem sigma_val (j : Fin (n+1)) (i : Fin (n+2)) :
    ((SimplexCategory.σ j).toOrderHom i).val = if j.val < i.val then i.val - 1 else i.val :=
  pred_val j i

private theorem cut_eq (j : Fin (n+1)) (p q : Word C D) (i : Fin (n+2)) :
    cut j p q i = if i.val ≤ j.val then p else q := by rfl

/-- The simplicial homotopy on opposite modules. Duplicate the slot indexed by `j`,
applying the first lift through `j` and the second lift afterwards. -/
private def interpolate (p q : Word C D) :
    SimplicialObject.Homotopy (NatTrans.op (along p)) (NatTrans.op (along q)) where
  h j := (prismMap p q j).op
  h_zero_comp_δ_zero n := by
    change ((diagram C).map (SimplexCategory.δ 0) ≫ prismMap p q 0).op = ((along q).app ⦋n⦌).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism]
    change action _ _ = action (m := n) id (fun _ => q)
    congr 1
  h_last_comp_δ_last n := by
    change ((diagram C).map (SimplexCategory.δ (Fin.last (n+1))) ≫ prismMap p q (Fin.last n)).op =
      ((along p).app ⦋n⦌).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism]
    change action _ _ = action (m := n) id (fun _ => p)
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, pred_val, delta_val]
      simp only [Fin.val_last] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_last] at *
      split_ifs <;> first | rfl | omega
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change ((diagram C).map (SimplexCategory.δ i.castSucc) ≫ prismMap p q j.succ).op =
      (prismMap p q j ≫ (diagram D).map (SimplexCategory.δ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> first | rfl | omega
  h_succ_comp_δ_castSucc_succ j := by
    change ((diagram C).map (SimplexCategory.δ j.castSucc.succ) ≫ prismMap p q j.succ).op =
      ((diagram C).map (SimplexCategory.δ j.castSucc.succ) ≫ prismMap p q j.castSucc).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, pre_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      split_ifs <;> first | rfl | omega
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change ((diagram C).map (SimplexCategory.δ i.succ) ≫ prismMap p q j.castSucc).op =
      (prismMap p q j ≫ (diagram D).map (SimplexCategory.δ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at *
      split_ifs <;> first | rfl | omega
  h_comp_σ_castSucc_of_le i j hij := by
    change ((diagram C).map (SimplexCategory.σ i.castSucc) ≫ prismMap p q j).op =
      (prismMap p q j.succ ≫ (diagram D).map (SimplexCategory.σ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> first | rfl | omega
  h_comp_σ_succ_of_lt i j hji := by
    change ((diagram C).map (SimplexCategory.σ i.succ) ≫ prismMap p q j).op =
      (prismMap p q j.castSucc ≫ (diagram D).map (SimplexCategory.σ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> first | rfl | omega

section
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat (R))

private def homotopic (p q : Word C D) :
    Homotopy ((Alt).map (along p)) ((Alt).map (along q)) := by
  let e := unopIso (diagram C)
  let e' := unopIso (diagram D)
  let H := (((interpolate p q).toChainHomotopy.unop).compLeft e.hom).compRight e'.inv
  refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
  · ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  · ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private def homotopic_id (p : Word C D) (q : Word D C) :
    Homotopy ((Alt).map (along p) ≫ (Alt).map (along q)) (𝟙 _) := by
  rw [← CategoryTheory.Functor.map_comp, along_comp]
  exact (homotopic (mul p q) (unit C)).trans (Homotopy.ofEq (by
    rw [along_unit, CategoryTheory.Functor.map_id]))

private theorem quasiIso_along (p : Word C D) : QuasiIso ((Alt).map (along p)) := by
  let q := lift D C
  let e : HomotopyEquiv ((Alt).obj (diagram C)) ((Alt).obj (diagram D)) :=
    ⟨(Alt).map (along p), (Alt).map (along q), homotopic_id p q, homotopic_id q p⟩
  exact e.quasiIso_hom
end

section
variable (N : Normalized G) (k : Choice)

private def ren (h : C.elems ⊆ D.elems) (u : Fin (m+1) → Fin (n+1)) :
    AllOrders.Substitution (C.presentation m) (D.presentation n) :=
  AllOrders.Substitution.rename (AlgHom.id _ S) (fun i => (u i.1, ⟨_, h i.2.property⟩))
    fun _ => rfl

private theorem ren_action (h : C.elems ⊆ D.elems) (u : Fin (m+1) → Fin (n+1)) :
    (ren h u).pdMap = (induced u (fun _ => inclusion h)).exists.choose := by
  let p := fun _ : Fin (m+1) => inclusion h
  have he : (ren h u).reducedHom = (applySlots u p).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact ((ren h u).reducedHom_C r).trans ((applySlots u p).commutes r).symm
    · rintro ⟨i,x⟩
      simp only [AllOrders.Substitution.reducedHom, MvPolynomial.eval₂Hom_X', ren,
        AllOrders.Substitution.rename, MvPolynomial.rename_X, MvPolynomial.map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, applySlots, MvPolynomial.aeval_X, p,
        inclusion, slot]
  apply (induced u p).unique _ (induced u p).exists.choose_spec
  exact ⟨(ren h u).pdMap_isDPMorphism, (ren h u).pdMap_comp_algebraMap.trans (by rw [he])⟩

private def fr (C : Generators G S) (m : ℕ) : ModuleCat.{u} A :=
  ModuleCat.of A (adams N _ k (C.presentation m).K)

local notation "T" => ModuleCat.extendScalars (Ideal.Quotient.mk (Prism.I G))

/-- Identify the ordinary reduction of each uncompleted term with its PD envelope. -/
private def tensorIso (C : Generators G S) (m : ℕ) : (T).obj (fr N k C m) ≅ pdModule C m :=
  let P := C.presentation m
  let ρ := (exists_reduction_proved P N k).some
  letI : Algebra (R) P.pdEnvelope.object := P.pdEnvelope.structureMap.toRingHom.toAlgebra
  (ρ.tensorEquiv N k).toLinearEquiv.toModuleIso

private theorem tensorIso_natural (h : C.elems ⊆ D.elems) (u : Fin (m+1) → Fin (n+1)) :
    (T).map (ModuleCat.ofHom ((ren h u).map N k).toLinearMap) ≫ (tensorIso N k D n).hom =
      (tensorIso N k C m).hom ≫ action u (fun _ => inclusion h) := by
  let : Algebra (R) (B[C,m]).object := (B[C,m]).structureMap.toRingHom.toAlgebra
  let : Algebra (R) (B[D,n]).object := (B[D,n]).structureMap.toRingHom.toAlgebra
  have e := (ren h u).tensorEquiv_natural N k
    (exists_reduction_proved (C.presentation m) N k).some
    (exists_reduction_proved (D.presentation n) N k).some
  refine e.trans (congrArg ((tensorIso N k C m).hom ≫ ·) ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => RingHom.congr_fun (ren_action h u) x

private theorem tensorIso_simplex (C : Generators G S) (u : Fin (m+1) → Fin (n+1)) :
    (T).map (ModuleCat.ofHom ((ren (C := C) (D := C) (by exact le_rfl) u).map N k).toLinearMap) ≫
      (tensorIso N k C n).hom = (tensorIso N k C m).hom ≫ action u (fun _ => unit C) := by
  have hi : inclusion (C := C) (D := C) (by exact le_rfl) = unit C := by
    apply word_ext
    apply MvPolynomial.algHom_ext
    intro x
    exact MvPolynomial.rename_X _ _
  rw [← hi]
  exact tensorIso_natural N k _ _
end

section
open AlgebraicGeometry
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice) (U : X.AffineEtale)
local notation "J" => GeneratingSet.toChart (f := f) U
local notation "Fr" => Functor.obj Functor.curry (fractionModules f N k)
local notation "T" => ModuleCat.extendScalars (Ideal.Quotient.mk (Prism.I G))
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "Alt₀" => alternatingCofaceMapComplex (ModuleCat (R))

private def gens (V : GeneratingSet f U) : Generators G (etaleAlgebra f U) :=
  chartGenerators f ((J).obj V)

private theorem simplex (V : GeneratingSet f U) {a b : SimplexCategory} (θ : a ⟶ b) :
    (T).map (((Fr).obj ((J).obj V)).map θ) ≫ (tensorIso N k (gens f U V) b.len).hom =
      (tensorIso N k (gens f U V) a.len).hom ≫ (diagram (gens f U V)).map θ :=
  tensorIso_simplex N k (gens f U V) θ.toOrderHom

private theorem alt_d_natural {B : Type u} [CommRing B]
    (F : CosimplicialObject (ModuleCat.{u} A)) (D : CosimplicialObject (ModuleCat.{u} B))
    (P : ModuleCat.{u} A ⥤ ModuleCat.{u} B) [P.Additive] (i : ℕ)
    (e : P.obj (F.obj ⦋i⦌) ⟶ D.obj ⦋i⦌) (e' : P.obj (F.obj ⦋i+1⦌) ⟶ D.obj ⦋i+1⦌)
    (h : ∀ x, P.map (F.δ x) ≫ e' = e ≫ D.δ x) :
    P.map (((Alt).obj F).d i (i+1)) ≫ e' =
      e ≫ ((alternatingCofaceMapComplex _).obj D).d i (i+1) := by
  rw [alt_d, alt_d]
  change P.map (∑ x : Fin (i+2), (-1 : ℤ) ^ x.val • F.δ x) ≫ e' =
    e ≫ ∑ x : Fin (i+2), (-1 : ℤ) ^ x.val • D.δ x
  erw [P.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [P.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp, h x]

private def comparison (V : GeneratingSet f U) :
    ((T).mapHomologicalComplex (.up ℕ)).obj ((Alt).obj ((Fr).obj ((J).obj V))) ≅
      (Alt₀).obj (diagram (gens f U V)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => tensorIso N k (gens f U V) n) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    let F := (Fr).obj ((J).obj V)
    let D := diagram (gens f U V)
    exact (alt_d_natural F D (T) i (tensorIso N k (gens f U V) i).hom
      (tensorIso N k (gens f U V) (i+1)).hom
      (fun x => simplex f N k U V (SimplexCategory.δ x))).symm)

private theorem enlargement {V V' : GeneratingSet f U} (g : V ⟶ V') :
    QuasiIso (((T).mapHomologicalComplex _).map ((Alt).map ((Fr).map ((J).map g)))) := by
  let C := gens f U V
  let D := gens f U V'
  have h : C.elems ⊆ D.elems := leOfHom g
  refine (quasiIso_iff_of_arrow_mk_iso _ ((Alt₀).map (along (inclusion h)))
    (Arrow.isoMk (comparison f N k U V) (comparison f N k U V') ?_)).mpr (quasiIso_along _)
  ext n : 1
  exact (tensorIso_natural (m := n) N k h id).symm

/-- Paper: Complete (II.3.7.1.13–14), pp. 205–206. Invariance under enlarging a finite
generating set on the same affine étale object, on the actual normalized chart complexes. -/
public theorem generators (p : Nat.Primes) {V V' : GeneratingSet f U} (g : V ⟶ V') :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((cechDiagram f N k).obj.asFunctor.map ((J).map g)))) :=
  generators_of_reduction f N k p U g (enlargement f N k U g)
end

end DividedPower

/-! ### Ordinary quotients of alternating cochains -/

section
variable {A : Type u} [CommRing A] {D : Type (u+1)} [Category.{u} D]
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "E" => ComplexShape.embeddingUpNat

/-- Collect a family of complexes into a single complex of diagrams. -/
@[expose] public def collect (F : D ⥤ CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (D ⥤ ModuleCat.{u} A) ℤ where
  X i := F ⋙ HomologicalComplex.eval _ _ i
  d i j :=
    { app := fun c => (F.obj c).d i j
      naturality := fun _ _ g => (F.map g).comm i j }
  shape i j h := NatTrans.ext (funext fun c => (F.obj c).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun c => (F.obj c).d_comp_d i j k)

private def assemble {K L : CochainComplex (D ⥤ ModuleCat.{u} A) ℤ}
    (g : K.asFunctor ⟶ L.asFunctor) : K ⟶ L where
  f i :=
    { app := fun c => (g.app c).f i
      naturality := fun _ _ t => HomologicalComplex.congr_hom (g.naturality t) i }
  comm' i j _ := NatTrans.ext (funext fun c => (g.app c).comm i j)

local notation "Col" F:arg => collect (F ⋙ Alt ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

private def collectMap {F G : D ⥤ CosimplicialObject (ModuleCat.{u} A)} (g : F ⟶ G) :
    Col F ⟶ Col G :=
  assemble (Functor.whiskerRight g (Alt ⋙ ComplexShape.embeddingUpNat.extendFunctor _))

private theorem quotientBy_extend (s : A) {K L : CochainComplex (ModuleCat.{u} A) ℕ} (g : K ⟶ L)
    (h : ∀ n, Function.Surjective (g.f n) ∧ ∀ x, g.f n x = 0 ↔ ∃ y, s • y = x)
    (i : ℤ) :
    let a := (HomologicalComplex.extendMap g E).f i
    Function.Surjective a ∧ ∀ x, a x = 0 ↔ ∃ y, s • y = x := by
  intro a
  by_cases hi : ∃ n, (E).f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := K.extendXIso E hn
    let f := L.extendXIso E hn
    have eq (x) : f.hom (a x) = g.f n (e.hom x) := by
      have t := (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso _ hn).hom.naturality g
      exact ConcreteCategory.congr_hom t x
    constructor
    · intro z
      obtain ⟨y, hy⟩ := (h n).1 (f.hom z)
      obtain ⟨x, hx⟩ := e.toLinearEquiv.surjective y
      exact ⟨x, f.toLinearEquiv.injective ((eq x).trans
        ((congrArg (fun w => g.f n w) hx).trans hy))⟩
    · intro x
      have hz : a x = 0 ↔ g.f n (e.hom x) = 0 := (f.toLinearEquiv.map_eq_zero_iff).symm.trans
        (iff_of_eq (congrArg (· = 0) (eq x)))
      rw [hz, (h n).2]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨z, hz⟩ := e.toLinearEquiv.surjective y
        exact ⟨z, e.toLinearEquiv.injective ((map_smul e.toLinearEquiv s z).trans
          ((congrArg (s • ·) hz).trans hy))⟩
      · rintro ⟨y, rfl⟩
        exact ⟨e.hom y, (map_smul e.toLinearEquiv s y).symm⟩
  · push Not at hi
    have := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X E i hi)
    have := ModuleCat.subsingleton_of_isZero (L.isZero_extend_X E i hi)
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun x =>
      iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩⟩

private theorem collect_quotient (s : A) {F G : D ⥤ CosimplicialObject (ModuleCat.{u} A)}
    (g : F ⟶ G)
    (h : ∀ c n, Function.Surjective ((g.app c).app ⦋n⦌) ∧
      ∀ x, (g.app c).app ⦋n⦌ x = 0 ↔ ∃ y, s • y = x) :
    Descent.QuotientBy s (collectMap g) :=
  fun i c => quotientBy_extend s ((Alt).map (g.app c)) (h c) i

end

section Reduced
open AlgebraicGeometry Opposite
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalized G) (k : Choice)

local notation "P" i:arg => Generators.presentation (chartGenerators f (Prod.fst i))
  (SimplexCategory.len (Prod.snd i))
local notation "ρ" i:arg => Nonempty.some (exists_reduction_proved (P i) N k)
local notation "R" => ModuleCat.restrictScalars (Ideal.Quotient.mk (Prism.I G))

/-- The ordinary divided power envelope of the diagonal with scalars restricted to `A`. -/
@[expose] public def diagonal (i : Chart f × SimplexCategory) : ModuleCat.{u} A :=
  letI : Algebra (A ⧸ G.I) (P i).pdEnvelope.object :=
    (P i).pdEnvelope.structureMap.toRingHom.toAlgebra
  (R).obj (ModuleCat.of _ (P i).pdEnvelope.object)

/-- The substitution between two presentations attached to a chart and simplex map. -/
@[expose] public def renameDiagonal {i j : Chart f × SimplexCategory} (g : i ⟶ j) :
    AllOrders.Substitution (P i) (P j) :=
  AllOrders.Substitution.rename (etaleAlgebraMap f g.1.base).hom (Chart.substitute g.1 g.2)
    fun _ => rfl

/-- The induced morphism of ordinary divided power envelopes. -/
@[expose] public def diagonalMap {i j : Chart f × SimplexCategory} (g : i ⟶ j) :
    diagonal f i ⟶ diagonal f j :=
  letI : Algebra (A ⧸ G.I) (P i).pdEnvelope.object :=
    (P i).pdEnvelope.structureMap.toRingHom.toAlgebra
  letI : Algebra (A ⧸ G.I) (P j).pdEnvelope.object :=
    (P j).pdEnvelope.structureMap.toRingHom.toAlgebra
  (R).map (ModuleCat.ofHom (renameDiagonal f g).pdHom.toLinearMap)

private def toDiagonal (i : Chart f × SimplexCategory) :
    (fractionModules f N k).obj i ⟶ diagonal f i :=
  letI : Algebra (A ⧸ G.I) (P i).pdEnvelope.object :=
    (P i).pdEnvelope.structureMap.toRingHom.toAlgebra
  (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).unit.app _ ≫
    (R).map ((ρ i).tensorEquiv N k).toLinearEquiv.toModuleIso.hom

private theorem toDiagonal_apply (i : Chart f × SimplexCategory)
    (x : adams N _ k (P i).K) :
    (show (P i).pdEnvelope.object from toDiagonal f N k i x) = (ρ i).hom x :=
  (ρ i).tensorEquiv_one_tmul N k x

private theorem toDiagonal_natural {i j : Chart f × SimplexCategory} (g : i ⟶ j) :
    (fractionModules f N k).map g ≫ toDiagonal f N k j =
      toDiagonal f N k i ≫ diagonalMap f g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let u := renameDiagonal f g
  exact (toDiagonal_apply f N k j (u.map N k x)).trans
    ((u.pdMap_comp_reduction N k (ρ i) (ρ j) x).trans
      (congrArg u.pdMap (toDiagonal_apply f N k i x).symm))

private theorem toDiagonal_surjective (i : Chart f × SimplexCategory) :
    Function.Surjective (toDiagonal f N k i) := by
  intro x
  obtain ⟨y, hy⟩ := (ρ i).surjective x
  exact ⟨y, (toDiagonal_apply f N k i y).trans hy⟩

private theorem kernel_span {B T : Type u} [CommRing B] [Algebra A B] [CommRing T]
    (a : B →+* T) (s : A) (ha : RingHom.ker a = (Ideal.span {s}).map (algebraMap A B))
    (x : B) : a x = 0 ↔ ∃ y, s • y = x := by
  rw [← RingHom.mem_ker, ha, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact exists_congr fun y => (by rw [Algebra.smul_def]; exact eq_comm)

private theorem toDiagonal_kernel (s : A) (hs : G.I = Ideal.span {s})
    (i : Chart f × SimplexCategory) (x : fractionModule f N k i) :
    toDiagonal f N k i x = 0 ↔ ∃ y, s • y = x := by
  let F := adams N _ k (P i).K
  change (show (P i).pdEnvelope.object from toDiagonal f N k i x) = 0 ↔ ∃ y : F, s • y = x
  refine (iff_of_eq (congrArg (· = 0) (toDiagonal_apply f N k i x))).trans ?_
  exact kernel_span (ρ i).hom s ((ρ i).ker.trans (congrArg (Ideal.map (algebraMap A F)) hs)) x

/-- The diagram of the ordinary divided power envelopes. The proofs of the functor
laws use the natural surjections from the algebras of fractions. -/
@[expose] public def diagonals : (Chart f × SimplexCategory) ⥤ ModuleCat.{u} A where
  obj := diagonal f
  map := diagonalMap f
  map_id i := by
    have : Epi (toDiagonal f N k i) := (ModuleCat.epi_iff_surjective _).mpr
      (toDiagonal_surjective f N k i)
    rw [← cancel_epi (toDiagonal f N k i), ← toDiagonal_natural, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  map_comp {i j l} g h := by
    have : Epi (toDiagonal f N k i) := (ModuleCat.epi_iff_surjective _).mpr
      (toDiagonal_surjective f N k i)
    rw [← cancel_epi (toDiagonal f N k i), ← toDiagonal_natural, ← Category.assoc (toDiagonal f N k i),
      ← toDiagonal_natural, Category.assoc, ← toDiagonal_natural, CategoryTheory.Functor.map_comp, Category.assoc]

private def specialFibre : fractionModules f N k ⟶ diagonals f N k where
  app := toDiagonal f N k
  naturality _ _ := toDiagonal_natural f N k

include N in
private theorem diagonal_regular (p : Nat.Primes) (i : Chart f × SimplexCategory) :
    IsSMulRegular (diagonal f i) (p.val : A) := by
  have := (PrimeReduction.presentation_flat (P i) N).1
  have h := Module.Flat.isSMulRegular_of_isRegular (M := (P i).pdEnvelope.object)
    (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero))
  intro x y e
  change (p.val : A) • x = (p.val : A) • y at e
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at e
  apply h
  change (p.val : ℤ) • (show (P i).pdEnvelope.object from x) =
    (p.val : ℤ) • (show (P i).pdEnvelope.object from y)
  rw [natCast_zsmul, natCast_zsmul]
  exact e

local notation "Iₚ" p:arg => Ideal.span {((Subtype.val p : ℕ) : A)}
local notation "Q" p:arg => ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ p)) ⋙
  ModuleCat.restrictScalars (Ideal.Quotient.mk (Iₚ p))
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "Col" F:arg => collect (Functor.curry.obj F ⋙ Alt ⋙
  ComplexShape.embeddingUpNat.extendFunctor _)

/-- The alternating cochains of the ordinary divided power envelope, termwise
reduced modulo `p` and extended by zero in negative degrees. -/
@[expose] public def pdCochains (p : Nat.Primes) :=
  Col (diagonals f N k ⋙ Q p)

private def modPrime (p : Nat.Primes) : diagonals f N k ⟶ diagonals f N k ⋙ Q p where
  app _ := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk (Iₚ p))).unit.app _
  naturality _ _ g := (ModuleCat.extendRestrictScalarsAdj
    (Ideal.Quotient.mk (Iₚ p))).unit.naturality ((diagonals f N k).map g)

private theorem prime_quotient (p : Nat.Primes) (M : ModuleCat.{u} A) :
    let t := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk (Iₚ p))).unit.app M
    Function.Surjective t ∧ ∀ x, t x = 0 ↔ ∃ y, (p.val : A) • y = x := by
  intro t
  let q : (Q p).obj M ≃ₗ[A] M ⧸ ((Iₚ p) • (⊤ : Submodule A M)) :=
    TensorProduct.quotTensorEquivQuotSMul M (Iₚ p)
  have hq (x : M) : q (t x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  constructor
  · intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q z)
    exact ⟨x, q.injective ((hq x).trans hx)⟩
  · intro x
    rw [← q.map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul]
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩

private theorem ordinary_iso (p : Nat.Primes) (s : A)
    (hs : G.I = Ideal.span {s}) (hr : s = 0 ∨ IsLeftRegular s) (i : ℤ) :
    Nonempty ((CochainComplex.mappingCone ((p.val : A) •
      𝟙 (Descent.firstStep s (Col (fractionModules f N k))))).homology i ≅
      (pdCochains f N k p).homology i) := by
  let g := Functor.curry.map (specialFibre f N k)
  let h := Functor.curry.map (modPrime f N k p)
  refine Descent.ordinary s (p.val : A) (collectMap g) (collectMap h)
    (collect_quotient s g fun c n => ⟨toDiagonal_surjective f N k (c,⦋n⦌),
      toDiagonal_kernel f N k s hs (c,⦋n⦌)⟩)
    (collect_quotient _ h fun c n => prime_quotient p ((diagonals f N k).obj (c,⦋n⦌)))
    ?_ ?_ i
  · intro h₀ j c
    exact extend_regular (K := (Alt).obj ((Functor.curry.obj (fractionModules f N k)).obj c))
      (fun n => fraction_regular f N k c ⦋n⦌ s (hr.resolve_left h₀)) j
  · intro j c
    exact extend_regular (K := (Alt).obj ((Functor.curry.obj (diagonals f N k)).obj c))
      (fun n => diagonal_regular f N p (c, ⦋n⦌)) j

end Reduced

section
open AlgebraicGeometry Opposite
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalized G) (k : Choice)

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "E" => ComplexShape.embeddingUpNat
local notation "Col" M:arg => collect (M ⋙ Alt ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

private def normalization (M : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    ((normalizedCochains M).extend E) ⟶ Col M :=
  assemble (normToAlt M)

local notation "M" => completedLevels f N k
local notation "K" => ObjectProperty.FullSubcategory.obj (affineComplexOf f (M))

/-- Paper: Complete (II.3.7.1.13), p. 205. As a diagram on presentations, the
cohomology of the affine complex after Koszul reduction is the cohomology
of the ordinary divided power cochains modulo `p`. -/
public theorem chart_iso (p : Nat.Primes) (s : A)
    (hs : G.I = Ideal.span {s}) (hr : s = 0 ∨ IsLeftRegular s) (i : ℤ) :
    Nonempty ((pdCochains f N k p).homology i ≅
      Chart.toAffineEtale f ⋙
        (CochainComplex.mappingCone ((p.val : A) • 𝟙 (Descent.firstStep s K))).homology i) := by
  let c := collectMap (Functor.curry.map (fractionCompletion f N k))
  let g := chartsToAffine f (M)
  let P := restrictToPresentations (A := A) f
  have hp (a : A) (L : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) ℤ) :
      (P.mapHomologicalComplex _).map (a • 𝟙 L) =
        a • 𝟙 ((P.mapHomologicalComplex _).obj L) := by
    ext n V x
    rfl
  have : P.PreservesHomology := Functor.preservesHomologyOfExact
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (Chart.toAffineEtale f))
  let e := (Descent.reindex_iso P hp s (p.val : A) K i).some
  let u := (Descent.homology_of_reduction N p s hs hr g.hom
    (Residue.chartsToAffine_isIso f N k p
      (fun U _ _ a => DividedPower.generators f N k U p a)) i).some
  let v := (Descent.homology_of_reduction N p s hs hr (normalization f (M))
    (fun d => by
      have := normToAlt_quasi (M) d
      let q := (normToAlt (M)).app d
      exact (Residue.reduction G p).map_isIso (DerivedCategory.Q.map q)) i).some
  let w := (Descent.homology_of_reduction N p s hs hr c
    (fun d => fractionCompletion_isIso f N k d p) i).some
  exact ⟨(ordinary_iso f N k p s hs hr i).some.symm ≪≫ w ≪≫ v.symm ≪≫ u ≪≫ e⟩

end

end Masullo.PartII.Chapter3.EtaleRestriction.Fractions
