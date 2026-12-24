module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalFibreNaturality
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Descent
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Regular
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Fibre_Imports

/-! # The comparison with the localized fibre on a finite diagram

Complete Proposition I.3.1.4.2, p. 81. The comparison preserves the
augmentation from the sections on the scheme. We first use the cone of
the divisor and then exact localization on a finite cover.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits HomologicalComplex DerivedCategory Masullo.Complete.Globalisation
open CochainComplex.DerivedExtensionScalars Masullo.Complete.UncompletedCrystalline
open scoped Pointwise

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "M" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex M ℤ
local notation "upZ" => ComplexShape.up ℤ
local notation "t[" n "]" => algebraMap (Polynomial ℤ) Habiro (cycl n)
local notation "q[" x "]" => Ideal.Quotient.mk (Ideal.span ({x} : Set Habiro))
local notation "ext[" f "]" => Functor.mapHomologicalComplex (ModuleCat.extendScalars f) upZ
local notation "res[" f "]" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars f) upZ
local notation "P" => RegularModel.resolve Habiro
local notation "π" => RegularModel.projection Habiro

section Quotient

variable (x : Habiro)

-- The kernel of the scalar-extension unit is precisely xM.
private theorem unit_exact (N : M) :
    Function.Exact (fun z : N => x • z) ((ModuleCat.extendRestrictScalarsAdj q[x]).unit.app N) ∧ Function.Surjective ((ModuleCat.extendRestrictScalarsAdj q[x]).unit.app N) := by
  let I := Ideal.span ({x} : Set Habiro)
  let e : ((ModuleCat.extendScalars q[x] ⋙ ModuleCat.restrictScalars q[x]).obj N) ≃ₗ[Habiro]
      (N ⧸ (I • (⊤ : Submodule Habiro N))) := TensorProduct.quotTensorEquivQuotSMul N I
  have he (z : N) : e ((ModuleCat.extendRestrictScalarsAdj q[x]).unit.app N z) = Submodule.Quotient.mk z :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I z
  refine ⟨fun z => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨z, e.injective ((he z).trans hz)⟩

private def quotientUnit (K : Cx) : K ⟶ res[q[x]].obj (ext[q[x]].obj K) where
  f i := (ModuleCat.extendRestrictScalarsAdj q[x]).unit.app (K.X i)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj q[x]).unit.naturality (K.d i j)).symm

private def divisor (K : Cx) : ShortComplex Cx :=
  ShortComplex.mk (x • 𝟙 K) (quotientUnit x K) (by
    apply hom_ext
    intro i
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => ((unit_exact x (K.X i)).1 _).mpr ⟨z, rfl⟩)

private def coneQuotient : scalarConeFunctor x ⟶ ext[q[x]] ⋙ res[q[x]] where
  app K := CochainComplex.mappingCone.descShortComplex (divisor x K)
  naturality K L f := CochainComplex.mappingCone.map_descShortComplex _ _
    (show divisor x K ⟶ divisor x L from
      { τ₁ := f
        τ₂ := f
        τ₃ := res[q[x]].map (ext[q[x]].map f)
        comm₁₂ := by
          change f ≫ (x • 𝟙 L) = (x • 𝟙 K) ≫ f
          rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
        comm₂₃ := hom_ext _ _ fun i => ((ModuleCat.extendRestrictScalarsAdj q[x]).unit.naturality (f.f i)).symm })

private theorem coneQuotient_quasiIso (hx : IsRegular x) (K : Cx) :
    QuasiIso ((coneQuotient x).app ((P).obj K)) := by
  apply CochainComplex.mappingCone.quasiIso_descShortComplex
  apply shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨he, hs⟩ := unit_exact x (((P).obj K).X i)
  exact ModuleCat.shortComplex_shortExact _ he (RegularModel.regular Habiro K hx i) hs

end Quotient

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. A strict representative
of the derived localized fibre, functorial before passing to the derived category. -/
@[expose] public def strictFibre (p : Nat.Primes) (n : ℕ) [NeZero n] :
    Cx ⥤ CochainComplex (ModuleCat.{0} (localCycl p n)) ℤ :=
  P ⋙ ext[localPoint p n]

private theorem regular_comparison (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) (K : Cx) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).comparison.app ((P).obj K)) := by
  obtain ⟨g, hg, he⟩ := localPoint_flat_factor p n hn
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  have hr := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl hr _
    (RegularModel.regular Habiro K hr)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The comparison uses the
derived extension map on the regular resolution and its augmentation. -/
public def strictFibreIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) :
    strictFibre p n ⋙ Q ≅ Q ⋙ localFibreFunctor p n :=
  let e : P ⋙ Q ⋙ localFibreFunctor p n ≅ strictFibre p n ⋙ Q :=
    NatIso.ofComponents (fun K => @asIso _ _ _ _ _ (regular_comparison p n hn K))
      (fun f => (derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).comparison.naturality
        ((P).map f))
  let a : P ⋙ Q ≅ Q :=
    NatIso.ofComponents (fun K => by
      have := RegularModel.quasiIso_projection Habiro K
      exact asIso (Q.map ((π).app K))) (fun f => by
        change Q.map ((P).map f) ≫ Q.map _ = Q.map _ ≫ Q.map f
        rw [← Q.map_comp, ← Q.map_comp]
        exact congrArg Q.map ((π).naturality f))
  e.symm ≪≫ Functor.isoWhiskerRight a (localFibreFunctor p n)

/-- The projection of the regular model still induces a quasi-isomorphism
after extension whenever the input already computes derived extension. -/
public theorem projection_quasiIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (K : Cx) (hK : IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).comparison.app K)) :
    QuasiIso (ext[localPoint p n].map ((π).app K)) := by
  let α := (derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).comparison
  have := RegularModel.quasiIso_projection Habiro K
  have : IsIso (α.app ((P).obj K)) := regular_comparison p n hn K
  have : IsIso (α.app K) := hK
  have h : IsIso (α.app ((P).obj K) ≫ Q.map (ext[localPoint p n].map ((π).app K))) := by
    erw [← α.naturality ((π).app K)]
    exact IsIso.comp_isIso' ((localFibreFunctor p n).map_isIso (Q.map ((π).app K))) hK
  exact (isIso_Q_map_iff_quasiIso _ _).mp (IsIso.of_isIso_comp_left (α.app ((P).obj K)) _)

/-- A map inducing an isomorphism on localized fibres is inverted by the strict model. -/
public theorem strictFibre_quasiIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    {K L : Cx} (u : K ⟶ L) (hu : IsIso ((localFibreFunctor p n).map (Q.map u))) :
    QuasiIso ((strictFibre p n).map u) := by
  let e := strictFibreIso p n hn
  have h : IsIso (Q.map ((strictFibre p n).map u) ≫ e.hom.app L) := by
    erw [e.hom.naturality u]
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso (e.hom.app K))) hu
  exact (isIso_Q_map_iff_quasiIso _ _).mp (IsIso.of_isIso_comp_right _ (e.hom.app L))

section Descent

open Augmented

variable {I : Type} [Preorder I] [Fintype I] {F : I ⥤ Cx}

private theorem cone_bound (x : Habiro) (b : ℤ)
    (hb : ∀ i, ∀ j < b, IsZero ((F.obj i).X j)) :
    CochainComplex.plus _ (transpose.obj (F ⋙ scalarConeFunctor x)) := by
  apply bounded _ (b - 1)
  intro i j hj
  exact (CochainComplex.mappingCone.isZero_X_iff _ _).mpr
    ⟨hb i _ (by omega), hb i _ (by omega)⟩

private theorem quotient_descent (c : Cone F) (b : ℤ)
    (hb : ∀ i, ∀ j < b, IsZero ((F.obj i).X j)) (x : Habiro) (hx : IsRegular x)
    (hc : Computes ((scalarConeFunctor x).mapCone c)) :
    Computes (ext[q[x]].mapCone ((P).mapCone c)) := by
  let d := (P).mapCone c
  have hP := fun i => RegularModel.bounded Habiro _ b (hb i)
  have ha := cone_bound (F := F ⋙ P) x (b-1) hP
  have h₁ : Computes ((scalarConeFunctor x).mapCone d) := by
    apply (compare c (Functor.whiskerRight π (scalarConeFunctor x)) ha (cone_bound x b hb)
      (fun i => ChartResolution.cone_map _ _ (RegularModel.quasiIso_projection Habiro (F.obj i)))
      (ChartResolution.cone_map _ _ (RegularModel.quasiIso_projection Habiro c.pt))).mpr
    exact hc
  have : (ModuleCat.extendScalars q[x]).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{0} q[x]).left_adjoint_additive
  have hd := map_bound (ModuleCat.extendScalars q[x]) (bounded (F ⋙ P) (b-1) hP)
  apply reflect (ModuleCat.restrictScalars q[x]) _ hd
  exact (compare d (coneQuotient x) ha (map_bound (ModuleCat.restrictScalars q[x]) hd)
    (fun i => coneQuotient_quasiIso x hx (F.obj i)) (coneQuotient_quasiIso x hx c.pt)).mp h₁

private theorem flat_descent {A B : Type} [CommRing A] [CommRing B]
    (f : Habiro →+* A) (g : A →+* B) (hg : g.Flat) (c : Cone F)
    (hb : CochainComplex.plus _ (transpose.obj F))
    (hc : Computes (ext[f].mapCone c)) : Computes (ext[g.comp f].mapCone c) := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have add {U V : Type} [CommRing U] [CommRing V] (u : U →+* V) :
      (ModuleCat.extendScalars.{0} u).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{0} u).left_adjoint_additive
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm upZ
  apply (compare c e.inv (map_bound (ModuleCat.extendScalars (g.comp f)) hb)
    (map_bound (ModuleCat.extendScalars g) (map_bound (ModuleCat.extendScalars f) hb))
    (fun _ => by infer_instance) (by infer_instance)).mpr
  exact Augmented.change (ModuleCat.extendScalars g) _ hc

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The scalar cone computes
the quotient. On a finite poset flat change to the local ring preserves
the resulting derived limit and the specified augmentation. -/
public theorem strictFibre_descent (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (c : Cone F) (b : ℤ) (hb : ∀ i, ∀ j < b, IsZero ((F.obj i).X j))
    (hc : Computes ((scalarConeFunctor t[n]).mapCone c)) :
    Computes ((strictFibre p n).mapCone c) := by
  obtain ⟨g, hg, he⟩ := localPoint_flat_factor p n hn
  have hr := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)
  have hd := bounded (F ⋙ P) (b - 1) (fun i => RegularModel.bounded Habiro _ b (hb i))
  change Computes (ext[localPoint p n].mapCone ((P).mapCone c))
  rw [← he]
  exact flat_descent q[t[n]] g hg _ hd (quotient_descent c b hb _ hr hc)

end Descent

end Masullo.ADII.Hab.PrimePower.SpectralConstruction
