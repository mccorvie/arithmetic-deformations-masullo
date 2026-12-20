module
import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import Masullo.PartII.Chapter2.Globalisation.Classical
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.CategoryTheory.PUnit
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import StacksFrontier.Homology.KFlat.Resolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-! # Derived reduction of a limit of bounded below complexes

Adapted from the perfect tensor calculation in
`Masullo.ADIV.CoefficientReduction` (DerivedLimits.Projection). This argument works for arbitrary base rings
and diagrams of nonnegative complexes.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Reduction

open CategoryTheory CategoryTheory.Limits DerivedCategory ADIV.CoefficientReduction
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {E : CochainComplex C ℤ ⥤ CochainComplex D ℤ} {U : CochainComplex D ℤ ⥤ CochainComplex C ℤ}
    (d : E ⊣ U) {F : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (θ : F ⟶ E ⋙ U)

private def scalarAction : U ⋙ F ⟶ U where
  app Y := θ.app (U.obj Y) ≫ U.map (d.counit.app Y)
  naturality {X Y} g := by
    dsimp only [Functor.comp_map]
    rw [θ.naturality_assoc]
    change _ ≫ U.map (E.map (U.map g)) ≫ _ = _
    rw [Category.assoc, ← U.map_comp, ← U.map_comp]
    exact congrArg (fun l => θ.app _ ≫ U.map l) (d.counit.naturality g)

private theorem scalarAction_mate {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    (m : E.obj X ⟶ Y) :
    F.map (d.homEquiv _ _ m) ≫ (scalarAction d θ).app Y = θ.app X ≫ U.map m := by
  change _ ≫ θ.app _ ≫ _ = _
  rw [θ.naturality_assoc]
  change _ ≫ U.map (E.map _) ≫ _ = _
  rw [← U.map_comp, ← d.homEquiv_counit]
  exact congrArg (fun g => θ.app X ≫ U.map g) ((d.homEquiv _ _).symm_apply_apply m)

/-- Transport a commutative square in the derived category through a
functor on complexes that preserves quasi-isomorphisms. -/
private theorem map_square (T : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (ht : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (T.map g))
    {Z X Y I : CochainComplex C ℤ} (p : Z ⟶ X) (a : X ⟶ I) (m : Z ⟶ Y) (b : Y ⟶ I)
    (h : Q.map p ≫ Q.map a = Q.map m ≫ Q.map b) :
    Q.map (T.map p) ≫ Q.map (T.map a) = Q.map (T.map m) ≫ Q.map (T.map b) := by
  have ht' : (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy (T ⋙ Q) :=
    fun _ _ g hg => (isIso_Q_map_iff_quasiIso _ _).mpr (ht g hg)
  rw [← Q.map_comp, ← Q.map_comp] at h
  rw [← Q.map_comp, ← Q.map_comp, ← T.map_comp, ← T.map_comp]
  exact ((areEqualizedByLocalization_iff Q _ _ _).mpr h).map_eq_of_isInvertedBy _ ht'

end
section
variable {R S : Type u} [CommRing R] [CommRing S]
variable (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
  (B : ModuleCat.{u} S ⥤ ModuleCat.{u} R) [B.Additive]
local notation "Bc" => Functor.mapHomologicalComplex B (ComplexShape.up ℤ)

private theorem pointwise_action (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X₀ X I : CochainComplex (ModuleCat.{u} R) ℤ} {Y₀ Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (u : X₀ ⟶ X) (v : Y₀ ⟶ Y) (m : X₀ ⟶ (Bc).obj Y₀) (a : X ⟶ I) (b : (Bc).obj Y ⟶ I)
    [QuasiIso u] [QuasiIso ((Bc).map v)] (hb : QuasiIso b)
    (ha : u ≫ a = m ≫ (Bc).map v ≫ b) (hm : QuasiIso (F.map m ≫ t.app Y₀))
    (φ : F.obj I ⟶ I) (hφ : Homotopy (F.map b ≫ φ) (t.app Y ≫ b)) :
    QuasiIso (F.map a ≫ φ) := by
  have := hf u inferInstance
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff (Q.map (F.map u))]
  have ht : F.map ((Bc).map v) ≫ t.app Y = t.app Y₀ ≫ (Bc).map v := t.naturality v
  rw [← Q.map_comp, ← Category.assoc, ← F.map_comp, ha, F.map_comp, F.map_comp,
    Category.assoc, Category.assoc, Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy _ hφ,
    ← Q.map_comp, ← Q.map_comp, ← Category.assoc _ (t.app Y), ht, Category.assoc,
    ← Category.assoc]
  infer_instance

end


variable {A : Type u} [CommRing A] {H : Ideal A}
local notation "q" => Ideal.Quotient.mk H
private instance extensionAdditive : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u} q).left_adjoint_additive

local notation "res" => ModuleCat.restrictScalars q
local notation "Uc" => Functor.mapHomologicalComplex res (ComplexShape.up ℤ)
local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "adjC" => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj q) (ComplexShape.up ℤ)

private theorem reductionTest
    {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {X I : CochainComplex (ModuleCat.{u} A) ℤ} {Y : CochainComplex (ModuleCat.{u} (A ⧸ H)) ℤ}
    (a : X ⟶ I) (b : (Uc).obj Y ⟶ I) [QuasiIso b] [QuasiIso (F.map b)]
    (hg : IsIso (Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map ((scalarAction (adjC) θ).app Y))) :
    Nonempty ((derivedBaseChange q).obj (Q.obj X) ≅ Q.obj Y) := by
  obtain ⟨V, s, hs, c, he⟩ := right_fac (Q.map a ≫ inv (Q.map b))
  obtain ⟨Z, t, hZ, _, ht, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} V
  have := (isIso_Q_map_iff_quasiIso _ _).mp hs
  let p := t ≫ s
  let m := t ≫ c
  have hp : QuasiIso p := inferInstance
  have hm : Q.map p ≫ Q.map a = Q.map m ≫ Q.map b := by
    have eq : Q.map p ≫ (Q.map a ≫ inv (Q.map b)) = Q.map m := by
      dsimp only [p, m]
      rw [Q.map_comp, Q.map_comp, he, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← eq, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hw := map_square F hf p a m b hm
  have := hf p hp
  have := hθ Z hZ
  let k := ((adjC).homEquiv Z Y).symm m
  have hk : F.map m ≫ (scalarAction (adjC) θ).app Y = θ.app Z ≫ (Uc).map k := by
    have h : (adjC).homEquiv Z Y k = m := ((adjC).homEquiv Z Y).apply_symm_apply m
    exact (congrArg (fun f => F.map f ≫ (scalarAction (adjC) θ).app Y) h.symm).trans
      (scalarAction_mate (adjC) θ k)
  rw [← isIso_comp_left_iff (Q.map (F.map p)), ← Category.assoc, hw, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Q.map_comp, hk, Q.map_comp, isIso_comp_left_iff,
    isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_map_iff_of_preservesHomology] at hg
  let D := totalDerivedExtensionScalars.{u,u,0} q
  have : IsIso (D.comparison.app Z) := D.comparison_isIso_of_kFlat Z hZ
  have : IsIso (Q.map k) := (isIso_Q_map_iff_quasiIso _ _).mpr hg
  let e := asIso (D.comparison.app Z)
  let f := asIso (Q.map k)
  exact ⟨((derivedBaseChange q).mapIso (asIso (Q.map p))).symm ≪≫ e ≪≫ f⟩

section Regular

open HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped Pointwise

variable {S : Type u} [CommRing S] (I : Ideal S) (c : S)

local notation "quotMap" => Ideal.Quotient.mk I
private def scalarAdjunction := ModuleCat.extendRestrictScalarsAdj.{u,u,u} quotMap

private def extendComplex :=
  let : (ModuleCat.extendScalars.{u,u,u} quotMap).Additive :=
    (scalarAdjunction I).left_adjoint_additive
  (ModuleCat.extendScalars.{u,u,u} quotMap).mapHomologicalComplex (ComplexShape.up ℤ)

private def restrictComplex :=
  (ModuleCat.restrictScalars.{u,u,u} quotMap).mapHomologicalComplex (ComplexShape.up ℤ)

local notation "E" => extendComplex I
local notation "U" => restrictComplex I
local notation "η" => Adjunction.unit (scalarAdjunction I)

private def reductionUnit (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    K ⟶ (U).obj ((E).obj K) where
  f i := by
    dsimp only [restrictComplex, extendComplex, Functor.mapHomologicalComplex_obj_X]
    exact (η).app (K.X i)
  comm' i j _ := by
    dsimp only [restrictComplex, extendComplex, Functor.mapHomologicalComplex_obj_d]
    exact ((η).naturality (K.d i j)).symm

private theorem reductionShortExact (hI : I = Ideal.span {c})
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) c) :
    ∃ w : (c • 𝟙 K) ≫ reductionUnit I K = 0,
      (ShortComplex.mk (c • 𝟙 K) (reductionUnit I K) w).ShortExact := by
  have hex (i : ℤ) : Function.Exact (fun x : K.X i => c • x) ((η).app (K.X i)) ∧
      Function.Surjective ((η).app (K.X i)) := by
    let e := TensorProduct.quotTensorEquivQuotSMul (K.X i) I
    have he (x : K.X i) : e ((η).app (K.X i) x) = Submodule.Quotient.mk x :=
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
    constructor
    · intro x
      refine (show _ ↔ e ((η).app (K.X i) x) = 0 from e.map_eq_zero_iff.symm).trans ?_
      rw [he, Submodule.Quotient.mk_eq_zero, hI,
        Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      simp only [Submodule.mem_top, true_and, Set.mem_range]
    · intro y
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
      exact ⟨x, e.injective ((he x).trans hx)⟩
  have w : (c • 𝟙 K) ≫ reductionUnit I K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (η).app (K.X i) (c • x) = 0
    exact ((hex i).1 (c • x)).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ fun i => ?_⟩
  apply ModuleCat.shortComplex_shortExact
  · exact (hex i).1
  · exact hK i
  · exact (hex i).2

private theorem quotientMap {P K : CochainComplex (ModuleCat.{u} S) ℤ} (f : P ⟶ K) [QuasiIso f]
    (hr : I = ⊥ ∨ ∃ c : S, IsLeftRegular c ∧ I = Ideal.span {c} ∧ ∀ i, IsSMulRegular (K.X i) c)
    (hflat : ∀ i, Module.Flat S (P.X i)) : QuasiIso ((U).map ((E).map f)) := by
  rcases hr with h | ⟨c, hc, hI, hK⟩
  · have he : Function.Bijective (Ideal.Quotient.mk I) :=
      ⟨(injective_iff_map_eq_zero _).mpr (fun _ hx => by
        simpa only [h, Ideal.mem_bot] using Ideal.Quotient.eq_zero_iff_mem.mp hx),
        Ideal.Quotient.mk_surjective⟩
    have : (ModuleCat.restrictScalars.{u,u,u} quotMap).IsEquivalence :=
      ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.ofBijective _ he)
    have : (ModuleCat.extendScalars.{u,u,u} quotMap).IsEquivalence :=
      (scalarAdjunction I).isEquivalence_left_of_isEquivalence_right
    have : QuasiIso ((E).map f) := HomologicalComplex.quasiIso_map_of_preservesHomology f
      (ModuleCat.extendScalars quotMap)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _ (ModuleCat.restrictScalars quotMap)
  have hc := isLeftRegular_iff_isRegular.mp hc
  have hreg (i : ℤ) : IsSMulRegular (P.X i) c :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular hc
  obtain ⟨wP, sP⟩ := reductionShortExact I c hI P hreg
  obtain ⟨wK, sK⟩ := reductionShortExact I c hI K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (U).map ((E).map f)
      comm₁₂ := by
        change f ≫ (c • 𝟙 K) = (c • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        simpa only [comp_f, reductionUnit, restrictComplex,
          extendComplex, Functor.mapHomologicalComplex_map_f, Functor.id_map,
          Functor.comp_map, Functor.mapHomologicalComplex_obj_X, id_eq] using
          (η).naturality (f.f i) }
  have hQ : IsIso (DerivedCategory.Q.map f) := inferInstance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hQ hQ)

end Regular

private theorem ordinary (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧ ∀ i, IsSMulRegular (P.X i) c) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app P) := by
  let D := totalDerivedExtensionScalars.{u,u,0} q
  obtain ⟨Z, p, hZ, hflat, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} P
  have : QuasiIso ((Uc).map ((Ec).map p)) := quotientMap H p hr hflat
  have : QuasiIso ((Ec).map p) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (res)).mp this
  have hD : IsIso (D.comparison.app Z) := D.comparison_isIso_of_kFlat Z hZ
  have hext : IsIso ((extensionOfScalarsComplexGeneral.{u,u,u} q).map p) :=
    inferInstanceAs (IsIso (Q.map ((Ec).map p)))
  have : IsIso ((Q ⋙ D.functor).map p) := D.functor.map_isIso _
  have : IsIso ((Q ⋙ D.functor).map p ≫ D.comparison.app P) := by
    rw [D.comparison.naturality]
    exact IsIso.comp_isIso' hD hext
  exact IsIso.of_isIso_comp_left ((Q ⋙ D.functor).map p) _

/-- When both complexes are termwise regular for the principal ideal,
the ordinary reduction of a map detects its derived reduction. -/
public theorem derived_of_ordinary {P K : CochainComplex (ModuleCat.{u} A) ℤ} (g : P ⟶ K)
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧
      (∀ i, IsSMulRegular (P.X i) c) ∧ (∀ i, IsSMulRegular (K.X i) c))
    (hg : QuasiIso ((Ec).map g)) :
    IsIso ((derivedBaseChange q).map (Q.map g)) := by
  let D := totalDerivedExtensionScalars.{u,u,0} q
  have hP := ordinary (H := H) P (hr.imp_right (by
    rintro ⟨c,h,hc,hp,_⟩
    exact ⟨c,h,hc,hp⟩))
  have hK := ordinary (H := H) K (hr.imp_right (by
    rintro ⟨c,h,hc,_,hk⟩
    exact ⟨c,h,hc,hk⟩))
  have hext : IsIso ((extensionOfScalarsComplexGeneral.{u,u,u} q).map g) :=
    inferInstanceAs (IsIso (Q.map ((Ec).map g)))
  change IsIso ((Q ⋙ D.functor).map g)
  apply (isIso_comp_right_iff _ (D.comparison.app K)).mp
  rw [D.comparison.naturality]
  exact IsIso.comp_isIso' hP hext

private theorem regularAction
    {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧ ∀ i, IsSMulRegular (P.X i) c) :
    QuasiIso (F.map ((adjC).unit.app P) ≫ (scalarAction (adjC) θ).app ((Ec).obj P)) := by
  have he := scalarAction_mate (adjC) θ (𝟙 ((Ec).obj P))
  erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.comp_id] at he
  rw [he]
  obtain ⟨Z, p, hZ, hflat, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} P
  have := hf p hp
  have := hθ Z hZ
  have : QuasiIso ((Uc).map ((Ec).map p)) := quotientMap H p hr hflat
  rw [← isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff (Q.map (F.map p)),
    ← Q.map_comp, θ.naturality]
  rw [Q.map_comp, Functor.comp_map]
  infer_instance

section
variable {C : Type u} [SmallCategory C]
local notation "resD" => Functor.obj (Functor.whiskeringRight C _ _) res
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

private def ranLim (C : Type u) [SmallCategory C] (R : Type u) [CommRing R] :
    let π : C ⥤ Discrete PUnit.{u+1} := Functor.star C
    π.ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj ⟨⟨⟩⟩ ≅ lim := by
  intro π
  let e : (Discrete PUnit.{u+1} ⥤ ModuleCat.{u} R) ≌ ModuleCat.{u} R := Functor.equiv
  let adj := e.symm.toAdjunction.comp (π.ranAdjunction (ModuleCat.{u} R))
  exact adj.rightAdjointUniq constLimAdj

private theorem projection
    (hp : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ H))
    {P J I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ}
    {K : CochainComplex (C ⥤ ModuleCat.{u} (A ⧸ H)) ℤ}
    [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)]
    [K.IsStrictlyGE 0] [∀ n, Injective (K.X n)]
    [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (a : J ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K ⟶ I) [QuasiIso b]
    (u : P ⟶ J) [QuasiIso u] (v : (Functor.mapHomologicalComplex
      (Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.extendScalars q)) _).obj P ⟶ K) [QuasiIso v]
    (ha : ∀ i, ((asD).map u).app i ≫ ((asD).map a).app i =
      (adjC).unit.app (P.asFunctor.obj i) ≫ (Uc).map (((asD).map v).app i) ≫ ((asD).map b).app i)
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧
      ∀ i j, IsSMulRegular ((P.X i).obj j) c) :
    Nonempty ((derivedBaseChange q).obj (Q.obj ((lim.mapHomologicalComplex _).obj J)) ≅
      Q.obj ((lim.mapHomologicalComplex _).obj K)) := by
  obtain ⟨F, θ, hf, hθ, hl, hj⟩ := perfect_tensor_model q hp
  let := (ModuleCat.extendRestrictScalarsAdj.{u} q).isRightAdjoint
  let π : C ⥤ Discrete PUnit.{u+1} := Functor.star C
  let W : Discrete PUnit.{u+1} := ⟨⟨⟩⟩
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
  let b' := (sectionRestriction π W (res) K).hom ≫ (T.mapHomologicalComplex _).map b
  let Y := ((π.ran ⋙ (evaluation _ (ModuleCat.{u} (A ⧸ H))).obj W).mapHomologicalComplex
    (.up ℤ)).obj K
  have := restriction_sections_quasiIso π W (res) K b
  have hb' : QuasiIso b' := quasiIso_comp (sectionRestriction π W (res) K).hom
    ((T.mapHomologicalComplex _).map b)
  have := hf b' hb'
  let e := (NatIso.mapHomologicalComplex (ranLim C A) (.up ℤ)).app J
  let e' := (NatIso.mapHomologicalComplex (ranLim C (A ⧸ H)) (.up ℤ)).app K
  refine Nonempty.map (fun d => (derivedBaseChange q).mapIso (Q.mapIso e.symm) ≪≫ d ≪≫
    Q.mapIso e') ?_
  apply reductionTest θ hf hθ (Y := Y) ((T.mapHomologicalComplex _).map a) b'
  have := CochainComplex.isKInjective_of_injective I 0
  have := hj J
  have := hl (StructuredArrow W π)
  refine section_action_iso F (res) π W (scalarAction (adjC) θ) hf K a b ?_
  intro i φ hφ
  have hu : QuasiIso (((asD).map u).app i) :=
    (HomologicalComplex.quasiIso_iff_evaluation u).mp inferInstance i
  have hv : QuasiIso (((asD).map v).app i) :=
    (HomologicalComplex.quasiIso_iff_evaluation v).mp inferInstance i
  have hb : QuasiIso (((asD).map b).app i) :=
    (HomologicalComplex.quasiIso_iff_evaluation b).mp inferInstance i
  refine pointwise_action F (res) (scalarAction (adjC) θ) hf
    (((asD).map u).app i) (((asD).map v).app i) _ (((asD).map a).app i)
      (((asD).map b).app i) hb (ha i) (regularAction θ hf hθ _ ?_) φ hφ
  exact hr.imp_right (by rintro ⟨c, hc, h, h'⟩; exact ⟨c, hc, h, fun n => h' n i⟩)

private theorem unitIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C)
    (h : ∀ i, Injective (K.obj.X i)) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective C) K.obj h
  have hL : L.IsStrictlyGE n :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L (InjectiveObject.ι C) n).mp hn
  let J : CochainComplex.Plus (InjectiveObject C) := ⟨L, n, hL⟩
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj J)))

private def resolutionIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C)
    (J : K.obj.InjectiveResolution) :
    Plus.ι.obj (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) ≅
      Q.obj ((F.mapHomologicalComplex _).obj J.cocomplex) := by
  let L : CochainComplex.Plus C := ⟨J.cocomplex, J.boundedBelow⟩
  let g : K ⟶ L := ObjectProperty.homMk J.ι
  have : IsIso (Plus.Q.map g) := (isIso_iff_of_reflects_iso _ Plus.ι).mp
    ((isIso_Q_map_iff_quasiIso _ _).mpr J.quasiIso)
  have := unitIso F L J.injective
  exact Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso (asIso (Plus.Q.map g)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app L)).symm)

local notation "extD" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.extendScalars q)

private theorem smallReduction [EnoughInjectives (C ⥤ ModuleCat.{u} A)]
    [EnoughInjectives (C ⥤ ModuleCat.{u} (A ⧸ H))]
    (P : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) [P.obj.IsStrictlyGE 0]
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧
      ∀ i j, IsSMulRegular ((P.obj.X i).obj j) c) :
    Nonempty ((reduceToBase H).obj (lim.rightDerivedFunctorPlus.obj (Plus.Q.obj P)) ≅
      Plus.ι.obj (lim.rightDerivedFunctorPlus.obj
        (Plus.Q.obj ((extD).mapCochainComplexPlus.obj P)))) := by
  let M := (extD).mapCochainComplexPlus.obj P
  have : M.obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (extD).map_isZero (P.obj.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨J, hJ, hgeJ⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 P.obj
  obtain ⟨K, _, hgeK⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 M.obj
  let L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ := ((resD).mapHomologicalComplex _).obj K.cocomplex
  have : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (resD).map_isZero (K.cocomplex.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨I, b, hb, hi, hge⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective L 0
  have := CochainComplex.isKInjective_of_injective I 0
  have := hJ inferInstance
  have := J.quasiIso
  have := K.quasiIso
  have := J.injective
  have := K.injective
  let η := (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).unit
  let ρ : P.obj ⟶ ((resD).mapHomologicalComplex _).obj M.obj :=
    { f n := { app := fun j => η.app ((P.obj.X n).obj j)
               naturality := fun _ _ g => η.naturality ((P.obj.X n).map g) }
      comm' i j _ := NatTrans.ext (funext fun k => (η.naturality ((P.obj.d i j).app k)).symm) }
  obtain ⟨a, ha⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso J.ι
    (ρ ≫ ((resD).mapHomologicalComplex _).map K.ι ≫ b)).2
  have hp := quotient_perfect (I := H)
    (hr.imp_right (by rintro ⟨c, hc, h, _⟩; exact ⟨c, hc, h⟩))
  refine Nonempty.map (fun d => (derivedBaseChange q).mapIso (resolutionIso lim P J) ≪≫
    d ≪≫ (resolutionIso lim M K).symm) (projection hp a b J.ι K.ι ?_ hr)
  intro j
  ext n : 1
  exact NatTrans.congr_app (HomologicalComplex.congr_hom ha n) j
end

section

variable {C : Type*} [Category* C] [EssentiallySmall.{u} C]
  [HasLimitsOfShape C (ModuleCat.{u} A)] [EnoughInjectives (C ⥤ ModuleCat.{u} A)]
  [(lim : (C ⥤ ModuleCat.{u} A) ⥤ _).Additive]

private def changeIndex {S : Type u} [SmallCategory S] [EnoughInjectives (S ⥤ ModuleCat.{u} A)]
    (v : S ⥤ C) [v.IsEquivalence] (P : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
    lim.rightDerivedFunctorPlus.obj (Plus.Q.obj P) ≅
      lim.rightDerivedFunctorPlus.obj (Plus.Q.obj
        (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v).mapCochainComplexPlus.obj P)) := by
  let T := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v
  let J := injectiveModel P
  let L := T.mapCochainComplexPlus.obj J
  have := isIso_Q_toInjectiveModel P
  have hJ : QuasiIso (toInjectiveModel P).hom :=
    (isIso_Q_map_iff_quasiIso _ _).mp (Plus.ι.map_isIso (Plus.Q.map (toInjectiveModel P)))
  let t := T.mapCochainComplexPlus.map (toInjectiveModel P)
  have : IsIso (Plus.Q.map t) := (isIso_iff_of_reflects_iso _ Plus.ι).mp
    ((isIso_Q_map_iff_quasiIso _ _).mpr
      (HomologicalComplex.quasiIso_map_of_preservesHomology (toInjectiveModel P).hom T))
  let r := (limitRestriction v (V := ModuleCat.{u} A)).mapCochainComplexPlus.app J
  have (n : ℤ) : IsIso (r.hom.f n) :=
    inferInstanceAs (IsIso (limit.pre (J.obj.X n) v))
  have : IsIso r := (ObjectProperty.isIso_hom_iff _).mp
    (HomologicalComplex.Hom.isIso_of_components r.hom)
  have := unitIso lim L (fun i => T.injective_obj_of_injective (injectiveModel_injective P i))
  exact derivedByModel lim P ≪≫ Plus.Q.mapIso (asIso r) ≪≫
    asIso (lim.rightDerivedFunctorPlusUnit.app L) ≪≫
    (lim.rightDerivedFunctorPlus.mapIso (asIso (Plus.Q.map t))).symm

/-- For a nonnegative diagram regular for the generator of the base ideal, derived
reduction of its derived limit is the derived limit of its ordinary reduction. -/
public theorem limitReduction [HasLimitsOfShape C (ModuleCat.{u} (A ⧸ H))]
    [(lim : (C ⥤ ModuleCat.{u} (A ⧸ H)) ⥤ _).Additive]
    [EnoughInjectives (C ⥤ ModuleCat.{u} (A ⧸ H))]
    (P : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) [P.obj.IsStrictlyGE 0]
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧
      ∀ i j, IsSMulRegular ((P.obj.X i).obj j) c) :
    Nonempty ((reduceToBase H).obj (lim.rightDerivedFunctorPlus.obj (Plus.Q.obj P)) ≅
      Plus.ι.obj (lim.rightDerivedFunctorPlus.obj
        (Plus.Q.obj (((Functor.whiskeringRight C _ _).obj
          (ModuleCat.extendScalars.{u,u,u} q)).mapCochainComplexPlus.obj P)))) := by
  let v := (equivSmallModel.{u} C).inverse
  let T := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v
  let M := T.mapCochainComplexPlus.obj P
  have : M.obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => T.map_isZero (P.obj.isZero_of_isStrictlyGE 0 i hi)
  have := diagram_injectives (SmallModel.{u} C) A
  have := diagram_injectives (SmallModel.{u} C) (A ⧸ H)
  obtain ⟨e⟩ := smallReduction (H := H) M (hr.imp_right (by
    rintro ⟨c, hc, h, h'⟩
    exact ⟨c, hc, h, fun i j => h' i (v.obj j)⟩))
  let K := ((Functor.whiskeringRight C _ _).obj
    (ModuleCat.extendScalars.{u,u,u} q)).mapCochainComplexPlus.obj P
  exact ⟨(reduceToBase H).mapIso (changeIndex v P) ≪≫ e ≪≫
    (Plus.ι.mapIso (changeIndex v K)).symm⟩

end
end Masullo.PartII.Chapter2.Reduction
