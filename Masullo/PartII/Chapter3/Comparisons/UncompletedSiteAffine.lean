module

public import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
import Mathlib.Algebra.Homology.Functor
import Masullo.PartII.Chapter2.Globalisation.Forms

/-! # Completed coefficients on a smooth affine

Complete, Theorem II.3.3.3.2, p. 180. We compute restriction using the
injective model of the diagram of normalized cochains on presentations.
-/

public section
noncomputable section

namespace Masullo.ADIV.UncompletedSiteCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.ADIV.UncompletedProper
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Scalar
open scoped Pointwise
variable {R : Type u} [CommRing R]

private theorem usa323_scalar_iso (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hf : ∀ i, Module.Flat R (P.X i))
    (hz : let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
      IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj P))) :
    IsIso (s • 𝟙 (DerivedCategory.Q.obj P)) := by
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let V := F ⋙ U
  let η := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit
  let q (L : ModuleCat.{u} R) : V.obj L ≃ₗ[R] L ⧸ (I • (⊤ : Submodule R L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{u} R) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{u} R) (x : L) : η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule R L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{u} R) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj P :=
    { f n := η.app (P.X n)
      comm' _ _ _ := (η.naturality _).symm }
  let T := (F.mapHomologicalComplex (.up ℤ)).obj P
  have hz' : IsZero (DerivedCategory.Q.obj ((V.mapHomologicalComplex _).obj P)) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro i
    have h₁ : IsZero (T.homology i) :=
      ((DerivedCategory.homologyFunctor _ i).map_isZero hz).of_iso
        ((DerivedCategory.homologyFunctorFactors _ i).app T).symm
    let e : ((V.mapHomologicalComplex _).obj P).homology i ≅ U.obj (T.homology i) :=
      (T.sc i).mapHomologyIso U
    exact (U.map_isZero h₁).of_iso (((DerivedCategory.homologyFunctorFactors _ i).app _) ≪≫ e)
  rcases hr with rfl | hr
  · have (n : ℤ) : IsIso (ρ.f n) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
      intro x hx
      simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
    have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
    have h₀ := hz'.of_iso (DerivedCategory.Q.mapIso (asIso ρ))
    rw [IsZero.iff_id_eq_zero] at h₀
    rw [zero_smul, ← h₀]
    infer_instance
  · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
      ext n x
      exact (hker (P.X n) _).mpr ⟨x, trivial, rfl⟩)
    have hS : S.ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      have hreg : IsSMulRegular (P.X n) s :=
        Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
      refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg) (hepi _)
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
      exact ⟨y, hy⟩
    have ht := DerivedCategory.triangleOfSES_distinguished hS
    have he : IsIso (DerivedCategory.Q.map (s • 𝟙 P)) :=
      (Triangle.isZero₃_iff_isIso₁ _ ht).mp hz'
    rwa [Functor.map_smul, DerivedCategory.Q.map_id] at he

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). If `W ⊗^L R/(s)` vanishes then `s` acts invertibly on `W`. -/
private theorem usa323_invertible_of_reduction_zero (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (W : DerivedCategory (ModuleCat.{u} R))
    (hz : IsZero ((derivedBaseChange (Ideal.Quotient.mk I)).obj W)) : IsIso (s • 𝟙 W) := by
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage W)
  let e : DerivedCategory.Q.obj P ≅ W :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso W
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  have hi := D.comparison_isIso_of_kFlat P hP
  have := usa323_scalar_iso I s hs hr P hf
    (hz.of_iso (D.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (D.comparison.app P) hi).symm)
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp]
  infer_instance

section ReductionUnit

private theorem usa323_map_smul {S : Type u} [CommRing S] (φ : R →+* S) (a : R)
    (X : DerivedCategory (ModuleCat.{u} S)) :
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map (φ a • 𝟙 X) = a • 𝟙 ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.obj X) := by
  let e := (DerivedCategory.Q (C := ModuleCat.{u} S)).objObjPreimageIso X
  let Y := (DerivedCategory.Q (C := ModuleCat.{u} S)).objPreimage X
  have h0 : ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (φ a • 𝟙 Y) = a • 𝟙 _ := by
    ext n x
    rfl
  have h1 : (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map (φ a • 𝟙 (DerivedCategory.Q.obj Y)) = a • 𝟙 _ := by
    have hn := (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.naturality
      (φ a • 𝟙 Y)
    rw [← cancel_mono ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.app Y)]
    have h2 : φ a • 𝟙 (DerivedCategory.Q.obj Y) = DerivedCategory.Q.map (φ a • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [h2]
    refine hn.trans ?_
    have h3 := (congrArg (DerivedCategory.Q (C := ModuleCat.{u} R)).map h0).trans
      ((Functor.map_smul _ a _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    refine (congrArg (_ ≫ ·) h3).trans ?_
    refine (Linear.comp_smul _ _ _ _ a _).trans ?_
    refine (congrArg (a • ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (Linear.smul_comp _ _ _ a _ _).symm
    exact congrArg (a • ·) (Category.id_comp _).symm
  rw [← cancel_epi ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map e.hom), ← CategoryTheory.Functor.map_comp, Linear.comp_smul,
    Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    CategoryTheory.Functor.map_comp, h1, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

private theorem usa323_zero (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (W : DerivedCategory (ModuleCat.{u} R)) (hi : IsIso (s • 𝟙 W)) :
    IsZero ((derivedBaseChange (Ideal.Quotient.mk I)).obj W) := by
  let q := Ideal.Quotient.mk I
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let Z := D.functor.obj W
  have he : s • 𝟙 ((ModuleCat.restrictScalars.{u} q).mapDerivedCategory.obj Z) = 0 := by
    have hq : q s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hs ▸ Ideal.subset_span (Set.mem_singleton s))
    rw [← usa323_map_smul, hq, zero_smul, Functor.map_zero]
  have hz (g : W ⟶ (ModuleCat.restrictScalars.{u} q).mapDerivedCategory.obj Z) : g = 0 := by
    apply (cancel_epi (s • 𝟙 W)).mp
    rw [comp_zero, Linear.smul_comp, Category.id_comp, ← Category.comp_id g,
      ← Linear.comp_smul, he, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  exact (D.adjunction.homEquiv W Z).injective ((hz _).trans (hz _).symm)

end ReductionUnit

private theorem usa323_test (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L)
    (W : CochainComplex (ModuleCat.{u} R) ℤ) (e : W ≅ CochainComplex.mappingCone g) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk I)).map (DerivedCategory.Q.map g)) ↔
      QuasiIso (s • 𝟙 W) := by
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  have hd := D.functor.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished g)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, DerivedCategory.Q.map_id]
  constructor
  · intro h
    exact usa323_invertible_of_reduction_zero I s hs hr _
      ((Triangle.isZero₃_of_isIso₁ _ hd h).of_iso (D.functor.mapIso (DerivedCategory.Q.mapIso e)))
  · intro h
    exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp
      ((usa323_zero I s hs _ h).of_iso (D.functor.mapIso (DerivedCategory.Q.mapIso e.symm)))
end Scalar

section Diagram

variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]

local notation "Ev" => evaluation C (ModuleCat A)
local notation "Lm" => (lim : (C ⥤ ModuleCat A) ⥤ ModuleCat A)
local notation "Q" => (DerivedCategory.Q (C := ModuleCat A))
local notation "red" I => Q ⋙ derivedBaseChange (Ideal.Quotient.mk I)

private theorem usa323_kInj (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
    (injectiveModel K).obj.IsKInjective := by
  obtain ⟨n, hn⟩ := (injectiveModel K).property
  have := injectiveModel_injective K
  exact CochainComplex.isKInjective_of_injective _ n

/-- A pointwise equivalence modulo a regular or zero generator induces an equivalence
modulo that generator on limits of K-injectives. -/
-- On injective models, the limit preserves equivalences modulo the principal ideal.
private theorem usa323_lim (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s)
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [K.IsKInjective] [L.IsKInjective]
    (g : K ⟶ L) (hg : ∀ c, IsIso ((red I).map ((((Ev).obj c).mapHomologicalComplex _).map g))) :
    IsIso ((red I).map (((Lm).mapHomologicalComplex _).map g)) := by
  let W := CochainComplex.mappingCone g
  have hw : W.IsKInjective := by
    rw [CochainComplex.isKInjective_iff_rightOrthogonal]
    exact ObjectProperty.ext_of_isTriangulatedClosed₃
      (HomotopyCategory.subcategoryAcyclic _).rightOrthogonal _
      (HomotopyCategory.mappingCone_triangleh_distinguished g)
      ((CochainComplex.isKInjective_iff_rightOrthogonal K).mp inferInstance)
      ((CochainComplex.isKInjective_iff_rightOrthogonal L).mp inferInstance)
  have h : QuasiIso (s • 𝟙 W) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro c
    exact (usa323_test I s hs hr _ _
      (CochainComplex.mappingCone.mapHomologicalComplexIso g ((Ev).obj c))).mp (hg c)
  apply (usa323_test I s hs hr _ _
    (CochainComplex.mappingCone.mapHomologicalComplexIso g Lm)).mpr
  have hq := homotopyEquivalences_le_quasiIso _ _ _
    ((Lm).homotopyEquivalences_mapHomologicalComplex_map _
      ((CochainComplex.IsKInjective.quasiIso_iff _).mp h))
  have he : ((Lm).mapHomologicalComplex _).map (s • 𝟙 W) =
      s • 𝟙 (((Lm).mapHomologicalComplex _).obj W) := by
    ext1 i
    apply limit.hom_ext
    intro c
    change limMap (s • 𝟙 (W.X i)) ≫ limit.π _ c = (s • 𝟙 (limit (W.X i))) ≫ limit.π _ c
    rw [limMap_π, Linear.smul_comp, Category.id_comp]
    change _ ≫ (s • 𝟙 _) = _
    rw [Linear.comp_smul, Category.comp_id]
  rw [he] at hq
  exact hq

private def usa323_proj (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ) (c : C) :
    ((Lm).mapHomologicalComplex _).obj K ⟶ K.asFunctor.obj c where
  f n := limit.π (K.X n) c
  comm' i j _ := (limMap_π (K.d i j) c).symm

private theorem usa323_qi (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) (c : C) :
    QuasiIso ((((Ev).obj c).mapHomologicalComplex _).map (toInjectiveModel K).hom) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mp
    ((exists_injectiveModel K).choose_spec.choose_spec : QuasiIso (toInjectiveModel K).hom) c

private theorem usa323_factor {D : Type*} [Category* D] {X Y Z T : D}
    (p : X ⟶ Y) (q : Y ⟶ Z) (r : Z ⟶ T) (_h : IsIso (p ≫ q)) (_h' : IsIso (q ≫ r)) : IsIso p := by
  have hq : IsIso q := by
    refine ⟨r ≫ inv (q ≫ r), by rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩
    have he : r ≫ inv (q ≫ r) = inv (p ≫ q) ≫ p := by
      rw [← Category.id_comp (r ≫ _), ← IsIso.inv_hom_id (p ≫ q)]
      simp only [Category.assoc, ← Category.assoc q r, IsIso.hom_inv_id, Category.comp_id]
    rw [he, Category.assoc, IsIso.inv_hom_id]
  exact (isIso_comp_right_iff p q).mp inferInstance

private theorem usa323_proj_iso (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A))
    (c : C) (t : C ⥤ C) (a : 𝟭 C ⟶ t) (b : (Functor.const C).obj c ⟶ t)
    (hb : b.app c = a.app c)
    (h : ∀ d, IsIso ((red I).map (K.obj.asFunctor.map (a.app d)))) :
    IsIso ((red I).map (usa323_proj (injectiveModel K).obj c)) := by
  let L := (injectiveModel K).obj
  let T := ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj t).mapCochainComplexPlus.obj
    (injectiveModel K)
  let M := (injectiveModel T).obj
  let j := (toInjectiveModel T).hom
  let g : L ⟶ M :=
    (NatTrans.mapHomologicalComplex
      ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).map a) _).app L ≫ j
  have hg (d : C) : IsIso ((red I).map ((((Ev).obj d).mapHomologicalComplex _).map g)) := by
    let i := HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
      (toInjectiveModel K).hom
    have hi (d : C) : IsIso ((red I).map (i.app d)) := by
      have : QuasiIso (i.app d) := usa323_qi K d
      exact (derivedBaseChange _).map_isIso (DerivedCategory.Q.map (i.app d))
    have hj := usa323_qi T d
    change IsIso ((red I).map (L.asFunctor.map (a.app d) ≫
      (((Ev).obj d).mapHomologicalComplex _).map j))
    have hj' : IsIso ((red I).map (((Ev).obj d).mapHomologicalComplex _ |>.map j)) :=
      (derivedBaseChange _).map_isIso (DerivedCategory.Q.map _)
    have hi' : IsIso ((red I).map (L.asFunctor.map (a.app d))) := by
      apply (isIso_comp_left_iff ((red I).map (i.app d)) _).mp
      erw [← CategoryTheory.Functor.map_comp, ← i.naturality, CategoryTheory.Functor.map_comp]
      exact IsIso.comp_isIso' (h d) (hi _)
    erw [CategoryTheory.Functor.map_comp]
    exact IsIso.comp_isIso' hi' hj'
  let cone (n : ℤ) : Cone (M.X n) :=
    ⟨(L.X n).obj c, {
      app d := (L.X n).map (b.app d) ≫ (j.f n).app d
      naturality d e u := by
        dsimp
        rw [Category.id_comp, Category.assoc, ← NatTrans.naturality]
        change _ = _ ≫ (L.X n).map (t.map u) ≫ _
        have be : b.app d ≫ t.map u = b.app e :=
          (b.naturality u).symm.trans (Category.id_comp _)
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, be] }⟩
  let q : L.asFunctor.obj c ⟶ ((Lm).mapHomologicalComplex _).obj M :=
    { f n := limit.lift _ (cone n)
      comm' n m _ := by
        apply limit.hom_ext
        intro d
        change (limit.lift _ (cone n) ≫ limMap (M.d n m)) ≫ limit.π _ d =
          ((L.d n m).app c ≫ limit.lift _ (cone m)) ≫ limit.π _ d
        rw [Category.assoc, limMap_π, limit.lift_π_assoc, Category.assoc ((L.d n m).app c), limit.lift_π]
        change _ ≫ (j.f n).app d ≫ (M.d n m).app d = _ ≫ (L.X m).map (b.app d) ≫ _
        erw [← NatTrans.comp_app, j.comm]
        exact (L.d n m).naturality_assoc (b.app d) _ }
  have eq : usa323_proj L c ≫ q = ((Lm).mapHomologicalComplex _).map g := by
    ext1 n
    apply limit.hom_ext
    intro d
    change (limit.π (L.X n) c ≫ limit.lift _ (cone n)) ≫ limit.π _ d = limMap (g.f n) ≫ limit.π _ d
    rw [Category.assoc, limit.lift_π, limMap_π]
    change _ ≫ (L.X n).map (b.app d) ≫ _ = _ ≫ (L.X n).map (a.app d) ≫ _
    rw [limit.w_assoc, limit.w_assoc]
  have eq' : q ≫ usa323_proj M c = (((Ev).obj c).mapHomologicalComplex _).map g := by
    ext1 n
    change limit.lift _ (cone n) ≫ limit.π _ c = _
    rw [limit.lift_π]
    dsimp only [cone]
    rw [hb]
    rfl
  have := usa323_kInj K
  have := usa323_kInj T
  refine usa323_factor _ ((red I).map q) ((red I).map (usa323_proj M c)) ?_ ?_
  · rw [← CategoryTheory.Functor.map_comp, eq]
    exact usa323_lim I s hs hr g hg
  · rw [← CategoryTheory.Functor.map_comp, eq']
    exact hg c
end Diagram

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

section Charts

-- Pull the chosen labels back to every chart and adjoin them to its original labels.
private theorem usa323_enlarge (C : Chart f) (hC : IsTerminal C.U) :
    ∃ (t : Chart f ⥤ Chart f) (a : 𝟭 _ ⟶ t) (b : (Functor.const _).obj C ⟶ t),
      b.app C = a.app C ∧ ∀ D, IsIso ((Chart.toAffineEtale f).map (a.app D)) := by
  classical
  let W (D : Chart f) := D.V ∪ C.V.image (hC.from D.U).left.unop
  have sub (D : Chart f) : D.V ⊆ W D := Finset.subset_union_left
  let T (D : Chart f) : Chart f := ⟨D.U, W D, by
    intro y
    obtain ⟨x, rfl⟩ := D.generates y
    exact ⟨MvPolynomial.rename (fun i : D.V => (⟨i.val, sub D i.property⟩ : W D)) x,
      MvPolynomial.eval₂Hom_rename _ _ _ _⟩⟩
  let t : Chart f ⥤ Chart f :=
    { obj := T
      map := fun {D E} g => ⟨g.base, by
        intro v hv
        rcases Finset.mem_union.mp hv with h | h
        · exact sub E (g.labels v h)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
        exact ConcreteCategory.congr_hom
          (congrArg (fun l : E.U ⟶ C.U => l.left.unop)
            (hC.hom_ext (hC.from E.U) (g.base ≫ hC.from D.U))) x⟩
      map_id _ := Chart.Hom.ext rfl
      map_comp _ _ := Chart.Hom.ext rfl }
  let a : 𝟭 _ ⟶ t :=
    { app D := ⟨𝟙 D.U, fun _ hx => sub D hx⟩
      naturality D E g := Chart.Hom.ext ((Category.id_comp g.base).trans
        (Category.comp_id g.base).symm) }
  let b : (Functor.const _).obj C ⟶ t :=
    { app D := ⟨hC.from D.U, fun _ hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
      naturality _ _ _ := Chart.Hom.ext (hC.hom_ext _ _) }
  exact ⟨t, a, b, Chart.Hom.ext (hC.hom_ext _ _), fun D => inferInstanceAs (IsIso (𝟙 (op D.U)))⟩

private theorem usa323_vertical [Smooth f] (hc : G.IsICrystalline) {C D : Chart f}
    (g : C ⟶ D) (hg : IsIso ((Chart.toAffineEtale f).map g)) :
    IsIso ((DerivedCategory.Q ⋙ derivedBaseChange (Ideal.Quotient.mk G.I)).map
      ((cechDiagram f N k).obj.asFunctor.map g)) := by
  let F := completedLevels f N k
  let K := normalizedCochains F
  let H := DerivedCategory.Q (C := ModuleCat.{u} A) ⋙ derivedBaseChange (Ideal.Quotient.mk G.I)
  let E := ComplexShape.embeddingUpNat
  let U := NatTrans.mapHomologicalComplex
    ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit (ComplexShape.up ℕ)
  let u := HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (U.app K)
  have hu (B : Chart f) : IsIso (H.map (HomologicalComplex.extendMap (u.app B) E)) :=
    fac_classical_chart_iso f N k hc B
  have h₀ : IsIso (H.map (HomologicalComplex.extendMap (K.asFunctor.map g) E)) := by
    let Z := (affineNatDiagram f N k).map ((Chart.toAffineEtale f).map g)
    have hi : IsIso Z := (affineNatDiagram f N k).map_isIso _
    have hh : IsIso (HomologicalComplex.extendMap Z E) :=
      (E.extendFunctor _).map_isIso Z
    have hn : K.asFunctor.map g ≫ u.app D = u.app C ≫ Z := u.naturality g
    apply (isIso_comp_right_iff _ (H.map (HomologicalComplex.extendMap (u.app D) E))).mp
    erw [← H.map_comp, ← HomologicalComplex.extendMap_comp, hn,
      HomologicalComplex.extendMap_comp, H.map_comp]
    exact IsIso.comp_isIso' (hu C) (H.map_isIso (HomologicalComplex.extendMap Z E))
  let e (B : Chart f) := HomologicalComplex.mapHomologicalComplexExtendIso
    ((evaluation _ (ModuleCat.{u} A)).obj B) K E
  have eq : (cechDiagram f N k).obj.asFunctor.map g ≫ (e D).inv =
      (e C).inv ≫ HomologicalComplex.extendMap (K.asFunctor.map g) E :=
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor
      _ K ((evaluation _ (ModuleCat.{u} A)).map g) E
  apply (isIso_comp_right_iff _ (H.map (e D).inv)).mp
  erw [← H.map_comp, eq, H.map_comp]
  exact IsIso.comp_isIso' (H.map_isIso (e C).inv) h₀

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Restrict uncompleted site sections
to a presentation via the comparison of II.2.1.2.1 and projection of the resolved diagram.
We fix the same natural comparison for all charts. -/
@[expose] def siteChartRestriction [Smooth f] (C : Chart f) :
    DerivedCategory.Plus.ι.obj (siteCohomology f N k) ⟶
      DerivedCategory.Q.obj ((cechNatAt (completedLevels f N k) C).extend
        ComplexShape.embeddingUpNat) :=
  let K := cechDiagram f N k
  let E := (evaluation (Chart f) (ModuleCat.{u} A)).obj C
  let i := (E.mapHomologicalComplex _).map (toInjectiveModel K).hom
  haveI : QuasiIso i := (HomologicalComplex.quasiIso_iff_evaluation _).mp
    ((exists_injectiveModel K).choose_spec.choose_spec : QuasiIso (toInjectiveModel K).hom) C
  DerivedCategory.Plus.ι.map (((comparison_natural N k).choose f).hom ≫
    (derivedByModel lim K).hom) ≫
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (lim.π C) _).app
      (injectiveModel K).obj) ≫ inv (DerivedCategory.Q.map i) ≫
    DerivedCategory.Q.map (HomologicalComplex.mapHomologicalComplexExtendIso E
      (normalizedCochains (completedLevels f N k)) ComplexShape.embeddingUpNat).inv

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Restriction to any presentation of
the whole affine scheme is an equivalence on the special fibre. -/
theorem siteChartRestriction_isIso [Smooth f] (hc : G.IsICrystalline)
    (C : Chart f) (hC : IsTerminal C.U) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map (siteChartRestriction f N k C)) := by
  obtain ⟨t, a, b, hb, ht⟩ := usa323_enlarge f C hC
  obtain ⟨s, hs, hr⟩ := exists_generator N
  have hp := usa323_proj_iso G.I s hs hr (cechDiagram f N k) C t a b hb
    (fun D => usa323_vertical f N k hc _ (ht D))
  have hi := usa323_qi (cechDiagram f N k) C
  unfold siteChartRestriction
  dsimp only
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  let D := derivedBaseChange (Ideal.Quotient.mk G.I)
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' hp ?_)
  · let e := ((comparison_natural N k).choose f) ≪≫
      derivedByModel lim (cechDiagram f N k)
    exact (D.mapIso (DerivedCategory.Plus.ι.mapIso e)).isIso_hom
  · let E := (evaluation (Chart f) (ModuleCat.{u} A)).obj C
    let i := (E.mapHomologicalComplex _).map (toInjectiveModel (cechDiagram f N k)).hom
    have : QuasiIso i := hi
    let e := (asIso (DerivedCategory.Q.map i)).symm ≪≫
      DerivedCategory.Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso E
        (normalizedCochains (completedLevels f N k)) ComplexShape.embeddingUpNat).symm
    exact (D.mapIso e).isIso_hom

end Charts

section Completion

open CompletedSupplements

private def usa323_congr {R T : Type u} [CommRing R] [CommRing T] {k l : R →+* T} (h : k = l) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} k).functor ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} l).functor := by
  subst h
  exact Iso.refl _

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Reducing the derived base change `A → Â` modulo `IÂ` is the base change along the residue map
of the reduction modulo `I`, naturally. -/
private def usa323_squareIso (G : AllOrders.Prism A) :
    derivedBaseChange (algebraMap A (AdicCompletion G.I A)) ⋙
        derivedBaseChange (Ideal.Quotient.mk (completedIdeal G)) ≅
      derivedBaseChange (Ideal.Quotient.mk G.I) ⋙ derivedBaseChange (residue G) :=
  have h : (Ideal.Quotient.mk (completedIdeal G)).comp (algebraMap A (AdicCompletion G.I A)) =
      (residue G).comp (Ideal.Quotient.mk G.I) := RingHom.ext fun a => (residue_mk a).symm
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, 0}
    (algebraMap A (AdicCompletion G.I A)) (Ideal.Quotient.mk (completedIdeal G)) ≪≫
  usa323_congr h ≪≫
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, 0}
    (Ideal.Quotient.mk G.I) (residue G)).symm

private theorem usa323_complete [Smooth f] {Y : DerivedCategory (ModuleCat.{u} A)}
    (g : DerivedCategory.Plus.ι.obj (siteCohomology f N k) ⟶ Y)
    (hg : IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map g)) :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj Y),
      completionMap f N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map g ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  let B := derivedBaseChange (algebraMap A (AdicCompletion G.I A))
  let D := derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))
  let F := completionFunctor (completedIdeal G) completedIdeal_fg
  let η := completionUnit (completedIdeal G) completedIdeal_fg
  have h : IsIso (D.map (B.map g)) := by
    have hi := (derivedBaseChange (residue G)).map_isIso
      ((derivedBaseChange (Ideal.Quotient.mk G.I)).map g)
    have he := NatIso.naturality_1 (usa323_squareIso G).symm g
    rw [← show (B ⋙ D).map g = D.map (B.map g) from rfl, ← he]
    exact IsIso.comp_isIso' (by infer_instance) (IsIso.comp_isIso' hi (by infer_instance))
  have hf : IsIso (F.map (B.map g)) := isIso_completion_map N _ h
  obtain ⟨e, he, _⟩ := completedSiteCohomology_iso_completedSiteComplex f N k
  refine ⟨e ≪≫ @asIso _ _ _ _ (F.map (B.map g)) hf, ?_, ?_⟩
  · change completionMap f N k ≫ e.hom ≫ F.map (B.map g) = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F.map (B.map g)) he).trans (η.naturality (B.map g)).symm)
  · intro ψ hψ
    apply Iso.ext
    apply (bijective_precomp_of_reduction N (completionMap f N k)
      (completedSiteCohomology_isCompletion f N k).2
      (isDerivedComplete_completion (G := G) (B.obj Y))).injective
    dsimp only
    rw [hψ, Iso.trans_hom, ← Category.assoc, he]
    exact η.naturality _

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. For every whole chart, the unique
comparison with the derived completion of its normalized Čech complex carries
the completion map to the completion unit after restriction. -/
theorem site_affine_chart_comparison [Smooth f] (hc : G.IsICrystalline)
    (C : Chart f) (hC : IsTerminal C.U) :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
            (DerivedCategory.Q.obj ((cechNatAt (completedLevels f N k) C).extend
              ComplexShape.embeddingUpNat))),
      completionMap f N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (siteChartRestriction f N k C) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ :=
  usa323_complete f N k _ (siteChartRestriction_isIso f N k hc C hC)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. For every presentation of the whole
affine scheme, composing restriction with its filtered colimit leg gives the comparison
with the completion of the colimit. The degreewise cocone is `generatingSetCocone`. -/
theorem site_affine_colimit_comparison [Smooth f] (hc : G.IsICrystalline)
    (C : Chart f) (hC : IsTerminal C.U) :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
            (DerivedCategory.Q.obj ((affineNatAt (completedLevels f N k) C.U).extend
              ComplexShape.embeddingUpNat))),
      completionMap f N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (siteChartRestriction f N k C ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap
            (chartToAffineNat (completedLevels f N k) C) ComplexShape.embeddingUpNat)) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  apply usa323_complete
  erw [CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso' (siteChartRestriction_isIso f N k hc C hC)
    (fac_classical_chart_iso f N k hc C)

end Completion

section Filtered

variable [Smooth f] (U : X.AffineEtale)

local notation "C₁" => GeneratingSet.toChart (f := f) U
local notation "F₁" => completedLevels f N k
local notation "E₁" => ComplexShape.embeddingUpNat

-- Pass from a cone on an injective resolution to compatible legs in the derived category.
private theorem usa323_cone_leg {L X₁ X₂ Y₁ Y₂ T₁ T₂ B : CochainComplex (ModuleCat.{u} A) ℤ}
    (p : L ⟶ Y₁) (q : L ⟶ Y₂) (i : X₁ ⟶ Y₁) (j : X₂ ⟶ Y₂)
    (e : X₁ ⟶ T₁) (d : X₂ ⟶ T₂) (a : T₁ ⟶ B) (b : T₂ ⟶ B)
    (g : X₁ ⟶ X₂) (h : Y₁ ⟶ Y₂) (hi₁ : QuasiIso i) (hi₂ : QuasiIso j)
    (hp : p ≫ h = q) (hi : g ≫ j = i ≫ h) (ha : g ≫ d ≫ b = e ≫ a) :
    let Q := DerivedCategory.Q (C := ModuleCat.{u} A)
    Q.map p ≫ inv (DerivedCategory.Q.map i) ≫ Q.map e ≫ Q.map a =
    Q.map q ≫ inv (DerivedCategory.Q.map j) ≫ Q.map d ≫ Q.map b := by
  intro Q
  have hq : inv (DerivedCategory.Q.map i) ≫ Q.map g =
      Q.map h ≫ inv (DerivedCategory.Q.map j) := by
    apply (IsIso.inv_comp_eq _).mpr
    change Q.map g = Q.map i ≫ Q.map h ≫ inv (Q.map j)
    rw [← Category.assoc, ← Q.map_comp, ← hi, Q.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [← Q.map_comp e, ← ha, Q.map_comp g, ← Category.assoc (inv _), hq,
    Category.assoc (Q.map h), ← Category.assoc (Q.map p), ← Q.map_comp, hp, Q.map_comp]

private theorem usa323_legs {V W : GeneratingSet f U} (l : V ⟶ W) :
    siteChartRestriction f N k ((C₁).obj V) ≫ DerivedCategory.Q.map
      (HomologicalComplex.extendMap (chartToAffineNat F₁ ((C₁).obj V)) E₁) =
    siteChartRestriction f N k ((C₁).obj W) ≫ DerivedCategory.Q.map
      (HomologicalComplex.extendMap (chartToAffineNat F₁ ((C₁).obj W)) E₁) := by
  let K := normalizedCochains F₁
  let Z := cechDiagram f N k
  let J := (injectiveModel Z).obj
  let i := HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (toInjectiveModel Z).hom
  let C := (C₁).obj V
  let D := (C₁).obj W
  let g : C ⟶ D := (C₁).map l
  let π := usa323_proj J
  let e (B : Chart f) := HomologicalComplex.mapHomologicalComplexExtendIso
    ((evaluation _ (ModuleCat.{u} A)).obj B) K E₁
  let a (B : Chart f) := HomologicalComplex.extendMap (chartToAffineNat F₁ B) E₁
  have hp : π C ≫ J.asFunctor.map g = π D := by
    ext1 n
    exact limit.w (J.X n) g
  have hn : Z.obj.asFunctor.map g ≫ (e D).inv =
      (e C).inv ≫ HomologicalComplex.extendMap (K.asFunctor.map g) E₁ :=
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor
      _ K ((evaluation _ (ModuleCat.{u} A)).map g) E₁
  have hl : K.asFunctor.map g ≫ chartToAffineNat F₁ D = chartToAffineNat F₁ C := by
    ext1 n
    exact (generatingSetCocone F₁ n U).w l
  have ha : Z.obj.asFunctor.map g ≫ (e D).inv ≫ a D = (e C).inv ≫ a C := by
    erw [← Category.assoc, hn, Category.assoc, ← HomologicalComplex.extendMap_comp, hl]
    rfl
  have hiC : QuasiIso (i.app C) := usa323_qi Z C
  have hiD : QuasiIso (i.app D) := usa323_qi Z D
  have he := usa323_cone_leg (π C) (π D) (i.app C) (i.app D) (e C).inv (e D).inv
    (a C) (a D) (Z.obj.asFunctor.map g) (J.asFunctor.map g) hiC hiD hp (i.naturality g) ha
  unfold siteChartRestriction
  simp only [Category.assoc]
  exact congrArg (DerivedCategory.Plus.ι.map (((comparison_natural N k).choose f).hom ≫
    (derivedByModel lim Z).hom) ≫ ·) he

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The same comparison works for
all the legs of the filtered colimit over generating sets of the whole affine. -/
theorem site_affine_filtered_comparison (hc : G.IsICrystalline) (hU : IsTerminal U) :
    (∀ n, IsFiltered (GeneratingSet f U) ∧ Nonempty (IsColimit (generatingSetCocone F₁ n U))) ∧
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
            (DerivedCategory.Q.obj ((affineNatAt F₁ U).extend E₁))),
      ∀ V : GeneratingSet f U, completionMap f N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (siteChartRestriction f N k ((C₁).obj V) ≫ DerivedCategory.Q.map
            (HomologicalComplex.extendMap (chartToAffineNat F₁ ((C₁).obj V)) E₁)) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  refine ⟨fun n => generatingSetCocone_filtered F₁ n U, ?_⟩
  have hf := generatingSet_isFiltered (f := f) U
  obtain ⟨V⟩ := hf.nonempty
  obtain ⟨φ, hφ, huniq⟩ := site_affine_colimit_comparison f N k hc ((C₁).obj V) hU
  refine ⟨φ, ?_, fun ψ hψ => huniq ψ (hψ V)⟩
  intro W
  rw [usa323_legs f N k U (IsFiltered.rightToMax V W),
    ← usa323_legs f N k U (IsFiltered.leftToMax V W)]
  exact hφ

end Filtered

section Families

private theorem usa323_limit_iso {B : Type u} [CommRing B] [Algebra A B]
    (S : Masullo.System B) (D : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (e : ∀ n : ℕ, (B ⧸ S.level n) ≃ₗ[A] D.obj (OrderDual.toDual n.succPNat))
    (he : ∀ (m n : ℕ) (g : OrderDual.toDual m.succPNat ⟶ OrderDual.toDual n.succPNat)
      (x : B), D.map g (e m (Ideal.Quotient.mk _ x)) = e n (Ideal.Quotient.mk _ x)) :
    letI := FactorialLimit.limitAlgebra S A
    ∃ φ : ModuleCat.of A S.limit ≅ limit D, ∀ (n : ℕ) (x : S.limit),
      limit.π D (OrderDual.toDual n.succPNat) (φ.hom x) = e n (x.val n) := by
  let _ := FactorialLimit.limitAlgebra S A
  let M := ModuleCat.of A S.limit
  let p (n : ℕ) : M ⟶ D.obj (OrderDual.toDual n.succPNat) :=
    ModuleCat.ofHom ((e n).toLinearMap.comp
      ({ toFun := fun x : S.limit => x.val n
         map_add' := fun _ _ => rfl
         map_smul' := by
           intro a x
           rw [Algebra.smul_def, Algebra.smul_def]
           rfl } : S.limit →ₗ[A] B ⧸ S.level n))
  let π (r : ℕ+ᵒᵈ) : M ⟶ D.obj r := by
    rcases r with ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    · exact p n
  let c : Cone D := ⟨M, {
    app := π
    naturality := by
      rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ g <;> try exact False.elim (Nat.lt_irrefl _ (by assumption))
      erw [Category.id_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : S.limit) => ?_)
      change e n (x.val n) = D.map g (e m (x.val m))
      have h : n ≤ m := Nat.le_of_succ_le_succ (leOfHom g)
      rw [← S.compat x h]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val m)
      rw [← hy, Ideal.Quotient.factor_mk]
      exact (he m n g y).symm }⟩
  have hl : Nonempty (IsLimit ((forget (ModuleCat.{u} A)).mapCone c)) := by
    apply (Types.isLimit_iff _).mpr
    intro y hy
    let z (n : ℕ) := (e n).symm (y (OrderDual.toDual n.succPNat))
    have hz (n : ℕ) : e n (z n) = y (OrderDual.toDual n.succPNat) :=
      (e n).apply_symm_apply _
    have h (n : ℕ) : S.step n (z (n + 1)) = z n := by
      let g : OrderDual.toDual (n+1).succPNat ⟶ OrderDual.toDual n.succPNat :=
        homOfLE (show OrderDual.toDual (n+1).succPNat ≤ OrderDual.toDual n.succPNat from Nat.le_succ (n+1))
      apply (e n).injective
      rw [hz, ← hy g, ← hz (n+1)]
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z (n+1))
      rw [← hx]
      exact (he _ _ g x).symm
    let x : S.limit := ⟨z, TauCeti.mem_ringTowerLimit.mpr h⟩
    refine ⟨x, ?_, ?_⟩
    · rintro ⟨_ | n, hn⟩
      · exact False.elim (Nat.lt_irrefl _ hn)
      · exact hz n
    · intro x' hx'
      exact Subtype.ext (funext fun n => (e n).injective
        ((hx' (OrderDual.toDual n.succPNat)).trans (hz n).symm))
  let l := isLimitOfReflects (forget (ModuleCat.{u} A)) hl.some
  refine ⟨l.conePointUniqueUpToIso (limit.isLimit D), ?_⟩
  intro n x
  exact ConcreteCategory.congr_hom (l.conePointUniqueUpToIso_hom_comp
    (limit.isLimit D) (OrderDual.toDual n.succPNat)) x

open AllOrders
open scoped Simplicial

variable (U : X.AffineEtale) (V : Generators G (etaleAlgebra f U))

/-- Paper: Complete Definition II.1.6.1.1, p. 155. View a finite set of algebra
generators on an affine étale object as a presentation on the site. -/
@[expose] def generatorsChart : Chart f where
  U := U
  V := V.elems
  generates := by
    intro y
    have h : Algebra.adjoin (A ⧸ G.I)
        (Set.range (Subtype.val : V.elems → etaleAlgebra f U)) = ⊤ := by
      rw [Subtype.range_val]
      exact V.adjoin
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact ((AlgHom.range_eq_top _).mp h) y

local notation "C₀" => generatorsChart f U V

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The comparison in one cosimplicial
degree identifies the quotient of index `n` with factorial order `n+1`. -/
theorem datumLevelComparison (a : SimplexCategory) :
    ∃ φ : V.completionModule N k a.len ≅ limit ((Functor.curry.obj (levelModules f N k)).obj (C₀, a)),
      ∀ (n : ℕ) (x : ((V.presentation a.len).system N k).limit),
        limit.π ((Functor.curry.obj (levelModules f N k)).obj (C₀, a)) (OrderDual.toDual n.succPNat) (φ.hom x) =
          Ideal.quotientEquivAlgOfEq A
            ((V.presentation a.len).weighted_eq_factorialLevel N k n.succPNat) (x.val n) := by
  let P := V.presentation a.len
  let S := P.system N k
  let e (n : ℕ) := (Ideal.quotientEquivAlgOfEq A
    (P.weighted_eq_factorialLevel N k n.succPNat)).toLinearEquiv
  refine usa323_limit_iso S ((Functor.curry.obj (levelModules f N k)).obj (C₀, a)) e ?_
  intro m n g x
  have eq : N.adamsMap k (Chart.substitute (𝟙 C₀) (𝟙 a))
      (Chart.kernel_substitute (𝟙 C₀) (𝟙 a)) x = x := by
    apply Subtype.ext
    change N.renameLocalization id x.val = x.val
    rw [Normalized.renameLocalization_id]
    rfl
  exact congrArg (Ideal.Quotient.mk _) eq

variable (dat : V.CechDatum N k)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The comparison between the two
models of the cosimplicial module sends a family to its residues at every order. -/
theorem datumDiagramComparison :
    ∃ e : dat.diagram ≅ (completedLevels f N k).obj C₀,
      ∀ a : SimplexCategory, e.hom.app a =
        (dat.iso a.len).hom ≫ (datumLevelComparison f N k U V a).choose.hom := by
  let e (a : SimplexCategory) := dat.iso a.len ≪≫ (datumLevelComparison f N k U V a).choose
  refine ⟨NatIso.ofComponents e ?_, fun _ => rfl⟩
  intro a b θ
  apply limit.hom_ext
  rintro ⟨_ | n, hn⟩
  · exact False.elim (Nat.lt_irrefl _ hn)
  let D := Functor.curry.obj (levelModules f N k)
  let r := OrderDual.toDual n.succPNat
  change (dat.diagram.map θ ≫ (e b).hom) ≫ limit.π (D.obj (C₀, b)) r =
    ((e a).hom ≫ limMap (D.map (𝟙 C₀, θ))) ≫ limit.π (D.obj (C₀, b)) r
  rw [Category.assoc (e a).hom, limMap_π, ← Category.assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let p (a : SimplexCategory) := (datumLevelComparison f N k U V a).choose
  change limit.π (D.obj (C₀, b)) r ((p b).hom ((dat.iso b.len).hom (dat.diagram.map θ x))) =
    (D.map (𝟙 C₀, θ)).app r
      (limit.π (D.obj (C₀, a)) r ((p a).hom ((dat.iso a.len).hom x)))
  have hp := (datumLevelComparison f N k U V b).choose_spec n
  have hq := (datumLevelComparison f N k U V a).choose_spec n
  erw [hp, hq, dat.compat θ x]
  let z := (dat.iso a.len).hom x
  let S := (V.presentation a.len).system N k
  have hz := Ideal.Quotient.mk_surjective ((show S.limit from z).val n)
  obtain ⟨w, hw⟩ := hz
  let T := (V.presentation b.len).system N k
  let σ := V.substitution θ
  change Ideal.quotientEquivAlgOfEq A _ (Ideal.quotientMap (T.level n)
    (σ.map N k).toRingHom (σ.weighted_le_comap N k (n+1)) ((show S.limit from z).val n)) = _
  erw [← hw]
  rfl

open Masullo.ADIII

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Normalization on one cosimplicial
module, with the codegeneracy kernels and alternating coface differential used on the site.
Deviation: the private body of `ADIII.normalizedCosimplicialComplex` is unavailable here. -/
@[expose] def datumNormalized (M : CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of
    (fun a => ModuleCat.of A (cosimplicialNormSubmodule M a))
    (fun a => ModuleCat.ofHom
      (((cosimplicialCofaceSum M a).comp (cosimplicialNormSubmodule M a).subtype).codRestrict
        (cosimplicialNormSubmodule M (a + 1)) fun x => cofaceSum_mem M a x.val x.property))
    (fun a => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (cofaceSum_cofaceSum M a x.val)))

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The identification on normalized
cochains induced by the levelwise projection formula in `datumDiagramComparison`. -/
@[expose] def datumChartIso :
    datumNormalized dat.diagram ≅ cechNatAt (completedLevels f N k) C₀ := by
  let e := (datumDiagramComparison f N k U V dat).choose
  let φ (a : ℕ) : (datumNormalized dat.diagram).X a ≅
      (cechNatAt (completedLevels f N k) C₀).X a :=
    { hom := ModuleCat.ofHom ((e.hom.app (.mk a)).hom.restrict (normMap_mem e.hom a))
      inv := ModuleCat.ofHom ((e.inv.app (.mk a)).hom.restrict (normMap_mem e.inv a))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (e.hom_inv_id_app (.mk a)) x.val))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (e.inv_hom_id_app (.mk a)) x.val)) }
  refine HomologicalComplex.Hom.isoOfComponents φ ?_
  rintro a _ rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
  have hd := normalizedCochains_d (completedLevels f N k) C₀ a
    ⟨(e.hom.app (.mk a)).hom x.val, normMap_mem e.hom a x.val x.property⟩
  have hh := normMap_cofaceSum e.hom a x.val
  simp only [datumNormalized, CochainComplex.of_d]
  exact hd.trans hh.symm

open CompletedSupplements

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. On an affine scheme, for any generating
set and any model of its Čech datum, completion of the Čech object computes completed
site cohomology. Restriction uses the specified level identifications of the datum. -/
theorem site_affine_datum_comparison [Smooth f] (hc : G.IsICrystalline) (hU : IsTerminal U) :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
            (representedBy.obj (datumNormalized dat.diagram))),
      completionMap f N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (siteChartRestriction f N k C₀ ≫ (representedBy.mapIso (datumChartIso f N k U V dat)).inv) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  apply usa323_complete
  erw [CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso' (siteChartRestriction_isIso f N k hc C₀ hU)
    ((derivedBaseChange _).map_isIso (representedBy.mapIso (datumChartIso f N k U V dat)).inv)

end Families

section Fibre
variable [Smooth f]

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Étale hypercohomology of the
de Rham complex on the affine étale basis. We use the étale model of the
trivial connection supplied by Proposition II.2.2.1.1. -/
@[expose] def etaleDeRhamCohomology (hc : G.IsICrystalline) :
    DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  etaleDRSections f (fac_crystal_reduction_unit f N k hc).choose_spec.2.2.choose

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The chosen model really has a
compatible horizontal basis. Its hypercohomology agrees with the Zariski model
by the unit crystal comparison. -/
theorem etaleDeRhamCohomology_model (hc : G.IsICrystalline) :
    ∃ E : EtaleMIC f, IsUnitMIC f E ∧ Induces f N k (unitCrystal f N k) E ∧
      ∃ T : EtaleDR f E, etaleDeRhamCohomology f N k hc = etaleDRSections f T ∧
        Nonempty (etaleDRSections f T ≅ zariskiDeRhamCohomology f) := by
  let h := fac_crystal_reduction_unit f N k hc
  exact ⟨h.choose, h.choose_spec.2.1, h.choose_spec.1, h.choose_spec.2.2.choose, rfl,
    h.choose_spec.2.2.choose_spec.1⟩

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Fix the uncompleted unit crystal
comparison once for the given étale model. The upstream comparison supplies existence,
without asserting independence of the choice. -/
@[expose] def facEtaleDeRhamIso (hc : G.IsICrystalline) :
    (reduceToBase G.I).obj (siteCohomology f N k) ≅ etaleDeRhamCohomology f N k hc :=
  let h := fac_crystal_reduction_unit f N k hc
  eqToIso (congrArg (reduceToBase G.I).obj (facCohomology_unit f N k).symm) ≪≫
    ((fac_crystal_reduction f N k hc (unitCrystal f N k) h.choose h.choose_spec.1).2
      h.choose_spec.2.2.choose).some

private theorem usa323_reduced :
    IsIso ((derivedBaseChange (AdicCompletion.evalOneₐ G.I).toRingHom).map
      (completionMap f N k)) := by
  let q := Ideal.Quotient.mk (completedIdeal G)
  let v := (AdicCompletion.evalOneₐ G.I).toRingHom
  let u := Ideal.Quotient.lift (completedIdeal G) v (by
    intro a ha
    exact RingHom.mem_ker.mp (show a ∈ RingHom.ker v by
      rw [show RingHom.ker v = completedIdeal G from
        AdicCompletion.ker_evalOneₐ_eq_map G.I G.locallyPrincipal.fg]
      exact ha))
  let e : derivedBaseChange q ⋙ derivedBaseChange u ≅ derivedBaseChange v :=
    totalDerivedExtensionScalarsComp.{u,0} q u ≪≫ usa323_congr (RingHom.ext fun _ => rfl)
  let g := completionMap f N k
  have h : IsIso ((derivedBaseChange q ⋙ derivedBaseChange u).map g) := by
    have := (completedSiteCohomology_isCompletion f N k).2
    exact (derivedBaseChange u).map_isIso ((derivedBaseChange (Ideal.Quotient.mk
      (completedIdeal G))).map g)
  rw [← NatIso.naturality_1 e g]
  exact IsIso.comp_isIso' (by infer_instance) (IsIso.comp_isIso' h (by infer_instance))

/-- Paper: Complete Theorem II.3.3.3.2, p. 180, equation (II.3.3.3.4). The unique
comparison over A₀ whose pullback along the reduction of the completion map
is the fixed uncompleted comparison, after the scalar tower identification.
Deviation: uniqueness is relative to the choice in `facEtaleDeRhamIso`. -/
theorem site_etale_deRham_comparison (hc : G.IsICrystalline) :
    ∃! φ : (derivedBaseChange (AdicCompletion.evalOneₐ G.I).toRingHom).obj
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) ≅
          etaleDeRhamCohomology f N k hc,
      (derivedBaseChange (AdicCompletion.evalOneₐ G.I).toRingHom).map (completionMap f N k) ≫
        φ.hom =
      (totalDerivedExtensionScalarsComp.{u,0} (algebraMap A (AdicCompletion G.I A))
        (AdicCompletion.evalOneₐ G.I).toRingHom).hom.app
          (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ≫ (facEtaleDeRhamIso f N k hc).hom := by
  let e := @asIso _ _ _ _ _ (usa323_reduced f N k)
  let t := (totalDerivedExtensionScalarsComp.{u,0} (algebraMap A (AdicCompletion G.I A))
    (AdicCompletion.evalOneₐ G.I).toRingHom).app
      (DerivedCategory.Plus.ι.obj (siteCohomology f N k))
  refine ⟨e.symm ≪≫ t ≪≫ facEtaleDeRhamIso f N k hc, ?_, ?_⟩
  · exact e.hom_inv_id_assoc _
  · intro ψ hψ
    apply Iso.ext
    apply (cancel_epi e.hom).mp
    exact hψ.trans (e.hom_inv_id_assoc _).symm

end Fibre

section Spec

open AllOrders CompletedSupplements

variable {R : Type u} [CommRing R]
local notation "U₀" => AffineEtale.whole (CommRingCat.of R)

/-- The identity affine étale object is terminal on the affine étale basis of Spec R. -/
@[expose] def wholeIsTerminal (R : Type u) [CommRing R] :
    IsTerminal (AffineEtale.whole (CommRingCat.of R)) := by
  let U := AffineEtale.whole (CommRingCat.of R)
  have : IsIso U.hom := inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of R))))
  refine IsTerminal.ofUniqueHom (fun V =>
    MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
      ((Category.comp_id _).trans (Spec.map_preimage _))) ?_
  intro V m
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  apply (cancel_mono U.hom).mp
  exact (Foundations.ChartSite.EtaleChart.affineEtale_w m).trans
    ((Category.comp_id _).trans (Spec.map_preimage _)).symm

variable (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  [α : Algebra (A ⧸ G.I) R] (V : Generators G R) (dat : V.CechDatum N k)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Restriction for an arbitrary
Čech datum on `Spec R`, transporting only the algebra structure along its
identification with the structure morphism. -/
@[expose] def specDatumRestriction [Smooth g]
    (h : α = (chartScalars g U₀).toAlgebra) :
    DerivedCategory.Plus.ι.obj (siteCohomology g N k) ⟶
      representedBy.obj (datumNormalized dat.diagram) := by
  subst α
  exact siteChartRestriction g N k (generatorsChart g U₀ V) ≫
    (representedBy.mapIso (datumChartIso g N k U₀ V dat)).inv

private theorem usa323_spec_iso [Smooth g] (hc : G.IsICrystalline)
    (h : α = (chartScalars g U₀).toAlgebra) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (specDatumRestriction N k g V dat h)) := by
  subst α
  change IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
    (siteChartRestriction g N k (generatorsChart g U₀ V) ≫
      (representedBy.mapIso (datumChartIso g N k U₀ V dat)).inv))
  erw [CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso' (siteChartRestriction_isIso g N k hc (generatorsChart g U₀ V) (wholeIsTerminal R))
    ((derivedBaseChange _).map_isIso (representedBy.mapIso (datumChartIso g N k U₀ V dat)).inv)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Every finite generating set and
every compatible Čech datum give the affine comparison over the completed ring.
Deviation: `datumNormalized` spells out the normalized cochains of the datum. -/
theorem site_affine_comparison (hc : G.IsICrystalline) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R))
    letI : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr V.smooth)
    let h : α = (chartScalars p U₀).toAlgebra := by
      apply Algebra.algebra_ext
      intro x
      change algebraMap (A ⧸ G.I) R x = chartScalars p U₀ x
      unfold Masullo.PartII.Chapter2.chartScalars
      change _ = (Spec.preimage (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)))).hom x
      rw [Category.id_comp, Spec.preimage_map]
      rfl
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology p N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
            (representedBy.obj (datumNormalized dat.diagram))),
      completionMap p N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (specDatumRestriction N k p V dat h) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  intro p h
  have hp : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr V.smooth)
  exact usa323_complete p N k _ (usa323_spec_iso N k p V dat hc h)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Transport of the affine comparison to
`Generators.CechDatum.object` along a given identification of normalized complexes.
The theorem `site_affine_object_comparison_unconditional` below supplies this identification. -/
theorem site_affine_object_comparison (hc : G.IsICrystalline)
    (hn : ∀ M : CosimplicialObject (ModuleCat.{u} A),
      Masullo.ADIII.normalizedCosimplicialComplex.obj M = datumNormalized M) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R))
    letI : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr V.smooth)
    let h : α = (chartScalars p U₀).toAlgebra := by
      apply Algebra.algebra_ext
      intro x
      change algebraMap (A ⧸ G.I) R x = chartScalars p U₀ x
      unfold Masullo.PartII.Chapter2.chartScalars
      change _ = (Spec.preimage (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)))).hom x
      rw [Category.id_comp, Spec.preimage_map]
      rfl
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology p N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
            dat.object),
      completionMap p N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (specDatumRestriction N k p V dat h ≫
            eqToHom (congrArg representedBy.obj (hn dat.diagram).symm)) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  intro p h
  have hp : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr V.smooth)
  apply usa323_complete
  erw [CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso' (usa323_spec_iso N k p V dat hc h)
    ((derivedBaseChange _).map_isIso (eqToHom (congrArg representedBy.obj (hn dat.diagram).symm)))

section DatumNormalization

private theorem usa351_normalization (M : CosimplicialObject (ModuleCat.{u} A)) :
    Masullo.ADIII.normalizedCosimplicialComplex.obj M = datumNormalized M := by
  exact Masullo.ADIII.normalizedCosimplicialComplex_obj M
    (fun a x => cofaceSum_mem M a x.val x.property)
    (fun a => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (cofaceSum_cofaceSum M a x.val)))

end DatumNormalization

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Restriction from the site to the
Čech–Alexander object of the datum, using the common normalized cochain complex. -/
def specDatumObjectRestriction [Smooth g]
    (h : α = (chartScalars g U₀).toAlgebra) :
    DerivedCategory.Plus.ι.obj (siteCohomology g N k) ⟶ dat.object :=
  specDatumRestriction N k g V dat h ≫
    eqToHom (congrArg representedBy.obj (usa351_normalization dat.diagram).symm)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. For any finite generating set and
compatible Čech datum, restriction induces a unique isomorphism from completed
site cohomology to the derived completion of the Čech–Alexander object. -/
theorem site_affine_object_comparison_unconditional (hc : G.IsICrystalline) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R))
    letI : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr V.smooth)
    let h : α = (chartScalars p U₀).toAlgebra := by
      have he : chartScalars p U₀ = algebraMap (A ⧸ G.I) R := by
        refine (congrArg (fun g => (Spec.preimage g).hom) (Category.id_comp p)).trans ?_
        exact congrArg CommRingCat.Hom.hom (Spec.preimage_map _)
      exact toAlgebra_algebraMap.symm.trans (congrArg RingHom.toAlgebra he.symm)
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology p N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj dat.object),
      completionMap p N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (specDatumObjectRestriction N k p V dat h) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  exact site_affine_object_comparison N k V dat hc usa351_normalization

end Spec

section Witness

open AllOrders

private theorem usa323_point (B : Type u) [CommRing B] :
    Nonempty ((cohomologyAt 0).obj (zariskiDeRhamCohomology
      (𝟙 (Spec (CommRingCat.of B)))) ≅ ModuleCat.of B B) := by
  let R : SmoothAlgebra B := ⟨CommAlgCat.of B B, inferInstanceAs (Algebra.Smooth B B)⟩
  let K := KaehlerDifferential.deRhamComplex B B
  have h : Nonempty (representedBy.obj K ≅ zariskiDeRhamCohomology
      (Spec.map (𝟙 (CommRingCat.of B)))) := formsDiagram_iso R
  rw [Spec.map_id] at h
  have hd : K.d 0 1 = 0 := by
    ext x
    exact (exteriorPower.oneEquiv B (KaehlerDifferential B B)).injective
      (Subsingleton.elim _ _)
  exact ⟨(cohomologyAt 0).mapIso h.some.symm ≪≫ cohomologyIso K 0 ≪≫
    K.isoHomologyπ₀.symm ≪≫ K.iCyclesIso 0 1 (by simp) hd ≪≫
    (exteriorPower.zeroEquiv B (KaehlerDifferential B B)).toModuleIso⟩

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. For either fraction choice over
the integral prism with zero ideal, the identity scheme admits an empty presentation
and a Čech datum. The special fibre has H⁰ isomorphic to ℤ/0. In particular, changing
the sign of the completed comparison changes the induced map on H⁰. -/
theorem site_affine_witness (k : Choice) :
    let B := ℤ ⧸ intPrism.I
    let p := 𝟙 (Spec (CommRingCat.of B))
    let φ := (site_etale_deRham_comparison p intNormalized k intPrism_isICrystalline).exists.choose
    intPrism.IsICrystalline ∧ intPrism.I = ⊥ ∧ Smooth p ∧
      (∃ V : Generators intPrism B, V.elems = ∅ ∧ Nonempty (V.CechDatum intNormalized k)) ∧
      Nonempty ((cohomologyAt 0).obj ((derivedBaseChange
        (AdicCompletion.evalOneₐ intPrism.I).toRingHom).obj
          (DerivedCategory.Plus.ι.obj (completedSiteCohomology p intNormalized k))) ≅
        ModuleCat.of B B) ∧
      ¬ IsZero ((cohomologyAt 0).obj
        (etaleDeRhamCohomology p intNormalized k intPrism_isICrystalline)) ∧
      (cohomologyAt 0).map φ.hom ≠ - (cohomologyAt 0).map φ.hom := by
  intro B p φ
  have hn : (1 : B) ≠ -1 := by
    let q : B →+* ℤ := Ideal.Quotient.lift intPrism.I (RingHom.id ℤ)
      (fun a ha => show a = 0 from ha)
    intro he
    have h := congrArg q he
    rw [map_one, map_neg, map_one] at h
    exact absurd h (by decide)
  let V : Generators intPrism B :=
    { elems := ∅
      adjoin := by
        apply top_unique
        intro x _
        exact Subalgebra.algebraMap_mem _ x
      smooth := inferInstance }
  let d := (fac_crystal_reduction_unit p intNormalized k
    intPrism_isICrystalline).choose_spec.2.2.choose_spec.1.some
  let e : (cohomologyAt 0).obj
      (etaleDeRhamCohomology p intNormalized k intPrism_isICrystalline) ≅ ModuleCat.of B B :=
    (cohomologyAt 0).mapIso d ≪≫ (usa323_point B).some
  let i := (cohomologyAt 0).mapIso φ
  refine ⟨intPrism_isICrystalline, intPrism_I, inferInstance,
    ⟨V, rfl, V.exists_cechDatum intNormalized k⟩, ⟨i ≪≫ e⟩, ?_, ?_⟩
  · intro hz
    have h := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso e.symm)
    exact hn (h.elim _ _)
  · intro he
    have h : (𝟙 (ModuleCat.of B B)) = - 𝟙 _ := by
      apply (cancel_epi (i ≪≫ e).hom).mp
      rw [Iso.trans_hom]
      rw [Category.comp_id, Preadditive.comp_neg, Category.comp_id,
        ← Preadditive.neg_comp]
      exact congrArg (· ≫ e.hom) (show i.hom = -i.hom from he)
    exact hn (ConcreteCategory.congr_hom h (1 : B))

end Witness

end Masullo.ADIV.UncompletedSiteCompletion
