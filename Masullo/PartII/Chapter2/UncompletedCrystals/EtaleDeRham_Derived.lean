module

import StacksFrontier.Homology.DerivedIndexing.Basic
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Projection
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # Derived limits of complexes with two face maps

A retraction of one face which kills the other forces vanishing of all
higher limits of that row, including the ordinary limit. Apply this to
the positive-degree rows to compute the derived limit by degree zero.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDProjection
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GlobalCris.ADIVComparison ADIV.Interpolation.HodgeTateSpectral
universe u
attribute [local instance] HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
  diagram_injectives
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "upN" => ComplexShape.up ℕ

section
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
  (T : I ⥤ I)
local notation "W" => Functor.obj (Functor.whiskeringLeft I I (ModuleCat R)) T

private theorem lift_pull {E : I ⥤ ModuleCat.{u} R} (J : InjectiveResolution E)
    (r : T ⋙ E ⟶ E) :
    ∃ b : ((W).mapHomologicalComplex upN).obj J.cocomplex ⟶ J.cocomplex,
      (W).map (J.ι.f 0) ≫ b.f 0 = r ≫ J.ι.f 0 := by
  let K := ((W).mapHomologicalComplex upN).obj J.cocomplex
  let a := (W).map (J.ι.f 0)
  have ha : a ≫ K.d 0 1 = 0 :=
    ((W).map_comp _ _).symm.trans
      ((congrArg (W).map J.ι_f_zero_comp_complex_d).trans ((W).map_zero _ _))
  have e₀ : (ShortComplex.mk a (K.d 0 1) ha).Exact := J.exact₀.map (W)
  have em (n : ℕ) : (K.sc' n (n+1) (n+2)).Exact := (J.exact_succ n).map (W)
  let g₀ := Injective.factorThru (r ≫ J.ι.f 0) a
  have comm₀ : a ≫ g₀ = r ≫ J.ι.f 0 := Injective.comp_factorThru _ _
  have kill₀ : a ≫ (g₀ ≫ J.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, comm₀, Category.assoc, J.ι_f_zero_comp_complex_d, comp_zero]
  let g₁ := e₀.descToInjective _ kill₀
  refine ⟨CochainComplex.mkHom K J.cocomplex g₀ g₁ (e₀.comp_descToInjective _ kill₀)
    (fun n ⟨f, f', w⟩ ↦ ?_), comm₀⟩
  have kill : K.d n (n+1) ≫ (f' ≫ J.cocomplex.d (n+1) (n+2)) = 0 := by
    rw [← Category.assoc, w, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact ⟨(em n).descToInjective _ kill, (em n).comp_descToInjective _ kill⟩

private theorem vanish {E : I ⥤ ModuleCat.{u} R}
    (s t : 𝟭 _ ⟶ T) (r : T ⋙ E ⟶ E)
    (hs : Functor.whiskerRight s E ≫ r = 𝟙 E)
    (ht : Functor.whiskerRight t E ≫ r = 0)
    (i : ℕ) : IsZero (((lim (J := I)).rightDerived i).obj E) := by
  let P := lim (J := I) (C := ModuleCat.{u} R)
  let J := injectiveResolution E
  apply (J.isoRightDerivedObj P i).isZero_iff.2
  obtain ⟨b, hb⟩ := lift_pull T J r
  let K := ((W).mapHomologicalComplex upN).obj J.cocomplex
  let u (v : 𝟭 _ ⟶ T) : 𝟭 (I ⥤ ModuleCat.{u} R) ⟶ (W) := (Functor.whiskeringLeft I I _).map v
  let σ (v : 𝟭 _ ⟶ T) : J.cocomplex ⟶ K :=
    { f := fun n ↦ (u v).app (J.cocomplex.X n)
      comm' := fun n m _ ↦ ((u v).naturality (J.cocomplex.d n m)).symm }
  have comm (v : 𝟭 _ ⟶ T) : J.ι.f 0 ≫ ((σ v) ≫ b).f 0 =
      ((u v).app E ≫ r) ≫ J.ι.f 0 := by
    change J.ι.f 0 ≫ (u v).app _ ≫ b.f 0 = _
    have hn : J.ι.f 0 ≫ (u v).app _ = (u v).app E ≫ (W).map (J.ι.f 0) :=
      (u v).naturality _
    rw [← Category.assoc, hn, Category.assoc, hb, Category.assoc]
  have h₁ : (u s).app E ≫ r = 𝟙 E := hs
  have h₀ : (u t).app E ≫ r = 0 := ht
  let k := σ s ≫ b - σ t ≫ b
  have h : Homotopy k (𝟙 J.cocomplex) := by
    apply InjectiveResolution.descHomotopy (𝟙 E)
    · rw [(CochainComplex.single₀ _).map_id, Category.id_comp]
      apply HomologicalComplex.from_single_hom_ext
      change J.ι.f 0 ≫ (((σ s) ≫ b).f 0 - ((σ t) ≫ b).f 0) = _
      rw [Preadditive.comp_sub, comm, comm, h₁, h₀]
      change 𝟙 E ≫ J.ι.f 0 - (0 : E ⟶ E) ≫ J.ι.f 0 = _
      erw [Category.id_comp, zero_comp, sub_zero]
    · rw [(CochainComplex.single₀ _).map_id, Category.id_comp, Category.comp_id]
  let γ := P.mapHomologicalComplex upN
  have he : γ.map (σ s) = γ.map (σ t) := by
    apply HomologicalComplex.hom_ext
    intro n
    apply limit.hom_ext
    intro x
    change lim.map ((u s).app (J.cocomplex.X n)) ≫ _ = lim.map ((u t).app (J.cocomplex.X n)) ≫ _
    erw [limit.map_π, limit.map_π]
    exact (limit.w _ (s.app x)).trans (limit.w _ (t.app x)).symm
  have hk : γ.map k = 0 := by
    dsimp only [k]
    rw [γ.map_sub, γ.map_comp, γ.map_comp, he, sub_self]
  have hh := (P.mapHomotopy h).homologyMap_eq i
  rw [show P.mapHomologicalComplex upN = γ from rfl, hk, γ.map_id,
    HomologicalComplex.homologyMap_zero, HomologicalComplex.homologyMap_id] at hh
  exact (IsZero.iff_id_eq_zero _).mpr hh.symm

end

section
open HomologicalComplex Pretriangulated

variable {V A : Type*} [Category* V] [Abelian V] [Category* A] [Abelian A]

local notation "emb" => ComplexShape.embeddingUpNat

private theorem extend_shortExact (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact) :
    (S.map ((emb).extendFunctor V)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  cases i with
  | ofNat n =>
    let e := (emb).extendFunctorCompEvalIso V (i := n) (i' := (n : ℤ)) rfl
    exact (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
      (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm)).2
        ((shortExact_iff_degreewise_shortExact S).1 h n)
  | negSucc n =>
    have hz (K : CochainComplex V ℕ) : IsZero ((K.extend emb).X (.negSucc n)) :=
      K.isZero_extend_X emb _ (fun j ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂))
      ⟨fun _ _ _ ↦ (hz S.X₁).eq_of_tgt _ _⟩ ⟨fun _ _ _ ↦ (hz S.X₃).eq_of_src _ _⟩
/-- The higher forms are killed by the underived functor and acyclic
for it. Both assertions are degreewise, including the zero terms. -/
private def KilledTerms [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (K : CochainComplex V ℕ) : Prop :=
  ∀ i, G.rightAcyclic ((K.extend emb).X i) ∧ IsZero (G.obj ((K.extend emb).X i))

private theorem killed_terms_zero [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (K : CochainComplex V ℕ) (h : KilledTerms G K) :
    IsZero (G.rightDerivedFunctorPlus.obj ((extendPlus V).obj K)) := by
  let B : CochainComplex.Plus V := ⟨K.extend emb, ⟨0, inferInstanceAs
    (CochainComplex.IsStrictlyGE (K.extend emb) 0)⟩⟩
  have := derivedUnit_of_acyclic G B (fun i ↦ (h i).1)
  have hz : IsZero (G.mapCochainComplexPlus.obj B) := by
    rw [IsZero.iff_id_eq_zero]
    apply (CochainComplex.plus A).ι.map_injective
    exact HomologicalComplex.hom_ext _ _ (fun i ↦ (h i).2.eq_of_src _ _)
  exact (DerivedCategory.Plus.Q.map_isZero hz).of_iso
    (asIso (G.rightDerivedFunctorPlusUnit.app B)).symm

/-- The projection away from a complex of acyclic terms with zero
ordinary image becomes invertible after deriving. -/
private theorem derived_projection [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact) (hz : KilledTerms G S.X₁) :
    IsIso ((extendPlus V ⋙ G.rightDerivedFunctorPlus).map S.g) := by
  let T := extendPlus V
  let j := DerivedCategory.Plus.ι (C := V)
  let δ : j.obj (T.obj S.X₃) ⟶ (j.obj (T.obj S.X₁))⟦(1 : ℤ)⟧ :=
    DerivedCategory.triangleOfSESδ (extend_shortExact S h)
  let e := (j.commShiftIso (1 : ℤ)).app (T.obj S.X₁)
  let b : T.obj S.X₃ ⟶ (T.obj S.X₁)⟦(1 : ℤ)⟧ := j.preimage (δ ≫ e.inv)
  let t := Triangle.mk (T.map S.f) (T.map S.g) b
  have ht : t ∈ distTriang (DerivedCategory.Plus V) := by
    apply (j.map_distinguished_iff t).1
    refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished
      (extend_shortExact S h)) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (j.map (j.preimage (δ ≫ e.inv)) ≫ e.hom) ≫
        (shiftFunctor _ (1 : ℤ)).map (𝟙 (j.obj (T.obj S.X₁))) = 𝟙 _ ≫ δ
      rw [CategoryTheory.Functor.map_id]
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      have he : j.map b = δ ≫ e.inv := j.map_preimage _
      exact (congrArg (· ≫ e.hom) he).trans ((Category.assoc _ _ _).trans
        ((congrArg (δ ≫ ·) e.inv_hom_id).trans (Category.comp_id _)))
  let P := G.rightDerivedFunctorPlus
  exact (Triangle.isZero₁_iff_isIso₂ _ (P.map_distinguished _ ht)).1 (killed_terms_zero G S.X₁ hz)

end

section
variable {V : Type*} [Category* V] [Abelian V]
open HomologicalComplex

private theorem projection_kernel {K : CochainComplex V ℕ} {M : V}
    (p : K ⟶ (CochainComplex.single₀ V).obj M) (hp : IsIso (p.f 0)) :
    let B := kernel p
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact ∧
      ∀ i : ℤ, let X := (B.extend ComplexShape.embeddingUpNat).X i
        (i ≤ 0 → IsZero X) ∧ (0 < i → Nonempty (X ≅ K.X i.toNat)) := by
  intro B
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have : Epi p := by
    apply epi_of_epi_f
    rintro (_ | n)
    · infer_instance
    · exact ⟨fun _ _ _ ↦ (isZero_single_obj_X upN 0 M (n+1) (Nat.succ_ne_zero n)).eq_of_src _ _⟩
  have hs : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel p)) (inferInstanceAs (Mono (kernel.ι p)))
      (inferInstanceAs (Epi p))
  refine ⟨hs, fun i ↦ ?_⟩
  cases i with
  | negSucc n =>
    exact ⟨fun _ ↦ B.isZero_extend_X ComplexShape.embeddingUpNat _ (fun a ↦ by
      simp only [ComplexShape.embeddingUpNat_f]
      omega), fun h ↦ by omega⟩
  | ofNat n =>
    let e := (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso V
      (i := n) (i' := (n : ℤ)) rfl).app B
    have hn := (shortExact_iff_degreewise_shortExact S).1 hs n
    cases n with
    | zero => exact ⟨fun _ ↦ (hn.isIso_g_iff.mp hp).of_iso e, fun h ↦ by change (0 : ℤ) < 0 at h; omega⟩
    | succ n =>
      have hi : IsIso ((kernel.ι p).f (n+1)) :=
        hn.isIso_f_iff.mpr (isZero_single_obj_X upN 0 M (n+1) (Nat.succ_ne_zero n))
      exact ⟨fun h ↦ by change ((n + 1 : ℕ) : ℤ) ≤ 0 at h; omega, fun _ ↦ ⟨e ≪≫ asIso ((kernel.ι p).f (n+1))⟩⟩

end
section
private theorem positive_kernel_killed {V W : Type*} [Category* V] [Category* W]
    [Abelian V] [Abelian W] [EnoughInjectives V] (P : V ⥤ W) [P.Additive]
    [PreservesFiniteLimits P] (K : CochainComplex V ℕ)
    (hK : ∀ k : ℕ, 0 < k → ∀ j : ℕ, IsZero ((P.rightDerived j).obj (K.X k)))
    (B : CochainComplex V ℕ)
    (h : ∀ i : ℤ, let X := (B.extend ComplexShape.embeddingUpNat).X i
      (i ≤ 0 → IsZero X) ∧ (0 < i → Nonempty (X ≅ K.X i.toNat))) :
    KilledTerms P B := by
  intro n
  let Y := (B.extend ComplexShape.embeddingUpNat).X n
  have hz (j : ℕ) : IsZero ((P.rightDerived j).obj Y) := by
    rcases le_or_gt n 0 with hn | hn
    · have hY : IsZero Y := (h n).1 hn
      have := hY.injective
      cases j with
      | zero => exact (P.map_isZero hY).of_iso (P.rightDerivedZeroIsoSelf.app Y)
      | succ j => exact P.isZero_rightDerived_obj_injective_succ j Y
    · obtain ⟨e⟩ := (h n).2 hn
      exact (hK n.toNat (by omega) j).of_iso ((P.rightDerived j).mapIso e)
  exact ⟨(Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat P Y).2 (fun j _ ↦ hz j),
    (hz 0).of_iso (P.rightDerivedZeroIsoSelf.app Y).symm⟩

end

variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
open DerivedCategory

public theorem projected (K : I ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (D : I ⥤ ModuleCat.{u} R) (e : D ≅ (diagramComplex K).X 0)
    (T : I ⥤ I) (s t : 𝟭 _ ⟶ T)
    (h : ∀ p, 0 < p → ∃ r : T ⋙ (diagramComplex K).X p ⟶ (diagramComplex K).X p,
      Functor.whiskerRight s ((diagramComplex K).X p) ≫ r = 𝟙 _ ∧
      Functor.whiskerRight t ((diagramComplex K).X p) ≫ r = 0) :
    Nonempty (derivedRow D ≅ derivedDiagram K) := by
  let L := lim (J := I) (C := ModuleCat.{u} R)
  let P := L.rightDerivedFunctorPlus
  let p := (CochainComplex.toSingle₀Equiv (diagramComplex K) D).symm e.inv
  have hp : IsIso (p.f 0) := by
    dsimp only [p]
    rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
    infer_instance
  obtain ⟨hs,hb⟩ := projection_kernel p hp
  have hk := positive_kernel_killed L (diagramComplex K) (fun k hk j => by
    obtain ⟨r,hr,ht⟩ := h k hk
    exact vanish T s t r hr ht j) _ hb
  have hi := derived_projection _ _ hs hk
  let j : (extendPlus _).obj ((CochainComplex.single₀ _).obj D) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj D :=
    DerivedCategory.Plus.ι.preimageIso (DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat D 0 (0 : ℤ) rfl))
  exact ⟨DerivedCategory.Plus.ι.mapIso (P.mapIso j.symm ≪≫ (asIso ((extendPlus _ ⋙ P).map p)).symm)⟩

public theorem derivedDiagram_quasiIso {K L : I ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    (α : K ⟶ L) (h : ∀ i, QuasiIso (α.app i)) :
    Nonempty (derivedDiagram K ≅ derivedDiagram L) := by
  let a : diagramComplex K ⟶ diagramComplex L :=
    { f := fun n => Functor.whiskerRight α (HomologicalComplex.eval _ _ n)
      comm' := fun n m _ => NatTrans.ext (funext fun i => (α.app i).comm n m) }
  have hq : QuasiIso a := (quasiIso_iff_evaluation _).mpr fun i => h i
  let e := ComplexShape.embeddingUpNat
  have : QuasiIso (extendMap a e) := (quasiIso_extendMap_iff a e).mpr hq
  let c := asIso (Q.map (extendMap a e))
  let b : diagramPlus K ≅ diagramPlus L := Plus.ι.preimageIso c
  exact ⟨((lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus ⋙ Plus.ι).mapIso b⟩

end Masullo.PartII.Chapter2.PDProjection
