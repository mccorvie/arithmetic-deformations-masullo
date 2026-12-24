module

public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
import Masullo.PartI.Chapter3.CompletedCrystals.CrystalCohomologyFunctor_Limit_Imports

/-!
# Derived inverse limits on the crystalline site

Complete, Proposition I.3.2.1.3, p. 84. The quotient tower used for
completed crystals starts with exponent one. We compute its derived
inverse limit in sheaves of Habiro modules.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.CrystallineSite
attribute [local instance] HasDerivedCategory.standard
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

local notation "Sh(" X ")" => Sheaf (topology X) ModH
local notation "Tw(" X ")" => ℕᵒᵖ ⥤ Sh(X)
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace CrystalTower
section

-- Apply the tower calculation of CompletedCrisComparison (its helpers are
-- private) to the positive tail. In particular we need acyclicity on the
-- site itself, where products of sheaves need not be exact.
-- On abelian groups the Milnor sequence compares a limit of complexes with
-- two exact products. We apply it to sections of an injective tower resolution.
section
universe u
local notation "upN" => ComplexShape.up ℕ
section

private def towerTerms : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Discrete ℕ ⥤ AddCommGrpCat.{u} where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map f := Discrete.natTrans fun n ↦ f.app (op n.as)

private instance towerTermsAdditive : towerTerms.{u}.Additive where
  map_add := rfl

private def towerProduct : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  towerTerms ⋙ lim

private instance towerProductAdditive : towerProduct.{u}.Additive where
  map_add := by
    intro F G f g
    apply limit.hom_ext
    intro n
    dsimp only [towerProduct, Functor.comp_map]
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    simp only [lim_map, limMap_π, Preadditive.comp_add, Functor.map_add, NatTrans.app_add]

private def towerLimitToProduct :
    (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})) ⟶ towerProduct.{u} where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G f := Pi.hom_ext _ _ fun n ↦ by
    change (lim.map f ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ f.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.map_π, lim_map, limMap_π]

private def towerProductDifference : towerProduct.{u} ⟶ towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private def towerExactSequence (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  ShortComplex.mk ((towerLimitToProduct.{u}.mapHomologicalComplex upN).app K)
    ((towerProductDifference.mapHomologicalComplex upN).app K) (by
      apply HomologicalComplex.hom_ext
      intro j
      exact (K.X j).lift_π_app_towerDifference (limit.cone _))

private theorem towerExactSequence_shortExact (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (h : ∀ j, Epi (K.X j).towerDifference) : (towerExactSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit (K.X j))
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (h j)

private theorem towerProduct_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((towerProduct.mapHomologicalComplex upN).map f) := by
  let T := towerTerms.{u}
  have hT : QuasiIso ((T.mapHomologicalComplex upN).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f ((evaluation _ _).obj (op n.as))
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((T.mapHomologicalComplex upN).map f) lim

private theorem towerLimit_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] (hK : ∀ j, Epi (K.X j).towerDifference)
    (hL : ∀ j, Epi (L.X j).towerDifference) :
    QuasiIso ((lim.mapHomologicalComplex upN).map f) := by
  let φ : towerExactSequence K ⟶ towerExactSequence L :=
    { τ₁ := (lim.mapHomologicalComplex upN).map f
      τ₂ := (towerProduct.mapHomologicalComplex upN).map f
      τ₃ := (towerProduct.mapHomologicalComplex upN).map f
      comm₁₂ := (towerLimitToProduct.{u}.mapHomologicalComplex upN).naturality f
      comm₂₃ := (towerProductDifference.mapHomologicalComplex upN).naturality f }
  let O := HomologicalComplex.opFunctor AddCommGrpCat.{u} upN
  have hp := towerProduct_quasiIso f
  apply (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap φ))
    ((towerExactSequence_shortExact L hL).op.map_of_exact O)
    ((towerExactSequence_shortExact K hK).op.map_of_exact O)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)

end

section

private theorem towerDifference_epi {T : ℕᵒᵖ ⥤ AddCommGrpCat.{u}}
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := Concrete.productEquiv M
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro y
  obtain ⟨x, hx⟩ := h (e y)
  refine ⟨e.symm x, e.injective ?_⟩
  funext n
  rw [Concrete.productEquiv_apply_apply, ← congrFun hx n]
  have hd := ConcreteCategory.congr_hom (T.towerDifference_π n) (e.symm x)
  change Pi.π M n (T.towerDifference (e.symm x)) =
    x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1))
  change Pi.π M n (T.towerDifference (e.symm x)) =
    Pi.π M n (e.symm x) - T.map (homOfLE (Nat.le_succ n)).op
      (Pi.π M (n+1) (e.symm x)) at hd
  have hπ (i : ℕ) : Pi.π M i (e.symm x) = x i := Concrete.productEquiv_symm_apply_π M x i
  rw [hπ n, hπ (n+1)] at hd
  exact hd

private theorem towerInjectiveTransition {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] (I : ℕᵒᵖ ⥤ A) [Injective I] (n : ℕ) :
    IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let f : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op
  let M := I.obj (op n)
  let E := fun a : ℕᵒᵖ ↦ (evaluationLeftAdjoint A a).obj M
  let i : E (op n) ⟶ E (op (n+1)) :=
    { app a := Sigma.map' (fun g : op n ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (a : ℕᵒᵖ) : Mono (i.app a) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : op n ⟶ a ↦ f ≫ g)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E (op n) ⟶ I :=
    { app a := Sigma.desc fun g ↦ I.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : op (n+1) ⟶ op (n+1) ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : op (n+1) ⟶ op n ↦ M) ⟶ M := r.app (op n)
  have h := Sigma.ι (fun _ : op n ⟶ op n ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) (op n)
  change Sigma.ι _ (𝟙 (op n)) ≫ Sigma.map' (fun g : op n ⟶ op n ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 (op n)) ≫ Sigma.desc (fun g : op n ⟶ op n ↦ I.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 (op (n+1))) ≫ Sigma.desc (fun g : op (n+1) ⟶ op (n+1) ↦
    Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (I.map_id _)

private theorem evaluationTower_preservesInjectives {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A] (n : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ A).obj n).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint A n).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : ℕᵒᵖ) : Mono (((evaluationLeftAdjoint A n).map f).app j) := by
      let J := Discrete (n ⟶ j)
      let g := (Functor.const J).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := J) (C := A)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight A n)

private def evaluationTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape (Discrete ℕ) A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    {T : ℕᵒᵖ ⥤ A} (I : InjectiveResolution T) (n : ℕᵒᵖ) :
    InjectiveResolution (T.obj n) := by
  let E := (evaluation ℕᵒᵖ A).obj n
  have := evaluationTower_preservesInjectives (A := A) n
  refine
    { cocomplex := (E.mapHomologicalComplex upN).obj I.cocomplex
      ι := ((HomologicalComplex.singleMapHomologicalComplex E upN 0).app T).inv ≫
        (E.mapHomologicalComplex upN).map I.ι
      injective := fun j ↦ E.injective_obj_of_injective (I.injective j)
      quasiIso := ?_ }
  have : QuasiIso ((E.mapHomologicalComplex upN).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology I.ι E
  infer_instance

private theorem mapResolution_quasiIsoAt_zero {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T] :
    QuasiIsoAt ((T.mapHomologicalComplex upN).map I.ι) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
      ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork T⟩
  · exact T.map_zero _ _
  · exact T.map_zero _ _
  · change T.map (I.cocomplex.d 0 0) = 0
    rw [HomologicalComplex.shape _ _ _ (by simp), T.map_zero]

end

section

private theorem mapResolution_quasiIso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    (h : ∀ j, 0 < j → IsZero (((T.mapHomologicalComplex upN).obj I.cocomplex).homology j)) :
    QuasiIso ((T.mapHomologicalComplex upN).map I.ι) := by
  constructor
  intro j
  rcases j with _ | j
  · exact mapResolution_quasiIsoAt_zero I T
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have hz := T.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 X (j+1) (Nat.succ_ne_zero _))
    have hs := ShortComplex.isZero_homology_of_isZero_X₂
      (((T.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj X)).sc (j+1)) hz
    exact isIso_of_source_target_iso_zero _ hs.isoZero (h (j+1) (Nat.succ_pos _)).isoZero

private theorem sectionsOfTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape (Discrete ℕ) A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    (G : ℕᵒᵖ ⥤ A) (I : InjectiveResolution G) (T : A ⥤ AddCommGrpCat.{u})
    [T.Additive] [PreservesFiniteLimits T] [PreservesLimitsOfShape ℕᵒᵖ T]
    (hlim : Epi (G ⋙ T).towerDifference)
    (hH : ∀ n (J : InjectiveResolution (G.obj n)) j, 0 < j →
      IsZero (((T.mapHomologicalComplex upN).obj J.cocomplex).homology j))
    (k : ℕ) (hk : 0 < k) :
    IsZero (((T.mapHomologicalComplex upN).obj ((lim.mapHomologicalComplex upN).obj
      I.cocomplex)).homology k) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ A AddCommGrpCat.{u}).obj T
  let K := (W.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj G)
  let L := (W.mapHomologicalComplex upN).obj I.cocomplex
  let f : K ⟶ L := (W.mapHomologicalComplex upN).map I.ι
  have : QuasiIso f := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    let E := (evaluation ℕᵒᵖ A).obj n
    let e := (HomologicalComplex.singleMapHomologicalComplex E upN 0).app G
    let J := evaluationTowerResolution I n
    have hq := mapResolution_quasiIso J T (hH n J)
    let U := T.mapHomologicalComplex upN
    have hq' : QuasiIso (U.map e.hom ≫ U.map J.ι) := quasiIso_comp _ _
    rw [← U.map_comp] at hq'
    have he : e.hom ≫ J.ι = (E.mapHomologicalComplex upN).map I.ι :=
      e.hom_inv_id_assoc _
    rw [he] at hq'
    exact hq'
  have hK (j : ℕ) : Epi (K.X j).towerDifference := by
    rcases j with _ | j
    · exact hlim
    · have hz := W.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 G (j+1) (Nat.succ_ne_zero _))
      exact (towerProduct.map_isZero hz).epi _
  have hL (j : ℕ) : Epi (L.X j).towerDifference := by
    have := I.injective j
    have (n : ℕ) : IsSplitEpi ((L.X j).map (homOfLE (Nat.le_succ n)).op) := by
      have := towerInjectiveTransition (I.cocomplex.X j) n
      exact inferInstanceAs (IsSplitEpi (T.map ((I.cocomplex.X j).map (homOfLE (Nat.le_succ n)).op)))
    have := (L.X j).isSplitEpi_towerDifference
      (fun n ↦ section_ ((L.X j).map (homOfLE (Nat.le_succ n)).op)) (fun _ ↦ IsSplitEpi.id _)
    infer_instance
  have hf := towerLimit_quasiIso f hK hL
  have hz := (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})).map_isZero (show IsZero (K.X k) from W.map_isZero
      (HomologicalComplex.isZero_single_obj_X upN 0 G k (Nat.ne_of_gt hk)))
  have hs : IsZero (((lim.mapHomologicalComplex upN).obj K).homology k) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hz
  let e := preservesLimitNatIso (J := ℕᵒᵖ) T
  let e' := (NatIso.mapHomologicalComplex e upN).app I.cocomplex
  exact (hs.of_iso (asIso (HomologicalComplex.homologyMap
    ((lim.mapHomologicalComplex upN).map f) k)).symm).of_iso
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso e')

end

-- Sectionwise vanishing gives vanishing of presheaf homology. Exact
-- sheafification and the counit then give vanishing of sheaf homology.
section
variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {R : Type} [CommRing R]
    {J : GrothendieckTopology C}

private theorem detect (K : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℕ) (k : ℕ)
    (h : ∀ W : Cᵒᵖ, IsZero (((((sheafToPresheaf J (ModuleCat.{0} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{0}).mapHomologicalComplex upN).obj K).homology k)) :
    IsZero (K.homology k) := by
  let F := sheafToPresheaf J (ModuleCat.{0} R)
  let G := presheafToSheaf J (ModuleCat.{0} R)
  let P := (F.mapHomologicalComplex upN).obj K
  have hp : IsZero (P.homology k) := by
    refine (CategoryTheory.Functor.isZero_iff _).mpr (fun W => ?_)
    let E := (evaluation Cᵒᵖ (ModuleCat.{0} R)).obj W ⋙ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
    have hz : IsZero (E.obj (P.homology k)) :=
      (h W).of_iso (ShortComplex.mapHomologyIso (P.sc k) E).symm
    rw [IsZero.iff_id_eq_zero]
    apply (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map_injective
    exact hz.eq_of_src _ _
  let e : F ⋙ G ≅ 𝟭 _ := asIso (sheafificationAdjunction J (ModuleCat.{0} R)).counit
  let u := NatIso.mapHomologicalComplex e upN ≪≫ Functor.mapHomologicalComplexIdIso _ upN
  have hz : IsZero (((G.mapHomologicalComplex upN).obj P).homology k) :=
    (G.map_isZero hp).of_iso (ShortComplex.mapHomologyIso (P.sc k) G)
  exact hz.of_iso ((HomologicalComplex.homologyFunctor _ upN k).mapIso (u.app K)).symm

private theorem acyclic [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R))]
    (T : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R))
    (hd : ∀ W : Cᵒᵖ, Function.Surjective
      (fun x : ∀ n : ℕ, (T.obj (op n)).obj.obj W => fun n =>
        x n - (T.map (homOfLE (Nat.le_succ n)).op).hom.app W (x (n+1))))
    (ha : ∀ W : Cᵒᵖ, ∀ n, ((sheafToPresheaf J (ModuleCat.{0} R) ⋙ (evaluation _ _).obj W) ⋙
      forget₂ _ AddCommGrpCat.{0}).rightAcyclic (T.obj n)) :
    lim.rightAcyclic T := by
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived lim T).mpr
  intro k hk
  let I := InjectiveResolution.of T
  refine (I.isoRightDerivedObj lim k).isZero_iff.mpr (detect _ k (fun W => ?_))
  let E := (sheafToPresheaf J (ModuleCat.{0} R) ⋙ (evaluation _ _).obj W) ⋙
    forget₂ _ AddCommGrpCat.{0}
  refine sectionsOfTowerResolution T I E (towerDifference_epi (T := T ⋙ E) (hd W)) ?_ k hk
  intro n P j hj
  exact (P.isoRightDerivedObj E j).isZero_iff.mp
    ((CategoryTheory.rightAcyclic_iff_isZero_rightDerived E _).mp (ha W n) j hj)
end
end

section

private theorem diff {M : ℕ → Type} [∀ n, AddCommGroup (M n)]
    (d : ∀ n, M (n+1) → M n) (hd : ∀ n, Function.Surjective (d n)) :
    Function.Surjective (fun x : ∀ n, M n => fun n => x n - d n (x (n+1))) := by
  intro b
  choose s hs using hd
  let x : ∀ n, M n := Nat.rec (motive := M) 0 (fun n a => s n (a - b n))
  refine ⟨x, funext fun n => ?_⟩
  exact (congrArg (x n - ·) (hs n (x n - b n))).trans (sub_sub_cancel _ _)

section
variable {C : Type*} [Category* C] [Abelian C]

private theorem imageSequences {A B E : C} (m : A ⟶ B) (q : B ⟶ E)
    (hz : m ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q hz)) :
    ∃ (e : A ⟶ kernel q) (hk : kernel.ι m ≫ e = 0), e ≫ kernel.ι q = m ∧
      (ShortComplex.mk (kernel.ι m) e hk).ShortExact ∧ (ShortComplex.kernelSequence q).ShortExact := by
  let e := kernel.lift q m hz
  have he : Epi e := ((ShortComplex.mk m q hz).exact_of_g_is_cokernel hc).epi_kernelLift
  have hq : Epi q := epi_of_isColimit_cofork hc
  have hk : kernel.ι m ≫ e = 0 := by
    rw [← cancel_mono (kernel.ι q), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]
  let S := ShortComplex.mk (kernel.ι m) e hk
  let φ : S ⟶ ShortComplex.kernelSequence m :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι q)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp m).trans (kernel.lift_ι q m hz).symm)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel m)))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 A))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι q))
  have hs : S.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.kernelSequence_exact m))
    (inferInstanceAs (Mono (kernel.ι m))) he
  have ht : (ShortComplex.kernelSequence q).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q)
      (inferInstanceAs (Mono (kernel.ι q))) hq
  exact ⟨e, hk, kernel.lift_ι _ _ _, hs, ht⟩

end

section
variable {A : Type*} [Category* A] [Abelian A] {O : A}
private theorem coker [EnoughInjectives A] (a : O ⟶ O)
    (E : A ⥤ AddCommGrpCat.{0}) [E.Additive] [PreservesFiniteLimits E]
    (ho : E.rightAcyclic O) (hker : E.rightAcyclic (kernel a)) :
    E.rightAcyclic (cokernel a) ∧ Epi (E.map (cokernel.π a)) := by
  obtain ⟨_, _, _, hs, ht⟩ := imageSequences a (cokernel.π a) (cokernel.condition a)
    (cokernelIsCokernel a)
  have h := (E.rightAcyclic_and_shortExact_map_of_shortExact _ hs).2.1 hker ho
  have g := (E.rightAcyclic_and_shortExact_map_of_shortExact _ ht).2.1 h.1 ho
  exact ⟨g.1, g.2.epi_g⟩

end
end

section
variable (X : SmSch)

/-- Index positive powers by all natural numbers. -/
@[expose] def successor : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (Monotone.functor (f := Nat.succ) (fun _ _ h => Nat.succ_le_succ h)).op

instance successorInitial : successor.Initial :=
  Functor.initial_of_exists_of_isCofiltered _
    (fun n => ⟨n, ⟨(homOfLE (Nat.le_succ n.unop)).op⟩⟩)
    (fun {_ c} _ _ => ⟨c, 𝟙 _, Subsingleton.elim _ _⟩)

private def evaluate (W : (CrisQ X)ᵒᵖ) :=
  (sheafToPresheaf (topology X) (ModuleCat.{0} Habiro) ⋙ (evaluation _ _).obj W) ⋙
    forget₂ (ModuleCat.{0} Habiro) AddCommGrpCat.{0}

private instance limSections (W : (CrisQ X)ᵒᵖ) :
    PreservesFiniteLimits (evaluate X W) := by
  dsimp only [evaluate]
  infer_instance

private theorem kernelSections (W : (CrisQ X)ᵒᵖ) (n : ℕ) :
    (evaluate X W).rightAcyclic (kernel (hPowMul X n (structureSheaf X))) :=
  ChartSite.kernel_mul_structureSheaf_rightAcyclic (diagram X) W.unop (H ^ n)

private theorem positiveAcyclic [EnoughInjectives (Tw(X))] :
    lim.rightAcyclic (successor ⋙ CrystallineSite.quotientTower X) := by
  let T := successor ⋙ CrystallineSite.quotientTower X
  have hc (W) (n : ℕ) := coker (hPowMul X n (structureSheaf X))
    (evaluate X W) (ChartSite.structureSheaf_rightAcyclic (diagram X) W.unop)
    (kernelSections X W n)
  refine acyclic T ?_ (fun W n => (hc W (n.unop+1)).1)
  intro W
  let E := (sheafToPresheaf (topology X) (ModuleCat.{0} Habiro) ⋙ (evaluation _ _).obj W) ⋙
    forget₂ (ModuleCat.{0} Habiro) AddCommGrpCat.{0}
  refine diff (M := fun n => (T.obj (op n)).obj.obj W)
    (fun n => (T.map (homOfLE (Nat.le_succ n)).op).hom.app W) (fun n => ?_)
  suffices ∀ {i j} (f : i ⟶ j), Function.Surjective (E.map (T.map f)) from
    this (homOfLE (Nat.le_succ n)).op
  intro i j f
  have hp : Epi (E.map (CrystallineSite.quotientProjection X (j.unop+1))) :=
    (hc W (j.unop+1)).2
  have hf : E.map (CrystallineSite.quotientProjection X (i.unop+1)) ≫ E.map (T.map f) =
      E.map (CrystallineSite.quotientProjection X (j.unop+1)) :=
    (E.map_comp _ _).symm.trans (congrArg E.map ((completionCone X).w (successor.map f)))
  exact (AddCommGrpCat.epi_iff_surjective _).mp (@epi_of_epi_fac _ _ _ _ _ _ _ _ hp hf)

end
end

section
variable (Y : SmSch)

private instance enough : EnoughInjectives (Tw(Y)) :=
  Masullo.ADIV.CoefficientReduction.enoughDiagrams

/-- The homotopy limit in the bounded below derived category of sheaves.
We derive the limit on the category of whole towers. -/
def derivedLimit : (Tw(Y)) ⥤ DerivedCategory.Plus (Sh(Y)) :=
  DerivedCategory.Plus.singleFunctor _ 0 ⋙
    (lim : (Tw(Y)) ⥤ Sh(Y)).rightDerivedFunctorPlus

theorem derivedLimit_def [EnoughInjectives (Tw(Y))] :
    derivedLimit Y = DerivedCategory.Plus.singleFunctor _ 0 ⋙
      (lim : (Tw(Y)) ⥤ Sh(Y)).rightDerivedFunctorPlus := by rfl

/-- The derived limit of the positive quotient tower identifies with the
completed structure sheaf placed in degree zero. -/
def derivedLimitUnit :
    (derivedLimit Y).obj (successor ⋙ CrystallineSite.quotientTower Y) ≅
      DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero (completedSheaf Y)) :=
  Stacks.Cohomology.AffineComparison.rightDerivedFunctorPlusObjSingleIso lim _
      (positiveAcyclic Y) ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso
      (Functor.Initial.limitIso successor (CrystallineSite.quotientTower Y))

end
end CrystalTower

end Masullo.Complete.Crystals
