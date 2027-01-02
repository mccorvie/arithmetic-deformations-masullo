module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparated_Reduction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul

/-!
# Koszul complexes of presheaves modulo an element, on values

Paper: BMS Lemma 7.3 and Lemma 9.13, pp. 76–77, used for Complete Theorem I.3.5.3.1, pp. 102–103. We
apply the criteria of `PrismaticAOmega_KoszulSeparated_Reduction` to the value at an object of the Koszul
complex of commuting endomorphisms of a presheaf of modules.

* `koszulPresheafMap`, `koszulCochainsMap`: the map of Koszul complexes of an equivariant map. It is a map
  of complexes of presheaves, hence commutes with restriction.
* `koszulValue_separated`: no element of the cohomology modulo `f` is killed by all squares `(s k)²`.
* `koszulValue_detect`: joint injectivity on the cohomology modulo `f` for a family of equivariant maps.
-/

public section
noncomputable section

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {K L : HomologicalComplex C c} (φ : K ⟶ L) (e : c.Embedding c')

private theorem mapExtendXIso_natural (o : Option ι) :
    F.map (extend.mapX φ o) ≫ (mapExtendXIso F L o).hom =
      (mapExtendXIso F K o).hom ≫ extend.mapX ((F.mapHomologicalComplex c).map φ) o := by
  cases o with
  | none => exact (F.map_isZero (Limits.isZero_zero C)).eq_of_src _ _
  | some i =>
    rw [mapExtendXIso_hom_some, mapExtendXIso_hom_some]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison `mapExtendIso` is natural in the complex. -/
theorem mapExtendIso_natural :
    (F.mapHomologicalComplex c').map (extendMap φ e) ≫ (mapExtendIso F L e).hom =
      (mapExtendIso F K e).hom ≫ extendMap ((F.mapHomologicalComplex c).map φ) e :=
  hom_ext _ _ fun i' => by
    rw [comp_f, comp_f, mapExtendIso_hom_f, mapExtendIso_hom_f]
    exact mapExtendXIso_natural F φ (e.r i')

end HomologicalComplex

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory AOmega LocalizedTower
open Masullo.ADI.Scholze AOmega.ModMuBypass AOmega.FormalLeg

attribute [local instance] HasDerivedCategory.standard

local notation "emb" => ComplexShape.embeddingUpNat

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] {n : ℕ}
  {P P' : Bᵒᵖ ⥤ ModuleCat.{1} A} (δ : Fin n → (P ⟶ P)) (δ' : Fin n → (P' ⟶ P'))

section Map

/-- An equivariant map of presheaves of modules induces a map of Koszul complexes. -/
@[expose] def koszulPresheafMap (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i)
    (h' : ∀ i j, δ' i ≫ δ' j = δ' j ≫ δ' i) (u : P ⟶ P') (hu : ∀ i, δ i ≫ u = u ≫ δ' i) :
    koszulPresheaf P δ h ⟶ koszulPresheaf P' δ' h' :=
  CochainComplex.ofHom
    (fun i =>
      { app := fun V => ModuleCat.ofHom (LinearMap.pi fun I : Fin i ↪o Fin n =>
          (u.app V).hom.comp (LinearMap.proj I))
        naturality := fun V W f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun I =>
          ConcreteCategory.congr_hom (u.naturality f) (x I)) })
    (fun i => by
      simp only [koszulPresheaf, CochainComplex.of_d]
      refine NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun x =>
        funext fun I => ?_))
      exact (koszulDifferential_map (fun j => ((δ j).app V).hom) (fun j => ((δ' j).app V).hom)
        (u.app V).hom (fun j y => ConcreteCategory.congr_hom
          (congrArg (fun r => r.app V) (hu j)) y) i x I))

/-- The map of Koszul complexes in integral degrees. -/
@[expose] def koszulCochainsMap (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i)
    (h' : ∀ i j, δ' i ≫ δ' j = δ' j ≫ δ' i) (u : P ⟶ P') (hu : ∀ i, δ i ≫ u = u ≫ δ' i) :
    koszulCochains P δ h ⟶ koszulCochains P' δ' h' :=
  HomologicalComplex.extendMap (koszulPresheafMap δ δ' h h' u hu) emb

end Map

section Value

variable (f : A) (b : B)

/-- The complex of values at `b`. -/
private def valueNat (K : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ) :
    CochainComplex (ModuleCat.{1} A) ℕ :=
  (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapHomologicalComplex _).obj K

private def valueNatMap {K L : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ} (φ : K ⟶ L) :
    valueNat b K ⟶ valueNat b L :=
  (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapHomologicalComplex _).map φ

private theorem extendValueIso_natural {K L : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ}
    (φ : K ⟶ L) : (valueAt b).map (Q.map (HomologicalComplex.extendMap φ emb)) ≫
        (extendValueIso b L).hom =
      (extendValueIso b K).hom ≫ Q.map (HomologicalComplex.extendMap (valueNatMap b φ) emb) := by
  let E := (evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)
  have h₁ := E.mapDerivedCategoryFactors.hom.naturality (HomologicalComplex.extendMap φ emb)
  have h₂ := congrArg (fun r => Q.map r) (HomologicalComplex.mapExtendIso_natural E φ emb)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (Q.map_comp _ _).symm.trans (h₂.trans (Q.map_comp _ _))

private def modValueIso (K : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ) (i : ℤ) :
    (modHomology f i).obj ((valueAt b).obj (Q.obj (K.extend emb))) ≅
      (koszulModObj f ((valueNat b K).extend emb)).homology i :=
  (modHomology f i).mapIso (extendValueIso b K) ≪≫ (modHomologyFactors f i).app _

private theorem modValueIso_natural {K L : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ} (φ : K ⟶ L)
    (i : ℤ) : (modHomology f i).map ((valueAt b).map
        (Q.map (HomologicalComplex.extendMap φ emb))) ≫ (modValueIso f b L i).hom =
      (modValueIso f b K i).hom ≫ HomologicalComplex.homologyMap ((koszulModComplex f).map
        (HomologicalComplex.extendMap (valueNatMap b φ) emb)) i := by
  have h₁ := congrArg (fun r => (modHomology f i).map r) (extendValueIso_natural b φ)
  have h₂ := (modHomologyFactors f i).hom.naturality
    (HomologicalComplex.extendMap (valueNatMap b φ) emb)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (((modHomology f i).map_comp _ _).symm.trans
    (h₁.trans ((modHomology f i).map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

private theorem valueNat_d (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (m : ℕ) :
    (valueNat b (koszulPresheaf P δ h)).d m (m + 1) =
      ModuleCat.ofHom (koszulDifferential (fun j => ((δ j).app (op b)).hom) m) :=
  congrArg (fun r : (koszulPresheaf P δ h).X m ⟶ (koszulPresheaf P δ h).X (m + 1) => r.app (op b))
    (CochainComplex.of_d _ _ m)

/-- A Koszul cochain with values at `b` is a boundary modulo `f`. -/
@[expose] def KoszulBoundary (δ : Fin n → (P ⟶ P)) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin n) → P.obj (op b)) : Prop :=
  ∃ (v : (Fin m ↪o Fin n) → P.obj (op b)) (y : (Fin (m + 1) ↪o Fin n) → P.obj (op b)),
    x = koszulDifferential (fun j => ((δ j).app (op b)).hom) m v + f • y

private theorem boundary_value (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin n) → P.obj (op b)) :
    BoundaryMod f ((valueNat b (koszulPresheaf P δ h)).d m (m + 1)) x ↔
      KoszulBoundary f b δ m x := by
  rw [valueNat_d]; exact Iff.rfl

private theorem value_regular (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i)
    (hr : IsSMulRegular (P.obj (op b)) f) (i : ℕ) :
    IsSMulRegular ((valueNat b (koszulPresheaf P δ h)).X i) f :=
  fun _ _ e => funext fun I : Fin i ↪o Fin n => hr (congrFun e I)

/-- Paper: BMS Lemma 9.13, p. 77. The property `Separated` of the cohomology modulo `f` of the value at
`b` of a Koszul complex of presheaves, from the corresponding properties of cochains. -/
theorem koszulValue_separated (s : ℕ → A) (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i)
    (hr : IsSMulRegular (P.obj (op b)) f)
    (hf : ∀ x : P.obj (op b), (∀ k, ∃ y, f • y = (s k) ^ 2 • x) → ∃ y, f • y = x)
    (hb : ∀ m (x : (Fin (m + 1) ↪o Fin n) → P.obj (op b)),
      (∀ k, KoszulBoundary f b δ m ((s k) ^ 2 • x)) → KoszulBoundary f b δ m x) (i : ℤ) :
    Coefficient.Separated s
      ((modHomology f i).obj ((valueAt b).obj (Q.obj (koszulCochains P δ h)))) := by
  have key := reduction_separated f (valueNat b (koszulPresheaf P δ h)) s
    (value_regular δ f b h hr) (fun m x hx => by
      choose y hy using hx
      choose z hz using fun I : Fin m ↪o Fin n => hf
        ((show (Fin m ↪o Fin n) → P.obj (op b) from x) I) fun k => ⟨_, congrFun (hy k) I⟩
      exact ⟨z, funext hz⟩)
    (fun m x hx => (boundary_value δ f b h m x).mpr
      (hb m x fun k => (boundary_value δ f b h m _).mp (hx k))) i
  let e : (modHomology f i).obj ((valueAt b).obj (Q.obj (koszulCochains P δ h))) ≅ _ :=
    modValueIso f b (koszulPresheaf P δ h) i
  intro x hx
  refine (map_eq_zero_iff e.toLinearEquiv e.toLinearEquiv.injective).mp ?_
  exact key _ fun k => by rw [← map_smul, hx, map_zero]

/-- Paper: BMS Lemma 9.13, pp. 76–77. Joint injectivity on the cohomology modulo `f` of the values at `b`
for a family of equivariant maps of presheaves. All degrees are included, also degree zero. -/
theorem koszulValue_detect {ι : Type} (Y : ι → Bᵒᵖ ⥤ ModuleCat.{1} A)
    (ε : ∀ z, Fin n → (Y z ⟶ Y z)) (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i)
    (h' : ∀ z i j, ε z i ≫ ε z j = ε z j ≫ ε z i) (u : ∀ z, P ⟶ Y z)
    (hu : ∀ z i, δ i ≫ u z = u z ≫ ε z i) (hr : IsSMulRegular (P.obj (op b)) f)
    (hf : ∀ x : P.obj (op b), (∀ z, ∃ y, f • y = ((u z).app (op b)).hom x) → ∃ y, f • y = x)
    (hb : ∀ m (x : (Fin (m + 1) ↪o Fin n) → P.obj (op b)),
      (∀ z, KoszulBoundary f b (ε z) m (fun I => ((u z).app (op b)).hom (x I))) →
        KoszulBoundary f b δ m x) (i : ℤ)
    (x : (modHomology f i).obj ((valueAt b).obj (Q.obj (koszulCochains P δ h))))
    (hx : ∀ z, (modHomology f i).map ((valueAt b).map
      (Q.map (koszulCochainsMap δ (ε z) h (h' z) (u z) (hu z)))) x = 0) : x = 0 := by
  let K := koszulPresheaf P δ h
  let φ := fun z => koszulPresheafMap δ (ε z) h (h' z) (u z) (hu z)
  have key := reduction_injective f (valueNat b K)
    (fun z => valueNat b (koszulPresheaf (Y z) (ε z) (h' z))) (fun z => valueNatMap b (φ z))
    (value_regular δ f b h hr) (fun m x hx => by
      choose y hy using hx
      choose z hz using fun I : Fin m ↪o Fin n => hf
        ((show (Fin m ↪o Fin n) → P.obj (op b) from x) I) fun z =>
          ⟨(show (Fin m ↪o Fin n) → (Y z).obj (op b) from y z) I, congrFun (hy z) I⟩
      exact ⟨z, funext hz⟩)
    (fun m x hx => (boundary_value δ f b h m x).mpr
      (hb m x fun z => (boundary_value (ε z) f b (h' z) m _).mp (hx z))) i
  let e : (modHomology f i).obj ((valueAt b).obj (Q.obj (koszulCochains P δ h))) ≅ _ :=
    modValueIso f b K i
  refine (map_eq_zero_iff e.toLinearEquiv e.toLinearEquiv.injective).mp ?_
  refine key _ fun z => ?_
  have hn := ConcreteCategory.congr_hom (modValueIso_natural f b (φ z) i) x
  exact hn.symm.trans ((congrArg (modValueIso f b _ i).hom (hx z)).trans (map_zero _))

end Value

end Masullo.Foundations.PrismaticSite.LocalizedWeights
