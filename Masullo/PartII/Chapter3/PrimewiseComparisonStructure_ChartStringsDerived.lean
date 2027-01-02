module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsLimit
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionVertices

import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsDerived_Imports

/-!
# The derived limit as cochains on strings

Complete, Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.2, p. 202 (setup). For a diagram `G` of
modules, `R lim G` is the complex of cochains on strings (`stringArrow`, `stringArrow_isIso`). The
comparison commutes with restriction along a functor of index categories (`stringArrow_pull`), and
the projection to `G i` is the value at the constant string at `i` (`stringArrow_point`).
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.PartII.Chapter2
open AlgebraicTopology HomologicalComplex
open DerivedCategory.Plus (Q)
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Maps of derived functors -/

section Derived

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [EnoughInjectives C] [EnoughInjectives C']

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F

section Change
variable (F : C ⥤ D) (F' : C' ⥤ D) (R : C ⥤ C') [F.Additive] [F'.Additive] [R.Additive]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R] (s : F ⟶ R ⋙ F')

private theorem csr_inverts : (CochainComplex.Plus.quasiIso C).IsInvertedBy
    (R.mapCochainComplexPlus ⋙ Q ⋙ R(F')) := by
  intro K K' i hi
  have : IsIso (Q.map (R.mapCochainComplexPlus.map i)) := exact_inverts R i hi
  exact Functor.map_isIso R(F') _

/-- The map `RF(K) ⟶ RF'(R K)` for an exact functor `R` and a map `F ⟶ R ⋙ F'`. -/
def derivedChange : Q ⋙ R(F) ⟶ R.mapCochainComplexPlus ⋙ Q ⋙ R(F') :=
  derivedDesc F _ (csr_inverts F' R)
    (Functor.whiskerRight s.mapCochainComplexPlus Q ≫
      Functor.whiskerLeft R.mapCochainComplexPlus η(F'))

/-- Characterizing lemma for `derivedChange`: its value on ordinary sections. -/
theorem derivedChange_fac (K : CochainComplex.Plus C) :
    η(F).app K ≫ (derivedChange F F' R s).app K =
      Q.map (s.mapCochainComplexPlus.app K) ≫ η(F').app (R.mapCochainComplexPlus.obj K) :=
  NatTrans.congr_app (derivedDesc_fac F _ (csr_inverts F' R) _) K

end Change

section Value
variable (F : C ⥤ D) (E : C ⥤ D) [F.Additive] [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (s : F ⟶ E)

/-- The map `RF(K) ⟶ E(K)` for an exact functor `E` and a map `F ⟶ E`. -/
def derivedValue : Q ⋙ R(F) ⟶ E.mapCochainComplexPlus ⋙ Q :=
  derivedDesc F _ (exact_inverts E) (Functor.whiskerRight s.mapCochainComplexPlus Q)

/-- Characterizing lemma for `derivedValue`: its value on ordinary sections. -/
theorem derivedValue_fac (K : CochainComplex.Plus C) :
    η(F).app K ≫ (derivedValue F E s).app K = Q.map (s.mapCochainComplexPlus.app K) :=
  NatTrans.congr_app (derivedDesc_fac F _ (exact_inverts E) _) K

end Value
end Derived

/-! ### Components of extended complexes -/

section Degrees

local notation "emb" => ComplexShape.embeddingUpNat
variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]

/-- The component of an exact functor applied to the bounded below cobar complex, followed by an
extended map. -/
private theorem csr_extend_f (F : C ⥤ E) [F.Additive] (K : CochainComplex C ℕ) {M : CochainComplex E ℕ}
    (t : (F.mapHomologicalComplex _).obj K ⟶ M) (n : ℕ) (j : ℤ) (h : (emb).f n = j) :
    ((mapHomologicalComplexExtendIso F K emb).inv ≫ extendMap t emb).f j =
      F.map (K.extendXIso emb h).hom ≫ t.f n ≫ (M.extendXIso emb h).inv := by
  have e : (mapHomologicalComplexExtendIso F K emb).inv.f j =
      F.map (K.extendXIso emb h).hom ≫
        (((F.mapHomologicalComplex _).obj K).extendXIso emb h).inv := by
    have t := mapHomologicalComplexExtendIso_hom_f F K emb h
    have z := congrArg (fun f => f.f j) (mapHomologicalComplexExtendIso F K emb).inv_hom_id
    refine (cancel_mono ((mapHomologicalComplexExtendIso F K emb).hom.f j)).mp (z.trans ?_)
    rw [t]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [comp_f, e, extendMap_f t emb h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem csr_from_f {X : C} {K : CochainComplex C ℕ}
    (t : (single C (.up ℕ) 0).obj X ⟶ K) :
    ((extendSingleIso emb X 0 0 rfl).inv ≫ extendMap t emb).f 0 =
      (singleObjXSelf (.up ℤ) 0 X).hom ≫ (singleObjXSelf (.up ℕ) 0 X).inv ≫ t.f 0 ≫
        (K.extendXIso emb (i := 0) (i' := 0) rfl).inv := by
  rw [comp_f, extendSingleIso_inv_f, extendMap_f t emb (i := 0) (i' := 0) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem csr_to_f {X : C} {K : CochainComplex C ℕ}
    (t : K ⟶ (single C (.up ℕ) 0).obj X) :
    (extendMap t emb ≫ (extendSingleIso emb X 0 0 rfl).hom).f 0 ≫
        (singleObjXSelf (.up ℤ) 0 X).hom =
      (K.extendXIso emb (i := 0) (i' := 0) rfl).hom ≫ t.f 0 ≫
        (singleObjXSelf (.up ℕ) 0 X).hom := by
  rw [comp_f, extendSingleIso_hom_f, extendMap_f t emb (i := 0) (i' := 0) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem csr_point_f {X : C} {K : CochainComplex C ℕ} (f : K.X 0 ⟶ X) :
    (extendMap ((CochainComplex.toSingle₀Equiv K X).symm f) emb ≫
      (extendSingleIso emb X 0 0 rfl).hom).f 0 ≫ (singleObjXSelf (.up ℤ) 0 X).hom =
        (K.extendXIso emb (i := 0) (i' := 0) rfl).hom ≫ f := by
  refine (csr_to_f _).trans (congrArg (_ ≫ ·) ?_)
  rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
  exact Category.comp_id f

private theorem csr_functor_point_f (F : C ⥤ E) [F.Additive] (K : CochainComplex C ℕ) {X : E}
    (f : ((F.mapHomologicalComplex _).obj K).X 0 ⟶ X) :
    (((mapHomologicalComplexExtendIso F K emb).inv ≫
      extendMap ((CochainComplex.toSingle₀Equiv _ X).symm f) emb) ≫
        (extendSingleIso emb X 0 0 rfl).hom).f 0 ≫ (singleObjXSelf (.up ℤ) 0 X).hom =
      F.map (K.extendXIso emb (i := 0) (i' := 0) rfl).hom ≫ f := by
  have h := csr_extend_f F K ((CochainComplex.toSingle₀Equiv _ X).symm f) 0 0 rfl
  rw [comp_f, h, extendSingleIso_hom_f, CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (_ ≫ ·) (Category.comp_id f)

end Degrees

/-! ### Pasting -/

section Paste
variable {C : Type*} [Category* C]

private theorem csr_paste {X X₁ K Y Y₁ Y₂ Z K' S S' : C} (x : X ⟶ X₁) (h : K ⟶ X₁)
    (hh : IsIso h) (m : K ⟶ S) (e₁ : X ⟶ Y) (z : Y ⟶ Y₁) (x' : Y₁ ⟶ Y₂) (h' : K' ⟶ Y₂)
    (hh' : IsIso h') (m' : K' ⟶ S') (q : S ⟶ S') (e₂ : X₁ ⟶ Z) (w : Y ⟶ Z) (p : Z ⟶ Y₂)
    (c : K ⟶ K') (n : x ≫ e₂ = e₁ ≫ w) (A : w ≫ p = z ≫ x') (f : h ≫ e₂ ≫ p = c ≫ h')
    (B : c ≫ m' = m ≫ q) :
    (e₁ ≫ z) ≫ x' ≫ inv h' ≫ m' = (x ≫ inv h ≫ m) ≫ q := by
  have f' : e₂ ≫ p = inv h ≫ c ≫ h' := by rw [← f, IsIso.inv_hom_id_assoc]
  rw [Category.assoc, ← reassoc_of% A, ← reassoc_of% n, reassoc_of% f', IsIso.hom_inv_id_assoc, B]
  simp only [Category.assoc]

private theorem csr_vertex {X X₁ K S V V₁ T : C} (x : X ⟶ X₁) (h : K ⟶ X₁) (hh : IsIso h)
    (m : K ⟶ S) (v : S ⟶ T) (d : X ⟶ V) (z : V ⟶ T) (d₁ : X₁ ⟶ V₁) (w : V ⟶ V₁) (r : V₁ ⟶ T)
    (c : K ⟶ V₁) (n : x ≫ d₁ = d ≫ w) (A : w ≫ r = z) (f : h ≫ d₁ = c) (B : c ≫ r = m ≫ v) :
    (x ≫ inv h ≫ m) ≫ v = d ≫ z := by
  rw [← A, ← reassoc_of% n, Category.assoc, Category.assoc, ← B, ← f, Category.assoc,
    IsIso.inv_hom_id_assoc]

private theorem csr_legs {S S' X Y Y' K K' : C} (s : S ⟶ X) (l : X ⟶ Y) (p : Y ⟶ Y') (q : S ⟶ S')
    (s' : S' ⟶ Y') (π₁ : X ⟶ K) (π₂ : Y ⟶ K) (π₃ : Y' ⟶ K') (m : K ⟶ K') (g : S ⟶ K)
    (g' : S' ⟶ K') (h₁ : s ≫ π₁ = g) (h₂ : s' ≫ π₃ = g') (h₃ : l ≫ π₂ = π₁)
    (h₄ : p ≫ π₃ = π₂ ≫ m) (h₅ : g ≫ m = q ≫ g') : (s ≫ l ≫ p) ≫ π₃ = (q ≫ s') ≫ π₃ := by
  rw [Category.assoc, Category.assoc, h₄, reassoc_of% h₃, reassoc_of% h₁, h₅, Category.assoc, h₂]

private theorem csr_conj {S S' X Y : C} (s : S ⟶ X) (t : X ⟶ S) (f : X ⟶ Y) (s' : S' ⟶ Y)
    (t' : Y ⟶ S') (q : S ⟶ S') (h₁ : t ≫ s = 𝟙 _) (h₂ : s' ≫ t' = 𝟙 _)
    (h : s ≫ f = q ≫ s') : f ≫ t' = t ≫ q := by
  rw [← Category.comp_id q, ← h₂, ← reassoc_of% h, reassoc_of% h₁]

private theorem csr_point_paste {E : Type*} [Category* E] (V : C ⥤ E) {X₀ X₁ X₂ X₃ : C} {Y : E}
    (s : X₀ ⟶ X₁) (c : X₁ ⟶ X₂) (x : X₃ ≅ X₂) (p : V.obj X₂ ⟶ Y) (a : V.obj X₁ ⟶ Y)
    (h : V.map c ≫ p = a) : V.map (s ≫ c ≫ x.inv) ≫ V.map x.hom ≫ p = V.map s ≫ a := by
  rw [← h, ← V.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, V.map_comp]

private theorem csr_vertex_leg {S X K T : C} (s : S ⟶ X) (t : X ⟶ S) (π : X ⟶ K) (f : K ⟶ T)
    (g : S ⟶ K) (c : S ⟶ T) (h₁ : t ≫ s = 𝟙 _) (h₂ : s ≫ π = g) (h₃ : g ≫ f = c) :
    π ≫ f = t ≫ c := by
  rw [← h₃, ← h₂, Category.assoc, reassoc_of% h₁]

private theorem csr_limit_paste {X X₁ V V₁ S S₁ T : C} (x : X ⟶ X₁) (π₁ : X₁ ⟶ V₁) (π : X ⟶ V)
    (x' : V ⟶ V₁) (f : V₁ ⟶ T) (t : X₁ ⟶ S) (y : S₁ ≅ S) (c : S ⟶ T)
    (n : x ≫ π₁ = π ≫ x') (h : π₁ ≫ f = t ≫ c) :
    π ≫ x' ≫ f = (x ≫ t ≫ y.inv) ≫ y.hom ≫ c := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← h, reassoc_of% n]

end Paste

/-! ### The resolution as a bounded below complex -/

section Resolution

variable {A : Type u} [CommRing A] {L : Type (u + 1)} [Category.{u} L]
  (G : L ⥤ ModuleCat.{u + 1} A)

local notation "emb" => ComplexShape.embeddingUpNat
local notation "η" => Functor.rightDerivedFunctorPlusUnit (lim : (L ⥤ ModuleCat A) ⥤ ModuleCat A)
local notation "[" X "]₀" => Foundations.ChartSite.inDegreeZero X

/-- The cobar resolution as a bounded below complex. -/
@[expose] def cobarPlus : CochainComplex.Plus (L ⥤ ModuleCat.{u + 1} A) :=
  ⟨(cobar G).extend emb, 0, inferInstance⟩

/-- The augmentation of the bounded below cobar resolution. -/
@[expose] def cobarAug : [G]₀ ⟶ cobarPlus G :=
  ObjectProperty.homMk ((extendSingleIso emb G 0 0 rfl).inv ≫ extendMap (cobarι G) emb)

/-- The augmentation is a quasi-isomorphism. -/
theorem cobarAug_quasiIso : QuasiIso (cobarAug G).hom := by
  have : QuasiIso (extendMap (cobarι G) emb) :=
    (quasiIso_extendMap_iff (cobarι G) emb).mpr inferInstance
  exact (inferInstance : QuasiIso ((extendSingleIso emb G 0 0 rfl).inv ≫ extendMap (cobarι G) emb))

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem csr_acyclic (n : ℤ) :
    (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A).rightAcyclic
      ((cobarPlus G).obj.X n) := by
  by_cases h : ∃ m : ℕ, (emb).f m = n
  · obtain ⟨m, hm⟩ := h
    exact (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A).rightAcyclic.prop_of_iso
      ((cobar G).extendXIso emb hm).symm (coRep_acyclic _ _)
  · have hz : IsZero ((cobarPlus G).obj.X n) :=
      (cobar G).isZero_extend_X emb n fun i hi => h ⟨i, hi⟩
    have : Injective ((cobarPlus G).obj.X n) := ⟨fun _ _ _ => ⟨0, hz.eq_of_tgt _ _⟩⟩
    exact Functor.rightAcyclic_of_injective _ _

/-- The cobar resolution computes the derived limit. -/
theorem cobar_unit_isIso : IsIso ((η).app (cobarPlus G)) := by
  let i := toInjectiveModel (cobarPlus G)
  have hi : QuasiIso i.hom := (exists_injectiveModel _).choose_spec.choose_spec
  refine unit_isIso_of_resolution _ i hi (isIso_unit_injectiveModel _ _) ?_
  exact Functor.quasiIso_mapHomologicalComplex_of_rightAcyclic _ i.hom (cobarPlus G).property
    (injectiveModel _).property (csr_acyclic G) fun n =>
      have := injectiveModel_injective (cobarPlus G) n
      Functor.rightAcyclic_of_injective _ _

end

/-- The complex of cochains on strings as a bounded below complex. -/
@[expose] def stringPlus : CochainComplex.Plus (ModuleCat.{u + 1} A) :=
  ⟨(stringComplex G).extend emb, 0, inferInstance⟩

/-- The limit of the bounded below cobar resolution is the complex of cochains on strings. -/
@[expose] def limitPlus :
    (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ _).mapCochainComplexPlus.obj (cobarPlus G) ≅ stringPlus G :=
  ObjectProperty.isoMk _ ((mapHomologicalComplexExtendIso lim (cobar G) emb).symm ≪≫
    ((emb).extendFunctor _).mapIso (stringLimit G).symm)

/-- The component of `limitPlus` in a degree `n ≥ 0`. -/
theorem limitPlus_f (n : ℕ) (j : ℤ) (h : (emb).f n = j) : (limitPlus G).hom.hom.f j =
    lim.map ((cobar G).extendXIso emb h).hom ≫ (stringLimit G).inv.f n ≫
      ((stringComplex G).extendXIso emb h).inv :=
  csr_extend_f lim (cobar G) (stringLimit G).inv n j h

/-- The augmentation is an isomorphism in the derived category. -/
theorem cobarAug_isIso : IsIso (Q.map (cobarAug G)) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (cobarAug_quasiIso G)

/-- The map from the derived limit of a diagram to cochains on strings. -/
@[expose] def stringArrow :
    (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ _).rightDerivedFunctorPlus.obj (Q.obj [G]₀) ⟶
      Q.obj (stringPlus G) :=
  lim.rightDerivedFunctorPlus.map (Q.map (cobarAug G)) ≫
    @inv _ _ _ _ _ (cobar_unit_isIso G) ≫ Q.map (limitPlus G).hom

/-- The derived limit of a diagram is computed by cochains on strings. -/
theorem stringArrow_isIso : IsIso (stringArrow G) := by
  have := cobarAug_isIso G
  have := cobar_unit_isIso G
  unfold stringArrow
  infer_instance

end Resolution

/-! ### Restriction along a functor -/

section Pull

variable {A : Type u} [CommRing A] {L L' : Type (u + 1)} [Category.{u} L] [Category.{u} L']
  {G : L ⥤ ModuleCat.{u + 1} A} {G' : L' ⥤ ModuleCat.{u + 1} A} (v : L' ⥤ L) (a : v ⋙ G ⟶ G')

local notation "emb" => ComplexShape.embeddingUpNat
local notation "[" X "]₀" => Foundations.ChartSite.inDegreeZero X

variable (A) in
/-- Restriction of diagrams along `v`. -/
@[expose] def pullDiagrams : (L ⥤ ModuleCat.{u + 1} A) ⥤ L' ⥤ ModuleCat.{u + 1} A :=
  (Functor.whiskeringLeft _ _ _).obj v

/-- Restriction of diagrams is additive. -/
instance pullDiagrams_additive : (pullDiagrams A v).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ (ModuleCat.{u + 1} A)).obj v).Additive

/-- Restriction of diagrams preserves finite limits. -/
instance pullDiagrams_limits : PreservesFiniteLimits (pullDiagrams A v) :=
  inferInstanceAs (PreservesFiniteLimits ((Functor.whiskeringLeft _ _ (ModuleCat.{u + 1} A)).obj v))

/-- Restriction of diagrams preserves finite colimits. -/
instance pullDiagrams_colimits : PreservesFiniteColimits (pullDiagrams A v) :=
  inferInstanceAs
    (PreservesFiniteColimits ((Functor.whiskeringLeft _ _ (ModuleCat.{u + 1} A)).obj v))

/-- Restriction of cobar cochains along `v`. -/
@[expose] def cobarPullSimplicial : cbCosimp G ⋙ pullDiagrams A v ⟶ cbCosimp G' where
  app n :=
    { app := fun k => ModuleCat.ofHom (X := (cbObj G n.len).obj (v.obj k))
          (Y := (cbObj G' n.len).obj k)
        { toFun := fun x σ g => (a.app _).hom (x (σ ⋙ v) (v.map g))
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun k k' h => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun g => ?_)
        exact congrArg (fun t => (a.app _).hom (x (σ ⋙ v) t)) (v.map_comp h g).symm }
  naturality i j θ := by
    refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun σ => funext fun g => ?_))
    refine (ConcreteCategory.congr_hom (a.naturality
      (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last i.len)))))) _).trans ?_
    refine congrArg (fun t => (G'.map (σ.map (homOfLE (Fin.le_last
      (θ.toOrderHom (Fin.last i.len)))))).hom ((a.app _).hom
        (x ((θ.toOrderHom.toFunctor ⋙ σ) ⋙ v) t))) ?_
    exact (v.map_comp g _).symm

private theorem csr_alt {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : CosimplicialObject E} {Y : CosimplicialObject C} (φ : Y ⋙ F ⟶ X) (n : ℕ) :
    φ.app ⦋n⦌ ≫ (AlternatingCofaceMapComplex.obj X).d n (n+1) =
      F.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) ≫ φ.app ⦋n+1⦌ := by
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (φ.naturality (SimplexCategory.δ i)).symm

/-- Restriction of the cobar complex along `v`. -/
@[expose] def cobarPull :
    ((pullDiagrams A v).mapHomologicalComplex (.up ℕ)).obj (cobar G) ⟶ cobar G' where
  f n := (cobarPullSimplicial v a).app ⦋n⦌
  comm' := by
    rintro n _ rfl
    exact csr_alt (pullDiagrams A v) (cobarPullSimplicial v a) n

/-- Restriction of the bounded below cobar complex along `v`. -/
@[expose] def cobarPullPlus :
    (pullDiagrams A v).mapCochainComplexPlus.obj (cobarPlus G) ⟶ cobarPlus G' :=
  ObjectProperty.homMk ((mapHomologicalComplexExtendIso (pullDiagrams A v) (cobar G) emb).inv ≫
    extendMap (cobarPull v a) emb)

/-- Restriction of cochains on strings, for bounded below complexes. -/
@[expose] def stringPullPlus : stringPlus G ⟶ stringPlus G' :=
  ObjectProperty.homMk (extendMap ((alternatingCofaceMapComplex _).map (stringPull v a)) emb)

private theorem csr_aug_f (G : L ⥤ ModuleCat.{u + 1} A) : (cobarAug G).hom.f 0 =
    (singleObjXSelf (.up ℤ) 0 G).hom ≫ cbAug G ≫
      ((cobar G).extendXIso emb (i := 0) (i' := 0) rfl).inv := by
  refine (csr_from_f (cobarι G)).trans (congrArg (_ ≫ ·) ?_)
  have h : (cobarι G).f 0 = cbAug G := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  rw [h]
  exact Category.id_comp _

private theorem csr_aug_square {C E : Type*} [Category* C] [Category* E] (V : C ⥤ E)
    {X₀ X₁ X₂ X₃ : C} {Y₁ Y₂ Y₃ Y₀ : E} (s : X₀ ⟶ X₁) (c : X₁ ⟶ X₂) (x : X₃ ≅ X₂)
    (p : V.obj X₂ ⟶ Y₂) (y : Y₂ ⟶ Y₃) (z : V.obj X₀ ⟶ Y₀) (s' : Y₀ ⟶ Y₁) (a : V.obj X₁ ⟶ Y₁)
    (c' : Y₁ ⟶ Y₂) (h : z ≫ s' = V.map s ≫ a) (h' : V.map c ≫ p = a ≫ c') :
    V.map (s ≫ c ≫ x.inv) ≫ V.map x.hom ≫ p ≫ y = z ≫ s' ≫ c' ≫ y := by
  rw [reassoc_of% h, ← reassoc_of% h', ← V.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, V.map_comp]

/-- Restriction of the cobar complex commutes with the augmentations. -/
theorem cobarPullPlus_aug : (pullDiagrams A v).mapCochainComplexPlus.map (cobarAug G) ≫
    cobarPullPlus v a = zeroMap (pullDiagrams A v) (Y := G') a ≫ cobarAug G' := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j => ?_)
  by_cases hj : j = 0
  · subst hj
    have h₁ := csr_extend_f (pullDiagrams A v) (cobar G) (cobarPull v a) 0 0 rfl
    have h₂ := csr_aug_f G
    have h₃ := csr_aug_f G'
    have h₄ : (pullDiagrams A v).map (cbAug G) ≫ (cobarPull v a).f 0 = a ≫ cbAug G' := by
      refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
        funext fun σ => funext fun g => ?_))
      exact ConcreteCategory.congr_hom (a.naturality _) x
    refine (congrArg₂ (fun f g => (pullDiagrams A v).map f ≫ g) h₂ h₁).trans ?_
    refine Eq.trans ?_ (congrArg ((zeroMap (pullDiagrams A v) a).hom.f 0 ≫ ·) h₃).symm
    have h₅ : (zeroMap (pullDiagrams A v) (Y := G') a).hom.f 0 ≫
        (singleObjXSelf (.up ℤ) 0 G').hom =
          (pullDiagrams A v).map (singleObjXSelf (.up ℤ) 0 G).hom ≫ a :=
      zeroMap_zero (pullDiagrams A v) (Y := G') a
    exact csr_aug_square (pullDiagrams A v) (singleObjXSelf (.up ℤ) 0 G).hom (cbAug G)
      ((cobar G).extendXIso emb (i := 0) (i' := 0) rfl) ((cobarPull v a).f 0)
      ((cobar G').extendXIso emb (i := 0) (i' := 0) rfl).inv
      ((zeroMap (pullDiagrams A v) (Y := G') a).hom.f 0) (singleObjXSelf (.up ℤ) 0 G').hom
      a (cbAug G') h₅ h₄
  · have hz : IsZero (((pullDiagrams A v).mapCochainComplexPlus.obj [G]₀).obj.X j) :=
      (pullDiagrams A v).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 G j hj)
    exact hz.eq_of_src _ _

/-- Restriction of limits along `v`. -/
@[expose] def limitPull : (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ _) ⟶ pullDiagrams A v ⋙ lim :=
  limitRestriction (V := ModuleCat.{u + 1} A) v

private theorem csr_limit_square {C E : Type*} [Category* C] [Category* E] (Λ : E ⥤ C)
    {X X₁ S S' T T' : C} {Y Y₁ Y₂ Y₃ : E} (l : X ⟶ Λ.obj Y) (x : Y ⟶ Y₁) (p : Y₁ ⟶ Y₂)
    (y : Y₃ ≅ Y₂) (s' : Λ.obj Y₂ ⟶ S') (t' : S' ⟶ T') (x' : X ⟶ X₁) (s : X₁ ⟶ S) (t : T ≅ S)
    (q : S ⟶ S') (l' : X₁ ⟶ Λ.obj Y₁) (n : x' ≫ l' = l ≫ Λ.map x)
    (h : l' ≫ Λ.map p ≫ s' = s ≫ q) :
    l ≫ Λ.map (x ≫ p ≫ y.inv) ≫ Λ.map y.hom ≫ s' ≫ t' =
      (x' ≫ s ≫ t.inv) ≫ t.hom ≫ q ≫ t' := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  rw [← reassoc_of% h, reassoc_of% n, ← Λ.map_comp_assoc y.inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Restriction of the limit of a cobar term is restriction of cochains on strings. -/
theorem stringLimit_pull (n : ℕ) : (limitPull v).app (cbObj G n) ≫
    lim.map ((cobarPull v a).f n) ≫ (stringLimit G').inv.f n =
      (stringLimit G).inv.f n ≫ (stringPull v a).app ⦋n⦌ := by
  have i₁ : (stringLimit G).hom.f n ≫ (stringLimit G).inv.f n = 𝟙 _ :=
    congrArg (fun f => f.f n) (stringLimit G).hom_inv_id
  have i₂ : (stringLimit G).inv.f n ≫ (stringLimit G).hom.f n = 𝟙 _ :=
    congrArg (fun f => f.f n) (stringLimit G).inv_hom_id
  have i₃ : (stringLimit G').hom.f n ≫ (stringLimit G').inv.f n = 𝟙 _ :=
    congrArg (fun f => f.f n) (stringLimit G').hom_inv_id
  have h : (stringLimit G).hom.f n ≫ (limitPull v).app (cbObj G n) ≫
      lim.map ((cobarPull v a).f n) = (stringPull v a).app ⦋n⦌ ≫ (stringLimit G').hom.f n := by
    refine limit.hom_ext fun k => ?_
    have h₁ := stringLimit_π G n (v.obj k)
    have h₂ := stringLimit_π G' n k
    have h₃ : (limitPull v).app (cbObj G n) ≫ limit.π (v ⋙ cbObj G n) k =
      limit.π (cbObj G n) (v.obj k) := limit.pre_π _ _ _
    have h₄ : lim.map ((cobarPull v a).f n) ≫ limit.π (cbObj G' n) k =
      limit.π (v ⋙ cbObj G n) k ≫ ((cobarPull v a).f n).app k := limit.map_π _ _
    have h₅ : (leg G (v.obj k)).app ⦋n⦌ ≫ ((cobarPull v a).f n).app k =
        (stringPull v a).app ⦋n⦌ ≫ (leg G' k).app ⦋n⦌ :=
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    exact csr_legs _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅
  exact (Category.assoc _ _ _).symm.trans (csr_conj _ _ _ _ _ _ i₂ i₃ h)

/-- Restriction of the cobar complex becomes restriction of strings in the limit. -/
theorem cobarPullPlus_limit : (limitPull v).mapCochainComplexPlus.app (cobarPlus G) ≫
    (lim : (L' ⥤ ModuleCat.{u + 1} A) ⥤ _).mapCochainComplexPlus.map (cobarPullPlus v a) ≫
      (limitPlus G').hom = (limitPlus G).hom ≫ stringPullPlus v a := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j => ?_)
  by_cases hj : ∃ n, (emb).f n = j
  · obtain ⟨n, hn⟩ := hj
    have h₁ := csr_extend_f (pullDiagrams A v) (cobar G) (cobarPull v a) n j hn
    have h₂ := limitPlus_f G n j hn
    have h₃ := limitPlus_f G' n j hn
    have h₄ : (stringPullPlus v a).hom.f j = _ :=
      extendMap_f ((alternatingCofaceMapComplex _).map (stringPull v a)) emb hn
    have n₁ := (limitPull (A := A) v).naturality ((cobar G).extendXIso emb hn).hom
    refine (congrArg₂ (fun f g => (limitPull v).app _ ≫ lim.map f ≫ g) h₁ h₃).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) h₂ h₄).symm
    exact csr_limit_square lim _ _ _ _ _ _ _ _ _ _ _ n₁ (stringLimit_pull v a n)
  · have hz : IsZero ((stringPlus G').obj.X j) :=
      (stringComplex G').isZero_extend_X emb j fun i hi => hj ⟨i, hi⟩
    exact hz.eq_of_tgt _ _

/-- The pullback of derived limits along `v`. -/
@[expose] def derivedPull : Q ⋙ (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ _).rightDerivedFunctorPlus ⟶
    (pullDiagrams A v).mapCochainComplexPlus ⋙ Q ⋙
      (lim : (L' ⥤ ModuleCat.{u + 1} A) ⥤ _).rightDerivedFunctorPlus :=
  derivedChange lim lim (pullDiagrams A v) (limitPull v)

/-- The comparison with cochains on strings commutes with restriction along `v`. -/
theorem stringArrow_pull :
    ((derivedPull v).app [G]₀ ≫ (lim : (L' ⥤ ModuleCat.{u + 1} A) ⥤ _).rightDerivedFunctorPlus.map
      (Q.map (zeroMap (pullDiagrams A v) (Y := G') a))) ≫ stringArrow G' =
        stringArrow G ≫ Q.map (stringPullPlus v a) := by
  let Λ := (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)
  let Λ' := (lim : (L' ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)
  let V := pullDiagrams A v
  have n : Λ.rightDerivedFunctorPlus.map (Q.map (cobarAug G)) ≫ (derivedPull v).app (cobarPlus G) =
      (derivedPull v).app [G]₀ ≫ Λ'.rightDerivedFunctorPlus.map
        (Q.map (V.mapCochainComplexPlus.map (cobarAug G))) := (derivedPull v).naturality (cobarAug G)
  have h₁ := congrArg (fun f => Λ'.rightDerivedFunctorPlus.map (Q.map f)) (cobarPullPlus_aug v a)
  have h₂ := ((Q ⋙ Λ'.rightDerivedFunctorPlus).map_comp _ _).symm.trans
    (h₁.trans ((Q ⋙ Λ'.rightDerivedFunctorPlus).map_comp _ _))
  have f := derivedChange_fac Λ Λ' V (limitPull v) (cobarPlus G)
  have m : Λ'.rightDerivedFunctorPlusUnit.app (V.mapCochainComplexPlus.obj (cobarPlus G)) ≫
      Λ'.rightDerivedFunctorPlus.map (Q.map (cobarPullPlus v a)) =
        Q.map (Λ'.mapCochainComplexPlus.map (cobarPullPlus v a)) ≫
          Λ'.rightDerivedFunctorPlusUnit.app (cobarPlus G') :=
    (Λ'.rightDerivedFunctorPlusUnit.naturality (cobarPullPlus v a)).symm
  have b := congrArg Q.map (cobarPullPlus_limit v a)
  refine csr_paste _ _ (cobar_unit_isIso G) _ _ _ _ _ (cobar_unit_isIso G') _ _ _ _ _
    (Q.map ((limitPull v).mapCochainComplexPlus.app (cobarPlus G) ≫
      Λ'.mapCochainComplexPlus.map (cobarPullPlus v a))) n h₂ ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) f).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) m).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Q.map_comp _ _).symm)
  · refine (Q.map_comp _ _).symm.trans ((congrArg Q.map (Category.assoc _ _ _)).trans ?_)
    exact b.trans (Q.map_comp _ _)

end Pull

/-! ### The value at a vertex -/

section Vertex

variable {A : Type u} [CommRing A] {L : Type (u + 1)} [Category.{u} L]
  (G : L ⥤ ModuleCat.{u + 1} A) (i : L)

local notation "emb" => ComplexShape.embeddingUpNat
local notation "[" X "]₀" => Foundations.ChartSite.inDegreeZero X

variable (A) in
/-- The value of a diagram at `i`. -/
@[expose] def vertexValue : (L ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A :=
  (evaluation _ _).obj i

/-- The value at `i` is additive. -/
instance vertexValue_additive : (vertexValue A i).Additive where

/-- The value at `i` preserves finite limits. -/
instance vertexValue_limits : PreservesFiniteLimits (vertexValue A i) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation L (ModuleCat.{u + 1} A)).obj i))

/-- The value at `i` preserves finite colimits. -/
instance vertexValue_colimits : PreservesFiniteColimits (vertexValue A i) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation L (ModuleCat.{u + 1} A)).obj i))

variable (A) in
/-- The projection of the limit to the value at `i`. -/
@[expose] def vertexLimit : (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ _) ⟶ vertexValue A i where
  app K := limit.π K i
  naturality _ _ f := limMap_π f i

variable (A) in
/-- The projection of the derived limit to the value at `i`. -/
@[expose] def derivedPoint : Q ⋙ (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ _).rightDerivedFunctorPlus ⟶
    (vertexValue A i).mapCochainComplexPlus ⋙ Q :=
  derivedValue lim (vertexValue A i) (vertexLimit A i)

/-- The value of a cochain at the constant string at `i`. -/
@[expose] def constantValue : (stringComplex G).X 0 ⟶ G.obj i :=
  ModuleCat.ofHom (Y := G.obj i) { toFun := fun x => x ((Functor.const (Fin 1)).obj i)
                                   map_add' := fun _ _ => rfl
                                   map_smul' := fun _ _ => rfl }

/-- The projection of the complex of strings to the value at `i`. -/
@[expose] def stringPoint : stringPlus G ⟶ [G.obj i]₀ :=
  ObjectProperty.homMk (extendMap ((CochainComplex.toSingle₀Equiv (stringComplex G) _).symm
    (constantValue G i)) emb ≫ (extendSingleIso emb (G.obj i) 0 0 rfl).hom)

/-- The value of a cobar cochain at the constant string at `i` and the identity of `i`. -/
@[expose] def cobarValue : (((vertexValue A i).mapHomologicalComplex (.up ℕ)).obj (cobar G)).X 0 ⟶
    G.obj i :=
  ModuleCat.ofHom (X := (cbObj G 0).obj i) (Y := G.obj i)
    { toFun := fun x => x ((Functor.const (Fin 1)).obj i) (𝟙 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The projection of the value at `i` of the cobar complex to `G i`. -/
@[expose] def cobarPoint : (vertexValue A i).mapCochainComplexPlus.obj (cobarPlus G) ⟶
    [G.obj i]₀ :=
  ObjectProperty.homMk (((mapHomologicalComplexExtendIso (vertexValue A i) (cobar G) emb).inv ≫
    extendMap ((CochainComplex.toSingle₀Equiv _ _).symm (cobarValue G i)) emb) ≫
      (extendSingleIso emb (G.obj i) 0 0 rfl).hom)

private theorem csr_aug_point : (vertexValue A i).mapCochainComplexPlus.map (cobarAug G) ≫
    cobarPoint G i = zeroMap (vertexValue A i) (X := G) (𝟙 (G.obj i)) := by
  refine to_inDegreeZero_ext ?_
  have h₁ := csr_functor_point_f (vertexValue A i) (cobar G) (cobarValue G i)
  have h₂ := csr_aug_f G
  have h₃ := zeroMap_zero (vertexValue A i) (X := G) (𝟙 (G.obj i))
  have h₄ : (vertexValue A i).map (cbAug G) ≫ cobarValue G i = 𝟙 (G.obj i) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact ConcreteCategory.congr_hom (G.map_id i) x
  refine (Category.assoc _ _ _).trans ((congrArg₂ (fun f g => (vertexValue A i).map f ≫ g)
    h₂ h₁).trans (Eq.trans ?_ h₃.symm))
  exact csr_point_paste (vertexValue A i) (singleObjXSelf (.up ℤ) 0 G).hom (cbAug G)
    ((cobar G).extendXIso emb (i := 0) (i' := 0) rfl) (cobarValue G i) _ h₄

private theorem csr_limit_point : (vertexLimit A i).mapCochainComplexPlus.app (cobarPlus G) ≫
    cobarPoint G i = (limitPlus G).hom ≫ stringPoint G i := by
  refine to_inDegreeZero_ext ?_
  have h₁ := csr_functor_point_f (vertexValue A i) (cobar G) (cobarValue G i)
  have h₂ := limitPlus_f G 0 0 rfl
  have h₃ := csr_point_f (constantValue G i)
  have i₂ : (stringLimit G).inv.f 0 ≫ (stringLimit G).hom.f 0 = 𝟙 _ :=
    congrArg (fun f => f.f 0) (stringLimit G).inv_hom_id
  have h₄ : (leg G i).app ⦋0⦌ ≫ cobarValue G i = constantValue G i :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have h₅ : (vertexLimit A i).app (cbObj G 0) ≫ cobarValue G i =
      (stringLimit G).inv.f 0 ≫ constantValue G i :=
    csr_vertex_leg _ _ _ _ _ _ i₂ (stringLimit_π G 0 i) h₄
  have n₁ := (vertexLimit A i).naturality ((cobar G).extendXIso emb (i := 0) (i' := 0) rfl).hom
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) h₂ h₃)).symm
  exact csr_limit_paste _ _ _ _ _ _ _ _ n₁ h₅

/-- The projection of the derived limit to `G i` is the value at the constant string at `i`. -/
theorem stringArrow_point : stringArrow G ≫ Q.map (stringPoint G i) =
    (derivedPoint A i).app [G]₀ ≫
      Q.map (zeroMap (vertexValue A i) (X := G) (𝟙 (G.obj i))) := by
  let Λ := (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)
  have n : Λ.rightDerivedFunctorPlus.map (Q.map (cobarAug G)) ≫
      (derivedPoint A i).app (cobarPlus G) = (derivedPoint A i).app [G]₀ ≫
        Q.map ((vertexValue A i).mapCochainComplexPlus.map (cobarAug G)) :=
    (derivedPoint A i).naturality (cobarAug G)
  exact csr_vertex _ _ (cobar_unit_isIso G) _ _ _ _ _ _ (Q.map (cobarPoint G i)) _ n
    ((Q.map_comp _ _).symm.trans (congrArg Q.map (csr_aug_point G i)))
    (derivedValue_fac Λ (vertexValue A i) (vertexLimit A i) (cobarPlus G))
    ((Q.map_comp _ _).symm.trans ((congrArg Q.map (csr_limit_point G i)).trans (Q.map_comp _ _)))

end Vertex
end Masullo.ADIV.StringCobar
