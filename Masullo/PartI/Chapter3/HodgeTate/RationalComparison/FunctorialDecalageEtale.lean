module

import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.Homology.ExtendScalars.Flat
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Masullo.PartI.Chapter3.EtaleDescent.Affine.ModuleAcyclic
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Forms
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsSheaf_Imports
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsAcyclic
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartTests
public import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FunctorialDecalageClosure
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolMap
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeEta

/-! Complete, Theorem I.3.1.3.1, pp. 76–78. Affine normalization and geometric base change. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.FunctorialDecalage

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings
section Common
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "ext" => ComplexShape.embeddingUpNat.extendFunctor _
local notation "t[" c "]" => algebraMap S Habiro c
local notation "k[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "B[" f "]" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f)
  (ComplexShape.up ℕ))
local notation "D[" m "]" => (deRham ⋙ B[algebraMap ℤ k[m]])
local notation "N[" ν "," m "," hc "]" =>
  (decalageFunctor _ (NaturalEta.nerve ν) (NaturalEta.regular ν m hc) ⋙ G[m])

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Q₊" => (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)
local notation "h₁" => (Or.inl (rfl : qInt 1 = qInt 1) : qInt 1 = qInt 1 ∨ 1 < 1 ∧ qInt 1 = cycl 1)
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "ue[" ν "," m "," hc "]" =>
  (Functor.whiskerRight (decalageUnitEnlarged ν m hc) G[m])
local notation "uh[" m "," hc "]" => (Functor.whiskerRight (decalageUnitHabiro m hc) G[m])

section Localization

/-- Localization inverts objectwise quasi-isomorphisms. -/
theorem localize_isIso {k : Type} [CommRing k]
    {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℤ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) :
    IsIso (Functor.whiskerRight u DerivedCategory.Q) := by
  have : ∀ A, IsIso ((Functor.whiskerRight u DerivedCategory.Q).app A) := fun A =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (h A)
  exact NatIso.isIso_of_isIso_app _

/-- Localization after extension by zero inverts objectwise quasi-isomorphisms. -/
theorem localize_ext_isIso {k : Type} [CommRing k]
    {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) : IsIso (Functor.whiskerRight u Q₊) :=
  localize_isIso (Functor.whiskerRight u ext)
    (fun A => (quasiIso_extendMap_iff (u.app A) _).mpr (h A))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Localize the very same arrows as
in `AffineZigzag.descend`, before restricting to a scheme's affine étale charts. -/
@[expose] def AffineZigzag.localize {m : ℕ} [NeZero m]
    {P F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℤ} (z : AffineZigzag m P)
    (u : P ⟶ F) (hu : ∀ A, QuasiIso (u.app A)) :
    F ⋙ DerivedCategory.Q ≅ deRhamFibre m :=
  (@asIso _ _ _ _ _ (localize_isIso u hu)).symm ≪≫
    @asIso _ _ _ _ _ (localize_isIso z.φ z.hφ) ≪≫
    @asIso _ _ _ _ _ (localize_ext_isIso z.l z.hl) ≪≫
    (@asIso _ _ _ _ _ (localize_ext_isIso z.r z.hr)).symm ≪≫
    (Functor.isoWhiskerRight z.ω Q₊).symm

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The enlarged affine comparison
inducing the map on derived sections. -/
@[expose] def enlargedAffine (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) : enlargedFibre ν m hc ≅ deRhamFibre m :=
  (enlargedZigzag ν m hc).val.localize ue[ν,m,hc] (quasiIso_decalageUnitEnlarged ν m hc)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The original affine comparison
inducing the map on derived sections. -/
@[expose] def habiroAffine (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : IsPrimePow m) :
    habiroFibre m hc ≅ deRhamFibre m :=
  (habiroZigzag ν m hc hm).localize uh[m,hc] (quasiIso_decalageUnitHabiro m hm.one_lt hc)

private theorem fde322_atOne_cancel {C : Type*} [Category* C] {A B D E F : C}
    (a : A ≅ B) (b : A ≅ D) (l : D ≅ E) (r : F ≅ E) (w : F ≅ F) (hw : w.inv = 𝟙 _) :
    a.hom ≫ (a.symm ≪≫ b ≪≫ l ≪≫ r.symm ≪≫ w.symm).hom ≫ r.hom = b.hom ≫ l.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, hw, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. At one, the localized comparison
satisfies the classical normalization equation. -/
theorem enlargedAffine_atOne (ν : Enlargement) :
    DeRhamNormalizedAtOne ν (enlargedAffine ν 1 h₁) := by
  let z := (enlargedZigzag ν 1 h₁).val
  have hω : z.ω.inv = 𝟙 D[1] := by rfl
  exact fde322_atOne_cancel (@asIso _ _ _ _ _
      (localize_isIso ue[ν,1,h₁] (quasiIso_decalageUnitEnlarged ν 1 h₁)))
    (@asIso _ _ _ _ _ (localize_isIso z.φ z.hφ))
    (@asIso _ _ _ _ _ (localize_ext_isIso z.l z.hl))
    (@asIso _ _ _ _ _ (localize_ext_isIso z.r z.hr)) (Functor.isoWhiskerRight z.ω Q₊)
    (by rw [Functor.isoWhiskerRight_inv, hω]; exact Functor.whiskerRight_id _)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The affine isomorphism inducing
descent at one is exactly the witness of the all-orders theorem. -/
theorem enlargedZigzag_atOne_eq_pinned (ν : Enlargement) :
    enlargedAffine ν 1 h₁ = (exists_enlargedComparison_all_m ν 1 h₁).choose := by
  obtain ⟨Θ, he, hΘ⟩ := (exists_enlargedComparison_all_m ν 1 h₁).choose_spec.2 rfl
  exact ((enlargedComparison_atOne_unique ν).unique (enlargedAffine_atOne ν) hΘ).trans
    (eq_of_heq he).symm

end Localization

section Normalization

private theorem fde322_localize_app {m : ℕ} [NeZero m]
    {P F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℤ} (z : AffineZigzag m P)
    (u : P ⟶ F) (hu : ∀ A, QuasiIso (u.app A)) (A : SmoothZ)
    {Z : CochainComplex (ModuleCat.{0} k[m]) ℤ}
    (γ : (z.W.obj A).extend upN ⟶ Z) (θ : (deRhamComplexOver k[m] A).extend upN ⟶ Z)
    (h : extendMap (z.r.app A) upN ≫ γ =
      extendMap (z.ω.inv.app A ≫ (NaturalForms.baseChangeIso k[m] A).hom) upN ≫ θ) :
    DerivedCategory.Q.map (u.app A) ≫ (z.localize u hu).hom.app A ≫
        DerivedCategory.Q.map (extendMap (NaturalForms.baseChangeIso k[m] A).hom upN) ≫
        DerivedCategory.Q.map θ =
      DerivedCategory.Q.map (z.φ.app A ≫ extendMap (z.l.app A) upN ≫ γ) := by
  let a := @asIso _ _ _ _ _ (localize_isIso u hu)
  let r := @asIso _ _ _ _ _ (localize_ext_isIso z.r z.hr)
  let Q := DerivedCategory.Q (C := ModuleCat.{0} k[m])
  have e : Q.map (extendMap (z.ω.inv.app A) upN) ≫
      Q.map (extendMap (NaturalForms.baseChangeIso k[m] A).hom upN) ≫ Q.map θ =
      r.hom.app A ≫ Q.map γ := by
    erw [← Category.assoc, ← Functor.map_comp, ← extendMap_comp, ← Functor.map_comp,
      ← h, Functor.map_comp]
    rfl
  change a.hom.app A ≫ (a.inv.app A ≫ Q.map (z.φ.app A) ≫
    Q.map (extendMap (z.l.app A) upN) ≫ r.inv.app A ≫ Q.map (extendMap (z.ω.inv.app A) upN)) ≫
    Q.map (extendMap (NaturalForms.baseChangeIso k[m] A).hom upN) ≫ Q.map θ = Q.map _
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, e, Iso.inv_hom_id_app_assoc,
    Functor.map_comp]

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The enlarged normalization
with the forms base change written explicitly. The upstream predicate and
`deRhamFibreObjIso` do not export their defining equations. -/
@[expose] def BetaFormulaEnlarged (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : 1 < m) (b : S)
    (Θ : enlargedFibre ν m hc ≅ deRhamFibre m) : Prop :=
  ∀ A : SmoothZ,
    ∃ (θ : (deRhamComplexOver k[m] A).extend ComplexShape.embeddingUpNat ≅
        G[m].obj (bockstein t[cycl m] ((NaturalEta.nerve ν).obj A)
          (nerve_regular ν A hm (isCyclOrQInt_cycl m))))
      (π : G[m].obj (decalage t[c] ((NaturalEta.nerve ν).obj A)
          (NaturalEta.regular ν m hc A)) ⟶
        G[m].obj (bockstein t[cycl m] ((NaturalEta.nerve ν).obj A)
          (nerve_regular ν A hm (isCyclOrQInt_cycl m)))),
      BetaOnGenerators ν A hm θ ∧
      DerivedCategory.Q.map (G[m].map ((decalageUnitEnlarged ν m hc).app A)) ≫
          Θ.hom.app A ≫
            DerivedCategory.Q.map (extendMap (NaturalForms.baseChangeIso k[m] A).hom upN) ≫
              DerivedCategory.Q.map θ.hom =
        DerivedCategory.Q.map π ∧
      ∀ (n : ℕ) (x : decalageCycles t[c] ((NaturalEta.nerve ν).obj A) n),
        ∃ y : decalageCycles t[cycl m] ((NaturalEta.nerve ν).obj A) n, y.val = x.val ∧
          π.f n ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x) =
            (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk
                (p := bocksteinRel t[cycl m] ((NaturalEta.nerve ν).obj A) n) y)

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The Habiro normalization
with the forms base change written explicitly. The upstream predicate and
`deRhamFibreObjIso` do not export their defining equations. -/
@[expose] def BetaFormulaHabiro (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : IsPrimePow m) (b : S)
    (Θ : habiroFibre m hc ≅ deRhamFibre m) : Prop :=
  ∀ A : SmoothZ,
    ∃ (β : (deRhamComplexOver k[m] A).extend ComplexShape.embeddingUpNat ≅
        G[m].obj (bockstein t[cycl m] E[A]
          (habiro_nerve_regular A hm.one_lt (isCyclOrQInt_cycl m))))
      (π : G[m].obj (decalage t[c] E[A] (habiro_regular m hc A)) ⟶
        G[m].obj (bockstein t[cycl m] E[A]
          (habiro_nerve_regular A hm.one_lt (isCyclOrQInt_cycl m)))),
      Original.OrigBetaOnGenerators ν A hm β ∧
      DerivedCategory.Q.map (G[m].map ((decalageUnitHabiro m hc).app A)) ≫
          Θ.hom.app A ≫
            DerivedCategory.Q.map (extendMap (NaturalForms.baseChangeIso k[m] A).hom upN) ≫
              DerivedCategory.Q.map β.hom =
        DerivedCategory.Q.map π ∧
      ∀ (n : ℕ) (x : decalageCycles t[c] E[A] n),
        ∃ y : decalageCycles t[cycl m] E[A] n, y.val = x.val ∧
          π.f n ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x) =
            (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t[cycl m] E[A] n) y)

-- Eliminate one witness at a time. Reducing the whole nested choice term
-- immediately expands all the dependent types of the later witnesses.
private def fde322_unpack {Z : Type*} {α : Sort*} {p : α → Prop}
    (v : Subtype p) (f : ∀ x, p x → Z) : Z := f v.val v.property

private theorem fde322_wrap {Z : Type*} {α : Sort*} {p : α → Prop} (v : Subtype p) :
    Subtype.casesOn (motive := fun _ => Z) v = fde322_unpack (Z := Z) v := by
  cases v
  rfl

private theorem fde322_cases {Z : Type*} (P : Z → Prop) {α : Sort*} {p : α → Prop}
    {v : Subtype p} {f : ∀ x, p x → Z} (h : ∀ x h, P (f x h)) :
    P (fde322_unpack v f) := h _ _

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The chosen enlarged zigzag has
the prescribed value on all décalage cycles. -/
theorem enlargedAffine_beta (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : 1 < m) :
    ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
      BetaFormulaEnlarged ν m hc hm b (enlargedAffine ν m hc) := by
  let P := fun w : {z : AffineZigzag m N[ν,m,hc] // IsIso z.φ} =>
    ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
      BetaFormulaEnlarged ν m hc hm b
        (w.val.localize ue[ν,m,hc] (quasiIso_decalageUnitEnlarged ν m hc))
  change P (enlargedZigzag ν m hc)
  unfold enlargedZigzag
  rw [dite_eq_right (ne_of_gt hm)]
  let a := Classical.indefiniteDescription _ (rational_natural ν m hc)
  conv => arg 1; fun; rw [fde322_wrap a]
  with_reducible refine fde322_cases P (v := a) ?_
  intro reg h0
  iterate 7
    conv => arg 1; fun; rw [fde322_wrap]
    with_reducible refine fde322_cases P ?_
    intro _ _
  rename_i K h1 D h2 W h3 κ h4 ω h5 l h6 r h7
  unfold P
  have hnat {A B : SmoothZ} (f : A ⟶ B) := h7.2.1 f
  have hqi := h7.2.2.1
  let e : K ⋙ ext ≅ N[ν,m,hc] := NatIso.ofComponents κ (by
    intro A B f
    obtain ⟨uf, huf, hsq, -⟩ := hnat f
    have he : uf = NaturalEta.lift t[c] (NaturalEta.regular ν m hc A)
        (NaturalEta.regular ν m hc B) ((NaturalEta.nerve ν).map f) := by
      ext i x
      exact Subtype.ext ((huf i x).trans (NaturalEta.lift_val _ _ _ _ i x).symm)
    rw [he] at hsq
    exact hsq)
  let z : AffineZigzag m N[ν,m,hc] := ⟨K, D, W, e.inv, NaturalForms.baseChangeNatIso k[m] D ω
    (fun f => ((hnat f).choose_spec).2.2), l, r, fun A => by
      change QuasiIso (e.inv.app A)
      infer_instance, fun A => (hqi A).1, fun A => (hqi A).2⟩
  obtain ⟨b, hb, hb0, hA⟩ := h7.2.2.2.1 hm
  refine ⟨b, hb, hb0, fun A => ?_⟩
  obtain ⟨γ, he, hp⟩ := hA A
  refine ⟨(beta_normalization ν A hm).choose,
    (κ A).inv ≫ extendMap (l.app A) upN ≫ γ.hom,
    (beta_normalization ν A hm).choose_spec.2.2, ?_, hp⟩
  refine fde322_localize_app z ue[ν,m,hc] (quasiIso_decalageUnitEnlarged ν m hc) A
    γ.hom (beta_normalization ν A hm).choose.hom ?_
  change extendMap (r.app A) upN ≫ γ.hom =
    extendMap (((ω A).hom ≫ (NaturalForms.baseChangeIso k[m] A).inv) ≫
      (NaturalForms.baseChangeIso k[m] A).hom) upN ≫ _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact he

private theorem fde322_projection_ext {m : ℕ} [NeZero m] {c : S}
    {K : CochainComplex (ModuleCat.{0} Habiro) ℤ} [K.IsStrictlySupported upN]
    {hK : ∀ i, IsSMulRegular (K.X i) t[c]}
    {hL : ∀ i, IsSMulRegular (K.X i) t[cycl m]}
    {π ρ : G[m].obj (decalage t[c] K hK) ⟶ G[m].obj (bockstein t[cycl m] K hL)}
    (b : S)
    (h : ∀ (n : ℕ) (x : decalageCycles t[c] K n),
      ∃ y : decalageCycles t[cycl m] K n, y.val = x.val ∧
        π.f n ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x) = (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel t[cycl m] K n) y))
    (h' : ∀ (n : ℕ) (x : decalageCycles t[c] K n),
      ∃ y : decalageCycles t[cycl m] K n, y.val = x.val ∧
        ρ.f n ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x) = (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel t[cycl m] K n) y)) :
    π = ρ := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    obtain ⟨y, hy, ey⟩ := h n x
    obtain ⟨z, hz, ez⟩ := h' n x
    have : y = z := Subtype.ext (hy.trans hz.symm)
    subst y
    exact ey.trans ez.symm
  · have := ModuleCat.subsingleton_of_isZero
      (K.isZero_X_of_isStrictlySupported upN i (fun n hn => hi ⟨n, hn⟩))
    have hz : IsZero ((decalage t[c] K hK).X i) := by
      rw [decalage_X]
      exact ModuleCat.isZero_iff_subsingleton.mpr
        (inferInstanceAs (Subsingleton (decalageCycles t[c] K i)))
    exact ((ModuleCat.extendScalars (zetaHom m)).map_isZero hz).eq_of_src _ _

private theorem fde322_cancel {C : Type*} [Category* C] {A B D F Z : C}
    (a : A ⟶ B) [IsIso a] (d : D ⟶ F) [IsIso d] (θ : F ⟶ Z) [IsIso θ]
    {x y : B ⟶ D} (h : a ≫ x ≫ d ≫ θ = a ≫ y ≫ d ≫ θ) : x = y :=
  (cancel_mono (d ≫ θ)).mp ((cancel_epi a).mp h)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The symbol rule and the cycle
formula together determine the enlarged comparison. -/
theorem BetaFormulaEnlarged.unique {ν : Enlargement} {m : ℕ} [NeZero m] {c b : S}
    {hc : c = qInt m ∨ 1 < m ∧ c = cycl m} {hm : 1 < m}
    {Θ Ψ : enlargedFibre ν m hc ≅ deRhamFibre m}
    (h : BetaFormulaEnlarged ν m hc hm b Θ) (g : BetaFormulaEnlarged ν m hc hm b Ψ) :
    Θ = Ψ := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  obtain ⟨θ, π, hθ, e, hπ⟩ := h A
  obtain ⟨β, ρ, hβ, f, hρ⟩ := g A
  have hθβ : θ = β := Iso.ext ((symbolMap_unique ν A hm θ.hom hθ).trans
    (symbolMap_unique ν A hm β.hom hβ).symm)
  have : ((NaturalEta.nerve ν).obj A).IsStrictlySupported upN :=
    inferInstanceAs (((totalComplex (enlargedData ν) A).extend upN).IsStrictlySupported upN)
  have hπρ : π = ρ := fde322_projection_ext b hπ hρ
  subst β ρ
  have hu := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (quasiIso_decalageUnitEnlarged ν m hc A)
  exact @fde322_cancel _ _ _ _ _ _ _ _ hu _
    ((DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      (NaturalForms.baseChangeIso k[m] A))).isIso_hom) _ (DerivedCategory.Q.mapIso θ).isIso_hom
    _ _ (e.trans f.symm)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The chosen Habiro zigzag has
the prescribed value on all décalage cycles. -/
theorem habiroAffine_beta (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : IsPrimePow m) :
    ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
      BetaFormulaHabiro ν m hc hm b (habiroAffine ν m hc hm) := by
  let P := fun w : AffineZigzag m
      (decalageFunctor _ (totalComplexFunctor habiroData ⋙ ext) (habiro_regular m hc) ⋙ G[m]) =>
    ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
      BetaFormulaHabiro ν m hc hm b
        (w.localize uh[m,hc] (quasiIso_decalageUnitHabiro m hm.one_lt hc))
  change P (habiroZigzag ν m hc hm)
  unfold habiroZigzag
  dsimp -iota -proj only
  iterate 7
    conv => arg 1; fun; rw [fde322_wrap]
    with_reducible refine fde322_cases P ?_
    intro _ _
  rename_i K h1 D h2 W h3 φ h4 ω h5 l h6 r h7
  unfold P
  have hnat {A B : SmoothZ} (f : A ⟶ B) := h7.2.2.1 f
  have hqi := h7.2.2.2.1
  let z : AffineZigzag m
      (decalageFunctor _ (totalComplexFunctor habiroData ⋙ ext) (habiro_regular m hc) ⋙ G[m]) :=
    ⟨K, D, W, { app := φ, naturality := fun A B f => (hnat f).1 },
    NaturalForms.baseChangeNatIso k[m] D ω (fun f => (hnat f).2), l, r,
    h7.1, fun A => (hqi A).1, fun A => (hqi A).2⟩
  obtain ⟨b, hb, hb0, hA⟩ := h7.2.2.2.2.1
  refine ⟨b, hb, hb0, fun A => ?_⟩
  obtain ⟨γ, β, hβ, he, hp⟩ := hA A
  refine ⟨β,
    φ A ≫ extendMap (l.app A) upN ≫ γ.hom,
    hβ, ?_, hp⟩
  refine fde322_localize_app z uh[m,hc] (quasiIso_decalageUnitHabiro m hm.one_lt hc) A
    γ.hom β.hom ?_
  change extendMap (r.app A) upN ≫ γ.hom =
    extendMap (((ω A).hom ≫ (NaturalForms.baseChangeIso k[m] A).inv) ≫
      (NaturalForms.baseChangeIso k[m] A).hom) upN ≫ _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact he

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The symbol rule and the cycle
formula together determine the Habiro comparison. -/
theorem BetaFormulaHabiro.unique {ν : Enlargement} {m : ℕ} [NeZero m] {c b : S}
    {hc : c = qInt m ∨ 1 < m ∧ c = cycl m} {hm : IsPrimePow m}
    {Θ Ψ : habiroFibre m hc ≅ deRhamFibre m}
    (h : BetaFormulaHabiro ν m hc hm b Θ) (g : BetaFormulaHabiro ν m hc hm b Ψ) :
    Θ = Ψ := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  obtain ⟨θ, π, hθ, e, hπ⟩ := h A
  obtain ⟨β, ρ, hβ, f, hρ⟩ := g A
  have hθβ : θ = β := by
    apply Iso.ext
    apply (cancel_mono (Original.primeBocksteinIso ν A hm).hom).mp
    exact (symbolMap_unique ν A hm.one_lt _ hθ).trans
      (symbolMap_unique ν A hm.one_lt _ hβ).symm
  have hπρ : π = ρ := fde322_projection_ext b hπ hρ
  subst β ρ
  have hu := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (quasiIso_decalageUnitHabiro m hm.one_lt hc A)
  exact @fde322_cancel _ _ _ _ _ _ _ _ hu _
    ((DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      (NaturalForms.baseChangeIso k[m] A))).isIso_hom) _ (DerivedCategory.Q.mapIso θ).isIso_hom
    _ _ (e.trans f.symm)

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The two normalizations
together specify a unique affine comparison, including order one. -/
theorem unique_enlargedFormula_all_m (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    ∃! Θ : enlargedFibre ν m hc ≅ deRhamFibre m,
      (∀ hm : 1 < m, ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
        BetaFormulaEnlarged ν m hc hm b Θ) ∧
      (m = 1 → ∃ Θ₁ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1,
        HEq Θ Θ₁ ∧ DeRhamNormalizedAtOne ν Θ₁) := by
  rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with e | hm
  · subst m
    have ec : c = qInt 1 := hc.elim id fun h => (Nat.lt_irrefl 1 h.1).elim
    subst c
    have h := enlargedAffine_atOne ν
    refine ⟨enlargedAffine ν 1 h₁, ⟨fun h' => (Nat.lt_irrefl 1 h').elim,
      fun _ => ⟨_, HEq.rfl, h⟩⟩, ?_⟩
    intro Θ hΘ
    obtain ⟨Ψ, he, hΨ⟩ := hΘ.2 rfl
    exact (eq_of_heq he).trans ((enlargedComparison_atOne_unique ν).unique hΨ h)
  obtain ⟨b, hb, hn, h⟩ := enlargedAffine_beta ν m hc hm
  refine ⟨enlargedAffine ν m hc,
    ⟨fun _ => ⟨b, hb, hn, h⟩, fun e => (hm.ne e.symm).elim⟩, ?_⟩
  intro Θ hΘ
  obtain ⟨b', hb', _, h'⟩ := hΘ.1 hm
  have he : b = b' := mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero m ℤ) (hb.symm.trans hb')
  subst b'
  exact h'.unique h

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. At prime powers the formula
also determines a unique comparison for the original Habiro envelopes. -/
theorem unique_habiroFormula (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : IsPrimePow m) :
    ∃! Θ : habiroFibre m hc ≅ deRhamFibre m,
      ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧ BetaFormulaHabiro ν m hc hm b Θ := by
  obtain ⟨b, hb, hn, h⟩ := habiroAffine_beta ν m hc hm
  refine ⟨habiroAffine ν m hc hm,
    ⟨b, hb, hn, h⟩, ?_⟩
  rintro Θ ⟨b', hb', _, h'⟩
  have he : b = b' := mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero m ℤ) (hb.symm.trans hb')
  subst b'
  exact h'.unique h

-- TODO(later): needs §I.3.1.3 defining equations for the two upstream
-- normalization predicates and deRhamFibreObjIso to discharge hβ.
/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. Equality with the witness
of the all-orders theorem given the defining equation of its normalization
above one. No equation is needed at order one. -/
theorem enlargedZigzag_eq_pinned (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m)
    (hβ : ∀ hm b Θ, BetaNormalizedEnlarged ν m hc hm b Θ →
      BetaFormulaEnlarged ν m hc hm b Θ) :
    enlargedAffine ν m hc = (exists_enlargedComparison_all_m ν m hc).choose := by
  have h := (exists_enlargedComparison_all_m ν m hc).choose_spec
  apply (unique_enlargedFormula_all_m ν m hc).unique
  · refine ⟨enlargedAffine_beta ν m hc, ?_⟩
    intro e
    subst m
    have ec : c = qInt 1 := hc.elim id fun h => (Nat.lt_irrefl 1 h.1).elim
    subst c
    exact ⟨_, HEq.rfl, enlargedAffine_atOne ν⟩
  · refine ⟨fun hm => ?_, h.2⟩
    obtain ⟨b, hb, hn, h'⟩ := h.1 hm
    exact ⟨b, hb, hn, hβ hm b _ h'⟩

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. Equality with the prime-power
witness given the defining equation of its normalization. -/
theorem habiroZigzag_eq_pinned (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : IsPrimePow m)
    (hβ : ∀ b Θ, BetaNormalizedHabiro ν m hc hm b Θ → BetaFormulaHabiro ν m hc hm b Θ) :
    habiroAffine ν m hc hm = (exists_habiroComparison ν m hm hc).choose := by
  obtain ⟨b, hb, hn, h⟩ := (exists_habiroComparison ν m hm hc).choose_spec
  exact (unique_habiroFormula ν m hc hm).unique (habiroAffine_beta ν m hc hm)
    ⟨b, hb, hn, hβ b _ h⟩

end Normalization
end Common
open AlgebraicGeometry Opposite Scholze Scholze.GlobalFibre Scholze.SpecialComparison.GaussManin
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "k[" m "]" => CyclotomicField m ℚ
local notation "B[" f "]" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℕ))
attribute [local instance] HasDerivedCategory.standard
section Geometry

variable (Y : SmSch) (k : Type) [CommRing k]
local notation "yZ" => (specZIsTerminal.from Y.obj)
local notation "kZ" => (Spec.map (CommRingCat.ofHom (algebraMap ℤ k)))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The geometric scalar extension of Y. -/
@[expose] def schemeOver : Scheme.{0} := pullback yZ kZ

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The projection to the original scheme. -/
@[expose] def projection : schemeOver Y k ⟶ Y.obj := pullback.fst yZ kZ

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The projection is affine. -/
instance projection_affine : IsAffineHom (projection Y k) := by
  unfold projection
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback yZ kZ).flip (inferInstanceAs (IsAffineHom kZ))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The structure map over the new scalars. -/
@[expose] def structureOver : schemeOver Y k ⟶ Spec (CommRingCat.of k) := pullback.snd yZ kZ

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Base change preserves smoothness. -/
instance structureOver_smooth : Smooth (structureOver Y k) := by
  have : Smooth yZ := Y.property
  unfold structureOver
  exact MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback yZ kZ) this

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Relative differentials and their
de Rham differential on the affine étale basis of the base change. -/
@[expose] def relativeForms :=
  relChartComplex (structureOver Y k) (relDeRham k)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The complex of sheaves on the
small étale site of the base change. -/
@[expose] def deRhamSheafBaseChange :=
  ((sheafify (schemeOver Y k) k).mapHomologicalComplex (.up ℕ)).obj (relativeForms Y k)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Derived sections over the
base-changed scheme of its complex of relative forms over the cyclotomic field. -/
@[expose] def deRhamHyperBaseChange (m : ℕ) [NeZero m] : DerivedCategory (ModuleCat.{0} k[m]) :=
  (bounded _ ⋙ DerivedCategory.Plus.Q ⋙
    (sectionsFunctor (schemeOver Y k[m]) k[m]).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι).obj (deRhamSheafBaseChange Y k[m])

variable (U : Y.obj.AffineEtale)
local notation "T" => (k ⊗[ℤ] U.left.unop)
local notation "prA" => (Spec.map (CommRingCat.ofHom («S» := T)
  Algebra.TensorProduct.includeRight.toRingHom))
local notation "prK" => (Spec.map (CommRingCat.ofHom (algebraMap k T)))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The affine chart obtained by
tensor product, with its two structure morphisms. -/
@[expose] def chartLift : Spec (CommRingCat.of T) ⟶ schemeOver Y k :=
  pullback.lift (prA ≫ U.hom) prK (specZIsTerminal.hom_ext _ _)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The tensor product chart is
cartesian over the original étale chart. -/
theorem chartLift_isPullback : IsPullback prA (chartLift Y k U) U.hom (projection Y k) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback yZ kZ)
  unfold chartLift
  erw [pullback.lift_snd, specZIsTerminal.hom_ext (U.hom ≫ yZ)
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ U.left.unop)))]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct ℤ k U.left.unop)).flip

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The new chart is étale. -/
instance chartLift_etale : Etale (chartLift Y k U) :=
  MorphismProperty.of_isPullback (P := @Etale) (chartLift_isPullback Y k U) U.prop

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The tensor product with its
canonical algebra structure, considered as a smooth algebra. -/
@[expose] def scalarExtension : SmoothZ ⥤ (smoothAlgebras k).FullSubcategory where
  obj A := ⟨CommAlgCat.of k (k ⊗[ℤ] A.obj), by
    have : Algebra.Smooth ℤ A.obj := A.property
    exact (inferInstanceAs (Algebra.Smooth k (k ⊗[ℤ] A.obj)))⟩
  map f := ObjectProperty.homMk (CommAlgCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom))
  map_id A := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    change Algebra.TensorProduct.map (AlgHom.id k k)
      (𝟙 A : A ⟶ A).hom.hom.toIntAlgHom = AlgHom.id k (k ⊗[ℤ] A.obj)
    ext
    rfl
  map_comp {A B C} f g := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    change Algebra.TensorProduct.map (AlgHom.id k k) (f ≫ g).hom.hom.toIntAlgHom =
      (Algebra.TensorProduct.map (AlgHom.id k k) g.hom.hom.toIntAlgHom).comp
        (Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom)
    ext
    rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Base change of the integral
diagram to relative forms, respecting the differentials. -/
@[expose] def formsOverIso :
    deRham ⋙ B[algebraMap ℤ k] ≅ scalarExtension k ⋙ relDeRham k :=
  NaturalForms.baseChangeNatIso k _ (fun _ => Iso.refl _) (by
    intro A B f
    dsimp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change ∀ n b x, (relDeRhamMap ((scalarExtension k).map f)).f n _ = _
    rw [relDeRhamMap_choice]
    exact (exists_relDeRhamMap ((scalarExtension k).map f)).exists.choose_spec)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The algebra structure induced
by the geometric projection is the canonical one on the tensor product. -/
theorem chartLift_structure :
    relStructure (structureOver Y k) (Scheme.AffineEtale.mk (chartLift Y k U)) =
      CommRingCat.ofHom (algebraMap k T) := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [relStructure, Quiver.Hom.op_unop, Functor.map_preimage]
  exact pullback.lift_snd _ _ _

variable {U} {V : Y.obj.AffineEtale}

/-- Tensor the ring map of an affine chart morphism with the identity. -/
@[expose] def chartTensorMap (g : U ⟶ V) :
    CommRingCat.of (k ⊗[ℤ] V.left.unop) ⟶ CommRingCat.of (k ⊗[ℤ] U.left.unop) :=
  CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id k k) g.left.unop.hom.toIntAlgHom).toRingHom

/-- The lifted morphism lies over the new base scheme. -/
theorem chartLift_naturality (g : U ⟶ V) :
    Spec.map (chartTensorMap Y k g) ≫ chartLift Y k V = chartLift Y k U := by
  unfold chartLift
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc]
    have e : CommRingCat.ofHom («S» := k ⊗[ℤ] V.left.unop)
        Algebra.TensorProduct.includeRight.toRingHom ≫ chartTensorMap Y k g =
        g.left.unop ≫ CommRingCat.ofHom («S» := k ⊗[ℤ] U.left.unop)
          Algebra.TensorProduct.includeRight.toRingHom := by
      ext a
      rfl
    rw [← Spec.map_comp, e, Spec.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) g.w
  · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact (Algebra.TensorProduct.map (AlgHom.id k k) g.left.unop.hom.toIntAlgHom).commutes a

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Cartesian base change on affine étale charts. -/
@[expose] def chartBaseChange : Y.obj.AffineEtale ⥤ (schemeOver Y k).AffineEtale where
  obj U := Scheme.AffineEtale.mk (chartLift Y k U)
  map g := MorphismProperty.CostructuredArrow.homMk (chartTensorMap Y k g).op trivial
    (chartLift_naturality Y k g)
  map_id U := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    exact congrArg (fun f => CommRingCat.ofHom f.hom.hom.toRingHom)
      ((scalarExtension k).map_id ((Descent.chartRings Y).obj (op U)))
  map_comp {U V W} g h := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    exact congrArg (fun f => CommRingCat.ofHom f.hom.hom.toRingHom)
      ((scalarExtension k).map_comp ((Descent.chartRings Y).map h.op)
        ((Descent.chartRings Y).map g.op))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The natural identification
of the two chart algebras, including their maps from the new base. -/
@[expose] def chartAlgebraIso :
    Descent.chartRings Y ⋙ scalarExtension k ≅
      (chartBaseChange Y k).op ⋙ relChartRings (structureOver Y k) :=
  NatIso.ofComponents (fun U => by
    let Z := (chartBaseChange Y k).obj U.unop
    letI : Algebra k Z.left.unop := (relStructure (structureOver Y k) Z).hom.toAlgebra
    let e : (k ⊗[ℤ] U.unop.left.unop) ≃ₐ[k] Z.left.unop :=
      AlgEquiv.ofCommutes (RingEquiv.refl (k ⊗[ℤ] U.unop.left.unop)) (fun r =>
        congrArg (fun φ => φ.hom r) (chartLift_structure Y k U.unop).symm)
    exact (smoothAlgebras k).isoMk (CommAlgCat.isoMk e)) (by
        intro U V g
        apply ObjectProperty.hom_ext
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun _ => rfl)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. On the affine basis the
comparison is natural in every chart and is a cochain isomorphism. -/
@[expose] def chartDeRhamIso :
    Descent.chartComplex Y (deRham ⋙ B[algebraMap ℤ k]) ≅
      (((Functor.whiskeringLeft _ _ (ModuleCat.{0} k)).obj (chartBaseChange Y k).op
        ).mapHomologicalComplex (.up ℕ)).obj (relativeForms Y k) := by
  let e : Descent.chartRings Y ⋙ deRham ⋙ B[algebraMap ℤ k] ≅
      (chartBaseChange Y k).op ⋙ relChartRings (structureOver Y k) ⋙ relDeRham k :=
    Functor.isoWhiskerLeft (Descent.chartRings Y) (formsOverIso k) ≪≫
      Functor.isoWhiskerRight (chartAlgebraIso Y k) (relDeRham k)
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => Functor.isoWhiskerRight e (HomologicalComplex.eval _ _ i)) ?_
  intro i j _
  apply NatTrans.ext
  funext U
  exact (e.hom.app U).comm i j

end Geometry
open Stacks.EtaleCohomology

section Push
variable (Y : SmSch) (k : Type) [CommRing k]
local notation "Z" => schemeOver Y k
local notation "p" => projection Y k
local notation "u" => smallEtaleBaseChange (projection Y k)
local notation "sp" X:arg => Scheme.AffineEtale.Spec X
local notation "N" => ComplexShape.up ℕ

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The tensor-product charts
compute the actual base-change functor on the small étale site. -/
@[expose] def chartCartesian :
    chartBaseChange Y k ⋙ sp Z ≅ sp Y.obj ⋙ u := by
  refine NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk
    (chartLift_isPullback Y k U).isoPullback
    (chartLift_isPullback Y k U).isoPullback_hom_snd) ?_
  intro U V g
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (chartTensorMap Y k g) ≫ (chartLift_isPullback Y k V).isoPullback.hom =
    (chartLift_isPullback Y k U).isoPullback.hom ≫
      pullback.lift (pullback.fst U.hom p ≫ Spec.map g.left.unop) (pullback.snd U.hom p) _
  apply pullback.hom_ext
  · erw [Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc, pullback.lift_fst,
      ← Category.assoc, IsPullback.isoPullback_hom_fst, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  · erw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd, chartLift_naturality]

/-- Direct image on sheaves of modules for the projection of schemes. -/
@[expose] def directImage := (u).sheafPushforwardContinuous (ModuleCat.{0} k)
  Y.obj.smallEtaleTopology (Z).smallEtaleTopology

/-- Direct image is additive since restriction is computed objectwise. -/
instance directImageAdditive : (directImage Y k).Additive := ⟨by intros; rfl⟩

/-- Direct image preserves the evaluation at the terminal object. -/
@[expose] def directImageSections :
    directImage Y k ⋙ sectionsFunctor Y.obj k ≅ sectionsFunctor Z k := by
  let T := Scheme.Etale.mk (𝟙 Y.obj)
  let V := Scheme.Etale.mk (𝟙 Z)
  have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 Y.obj))
  have : IsIso V.hom := inferInstanceAs (IsIso (𝟙 Z))
  let e := (isTerminalSmallEtaleBaseChangeObj p (isTerminalOfIsIsoHom T)).uniqueUpToIso
    (isTerminalOfIsIsoHom V)
  exact NatIso.ofComponents (fun F => F.obj.mapIso e.symm.op)
    (fun {F G} g => (g.hom.naturality e.inv.op).symm)

end Push

section
open CategoryTheory Limits Opposite AlgebraicGeometry Scholze Scholze.GlobalFibre
open Scholze.Projectivity Masullo.ADIV Descent Descent.EtaleNerve KaehlerDifferential
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

section RelativeRows

variable (X : Scheme.{0})

private def fde322_rings : X.AffineEtaleᵒᵖ ⥤ CommRingCat.{0} where
  obj U := U.unop.left.unop
  map f := f.unop.left.unop

local notation "CR" => fde322_rings X

private theorem fde322_smallEtale_forget_continuous (S : Scheme.{0}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) := by
  have : RepresentablyFlat (Scheme.Etale.forget S) := flat_of_preservesFiniteLimits _
  apply Functor.isContinuous_iff_coverPreserving.mpr
  let : Category.{0} (MorphismProperty.Over @Etale ⊤ S) :=
    inferInstanceAs (Category S.Etale)
  have : MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have := Scheme.locallyCoverDense_of_le (P := @Etale) S le_rfl
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Full :=
    inferInstanceAs (Scheme.Etale.forget S).Full
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Faithful :=
    inferInstanceAs (Scheme.Etale.forget S).Faithful
  exact Functor.coverPreserving_restrictedTopology
    (MorphismProperty.Over.forget @Etale ⊤ S) (S.overGrothendieckTopology @Etale)

private def fde322_affineLinePoints (A : CommRingCat.{0}) :
    (Spec A ⟶ Spec (CommRingCat.of (Polynomial ℤ))) ≃ A :=
  Spec.homEquiv.trans
    { toFun := fun f => f.hom Polynomial.X
      invFun := fun a => CommRingCat.ofHom (Polynomial.aeval a).toRingHom
      left_inv := fun _ => CommRingCat.hom_ext
        (Polynomial.ringHom_ext' (Subsingleton.elim ..) (Polynomial.aeval_X _))
      right_inv := fun a => Polynomial.aeval_X a }

private theorem fde322_affineLinePoints_natural {A B : CommRingCat.{0}} (f : A ⟶ B)
    (g : Spec A ⟶ Spec (CommRingCat.of (Polynomial ℤ))) :
    fde322_affineLinePoints B (Spec.map f ≫ g) = f (fde322_affineLinePoints A g) := by
  change (Spec.preimage (Spec.map f ≫ g)).hom Polynomial.X =
    f.hom ((Spec.preimage g).hom Polynomial.X)
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

/-- Regular functions on the affine étale charts form a sheaf. They are represented
on schemes by the affine line and the étale topology is coarser than the fppf topology. -/
private theorem fde322_chartRings_isSheaf :
    Presieve.IsSheaf (Scheme.AffineEtale.topology X) (CR ⋙ forget CommRingCat) := by
  have h : Scheme.etaleTopology.{0} ≤ Scheme.fppfTopology := by
    apply Precoverage.toGrothendieck_mono
    exact Scheme.precoverage_mono (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
      fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  have : Scheme.etaleTopology.{0}.Subcanonical := .of_le h
  have := fde322_smallEtale_forget_continuous X
  let L := Spec (CommRingCat.of (Polynomial ℤ))
  have hL : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj L) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have h₁ := (Over.forget X).op_comp_isSheaf_of_isSheaf_type
    (Scheme.etaleTopology.over X) hL
  have h₂ := (Scheme.Etale.forget X).op_comp_isSheaf_of_isSheaf_type
    X.smallEtaleTopology h₁
  have h₃ := (Scheme.AffineEtale.Spec X).op_comp_isSheaf_of_isSheaf_type
    (Scheme.AffineEtale.topology X) h₂
  refine Presieve.isSheaf_iso _ ?_ h₃
  refine NatIso.ofComponents (fun U => (fde322_affineLinePoints U.unop.left.unop).toIso) ?_
  intro U V f
  ext g
  exact fde322_affineLinePoints_natural f.unop.left.unop g

/-- Glue maps from a fixed module pointwise. The size of the site can exceed
the universe of the sections, so we do this directly on each covering sieve. -/
private theorem fde322_moduleSheaf_of_elements {C : Type 1} [Category.{0} C]
    {R : Type} [CommRing R] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ ModuleCat.{0} R)
    (h : Presieve.IsSheaf J (P ⋙ forget (ModuleCat R))) :
    Presheaf.IsSheaf J P := by
  intro E X S hS s hs
  have H := h S hS
  let x (e : E) : Presieve.FamilyOfElements (P ⋙ forget (ModuleCat R)) S.arrows :=
    fun _ f hf => ModuleCat.Hom.hom (s f hf) e
  have hx (e : E) : (x e).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).2
    intro U V f g hf
    exact ConcreteCategory.congr_hom (hs.to_sieveCompatible f g hf) e
  let a (e : E) : P.obj (op X) := H.amalgamate (x e) (hx e)
  have ha {U : C} (f : U ⟶ X) (hf : S f) (e : E) :
      (P.map f.op).hom (a e) = (s f hf : E ⟶ P.obj _).hom e :=
    H.valid_glue (hx e) f hf
  let l : E →ₗ[R] P.obj (op X) :=
    { toFun := a
      map_add' := by
        intro y z
        apply H.isSeparatedFor.ext
        intro U f hf
        change (P.map f.op).hom (a (y + z)) = (P.map f.op).hom (a y + a z)
        simp only [map_add, ha f hf]
      map_smul' := by
        intro n y
        apply H.isSeparatedFor.ext
        intro U f hf
        change (P.map f.op).hom (a (n • y)) = (P.map f.op).hom ((RingHom.id R) n • a y)
        simp only [RingHom.id_apply, map_smul, ha f hf] }
  refine ⟨ModuleCat.ofHom l, ?_, ?_⟩
  · intro U f hf
    exact ModuleCat.hom_ext (LinearMap.ext (ha f hf))
  · intro b hb
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro e
    apply H.isSeparatedFor.ext
    intro U f hf
    exact (ConcreteCategory.congr_hom (hb f hf) e).trans (ha f hf e).symm

variable {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (q : ℕ)
local notation "Forms" V:arg => (⋀[relChartRing f V]^q (Ω[relChartRing f V⁄R]))
local notation "DR" => relChartComplex f (relDeRham R)

private def fde322_modules : PresheafOfModulesOfCommRing.{0} (CR) :=
  let P := (DR).X q ⋙ forget₂ (ModuleCat R) AddCommGrpCat
  let T := CR ⋙ forget₂ CommRingCat RingCat
  letI (U : X.AffineEtaleᵒᵖ) : Module (T.obj U) (P.obj U) :=
    inferInstanceAs (Module (relChartRing f U.unop) (Forms U.unop))
  PresheafOfModules.ofPresheaf (R := T) P (fun _ _ g =>
    relativePullback_smul ((relChartRings f).map g) q (relDeRhamMap_choice _))

private theorem fde322_cartesian {U V : X.AffineEtaleᵒᵖ} (g : U ⟶ V) :
    IsIso (chartPullback (CR) (fde322_modules X f q) g) := by
  let : Algebra U.unop.left.unop V.unop.left.unop := g.unop.left.unop.hom.toAlgebra
  have h : Etale ((Scheme.AffineEtale.Spec X).map g.unop).left := inferInstance
  have he := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.unop.left.unop)).mp h
  obtain ⟨e, eq⟩ := relativeForms_iso ((relChartRings f).map g) q he (relDeRhamMap_choice _)
  let M := fde322_modules X f q
  let : Module U.unop.left.unop (M.obj U) := inferInstanceAs (Module (relChartRing f U.unop) (Forms U.unop))
  have ee : ∀ z : V.unop.left.unop ⊗[U.unop.left.unop] M.obj U,
      chartPullback (CR) M g z = e.hom z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => erw [map_add, map_add, hx, hy]; rfl
    | tmul b ω =>
      have t := chartPullback_one_tmul (CR) M g ω
      rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at t
      erw [eq]
      exact (congrArg (chartPullback (CR) M g)
        (show b ⊗ₜ[U.unop.left.unop] ω = b • ((1 : V.unop.left.unop) ⊗ₜ[U.unop.left.unop] ω)
          by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])).trans
          ((map_smul (chartPullback (CR) M g).hom (show (CR).obj V from b) _).trans
            (congrArg (fun x : M.obj V => (show (CR).obj V from b) • x) t))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hb := (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
  exact (show Function.Bijective (fun z => (chartPullback (CR) M g) z) by
    rw [funext ee]
    exact hb)

private theorem fde322_projective (A : Type) [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] (n : ℕ) :
    Module.Finite A (⋀[A]^n Ω[A⁄R]) ∧ Module.Projective A (⋀[A]^n Ω[A⁄R]) := by
  have : Module.Projective A Ω[A⁄R] := Algebra.FormallySmooth.projective_kaehlerDifferential
  obtain ⟨d, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective A Ω[A⁄R]
  refine ⟨inferInstance, Module.Projective.of_split (exteriorPower.map n i)
    (exteriorPower.map n p) ?_⟩
  rw [← exteriorPower.map_comp, hi, exteriorPower.map_id]

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The affine presheaf of relative
forms on a smooth scheme already satisfies étale descent in each degree. -/
theorem relativeForms_isSheaf :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology X) ((DR).X q) := by
  have h : FiniteCartesian (CR) (fde322_modules X f q) := by
    refine ⟨fun U => ?_, fun g => fde322_cartesian X f q g⟩
    have : Algebra.Smooth R (relChartRing f U.unop) := relSmooth_chart f U.unop
    exact fde322_projective (R := R) (relChartRing f U.unop) q
  apply fde322_moduleSheaf_of_elements
  intro U S hS
  exact projective_sheafFor _ h S (fde322_chartRings_isSheaf X S hS)

end RelativeRows

section RelativeAcyclic

variable {X : Scheme.{0}} (U : X.AffineEtale)
local notation "A" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec A)
local notation "sp" => Scheme.AffineEtale.Spec (Spec A)
local notation "Ab" => (AddCommGrpCat : Type 1)

private def fde322_chartStructure (V : C) : A ⟶ V.left.unop :=
  (Scheme.Spec.preimage V.hom).unop

private theorem fde322_spec_chartStructure (V : C) : Spec.map (fde322_chartStructure U V) = V.hom :=
  Scheme.Spec.map_preimage V.hom

private theorem fde322_chartStructure_etale (V : C) : (fde322_chartStructure U V).hom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [fde322_spec_chartStructure]
  exact V.prop

private theorem fde322_chartStructure_comp {V W : C} (g : V ⟶ W) :
    fde322_chartStructure U W ≫ g.left.unop = fde322_chartStructure U V := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [op_comp, Functor.map_comp]
  change Scheme.Spec.map g.left ≫ Spec.map (fde322_chartStructure U W) = Spec.map (fde322_chartStructure U V)
  rw [fde322_spec_chartStructure, fde322_spec_chartStructure]
  exact g.w

private def fde322_toChart (V : C) : (chartCompose U).obj V ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (fde322_chartStructure U V).op trivial
    (congrArg (· ≫ U.hom) (fde322_spec_chartStructure U V))

private theorem fde322_toChart_comp {V W : C} (g : V ⟶ W) :
    (chartCompose U).map g ≫ fde322_toChart U W = fde322_toChart U V := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  exact congrArg Quiver.Hom.op (fde322_chartStructure_comp U g)

private def fde322_structureIso (V : C) :
    qcEtaleSpec (fde322_chartStructure_etale U V) ≅ (sp).obj V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = Spec.map (fde322_chartStructure U V)
    rw [Category.id_comp, fde322_spec_chartStructure])

private theorem fde322_structureIso_naturality {V W : C} (g : V ⟶ W) :
    qcEtaleSpecMap (fde322_chartStructure_etale U W) (fde322_chartStructure_etale U V) g.left.unop
      (fde322_chartStructure_comp U g) ≫ (fde322_structureIso U W).hom =
      (fde322_structureIso U V).hom ≫ (sp).map g := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id (Scheme.Spec.map g.left)).trans (Category.id_comp _).symm

private def fde322_tensorIso (M : ModuleCat.{0} A) (V : C) :
    letI := (fde322_chartStructure U V).hom.toAlgebra
    (qcEtaleSheaf M).obj.obj (op ((sp).obj V)) ≅ AddCommGrpCat.of (V.left.unop ⊗[A] M) :=
  (qcEtaleSheaf M).obj.mapIso (fde322_structureIso U V).op ≪≫
    qcEtaleSectionsIso M (fde322_chartStructure_etale U V)

private theorem fde322_paste {D : Type*} [Category* D] (S : Dᵒᵖ ⥤ Ab)
    {x y z w : D} {a b : Ab}
    {f : x ⟶ y} {l : z ⟶ x} {r : w ⟶ y} {g : z ⟶ w}
    (h : g ≫ r = l ≫ f) (s : S.obj (op w) ⟶ a) (t : S.obj (op z) ⟶ b) (u : a ⟶ b)
    (hh : S.map g.op ≫ t = s ≫ u) :
    S.map f.op ≫ S.map l.op ≫ t = (S.map r.op ≫ s) ≫ u := by
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← h, op_comp, Functor.map_comp,
    Category.assoc, hh, Category.assoc]

private theorem fde322_tensorIso_naturality (M : ModuleCat.{0} A) {V W : C} (g : V ⟶ W) :
    (qcEtaleSheaf M).obj.map ((sp).map g).op ≫ (fde322_tensorIso U M V).hom =
      (fde322_tensorIso U M W).hom ≫ qcEtaleTensorMap M g.left.unop (fde322_chartStructure_comp U g) := by
  exact fde322_paste (qcEtaleSheaf M).obj (fde322_structureIso_naturality U g)
    (qcEtaleSectionsIso M (fde322_chartStructure_etale U W)).hom
    (qcEtaleSectionsIso M (fde322_chartStructure_etale U V)).hom
    (qcEtaleTensorMap M g.left.unop (fde322_chartStructure_comp U g))
    (qcEtaleSectionsIso_naturality M (fde322_chartStructure_etale U W)
      (fde322_chartStructure_etale U V) g.left.unop (fde322_chartStructure_comp U g))

variable {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)
local notation "Forms" V:arg => (⋀[relChartRing f V]^n (Ω[relChartRing f V⁄R]))
private def fde322_coeff : ModuleCat.{0} A :=
  ModuleCat.of (relChartRing f U) (Forms U)

private def fde322_scale (V : X.AffineEtale) (b : V.left.unop) (x : Forms V) : Forms V :=
  (fun r : relChartRing f V => r • x) b

local notation "M" => fde322_coeff U f n
local notation "CR" => relChartRings f

private def fde322_pull {V W : X.AffineEtale} (g : V ⟶ W) :
    Forms W →ₗ[R] Forms V := relativePullback ((CR).map g.op) n

private theorem fde322_pull_comp {V W : X.AffineEtale} (g : V ⟶ W) (k : W ⟶ U) (ω : Forms U) :
    fde322_pull f n (g ≫ k) ω = fde322_pull f n g (fde322_pull f n k ω) :=
  ConcreteCategory.congr_hom (((relChartComplex f (relDeRham R)).X n).map_comp k.op g.op) ω

private theorem fde322_exists_tensorComparison
    (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) (V : C) :
    letI := (fde322_chartStructure U V).hom.toAlgebra
    ∃ e : AddCommGrpCat.of (V.left.unop ⊗[A] (M)) ≅ AddCommGrpCat.of (Forms ((chartCompose U).obj V)),
      ∀ (b : V.left.unop) (ω : M),
        e.hom (b ⊗ₜ[A] ω) = fde322_scale f n ((chartCompose U).obj V) b (fde322_pull f n (fde322_toChart U V) ω) :=
  relativeForms_iso ((CR).map (fde322_toChart U V).op) n (fde322_chartStructure_etale U V) (hmap _)

private theorem fde322_tensor_ext {D B : CommRingCat.{0}} (u : D ⟶ B)
    (N : ModuleCat.{0} D) {L : Ab}
    (i j : (letI := u.hom.toAlgebra; AddCommGrpCat.of (B ⊗[D] N)) ⟶ L)
    (h : letI := u.hom.toAlgebra
         ∀ (b : B) (ω : N), i (b ⊗ₜ[D] ω) = j (b ⊗ₜ[D] ω)) : i = j := by
  let := u.hom.toAlgebra
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul b ω => exact h b ω
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem fde322_pull_scale (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) {V W : X.AffineEtale} (g : V ⟶ W)
    (b : W.left.unop) (ω : Forms W) :
    fde322_pull f n g (fde322_scale f n W b ω) = fde322_scale f n V (g.left.unop b) (fde322_pull f n g ω) :=
  relativePullback_smul ((CR).map g.op) n (hmap _) b ω

local notation "AbForms" V:arg => AddCommGrpCat.of (Forms (Functor.obj (chartCompose U) V))
private def fde322_pullAb {V W : C} (g : V ⟶ W) :
    AbForms W ⟶ AbForms V :=
  AddCommGrpCat.ofHom (fde322_pull f n ((chartCompose U).map g)).toAddMonoidHom

private theorem fde322_tensorComparison_naturality (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) {V W : C} (g : V ⟶ W) :
    qcEtaleTensorMap (M) g.left.unop (fde322_chartStructure_comp U g) ≫
        (fde322_exists_tensorComparison U f n hmap V).choose.hom =
      (fde322_exists_tensorComparison U f n hmap W).choose.hom ≫ fde322_pullAb U f n g := by
  refine fde322_tensor_ext (fde322_chartStructure U W) (M) _ _ fun b ω => ?_
  let := (fde322_chartStructure U W).hom.toAlgebra
  let := (fde322_chartStructure U V).hom.toAlgebra
  let k := (chartCompose U).map g
  have h := (fde322_exists_tensorComparison U f n hmap V).choose_spec (g.left.unop b) ω
  refine h.trans ?_
  have he := congrArg (fde322_pull f n k) ((fde322_exists_tensorComparison U f n hmap W).choose_spec b ω)
  refine Eq.trans ?_ he.symm
  refine Eq.trans ?_ (fde322_pull_scale f n hmap k b (fde322_pull f n (fde322_toChart U W) ω)).symm
  exact congrArg (fde322_scale f n ((chartCompose U).obj V) (g.left.unop b))
    ((congrArg (fun a => fde322_pull f n a ω) (fde322_toChart_comp U g).symm).trans
      (fde322_pull_comp U f n k (fde322_toChart U W) ω))

local notation "res" => ModuleCat.restrictScalars (algebraMap ℤ R)
local notation "forgetZ" => forget₂ (ModuleCat ℤ : Type 1) Ab
local notation "K" => relChartComplex f (relDeRham R)

private def fde322_formsIso (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) :
    (sp).op ⋙ (qcEtaleSheaf (M)).obj ≅ (chartCompose U).op ⋙ (K).X n ⋙ res ⋙ forgetZ :=
  NatIso.ofComponents (fun V =>
    fde322_tensorIso U (M) V.unop ≪≫ (fde322_exists_tensorComparison U f n hmap V.unop).choose)
    (fun {V W} g => by
      change (qcEtaleSheaf (M)).obj.map ((sp).map g.unop).op ≫
          ((fde322_tensorIso U (M) W.unop).hom ≫ _) =
        ((fde322_tensorIso U (M) V.unop).hom ≫ _) ≫ fde322_pullAb U f n g.unop
      rw [← Category.assoc, fde322_tensorIso_naturality, Category.assoc, Category.assoc,
        fde322_tensorComparison_naturality U f n hmap])

local notation "F" => Functor.obj (sheafify X R) (HomologicalComplex.X (K) n)
local notation "T" => Functor.obj (Scheme.AffineEtale.Spec X) U
local notation "Forget" => (res ⋙ forgetZ)
local notation "Fa" => Functor.obj (sheafCompose X.smallEtaleTopology Forget) F

/-- The actual sheafification unit is invertible on each row. -/
theorem relativeForms_unit :
    IsIso (((sheafificationAdjunction (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)).comp
      (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).toAdjunction).unit.app ((K).X n)) := by
  let e := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)
  let a := sheafificationAdjunction (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)
  let P := (K).X n
  have : IsIso (a.unit.app P) := isIso_toSheafify _ (relativeForms_isSheaf X f n)
  change IsIso (a.unit.app P ≫ (sheafToPresheaf _ _).map (e.unitIso.hom.app
    ((presheafToSheaf _ _).obj P)))
  infer_instance

private def fde322_slice :
    (EtaleSlice.restrict T).obj Fa ≅ qcEtaleSheaf (M) := by
  let L := (Scheme.AffineEtale.sheafEquiv (Spec A) Ab).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology (Spec A)) Ab
  let e := @asIso _ _ _ _ _ (relativeForms_unit f n)
  exact L.preimageIso ((Functor.isoWhiskerLeft (chartCompose U).op
    (Functor.isoWhiskerRight e.symm Forget)) ≪≫
    (fde322_formsIso U f n (fun g => relDeRhamMap_choice g)).symm)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. On every affine étale chart of a
smooth scheme the higher étale cohomology of each sheaf of relative forms vanishes. -/
theorem relativeForms_acyclic (i : ℕ) (hi : 0 < i) :
    IsZero (Sheaf.H'.{0} Fa i T) :=
  EtaleSlice.isZero_H'_of_restrictIso T Fa (fde322_slice U f n) i
    (isZero_qcEtaleSheaf_H' (M) (Scheme.Etale.mk (𝟙 (Spec A)))
      (hU := inferInstanceAs (IsAffine (Spec A))) i hi)

end RelativeAcyclic

end

section
open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Sites.LowerShriek
variable (X : Scheme.{0})
local notation "sp" => Scheme.AffineEtale.Spec X
local notation "toSch" => (Scheme.Etale.forget X ⋙ Over.forget X)

private def fde322_ringProj : X.AffineEtale ⥤ CommRingCat.{0}ᵒᵖ where
  obj U := U.left
  map f := f.left

@[instance_reducible] private def fde322_creates {J : Type} [SmallCategory J]
    [HasLimitsOfShape J X.Etale] [PreservesLimitsOfShape J toSch] (D : J ⥤ X.AffineEtale) :
    CreatesLimit D (sp) := by
  let L := limit (D ⋙ sp)
  let R := limit (D ⋙ fde322_ringProj X)
  let e : Spec R.unop ≅ L.left := preservesLimitIso Scheme.Spec (D ⋙ fde322_ringProj X) ≪≫
    (preservesLimitIso toSch (D ⋙ sp)).symm
  have : Etale L.hom := L.prop
  have : Etale (e.hom ≫ L.hom) := inferInstance
  exact createsLimitOfFullyFaithfulOfIso (Scheme.AffineEtale.mk (e.hom ≫ L.hom))
    (MorphismProperty.Over.isoMk e rfl)

private theorem fde322_preserves {J : Type} [SmallCategory J]
    [HasLimitsOfShape J X.Etale] [PreservesLimitsOfShape J toSch] : PreservesLimitsOfShape J (sp) := by
  constructor
  intro D
  let := fde322_creates X D
  infer_instance

private local instance fde322_colimits {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [EssentiallySmall.{0} C] (u : C ⥤ D) (Y : D) (k : Type) [CommRing k] :
    HasColimitsOfShape (CostructuredArrow u Y) (ModuleCat.{0} k) :=
  hasColimitsOfShape_of_essentiallySmall.{0} _ _

private theorem fde322_lan {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [EssentiallySmall.{0} C] (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u] (k : Type) [CommRing k] :
    PreservesFiniteLimits (u.op.lan : (Cᵒᵖ ⥤ ModuleCat.{0} k) ⥤ (Dᵒᵖ ⥤ ModuleCat.{0} k)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro Y
  let e := equivSmallModel.{0} (StructuredArrow Y.unop u)ᵒᵖ
  have h := structuredArrow_op_span_and_parallelPair_completion u Y.unop
  have : HasExactColimitsOfShape (SmallModel.{0} (StructuredArrow Y.unop u)ᵒᵖ) (ModuleCat.{0} k) :=
    hasExactColimitsOfShape_of_span_and_coequalizer (hasSpanCocone_of_equivalence e h.1)
      (hasCoequalizingHom_of_equivalence e h.2)
  have : HasExactColimitsOfShape (CostructuredArrow u.op Y) (ModuleCat.{0} k) :=
    HasExactColimitsOfShape.of_domain_equivalence _
      (e.symm.trans (structuredArrowOpEquivalence u Y.unop))
  exact preservesLimitsOfShape_of_natIso (Stacks.Sites.LowerShriek.lanEvaluationIsoColim _ _ _).symm

private theorem fde322_mono {A B : Type*} [Category* A] [Category* B] (e : A ≌ B) :
    e.inverse.PreservesMonomorphisms := by infer_instance

/-- Direct image on the small étale sites preserves injective module sheaves. -/
theorem etalePushforward_injective {Z : Scheme.{0}} (p : Z ⟶ X) (k : Type) [CommRing k]
    (I : Sheaf Z.smallEtaleTopology (ModuleCat.{0} k)) [Injective I] :
    Injective (((smallEtaleBaseChange p).sheafPushforwardContinuous (ModuleCat.{0} k)
      X.smallEtaleTopology Z.smallEtaleTopology).obj I) := by
  have : HasEqualizers X.AffineEtale := by
    constructor
    intro D
    let := fde322_creates X D
    exact hasLimit_of_created D (sp)
  have := fde322_preserves X (J := WalkingCospan)
  have := fde322_preserves X (J := WalkingParallelPair)
  let u := sp ⋙ smallEtaleBaseChange p
  have := fde322_lan u k
  have := fde322_mono (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} k))
  apply (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} k)).inverse.injective_of_map_injective
  apply (sheafToPresheaf _ _).injective_of_map_injective
  exact (u.op.lanAdjunction (ModuleCat.{0} k)).map_injective _
    ((sheafificationAdjunction _ _).map_injective I inferInstance)

attribute [local instance] HasDerivedCategory.standard
open HomologicalComplex
section Derive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
local notation "N" => ComplexShape.up ℕ
local notation "emb" => ComplexShape.embeddingUpNat

private theorem fde322_resolution {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [EnoughInjectives C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {K I : CochainComplex C ℕ} (i : K ⟶ I) [QuasiIso i] [∀ j, Injective (I.X j)]
    (h : ∀ n, G.rightAcyclic (K.X n)) : QuasiIso ((G.mapHomologicalComplex N).map i) := by
  have hc : ∀ j, G.rightAcyclic ((K.extend emb).X j) := by
    intro j
    by_cases hj : ∃ n, (emb).f n = j
    · obtain ⟨n, hn⟩ := hj
      rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
      exact fun r hr => ((Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat G _).mp
        (h n) r hr).of_iso ((G.rightDerived r).mapIso (K.extendXIso emb hn))
    · have := (K.isZero_extend_X emb j (not_exists.mp hj)).injective
      exact G.rightAcyclic_of_injective _
  have := G.quasiIso_mapHomologicalComplex_of_rightAcyclic (extendMap i emb)
    ⟨0, by infer_instance⟩ ⟨0, by infer_instance⟩ hc (fun j => G.rightAcyclic_of_injective _)
  apply (quasiIso_extendMap_iff _ emb).mp
  rw [← quasiIso_iff_comp_left (mapHomologicalComplexExtendIso G K emb).inv,
    ← mapHomologicalComplexExtendIso_inv_naturality]
  infer_instance

local notation "J" => X.smallEtaleTopology
local notation "M" k:arg => (ModuleCat k : Type 1)
local notation "rZ" k:arg => (ModuleCat.restrictScalars (algebraMap ℤ k) : M k ⥤ M ℤ)
local notation "abZ" => (forget₂ (M ℤ) (AddCommGrpCat : Type 1))

private theorem fde322_acyclic {k : Type} [CommRing k] [Module.Flat ℤ k] (T : X.Etale)
    (F : Sheaf J (M k))
    (h : ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'.{0}
      ((sheafCompose J (rZ k ⋙ abZ)).obj F) n T)) :
    ((sheafToPresheaf J (M k) ⋙ (evaluation _ _).obj (op T))).rightAcyclic F := by
  let U := rZ k
  let R := sheafCompose J U
  have : R.Additive := ⟨by intros; rfl⟩
  have : R.IsLeftAdjoint := by
    let e := asIso (sheafificationAdjunction J (M ℤ)).counit
    exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify J U)
      (Functor.isoWhiskerLeft R e ≪≫ Functor.rightUnitor _)
  have : R.PreservesInjectiveObjects := by
    have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} (algebraMap ℤ k)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have : (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{0,0,0}
        (algebraMap ℤ k))).PreservesMonomorphisms := by
      unfold Sheaf.composeAndSheafify
      infer_instance
    exact ⟨fun {I} hI => (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj
      (algebraMap ℤ k))).map_injective I hI⟩
  let G := (sheafToPresheaf J (M k) ⋙ (evaluation _ _).obj (op T))
  let I := injectiveResolution F
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj G n)
  let L := (G.mapHomologicalComplex N).obj I.cocomplex
  have e : (U ⋙ abZ).obj (L.homology n) ≅ _ :=
    (abZ).mapIso ((U.mapHomologicalComplexHomologyIso N n).symm.app L) ≪≫
      Descent.moduleResolutionHomologyIso (R.mapInjectiveResolution I) T n
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (U ⋙ abZ).map_injective
  exact ((h n hn).of_iso e).eq_of_src _ _

end Derive

end

section Bridge
local notation "N" => ComplexShape.up ℕ
local notation "M" k:arg => (ModuleCat k : Type 1)
local notation "ch" X:arg k:arg => Equivalence.inverse (Scheme.AffineEtale.sheafEquiv X (M k)) ⋙
  sheafToPresheaf (Scheme.AffineEtale.topology X) (M k)
local notation "adj" X:arg k:arg =>
  (Adjunction.comp (sheafificationAdjunction (Scheme.AffineEtale.topology X) (M k))
    (Equivalence.toAdjunction (Scheme.AffineEtale.sheafEquiv X (M k))))
local notation "Cmap" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℕ)

/-- Apply sheafification to a comparison on the basis and use the counit. -/
@[expose] def sheafIsoOfBasis {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [R.Additive] [R.Full] [R.Faithful] (a : L ⊣ R)
    {P : CochainComplex C ℕ} {I : CochainComplex D ℕ}
    (e : P ≅ (Cmap R).obj I) : (Cmap L).obj P ≅ I :=
  (Cmap L).mapIso e ≪≫ asIso ((a.mapHomologicalComplexAdjunction N).counit.app I)

private theorem fde322_add {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (e : C ≌ D) : e.functor.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.functor
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction to the affine basis is additive. -/
theorem chartRestriction_additive (X : Scheme.{0}) (k : Type) [CommRing k] : (ch X k).Additive := by
  have : (Scheme.AffineEtale.sheafEquiv X (M k)).inverse.Additive :=
    fde322_add (Scheme.AffineEtale.sheafEquiv X (M k)).symm
  infer_instance

variable (Y : SmSch) (k : Type) [CommRing k]
local notation "Z" => schemeOver Y k
local notation "P" => directImage Y k
local notation "Ω" => deRhamSheafBaseChange Y k
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ (M k)) (Functor.op (chartBaseChange Y k))

/-- Identify restriction of a direct image with evaluation on the tensor-product charts. -/
@[expose] def restrictionDirectImageIso (K : CochainComplex (Sheaf (Z).smallEtaleTopology (M k)) ℕ) :
    (Cmap pull).obj ((Cmap (relRestrictCharts Z k)).obj K) ≅
      (Cmap (relRestrictCharts Y.obj k)).obj ((Cmap P).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n =>
    Functor.isoWhiskerRight (NatIso.op (chartCartesian Y k)).symm (K.X n).obj) ?_
  intro i j _
  apply NatTrans.ext
  funext U
  exact ((K.d i j).hom.naturality ((chartCartesian Y k).inv.app U.unop).op)

/-- The unit on forms is a cochain isomorphism before taking derived sections. -/
@[expose] def relativeFormsUnitIso : relativeForms Y k ≅
    (Cmap (relRestrictCharts Z k)).obj Ω := by
  have := chartRestriction_additive Z k
  let a : sheafify Z k ⊣ ch Z k := adj Z k
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => @asIso _ _ _ _ _ (relativeForms_unit (structureOver Y k) n)) ?_
  intro i j _
  exact (a.unit.naturality ((relativeForms Y k).d i j)).symm

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The sheafified diagram on Y is
the direct image of the complex of differential forms on its base change. -/
@[expose] def directImageFormsIso :
    (Cmap (sheafify Y.obj k)).obj (Descent.chartComplex Y (deRham ⋙ B[algebraMap ℤ k])) ≅
      (Cmap P).obj Ω := by
  have := chartRestriction_additive Y.obj k
  exact sheafIsoOfBasis (L := sheafify Y.obj k) (adj Y.obj k) (chartDeRhamIso Y k ≪≫
    (Cmap pull).mapIso (relativeFormsUnitIso Y k) ≪≫ restrictionDirectImageIso Y k Ω)

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem fde322_sheafQi {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [R.Additive] [R.Full] [R.Faithful] [L.PreservesHomology] (a : L ⊣ R)
    {I I' : CochainComplex D ℕ} (f : I ⟶ I') (h : QuasiIso ((Cmap R).map f)) :
    QuasiIso f := by
  let b := a.mapHomologicalComplexAdjunction N
  have e := b.counit.naturality f
  rw [Functor.id_map] at e
  rw [← quasiIso_iff_comp_left (b.counit.app I), ← e,
    quasiIso_iff_comp_right]
  exact quasiIso_map_of_preservesHomology ((Cmap R).map f) L

private theorem fde322_onCharts [Module.Flat ℤ k]
    {I : CochainComplex (Sheaf (Z).smallEtaleTopology (M k)) ℕ} (i : Ω ⟶ I)
    [QuasiIso i] [∀ j, Injective (I.X j)] :
    QuasiIso ((Cmap pull).map ((Cmap (relRestrictCharts Z k)).map i)) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro T
  let U := (chartBaseChange Y k).obj T.unop
  let W := (Scheme.AffineEtale.Spec Z).obj U
  let G := sheafToPresheaf (Z).smallEtaleTopology (M k) ⋙ (evaluation _ _).obj (op W)
  exact fde322_resolution G i (fun n => fde322_acyclic Z W ((Ω).X n)
    (relativeForms_acyclic U (structureOver Y k) n))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Pushing an injective resolution of
the de Rham complex down to Y still resolves the underived direct image. -/
theorem directImage_resolution [Module.Flat ℤ k]
    {I : CochainComplex (Sheaf (Z).smallEtaleTopology (M k)) ℕ} (i : Ω ⟶ I)
    [QuasiIso i] [∀ j, Injective (I.X j)] : QuasiIso ((Cmap P).map i) := by
  have := chartRestriction_additive Y.obj k
  apply fde322_sheafQi (L := sheafify Y.obj k) (adj Y.obj k)
  let f := (Cmap pull).map ((Cmap (relRestrictCharts Z k)).map i)
  let g := (Cmap (relRestrictCharts Y.obj k)).map ((Cmap P).map i)
  have e : (restrictionDirectImageIso Y k Ω).hom ≫ g = f ≫ (restrictionDirectImageIso Y k I).hom := by
    ext n : 1
    apply NatTrans.ext
    funext U
    exact (i.f n).hom.naturality ((chartCartesian Y k).inv.app U.unop).op
  change QuasiIso g
  rw [← quasiIso_iff_comp_left (restrictionDirectImageIso Y k Ω).hom, e, quasiIso_iff_comp_right]
  exact fde322_onCharts Y k i

/-- Compute bounded-below derived sections using the displayed injective resolution. -/
@[expose] def sectionsResolutionIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (G : C ⥤ D) [G.Additive] {K I : CochainComplex C ℕ}
    (i : K ⟶ I) [QuasiIso i] [∀ n, Injective (I.X n)] :
    (bounded C ⋙ DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι).obj K ≅
      DerivedCategory.Q.obj (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat) := by
  have := bounded_iso i
  have := unit_iso G I
  exact (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapIso
    (asIso (DerivedCategory.Plus.Q.map ((bounded C).map i))) ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso
      (G.rightDerivedFunctorPlusUnit.app ((bounded C).obj I))).symm ≪≫
    DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso G I ComplexShape.embeddingUpNat).symm

/-- The comparison computed using a specified resolution of the relative forms. -/
@[expose] def deRhamResolutionIso [Module.Flat ℤ k]
    {I : CochainComplex (Sheaf (Z).smallEtaleTopology (M k)) ℕ} (i : Ω ⟶ I)
    [QuasiIso i] [∀ j, Injective (I.X j)] :
    (diagramSections Y k).obj (deRham ⋙ B[algebraMap ℤ k]) ≅
      (bounded _ ⋙ DerivedCategory.Plus.Q ⋙ (sectionsFunctor Z k).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι).obj Ω := by
  have := directImage_resolution Y k i
  have : ∀ j, Injective (((Cmap P).obj I).X j) := fun j =>
    etalePushforward_injective Y.obj (projection Y k) k (I.X j)
  let a := (directImageFormsIso Y k).hom ≫ (Cmap P).map i
  have : QuasiIso a := by unfold a; infer_instance
  exact sectionsResolutionIso (sectionsFunctor Y.obj k) a ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).mapIso
      ((NatIso.mapHomologicalComplex (directImageSections Y k) N).app I) ≪≫
    (sectionsResolutionIso (sectionsFunctor Z k) i).symm

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The chart calculation computes
derived sections of the actual relative de Rham sheaf complex on the base change. -/
@[expose] def etaleHyper_deRham_iso_baseChange (m : ℕ) [NeZero m] :
    etaleHyper Y (deRham ⋙ B[algebraMap ℤ k[m]] ⋙ ComplexShape.embeddingUpNat.extendFunctor _) ≅
      deRhamHyperBaseChange Y m := by
  let h := (Scholze.GlobalFibre.exists_injective (deRhamSheafBaseChange Y k[m])).choose_spec
  have := h.choose_spec.1
  have := h.choose_spec.2
  exact (hyperExtend Y (deRham ⋙ B[algebraMap ℤ k[m]])).symm ≪≫ deRhamResolutionIso Y k[m] h.choose

end Bridge

section Comparisons
local notation "S" => Polynomial ℤ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The enlarged comparison on
the étale site terminates in geometric de Rham hypercohomology. -/
@[expose] def etaleDeRhamIsoEnlarged (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (Y : SmSch) :
    etaleHyper Y (completedLEtaEnlarged ν m hc ⋙ G[m]) ≅ deRhamHyperBaseChange Y m :=
  etaleHyperIsoEnlarged ν m hc Y ≪≫ etaleHyper_deRham_iso_baseChange Y m

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The original comparison at a
prime power, with the same geometric target. -/
@[expose] def etaleDeRhamIsoHabiro (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (Y : SmSch) (hm : IsPrimePow m) :
    etaleHyper Y (completedLEtaHabiro m hc ⋙ G[m]) ≅ deRhamHyperBaseChange Y m :=
  etaleHyperIsoHabiro ν m hc Y hm ≪≫ etaleHyper_deRham_iso_baseChange Y m

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The same strict arrows
induce both the unique affine comparison normalized by the cycle and symbol
formulas and the named geometric comparison on derived sections. The last
two clauses apply at prime powers. -/
theorem etaleDescent_deRham_complete (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (Y : SmSch) :
    let z := (enlargedZigzag ν m hc).val
    let e := Functor.whiskerRight (decalageUnitEnlarged ν m hc) G[m]
    let he := quasiIso_decalageUnitEnlarged ν m hc
    z.localize e he = (unique_enlargedFormula_all_m ν m hc).exists.choose ∧
    etaleDeRhamIsoEnlarged ν m hc Y =
      z.descend Y e he ≪≫ etaleHyper_deRham_iso_baseChange Y m ∧
    ∀ hm : IsPrimePow m,
      let w := habiroZigzag ν m hc hm
      let u := Functor.whiskerRight (decalageUnitHabiro m hc) G[m]
      let hu := quasiIso_decalageUnitHabiro m hm.one_lt hc
      w.localize u hu = (unique_habiroFormula ν m hc hm).exists.choose ∧
      etaleDeRhamIsoHabiro ν m hc Y hm =
        w.descend Y u hu ≪≫ etaleHyper_deRham_iso_baseChange Y m := by
  refine ⟨?_, rfl, fun hm => ⟨?_, rfl⟩⟩
  · change enlargedAffine ν m hc = _
    have h := unique_enlargedFormula_all_m ν m hc
    refine h.unique ⟨enlargedAffine_beta ν m hc, ?_⟩ h.exists.choose_spec
    intro e
    subst m
    have ec : c = qInt 1 := hc.elim id fun h => (Nat.lt_irrefl 1 h.1).elim
    subst c
    exact ⟨_, HEq.rfl, enlargedAffine_atOne ν⟩
  · have h := unique_habiroFormula ν m hc hm
    exact h.unique (habiroAffine_beta ν m hc hm) h.exists.choose_spec

local notation "line" => Descent.affineBase polynomialLine
local notation "H⁰" => DerivedCategory.homologyFunctor _ 0

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. On the base-changed affine
line the class of one survives in degree zero. -/
theorem deRhamHyper_line_nonzero (m : ℕ) [NeZero m] :
    ¬ IsZero ((H⁰).obj (deRhamHyperBaseChange line m)) := by
  have : Nontrivial polynomialLine.obj := inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) ℤ))
  exact fun h => etaleHyper_forms_nonzero polynomialLine m
    (h.of_iso ((H⁰).mapIso (etaleHyper_deRham_iso_baseChange line m)))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Joint nonvanishing at the
classical and first prime-power examples. -/
theorem deRhamHyper_line_witness :
    (1 : k[1]) ≠ 0 ∧ (1 : k[2]) ≠ 0 ∧
    ¬ IsZero ((H⁰).obj (deRhamHyperBaseChange line 1)) ∧
    ¬ IsZero ((H⁰).obj (deRhamHyperBaseChange line 2)) :=
  ⟨one_ne_zero, one_ne_zero, deRhamHyper_line_nonzero 1, deRhamHyper_line_nonzero 2⟩

end Comparisons

end Masullo.ADII.Hab.FunctorialDecalage
