module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Chart
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Maps

/-!
# Natural comparison for the ambient forms of a mixed chart

Complete II.3.5.2.2, pp. 189–190. `iso` identifies the ordinary limit
for `T` with the Stacks de Rham complex. We give the maps for compatible
sections, including changes of precision, and for étale restrictions
at a fixed section. All maps on forms are determined by the formulas
on families of words.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientForms

open AlgebraicGeometry CategoryTheory Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift CrisNerve VerticalForms

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

attribute [local instance] CrisNerve.finiteType
attribute [local instance] ambientSmooth

section Change

variable {M M₁ : MixedChart g f} {a a₁ : SimplexCategory} {n n₁ : ℕ+}
  (e : M ⟶ M₁) (θ : a ⟶ a₁) (s : ChartSection M.base a.len n)
  (s₁ : ChartSection M₁.base a₁.len n₁)

local notation "Dn" => truncation (baseEnvelope M.base a.len) n
local notation "Dm" => truncation (baseEnvelope M₁.base a₁.len) n₁
local notation "Z" => ambientObject M a n s
local notation "W" => ambientObject M₁ a₁ n₁ s₁
local notation "σ(" i ")" => DPMorphism.toRingHom (baseTruncationMap (MixedChart.Hom.base e) θ i)
local notation "q(" i "," h ")" => DPMorphism.toRingHom (chartAmbientMap e θ i s s₁ h)

/-- Paper: Complete II.3.5.2.2, pp. 189–190. A mixed chart change with
a simultaneous decrease in precision, acting on the completed forms. -/
@[expose] def change (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    L (T M a n s) ⟶ (restrict σ(hn)).obj (L (T M₁ a₁ n₁ s₁)) :=
  limitMap (extended M a n s) (bound M a n s) (extended M₁ a₁ n₁ s₁) (bound M₁ a₁ n₁ s₁)
    σ(hn) q(hn,h) (chartAmbientMap_structure e θ hn s s₁ h)

/-- The comparison intertwines change of charts with ordinary de Rham pullback. -/
theorem change_natural (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    change e θ s s₁ hn h ≫ (restrict σ(hn)).map (iso M₁ a₁ n₁ s₁).hom =
      (iso M a n s).hom ≫ pull (B := (Z).B) (C := (W).B)
        σ(hn) q(hn,h) (chartAmbientMap_structure e θ hn s s₁ h) :=
  naturality (extended M a n s) (bound M a n s) (extended M₁ a₁ n₁ s₁) (bound M₁ a₁ n₁ s₁)
    σ(hn) q(hn,h) (chartAmbientMap_structure e θ hn s s₁ h)

theorem change_apply (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    {k : ℕ} (m : (Z).B) (w : Fin k → (Z).B) :
    (change e θ s s₁ hn h).f k (family M a n s m w) =
      family M₁ a₁ n₁ s₁ (q(hn,h) m) (q(hn,h) ∘ w) :=
  limitMap_apply (extended M a n s) (bound M a n s) (extended M₁ a₁ n₁ s₁)
    (bound M₁ a₁ n₁ s₁) σ(hn) q(hn,h) (chartAmbientMap_structure e θ hn s s₁ h) m w

theorem change_zero (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (x : (L (T M a n s)).X 0) :
    (degreeZero M₁ a₁ n₁ s₁).hom ((change e θ s s₁ hn h).f 0 x) =
      q(hn,h) ((degreeZero M a n s).hom x) :=
  limitMap_zero (extended M a n s) (bound M a n s) (extended M₁ a₁ n₁ s₁)
    (bound M₁ a₁ n₁ s₁) σ(hn) q(hn,h) (chartAmbientMap_structure e θ hn s s₁ h) x

/-- The substitution of labels in the one-block presentation. -/
@[expose] def label (v : M.fibre.V) : M₁.fibre.V := ⟨e.pull v.val, e.labels _ v.property⟩

theorem change_parameter (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) (v : M.fibre.V) :
    q(hn,h) (parameter M a n s v) = parameter M₁ a₁ n₁ s₁ (label e v) :=
  RingHom.congr_fun (chartAmbientMap_fibre e θ hn s s₁ h) v.val

/-- The substitution of coefficients and labels, as a map of polynomial rings. -/
@[expose] def substitute (hn : n₁ ≤ n) :
    MvPolynomial M.fibre.V Dn →+* MvPolynomial M₁.fibre.V Dm :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ(hn)) (MvPolynomial.X ∘ label e)

/-- Evaluation commutes with the mixed substitution on every polynomial. -/
theorem change_evaluate (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) (p : MvPolynomial M.fibre.V Dn) :
    q(hn,h) (evaluate M a n s p) = evaluate M₁ a₁ n₁ s₁ (substitute e θ hn p) := by
  have he : (q(hn,h)).comp (evaluate M a n s).toRingHom =
      (evaluate M₁ a₁ n₁ s₁).toRingHom.comp (substitute e θ hn) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun v ↦ ?_)
    · exact (congrArg q(hn,h) ((evaluate M a n s).commutes c)).trans
        ((RingHom.congr_fun (chartAmbientMap_structure e θ hn s s₁ h) c).trans
          ((congrArg (evaluate M₁ a₁ n₁ s₁) (MvPolynomial.eval₂Hom_C
            (MvPolynomial.C.comp σ(hn)) (MvPolynomial.X ∘ label e) c)).trans
            ((evaluate M₁ a₁ n₁ s₁).commutes (σ(hn) c))).symm)
    · exact (congrArg q(hn,h) (evaluate_apply M a n s v)).trans
        ((change_parameter e θ s s₁ hn h v).trans
          ((congrArg (evaluate M₁ a₁ n₁ s₁) (MvPolynomial.eval₂Hom_X'
            (MvPolynomial.C.comp σ(hn)) (MvPolynomial.X ∘ label e) v)).trans
            (evaluate_apply M₁ a₁ n₁ s₁ (label e v))).symm)
  exact RingHom.congr_fun he p

/-- The chart change sends words in the chosen parameters to the corresponding
words in the target parameters. -/
theorem change_labels (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    {k : ℕ} (m : (Z).B) (w : Fin k → M.fibre.V) :
    (change e θ s s₁ hn h).f k (family M a n s m (parameter M a n s ∘ w)) =
      family M₁ a₁ n₁ s₁ (q(hn,h) m) (parameter M₁ a₁ n₁ s₁ ∘ label e ∘ w) :=
  (change_apply e θ s s₁ hn h m _).trans
    (congrArg (family M₁ a₁ n₁ s₁ (q(hn,h) m))
      (funext fun j ↦ change_parameter e θ s s₁ hn h (w j)))

/-- The polynomial quasi-isomorphisms commute with pullback on every
compatible polynomial word, including the empty one. -/
theorem change_polynomial (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    {k : ℕ} (p : MvPolynomial M.fibre.V Dn) (w : Fin k → MvPolynomial M.fibre.V Dn) :
    (pull (B := (Z).B) (C := (W).B) σ(hn) q(hn,h)
      (chartAmbientMap_structure e θ hn s s₁ h)).f k
        ((polynomialForms M a n s).f k (parameterWord (polynomial M a n) p w)) =
    (polynomialForms M₁ a₁ n₁ s₁).f k (parameterWord (polynomial M₁ a₁ n₁)
      (substitute e θ hn p) (substitute e θ hn ∘ w)) := by
  refine Eq.trans ?_ (polynomialForms_apply M₁ a₁ n₁ s₁
    (substitute e θ hn p) (substitute e θ hn ∘ w)).symm
  rw [polynomialForms_apply]
  refine (pull_apply σ(hn) q(hn,h) (B := (Z).B) (C := (W).B)
    (chartAmbientMap_structure e θ hn s s₁ h) (evaluate M a n s p)
    (evaluate M a n s ∘ w)).trans ?_
  exact congrArg₂ (fun (m : (W).B) (u : Fin k → (W).B) ↦
    m • exteriorPower.ιMulti (W).B k (fun j ↦ KaehlerDifferential.D Dm (W).B (u j)))
    (change_evaluate e θ s s₁ hn h p) (funext fun j ↦ change_evaluate e θ s s₁ hn h (w j))

/-- Successive chart changes and precision restrictions agree with the composite. -/
theorem change_comp {M₂ : MixedChart g f} {a₂ : SimplexCategory} {n₂ : ℕ+}
    (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂) (s₂ : ChartSection M₂.base a₂.len n₂)
    (hn : n₁ ≤ n) (hm : n₂ ≤ n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (h₁ : s₂.hom.comp (baseChartMap e₁.base).toRingHom =
      (baseTruncationMap e₁.base θ₁ hm).toRingHom.comp s₁.hom)
    (h₂ : s₂.hom.comp (baseChartMap (e ≫ e₁).base).toRingHom =
      (baseTruncationMap (e ≫ e₁).base (θ ≫ θ₁) (hm.trans hn)).toRingHom.comp s.hom)
    {k : ℕ} (x : (L (T M a n s)).X k) :
    (change e₁ θ₁ s₁ s₂ hm h₁).f k ((change e θ s s₁ hn h).f k x) =
      (change (e ≫ e₁) (θ ≫ θ₁) s s₂ (hm.trans hn) h₂).f k x :=
  limitMap_comp (extended M a n s) (bound M a n s) (extended M₁ a₁ n₁ s₁)
    (bound M₁ a₁ n₁ s₁) (extended M₂ a₂ n₂ s₂) (bound M₂ a₂ n₂ s₂)
    σ(hn) (baseTruncationMap e₁.base θ₁ hm).toRingHom
    (baseTruncationMap (e ≫ e₁).base (θ ≫ θ₁) (hm.trans hn)).toRingHom
    q(hn,h) (chartAmbientMap e₁ θ₁ hm s₁ s₂ h₁).toRingHom
    (chartAmbientMap (e ≫ e₁) (θ ≫ θ₁) (hm.trans hn) s s₂ h₂).toRingHom
    (chartAmbientMap_structure e θ hn s s₁ h) (chartAmbientMap_structure e₁ θ₁ hm s₁ s₂ h₁)
    (chartAmbientMap_structure (e ≫ e₁) (θ ≫ θ₁) (hm.trans hn) s s₂ h₂)
    (congrArg DPMorphism.toRingHom (baseTruncationMap_comp e.base θ hn e₁.base θ₁ hm))
    (congrArg DPMorphism.toRingHom (chartAmbientMap_comp e θ hn e₁ θ₁ hm s s₁ s₂ h h₁ h₂)) x

end Change

section Precision

variable (M : MixedChart g f) (a : SimplexCategory) {n m : ℕ+}
  (s : ChartSection M.base a.len n)

/-- Paper: Complete II.3.5.2.2, p. 190. Restrict the section along the
transition of base rings. No independent choice at the lower order is needed. -/
@[expose] def reduce (h : m ≤ n) :
    L (T M a n s) ⟶ (restrict (baseTruncationMap (𝟙 M.base) (𝟙 a) h).toRingHom).obj
      (L (T M a m (s.change (𝟙 M.base) (𝟙 a) h))) :=
  change (𝟙 M) (𝟙 a) s _ h (s.change_comp (𝟙 M.base) (𝟙 a) h)

/-- Precision reduction preserves all chosen polynomial parameters. -/
theorem reduce_labels (h : m ≤ n) {k : ℕ} (v : M.fibre.V) (w : Fin k → M.fibre.V) :
    let t := s.change (𝟙 M.base) (𝟙 a) h
    (reduce M a s h).f k (family M a n s (parameter M a n s v) (parameter M a n s ∘ w)) =
      family M a m t (parameter M a m t v) (parameter M a m t ∘ w) := by
  intro t
  have hs := s.change_comp (𝟙 M.base) (𝟙 a) h
  exact (change_labels (𝟙 M) (𝟙 a) s t h hs (parameter M a n s v) w).trans
    (congrArg (fun b ↦ family M a m t b (parameter M a m t ∘ w))
      (change_parameter (𝟙 M) (𝟙 a) s t h hs v))

theorem identity_square :
    s.hom.comp (baseChartMap (𝟙 M.base)).toRingHom =
      (baseTruncationMap (𝟙 M.base) (𝟙 a) (le_refl n)).toRingHom.comp s.hom := by
  rw [baseTruncationMap_id]
  rfl

/-- The identity chart change acts as the identity on completed forms. -/
theorem change_id {k : ℕ} (x : (L (T M a n s)).X k) :
    (change (𝟙 M) (𝟙 a) s s (le_refl n) (identity_square M a s)).f k x = x := by
  let h := identity_square M a s
  have eq : (chartAmbientMap (𝟙 M) (𝟙 a) (le_refl n) s s h).toRingHom =
      RingHom.id (chartAmbient M a.len n s) := by
    refine ambient_hom_ext ?_ ?_
    · exact (chartAmbientMap_structure (𝟙 M) (𝟙 a) (le_refl n) s s h).trans
        (congrArg (fun u ↦ (chartAmbientStructure M a.len n s).toRingHom.comp u.toRingHom)
          (baseTruncationMap_id (C := M.base) (a := a) (n := n)))
    · exact chartAmbientMap_fibre (𝟙 M) (𝟙 a) (le_refl n) s s h
  let i := ModuleCat.restrictScalarsId'App
    (baseTruncationMap (𝟙 M.base) (𝟙 a) (le_refl n)).toRingHom
    (congrArg DPMorphism.toRingHom baseTruncationMap_id) ((L (T M a n s)).X k)
  suffices (change (𝟙 M) (𝟙 a) s s (le_refl n) h).f k = i.inv from
    ConcreteCategory.congr_hom this x
  apply limitWord_ext (extended M a n s) (bound M a n s)
  intro b w
  refine (change_apply (𝟙 M) (𝟙 a) s s (le_refl n) h b w).trans ?_
  rw [eq]
  rfl

end Precision

section Local

variable (C : Chart g) {W W₁ : Chart (fibreStructure f C)}
  (a : SimplexCategory) (n : ℕ+) (s : ChartSection C a.len n) (τ : W ⟶ W₁)

local notation "pair(" U ")" => (MixedChart.mk C U : MixedChart g f)
local notation "Dn" => truncation (baseEnvelope C a.len) n
local notation "Z(" U ")" => ambientObject pair(U) a n s
local notation "loc" => DPMorphism.toRingHom (chartAmbientLocal C a.len n s τ)

theorem localFiniteType : Algebra.FiniteType Dn (base pair(W) a n).R :=
  CrisNerve.finiteType pair(W) a n

theorem localSmooth : Algebra.Smooth Dn (Z(W)).B :=
  ambientSmooth pair(W) a n s

attribute [local instance] localFiniteType localSmooth

theorem local_square :
    (loc).comp (algebraMap Dn (Z(W)).B) =
      (algebraMap Dn (Z(W₁)).B).comp (RingHom.id Dn) :=
  ambientLocal_base s.hom (fibrePull C τ) (fibrePull_functions C τ)

/-- Paper: Complete II.3.5.2.2, p. 189. Restriction of completed forms along
an étale arrow of fibre charts at a fixed section. -/
@[expose] def localMap :
    L (T pair(W) a n s) ⟶ (restrict (RingHom.id Dn)).obj (L (T pair(W₁) a n s)) :=
  limitMap (extended pair(W) a n s) (bound pair(W) a n s)
    (extended pair(W₁) a n s) (bound pair(W₁) a n s)
    (RingHom.id Dn) loc (local_square C a n s τ)

theorem localMap_natural :
    localMap C a n s τ ≫ (restrict (RingHom.id Dn)).map (iso pair(W₁) a n s).hom =
      (iso pair(W) a n s).hom ≫ pull (B := (Z(W)).B) (C := (Z(W₁)).B)
        (RingHom.id Dn) loc (local_square C a n s τ) :=
  naturality (extended pair(W) a n s) (bound pair(W) a n s)
    (extended pair(W₁) a n s) (bound pair(W₁) a n s)
    (RingHom.id Dn) loc (local_square C a n s τ)

theorem localMap_apply {k : ℕ} (m : (Z(W)).B) (w : Fin k → (Z(W)).B) :
    (localMap C a n s τ).f k (family pair(W) a n s m w) =
      family pair(W₁) a n s (loc m) (loc ∘ w) :=
  limitMap_apply (extended pair(W) a n s) (bound pair(W) a n s)
    (extended pair(W₁) a n s) (bound pair(W₁) a n s)
    (RingHom.id Dn) loc (local_square C a n s τ) m w

theorem localMap_zero (x : (L (T pair(W) a n s)).X 0) :
    (degreeZero pair(W₁) a n s).hom ((localMap C a n s τ).f 0 x) =
      loc ((degreeZero pair(W) a n s).hom x) :=
  limitMap_zero (extended pair(W) a n s) (bound pair(W) a n s)
    (extended pair(W₁) a n s) (bound pair(W₁) a n s)
    (RingHom.id Dn) loc (local_square C a n s τ) x

theorem local_parameter (v : W.V) :
    loc (parameter pair(W) a n s v) =
      parameter pair(W₁) a n s (label ((fibreInclusion f C).map τ) v) :=
  RingHom.congr_fun (ambientLocal_fibre s.hom (fibrePull C τ) (fibrePull_functions C τ)) v.val

/-- Restricting an evaluated polynomial agrees with the substitution used by the nerve. -/
theorem local_evaluate (p : MvPolynomial W.V Dn) :
    loc (evaluate pair(W) a n s p) = evaluate pair(W₁) a n s (CrisNerve.rename a n τ p) := by
  let l : (T pair(W) a n s).P →ₐ[Dn] (T pair(W₁) a n s).P :=
    { __ := loc, commutes' := RingHom.congr_fun (local_square C a n s τ) }
  have he : l.comp (evaluate pair(W) a n s) =
      (evaluate pair(W₁) a n s).comp (CrisNerve.rename a n τ) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    exact (congrArg l (evaluate_apply pair(W) a n s v)).trans
      ((local_parameter C a n s τ v).trans
        ((congrArg (evaluate pair(W₁) a n s)
          (MvPolynomial.rename_X (R := Dn) (label ((fibreInclusion f C).map τ)) v)).trans
          (evaluate_apply pair(W₁) a n s _)).symm)
  exact AlgHom.congr_fun he p

/-- The fibre inclusion gives the same map as restriction at fixed base. -/
theorem change_local {k : ℕ} (x : (L (T pair(W) a n s)).X k) :
    (change ((fibreInclusion f C).map τ) (𝟙 a) s s (le_refl n)
      (identity_square pair(W) a s)).f k x = (localMap C a n s τ).f k x := by
  let e := (fibreInclusion f C).map τ
  let h := identity_square pair(W) a s
  have eq : (chartAmbientMap e (𝟙 a) (le_refl n) s s h).toRingHom = loc := by
    refine ambient_hom_ext ?_ ?_
    · exact (chartAmbientMap_structure e (𝟙 a) (le_refl n) s s h).trans
        ((congrArg (fun u ↦ (chartAmbientStructure pair(W₁) a.len n s).toRingHom.comp u.toRingHom)
          (baseTruncationMap_id (C := C) (a := a) (n := n))).trans (local_square C a n s τ).symm)
    · exact (chartAmbientMap_fibre e (𝟙 a) (le_refl n) s s h).trans
        (ambientLocal_fibre s.hom (fibrePull C τ) (fibrePull_functions C τ)).symm
  let i := ModuleCat.restrictScalarsCongr
    (f := (baseTruncationMap (𝟙 C) (𝟙 a) (le_refl n)).toRingHom) (g := RingHom.id Dn)
    (congrArg DPMorphism.toRingHom baseTruncationMap_id)
  suffices (change e (𝟙 a) s s (le_refl n) h).f k ≫ i.hom.app ((L (T pair(W₁) a n s)).X k) =
      (localMap C a n s τ).f k from ConcreteCategory.congr_hom this x
  apply limitWord_ext (extended pair(W) a n s) (bound pair(W) a n s)
  intro b w
  refine (change_apply e (𝟙 a) s s (le_refl n) h b w).trans ?_
  rw [eq]
  exact (localMap_apply C a n s τ b w).symm

/-- The identity restriction acts identically in every degree. -/
theorem localMap_id {k : ℕ} (x : (L (T pair(W) a n s)).X k) :
    (localMap C a n s (𝟙 W)).f k x = x := by
  let i := ModuleCat.restrictScalarsId'App (RingHom.id Dn) rfl ((L (T pair(W) a n s)).X k)
  suffices (localMap C a n s (𝟙 W)).f k = i.inv from ConcreteCategory.congr_hom this x
  apply limitWord_ext (extended pair(W) a n s) (bound pair(W) a n s)
  intro m w
  refine (localMap_apply C a n s (𝟙 W) m w).trans ?_
  rw [chartAmbientLocal_id]
  rfl

/-- Pullbacks along fibre charts compose on every completed form. -/
theorem localMap_comp {W₂ : Chart (fibreStructure f C)} (υ : W₁ ⟶ W₂)
    {k : ℕ} (x : (L (T pair(W) a n s)).X k) :
    (localMap C a n s υ).f k ((localMap C a n s τ).f k x) =
      (localMap C a n s (τ ≫ υ)).f k x :=
  limitMap_comp (extended pair(W) a n s) (bound pair(W) a n s)
    (extended pair(W₁) a n s) (bound pair(W₁) a n s)
    (extended pair(W₂) a n s) (bound pair(W₂) a n s)
    (RingHom.id Dn) (RingHom.id Dn) (RingHom.id Dn)
    loc (chartAmbientLocal C a.len n s υ).toRingHom
    (chartAmbientLocal C a.len n s (τ ≫ υ)).toRingHom
    (local_square C a n s τ) (local_square C a n s υ) (local_square C a n s (τ ≫ υ)) rfl
    (congrArg DPMorphism.toRingHom (chartAmbientLocal_comp C a.len n s τ υ)) x

end Local

end Masullo.PartII.Chapter3.EtaleMixed.AmbientForms
