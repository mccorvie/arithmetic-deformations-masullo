module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Filt
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Res_Imports

/-!
# Canonical finite-width normalized Roos resolution `strictCbTotal`

For any poset `I`, the functor `strictCbTotal I` assigns to a cochain complex `K` of diagrams on
`I` the diagram complex
`(((strictCbTotal I).obj K).X n).obj k = ∀ c : { c : Chain I // k ≤ c.2.first }, (K.X (n - c.1.1)).obj c.1.2.last`
with the normalized Roos total differential.

We establish three core properties for arbitrary unbounded complexes `K`:
* `strictCbAug_quasiIso`: the canonical augmentation `K ⟶ (strictCbTotal I).obj K` is a pointwise
  homotopy equivalence (via the `cons` contracting homotopy), hence a quasi-isomorphism;
* `limStrictCbIso`: `lim ((strictCbTotal I).obj K) ≅ (roosNormTotal I).obj K` naturally, compatible
  with `roosNormAug`;
* `roosNormAug_strictCb_quasiIso`: for finite `I`, `(roosNormAug I).app ((strictCbTotal I).obj K)`
  is a quasi-isomorphism, proved by the brutal horizontal filtration of `strictCbTotal I K` and the
  `snoc` contracting homotopy on every graded piece `strictCbGr I k K`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

section StrictCb

open scoped Classical

universe v

variable {A : Type} [CommRing A] (I : Type) [PartialOrder I]

/-- Carrier of `strictCbTotal I K` at degree `n` and vertex `k : I`. -/
abbrev StrictCbCarr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) (k : I) : Type v :=
  ∀ c : { c : Chain I // k ≤ c.2.first }, (K.X (n - (c.1.1 : ℤ))).obj c.1.2.last

/-- Restriction from all chains to chains starting at `≥ k`. -/
@[expose] def resCb (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I) (n : ℤ) :
    RoosNormCarr I K n →ₗ[A] StrictCbCarr I K n k :=
  LinearMap.pi fun c => LinearMap.proj c.1

@[simp] theorem resCb_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I) (n : ℤ)
    (x : RoosNormCarr I K n) (c : { d : Chain I // k ≤ d.2.first }) :
    resCb I K k n x c = x c.1 := rfl

/-- Zero-extension from chains starting at `≥ k` to all chains. -/
@[expose] def extCb (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I) (n : ℤ) :
    StrictCbCarr I K n k →ₗ[A] RoosNormCarr I K n :=
  LinearMap.pi fun c =>
    if h : k ≤ c.2.first then
      LinearMap.proj (⟨c, h⟩ : { d : Chain I // k ≤ d.2.first })
    else 0

@[simp] theorem extCb_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I) (n : ℤ)
    (x : StrictCbCarr I K n k) (c : Chain I) :
    extCb I K k n x c = if h : k ≤ c.2.first then x ⟨c, h⟩ else 0 := by
  simp only [extCb, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Restriction of a `StrictCbCarr` along a poset arrow `k₁ ≤ k₂`. -/
@[expose] def mapCb (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {k₁ k₂ : I} (f : k₁ ⟶ k₂)
    (n : ℤ) : StrictCbCarr I K n k₁ →ₗ[A] StrictCbCarr I K n k₂ :=
  LinearMap.pi fun c =>
    LinearMap.proj (⟨c.1, le_trans (leOfHom f) c.2⟩ : { d : Chain I // k₁ ≤ d.2.first })

@[simp] theorem mapCb_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {k₁ k₂ : I}
    (f : k₁ ⟶ k₂) (n : ℤ) (x : StrictCbCarr I K n k₁)
    (c : { d : Chain I // k₂ ≤ d.2.first }) :
    mapCb I K f n x c = x ⟨c.1, le_trans (leOfHom f) c.2⟩ := rfl

/-- The normalized Roos differential on chains starting at `≥ k` depends only on those chains. -/
private theorem resCb_roosNormD_eq (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I)
    {n m : ℤ} (x y : RoosNormCarr I K n)
    (hxy : ∀ c : Chain I, k ≤ c.2.first → x c = y c) :
    resCb I K k m ((roosNormD K n m).hom x) = resCb I K k m ((roosNormD K n m).hom y) := by
  by_cases hnm : n + 1 = m
  · funext ⟨⟨p, σ⟩, hσ⟩
    rw [resCb_apply, resCb_apply]
    cases p with
    | zero =>
      rw [roosNormD_apply_zero K hnm, roosNormD_apply_zero K hnm, hxy ⟨0, σ⟩ hσ]
    | succ p' =>
      rw [roosNormD_apply_succ K hnm, roosNormD_apply_succ K hnm, hxy ⟨p' + 1, σ⟩ hσ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxy ⟨p', σ.face j⟩ (le_trans hσ (σ.first_le_face j))]
  · funext c
    simp [roosNormD, hnm]

/-- Differential of `strictCbTotal I K` at vertex `k : I`. -/
@[expose] def strictCbD (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I) (n m : ℤ) :
    ModuleCat.of A (StrictCbCarr I K n k) ⟶ ModuleCat.of A (StrictCbCarr I K m k) :=
  ModuleCat.ofHom ((resCb I K k m).comp ((roosNormD K n m).hom.comp (extCb I K k n)))

theorem strictCbD_apply_zero (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I)
    {n m : ℤ} (hnm : n + 1 = m) (x : StrictCbCarr I K n k) (σ : StrictChain I 0)
    (hσ : k ≤ σ.first) :
    ((strictCbD I K k n m).hom x) ⟨⟨0, σ⟩, hσ⟩ =
      ((K.d (n - (0 : ℕ)) (m - (0 : ℕ))).app σ.last).hom (x ⟨⟨0, σ⟩, hσ⟩) := by
  change ((roosNormD K n m).hom (extCb I K k n x)) ⟨0, σ⟩ = _
  rw [roosNormD_apply_zero K hnm, extCb_apply]
  simp only [hσ, ↓reduceDIte]

theorem strictCbD_apply_succ (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I)
    {n m : ℤ} (hnm : n + 1 = m) (x : StrictCbCarr I K n k) (p' : ℕ)
    (σ : StrictChain I (p' + 1)) (hσ : k ≤ σ.first) :
    ((strictCbD I K k n m).hom x) ⟨⟨p' + 1, σ⟩, hσ⟩ =
      (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
        ((K.d (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
          (x ⟨⟨p' + 1, σ⟩, hσ⟩) +
      ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
        ((K.X (m - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
          (transport K (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
            (σ.face j).last (x ⟨⟨p', σ.face j⟩, le_trans hσ (σ.first_le_face j)⟩)) := by
  change ((roosNormD K n m).hom (extCb I K k n x)) ⟨p' + 1, σ⟩ = _
  rw [roosNormD_apply_succ K hnm, extCb_apply]
  simp only [hσ, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extCb_apply]
  have hj : k ≤ (σ.face j).first := le_trans hσ (σ.first_le_face j)
  simp only [hj, ↓reduceDIte]

private theorem strictCbD_resCb (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I)
    (n m : ℤ) (x : RoosNormCarr I K n) :
    (strictCbD I K k n m).hom (resCb I K k n x) = resCb I K k m ((roosNormD K n m).hom x) :=
  resCb_roosNormD_eq I K k _ _ fun c hc => by simp [hc]

private theorem strictCbD_comp_d (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I)
    {n m l : ℤ} (hnm : n + 1 = m) (hml : m + 1 = l) :
    strictCbD I K k n m ≫ strictCbD I K k m l = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (strictCbD I K k m l).hom (resCb I K k m ((roosNormD K n m).hom (extCb I K k n x))) = 0
  rw [strictCbD_resCb]
  have hdd := congrArg (fun f => resCb I K k l (f.hom (extCb I K k n x)))
    (roosNormD_comp_d K hnm hml)
  simpa using hdd

/-- The canonical normalized Roos resolution functor on cochain complexes of diagrams. -/
@[expose] def strictCbTotal :
    CochainComplex (I ⥤ ModuleCat.{v} A) ℤ ⥤ CochainComplex (I ⥤ ModuleCat.{v} A) ℤ where
  obj K :=
    { X n :=
        { obj k := ModuleCat.of A (StrictCbCarr I K n k)
          map f := ModuleCat.ofHom (mapCb I K f n)
          map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
          map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
      d n m :=
        { app k := strictCbD I K k n m
          naturality k₁ k₂ f := ModuleCat.hom_ext (LinearMap.ext fun x => by
            change (strictCbD I K k₂ n m).hom (mapCb I K f n x) =
              mapCb I K f m (resCb I K k₁ m ((roosNormD K n m).hom (extCb I K k₁ n x)))
            have h1 : mapCb I K f m (resCb I K k₁ m ((roosNormD K n m).hom (extCb I K k₁ n x))) =
                resCb I K k₂ m ((roosNormD K n m).hom (extCb I K k₁ n x)) := rfl
            rw [h1]
            exact resCb_roosNormD_eq I K k₂ _ _ fun c hc => by
              rw [extCb_apply, extCb_apply]
              have h1' : k₁ ≤ c.2.first := le_trans (leOfHom f) hc
              simp only [h1', hc, ↓reduceDIte, mapCb_apply]) }
      shape n m h := by
        have h' : ¬ n + 1 = m := h
        ext k : 2
        refine ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => ?_)
        simp [strictCbD, roosNormD, h']
      d_comp_d' n m l hnm hml := by
        ext k : 2
        exact strictCbD_comp_d I K k hnm hml }
  map {K L} φ :=
    { f n :=
        { app k := ModuleCat.ofHom (LinearMap.pi fun c =>
            ((φ.f (n - (c.1.1 : ℤ))).app c.1.2.last).hom.comp (LinearMap.proj c))
          naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
      comm' n m _ := by
        ext k : 2
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbCarr I K n k) =>
          funext fun ⟨c, hc⟩ => ?_)
        have heq : extCb I L k n (fun d =>
            ((φ.f (n - (d.1.1 : ℤ))).app d.1.2.last).hom (x d)) =
            (((roosNormTotal (A := A) I).map φ).f n).hom (extCb I K k n x) := by
          funext d
          rw [extCb_apply, roosNormTotal_map_f_apply, extCb_apply]
          by_cases h : k ≤ d.2.first
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte, map_zero]
        have hcomm := congrFun (congrArg (fun f => f.hom (extCb I K k n x))
          (((roosNormTotal (A := A) I).map φ).comm n m)) c
        change ((roosNormD L n m).hom (extCb I L k n (fun d =>
            ((φ.f (n - (d.1.1 : ℤ))).app d.1.2.last).hom (x d)))) c =
          ((φ.f (m - (c.1 : ℤ))).app c.2.last).hom
            (((roosNormD K n m).hom (extCb I K k n x)) c)
        rw [heq]
        exact hcomm }
  map_id _ := by
    ext n k : 3
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := by
    ext n k : 3
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Degree-`n`, vertex-`k` component of the canonical augmentation `K ⟶ strictCbTotal I K`. -/
@[expose] def strictCbAugF (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) (k : I) :
    (K.X n).obj k ⟶ ModuleCat.of A (StrictCbCarr I K n k) :=
  ModuleCat.ofHom (LinearMap.pi fun c =>
    match c with
    | ⟨⟨0, σ⟩, hσ⟩ =>
      (((K.X (n - (0 : ℕ))).map (homOfLE (hσ.trans (le_of_eq σ.first_eq_last_zero)))).hom).comp
        (transport K (by omega : n = n - (0 : ℕ)) k)
    | ⟨⟨_ + 1, _⟩, _⟩ => 0)

@[simp] theorem strictCbAugF_apply_zero (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ)
    (k : I) (a : (K.X n).obj k) (σ : StrictChain I 0) (hσ : k ≤ σ.first) :
    ((strictCbAugF I K n k).hom a) ⟨⟨0, σ⟩, hσ⟩ =
      ((K.X (n - (0 : ℕ))).map (homOfLE (hσ.trans (le_of_eq σ.first_eq_last_zero)))).hom
        (transport K (by omega : n = n - (0 : ℕ)) k a) := rfl

@[simp] theorem strictCbAugF_apply_succ (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ)
    (k : I) (a : (K.X n).obj k) (p' : ℕ) (σ : StrictChain I (p' + 1)) (hσ : k ≤ σ.first) :
    ((strictCbAugF I K n k).hom a) ⟨⟨p' + 1, σ⟩, hσ⟩ = 0 := rfl

/-- Canonical natural augmentation `η : 𝟭 _ ⟶ strictCbTotal I`. -/
def strictCbAug :
    𝟭 (CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) ⟶ strictCbTotal (A := A) I where
  app K :=
    { f n :=
        { app k := strictCbAugF I K n k
          naturality k₁ k₂ f := ModuleCat.hom_ext (LinearMap.ext fun a =>
            funext fun ⟨⟨p, σ⟩, hc⟩ => by
              cases p with
              | zero =>
                have h2 : k₂ ≤ σ.last := by simpa [StrictChain.first_eq_last_zero] using hc
                have h1 : k₁ ≤ σ.last := le_trans (leOfHom f) h2
                change ((K.X (n - (0 : ℕ))).map (homOfLE h2)).hom
                    (transport K (by omega : n = n - (0 : ℕ)) k₂ (((K.X n).map f).hom a)) =
                  ((K.X (n - (0 : ℕ))).map (homOfLE h1)).hom
                    (transport K (by omega : n = n - (0 : ℕ)) k₁ a)
                rw [← transport_map K (by omega : n = n - (0 : ℕ)) f]
                have hcomp : f ≫ (homOfLE h2 : k₂ ⟶ σ.last) = homOfLE h1 := Subsingleton.elim _ _
                have hc' := congrArg (fun g => g.hom
                  (transport K (by omega : n = n - (0 : ℕ)) k₁ a))
                  ((K.X (n - (0 : ℕ))).map_comp f (homOfLE h2))
                dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc'
                rw [← hc', hcomp]
              | succ p' =>
                change (0 : (K.X (n - ((p' + 1 : ℕ) : ℤ))).obj σ.last) = 0
                rfl) }
      comm' n m hnm := by
        have hnm' : n + 1 = m := hnm
        ext k : 2
        refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun ⟨⟨p, σ⟩, hc⟩ => ?_)
        cases p with
        | zero =>
          have hle : k ≤ σ.last := by simpa [StrictChain.first_eq_last_zero] using hc
          change ((strictCbD I K k n m).hom ((strictCbAugF I K n k).hom a)) ⟨⟨0, σ⟩, hc⟩ =
            ((K.X (m - (0 : ℕ))).map (homOfLE hle)).hom
              (transport K (by omega : m = m - (0 : ℕ)) k (((K.d n m).app k).hom a))
          rw [strictCbD_apply_zero I K k hnm', strictCbAugF_apply_zero]
          have hnat := congrArg (fun g => g.hom (transport K (by omega : n = n - (0 : ℕ)) k a))
            ((K.d (n - (0 : ℕ)) (m - (0 : ℕ))).naturality (homOfLE hle))
          dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
          rw [hnat, ← transport_d K (by omega : n = n - (0 : ℕ)) (by omega : m = m - (0 : ℕ))]
        | succ p' =>
          cases p' with
          | zero =>
            change ((strictCbD I K k n m).hom ((strictCbAugF I K n k).hom a)) ⟨⟨1, σ⟩, hc⟩ = 0
            rw [strictCbD_apply_succ I K k hnm', strictCbAugF_apply_succ, map_zero, smul_zero,
              zero_add, Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
              Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg, one_smul]
            rw [strictCbAugF_apply_zero, strictCbAugF_apply_zero]
            have hle0 : k ≤ (σ.face 0).last := by
              simpa [StrictChain.first_eq_last_zero] using (le_trans hc (σ.first_le_face 0))
            have hle1 : k ≤ (σ.face 1).last := by
              simpa [StrictChain.first_eq_last_zero] using (le_trans hc (σ.first_le_face 1))
            simp only [← transport_map K (by omega : n - (0 : ℕ) = m - ((0 + 1 : ℕ) : ℤ)),
              transport_trans]
            have hc0 := congrArg (fun g => g.hom
              (transport K (by omega : n = m - ((0 + 1 : ℕ) : ℤ)) k a))
              ((K.X (m - ((0 + 1 : ℕ) : ℤ))).map_comp (homOfLE hle0) (σ.faceLastHom 0))
            have hc1 := congrArg (fun g => g.hom
              (transport K (by omega : n = m - ((0 + 1 : ℕ) : ℤ)) k a))
              ((K.X (m - ((0 + 1 : ℕ) : ℤ))).map_comp (homOfLE hle1) (σ.faceLastHom 1))
            dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc0 hc1
            rw [← hc0, ← hc1]
            have hhom : (homOfLE hle0 ≫ σ.faceLastHom 0) = (homOfLE hle1 ≫ σ.faceLastHom 1) :=
              Subsingleton.elim _ _
            rw [hhom, neg_one_smul, add_neg_cancel]
          | succ p'' =>
            change ((strictCbD I K k n m).hom ((strictCbAugF I K n k).hom a)) ⟨⟨p'' + 2, σ⟩, hc⟩ = 0
            rw [strictCbD_apply_succ I K k hnm', strictCbAugF_apply_succ, map_zero, smul_zero,
              zero_add]
            exact Finset.sum_eq_zero fun j _ => by
              rw [strictCbAugF_apply_succ, map_zero, map_zero, smul_zero] }
  naturality K L φ := by
    ext n k : 3
    refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun ⟨⟨p, σ⟩, hc⟩ => ?_)
    cases p with
    | zero =>
      have hle : k ≤ σ.last := by simpa [StrictChain.first_eq_last_zero] using hc
      change ((L.X (n - (0 : ℕ))).map (homOfLE hle)).hom
          (transport L (by omega : n = n - (0 : ℕ)) k (((φ.f n).app k).hom a)) =
        ((φ.f (n - (0 : ℕ))).app σ.last).hom (((K.X (n - (0 : ℕ))).map (homOfLE hle)).hom
          (transport K (by omega : n = n - (0 : ℕ)) k a))
      rw [← transport_f φ]
      have hnat := congrArg (fun g => g.hom (transport K (by omega : n = n - (0 : ℕ)) k a))
        ((φ.f (n - (0 : ℕ))).naturality (homOfLE hle))
      exact hnat.symm
    | succ p' =>
      change (0 : (L.X (n - ((p' + 1 : ℕ) : ℤ))).obj σ.last) =
        ((φ.f (n - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom 0
      rw [map_zero]

@[simp] theorem strictCbAug_app_f_app (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    (n : ℤ) (k : I) :
    (((strictCbAug (A := A) I).app K).f n).app k = strictCbAugF I K n k := by rfl

section ConsHomotopy

open scoped Classical

variable {I} in
private theorem map_eqToHom_transport_d (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    {a b a' b' : ℤ} (h1 : a = b) (h2 : a' = b') {i j : I} (hij : i = j)
    (x : (K.X a).obj i) :
    ((K.d b b').app j).hom (((K.X b).map (eqToHom hij)).hom (transport K h1 i x)) =
      ((K.X b').map (eqToHom hij)).hom
        (transport K h2 i (((K.d a a').app i).hom x)) := by
  subst hij; subst h1; subst h2; simp

variable {I} in
private theorem map_eqToHom_transport_map (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    {a b : ℤ} (h : a = b) {i j l : I} (g : i ⟶ j) (hjl : j = l)
    (x : (K.X a).obj i) :
    ((K.X b).map (eqToHom hjl)).hom (transport K h j (((K.X a).map g).hom x)) =
      ((K.X b).map (g ≫ eqToHom hjl)).hom (transport K h i x) := by
  subst h; subst hjl; simp

variable {I} in
private theorem map_map_eqToHom_transport (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    {a b : ℤ} (h : a = b) {i j l : I} (hij : i = j) (g : j ⟶ l)
    (x : (K.X a).obj i) :
    ((K.X b).map g).hom (transport K h j (((K.X a).map (eqToHom hij)).hom x)) =
      ((K.X b).map (eqToHom hij ≫ g)).hom (transport K h i x) := by
  subst h; subst hij; simp

/-- Evaluation of `strictCbTotal I K` at vertex `k` retracts onto `ev_k K`. -/
private def strictCbRetract (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I) :
    (((evaluation I (ModuleCat.{v} A)).obj k).mapHomologicalComplex (.up ℤ)).obj
        ((strictCbTotal (A := A) I).obj K) ⟶
      (((evaluation I (ModuleCat.{v} A)).obj k).mapHomologicalComplex (.up ℤ)).obj K where
  f n := ModuleCat.ofHom ((((K.X n).map (eqToHom (StrictChain.singleton_last k))).hom.comp
    (transport K (by omega : n - (0 : ℕ) = n) (StrictChain.singleton k).last)).comp
    (LinearMap.proj (⟨⟨0, StrictChain.singleton k⟩, le_of_eq (StrictChain.singleton_first k).symm⟩ :
      { c : Chain I // k ≤ c.2.first })))
  comm' n m hnm := by
    have hnm' : n + 1 = m := hnm
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbCarr I K n k) => ?_)
    change ((K.d n m).app k).hom (((K.X n).map (eqToHom (StrictChain.singleton_last k))).hom
        (transport K (by omega : n - (0 : ℕ) = n) (StrictChain.singleton k).last
          (x ⟨⟨0, StrictChain.singleton k⟩, le_of_eq (StrictChain.singleton_first k).symm⟩))) =
      ((K.X m).map (eqToHom (StrictChain.singleton_last k))).hom
        (transport K (by omega : m - (0 : ℕ) = m) (StrictChain.singleton k).last
          (((strictCbD I K k n m).hom x)
            ⟨⟨0, StrictChain.singleton k⟩, le_of_eq (StrictChain.singleton_first k).symm⟩))
    rw [strictCbD_apply_zero I K k hnm' x (StrictChain.singleton k)
      (le_of_eq (StrictChain.singleton_first k).symm)]
    exact map_eqToHom_transport_d K (by omega : n - (0 : ℕ) = n) (by omega : m - (0 : ℕ) = m) _ _

/-- Component of the `cons k` contracting homotopy from degree `m` to degree `n` (`n + 1 = m`). -/
private def strictCbConsLM (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I)
    {m n : ℤ} (hnm : n + 1 = m) :
    StrictCbCarr I K m k →ₗ[A] StrictCbCarr I K n k :=
  LinearMap.pi fun ⟨⟨p, σ⟩, _⟩ =>
    if hk : k < σ.first then
      (((K.X (n - (p : ℤ))).map (eqToHom (σ.cons_last k hk))).hom.comp
        (transport K (by omega : m - ((p + 1 : ℕ) : ℤ) = n - (p : ℤ)) (σ.cons k hk).last)).comp
        (LinearMap.proj (⟨⟨p + 1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩ :
          { c : Chain I // k ≤ c.2.first }))
    else 0

private theorem strictCbConsLM_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I)
    {m n : ℤ} (hnm : n + 1 = m) (x : StrictCbCarr I K m k) (p : ℕ) (σ : StrictChain I p)
    (hσ : k ≤ σ.first) :
    strictCbConsLM I K k hnm x ⟨⟨p, σ⟩, hσ⟩ =
      if hk : k < σ.first then
        ((K.X (n - (p : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
          (transport K (by omega : m - ((p + 1 : ℕ) : ℤ) = n - (p : ℤ)) (σ.cons k hk).last
            (x ⟨⟨p + 1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩))
      else 0 := by
  simp only [strictCbConsLM, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Explicit pointwise homotopy equivalence for `strictCbAug I` at every vertex `k : I`. -/
private def strictCbAugEvalHomotopyEquiv (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : I) :
    HomotopyEquiv
      ((((evaluation I (ModuleCat.{v} A)).obj k).mapHomologicalComplex (.up ℤ)).obj K)
      ((((evaluation I (ModuleCat.{v} A)).obj k).mapHomologicalComplex (.up ℤ)).obj
        ((strictCbTotal (A := A) I).obj K)) := by
  let η := (((evaluation I (ModuleCat.{v} A)).obj k).mapHomologicalComplex (.up ℤ)).map
    ((strictCbAug (A := A) I).app K)
  let ρ := strictCbRetract I K k
  have hηρ : η ≫ ρ = 𝟙 _ := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change ((K.X n).map (eqToHom (StrictChain.singleton_last k))).hom
        (transport K (by omega : n - (0 : ℕ) = n) (StrictChain.singleton k).last
          (((K.X (n - (0 : ℕ))).map (homOfLE
            ((le_of_eq (StrictChain.singleton_first k).symm).trans
              (le_of_eq (StrictChain.singleton k).first_eq_last_zero)))).hom
            (transport K (by omega : n = n - (0 : ℕ)) k a))) = a
    rw [map_eqToHom_transport_map K, transport_trans, transport_rfl,
      Subsingleton.elim (_ ≫ _) (𝟙 k), CategoryTheory.Functor.map_id]
    rfl
  let H : Homotopy (𝟙 _) (ρ ≫ η) :=
    { hom m n := if hnm : n + 1 = m then ModuleCat.ofHom (strictCbConsLM I K k hnm) else 0
      zero m n h := by
        have h' : ¬ n + 1 = m := h
        simp only [h', ↓reduceDIte]
      comm n := by
        rw [dNext_eq _ (rfl : n + 1 = n + 1), prevD_eq _ (by omega : (n - 1) + 1 = n)]
        simp only [show (n - 1) + 1 = n by omega, ↓reduceDIte]
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbCarr I K n k) =>
          funext fun ⟨⟨p, σ⟩, hσ⟩ => ?_)
        change x ⟨⟨p, σ⟩, hσ⟩ =
          strictCbConsLM I K k (rfl : n + 1 = n + 1)
            ((strictCbD I K k n (n + 1)).hom x) ⟨⟨p, σ⟩, hσ⟩ +
          ((strictCbD I K k (n - 1) n).hom
            (strictCbConsLM I K k (by omega : (n - 1) + 1 = n) x)) ⟨⟨p, σ⟩, hσ⟩ +
          ((strictCbAugF I K n k).hom
            (((K.X n).map (eqToHom (StrictChain.singleton_last k))).hom
              (transport K (by omega : n - (0 : ℕ) = n) (StrictChain.singleton k).last
                (x ⟨⟨0, StrictChain.singleton k⟩,
                  le_of_eq (StrictChain.singleton_first k).symm⟩)))) ⟨⟨p, σ⟩, hσ⟩
        cases p with
        | zero =>
          rw [strictCbConsLM_apply, strictCbD_apply_zero I K k (by omega : (n - 1) + 1 = n),
            strictCbConsLM_apply]
          rw [strictCbAugF_apply_zero I K n k _ σ hσ]
          rw [map_map_eqToHom_transport K, transport_trans, transport_rfl]
          by_cases hk : k < σ.first
          · simp only [hk, ↓reduceDIte]
            rw [strictCbD_apply_succ I K k (rfl : n + 1 = n + 1) x 0 (σ.cons k hk)
              (le_of_eq (σ.cons_first k hk).symm), Fin.sum_univ_two]
            simp only [map_add, map_zsmul, Fin.val_zero, Fin.val_one,
              Nat.cast_zero, Nat.cast_one, Int.negOnePow_zero, Int.negOnePow_one,
              Units.val_one, Units.val_neg, one_smul]
            have hvert :
                (((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                  ((K.X (n - (0 : ℕ))).map (eqToHom (σ.cons_last k hk))).hom
                    (transport K (by omega : (n + 1) - ((0 + 1 : ℕ) : ℤ) = n - (0 : ℕ))
                      (σ.cons k hk).last
                      (((K.d (n - ((0 + 1 : ℕ) : ℤ))
                        ((n + 1) - ((0 + 1 : ℕ) : ℤ))).app (σ.cons k hk).last).hom
                        (x ⟨⟨1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩))) +
                ((K.d ((n - 1) - (0 : ℕ)) (n - (0 : ℕ))).app σ.last).hom
                  (((K.X ((n - 1) - (0 : ℕ))).map (eqToHom (σ.cons_last k hk))).hom
                    (transport K (by omega : n - ((0 + 1 : ℕ) : ℤ) = (n - 1) - (0 : ℕ))
                      (σ.cons k hk).last
                      (x ⟨⟨1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩))) = 0 := by
              rw [map_eqToHom_transport_d K
                (by omega : n - ((0 + 1 : ℕ) : ℤ) = (n - 1) - (0 : ℕ))
                (by omega : (n + 1) - ((0 + 1 : ℕ) : ℤ) = n - (0 : ℕ))]
              have hneg : (((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) = -1 := by simp
              rw [hneg, neg_one_smul, neg_add_cancel]
            have hf0 :
                ((K.X (n - (0 : ℕ))).map (eqToHom (σ.cons_last k hk))).hom
                  (transport K (by omega : (n + 1) - ((0 + 1 : ℕ) : ℤ) = n - (0 : ℕ))
                    (σ.cons k hk).last
                    (((K.X ((n + 1) - ((0 + 1 : ℕ) : ℤ))).map
                      ((σ.cons k hk).faceLastHom 0)).hom
                      (transport K (by omega : n - (0 : ℕ) = (n + 1) - ((0 + 1 : ℕ) : ℤ))
                        ((σ.cons k hk).face 0).last (x ⟨⟨0, (σ.cons k hk).face 0⟩,
                          le_trans (le_of_eq (σ.cons_first k hk).symm)
                            ((σ.cons k hk).first_le_face 0)⟩)))) =
                x ⟨⟨0, σ⟩, hσ⟩ := by
              rw [map_eqToHom_transport_map K, transport_trans, transport_rfl]
              have hτ : (σ.cons k hk).face 0 = σ := σ.cons_face_zero k hk
              have haux : ∀ (τ : StrictChain I 0) (hτ : τ = σ) (h : k ≤ τ.first)
                  (g : τ.last ⟶ σ.last),
                  ((K.X (n - (0 : ℕ))).map g).hom (x ⟨⟨0, τ⟩, h⟩) = x ⟨⟨0, σ⟩, hσ⟩ := by
                rintro _ rfl _ g
                rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]; rfl
              exact haux _ hτ _ _
            have hf1 :
                ((K.X (n - (0 : ℕ))).map (eqToHom (σ.cons_last k hk))).hom
                  (transport K (by omega : (n + 1) - ((0 + 1 : ℕ) : ℤ) = n - (0 : ℕ))
                    (σ.cons k hk).last
                    (((K.X ((n + 1) - ((0 + 1 : ℕ) : ℤ))).map
                      ((σ.cons k hk).faceLastHom 1)).hom
                      (transport K (by omega : n - (0 : ℕ) = (n + 1) - ((0 + 1 : ℕ) : ℤ))
                        ((σ.cons k hk).face 1).last (x ⟨⟨0, (σ.cons k hk).face 1⟩,
                          le_trans (le_of_eq (σ.cons_first k hk).symm)
                            ((σ.cons k hk).first_le_face 1)⟩)))) =
                ((K.X (n - (0 : ℕ))).map (eqToHom (StrictChain.singleton_last k) ≫
                  homOfLE (hσ.trans (le_of_eq σ.first_eq_last_zero)))).hom
                  (x ⟨⟨0, StrictChain.singleton k⟩,
                    le_of_eq (StrictChain.singleton_first k).symm⟩) := by
              rw [map_eqToHom_transport_map K, transport_trans, transport_rfl]
              have hτ : (σ.cons k hk).face 1 = StrictChain.singleton k := by
                ext m; have hm : m = 0 := Fin.ext (by omega); subst hm; rfl
              have haux : ∀ (τ : StrictChain I 0) (hτ : τ = StrictChain.singleton k)
                  (h : k ≤ τ.first) (g : τ.last ⟶ σ.last),
                  ((K.X (n - (0 : ℕ))).map g).hom (x ⟨⟨0, τ⟩, h⟩) =
                    ((K.X (n - (0 : ℕ))).map (eqToHom (StrictChain.singleton_last k) ≫
                      homOfLE (hσ.trans (le_of_eq σ.first_eq_last_zero)))).hom
                      (x ⟨⟨0, StrictChain.singleton k⟩,
                        le_of_eq (StrictChain.singleton_first k).symm⟩) := by
                rintro _ rfl _ g
                rw [Subsingleton.elim g (eqToHom (StrictChain.singleton_last k) ≫
                  homOfLE (hσ.trans (le_of_eq σ.first_eq_last_zero)))]
              exact haux _ hτ _ _
            rw [hf0, hf1, neg_one_smul]
            calc
              x ⟨⟨0, σ⟩, hσ⟩ = x ⟨⟨0, σ⟩, hσ⟩ + 0 := (add_zero _).symm
              _ = x ⟨⟨0, σ⟩, hσ⟩ +
                    ((((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                      ((K.X (n - (0 : ℕ))).map (eqToHom (σ.cons_last k hk))).hom
                        (transport K (by omega : (n + 1) - ((0 + 1 : ℕ) : ℤ) = n - (0 : ℕ))
                          (σ.cons k hk).last
                          (((K.d (n - ((0 + 1 : ℕ) : ℤ))
                            ((n + 1) - ((0 + 1 : ℕ) : ℤ))).app (σ.cons k hk).last).hom
                            (x ⟨⟨1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩))) +
                    ((K.d ((n - 1) - (0 : ℕ)) (n - (0 : ℕ))).app σ.last).hom
                      (((K.X ((n - 1) - (0 : ℕ))).map (eqToHom (σ.cons_last k hk))).hom
                        (transport K (by omega : n - ((0 + 1 : ℕ) : ℤ) = (n - 1) - (0 : ℕ))
                          (σ.cons k hk).last
                          (x ⟨⟨1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩)))) := by
                  rw [hvert]
              _ = _ := by abel
          · simp only [hk, ↓reduceDIte, map_zero, zero_add]
            have hkeq : k = σ.first := eq_of_le_of_not_lt hσ hk
            have hσs : StrictChain.singleton k = σ := by
              rw [σ.singleton_of_zero, ← σ.first_eq_last_zero, hkeq]
            have haux : ∀ (τ : StrictChain I 0) (hτ : StrictChain.singleton k = τ)
                (h : k ≤ τ.first) (g : (StrictChain.singleton k).last ⟶ τ.last),
                x ⟨⟨0, τ⟩, h⟩ = ((K.X (n - (0 : ℕ))).map g).hom
                  (x ⟨⟨0, StrictChain.singleton k⟩,
                    le_of_eq (StrictChain.singleton_first k).symm⟩) := by
              rintro _ rfl _ g
              rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]; rfl
            exact haux σ hσs hσ _
        | succ p' =>
          rw [strictCbConsLM_apply, strictCbD_apply_succ I K k (by omega : (n - 1) + 1 = n),
            strictCbConsLM_apply, strictCbAugF_apply_succ, add_zero]
          by_cases hk : k < σ.first
          · simp only [hk, ↓reduceDIte]
            rw [strictCbD_apply_succ I K k (rfl : n + 1 = n + 1) x (p' + 1) (σ.cons k hk)
              (le_of_eq (σ.cons_first k hk).symm)]
            simp only [map_add, map_zsmul, map_sum]
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul]
            have hvert :
                ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                  ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
                    (transport K
                      (by omega : (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                      (σ.cons k hk).last
                      (((K.d (n - ((p' + 1 + 1 : ℕ) : ℤ))
                        ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))).app (σ.cons k hk).last).hom
                        (x ⟨⟨p' + 1 + 1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩)))) +
                ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                  ((K.d ((n - 1) - ((p' + 1 : ℕ) : ℤ)) (n - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
                    (((K.X ((n - 1) - ((p' + 1 : ℕ) : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
                      (transport K
                        (by omega : n - ((p' + 1 + 1 : ℕ) : ℤ) = (n - 1) - ((p' + 1 : ℕ) : ℤ))
                        (σ.cons k hk).last
                        (x ⟨⟨p' + 1 + 1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩)))) = 0 := by
              rw [map_eqToHom_transport_d K
                (by omega : n - ((p' + 1 + 1 : ℕ) : ℤ) = (n - 1) - ((p' + 1 : ℕ) : ℤ))
                (by omega : (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ) = n - ((p' + 1 : ℕ) : ℤ)),
                ← add_smul]
              have hs : (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) +
                  (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) = 0 := by
                rw [show ((p' + 1 + 1 : ℕ) : ℤ) = ((p' + 1 : ℕ) : ℤ) + 1 by omega,
                  Int.negOnePow_succ]
                simp
              rw [hs, zero_smul]
            have hf0 :
                ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
                  (transport K
                    (by omega : (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                    (σ.cons k hk).last
                    (((K.X ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))).map
                      ((σ.cons k hk).faceLastHom 0)).hom
                      (transport K
                        (by omega : n - ((p' + 1 : ℕ) : ℤ) = (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))
                        ((σ.cons k hk).face 0).last (x ⟨⟨p' + 1, (σ.cons k hk).face 0⟩,
                          le_trans (le_of_eq (σ.cons_first k hk).symm)
                            ((σ.cons k hk).first_le_face 0)⟩)))) =
                x ⟨⟨p' + 1, σ⟩, hσ⟩ := by
              rw [map_eqToHom_transport_map K, transport_trans, transport_rfl]
              have hτ : (σ.cons k hk).face 0 = σ := σ.cons_face_zero k hk
              have haux : ∀ (τ : StrictChain I (p' + 1)) (hτ : τ = σ) (h : k ≤ τ.first)
                  (g : τ.last ⟶ σ.last),
                  ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map g).hom (x ⟨⟨p' + 1, τ⟩, h⟩) =
                    x ⟨⟨p' + 1, σ⟩, hσ⟩ := by
                rintro _ rfl _ g
                rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]; rfl
              exact haux _ hτ _ _
            have hsum :
                ∑ j : Fin (p' + 2), (((j.succ.val : ℤ).negOnePow : ℤ) •
                  ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
                    (transport K
                      (by omega : (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                      (σ.cons k hk).last
                      (((K.X ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))).map
                        ((σ.cons k hk).faceLastHom j.succ)).hom
                        (transport K
                          (by omega : n - ((p' + 1 : ℕ) : ℤ) = (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))
                          ((σ.cons k hk).face j.succ).last
                          (x ⟨⟨p' + 1, (σ.cons k hk).face j.succ⟩,
                            le_trans (le_of_eq (σ.cons_first k hk).symm)
                              ((σ.cons k hk).first_le_face j.succ)⟩))))) +
                ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                  ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                    (transport K (by omega : (n - 1) - (p' : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                      (σ.face j).last (strictCbConsLM I K k (by omega : (n - 1) + 1 = n) x
                        ⟨⟨p', σ.face j⟩, le_trans hσ (σ.first_le_face j)⟩)) = 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hkj : k < (σ.face j).first := lt_of_lt_of_le hk (σ.first_le_face j)
              rw [strictCbConsLM_apply]
              simp only [hkj, ↓reduceDIte]
              rw [map_eqToHom_transport_map K, map_map_eqToHom_transport K,
                transport_trans, transport_rfl, transport_trans, transport_rfl]
              have hτ : (σ.cons k hk).face j.succ = (σ.face j).cons k hkj :=
                σ.cons_face_succ k hk j
              have haux : ∀ (τ : StrictChain I (p' + 1)) (hτ : τ = (σ.face j).cons k hkj)
                  (h : k ≤ τ.first) (g : τ.last ⟶ σ.last),
                  ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map g).hom (x ⟨⟨p' + 1, τ⟩, h⟩) =
                    ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map
                      (eqToHom ((σ.face j).cons_last k hkj) ≫ σ.faceLastHom j)).hom
                      (x ⟨⟨p' + 1, (σ.face j).cons k hkj⟩,
                        le_of_eq ((σ.face j).cons_first k hkj).symm⟩) := by
                rintro _ rfl _ g
                rw [Subsingleton.elim g (eqToHom ((σ.face j).cons_last k hkj) ≫ σ.faceLastHom j)]
              rw [haux _ hτ _ _, ← add_smul]
              have hs : (((j.succ.val : ℤ).negOnePow : ℤ) + ((j.val : ℤ).negOnePow : ℤ)) = 0 := by
                rw [show (j.succ.val : ℤ) = (j.val : ℤ) + 1 by simp, Int.negOnePow_succ]
                simp
              rw [hs, zero_smul]
            rw [hf0]
            calc
              x ⟨⟨p' + 1, σ⟩, hσ⟩ = x ⟨⟨p' + 1, σ⟩, hσ⟩ + 0 + 0 := by abel
              _ = x ⟨⟨p' + 1, σ⟩, hσ⟩ +
                    ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                      ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
                        (transport K
                          (by omega : (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                          (σ.cons k hk).last
                          (((K.d (n - ((p' + 1 + 1 : ℕ) : ℤ))
                            ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))).app (σ.cons k hk).last).hom
                            (x ⟨⟨p' + 1 + 1, σ.cons k hk⟩, le_of_eq (σ.cons_first k hk).symm⟩))) +
                    (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                      ((K.d ((n - 1) - ((p' + 1 : ℕ) : ℤ)) (n - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
                        (((K.X ((n - 1) - ((p' + 1 : ℕ) : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
                          (transport K
                            (by omega : n - ((p' + 1 + 1 : ℕ) : ℤ) = (n - 1) - ((p' + 1 : ℕ) : ℤ))
                            (σ.cons k hk).last
                            (x ⟨⟨p' + 1 + 1, σ.cons k hk⟩,
                              le_of_eq (σ.cons_first k hk).symm⟩)))) +
                    (∑ j : Fin (p' + 2), (((j.succ.val : ℤ).negOnePow : ℤ) •
                      ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (eqToHom (σ.cons_last k hk))).hom
                        (transport K
                          (by omega : (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                          (σ.cons k hk).last
                          (((K.X ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))).map
                            ((σ.cons k hk).faceLastHom j.succ)).hom
                            (transport K
                              (by omega : n - ((p' + 1 : ℕ) : ℤ) = (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))
                              ((σ.cons k hk).face j.succ).last
                              (x ⟨⟨p' + 1, (σ.cons k hk).face j.succ⟩,
                                le_trans (le_of_eq (σ.cons_first k hk).symm)
                                  ((σ.cons k hk).first_le_face j.succ)⟩))))) +
                    ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                      ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                        (transport K (by omega : (n - 1) - (p' : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                          (σ.face j).last (strictCbConsLM I K k (by omega : (n - 1) + 1 = n) x
                            ⟨⟨p', σ.face j⟩, le_trans hσ (σ.first_le_face j)⟩))) := by
                  rw [hvert, hsum]
              _ = _ := by abel
          · simp only [hk, ↓reduceDIte, map_zero, smul_zero, zero_add]
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul]
            have hkeq : k = σ.first := eq_of_le_of_not_lt hσ hk
            have htail : ∑ j : Fin (p' + 1), (((j.succ : Fin (p' + 2)).val : ℤ).negOnePow : ℤ) •
                ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j.succ)).hom
                  (transport K (by omega : (n - 1) - (p' : ℤ) = n - ((p' + 1 : ℕ) : ℤ))
                    (σ.face j.succ).last (strictCbConsLM I K k (by omega : (n - 1) + 1 = n) x
                      ⟨⟨p', σ.face j.succ⟩, le_trans hσ (σ.first_le_face j.succ)⟩)) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hf : (σ.face j.succ).first = σ.first := by
                  change σ.toFun (j.succ.succAbove 0) = σ.toFun 0
                  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]
                  rfl
                have hnk : ¬ k < (σ.face j.succ).first := by rw [hf]; exact hk
                rw [strictCbConsLM_apply]
                simp only [hnk, ↓reduceDIte, map_zero, smul_zero]
            rw [htail, add_zero, strictCbConsLM_apply]
            have hk0 : k < (σ.face 0).first := by
              rw [hkeq]
              exact σ.strictMono (by simp)
            simp only [hk0, ↓reduceDIte]
            rw [map_map_eqToHom_transport K, transport_trans, transport_rfl]
            have hτ : (σ.face 0).cons k hk0 = σ := σ.cons_face_zero_of_first_eq k hkeq
            have haux : ∀ (τ : StrictChain I (p' + 1)) (hτ : τ = σ) (h : k ≤ τ.first)
                (g : τ.last ⟶ σ.last),
                x ⟨⟨p' + 1, σ⟩, hσ⟩ = ((K.X (n - ((p' + 1 : ℕ) : ℤ))).map g).hom
                  (x ⟨⟨p' + 1, τ⟩, h⟩) := by
              rintro _ rfl _ g
              rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]; rfl
            exact haux _ hτ (le_of_eq ((σ.face 0).cons_first k hk0).symm) _ }
  exact { hom := η, inv := ρ, homotopyHomInvId := Homotopy.ofEq hηρ, homotopyInvHomId := H.symm }

/-- The canonical augmentation `K ⟶ (strictCbTotal I).obj K` is a quasi-isomorphism on every
unbounded cochain complex `K` of diagrams on `I`. -/
theorem strictCbAug_quasiIso (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    QuasiIso ((strictCbAug (A := A) I).app K) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun k =>
    (strictCbAugEvalHomotopyEquiv I K k).quasiIso_hom

end ConsHomotopy

section LimIso

/-- Degree-`n` cone identifying `roosNormTotal I K` as the limit of `strictCbTotal I K`. -/
private def strictCbLimCone (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) :
    Cone (((strictCbTotal (A := A) I).obj K).X n) where
  pt := ModuleCat.of A (RoosNormCarr I K n)
  π :=
    { app k := ModuleCat.ofHom (resCb I K k n)
      naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

private def strictCbLimIsLimit (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) :
    IsLimit (strictCbLimCone I K n) where
  lift s := ModuleCat.ofHom (LinearMap.pi fun c =>
    (LinearMap.proj (⟨c, le_rfl⟩ : { d : Chain I // c.2.first ≤ d.2.first })).comp
      (s.π.app c.2.first).hom)
  fac s k := ModuleCat.hom_ext (LinearMap.ext fun a => funext fun ⟨c, hc⟩ => by
    change ((s.π.app c.2.first).hom a) ⟨c, le_rfl⟩ = ((s.π.app k).hom a) ⟨c, hc⟩
    have hw := congrArg (fun g => (g.hom a) ⟨c, le_rfl⟩) (s.w (homOfLE hc))
    exact hw.symm)
  uniq s m hm := ModuleCat.hom_ext (LinearMap.ext fun a => funext fun c => by
    have hc := congrArg (fun g => (g.hom a) ⟨c, le_rfl⟩) (hm c.2.first)
    exact hc)

/-- Natural isomorphism `lim ((strictCbTotal I).obj K) ≅ (roosNormTotal I).obj K`. -/
def limStrictCbIso :
    strictCbTotal (A := A) I ⋙ (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ≅
      roosNormTotal (A := A) I :=
  NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents
      (fun n => IsLimit.conePointUniqueUpToIso (limit.isLimit _) (strictCbLimIsLimit I K n))
      (fun n m _ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun c => ?_)
        have hπ : ∀ r, (IsLimit.conePointUniqueUpToIso (limit.isLimit _)
            (strictCbLimIsLimit I K r)).hom ≫ ModuleCat.ofHom (resCb I K c.2.first r) =
            limit.π (((strictCbTotal (A := A) I).obj K).X r) c.2.first := fun r =>
          IsLimit.conePointUniqueUpToIso_hom_comp _ _ c.2.first
        have hR := congrArg (fun g =>
          (g.hom ((limMap (((strictCbTotal (A := A) I).obj K).d n m)).hom a)) ⟨c, le_rfl⟩) (hπ m)
        have hlim := congrArg (fun g => (g.hom a) ⟨c, le_rfl⟩)
          (limMap_π (((strictCbTotal (A := A) I).obj K).d n m) c.2.first)
        change ((roosNormD K n m).hom ((IsLimit.conePointUniqueUpToIso (limit.isLimit _)
            (strictCbLimIsLimit I K n)).hom.hom a)) c =
          ((IsLimit.conePointUniqueUpToIso (limit.isLimit _)
            (strictCbLimIsLimit I K m)).hom.hom
            ((limMap (((strictCbTotal (A := A) I).obj K).d n m)).hom a)) c
        have hres : ((roosNormD K n m).hom ((IsLimit.conePointUniqueUpToIso (limit.isLimit _)
            (strictCbLimIsLimit I K n)).hom.hom a)) c =
            ((strictCbD I K c.2.first n m).hom (resCb I K c.2.first n
              ((IsLimit.conePointUniqueUpToIso (limit.isLimit _)
                (strictCbLimIsLimit I K n)).hom.hom a))) ⟨c, le_rfl⟩ :=
          (congrArg (fun f : StrictCbCarr I K m c.2.first => f ⟨c, le_rfl⟩)
            (strictCbD_resCb I K c.2.first n m
              ((IsLimit.conePointUniqueUpToIso (limit.isLimit _)
                (strictCbLimIsLimit I K n)).hom.hom a))).symm
        rw [hres]
        have hL' : resCb I K c.2.first n ((IsLimit.conePointUniqueUpToIso (limit.isLimit _)
            (strictCbLimIsLimit I K n)).hom.hom a) =
            (limit.π (((strictCbTotal (A := A) I).obj K).X n) c.2.first).hom a :=
          congrArg (fun g => g.hom a) (hπ n)
        rw [hL']
        exact hlim.symm.trans hR.symm))
    (fun {K L} φ => by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun c => ?_)
      have hπK := congrArg (fun g => (g.hom a) ⟨c, le_rfl⟩)
        (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
          (strictCbLimIsLimit I K n) c.2.first)
      have hπL := congrArg (fun g =>
          (g.hom ((limMap (((strictCbTotal (A := A) I).map φ).f n)).hom a)) ⟨c, le_rfl⟩)
        (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
          (strictCbLimIsLimit I L n) c.2.first)
      have hlim := congrArg (fun g => (g.hom a) ⟨c, le_rfl⟩)
        (limMap_π (((strictCbTotal (A := A) I).map φ).f n) c.2.first)
      exact hπL.trans (hlim.trans (congrArg (((φ.f (n - (c.1 : ℤ))).app c.2.last).hom) hπK.symm)))

/-- `lim (strictCbAug K) ≫ limStrictCbIso K = roosNormAug K`. -/
theorem limStrictCbIso_aug (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map
        ((strictCbAug (A := A) I).app K) ≫ (limStrictCbIso (A := A) I).hom.app K =
      (roosNormAug (A := A) I).app K := by
  ext n : 1
  rw [HomologicalComplex.comp_f, roosNormAug_app_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun ⟨p, σ⟩ => ?_)
  have h1 : limMap (((strictCbAug (A := A) I).app K).f n) ≫
      (IsLimit.conePointUniqueUpToIso (limit.isLimit _) (strictCbLimIsLimit I K n)).hom ≫
      (strictCbLimCone I K n).π.app σ.first =
      limit.π (K.X n) σ.first ≫ strictCbAugF I K n σ.first := by
    rw [IsLimit.conePointUniqueUpToIso_hom_comp]
    exact limMap_π (((strictCbAug (A := A) I).app K).f n) σ.first
  have h2 := congrArg (fun g => (g.hom a) ⟨⟨p, σ⟩, le_rfl⟩) h1
  change ((IsLimit.conePointUniqueUpToIso (limit.isLimit _) (strictCbLimIsLimit I K n)).hom.hom
      ((limMap (((strictCbAug (A := A) I).app K).f n)).hom a)) ⟨p, σ⟩ =
    ((roosNormAugF I K n).hom a) ⟨p, σ⟩
  change ((IsLimit.conePointUniqueUpToIso (limit.isLimit _) (strictCbLimIsLimit I K n)).hom.hom
      ((limMap (((strictCbAug (A := A) I).app K).f n)).hom a)) ⟨p, σ⟩ =
    ((strictCbAugF I K n σ.first).hom ((limit.π (K.X n) σ.first).hom a)) ⟨⟨p, σ⟩, le_rfl⟩ at h2
  rw [h2]
  cases p with
  | zero =>
    rw [strictCbAugF_apply_zero, roosNormAugF_apply_zero]
    have haux : ∀ (j : I) (h : σ.first = j) (hle : σ.first ≤ j),
        ((K.X (n - (0 : ℕ))).map (homOfLE hle)).hom
          (transport K (by omega : n = n - (0 : ℕ)) σ.first ((limit.π (K.X n) σ.first).hom a)) =
          transport K (by omega : n = n - (0 : ℕ)) j ((limit.π (K.X n) j).hom a) := by
      rintro _ rfl hle
      rw [Subsingleton.elim (homOfLE hle) (𝟙 _), CategoryTheory.Functor.map_id]
      rfl
    exact haux σ.last σ.first_eq_last_zero _
  | succ p' =>
    rw [strictCbAugF_apply_succ, roosNormAugF_apply_succ]

end LimIso

section StrictCbFilt

/-- Carrier of the `k`-th brutal horizontal filtration of `strictCbTotal I K`. -/
abbrev StrictCbFiltCarr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) (i : I) :
    Type v :=
  ∀ c : { c : Chain I // k ≤ c.1 ∧ i ≤ c.2.first }, (K.X (n - (c.1.1 : ℤ))).obj c.1.2.last

/-- Carrier of the `k`-th graded piece of `strictCbTotal I K`. -/
abbrev StrictCbGrCarr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) (i : I) :
    Type v :=
  ∀ σ : { σ : StrictChain I k // i ≤ σ.first }, (K.X (n - (k : ℤ))).obj σ.1.last

private def scbFiltExt0 (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) (i : I) :
    StrictCbFiltCarr I K k n i →ₗ[A] StrictCbCarr I K n i :=
  LinearMap.pi fun ⟨c, hc⟩ =>
    if h : k ≤ c.1 then
      LinearMap.proj (⟨c, h, hc⟩ : { d : Chain I // k ≤ d.1 ∧ i ≤ d.2.first })
    else 0

private theorem scbFiltExt0_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ)
    (i : I) (x : StrictCbFiltCarr I K k n i) (c : { d : Chain I // i ≤ d.2.first }) :
    scbFiltExt0 I K k n i x c = if h : k ≤ c.1.1 then x ⟨c.1, h, c.2⟩ else 0 := by
  rcases c with ⟨c, hc⟩
  simp only [scbFiltExt0, LinearMap.pi_apply]
  split_ifs <;> rfl

private def scbFiltRes (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) (i : I) :
    StrictCbCarr I K n i →ₗ[A] StrictCbFiltCarr I K k n i :=
  LinearMap.pi fun c => LinearMap.proj (⟨c.1, c.2.2⟩ : { d : Chain I // i ≤ d.2.first })

private def scbFiltInclLM (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) (i : I) :
    StrictCbFiltCarr I K (k + 1) n i →ₗ[A] StrictCbFiltCarr I K k n i :=
  LinearMap.pi fun ⟨c, hc⟩ =>
    if h : k + 1 ≤ c.1 then
      LinearMap.proj (⟨c, h, hc.2⟩ : { d : Chain I // k + 1 ≤ d.1 ∧ i ≤ d.2.first })
    else 0

private theorem scbFiltInclLM_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ)
    (i : I) (x : StrictCbFiltCarr I K (k + 1) n i)
    (c : { d : Chain I // k ≤ d.1 ∧ i ≤ d.2.first }) :
    scbFiltInclLM I K k n i x c = if h : k + 1 ≤ c.1.1 then x ⟨c.1, h, c.2.2⟩ else 0 := by
  rcases c with ⟨c, hc⟩
  simp only [scbFiltInclLM, LinearMap.pi_apply]
  split_ifs <;> rfl

private def scbFiltSecLM (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) (i : I) :
    StrictCbGrCarr I K k n i →ₗ[A] StrictCbFiltCarr I K k n i :=
  LinearMap.pi fun ⟨⟨p, σ⟩, hσ⟩ =>
    if h : p = k then
      ((eqToHom (by subst h; rfl) : (K.X (n - (k : ℤ))).obj (h ▸ σ).last ⟶
        (K.X (n - (p : ℤ))).obj σ.last).hom).comp
        (LinearMap.proj (⟨h ▸ σ, by subst h; exact hσ.2⟩ :
          { τ : StrictChain I k // i ≤ τ.first }))
    else 0

private theorem scbFiltSecLM_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ)
    (i : I) (x : StrictCbGrCarr I K k n i) (p : ℕ) (σ : StrictChain I p)
    (hp : k ≤ p) (hσ : i ≤ σ.first) :
    scbFiltSecLM I K k n i x ⟨⟨p, σ⟩, hp, hσ⟩ =
      if h : p = k then
        (eqToHom (by subst h; rfl) : (K.X (n - (k : ℤ))).obj (h ▸ σ).last ⟶
          (K.X (n - (p : ℤ))).obj σ.last).hom (x ⟨h ▸ σ, by subst h; exact hσ⟩)
      else 0 := by
  simp only [scbFiltSecLM, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The `k`-th brutal horizontal filtration subcomplex of `strictCbTotal I K`. -/
private def strictCbFilt (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    CochainComplex (I ⥤ ModuleCat.{v} A) ℤ where
  X n :=
    { obj i := ModuleCat.of A (StrictCbFiltCarr I K k n i)
      map f := ModuleCat.ofHom (LinearMap.pi fun c =>
        LinearMap.proj (⟨c.1, c.2.1, le_trans (leOfHom f) c.2.2⟩ :
          { d : Chain I // k ≤ d.1 ∧ _ ≤ d.2.first }))
      map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
  d n m :=
    { app i := ModuleCat.ofHom ((scbFiltRes I K k m i).comp
        ((strictCbD I K i n m).hom.comp (scbFiltExt0 I K k n i)))
      naturality i₁ i₂ f := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ⟨c, hc⟩ => by
        have heq : mapCb I K f n (scbFiltExt0 I K k n i₁ x) =
            scbFiltExt0 I K k n i₂ (fun d => x ⟨d.1, d.2.1, le_trans (leOfHom f) d.2.2⟩) := by
          funext d
          rw [mapCb_apply, scbFiltExt0_apply, scbFiltExt0_apply]
        have hnat := congrArg (fun g => (g.hom (scbFiltExt0 I K k n i₁ x)) ⟨c, hc.2⟩)
          ((((strictCbTotal (A := A) I).obj K).d n m).naturality f)
        change ((strictCbD I K i₂ n m).hom
            (scbFiltExt0 I K k n i₂ (fun d => x ⟨d.1, d.2.1, le_trans (leOfHom f) d.2.2⟩)))
            ⟨c, hc.2⟩ =
          ((strictCbD I K i₁ n m).hom (scbFiltExt0 I K k n i₁ x))
            ⟨c, le_trans (leOfHom f) hc.2⟩
        rw [← heq]
        exact hnat) }
  shape n m h := by
    have h' : ¬ n + 1 = m := h
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => ?_)
    simp [strictCbD, roosNormD, h']
  d_comp_d' n m l hnm hml := by
    have hnm' : n + 1 = m := hnm
    have hml' : m + 1 = l := hml
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ⟨c, hc⟩ => ?_)
    have hclosed : scbFiltExt0 I K k m i (scbFiltRes I K k m i
        ((strictCbD I K i n m).hom (scbFiltExt0 I K k n i x))) =
        (strictCbD I K i n m).hom (scbFiltExt0 I K k n i x) := by
      funext ⟨⟨p, σ⟩, hσ⟩
      rw [scbFiltExt0_apply]
      by_cases hp : k ≤ p
      · simp only [hp, ↓reduceDIte]; rfl
      · simp only [hp, ↓reduceDIte]
        symm
        cases p with
        | zero =>
          rw [strictCbD_apply_zero I K i hnm', scbFiltExt0_apply]
          simp only [hp, ↓reduceDIte, map_zero]
        | succ p' =>
          rw [strictCbD_apply_succ I K i hnm', scbFiltExt0_apply]
          have hp' : ¬ k ≤ p' := by omega
          simp only [hp, ↓reduceDIte, map_zero, smul_zero, zero_add]
          exact Finset.sum_eq_zero fun j _ => by
            rw [scbFiltExt0_apply]
            simp only [hp', ↓reduceDIte, map_zero, smul_zero]
    change ((strictCbD I K i m l).hom (scbFiltExt0 I K k m i (scbFiltRes I K k m i
        ((strictCbD I K i n m).hom (scbFiltExt0 I K k n i x))))) ⟨c, hc.2⟩ = 0
    rw [hclosed]
    exact congrArg (fun g => (g.hom (scbFiltExt0 I K k n i x)) ⟨c, hc.2⟩)
      (strictCbD_comp_d I K i hnm' hml')

/-- The `k`-th graded piece of `strictCbTotal I K`. -/
private def strictCbGr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    CochainComplex (I ⥤ ModuleCat.{v} A) ℤ where
  X n :=
    { obj i := ModuleCat.of A (StrictCbGrCarr I K k n i)
      map f := ModuleCat.ofHom (LinearMap.pi fun σ =>
        LinearMap.proj (⟨σ.1, le_trans (leOfHom f) σ.2⟩ :
          { τ : StrictChain I k // _ ≤ τ.first }))
      map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
  d n m :=
    { app i := ModuleCat.ofHom (LinearMap.pi fun σ =>
        ((k : ℤ).negOnePow : ℤ) • (((K.d (n - k) (m - k)).app σ.1.last).hom.comp
          (LinearMap.proj σ)))
      naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
  shape n m h := by
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
    have h' : ¬ (n - (k : ℤ)) + 1 = m - (k : ℤ) := by
      intro heq; exact h (by change n + 1 = m; omega)
    change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.1.last).hom (x σ) = 0
    rw [K.shape (n - k) (m - k) h']
    simp
  d_comp_d' n m l _ _ := by
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
    change ((k : ℤ).negOnePow : ℤ) • ((K.d (m - k) (l - k)).app σ.1.last).hom
        (((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.1.last).hom (x σ)) = 0
    rw [map_zsmul]
    have hdd : ((K.d (n - k) (m - k) ≫ K.d (m - k) (l - k)).app σ.1.last).hom (x σ) = 0 := by
      rw [K.d_comp_d]; rfl
    have hdd' : ((K.d (m - k) (l - k)).app σ.1.last).hom
        (((K.d (n - k) (m - k)).app σ.1.last).hom (x σ)) = 0 := hdd
    rw [hdd', smul_zero, smul_zero]

private def strictCbFiltIncl (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    strictCbFilt I K (k + 1) ⟶ strictCbFilt I K k where
  f n :=
    { app i := ModuleCat.ofHom (scbFiltInclLM I K k n i)
      naturality i₁ i₂ f := ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbFiltCarr I K (k + 1) n i₁) =>
        funext fun ⟨c, hc⟩ => by
        change scbFiltInclLM I K k n i₂ (fun d => x ⟨d.1, d.2.1, le_trans (leOfHom f) d.2.2⟩)
            ⟨c, hc⟩ =
          scbFiltInclLM I K k n i₁ x ⟨c, hc.1, le_trans (leOfHom f) hc.2⟩
        rw [scbFiltInclLM_apply, scbFiltInclLM_apply]) }
  comm' n m hnm := by
    have hnm' : n + 1 = m := hnm
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbFiltCarr I K (k + 1) n i) =>
      funext fun ⟨c, hc⟩ => ?_)
    have heq : scbFiltExt0 I K k n i (scbFiltInclLM I K k n i x) =
        scbFiltExt0 I K (k + 1) n i x := by
      funext d
      rw [scbFiltExt0_apply, scbFiltExt0_apply]
      by_cases h' : k + 1 ≤ d.1.1
      · have h : k ≤ d.1.1 := by omega
        simp only [h, h', ↓reduceDIte, scbFiltInclLM_apply]
      · by_cases h : k ≤ d.1.1 <;> simp [h, h', scbFiltInclLM_apply]
    change ((strictCbD I K i n m).hom (scbFiltExt0 I K k n i (scbFiltInclLM I K k n i x)))
        ⟨c, hc.2⟩ =
      scbFiltInclLM I K k m i (scbFiltRes I K (k + 1) m i
        ((strictCbD I K i n m).hom (scbFiltExt0 I K (k + 1) n i x))) ⟨c, hc⟩
    rw [heq, scbFiltInclLM_apply]
    by_cases h : k + 1 ≤ c.1
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      rcases c with ⟨p, σ⟩
      cases p with
      | zero =>
        rw [strictCbD_apply_zero I K i hnm', scbFiltExt0_apply]
        have h0 : ¬ k + 1 ≤ 0 := by omega
        simp only [h0, ↓reduceDIte, map_zero]
      | succ p' =>
        rw [strictCbD_apply_succ I K i hnm', scbFiltExt0_apply]
        have hp : ¬ k + 1 ≤ p' + 1 := h
        have hp' : ¬ k + 1 ≤ p' := by omega
        simp only [hp, ↓reduceDIte, map_zero, smul_zero, zero_add]
        exact Finset.sum_eq_zero fun j _ => by
          rw [scbFiltExt0_apply]
          simp only [hp', ↓reduceDIte, map_zero, smul_zero]

private def strictCbFiltProj (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    strictCbFilt I K k ⟶ strictCbGr I K k where
  f n :=
    { app i := ModuleCat.ofHom (LinearMap.pi fun ⟨σ, hσ⟩ =>
        LinearMap.proj (⟨⟨k, σ⟩, le_rfl, hσ⟩ :
          { d : Chain I // k ≤ d.1 ∧ i ≤ d.2.first }))
      naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
  comm' n m hnm := by
    have hnm' : n + 1 = m := hnm
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbFiltCarr I K k n i) =>
      funext fun ⟨σ, hσ⟩ => ?_)
    change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom
        (x ⟨⟨k, σ⟩, le_rfl, hσ⟩) =
      ((strictCbD I K i n m).hom (scbFiltExt0 I K k n i x)) ⟨⟨k, σ⟩, hσ⟩
    symm
    cases k with
    | zero =>
      rw [strictCbD_apply_zero I K i hnm', scbFiltExt0_apply]
      simp
    | succ k' =>
      rw [strictCbD_apply_succ I K i hnm', scbFiltExt0_apply]
      have hlt : ¬ k' + 1 ≤ k' := by omega
      simp only [le_rfl, ↓reduceDIte]
      have hsum : ∑ j : Fin (k' + 2), ((j.val : ℤ).negOnePow : ℤ) •
          ((K.X (m - ((k' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
            (transport K (by omega : n - (k' : ℤ) = m - ((k' + 1 : ℕ) : ℤ))
              (σ.face j).last (scbFiltExt0 I K (k' + 1) n i x
                ⟨⟨k', σ.face j⟩, le_trans hσ (σ.first_le_face j)⟩)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [scbFiltExt0_apply]
          simp only [hlt, ↓reduceDIte, map_zero, smul_zero]
      rw [hsum, add_zero]

private def strictCbFiltShortComplex (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    ShortComplex (CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :=
  ShortComplex.mk (strictCbFiltIncl I K k) (strictCbFiltProj I K k) (by
    ext n i : 3
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbFiltCarr I K (k + 1) n i) =>
      funext fun ⟨σ, hσ⟩ => ?_)
    have h : ¬ k + 1 ≤ k := by omega
    change scbFiltInclLM I K k n i x ⟨⟨k, σ⟩, le_rfl, hσ⟩ = 0
    rw [scbFiltInclLM_apply]
    simp only [h, ↓reduceDIte])

private def strictCbFiltSplitting (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) :
    ((strictCbFiltShortComplex I K k).map
      (HomologicalComplex.eval (I ⥤ ModuleCat.{v} A) (ComplexShape.up ℤ) n)).Splitting where
  r :=
    { app i := ModuleCat.ofHom (LinearMap.pi fun ⟨c, hc⟩ =>
        LinearMap.proj (⟨c, Nat.le_of_succ_le hc.1, hc.2⟩ :
          { d : Chain I // k ≤ d.1 ∧ i ≤ d.2.first }))
      naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
  s :=
    { app i := ModuleCat.ofHom (scbFiltSecLM I K k n i)
      naturality i₁ i₂ f := ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbGrCarr I K k n i₁) =>
        funext fun ⟨⟨p, σ⟩, hp, hσ⟩ => by
          change scbFiltSecLM I K k n i₂ (fun τ => x ⟨τ.1, le_trans (leOfHom f) τ.2⟩)
              ⟨⟨p, σ⟩, hp, hσ⟩ =
            scbFiltSecLM I K k n i₁ x ⟨⟨p, σ⟩, hp, le_trans (leOfHom f) hσ⟩
          rw [scbFiltSecLM_apply I K k n i₂ _ p σ hp hσ,
            scbFiltSecLM_apply I K k n i₁ _ p σ hp (le_trans (leOfHom f) hσ)]) }
  f_r := by
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbFiltCarr I K (k + 1) n i) =>
      funext fun ⟨c, hc⟩ => ?_)
    change scbFiltInclLM I K k n i x ⟨c, Nat.le_of_succ_le hc.1, hc.2⟩ = x ⟨c, hc⟩
    rw [scbFiltInclLM_apply]
    simp only [hc.1, ↓reduceDIte]
  s_g := by
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbGrCarr I K k n i) =>
      funext fun ⟨σ, hσ⟩ => ?_)
    change scbFiltSecLM I K k n i x ⟨⟨k, σ⟩, le_rfl, hσ⟩ = x ⟨σ, hσ⟩
    rw [scbFiltSecLM_apply I K k n i x k σ le_rfl hσ]
    simp
  id := by
    ext i : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbFiltCarr I K k n i) =>
      funext fun ⟨⟨p, σ⟩, hp, hσ⟩ => ?_)
    change scbFiltInclLM I K k n i (fun ⟨c, hc⟩ => x ⟨c, Nat.le_of_succ_le hc.1, hc.2⟩)
        ⟨⟨p, σ⟩, hp, hσ⟩ +
      scbFiltSecLM I K k n i (fun ⟨τ, hτ⟩ => x ⟨⟨k, τ⟩, le_rfl, hτ⟩) ⟨⟨p, σ⟩, hp, hσ⟩ =
      x ⟨⟨p, σ⟩, hp, hσ⟩
    rw [scbFiltInclLM_apply, scbFiltSecLM_apply I K k n i _ p σ hp hσ]
    by_cases h2 : p = k
    · subst h2
      have h1 : ¬ p + 1 ≤ p := by omega
      simp only [h1, ↓reduceDIte, zero_add, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
    · have hp' : k ≤ p := hp
      have h1 : k + 1 ≤ p := by omega
      simp only [h1, h2, ↓reduceDIte, add_zero]

private def strictCbFiltZeroIso (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    strictCbFilt I K 0 ≅ (strictCbTotal (A := A) I).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    NatIso.ofComponents (fun i =>
      { hom := ModuleCat.ofHom (LinearMap.pi fun ⟨c, hc⟩ =>
          LinearMap.proj (⟨c, Nat.zero_le _, hc⟩ :
            { d : Chain I // 0 ≤ d.1 ∧ i ≤ d.2.first }))
        inv := ModuleCat.ofHom (LinearMap.pi fun ⟨c, hc⟩ =>
          LinearMap.proj (⟨c, hc.2⟩ : { d : Chain I // i ≤ d.2.first }))
        hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
        inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) })
      (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
    (fun n m _ => by
      ext i : 2
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : StrictCbFiltCarr I K 0 n i) =>
        funext fun ⟨c, hc⟩ => ?_)
      have heq : scbFiltExt0 I K 0 n i x =
          fun (d : { d : Chain I // i ≤ d.2.first }) => x ⟨d.1, Nat.zero_le _, d.2⟩ := by
        funext d; rw [scbFiltExt0_apply]; simp
      change ((strictCbD I K i n m).hom
          (fun (d : { d : Chain I // i ≤ d.2.first }) => x ⟨d.1, Nat.zero_le _, d.2⟩)) ⟨c, hc⟩ =
        ((strictCbD I K i n m).hom (scbFiltExt0 I K 0 n i x)) ⟨c, hc⟩
      rw [heq])

private theorem strictCbFilt_isZero [Finite I] (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    {k : ℕ} (hk : Nat.card I ≤ k) : IsZero (strictCbFilt I K k) := by
  rw [IsZero.iff_id_eq_zero]
  ext n i : 3
  refine ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun ⟨⟨_, σ⟩, hp, _⟩ =>
    absurd σ.length_lt (not_lt_of_ge (le_trans hk hp)))

section SnocHomotopy

open scoped Classical

/-- Retraction cone at degree `n` for `strictCbGrRetract`. -/
private def strictCbGrRetractCone (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) :
    Cone ((strictCbGr I K k).X n) where
  pt := ((roosNormTotal (A := A) I).obj (strictCbGr I K k)).X n
  π :=
    { app i := ModuleCat.ofHom (LinearMap.pi fun ⟨σ, _⟩ =>
        (transport K (by omega : (n - (0 : ℕ)) - (k : ℤ) = n - (k : ℤ)) σ.last).comp
          (((LinearMap.proj (⟨σ, le_rfl⟩ :
            { τ : StrictChain I k // (StrictChain.singleton σ.first).last ≤ τ.first }) :
            StrictCbGrCarr I K k (n - (0 : ℕ)) (StrictChain.singleton σ.first).last →ₗ[A] _)).comp
            (LinearMap.proj (⟨0, StrictChain.singleton σ.first⟩ : Chain I))))
      naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

/-- Retraction `roosNormTotal I (strictCbGr I K k) ⟶ lim (strictCbGr I K k)`. -/
private def strictCbGrRetract (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    (roosNormTotal (A := A) I).obj (strictCbGr I K k) ⟶
      ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj (strictCbGr I K k) where
  f n := limit.lift ((strictCbGr I K k).X n) (strictCbGrRetractCone I K k n)
  comm' n m hnm := by
    have hnm' : n + 1 = m := hnm
    refine limit.hom_ext fun i => ?_
    erw [Category.assoc, Category.assoc, limMap_π, limit.lift_π_assoc, limit.lift_π]
    refine ModuleCat.hom_ext (LinearMap.ext fun (y : RoosNormCarr I (strictCbGr I K k) n) =>
      funext fun ⟨σ, _⟩ => ?_)
    change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - (k : ℤ)) (m - (k : ℤ))).app σ.last).hom
        (transport K (by omega : (n - (0 : ℕ)) - (k : ℤ) = n - (k : ℤ)) σ.last
          (y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩)) =
      transport K (by omega : (m - (0 : ℕ)) - (k : ℤ) = m - (k : ℤ)) σ.last
        ((((roosNormD (strictCbGr I K k) n m).hom y) ⟨0, StrictChain.singleton σ.first⟩)
          ⟨σ, le_rfl⟩)
    rw [roosNormD_apply_zero (strictCbGr I K k) hnm']
    change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - (k : ℤ)) (m - (k : ℤ))).app σ.last).hom
        (transport K (by omega : (n - (0 : ℕ)) - (k : ℤ) = n - (k : ℤ)) σ.last
          (y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩)) =
      transport K (by omega : (m - (0 : ℕ)) - (k : ℤ) = m - (k : ℤ)) σ.last
        (((k : ℤ).negOnePow : ℤ) •
          ((K.d ((n - (0 : ℕ)) - (k : ℤ)) ((m - (0 : ℕ)) - (k : ℤ))).app σ.last).hom
            (y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩))
    rw [map_zsmul, transport_d K
      (by omega : (n - (0 : ℕ)) - (k : ℤ) = n - (k : ℤ))
      (by omega : (m - (0 : ℕ)) - (k : ℤ) = m - (k : ℤ))]

/-- Component of the `snoc` contracting homotopy on `roosNormTotal I (strictCbGr I K k)`. -/
private def strictCbGrSnocLM (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ)
    {m n : ℤ} (hnm : n + 1 = m) :
    RoosNormCarr I (strictCbGr I K k) m →ₗ[A] RoosNormCarr I (strictCbGr I K k) n :=
  LinearMap.pi fun ⟨p, τ⟩ => LinearMap.pi fun ⟨σ, _⟩ =>
    if hlt : τ.last < σ.first then
      (((p + 1 : ℕ) : ℤ).negOnePow : ℤ) •
        ((transport K (by omega : (m - ((p + 1 : ℕ) : ℤ)) - (k : ℤ) = (n - (p : ℤ)) - (k : ℤ))
          σ.last).comp
          (((LinearMap.proj (⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩ :
            { ρ : StrictChain I k // (τ.snoc σ.first hlt).last ≤ ρ.first }) :
            StrictCbGrCarr I K k (m - ((p + 1 : ℕ) : ℤ)) (τ.snoc σ.first hlt).last →ₗ[A] _)).comp
            (LinearMap.proj (⟨p + 1, τ.snoc σ.first hlt⟩ : Chain I))))
    else 0

private theorem strictCbGrSnocLM_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ)
    {m n : ℤ} (hnm : n + 1 = m) (y : RoosNormCarr I (strictCbGr I K k) m)
    (p : ℕ) (τ : StrictChain I p) (σ : StrictChain I k) (hτσ : τ.last ≤ σ.first) :
    strictCbGrSnocLM I K k hnm y ⟨p, τ⟩ ⟨σ, hτσ⟩ =
      if hlt : τ.last < σ.first then
        (((p + 1 : ℕ) : ℤ).negOnePow : ℤ) •
          transport K (by omega : (m - ((p + 1 : ℕ) : ℤ)) - (k : ℤ) = (n - (p : ℤ)) - (k : ℤ))
            σ.last (y ⟨p + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)
      else 0 := by
  dsimp only [strictCbGrSnocLM]
  change (if hlt : τ.last < σ.first then
      (((p + 1 : ℕ) : ℤ).negOnePow : ℤ) •
        ((transport K (by omega : (m - ((p + 1 : ℕ) : ℤ)) - (k : ℤ) = (n - (p : ℤ)) - (k : ℤ))
          σ.last).comp
          (((LinearMap.proj (⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩ :
            { ρ : StrictChain I k // (τ.snoc σ.first hlt).last ≤ ρ.first }) :
            StrictCbGrCarr I K k (m - ((p + 1 : ℕ) : ℤ)) (τ.snoc σ.first hlt).last →ₗ[A] _)).comp
            (LinearMap.proj (⟨p + 1, τ.snoc σ.first hlt⟩ : Chain I))))
    else 0) y = _
  split_ifs <;> rfl

private theorem transport_strictCbGr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ)
    {a b : ℤ} (h : a = b) (i : I) (x : ((strictCbGr I K k).X a).obj i)
    (σ : { τ : StrictChain I k // i ≤ τ.first }) :
    transport (strictCbGr I K k) h i x σ =
      transport K (by omega : a - (k : ℤ) = b - (k : ℤ)) σ.1.last (x σ) := by
  subst h; simp

/-- `(roosNormAug I).app (strictCbGr I K k)` is a homotopy equivalence via the `snoc` homotopy. -/
private def roosNormAug_strictCbGr_homotopyEquiv
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    HomotopyEquiv
      (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj (strictCbGr I K k))
      ((roosNormTotal (A := A) I).obj (strictCbGr I K k)) := by
  let α := (roosNormAug (A := A) I).app (strictCbGr I K k)
  let β := strictCbGrRetract I K k
  have hαβ : α ≫ β = 𝟙 _ := by
    ext n : 1
    refine limit.hom_ext fun i => ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.id_comp, Category.assoc]
    change ((roosNormAug (A := A) I).app (strictCbGr I K k)).f n ≫ (β.f n ≫ limit.π _ i) =
      limit.π _ i
    rw [roosNormAug_app_f]
    have hβπ : β.f n ≫ limit.π ((strictCbGr I K k).X n) i =
        (strictCbGrRetractCone I K k n).π.app i :=
      limit.lift_π (strictCbGrRetractCone I K k n) i
    rw [hβπ]
    refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun ⟨σ, hi⟩ => ?_)
    change transport K (by omega : (n - (0 : ℕ)) - (k : ℤ) = n - (k : ℤ)) σ.last
        (transport (strictCbGr I K k) (by omega : n = n - (0 : ℕ)) σ.first
          ((limit.π ((strictCbGr I K k).X n) σ.first).hom z) ⟨σ, le_rfl⟩) =
      ((limit.π ((strictCbGr I K k).X n) i).hom z) ⟨σ, hi⟩
    rw [transport_strictCbGr, transport_trans, transport_rfl]
    have hw := congrArg (fun g => (g.hom z) ⟨σ, le_rfl⟩)
      (limit.w ((strictCbGr I K k).X n) (homOfLE hi))
    exact hw.symm
  let H : Homotopy (𝟙 _) (β ≫ α) :=
    { hom m n := if hnm : n + 1 = m then ModuleCat.ofHom (strictCbGrSnocLM I K k hnm) else 0
      zero m n h := by
        have h' : ¬ n + 1 = m := h
        simp only [h', ↓reduceDIte]
      comm n := by
        rw [dNext_eq _ (rfl : n + 1 = n + 1), prevD_eq _ (by omega : (n - 1) + 1 = n)]
        simp only [show (n - 1) + 1 = n by omega, ↓reduceDIte]
        refine ModuleCat.hom_ext (LinearMap.ext fun (y : RoosNormCarr I (strictCbGr I K k) n) =>
          funext fun ⟨p, τ⟩ => funext fun ⟨σ, hτσ⟩ => ?_)
        have hβα_zero : ∀ (τ₀ : StrictChain I 0) (h₀ : τ₀.last ≤ σ.first),
            (((β ≫ α).f n).hom y ⟨0, τ₀⟩) ⟨σ, h₀⟩ =
              y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩ := by
          intro τ₀ h₀
          rw [HomologicalComplex.comp_f]
          change (((roosNormAug (A := A) I).app (strictCbGr I K k)).f n).hom ((β.f n).hom y)
              ⟨0, τ₀⟩ ⟨σ, h₀⟩ = _
          rw [roosNormAug_app_f]
          change transport (strictCbGr I K k) (by omega : n = n - (0 : ℕ)) τ₀.last
              ((limit.π ((strictCbGr I K k).X n) τ₀.last).hom ((β.f n).hom y)) ⟨σ, h₀⟩ = _
          rw [transport_strictCbGr]
          have hπ := congrArg (fun g => (g.hom y) ⟨σ, h₀⟩)
            (limit.lift_π (strictCbGrRetractCone I K k n) τ₀.last)
          change transport K (by omega : n - (k : ℤ) = (n - (0 : ℕ)) - (k : ℤ)) σ.last
              (((limit.lift ((strictCbGr I K k).X n) (strictCbGrRetractCone I K k n) ≫
                limit.π ((strictCbGr I K k).X n) τ₀.last).hom y) ⟨σ, h₀⟩) = _
          rw [hπ]
          change transport K (by omega : n - (k : ℤ) = (n - (0 : ℕ)) - (k : ℤ)) σ.last
              (transport K (by omega : (n - (0 : ℕ)) - (k : ℤ) = n - (k : ℤ)) σ.last
                (y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩)) = _
          rw [transport_trans, transport_rfl]
        change y ⟨p, τ⟩ ⟨σ, hτσ⟩ =
          strictCbGrSnocLM I K k (rfl : n + 1 = n + 1)
            ((roosNormD (strictCbGr I K k) n (n + 1)).hom y) ⟨p, τ⟩ ⟨σ, hτσ⟩ +
          (((roosNormD (strictCbGr I K k) (n - 1) n).hom
            (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y)) ⟨p, τ⟩) ⟨σ, hτσ⟩ +
          (((β ≫ α).f n).hom y ⟨p, τ⟩) ⟨σ, hτσ⟩
        cases p with
        | zero =>
          rw [hβα_zero τ hτσ, strictCbGrSnocLM_apply,
            roosNormD_apply_zero (strictCbGr I K k) (by omega : (n - 1) + 1 = n)]
          change y ⟨0, τ⟩ ⟨σ, hτσ⟩ =
            (if hlt : τ.last < σ.first then
              (((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                transport K (by omega : ((n + 1) - ((0 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  (n - (0 : ℕ)) - (k : ℤ)) σ.last
                  (((roosNormD (strictCbGr I K k) n (n + 1)).hom y)
                    ⟨1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)
            else 0) +
            ((k : ℤ).negOnePow : ℤ) •
              ((K.d (((n - 1) - (0 : ℕ)) - (k : ℤ)) ((n - (0 : ℕ)) - (k : ℤ))).app σ.last).hom
                (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y ⟨0, τ⟩ ⟨σ, hτσ⟩) +
            y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩
          rw [strictCbGrSnocLM_apply]
          by_cases hlt : τ.last < σ.first
          · simp only [hlt, ↓reduceDIte]
            rw [roosNormD_apply_succ (strictCbGr I K k) (rfl : n + 1 = n + 1)]
            change y ⟨0, τ⟩ ⟨σ, hτσ⟩ =
              (((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                transport K (by omega : ((n + 1) - ((0 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  (n - (0 : ℕ)) - (k : ℤ)) σ.last
                  ((((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) • (((k : ℤ).negOnePow : ℤ) •
                    ((K.d ((n - ((0 + 1 : ℕ) : ℤ)) - (k : ℤ))
                      (((n + 1) - ((0 + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                      (y ⟨1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)) +
                  ∑ j : Fin 2, ((j.val : ℤ).negOnePow : ℤ) •
                    (transport (strictCbGr I K k)
                      (by omega : n - (0 : ℕ) = (n + 1) - ((0 + 1 : ℕ) : ℤ))
                      ((τ.snoc σ.first hlt).face j).last
                      (y ⟨0, (τ.snoc σ.first hlt).face j⟩)
                      ⟨σ, le_trans ((τ.snoc σ.first hlt).faceLastLe j)
                        (le_of_eq (τ.snoc_last σ.first hlt))⟩)) +
              ((k : ℤ).negOnePow : ℤ) •
                ((K.d (((n - 1) - (0 : ℕ)) - (k : ℤ)) ((n - (0 : ℕ)) - (k : ℤ))).app σ.last).hom
                  ((((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                    transport K (by omega : (n - ((0 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                      ((n - 1) - (0 : ℕ)) - (k : ℤ)) σ.last
                      (y ⟨1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)) +
              y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩
            simp only [map_add, map_zsmul, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
              Nat.cast_zero, Nat.cast_one, Int.negOnePow_zero, Int.negOnePow_one,
              Units.val_one, Units.val_neg, one_smul, transport_strictCbGr, transport_trans,
              transport_rfl]
            have hf0 : (τ.snoc σ.first hlt).face 0 = StrictChain.singleton σ.first := by
              ext m
              have hm : m = 0 := Fin.ext (by omega)
              subst hm
              change (τ.snoc σ.first hlt).last = σ.first
              exact τ.snoc_last σ.first hlt
            have hf1 : (τ.snoc σ.first hlt).face 1 = τ := τ.snoc_face_last σ.first hlt
            have hy0 : ∀ (ρ : StrictChain I 0) (hρ : ρ = StrictChain.singleton σ.first)
                (h : ρ.last ≤ σ.first),
                y ⟨0, ρ⟩ ⟨σ, h⟩ = y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩ := by
              rintro _ rfl _; rfl
            have hy1 : ∀ (ρ : StrictChain I 0) (hρ : ρ = τ) (h : ρ.last ≤ σ.first),
                y ⟨0, ρ⟩ ⟨σ, h⟩ = y ⟨0, τ⟩ ⟨σ, hτσ⟩ := by
              rintro _ rfl _; rfl
            rw [hy0 ((τ.snoc σ.first hlt).face 0) hf0 _, hy1 ((τ.snoc σ.first hlt).face 1) hf1 _,
              transport_d K
              (by omega : (n - ((0 + 1 : ℕ) : ℤ)) - (k : ℤ) = ((n - 1) - (0 : ℕ)) - (k : ℤ))
              (by omega : ((n + 1) - ((0 + 1 : ℕ) : ℤ)) - (k : ℤ) = (n - (0 : ℕ)) - (k : ℤ))]
            have hneg : (((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) = -1 := by simp
            rw [hneg]
            simp only [neg_one_smul, smul_neg]
            abel
          · simp only [hlt, ↓reduceDIte, map_zero, smul_zero, zero_add]
            have heq : τ.last = σ.first := eq_of_le_of_not_lt hτσ hlt
            have hτs : τ = StrictChain.singleton σ.first := by
              rw [τ.singleton_of_zero, heq]
            have haux : ∀ (ρ : StrictChain I 0) (hρ : ρ = StrictChain.singleton σ.first)
                (h : ρ.last ≤ σ.first),
                y ⟨0, ρ⟩ ⟨σ, h⟩ = y ⟨0, StrictChain.singleton σ.first⟩ ⟨σ, le_rfl⟩ := by
              rintro _ rfl _; rfl
            exact haux τ hτs hτσ
        | succ p' =>
          have hβα_succ : (((β ≫ α).f n).hom y ⟨p' + 1, τ⟩) ⟨σ, hτσ⟩ = 0 := by
            rw [HomologicalComplex.comp_f]
            change (((roosNormAug (A := A) I).app (strictCbGr I K k)).f n).hom ((β.f n).hom y)
                ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ = 0
            rw [roosNormAug_app_f]
            rfl
          rw [hβα_succ, add_zero, strictCbGrSnocLM_apply,
            roosNormD_apply_succ (strictCbGr I K k) (by omega : (n - 1) + 1 = n)]
          have hsum_eval : ∀ (m : ℤ) (g : Fin (p' + 2) → ((strictCbGr I K k).X m).obj τ.last),
              (∑ j : Fin (p' + 2), g j) ⟨σ, hτσ⟩ = ∑ j : Fin (p' + 2), g j ⟨σ, hτσ⟩ :=
            fun _ g => Finset.sum_apply ⟨σ, hτσ⟩ Finset.univ g
          change y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ =
            (if hlt : τ.last < σ.first then
              (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                transport K (by omega : ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                  (((roosNormD (strictCbGr I K k) n (n + 1)).hom y)
                    ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)
            else 0) +
            ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) • (((k : ℤ).negOnePow : ℤ) •
              ((K.d (((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))
                ((n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩)) +
            (∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
              (((strictCbGr I K k).X (n - ((p' + 1 : ℕ) : ℤ))).map (τ.faceLastHom j)).hom
                (transport (strictCbGr I K k)
                  (by omega : (n - 1) - (p' : ℤ) = n - ((p' + 1 : ℕ) : ℤ)) (τ.face j).last
                  (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y ⟨p', τ.face j⟩)))
              ⟨σ, hτσ⟩)
          rw [hsum_eval]
          change y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ =
            (if hlt : τ.last < σ.first then
              (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                transport K (by omega : ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                  (((roosNormD (strictCbGr I K k) n (n + 1)).hom y)
                    ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)
            else 0) +
            ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) • (((k : ℤ).negOnePow : ℤ) •
              ((K.d (((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))
                ((n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩)) +
            ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
              (transport (strictCbGr I K k)
                (by omega : (n - 1) - (p' : ℤ) = n - ((p' + 1 : ℕ) : ℤ)) (τ.face j).last
                (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y ⟨p', τ.face j⟩)
                ⟨σ, le_trans (τ.faceLastLe j) hτσ⟩))
          rw [strictCbGrSnocLM_apply]
          by_cases hlt : τ.last < σ.first
          · simp only [hlt, ↓reduceDIte]
            rw [roosNormD_apply_succ (strictCbGr I K k) (rfl : n + 1 = n + 1)]
            have hsum_eval' : ∀ (g : Fin (p' + 3) →
                ((strictCbGr I K k).X ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))).obj
                  (τ.snoc σ.first hlt).last),
                (∑ j : Fin (p' + 3), g j) ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩ =
                  ∑ j : Fin (p' + 3), g j ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩ :=
              fun g => Finset.sum_apply ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩ Finset.univ g
            change y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ =
              (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                transport K (by omega : ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                  ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) • (((k : ℤ).negOnePow : ℤ) •
                    ((K.d ((n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))
                      (((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                      (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)) +
                  (∑ j : Fin (p' + 3), ((j.val : ℤ).negOnePow : ℤ) •
                    (((strictCbGr I K k).X ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))).map
                      ((τ.snoc σ.first hlt).faceLastHom j)).hom
                      (transport (strictCbGr I K k)
                        (by omega : n - ((p' + 1 : ℕ) : ℤ) = (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))
                        ((τ.snoc σ.first hlt).face j).last
                        (y ⟨p' + 1, (τ.snoc σ.first hlt).face j⟩)))
                    ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩) +
              ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) • (((k : ℤ).negOnePow : ℤ) •
                ((K.d (((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))
                  ((n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                  ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                    transport K (by omega : (n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                      ((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                      (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩))) +
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                (transport (strictCbGr I K k)
                  (by omega : (n - 1) - (p' : ℤ) = n - ((p' + 1 : ℕ) : ℤ)) (τ.face j).last
                  (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y ⟨p', τ.face j⟩)
                  ⟨σ, le_trans (τ.faceLastLe j) hτσ⟩))
            rw [hsum_eval']
            change y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ =
              (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                transport K (by omega : ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                  ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) • (((k : ℤ).negOnePow : ℤ) •
                    ((K.d ((n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))
                      (((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                      (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)) +
                  ∑ j : Fin (p' + 3), ((j.val : ℤ).negOnePow : ℤ) •
                    (transport (strictCbGr I K k)
                      (by omega : n - ((p' + 1 : ℕ) : ℤ) = (n + 1) - ((p' + 1 + 1 : ℕ) : ℤ))
                      ((τ.snoc σ.first hlt).face j).last
                      (y ⟨p' + 1, (τ.snoc σ.first hlt).face j⟩)
                      ⟨σ, le_trans ((τ.snoc σ.first hlt).faceLastLe j)
                        (le_of_eq (τ.snoc_last σ.first hlt))⟩)) +
              ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) • (((k : ℤ).negOnePow : ℤ) •
                ((K.d (((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))
                  ((n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                  ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                    transport K (by omega : (n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                      ((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                      (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩))) +
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                (transport (strictCbGr I K k)
                  (by omega : (n - 1) - (p' : ℤ) = n - ((p' + 1 : ℕ) : ℤ)) (τ.face j).last
                  (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y ⟨p', τ.face j⟩)
                  ⟨σ, le_trans (τ.faceLastLe j) hτσ⟩))
            simp only [map_add, map_zsmul, map_sum, transport_strictCbGr, transport_trans,
              transport_rfl]
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_last, Fin.val_castSucc]
            have hflast : (τ.snoc σ.first hlt).face (Fin.last (p' + 2)) = τ :=
              τ.snoc_face_last σ.first hlt
            have hylast : ∀ (ρ : StrictChain I (p' + 1)) (hρ : ρ = τ) (h : ρ.last ≤ σ.first),
                y ⟨p' + 1, ρ⟩ ⟨σ, h⟩ = y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ := by
              rintro _ rfl _; rfl
            rw [hylast _ hflast _, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            have hsq : ∀ m : ℕ, (((m : ℤ).negOnePow : ℤ) * ((m : ℤ).negOnePow : ℤ)) = 1 :=
              fun m => by
                rcases Int.units_eq_one_or (m : ℤ).negOnePow with h | h <;> simp [h]
            have hycoef : ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) *
                (((p' + 2 : ℕ) : ℤ).negOnePow : ℤ)) • y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ =
                y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ := by
              rw [show (p' + 1 + 1 : ℕ) = p' + 2 by omega, hsq (p' + 2), one_smul]
            rw [hycoef]
            have hvert :
                ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) * (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ)) •
                  ((k : ℤ).negOnePow : ℤ) •
                  transport K (by omega : ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                    (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                    (((K.d ((n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))
                      (((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                      (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)) +
                ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((k : ℤ).negOnePow : ℤ)) •
                  (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                  ((K.d (((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))
                    ((n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                    (transport K (by omega : (n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                      ((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                      (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)) = 0 := by
              rw [transport_d K
                (by omega : (n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  ((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))
                (by omega : ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                  (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)),
                smul_smul, smul_smul, ← add_smul]
              have hs : ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) *
                  (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((k : ℤ).negOnePow : ℤ) +
                  (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((k : ℤ).negOnePow : ℤ) *
                  (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ)) = 0 := by
                rw [show ((p' + 1 + 1 : ℕ) : ℤ) = ((p' + 1 : ℕ) : ℤ) + 1 by omega,
                  Int.negOnePow_succ]
                simp only [Units.val_neg]
                ring
              rw [hs, zero_smul]
            have hsum :
                (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                  ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                    y ⟨p' + 1, (τ.snoc σ.first hlt).face j.castSucc⟩
                      ⟨σ, le_trans ((τ.snoc σ.first hlt).faceLastLe j.castSucc)
                        (le_of_eq (τ.snoc_last σ.first hlt))⟩ +
                ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                  transport K (by omega : ((n - 1) - (p' : ℤ)) - (k : ℤ) =
                    (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                    (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y
                      ⟨p', τ.face j⟩ ⟨σ, le_trans (τ.faceLastLe j) hτσ⟩) = 0 := by
              rw [Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hltj : (τ.face j).last < σ.first := lt_of_le_of_lt (τ.faceLastLe j) hlt
              rw [strictCbGrSnocLM_apply]
              simp only [hltj, ↓reduceDIte, map_zsmul, transport_trans, transport_rfl, smul_smul]
              have hf : (τ.snoc σ.first hlt).face j.castSucc = (τ.face j).snoc σ.first hltj :=
                τ.snoc_face_castSucc σ.first hlt j
              have hyj : ∀ (ρ : StrictChain I (p' + 1)) (hρ : ρ = (τ.face j).snoc σ.first hltj)
                  (h : ρ.last ≤ σ.first),
                  y ⟨p' + 1, ρ⟩ ⟨σ, h⟩ =
                    y ⟨p' + 1, (τ.face j).snoc σ.first hltj⟩
                      ⟨σ, le_of_eq ((τ.face j).snoc_last σ.first hltj)⟩ := by
                rintro _ rfl _; rfl
              rw [hyj _ hf _, ← add_smul]
              have hs : (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((j.val : ℤ).negOnePow : ℤ) +
                  ((j.val : ℤ).negOnePow : ℤ) * (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) = 0 := by
                rw [show ((p' + 1 + 1 : ℕ) : ℤ) = ((p' + 1 : ℕ) : ℤ) + 1 by omega,
                  Int.negOnePow_succ]
                simp only [Units.val_neg]
                ring
              rw [hs, zero_smul]
            calc
              y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ = y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ + 0 + 0 := by abel
              _ = y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ +
                    (((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) * (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ)) •
                      ((k : ℤ).negOnePow : ℤ) •
                      transport K (by omega : ((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                        (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                        (((K.d ((n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))
                          (((n + 1) - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                          (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩)) +
                    ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((k : ℤ).negOnePow : ℤ)) •
                      (((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                      ((K.d (((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))
                        ((n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ))).app σ.last).hom
                        (transport K (by omega : (n - ((p' + 1 + 1 : ℕ) : ℤ)) - (k : ℤ) =
                          ((n - 1) - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                          (y ⟨p' + 1 + 1, τ.snoc σ.first hlt⟩ ⟨σ, le_of_eq (τ.snoc_last σ.first hlt)⟩))) +
                    ((((p' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                      ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                        y ⟨p' + 1, (τ.snoc σ.first hlt).face j.castSucc⟩
                          ⟨σ, le_trans ((τ.snoc σ.first hlt).faceLastLe j.castSucc)
                            (le_of_eq (τ.snoc_last σ.first hlt))⟩ +
                    ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                      transport K (by omega : ((n - 1) - (p' : ℤ)) - (k : ℤ) =
                        (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                        (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y
                          ⟨p', τ.face j⟩ ⟨σ, le_trans (τ.faceLastLe j) hτσ⟩)) := by
                  rw [hvert, hsum]
              _ = _ := by rw [smul_smul]; abel
          · simp only [hlt, ↓reduceDIte, map_zero, smul_zero, zero_add, transport_strictCbGr]
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_last]
            have heq : τ.last = σ.first := eq_of_le_of_not_lt hτσ hlt
            have hhead : ∑ j : Fin (p' + 1), ((j.castSucc.val : ℤ).negOnePow : ℤ) •
                transport K (by omega : ((n - 1) - (p' : ℤ)) - (k : ℤ) =
                  (n - ((p' + 1 : ℕ) : ℤ)) - (k : ℤ)) σ.last
                  (strictCbGrSnocLM I K k (by omega : (n - 1) + 1 = n) y
                    ⟨p', τ.face j.castSucc⟩ ⟨σ, le_trans (τ.faceLastLe j.castSucc) hτσ⟩) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hlast : (τ.face j.castSucc).last = τ.last := by
                  change τ.toFun (j.castSucc.succAbove (Fin.last p')) = τ.toFun (Fin.last (p' + 1))
                  rw [Fin.succAbove_of_le_castSucc _ _ (show j.castSucc ≤ (Fin.last p').castSucc by
                    change j.val ≤ p'; omega)]
                  rfl
                have hnlt : ¬ (τ.face j.castSucc).last < σ.first := by rw [hlast]; exact hlt
                rw [strictCbGrSnocLM_apply]
                simp only [hnlt, ↓reduceDIte, map_zero, smul_zero]
            rw [hhead, zero_add, strictCbGrSnocLM_apply]
            have hltlast : (τ.face (Fin.last (p' + 1))).last < σ.first := by
              rw [← heq]
              exact τ.strictMono (by rw [Fin.succAbove_last]; exact Fin.castSucc_lt_last _)
            simp only [hltlast, ↓reduceDIte, map_zsmul, transport_trans, transport_rfl, smul_smul]
            have hsq : (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) *
                (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) = 1 := by
              rcases Int.units_eq_one_or ((p' + 1 : ℕ) : ℤ).negOnePow with h | h <;> simp
            rw [hsq, one_smul]
            have hτ : (τ.face (Fin.last (p' + 1))).snoc σ.first hltlast = τ :=
              τ.snoc_face_last_of_last_eq σ.first heq
            have haux : ∀ (ρ : StrictChain I (p' + 1)) (hρ : ρ = τ) (h : ρ.last ≤ σ.first),
                y ⟨p' + 1, τ⟩ ⟨σ, hτσ⟩ = y ⟨p' + 1, ρ⟩ ⟨σ, h⟩ := by
              rintro _ rfl _; rfl
            exact haux _ hτ _ }
  exact { hom := α, inv := β, homotopyHomInvId := Homotopy.ofEq hαβ, homotopyInvHomId := H.symm }

end SnocHomotopy

local instance roosNormTotal_additive_res : (roosNormTotal (A := A) I).Additive where
  map_add := by
    intro K L f g
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

/-- `roosNormTotal I` preserves degreewise-split short exact sequences. -/
private theorem roosNormTotal_map_shortExact_of_splitting
    (S : ShortComplex (CochainComplex (I ⥤ ModuleCat.{v} A) ℤ))
    (σ : ∀ n, (S.map
      (HomologicalComplex.eval (I ⥤ ModuleCat.{v} A) (ComplexShape.up ℤ) n)).Splitting) :
    (S.map (roosNormTotal (A := A) I)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    ShortComplex.Splitting.shortExact
      { r := ModuleCat.ofHom (LinearMap.pi fun (c : Chain I) =>
          (((σ (n - (c.1 : ℤ))).r).app c.2.last).hom.comp (LinearMap.proj c))
        s := ModuleCat.ofHom (LinearMap.pi fun (c : Chain I) =>
          (((σ (n - (c.1 : ℤ))).s).app c.2.last).hom.comp (LinearMap.proj c))
        f_r := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun (c : Chain I) =>
          congrArg (fun g => (g.app c.2.last).hom (x c)) (σ (n - (c.1 : ℤ))).f_r)
        s_g := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun (c : Chain I) =>
          congrArg (fun g => (g.app c.2.last).hom (x c)) (σ (n - (c.1 : ℤ))).s_g)
        id := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun (c : Chain I) =>
          congrArg (fun g => (g.app c.2.last).hom (x c)) (σ (n - (c.1 : ℤ))).id) }

/-- `lim.mapHomologicalComplex` preserves degreewise-split short exact sequences. -/
private theorem lim_map_shortExact_of_splitting
    (S : ShortComplex (CochainComplex (I ⥤ ModuleCat.{v} A) ℤ))
    (σ : ∀ n, (S.map
      (HomologicalComplex.eval (I ⥤ ModuleCat.{v} A) (ComplexShape.up ℤ) n)).Splitting) :
    (S.map ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ))).ShortExact := by
  have : (lim : (I ⥤ ModuleCat.{v} A) ⥤ ModuleCat.{v} A).Additive :=
    preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    ShortComplex.Splitting.shortExact
      { r := lim.map (σ n).r
        s := lim.map (σ n).s
        f_r := by
          change lim.map ((S.map (HomologicalComplex.eval (I ⥤ ModuleCat.{v} A)
            (ComplexShape.up ℤ) n)).f) ≫ lim.map (σ n).r = 𝟙 _
          rw [← lim.map_comp, (σ n).f_r, lim.map_id]
        s_g := by
          change lim.map (σ n).s ≫ lim.map ((S.map (HomologicalComplex.eval (I ⥤ ModuleCat.{v} A)
            (ComplexShape.up ℤ) n)).g) = 𝟙 _
          rw [← lim.map_comp, (σ n).s_g, lim.map_id]
        id := by
          change lim.map (σ n).r ≫ lim.map ((S.map (HomologicalComplex.eval (I ⥤ ModuleCat.{v} A)
            (ComplexShape.up ℤ) n)).f) +
            lim.map ((S.map (HomologicalComplex.eval (I ⥤ ModuleCat.{v} A)
            (ComplexShape.up ℤ) n)).g) ≫ lim.map (σ n).s = 𝟙 _
          rw [← lim.map_comp, ← lim.map_comp, ← Functor.map_add, (σ n).id, lim.map_id] }

/-- For a finite poset `I`, the augmentation `lim ((strictCbTotal I).obj K) ⟶ roosNormTotal I
((strictCbTotal I).obj K)` is a quasi-isomorphism on every unbounded complex `K`. -/
theorem roosNormAug_strictCb_quasiIso [Finite I]
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    QuasiIso ((roosNormAug (A := A) I).app ((strictCbTotal (A := A) I).obj K)) := by
  have : (lim : (I ⥤ ModuleCat.{v} A) ⥤ ModuleCat.{v} A).Additive :=
    preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  have hstep : ∀ d : ℕ, d ≤ Nat.card I →
      QuasiIso ((roosNormAug (A := A) I).app (strictCbFilt I K (Nat.card I - d))) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, ← DerivedCategory.isIso_Q_map_iff_quasiIso]
      have hz : IsZero (strictCbFilt I K (Nat.card I)) := strictCbFilt_isZero I K le_rfl
      have h1 : IsZero (DerivedCategory.Q.obj
          (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj
            (strictCbFilt I K (Nat.card I)))) :=
        DerivedCategory.Q.map_isZero
          (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map_isZero hz)
      have h2 : IsZero (DerivedCategory.Q.obj
          ((roosNormTotal (A := A) I).obj (strictCbFilt I K (Nat.card I)))) :=
        DerivedCategory.Q.map_isZero ((roosNormTotal (A := A) I).map_isZero hz)
      exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩
    | succ d ih =>
      intro hd
      let k := Nat.card I - (d + 1)
      have hk1 : k + 1 = Nat.card I - d := by omega
      have hIH : QuasiIso ((roosNormAug (A := A) I).app (strictCbFilt I K (k + 1))) :=
        hk1 ▸ ih (by omega)
      have hGr : QuasiIso ((roosNormAug (A := A) I).app (strictCbGr I K k)) :=
        (roosNormAug_strictCbGr_homotopyEquiv I K k).quasiIso_hom
      let S := strictCbFiltShortComplex I K k
      let ψ : S.map ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)) ⟶
          S.map (roosNormTotal (A := A) I) :=
        { τ₁ := (roosNormAug (A := A) I).app (strictCbFilt I K (k + 1))
          τ₂ := (roosNormAug (A := A) I).app (strictCbFilt I K k)
          τ₃ := (roosNormAug (A := A) I).app (strictCbGr I K k)
          comm₁₂ := ((roosNormAug (A := A) I).naturality (strictCbFiltIncl I K k)).symm
          comm₂₃ := ((roosNormAug (A := A) I).naturality (strictCbFiltProj I K k)).symm }
      have : QuasiIso ψ.τ₁ := hIH
      have : QuasiIso ψ.τ₃ := hGr
      exact quasiIso_mid_of_shortExact ψ
        (lim_map_shortExact_of_splitting I S (strictCbFiltSplitting I K k))
        (roosNormTotal_map_shortExact_of_splitting I S (strictCbFiltSplitting I K k))
  have h0 : QuasiIso ((roosNormAug (A := A) I).app (strictCbFilt I K 0)) :=
    Nat.sub_self (Nat.card I) ▸ hstep (Nat.card I) le_rfl
  let e := strictCbFiltZeroIso I K
  have hnat := (roosNormAug (A := A) I).naturality e.hom
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso] at h0 ⊢
  have h1 : DerivedCategory.Q.map ((roosNormAug (A := A) I).app ((strictCbTotal (A := A) I).obj K)) =
      DerivedCategory.Q.map
        (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map e.inv) ≫
      DerivedCategory.Q.map ((roosNormAug (A := A) I).app (strictCbFilt I K 0)) ≫
      DerivedCategory.Q.map ((roosNormTotal (A := A) I).map e.hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← hnat, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [h1]
  exact IsIso.comp_isIso'
    (DerivedCategory.Q.mapIso (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex
      (.up ℤ)).mapIso e)).isIso_inv
    (IsIso.comp_isIso' h0 (DerivedCategory.Q.mapIso ((roosNormTotal (A := A) I).mapIso e)).isIso_hom)

end StrictCbFilt

end StrictCb

end Masullo.Foundations.PrismaticSite.RoosLimit
