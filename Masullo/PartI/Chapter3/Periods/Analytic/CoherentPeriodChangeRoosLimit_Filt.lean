module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.QuasiIso
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Flat
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Chains
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Filt_Imports

/-!
# Brutal horizontal filtration of the finite-width normalized Roos total complex

For a finite poset `I`, the brutal horizontal filtration `F_k (roosNormTotal I K)` (chains of
length `≥ k`) has `F_0 ≅ roosNormTotal I K`, `F_{Nat.card I} = 0`, and degreewise-split short
exact steps `0 → F_{k+1} → F_k → Gr_k → 0` with `Gr_k ≅ ∏_{σ : StrictChain I k} (ev_{σ.last} K)⟦-k⟧`.

By downward induction on `k` from `Nat.card I` to `0`, this yields three key stability theorems on
arbitrary unbounded cochain complexes:
* `roosNormTotal_quasiIso`: `roosNormTotal I` preserves quasi-isomorphisms;
* `roosNormTotal_kFlat`: `roosNormTotal I` carries valuewise K-flat complexes to K-flat complexes;
* `roosNormTotal_kInjective`: `roosNormTotal I` carries valuewise K-injective complexes to
  K-injective complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits DerivedCategory CoherentChange
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

section Filtration

universe v

variable {A : Type} [CommRing A] (I : Type) [PartialOrder I]

/-- Carrier of the `k`-th brutal horizontal filtration step (chains of length `≥ k`). -/
abbrev RoosFiltCarr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) : Type v :=
  ∀ c : { c : Chain I // k ≤ c.1 }, (K.X (n - (c.1.1 : ℤ))).obj c.1.2.last

/-- Carrier of the `k`-th graded piece (chains of length `= k`). -/
abbrev RoosGrCarr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) : Type v :=
  ∀ σ : StrictChain I k, (K.X (n - (k : ℤ))).obj σ.last

/-- Zero-extension from chains of length `≥ k` to all chains. -/
@[expose] def roosFiltExt0 (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) :
    RoosFiltCarr I K k n →ₗ[A] RoosNormCarr I K n :=
  LinearMap.pi fun d =>
    if h : k ≤ d.1 then LinearMap.proj (⟨d, h⟩ : { e : Chain I // k ≤ e.1 }) else 0

@[simp] theorem roosFiltExt0_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ)
    (x : RoosFiltCarr I K k n) (d : Chain I) :
    roosFiltExt0 I K k n x d = if h : k ≤ d.1 then x ⟨d, h⟩ else 0 := by
  simp only [roosFiltExt0, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Restriction from all chains to chains of length `≥ k`. -/
@[expose] def roosFiltRes (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) :
    RoosNormCarr I K n →ₗ[A] RoosFiltCarr I K k n :=
  LinearMap.pi fun c => LinearMap.proj c.1

@[simp] theorem roosFiltRes_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ)
    (x : RoosNormCarr I K n) (c : { d : Chain I // k ≤ d.1 }) :
    roosFiltRes I K k n x c = x c.1 := rfl

/-- The `k`-th brutal horizontal filtration subcomplex `F_k (roosNormTotal I K)`. -/
@[expose] def roosNormFilt (k : ℕ) :
    CochainComplex (I ⥤ ModuleCat.{v} A) ℤ ⥤ CochainComplex (ModuleCat.{v} A) ℤ where
  obj K :=
    { X n := ModuleCat.of A (RoosFiltCarr I K k n)
      d n m := ModuleCat.ofHom
        ((roosFiltRes I K k m).comp ((roosNormD K n m).hom.comp (roosFiltExt0 I K k n)))
      shape n m h := by
        have h' : ¬ n + 1 = m := h
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun c => ?_)
        simp [roosNormD, h']
      d_comp_d' n m l hnm hml := by
        have hnm' : n + 1 = m := hnm
        have hml' : m + 1 = l := hml
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ⟨c, hc⟩ => ?_)
        have hclosed : ∀ (y : RoosFiltCarr I K k n),
            roosFiltExt0 I K k m (roosFiltRes I K k m
              ((roosNormD K n m).hom (roosFiltExt0 I K k n y))) =
              (roosNormD K n m).hom (roosFiltExt0 I K k n y) := by
          intro y
          funext ⟨p, σ⟩
          rw [roosFiltExt0_apply]
          by_cases hp : k ≤ p
          · simp [hp]
          · simp only [hp, ↓reduceDIte]
            symm
            cases p with
            | zero =>
              rw [roosNormD_apply_zero K hnm', roosFiltExt0_apply]
              simp only [hp, ↓reduceDIte, map_zero]
            | succ p' =>
              rw [roosNormD_apply_succ K hnm', roosFiltExt0_apply]
              have hp' : ¬ k ≤ p' := by omega
              simp only [hp, ↓reduceDIte, map_zero, smul_zero, zero_add]
              exact Finset.sum_eq_zero fun j _ => by
                rw [roosFiltExt0_apply]
                simp only [hp', ↓reduceDIte, map_zero, smul_zero]
        change ((roosNormD K m l).hom (roosFiltExt0 I K k m (roosFiltRes I K k m
            ((roosNormD K n m).hom (roosFiltExt0 I K k n x))))) c = 0
        rw [hclosed x]
        exact congrFun (congrArg (fun f => f.hom (roosFiltExt0 I K k n x))
          (roosNormD_comp_d K hnm' hml')) c }
  map {K L} φ :=
    { f n := ModuleCat.ofHom (LinearMap.pi fun c =>
        ((φ.f (n - (c.1.1 : ℤ))).app c.1.2.last).hom.comp (LinearMap.proj c))
      comm' n m _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K k n) =>
          funext fun ⟨c, hc⟩ => ?_)
        have heq : roosFiltExt0 I L k n (fun e : { e : Chain I // k ≤ e.1 } =>
            ((φ.f (n - (e.1.1 : ℤ))).app e.1.2.last).hom (x e)) =
            (((roosNormTotal (A := A) I).map φ).f n).hom (roosFiltExt0 I K k n x) := by
          funext d
          rw [roosFiltExt0_apply]
          change (if h : k ≤ d.1 then ((φ.f (n - (d.1 : ℤ))).app d.2.last).hom (x ⟨d, h⟩) else 0) =
            ((φ.f (n - (d.1 : ℤ))).app d.2.last).hom (roosFiltExt0 I K k n x d)
          rw [roosFiltExt0_apply]
          split_ifs <;> simp
        have hcomm := congrFun (congrArg (fun f => f.hom (roosFiltExt0 I K k n x))
          (((roosNormTotal (A := A) I).map φ).comm n m)) c
        change ((roosNormD L n m).hom (roosFiltExt0 I L k n (fun e : { e : Chain I // k ≤ e.1 } =>
            ((φ.f (n - (e.1.1 : ℤ))).app e.1.2.last).hom (x e)))) c =
          ((φ.f (m - (c.1 : ℤ))).app c.2.last).hom
            (((roosNormD K n m).hom (roosFiltExt0 I K k n x)) c)
        rw [heq]
        exact hcomm }
  map_id _ := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)
  map_comp _ _ := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

/-- The `k`-th graded piece `Gr_k (roosNormTotal I K)` (chains of length `k`, with vertical
differential `(-1)^k • d_K`). -/
@[expose] def roosNormGr (k : ℕ) :
    CochainComplex (I ⥤ ModuleCat.{v} A) ℤ ⥤ CochainComplex (ModuleCat.{v} A) ℤ where
  obj K :=
    { X n := ModuleCat.of A (RoosGrCarr I K k n)
      d n m := ModuleCat.ofHom (LinearMap.pi fun σ =>
        ((k : ℤ).negOnePow : ℤ) • (((K.d (n - k) (m - k)).app σ.last).hom.comp
          (LinearMap.proj σ)))
      shape n m h := by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
        have h' : ¬ (n - (k : ℤ)) + 1 = m - (k : ℤ) := by
          intro heq; exact h (by change n + 1 = m; omega)
        change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom (x σ) = 0
        rw [K.shape (n - k) (m - k) h']
        simp
      d_comp_d' n m l _ _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
        change ((k : ℤ).negOnePow : ℤ) • ((K.d (m - k) (l - k)).app σ.last).hom
            (((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom (x σ)) = 0
        rw [map_zsmul]
        have hdd : ((K.d (n - k) (m - k) ≫ K.d (m - k) (l - k)).app σ.last).hom (x σ) = 0 := by
          rw [K.d_comp_d]; rfl
        have hdd' : ((K.d (m - k) (l - k)).app σ.last).hom
            (((K.d (n - k) (m - k)).app σ.last).hom (x σ)) = 0 := hdd
        rw [hdd', smul_zero, smul_zero] }
  map {K L} φ :=
    { f n := ModuleCat.ofHom (LinearMap.pi fun σ =>
        ((φ.f (n - k)).app σ.last).hom.comp (LinearMap.proj σ))
      comm' n m _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
        change ((k : ℤ).negOnePow : ℤ) • ((L.d (n - k) (m - k)).app σ.last).hom
            (((φ.f (n - k)).app σ.last).hom (x σ)) =
          ((φ.f (m - k)).app σ.last).hom
            (((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom (x σ))
        rw [map_zsmul]
        congr 1
        exact congrArg (fun f => (f.app σ.last).hom (x σ)) (φ.comm (n - k) (m - k)) }
  map_id _ := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)
  map_comp _ _ := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

/-- Componentwise inclusion `F_{k+1} →ₗ F_k`. -/
@[expose] def roosFiltInclLM (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) :
    RoosFiltCarr I K (k + 1) n →ₗ[A] RoosFiltCarr I K k n :=
  LinearMap.pi fun ⟨c, _⟩ =>
    if h : k + 1 ≤ c.1 then LinearMap.proj (⟨c, h⟩ : { d : Chain I // k + 1 ≤ d.1 }) else 0

@[simp] theorem roosFiltInclLM_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ)
    (x : RoosFiltCarr I K (k + 1) n) (c : { d : Chain I // k ≤ d.1 }) :
    roosFiltInclLM I K k n x c = if h : k + 1 ≤ c.1.1 then x ⟨c.1, h⟩ else 0 := by
  rcases c with ⟨c, hc⟩
  simp only [roosFiltInclLM, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Inclusion `F_{k+1} ⟶ F_k`. -/
@[expose] def roosNormFiltIncl (k : ℕ) : roosNormFilt (A := A) I (k + 1) ⟶ roosNormFilt (A := A) I k where
  app K :=
    { f n := ModuleCat.ofHom (roosFiltInclLM I K k n)
      comm' n m hnm := by
        have hnm' : n + 1 = m := hnm
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K (k + 1) n) =>
          funext fun ⟨c, hc⟩ => ?_)
        have heq : roosFiltExt0 I K k n (roosFiltInclLM I K k n x) =
            roosFiltExt0 I K (k + 1) n x := by
          funext d
          rw [roosFiltExt0_apply, roosFiltExt0_apply]
          by_cases h' : k + 1 ≤ d.1
          · have h : k ≤ d.1 := by omega
            simp only [h, h', ↓reduceDIte, roosFiltInclLM_apply]
          · by_cases h : k ≤ d.1 <;> simp [h, h']
        change ((roosNormD K n m).hom (roosFiltExt0 I K k n (roosFiltInclLM I K k n x))) c =
          roosFiltInclLM I K k m (roosFiltRes I K (k + 1) m
            ((roosNormD K n m).hom (roosFiltExt0 I K (k + 1) n x))) ⟨c, hc⟩
        rw [heq, roosFiltInclLM_apply]
        by_cases h : k + 1 ≤ c.1
        · simp only [h, ↓reduceDIte, roosFiltRes_apply]
        · simp only [h, ↓reduceDIte]
          rcases c with ⟨p, σ⟩
          cases p with
          | zero =>
            rw [roosNormD_apply_zero K hnm', roosFiltExt0_apply]
            have h0 : ¬ k + 1 ≤ 0 := by omega
            simp only [h0, ↓reduceDIte, map_zero]
          | succ p' =>
            rw [roosNormD_apply_succ K hnm', roosFiltExt0_apply]
            have hp : ¬ k + 1 ≤ p' + 1 := h
            have hp' : ¬ k + 1 ≤ p' := by omega
            simp only [hp, ↓reduceDIte, map_zero, smul_zero, zero_add]
            exact Finset.sum_eq_zero fun j _ => by
              rw [roosFiltExt0_apply]
              simp only [hp', ↓reduceDIte, map_zero, smul_zero] }
  naturality K L φ := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K (k + 1) n) =>
      funext fun ⟨c, hc⟩ => ?_)
    change roosFiltInclLM I L k n
        (fun d => ((φ.f (n - (d.1.1 : ℤ))).app d.1.2.last).hom (x d)) ⟨c, hc⟩ =
      ((φ.f (n - (c.1 : ℤ))).app c.2.last).hom (roosFiltInclLM I K k n x ⟨c, hc⟩)
    rw [roosFiltInclLM_apply, roosFiltInclLM_apply]
    by_cases h : k + 1 ≤ c.1
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, map_zero]

/-- Projection `F_k ⟶ Gr_k`. -/
@[expose] def roosNormFiltProj (k : ℕ) : roosNormFilt (A := A) I k ⟶ roosNormGr (A := A) I k where
  app K :=
    { f n := ModuleCat.ofHom (LinearMap.pi fun σ =>
        LinearMap.proj (⟨⟨k, σ⟩, le_rfl⟩ : { d : Chain I // k ≤ d.1 }))
      comm' n m hnm := by
        have hnm' : n + 1 = m := hnm
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K k n) =>
          funext fun σ => ?_)
        change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom
            (x ⟨⟨k, σ⟩, le_rfl⟩) =
          ((roosNormD K n m).hom (roosFiltExt0 I K k n x)) ⟨k, σ⟩
        symm
        cases k with
        | zero =>
          rw [roosNormD_apply_zero K hnm', roosFiltExt0_apply]
          simp
        | succ k' =>
          rw [roosNormD_apply_succ K hnm', roosFiltExt0_apply]
          have hlt : ¬ k' + 1 ≤ k' := by omega
          simp only [le_rfl, ↓reduceDIte]
          have hsum : ∑ j : Fin (k' + 2), ((j.val : ℤ).negOnePow : ℤ) •
              ((K.X (m - ((k' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                (transport K (by omega : n - (k' : ℤ) = m - ((k' + 1 : ℕ) : ℤ))
                  (σ.face j).last (roosFiltExt0 I K (k' + 1) n x ⟨k', σ.face j⟩)) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [roosFiltExt0_apply]
              simp only [hlt, ↓reduceDIte, map_zero, smul_zero]
          rw [hsum, add_zero] }
  naturality _ _ _ := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

/-- The filtration step `0 → F_{k+1} → F_k → Gr_k → 0` as a short complex. -/
@[expose] def roosNormFiltShortComplex (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{v} A) ℤ) :=
  ShortComplex.mk
    ((roosNormFiltIncl (A := A) I k).app K)
    ((roosNormFiltProj (A := A) I k).app K)
    (by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K (k + 1) n) =>
        funext fun σ => ?_)
      have h : ¬ k + 1 ≤ k := by omega
      change roosFiltInclLM I K k n x ⟨⟨k, σ⟩, le_rfl⟩ = 0
      rw [roosFiltInclLM_apply]
      simp only [h, ↓reduceDIte])

/-- Section `Gr_k →ₗ F_k` in degree `n`. -/
private def roosFiltSecLM (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) :
    RoosGrCarr I K k n →ₗ[A] RoosFiltCarr I K k n :=
  LinearMap.pi fun ⟨⟨p, σ⟩, _⟩ =>
    if h : p = k then
      ((eqToHom (by subst h; rfl) : (K.X (n - (k : ℤ))).obj (h ▸ σ).last ⟶
        (K.X (n - (p : ℤ))).obj σ.last).hom).comp (LinearMap.proj (h ▸ σ))
    else 0

private theorem roosFiltSecLM_apply (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ)
    (x : RoosGrCarr I K k n) (p : ℕ) (σ : StrictChain I p) (hp : k ≤ p) :
    roosFiltSecLM I K k n x ⟨⟨p, σ⟩, hp⟩ =
      if h : p = k then
        (eqToHom (by subst h; rfl) : (K.X (n - (k : ℤ))).obj (h ▸ σ).last ⟶
          (K.X (n - (p : ℤ))).obj σ.last).hom (x (h ▸ σ))
      else 0 := by
  simp only [roosFiltSecLM, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Degreewise splitting of the filtration short complex `0 → F_{k+1} → F_k → Gr_k → 0`. -/
def roosNormFiltSplitting (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) (n : ℤ) :
    ((roosNormFiltShortComplex (A := A) I K k).map
      (HomologicalComplex.eval (ModuleCat.{v} A) (ComplexShape.up ℤ) n)).Splitting where
  r := ModuleCat.ofHom (LinearMap.pi fun ⟨c, hc⟩ =>
    LinearMap.proj (⟨c, Nat.le_of_succ_le hc⟩ : { d : Chain I // k ≤ d.1 }))
  s := ModuleCat.ofHom (roosFiltSecLM I K k n)
  f_r := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K (k + 1) n) =>
      funext fun ⟨c, hc⟩ => ?_)
    change roosFiltInclLM I K k n x ⟨c, Nat.le_of_succ_le hc⟩ = x ⟨c, hc⟩
    rw [roosFiltInclLM_apply]
    simp only [hc, ↓reduceDIte]
  s_g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosGrCarr I K k n) =>
      funext fun σ => ?_)
    change roosFiltSecLM I K k n x ⟨⟨k, σ⟩, le_rfl⟩ = x σ
    rw [roosFiltSecLM_apply]
    simp
  id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K k n) =>
      funext fun ⟨⟨p, σ⟩, hp⟩ => ?_)
    change roosFiltInclLM I K k n (fun ⟨c, hc⟩ => x ⟨c, Nat.le_of_succ_le hc⟩) ⟨⟨p, σ⟩, hp⟩ +
      roosFiltSecLM I K k n (fun τ => x ⟨⟨k, τ⟩, le_rfl⟩) ⟨⟨p, σ⟩, hp⟩ = x ⟨⟨p, σ⟩, hp⟩
    rw [roosFiltInclLM_apply, roosFiltSecLM_apply]
    by_cases h2 : p = k
    · subst h2
      have h1 : ¬ p + 1 ≤ p := by omega
      simp only [h1, ↓reduceDIte, zero_add, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
    · have hp' : k ≤ p := hp
      have h1 : k + 1 ≤ p := by omega
      simp only [h1, h2, ↓reduceDIte, add_zero]

/-- The filtration step `0 → F_{k+1} → F_k → Gr_k → 0` is short exact. -/
theorem roosNormFilt_shortExact (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    (roosNormFiltShortComplex (A := A) I K k).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (roosNormFiltSplitting (A := A) I K k n).shortExact)

/-- `F_0` is naturally isomorphic to `roosNormTotal I`. -/
def roosNormFiltZeroIso : roosNormFilt (A := A) I 0 ≅ roosNormTotal (A := A) I :=
  NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents (fun n =>
      { hom := ModuleCat.ofHom (LinearMap.pi fun c =>
          LinearMap.proj (⟨c, Nat.zero_le _⟩ : { d : Chain I // 0 ≤ d.1 }))
        inv := ModuleCat.ofHom (LinearMap.pi fun c => LinearMap.proj c.1)
        hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)
        inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl) })
      (fun n m _ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosFiltCarr I K 0 n) =>
          funext fun c => ?_)
        have heq : roosFiltExt0 I K 0 n x = fun d => x ⟨d, Nat.zero_le _⟩ := by
          funext d; rw [roosFiltExt0_apply]; simp
        change ((roosNormD K n m).hom (fun d => x ⟨d, Nat.zero_le _⟩)) c =
          ((roosNormD K n m).hom (roosFiltExt0 I K 0 n x)) c
        rw [heq]))
    (fun _ => by
      ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl))

/-- For a finite poset `I`, `F_k = 0` whenever `Nat.card I ≤ k`. -/
theorem roosNormFilt_isZero [Finite I] (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    {k : ℕ} (hk : Nat.card I ≤ k) :
    IsZero ((roosNormFilt (A := A) I k).obj K) := by
  rw [IsZero.iff_id_eq_zero]
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun ⟨⟨_, σ⟩, hp⟩ =>
    absurd σ.length_lt (not_lt_of_ge (le_trans hk hp)))

/-- `Gr_k` is naturally isomorphic to the finite product of shifts `(ev_{σ.last} K)⟦-k⟧`. -/
def roosNormGrIsoPi (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (k : ℕ) :
    (roosNormGr (A := A) I k).obj K ≅
      ∏ᶜ (fun σ : StrictChain I k =>
        ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).obj
          K)⟦-(k : ℤ)⟧) := by
  let F : StrictChain I k → CochainComplex (ModuleCat.{v} A) ℤ := fun σ =>
    ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).obj K)⟦-(k : ℤ)⟧
  let c : Fan F := Fan.mk ((roosNormGr (A := A) I k).obj K) (fun σ =>
    { f n := ModuleCat.ofHom ((transport K (by omega : n - (k : ℤ) = n + -(k : ℤ)) σ.last).comp
        (LinearMap.proj σ))
      comm' n m _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosGrCarr I K k n) => ?_)
        change (((-(k : ℤ)).negOnePow : ℤ) • ((K.d (n + -(k : ℤ)) (m + -(k : ℤ))).app σ.last).hom
            (transport K (by omega : n - (k : ℤ) = n + -(k : ℤ)) σ.last (x σ))) =
          transport K (by omega : m - (k : ℤ) = m + -(k : ℤ)) σ.last
            (((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom (x σ))
        rw [map_zsmul, Int.negOnePow_neg,
          transport_d K (by omega : n - (k : ℤ) = n + -(k : ℤ))
            (by omega : m - (k : ℤ) = m + -(k : ℤ))] })
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun s =>
      { f n := ModuleCat.ofHom (LinearMap.pi fun σ =>
          (transport K (by omega : n + -(k : ℤ) = n - (k : ℤ)) σ.last).comp
            ((s.proj σ).f n).hom)
        comm' n m _ := by
          refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
          have hsc := congrArg (fun f => f.hom x) ((s.proj σ).comm n m)
          dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hsc
          change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom
              (transport K (by omega : n + -(k : ℤ) = n - (k : ℤ)) σ.last
                (((s.proj σ).f n).hom x)) =
            transport K (by omega : m + -(k : ℤ) = m - (k : ℤ)) σ.last
              (((s.proj σ).f m).hom ((s.pt.d n m).hom x))
          rw [← hsc]
          change ((k : ℤ).negOnePow : ℤ) • ((K.d (n - k) (m - k)).app σ.last).hom
              (transport K (by omega : n + -(k : ℤ) = n - (k : ℤ)) σ.last
                (((s.proj σ).f n).hom x)) =
            transport K (by omega : m + -(k : ℤ) = m - (k : ℤ)) σ.last
              (((-(k : ℤ)).negOnePow : ℤ) •
                ((K.d (n + -(k : ℤ)) (m + -(k : ℤ))).app σ.last).hom (((s.proj σ).f n).hom x))
          rw [map_zsmul, Int.negOnePow_neg,
            transport_d K (by omega : n + -(k : ℤ) = n - (k : ℤ))
              (by omega : m + -(k : ℤ) = m - (k : ℤ))] })
    (fun s σ => by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change transport K (by omega : n - (k : ℤ) = n + -(k : ℤ)) σ.last
          (transport K (by omega : n + -(k : ℤ) = n - (k : ℤ)) σ.last (((s.proj σ).f n).hom x)) =
        ((s.proj σ).f n).hom x
      rw [transport_trans, transport_rfl])
    (fun s g hg => by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
      have hσ := congrArg (fun f => (f.f n).hom x) (hg σ)
      change (g.f n).hom x σ =
        transport K (by omega : n + -(k : ℤ) = n - (k : ℤ)) σ.last (((s.proj σ).f n).hom x)
      rw [← hσ]
      change (g.f n).hom x σ =
        transport K (by omega : n + -(k : ℤ) = n - (k : ℤ)) σ.last
          (transport K (by omega : n - (k : ℤ) = n + -(k : ℤ)) σ.last ((g.f n).hom x σ))
      rw [transport_trans, transport_rfl])
  exact IsLimit.conePointUniqueUpToIso hc (limit.isLimit _)

/-- Two-out-of-three for quasi-isomorphisms on morphisms of short exact sequences of cochain
complexes, via distinguished triangles in the derived category. -/
theorem quasiIso_mid_of_shortExact {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {S₁ S₂ : ShortComplex (CochainComplex C ℤ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    [QuasiIso φ.τ₁] [QuasiIso φ.τ₃] : QuasiIso φ.τ₂ := by
  rw [← isIso_Q_map_iff_quasiIso]
  have h1 : IsIso (Q.map φ.τ₁) := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have h3 : IsIso (Q.map φ.τ₃) := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  exact Pretriangulated.isIso₂_of_isIso₁₃
    (DerivedCategory.triangleOfSES.map hS₁ hS₂ φ)
    (DerivedCategory.triangleOfSES_distinguished hS₁)
    (DerivedCategory.triangleOfSES_distinguished hS₂)
    h1 h3

private theorem quasiIso_biprod_map {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{v} A) ℤ}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) [QuasiIso f] [QuasiIso g] :
    QuasiIso (biprod.map f g) := by
  let S₁ : ShortComplex (CochainComplex (ModuleCat.{v} A) ℤ) :=
    ShortComplex.mk (biprod.inl (X := K₁) (Y := K₂)) (biprod.snd (X := K₁) (Y := K₂))
      biprod.inl_snd
  let S₂ : ShortComplex (CochainComplex (ModuleCat.{v} A) ℤ) :=
    ShortComplex.mk (biprod.inl (X := L₁) (Y := L₂)) (biprod.snd (X := L₁) (Y := L₂))
      biprod.inl_snd
  have hS₁ : S₁.ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
        id := biprod.total }
  have hS₂ : S₂.ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
        id := biprod.total }
  let ψ : S₁ ⟶ S₂ :=
    { τ₁ := f, τ₂ := biprod.map f g, τ₃ := g,
      comm₁₂ := by simp [S₁, S₂], comm₂₃ := by simp [S₁, S₂] }
  exact quasiIso_mid_of_shortExact ψ hS₁ hS₂

private theorem quasiIso_fin_pi_aux : ∀ (m : ℕ)
    (F G : Fin m → CochainComplex (ModuleCat.{v} A) ℤ) (φ : ∀ i, F i ⟶ G i),
    (∀ i, QuasiIso (φ i)) → QuasiIso (Limits.Pi.map φ)
  | 0, F, G, φ, _ => by
    rw [← isIso_Q_map_iff_quasiIso]
    have hF : IsZero (∏ᶜ F : CochainComplex (ModuleCat.{v} A) ℤ) := by
      rw [IsZero.iff_id_eq_zero]; exact Limits.Pi.hom_ext _ _ fun i => Fin.elim0 i
    have hG : IsZero (∏ᶜ G : CochainComplex (ModuleCat.{v} A) ℤ) := by
      rw [IsZero.iff_id_eq_zero]; exact Limits.Pi.hom_ext _ _ fun i => Fin.elim0 i
    exact ⟨0, (Q.map_isZero hF).eq_of_src _ _, (Q.map_isZero hG).eq_of_src _ _⟩
  | m + 1, F, G, φ, hφ => by
    have hIH : QuasiIso (Limits.Pi.map (fun i : Fin m => φ i.castSucc)) :=
      quasiIso_fin_pi_aux m (fun i => F i.castSucc) (fun i => G i.castSucc)
        (fun i => φ i.castSucc) (fun i => hφ i.castSucc)
    have hlast : QuasiIso (φ (Fin.last m)) := hφ (Fin.last m)
    have hbp : QuasiIso (biprod.map (Limits.Pi.map (fun i : Fin m => φ i.castSucc))
        (φ (Fin.last m))) := quasiIso_biprod_map _ _
    let eF : (∏ᶜ (fun i : Fin m => F i.castSucc) : CochainComplex (ModuleCat.{v} A) ℤ) ⊞
        F (Fin.last m) ≅ (∏ᶜ F : CochainComplex (ModuleCat.{v} A) ℤ) :=
      { hom := Limits.Pi.lift fun j =>
          Fin.lastCases biprod.snd (fun i => biprod.fst ≫ Limits.Pi.π _ i) j
        inv := biprod.lift (Limits.Pi.lift fun i => Limits.Pi.π F i.castSucc)
          (Limits.Pi.π F (Fin.last m))
        hom_inv_id := by
          apply biprod.hom_ext
          · apply Limits.Pi.hom_ext; intro i
            simp only [Category.assoc, biprod.lift_fst, Category.id_comp]; simp
          · simp only [Category.assoc, biprod.lift_snd, Category.id_comp]; simp
        inv_hom_id := by
          apply Limits.Pi.hom_ext; intro j
          cases j using Fin.lastCases with
          | last => simp [Fin.lastCases_last]
          | cast i => simp [Fin.lastCases_castSucc] }
    let eG : (∏ᶜ (fun i : Fin m => G i.castSucc) : CochainComplex (ModuleCat.{v} A) ℤ) ⊞
        G (Fin.last m) ≅ (∏ᶜ G : CochainComplex (ModuleCat.{v} A) ℤ) :=
      { hom := Limits.Pi.lift fun j =>
          Fin.lastCases biprod.snd (fun i => biprod.fst ≫ Limits.Pi.π _ i) j
        inv := biprod.lift (Limits.Pi.lift fun i => Limits.Pi.π G i.castSucc)
          (Limits.Pi.π G (Fin.last m))
        hom_inv_id := by
          apply biprod.hom_ext
          · apply Limits.Pi.hom_ext; intro i
            simp only [Category.assoc, biprod.lift_fst, Category.id_comp]; simp
          · simp only [Category.assoc, biprod.lift_snd, Category.id_comp]; simp
        inv_hom_id := by
          apply Limits.Pi.hom_ext; intro j
          cases j using Fin.lastCases with
          | last => simp [Fin.lastCases_last]
          | cast i => simp [Fin.lastCases_castSucc] }
    have hcomm : Limits.Pi.map φ =
        eF.inv ≫ biprod.map (Limits.Pi.map (fun i : Fin m => φ i.castSucc))
          (φ (Fin.last m)) ≫ eG.hom := by
      refine Limits.Pi.hom_ext _ _ fun j => ?_
      cases j using Fin.lastCases with
      | last => simp [eF, eG, Fin.lastCases_last]
      | cast i => simp [eF, eG, Fin.lastCases_castSucc]
    rw [hcomm, ← isIso_Q_map_iff_quasiIso, Functor.map_comp, Functor.map_comp]
    have hQ : IsIso (Q.map (biprod.map (Limits.Pi.map (fun i : Fin m => φ i.castSucc))
        (φ (Fin.last m)))) := (isIso_Q_map_iff_quasiIso _ _).mpr hbp
    exact IsIso.comp_isIso' (Q.mapIso eF).isIso_inv
      (IsIso.comp_isIso' hQ (Q.mapIso eG).isIso_hom)

/-- `roosNormGr I k` preserves quasi-isomorphisms when `I` is finite. -/
theorem roosNormGr_quasiIso [Finite I] (k : ℕ)
    {K L : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso ((roosNormGr (A := A) I k).map φ) := by
  have hev := (HomologicalComplex.quasiIso_iff_evaluation φ).mp inferInstance
  have hpi : ∀ σ : StrictChain I k,
      QuasiIso (((shiftFunctor (CochainComplex (ModuleCat.{v} A) ℤ) (-(k : ℤ))).map
        ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).map φ))) :=
    fun σ => by have := hev σ.last; infer_instance
  rw [← quasiIso_iff_comp_left (roosNormGrIsoPi (A := A) I K k).inv,
    ← quasiIso_iff_comp_right _ (roosNormGrIsoPi (A := A) I L k).hom]
  have hmap : (roosNormGrIsoPi (A := A) I K k).inv ≫ (roosNormGr (A := A) I k).map φ ≫
      (roosNormGrIsoPi (A := A) I L k).hom =
      Limits.Pi.map (fun σ : StrictChain I k =>
        (shiftFunctor (CochainComplex (ModuleCat.{v} A) ℤ) (-(k : ℤ))).map
          ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).map φ)) := by
    refine Limits.Pi.hom_ext _ _ fun σ => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
    rw [← cancel_epi (roosNormGrIsoPi (A := A) I K k).hom, Iso.hom_inv_id_assoc]
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosGrCarr I K k n) => ?_)
    have hπK : (roosNormGrIsoPi (A := A) I K k).hom ≫ Limits.Pi.π _ σ =
        { f := fun m => ModuleCat.ofHom
            ((transport K (by omega : m - (k : ℤ) = m + -(k : ℤ)) σ.last).comp
              (LinearMap.proj σ))
          comm' := fun m m' _ => by
            refine ModuleCat.hom_ext (LinearMap.ext fun (y : RoosGrCarr I K k m) => ?_)
            change ((-(k : ℤ)).negOnePow : ℤ) • ((K.d (m + -(k : ℤ)) (m' + -(k : ℤ))).app σ.last).hom
                (transport K (by omega : m - (k : ℤ) = m + -(k : ℤ)) σ.last (y σ)) =
              transport K (by omega : m' - (k : ℤ) = m' + -(k : ℤ)) σ.last
                (((k : ℤ).negOnePow : ℤ) • ((K.d (m - k) (m' - k)).app σ.last).hom (y σ))
            rw [map_zsmul, Int.negOnePow_neg,
              transport_d K (by omega : m - (k : ℤ) = m + -(k : ℤ))
                (by omega : m' - (k : ℤ) = m' + -(k : ℤ))] } :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk σ)
    have hπL : (roosNormGrIsoPi (A := A) I L k).hom ≫ Limits.Pi.π _ σ =
        { f := fun m => ModuleCat.ofHom
            ((transport L (by omega : m - (k : ℤ) = m + -(k : ℤ)) σ.last).comp
              (LinearMap.proj σ))
          comm' := fun m m' _ => by
            refine ModuleCat.hom_ext (LinearMap.ext fun (y : RoosGrCarr I L k m) => ?_)
            change ((-(k : ℤ)).negOnePow : ℤ) • ((L.d (m + -(k : ℤ)) (m' + -(k : ℤ))).app σ.last).hom
                (transport L (by omega : m - (k : ℤ) = m + -(k : ℤ)) σ.last (y σ)) =
              transport L (by omega : m' - (k : ℤ) = m' + -(k : ℤ)) σ.last
                (((k : ℤ).negOnePow : ℤ) • ((L.d (m - k) (m' - k)).app σ.last).hom (y σ))
            rw [map_zsmul, Int.negOnePow_neg,
              transport_d L (by omega : m - (k : ℤ) = m + -(k : ℤ))
                (by omega : m' - (k : ℤ) = m' + -(k : ℤ))] } :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk σ)
    have hL := congrArg (fun t => (t.f n).hom ((((roosNormGr (A := A) I k).map φ).f n).hom x)) hπL
    have hK := congrArg (fun t =>
      (((φ.f (n + -(k : ℤ))).app σ.last).hom ((t.f n).hom x))) hπK
    change (((roosNormGrIsoPi (A := A) I L k).hom ≫ Limits.Pi.π _ σ).f n).hom
        ((((roosNormGr (A := A) I k).map φ).f n).hom x) =
      ((φ.f (n + -(k : ℤ))).app σ.last).hom
        ((((roosNormGrIsoPi (A := A) I K k).hom ≫ Limits.Pi.π _ σ).f n).hom x)
    rw [hL, hK]
    change transport L (by omega : n - (k : ℤ) = n + -(k : ℤ)) σ.last
        (((φ.f (n - (k : ℤ))).app σ.last).hom (x σ)) =
      ((φ.f (n + -(k : ℤ))).app σ.last).hom
        (transport K (by omega : n - (k : ℤ) = n + -(k : ℤ)) σ.last (x σ))
    exact (transport_f φ (by omega : n - (k : ℤ) = n + -(k : ℤ)) σ.last (x σ)).symm
  rw [Category.assoc, hmap, ← isIso_Q_map_iff_quasiIso]
  let _ := Fintype.ofFinite (StrictChain I k)
  let eFin : StrictChain I k ≃ Fin (Fintype.card (StrictChain I k)) := Fintype.equivFin _
  let FK : StrictChain I k → CochainComplex (ModuleCat.{v} A) ℤ := fun σ =>
    ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).obj K)⟦-(k : ℤ)⟧
  let FL : StrictChain I k → CochainComplex (ModuleCat.{v} A) ℤ := fun σ =>
    ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).obj L)⟦-(k : ℤ)⟧
  let ePiK : (∏ᶜ FK : CochainComplex (ModuleCat.{v} A) ℤ) ≅
      (∏ᶜ (fun i => FK (eFin.symm i)) : CochainComplex (ModuleCat.{v} A) ℤ) :=
    { hom := Limits.Pi.lift fun i => Limits.Pi.π FK (eFin.symm i)
      inv := Limits.Pi.lift fun σ =>
        Limits.Pi.π _ (eFin σ) ≫ eqToHom (by rw [eFin.symm_apply_apply])
      hom_inv_id := by
        apply Limits.Pi.hom_ext; intro σ
        simp only [Category.assoc, Category.id_comp]
        have h := eFin.symm_apply_apply σ
        generalize eFin.symm (eFin σ) = τ at h ⊢
        subst h; simp
      inv_hom_id := by
        apply Limits.Pi.hom_ext; intro i
        simp only [Category.assoc, Category.id_comp]
        have h := eFin.apply_symm_apply i
        generalize eFin (eFin.symm i) = j at h ⊢
        subst h; simp }
  let ePiL : (∏ᶜ (fun i => FL (eFin.symm i)) : CochainComplex (ModuleCat.{v} A) ℤ) ≅
      (∏ᶜ FL : CochainComplex (ModuleCat.{v} A) ℤ) :=
    { hom := Limits.Pi.lift fun σ =>
        Limits.Pi.π _ (eFin σ) ≫ eqToHom (by rw [eFin.symm_apply_apply])
      inv := Limits.Pi.lift fun i => Limits.Pi.π FL (eFin.symm i)
      hom_inv_id := by
        apply Limits.Pi.hom_ext; intro i
        simp only [Category.assoc, Category.id_comp]
        have h := eFin.apply_symm_apply i
        generalize eFin (eFin.symm i) = j at h ⊢
        subst h; simp
      inv_hom_id := by
        apply Limits.Pi.hom_ext; intro σ
        simp only [Category.assoc, Category.id_comp]
        have h := eFin.symm_apply_apply σ
        generalize eFin.symm (eFin σ) = τ at h ⊢
        subst h; simp }
  let ψ : ∀ i : Fin (Fintype.card (StrictChain I k)), FK (eFin.symm i) ⟶ FL (eFin.symm i) :=
    fun i => (shiftFunctor (CochainComplex (ModuleCat.{v} A) ℤ) (-(k : ℤ))).map
      ((((evaluation I (ModuleCat.{v} A)).obj (eFin.symm i).last).mapHomologicalComplex
        (.up ℤ)).map φ)
  have hfin : QuasiIso (Limits.Pi.map ψ) :=
    quasiIso_fin_pi_aux _ _ _ ψ (fun i => hpi (eFin.symm i))
  have hcomm : Limits.Pi.map (fun σ : StrictChain I k =>
      (shiftFunctor (CochainComplex (ModuleCat.{v} A) ℤ) (-(k : ℤ))).map
        ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).map φ)) =
      ePiK.hom ≫ Limits.Pi.map ψ ≫ ePiL.hom := by
    refine Limits.Pi.hom_ext _ _ fun σ => ?_
    change Limits.Pi.map (f := FK) (g := FL) (fun τ : StrictChain I k =>
        (shiftFunctor (CochainComplex (ModuleCat.{v} A) ℤ) (-(k : ℤ))).map
          ((((evaluation I (ModuleCat.{v} A)).obj τ.last).mapHomologicalComplex (.up ℤ)).map φ)) ≫
        Limits.Pi.π FL σ =
      (ePiK.hom ≫ Limits.Pi.map ψ ≫ ePiL.hom) ≫ Limits.Pi.π FL σ
    simp only [Category.assoc, ePiK, ePiL, Limits.Pi.map_π, Limits.Pi.lift_comp_π,
      Limits.Pi.map_π_assoc, Limits.Pi.lift_comp_π_assoc, ψ]
    have haux : ∀ (τ : StrictChain I k) (h : τ = σ),
        Limits.Pi.π FK σ ≫ (shiftFunctor (CochainComplex (ModuleCat.{v} A) ℤ) (-(k : ℤ))).map
            ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).map φ) =
          Limits.Pi.π FK τ ≫ (shiftFunctor (CochainComplex (ModuleCat.{v} A) ℤ) (-(k : ℤ))).map
            ((((evaluation I (ModuleCat.{v} A)).obj τ.last).mapHomologicalComplex (.up ℤ)).map φ) ≫
            eqToHom (by rw [h]) := by
      rintro _ rfl; simp
    exact haux (eFin.symm (eFin σ)) (eFin.symm_apply_apply σ)
  rw [hcomm, Functor.map_comp, Functor.map_comp]
  have hQ : IsIso (Q.map (Limits.Pi.map ψ)) := (isIso_Q_map_iff_quasiIso _ _).mpr hfin
  exact IsIso.comp_isIso' (Q.mapIso ePiK).isIso_hom
    (IsIso.comp_isIso' hQ (Q.mapIso ePiL).isIso_hom)

/-- `roosNormTotal I` preserves quasi-isomorphisms on arbitrary unbounded cochain complexes
over any finite poset `I`. -/
theorem roosNormTotal_quasiIso [Finite I]
    {K L : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso ((roosNormTotal (A := A) I).map φ) := by
  have hstep : ∀ d : ℕ, d ≤ Nat.card I →
      QuasiIso ((roosNormFilt (A := A) I (Nat.card I - d)).map φ) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, ← isIso_Q_map_iff_quasiIso]
      have hK : IsZero (Q.obj ((roosNormFilt (A := A) I (Nat.card I)).obj K)) :=
        Q.map_isZero (roosNormFilt_isZero (A := A) I K le_rfl)
      have hL : IsZero (Q.obj ((roosNormFilt (A := A) I (Nat.card I)).obj L)) :=
        Q.map_isZero (roosNormFilt_isZero (A := A) I L le_rfl)
      exact ⟨0, hK.eq_of_src _ _, hL.eq_of_src _ _⟩
    | succ d ih =>
      intro hd
      let k := Nat.card I - (d + 1)
      have hk1 : k + 1 = Nat.card I - d := by omega
      have hIH : QuasiIso ((roosNormFilt (A := A) I (k + 1)).map φ) :=
        hk1 ▸ ih (by omega)
      have hGr : QuasiIso ((roosNormGr (A := A) I k).map φ) :=
        roosNormGr_quasiIso (A := A) I k φ
      let ψ : roosNormFiltShortComplex (A := A) I K k ⟶
          roosNormFiltShortComplex (A := A) I L k :=
        { τ₁ := (roosNormFilt (A := A) I (k + 1)).map φ
          τ₂ := (roosNormFilt (A := A) I k).map φ
          τ₃ := (roosNormGr (A := A) I k).map φ
          comm₁₂ := (roosNormFiltIncl (A := A) I k).naturality φ
          comm₂₃ := (roosNormFiltProj (A := A) I k).naturality φ }
      have : QuasiIso ψ.τ₁ := hIH
      have : QuasiIso ψ.τ₃ := hGr
      exact quasiIso_mid_of_shortExact ψ
        (roosNormFilt_shortExact (A := A) I K k)
        (roosNormFilt_shortExact (A := A) I L k)
  have h0 : QuasiIso ((roosNormFilt (A := A) I 0).map φ) :=
    Nat.sub_self (Nat.card I) ▸ hstep (Nat.card I) le_rfl
  rw [← quasiIso_iff_comp_left ((roosNormFiltZeroIso (A := A) I).hom.app K),
    ← quasiIso_iff_comp_right _ ((roosNormFiltZeroIso (A := A) I).inv.app L)]
  have hnat := (roosNormFiltZeroIso (A := A) I).hom.naturality φ
  rw [← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  exact h0

private theorem kFlat_zero_aux : (0 : CochainComplex (ModuleCat.{0} A) ℤ).KFlat := by
  let Z : CochainComplex (ModuleCat.{0} A) ℤ :=
    { X _ := ModuleCat.of A PUnit
      d _ _ := 0
      shape _ _ _ := rfl
      d_comp_d' _ _ _ _ _ := by simp }
  have : Z.IsStrictlyLE (0 : ℤ) :=
    ⟨fun _ _ => ModuleCat.isZero_iff_subsingleton.mpr inferInstance⟩
  have : ∀ i, Module.Flat A (Z.X i) := fun _ =>
    (Module.Flat.of_projective : Module.Flat A PUnit)
  have hZ : Z.KFlat := CochainComplex.KFlat.kFlat_of_flat Z 0
  have hZ0 : IsZero Z := by
    rw [IsZero.iff_id_eq_zero]
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  exact CochainComplex.KFlat.of_iso hZ0.isoZero hZ

private theorem kFlat_shift_aux (K : CochainComplex (ModuleCat.{0} A) ℤ) (hK : K.KFlat) (n : ℤ) :
    (K⟦n⟧).KFlat := by
  let _ := ModuleCat.liftedModuleMonoidalStruct.{0, 0} (R := A)
  let _ := ModuleCat.liftedModuleMonoidal.{0, 0} (R := A)
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso
    ((((MonoidalCategory.curriedTensor (ModuleCat.{0} A)).map₂CochainComplex.obj M).commShiftIso
      n).app K).symm
    (acyclic_shiftFunctor _ (hK M hM) n)

private theorem kFlat_two_out_of_three_split_aux
    (S : ShortComplex (CochainComplex (ModuleCat.{0} A) ℤ))
    (σ : ∀ n, (S.map
      (HomologicalComplex.eval (ModuleCat.{0} A) (ComplexShape.up ℤ) n)).Splitting) :
    (S.X₂.KFlat → S.X₃.KFlat → S.X₁.KFlat) ∧
      (S.X₁.KFlat → S.X₃.KFlat → S.X₂.KFlat) ∧
      (S.X₁.KFlat → S.X₂.KFlat → S.X₃.KFlat) :=
  CochainComplex.KFlat.kFlat_two_out_of_three_of_distTriang _ _ _
    (CochainComplex.trianglehOfDegreewiseSplit_distinguished S σ)

private theorem kFlat_biprod_aux {K L : CochainComplex (ModuleCat.{0} A) ℤ}
    (hK : K.KFlat) (hL : L.KFlat) : (K ⊞ L : CochainComplex (ModuleCat.{0} A) ℤ).KFlat := by
  let S : ShortComplex (CochainComplex (ModuleCat.{0} A) ℤ) :=
    ShortComplex.mk (biprod.inl (X := K) (Y := L)) (biprod.snd (X := K) (Y := L)) biprod.inl_snd
  let σ : ∀ n, (S.map
      (HomologicalComplex.eval (ModuleCat.{0} A) (ComplexShape.up ℤ) n)).Splitting := fun n =>
    { r := (biprod.fst (X := K) (Y := L)).f n
      s := (biprod.inr (X := K) (Y := L)).f n
      f_r := by
        dsimp only [ShortComplex.map_f, HomologicalComplex.eval_map, S]
        rw [← HomologicalComplex.comp_f, biprod.inl_fst]; rfl
      s_g := by
        dsimp only [ShortComplex.map_g, HomologicalComplex.eval_map, S]
        rw [← HomologicalComplex.comp_f, biprod.inr_snd]; rfl
      id := by
        dsimp only [ShortComplex.map_f, ShortComplex.map_g, HomologicalComplex.eval_map, S]
        rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
        change (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : K ⊞ L ⟶ K ⊞ L).f n = _
        rw [biprod.total]; rfl }
  exact (kFlat_two_out_of_three_split_aux S σ).2.1 hK hL

private theorem kFlat_fin_pi_aux : ∀ (m : ℕ) (F : Fin m → CochainComplex (ModuleCat.{0} A) ℤ),
    (∀ i, (F i).KFlat) → (∏ᶜ F : CochainComplex (ModuleCat.{0} A) ℤ).KFlat
  | 0, F, _ => by
    have hz : IsZero (∏ᶜ F : CochainComplex (ModuleCat.{0} A) ℤ) := by
      rw [IsZero.iff_id_eq_zero]
      exact Limits.Pi.hom_ext _ _ fun i => Fin.elim0 i
    exact CochainComplex.KFlat.of_iso hz.isoZero.symm (kFlat_zero_aux (A := A))
  | m + 1, F, hF => by
    have hIH : (∏ᶜ (fun i : Fin m => F i.castSucc) : CochainComplex (ModuleCat.{0} A) ℤ).KFlat :=
      kFlat_fin_pi_aux m (fun i => F i.castSucc) (fun i => hF i.castSucc)
    have hbp : ((∏ᶜ (fun i : Fin m => F i.castSucc) : CochainComplex (ModuleCat.{0} A) ℤ) ⊞
        F (Fin.last m)).KFlat := kFlat_biprod_aux hIH (hF (Fin.last m))
    let e : (∏ᶜ (fun i : Fin m => F i.castSucc) : CochainComplex (ModuleCat.{0} A) ℤ) ⊞
        F (Fin.last m) ≅ (∏ᶜ F : CochainComplex (ModuleCat.{0} A) ℤ) :=
      { hom := Limits.Pi.lift fun j =>
          Fin.lastCases biprod.snd (fun i => biprod.fst ≫ Limits.Pi.π _ i) j
        inv := biprod.lift (Limits.Pi.lift fun i => Limits.Pi.π F i.castSucc)
          (Limits.Pi.π F (Fin.last m))
        hom_inv_id := by
          apply biprod.hom_ext
          · apply Limits.Pi.hom_ext; intro i
            simp only [Category.assoc, biprod.lift_fst, Category.id_comp]
            simp
          · simp only [Category.assoc, biprod.lift_snd, Category.id_comp]
            simp
        inv_hom_id := by
          apply Limits.Pi.hom_ext; intro j
          cases j using Fin.lastCases with
          | last => simp [Fin.lastCases_last]
          | cast i => simp [Fin.lastCases_castSucc] }
    exact CochainComplex.KFlat.of_iso e hbp

/-- For a finite poset `I`, `roosNormTotal I` carries valuewise K-flat complexes to K-flat
complexes. -/
theorem roosNormTotal_kFlat [Finite I]
    (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) (hK : PointwiseKFlat K) :
    ((roosNormTotal (A := A) I).obj K).KFlat := by
  have hstep : ∀ d : ℕ, d ≤ Nat.card I →
      ((roosNormFilt (A := A) I (Nat.card I - d)).obj K).KFlat := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have hz : IsZero ((roosNormFilt (A := A) I (Nat.card I)).obj K) :=
        roosNormFilt_isZero (A := A) I K le_rfl
      exact CochainComplex.KFlat.of_iso hz.isoZero.symm (kFlat_zero_aux (A := A))
    | succ d ih =>
      intro hd
      let k := Nat.card I - (d + 1)
      have hk1 : k + 1 = Nat.card I - d := by omega
      have hIH : ((roosNormFilt (A := A) I (k + 1)).obj K).KFlat := hk1 ▸ ih (by omega)
      have hGr : ((roosNormGr (A := A) I k).obj K).KFlat := by
        let _ := Fintype.ofFinite (StrictChain I k)
        let eFin : StrictChain I k ≃ Fin (Fintype.card (StrictChain I k)) := Fintype.equivFin _
        let F : StrictChain I k → CochainComplex (ModuleCat.{0} A) ℤ := fun σ =>
          ((((evaluation I (ModuleCat.{0} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).obj
            K)⟦-(k : ℤ)⟧
        have hF : ∀ i, (F (eFin.symm i)).KFlat := fun i =>
          kFlat_shift_aux _ (hK (eFin.symm i).last) (-(k : ℤ))
        have hfin : (∏ᶜ (fun i => F (eFin.symm i)) : CochainComplex (ModuleCat.{0} A) ℤ).KFlat :=
          kFlat_fin_pi_aux _ _ hF
        let ePi : (∏ᶜ (fun i => F (eFin.symm i)) : CochainComplex (ModuleCat.{0} A) ℤ) ≅
            (∏ᶜ F : CochainComplex (ModuleCat.{0} A) ℤ) :=
          { hom := Limits.Pi.lift fun σ =>
              Limits.Pi.π _ (eFin σ) ≫ eqToHom (by rw [eFin.symm_apply_apply])
            inv := Limits.Pi.lift fun i => Limits.Pi.π _ (eFin.symm i)
            hom_inv_id := by
              apply Limits.Pi.hom_ext; intro i
              simp only [Category.assoc, Category.id_comp]
              have h := eFin.apply_symm_apply i
              generalize eFin (eFin.symm i) = j at h ⊢
              subst h
              simp
            inv_hom_id := by
              apply Limits.Pi.hom_ext; intro σ
              simp only [Category.assoc, Category.id_comp]
              have h := eFin.symm_apply_apply σ
              generalize eFin.symm (eFin σ) = τ at h ⊢
              subst h
              simp }
        exact CochainComplex.KFlat.of_iso (ePi ≪≫ (roosNormGrIsoPi (A := A) I K k).symm) hfin
      exact (kFlat_two_out_of_three_split_aux
        (roosNormFiltShortComplex (A := A) I K k)
        (roosNormFiltSplitting (A := A) I K k)).2.1 hIH hGr
  have h0 : ((roosNormFilt (A := A) I 0).obj K).KFlat :=
    Nat.sub_self (Nat.card I) ▸ hstep (Nat.card I) le_rfl
  exact CochainComplex.KFlat.of_iso ((roosNormFiltZeroIso (A := A) I).app K) h0

/-- For a finite poset `I`, `roosNormTotal I` carries valuewise K-injective complexes to
K-injective complexes. -/
theorem roosNormTotal_kInjective [Finite I]
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    (hK : ∀ i : I, CochainComplex.IsKInjective
      ((((evaluation I (ModuleCat.{v} A)).obj i).mapHomologicalComplex (.up ℤ)).obj K)) :
    CochainComplex.IsKInjective ((roosNormTotal (A := A) I).obj K) := by
  have hstep : ∀ d : ℕ, d ≤ Nat.card I →
      ((roosNormFilt (A := A) I (Nat.card I - d)).obj K).IsKInjective := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have hz : IsZero ((roosNormFilt (A := A) I (Nat.card I)).obj K) :=
        roosNormFilt_isZero (A := A) I K le_rfl
      refine ⟨fun {M} _ _ => ⟨Homotopy.ofEq (hz.eq_of_tgt _ _)⟩⟩
    | succ d ih =>
      intro hd
      let k := Nat.card I - (d + 1)
      have hk1 : k + 1 = Nat.card I - d := by omega
      have hIH : ((roosNormFilt (A := A) I (k + 1)).obj K).IsKInjective := hk1 ▸ ih (by omega)
      have hGr : ((roosNormGr (A := A) I k).obj K).IsKInjective := by
        let F : StrictChain I k → CochainComplex (ModuleCat.{v} A) ℤ := fun σ =>
          ((((evaluation I (ModuleCat.{v} A)).obj σ.last).mapHomologicalComplex (.up ℤ)).obj
            K)⟦-(k : ℤ)⟧
        have hF : ∀ σ, (F σ).IsKInjective := fun σ =>
          (CochainComplex.isKInjective_shift_iff _ (-(k : ℤ))).mpr (hK σ.last)
        have : (∏ᶜ F : CochainComplex (ModuleCat.{v} A) ℤ).IsKInjective :=
          Stacks.Injectives.KInjectiveProduct.product_isKInjective F hF
        exact CochainComplex.isKInjective_of_iso (roosNormGrIsoPi (A := A) I K k).symm
      have hT := CochainComplex.trianglehOfDegreewiseSplit_distinguished
        (roosNormFiltShortComplex (A := A) I K k)
        (roosNormFiltSplitting (A := A) I K k)
      exact (CochainComplex.isKInjective_two_out_of_three_of_distTriang _ _ _ hT).2.1 hIH hGr
  have : ((roosNormFilt (A := A) I 0).obj K).IsKInjective :=
    Nat.sub_self (Nat.card I) ▸ hstep (Nat.card I) le_rfl
  exact CochainComplex.isKInjective_of_iso ((roosNormFiltZeroIso (A := A) I).app K)

end Filtration

end Masullo.Foundations.PrismaticSite.RoosLimit
