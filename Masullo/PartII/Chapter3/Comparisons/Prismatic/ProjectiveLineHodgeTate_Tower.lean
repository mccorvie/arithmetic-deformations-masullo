module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.DegreeZeroAndSheafCondition

/-!
# Čech cohomology of an inverse limit of sheaves

Let `P` be the inverse limit of a sequence of abelian sheaves `Q n`. If the transition maps are
surjective on the members of a covering family, its fibre products and its target, and the `Q n`
have vanishing positive Čech cohomology for the family, then so does `P`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology.CechTower

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

universe a w v u

variable {D : Type u} [Category.{v} D] {U : D} (E : PreZeroHypercover.{w} U)
  [HasProducts.{w} AddCommGrpCat.{a}]
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j => Over.mk (E.f (i j)))]

/-- The map induced on Čech cochains by a map of presheaves. -/
private def cochainMap {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{a}} (φ : P ⟶ Q) (n : ℕ) :
    (cechComplex E P).X n ⟶ (cechComplex E Q).X n :=
  ((Stacks.CechSite.cechComplexFunctor E).map φ).f n

private theorem cochain_ext {P : Dᵒᵖ ⥤ AddCommGrpCat.{a}} {n : ℕ} {x y : (cechComplex E P).X n}
    (h : ∀ k, Pi.π (cochainFactor E P n) k x = Pi.π (cochainFactor E P n) k y) : x = y :=
  (productAddEquiv (cochainFactor E P n)).injective (funext h)

private theorem cochain_exists (P : Dᵒᵖ ⥤ AddCommGrpCat.{a}) (n : ℕ)
    (s : ∀ k, cochainFactor E P n k) :
    ∃ x : (cechComplex E P).X n, ∀ k, Pi.π (cochainFactor E P n) k x = s k :=
  ⟨(productAddEquiv (cochainFactor E P n)).symm s, fun k =>
    congrFun ((productAddEquiv (cochainFactor E P n)).apply_symm_apply s) k⟩

private theorem cochainMap_apply {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{a}} (φ : P ⟶ Q) (n : ℕ)
    (k : Fin (n + 1) → E.I₀) (x : (cechComplex E P).X n) :
    Pi.π (cochainFactor E Q n) k (cochainMap E φ n x) =
      φ.app _ (Pi.π (cochainFactor E P n) k x) :=
  cechComplexFunctor_map_f_π_apply E φ n k x

private theorem cochainMap_d {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{a}} (φ : P ⟶ Q) (n m : ℕ)
    (x : (cechComplex E P).X n) :
    (cechComplex E Q).d n m (cochainMap E φ n x) =
      cochainMap E φ m ((cechComplex E P).d n m x) :=
  ConcreteCategory.congr_hom (((Stacks.CechSite.cechComplexFunctor E).map φ).comm n m) x

private theorem cochain_d_d {P : Dᵒᵖ ⥤ AddCommGrpCat.{a}} (l m n : ℕ) (x : (cechComplex E P).X l) :
    (cechComplex E P).d m n ((cechComplex E P).d l m x) = 0 :=
  ConcreteCategory.congr_hom ((cechComplex E P).d_comp_d l m n) x

private def restrictCochain (P : Dᵒᵖ ⥤ AddCommGrpCat.{a}) (x : P.obj (op U)) :
    (cechComplex E P).X 0 :=
  familyToCochain E P fun i => P.map (E.f i).op x

private theorem restrictCochain_natural {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{a}} (φ : P ⟶ Q)
    (x : P.obj (op U)) :
    cochainMap E φ 0 (restrictCochain E P x) = restrictCochain E Q (φ.app _ x) := by
  apply cochain_ext
  intro k
  rw [cochainMap_apply, restrictCochain, restrictCochain, familyToCochain_π, familyToCochain_π]
  refine (ConcreteCategory.congr_hom (φ.naturality _) _).trans ?_
  exact congrArg (Q.map _) (ConcreteCategory.congr_hom (φ.naturality (E.f (k 0)).op) x)

private theorem restrictCochain_d (P : Dᵒᵖ ⥤ AddCommGrpCat.{a}) (x : P.obj (op U)) :
    (cechComplex E P).d 0 1 (restrictCochain E P x) = 0 :=
  (differential_eq_zero_iff E P _).mpr (cechRestriction E P x).property

private theorem restrictCochain_exists {J : GrothendieckTopology D} (hE : E.sieve₀ ∈ J U)
    (P : Dᵒᵖ ⥤ AddCommGrpCat.{a}) (hP : Presheaf.IsSheaf J P) (c : (cechComplex E P).X 0)
    (hc : (cechComplex E P).d 0 1 c = 0) : ∃ x, restrictCochain E P x = c := by
  let m := cyclesEquivMatching E P ⟨c, hc⟩
  obtain ⟨x, hx⟩ := (cechRestriction_bijective_of_isSheaf J P hP E hE).2 m
  refine ⟨x, ?_⟩
  exact (congrArg (familyToCochain E P) (congrArg Subtype.val hx)).trans
    (familyToCochain_cochainToFamily E P c)

private theorem cochain_lift {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{a}} (φ : P ⟶ Q) (n : ℕ)
    (h : ∀ k : Fin (n + 1) → E.I₀, Function.Surjective
      (φ.app (op (∏ᶜ (fun j => Over.mk (E.f (k j)))).left)))
    (y : (cechComplex E Q).X n) : ∃ x : (cechComplex E P).X n, cochainMap E φ n x = y := by
  choose s hs using fun k => h k (Pi.π (cochainFactor E Q n) k y)
  obtain ⟨x, hx⟩ := cochain_exists E P n s
  exact ⟨x, cochain_ext E fun k => by rw [cochainMap_apply, hx, hs]⟩

private theorem exact_iff (K : CochainComplex AddCommGrpCat.{a} ℕ) (n : ℕ) :
    IsZero (K.homology (n + 1)) ↔
      ∀ x : K.X (n + 1), K.d (n + 1) (n + 2) x = 0 → ∃ y : K.X n, K.d n (n + 1) y = x := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  rfl

variable {J : GrothendieckTopology D}
  {P : Dᵒᵖ ⥤ AddCommGrpCat.{a}} {Q : ℕ → Dᵒᵖ ⥤ AddCommGrpCat.{a}}
  (ρ : ∀ n, P ⟶ Q n) (σ : ∀ n, Q (n + 1) ⟶ Q n)

/-- Cocycles in the degree below lift along the transition maps. -/
private theorem cocycle_lift (hE : E.sieve₀ ∈ J U) (n m : ℕ) (hQ : Presheaf.IsSheaf J (Q n))
    (hU : Function.Surjective ((σ n).app (op U)))
    (hs : ∀ (m : ℕ) (k : Fin (m + 1) → E.I₀), Function.Surjective
      ((σ n).app (op (∏ᶜ (fun j => Over.mk (E.f (k j)))).left)))
    (hz : ∀ m, IsZero (cechCohomology E (Q n) (m + 1))) (c : (cechComplex E (Q n)).X m)
    (hc : (cechComplex E (Q n)).d m (m + 1) c = 0) :
    ∃ c' : (cechComplex E (Q (n + 1))).X m,
      (cechComplex E (Q (n + 1))).d m (m + 1) c' = 0 ∧ cochainMap E (σ n) m c' = c := by
  cases m with
  | zero =>
    obtain ⟨x, rfl⟩ := restrictCochain_exists E hE (Q n) hQ c hc
    obtain ⟨y, rfl⟩ := hU x
    exact ⟨restrictCochain E _ y, restrictCochain_d E _ y, restrictCochain_natural E (σ n) y⟩
  | succ m =>
    obtain ⟨e, rfl⟩ := (exact_iff _ m).mp (hz m) c hc
    obtain ⟨e', rfl⟩ := cochain_lift E (σ n) m (hs m) e
    exact ⟨(cechComplex E (Q (n + 1))).d m (m + 1) e', cochain_d_d E _ _ _ _,
      (cochainMap_d E (σ n) m (m + 1) e').symm⟩

/-- Positive Čech cohomology of the limit of a sequence of sheaves with surjective transition
maps on a family vanishes when it does for the terms of the sequence. -/
theorem isZero_cech_limit (hE : E.sieve₀ ∈ J U) (w : ∀ n, ρ (n + 1) ≫ σ n = ρ n)
    (hinj : ∀ (V : D) (x y : P.obj (op V)),
      (∀ n, (ρ n).app (op V) x = (ρ n).app (op V) y) → x = y)
    (hlim : ∀ (V : D) (s : ∀ n, (Q n).obj (op V)), (∀ n, (σ n).app (op V) (s (n + 1)) = s n) →
      ∃ x : P.obj (op V), ∀ n, (ρ n).app (op V) x = s n)
    (hQ : ∀ n, Presheaf.IsSheaf J (Q n))
    (hU : ∀ n, Function.Surjective ((σ n).app (op U)))
    (hs : ∀ (n m : ℕ) (k : Fin (m + 1) → E.I₀), Function.Surjective
      ((σ n).app (op (∏ᶜ (fun j => Over.mk (E.f (k j)))).left)))
    (hz : ∀ n m, IsZero (cechCohomology E (Q n) (m + 1))) (m : ℕ) :
    IsZero (cechCohomology E P (m + 1)) := by
  rw [exact_iff]
  intro c hc
  have hρ (n q : ℕ) (x : (cechComplex E P).X q) :
      cochainMap E (σ n) q (cochainMap E (ρ (n + 1)) q x) = cochainMap E (ρ n) q x := by
    apply cochain_ext
    intro k
    rw [cochainMap_apply, cochainMap_apply, cochainMap_apply]
    exact congrArg (fun φ : P ⟶ Q n => φ.app _ (Pi.π (cochainFactor E P q) k x)) (w n)
  have hcoc (n : ℕ) : (cechComplex E (Q n)).d (m + 1) (m + 2) (cochainMap E (ρ n) _ c) = 0 := by
    rw [cochainMap_d, hc, map_zero]
  let T (n : ℕ) := {b : (cechComplex E (Q n)).X m //
    (cechComplex E (Q n)).d m (m + 1) b = cochainMap E (ρ n) (m + 1) c}
  have hnext (n : ℕ) (b : T n) : ∃ b' : T (n + 1), cochainMap E (σ n) m b'.val = b.val := by
    obtain ⟨b', hb'⟩ := (exact_iff _ m).mp (hz (n + 1) m) _ (hcoc (n + 1))
    obtain ⟨e, he, h⟩ := cocycle_lift E σ hE n m (hQ n) (hU n) (hs n) (hz n)
      (cochainMap E (σ n) m b' - b.val) (by
        rw [map_sub, cochainMap_d, hb', hρ, b.property, sub_self])
    refine ⟨⟨b' - e, by rw [map_sub, hb', he, sub_zero]⟩, ?_⟩
    change cochainMap E (σ n) m (b' - e) = b.val
    rw [map_sub, h, sub_sub_cancel]
  choose next hn using hnext
  obtain ⟨b₀, hb₀⟩ := (exact_iff _ m).mp (hz 0 m) _ (hcoc 0)
  let b : ∀ n, T n := fun n => Nat.rec ⟨b₀, hb₀⟩ next n
  have hb (n : ℕ) : cochainMap E (σ n) m (b (n + 1)).val = (b n).val := hn n (b n)
  choose y hy using fun k : Fin (m + 1) → E.I₀ =>
    hlim _ (fun n => Pi.π (cochainFactor E (Q n) m) k (b n).val) (fun n => by
      rw [← cochainMap_apply, hb])
  obtain ⟨z, hzz⟩ := cochain_exists E P m y
  have hz' (n : ℕ) : cochainMap E (ρ n) m z = (b n).val := by
    apply cochain_ext
    intro k
    rw [cochainMap_apply, hzz, hy]
  refine ⟨z, cochain_ext E fun k => hinj _ _ _ fun n => ?_⟩
  rw [← cochainMap_apply, ← cochainMap_apply, ← cochainMap_d, hz', (b n).property]

end Masullo.ADIV.PrimeComparison.LineCohomology.CechTower
