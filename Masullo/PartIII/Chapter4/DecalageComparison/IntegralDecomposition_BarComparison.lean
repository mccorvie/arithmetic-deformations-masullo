module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Bar
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_BarComparison_Imports

/-! Complete, Proposition III.4.2.3.3, pp. 320–321. Passing from the
algebraic comparison to restricted cochains.

In a homogeneous matrix, fixing an input basis element and a distribution
fixes the weight of the possible output basis elements. There are finitely
many of the latter in each degree. This is the only consequence of grading
needed to restrict the maps and homotopies. -/

public section
noncomputable section

namespace Masullo.ADIII.IntegralTate
open CategoryTheory Limits

section Matrices
variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A]
variable {l : ℕ} {I J : Type}
local notation "Dist" => (Fin l → ℕ)

/-- A matrix with entries in the distribution basis. Each row is a finite
sum. A fixed input and fixed distribution occur in only finitely many rows. -/
structure DistributionMatrix (V : Type 1) [CommRing V] (l : ℕ) (I J : Type) where
  row : J → (I × (Fin l → ℕ) →₀ V)
  finite : ∀ i a, {j | (i, a) ∈ (row j).support}.Finite

/-- Evaluate the matrix on an arbitrary family by the distribution action. -/
@[expose] def DistributionMatrix.act (F : DistributionMatrix V l I J)
    (Z : Dist → Module.End V A) : (I → A) →ₗ[V] (J → A) :=
  LinearMap.pi fun j => ∑ u ∈ (F.row j).support,
    F.row j u • ((Z u.2).comp (LinearMap.proj u.1))

private theorem act_restricted (t : V) (Z : Dist → Module.End V A)
    (hn : ∀ x : A, ∀ r : ℕ, {a | ¬ ∃ y, Z a x = t ^ r • y}.Finite)
    (F : DistributionMatrix V l I J) (x : restrictedFamilies t (fun _ : I => A)) :
    F.act Z x.val ∈ restrictedFamilies t (fun _ : J => A) := by
  classical
  intro r
  refine ((x.property r).biUnion (fun i _ =>
    (hn (x.val i) r).biUnion fun a _ => F.finite i a)).subset ?_
  intro j hj
  by_contra h
  have div (u : I × Dist) (hu : u ∈ (F.row j).support) :
      ∃ y, Z u.2 (x.val u.1) = t ^ r • y := by
    by_cases hi : ∃ y, x.val u.1 = t ^ r • y
    · obtain ⟨y, hy⟩ := hi
      exact ⟨Z u.2 y, by rw [hy, map_smul]⟩
    by_contra ha
    exact h (Set.mem_iUnion₂.mpr ⟨u.1, hi, Set.mem_iUnion₂.mpr ⟨u.2, ha, hu⟩⟩)
  choose! y hy using div
  apply hj
  refine ⟨∑ u ∈ (F.row j).support, F.row j u • y u, ?_⟩
  rw [DistributionMatrix.act, LinearMap.pi_apply, LinearMap.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u hu => by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, hy _ hu, smul_comm]

end Matrices

section Comparison

variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A] {l : ℕ}
local notation "Dist" => (Fin l → ℕ)

/-- The coefficient formula for a differential on unrestricted families. -/
structure CoefficientRows (A : Type 1) where
  idx : ℕ → Type
  d : ∀ k, (idx k → A) → (idx (k+1) → A)

variable (Z : (Fin l → ℕ) → Module.End V A) (P Q : CoefficientRows A)

/-- The equations for a comparison on unrestricted cochains. -/
structure DistributionMap where
  f : ∀ k, DistributionMatrix V l (P.idx k) (Q.idx k)
  comm : ∀ k x, (f (k+1)).act Z (P.d k x) = Q.d k ((f k).act Z x)

/-- Equations for a homotopy from a composite to the identity, including
the separate equation at the augmentation end. -/
structure DistributionHomotopy (F : DistributionMap Z P Q) (G : DistributionMap Z Q P) where
  h : ∀ k, DistributionMatrix V l (P.idx (k+1)) (P.idx k)
  zero : ∀ x, (G.f 0).act Z ((F.f 0).act Z x) - x = (h 0).act Z (P.d 0 x)
  succ : ∀ k x, (G.f (k+1)).act Z ((F.f (k+1)).act Z x) - x =
    (h (k+1)).act Z (P.d (k+1) x) + P.d k ((h k).act Z x)

/-- An algebraic comparison by distribution matrices, without adic conditions. -/
structure DistributionComparison where
  f : DistributionMap Z P Q
  g : DistributionMap Z Q P
  left : DistributionHomotopy Z P Q f g
  right : DistributionHomotopy Z Q P g f

private structure Presentation (t : V) (C : CochainComplex (ModuleCat.{1} V) ℤ) where
  negative : ∀ n, n < 0 → IsZero (C.X n)
  e : ∀ k : ℕ, C.X k ≃ₗ[V] restrictedFamilies t (fun _ : P.idx k => A)
  d : ∀ (k : ℕ) (x : C.X k),
    (e (k+1) (C.d k (k+1 : ℕ) x)).val = P.d k (e k x).val

variable {P Q Z} {t : V} {C D : CochainComplex (ModuleCat.{1} V) ℤ}
private def Presentation.row (E : Presentation P t C) (k : ℕ) :
    C.X k →ₗ[V] (P.idx k → A) :=
  (restrictedFamilies t (fun _ : P.idx k => A)).subtype.comp (E.e k).toLinearMap

private theorem Presentation.inj (E : Presentation P t C) (k : ℕ) :
    Function.Injective (E.row k) :=
  fun _ _ h => (E.e k).injective (Subtype.ext h)

private theorem Presentation.diff (E : Presentation P t C) (k : ℕ) (x : C.X k) :
    E.row (k+1) (C.d k (k+1 : ℕ) x) = P.d k (E.row k x) := E.d k x

private theorem pullRow (E : Presentation P t C) (L : Presentation Q t D)
    (hn : ∀ x : A, ∀ r : ℕ, {a | ¬ ∃ y, Z a x = t ^ r • y}.Finite)
    {i j : ℕ} (F : DistributionMatrix V l (P.idx i) (Q.idx j)) :
    ∃ f : C.X i ⟶ D.X j, ∀ x, L.row j (f x) = F.act Z (E.row i x) := by
  let f := ((F.act Z).comp (E.row i)).codRestrict
    (restrictedFamilies t (fun _ : Q.idx j => A)) (fun x => act_restricted t Z hn F (E.e i x))
  refine ⟨ModuleCat.ofHom ((L.e j).symm.toLinearMap.comp f), fun x => ?_⟩
  change (L.e j ((L.e j).symm (f x))).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

-- The pullback and homotopy equations follow the proof of
-- slc303_pullMap and slc303_pullHomotopy in SmallerLocalComplex.
private theorem pullMap (E : Presentation P t C) (L : Presentation Q t D)
    (hn : ∀ x : A, ∀ r : ℕ, {a | ¬ ∃ y, Z a x = t ^ r • y}.Finite)
    (F : DistributionMap Z P Q) :
    ∃ f : C ⟶ D, ∀ (k : ℕ) x, L.row k (f.f k x) = (F.f k).act Z (E.row k x) := by
  choose f hf using fun k => pullRow E L hn (F.f k)
  let u : ∀ i : ℤ, C.X i ⟶ D.X i
    | .ofNat k => f k
    | .negSucc _ => 0
  refine ⟨⟨u, ?_⟩, hf⟩
  intro i j hij
  have he : i + 1 = j := hij
  subst j
  cases i with
  | negSucc k => exact (E.negative _ (by omega)).eq_of_src _ _
  | ofNat k =>
    refine ModuleCat.hom_ext (LinearMap.ext fun x => L.inj (k+1) ?_)
    symm
    change L.row (k+1) (f (k+1) (C.d k (k+1 : ℕ) x)) =
      L.row (k+1) (D.d k (k+1 : ℕ) (f k x))
    rw [hf, E.diff, L.diff, hf, F.comm]

private theorem pullHomotopy (E : Presentation P t C) (L : Presentation Q t D)
    (hn : ∀ x : A, ∀ r : ℕ, {a | ¬ ∃ y, Z a x = t ^ r • y}.Finite)
    {F : DistributionMap Z P Q} {G : DistributionMap Z Q P}
    (H : DistributionHomotopy Z P Q F G) (f : C ⟶ D) (g : D ⟶ C)
    (hf : ∀ (k : ℕ) x, L.row k (f.f k x) = (F.f k).act Z (E.row k x))
    (hg : ∀ (k : ℕ) x, E.row k (g.f k x) = (G.f k).act Z (L.row k x)) :
    Nonempty (Homotopy (f ≫ g) (𝟙 C)) := by
  choose h he using fun k => pullRow E E hn (H.h k)
  let u : ∀ i : ℤ, C.X (i+1) ⟶ C.X i
    | .ofNat k => h k
    | .negSucc _ => 0
  let v (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) : C.X i ⟶ C.X j := by
    have e : j + 1 = i := hij
    subst i
    exact u j
  let K := Homotopy.nullHomotopicMap' (C := C) (D := C) v
  have eq : (f ≫ g) - 𝟙 C = K := by
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | negSucc k => exact (E.negative _ (by omega)).eq_of_src _ _
    | ofNat k =>
      refine ModuleCat.hom_ext (LinearMap.ext fun x => E.inj k ?_)
      change E.row k (g.f k (f.f k x) - x) = E.row k (K.f k x)
      rw [map_sub, hg, hf]
      cases k with
      | zero =>
        have e : K.f 0 = C.d 0 1 ≫ h 0 := by
          rw [show K.f 0 = _ from Homotopy.nullHomotopicMap'_f (C := C) (D := C)
            (k₂ := -1) (k₁ := 0) (k₀ := 1) (by decide) rfl v]
          change _ + (0 : C.X 0 ⟶ C.X (-1)) ≫ _ = _
          rw [zero_comp, add_zero]
        rw [H.zero]
        change _ = E.row 0 (K.f 0 x)
        rw [e, ModuleCat.comp_apply, he]
        exact congrArg ((H.h 0).act Z) (E.diff 0 x).symm
      | succ k =>
        have e : K.f (k+1 : ℕ) x =
            h (k+1) (C.d (k+1 : ℕ) (k+2 : ℕ) x) + C.d k (k+1 : ℕ) (h k x) := by
          rw [show K.f (k+1 : ℕ) = _ from Homotopy.nullHomotopicMap'_f (C := C) (D := C)
            (k₂ := k) (k₁ := (k+1 : ℕ)) (k₀ := (k+2 : ℕ)) rfl rfl v]
          rfl
        rw [e, map_add, he, E.diff, E.diff, he, H.succ]
  refine ⟨Homotopy.equivSubZero.invFun ?_⟩
  rw [eq]
  exact Homotopy.nullHomotopy' v

private theorem restrictMatrices (E : Presentation P t C) (L : Presentation Q t D)
    (hn : ∀ x : A, ∀ r : ℕ, {a | ¬ ∃ y, Z a x = t ^ r • y}.Finite)
    (H : DistributionComparison Z P Q) : ∃ f : C ⟶ D, QuasiIso f := by
  obtain ⟨f, hf⟩ := pullMap E L hn H.f
  obtain ⟨g, hg⟩ := pullMap L E hn H.g
  obtain ⟨hl⟩ := pullHomotopy E L hn H.left f g hf hg
  obtain ⟨hr⟩ := pullHomotopy L E hn H.right g f hg hf
  let e : HomotopyEquiv C D := ⟨f, g, hl, hr⟩
  exact ⟨e.hom, e.quasiIso_hom⟩

end Comparison

section Application

variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Mon" => (Finset Idx × (Idx →₀ ℕ))

/-- Paper: Complete (III.4.2.3.6), p. 317. Unrestricted bar coefficients. -/
@[expose] def barRows (Z : (Fin l → ℕ) → Module.End V A)
    (m : (Fin l → ℕ) → (Fin l → ℕ) → V) : CoefficientRows A where
  idx k := Fin k → NonzeroMultiIndex l
  d _ x b := barFace Z m b x

/-- Paper: Complete (III.4.2.3.12)–(III.4.2.3.13), p. 320. The transpose
of the Tate differential on arbitrary coefficient families. -/
@[expose] def tateRows (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V) :
    CoefficientRows A where
  idx k := {b : Mon // tateDegree b = k}
  d k x b := tateDiffCoeff p X lam
    (fun a => if h : tateDegree a = k then x ⟨a, h⟩ else 0) b.val

private theorem negativeTate {t : V} {p : ℕ} {X : Idx → Module.End V A} {lam : ℕ → V}
    {D : CochainComplex (ModuleCat.{1} V) ℤ} (hD : TateCoordinates t p X lam D)
    (n : ℤ) (hn : n < 0) : IsZero (D.X n) := by
  have : Subsingleton (D.X n) := by
    refine ⟨fun x y => (hD.equiv n).injective (Subtype.ext (funext fun b => ?_))⟩
    have he : 0 ≤ tateDegree b.val := by
      rw [tateDegree, Finsupp.sum]
      positivity
    exact (hn.not_ge (b.property ▸ he)).elim
  exact ModuleCat.isZero_of_subsingleton _

/-- The differential on constant zero-cochains records all positive
distributions. Its restricted range gives exactly the decay needed to pull
back along homogeneous comparison maps and homotopies. -/
private theorem barAction_finite (t : V) (Z : (Fin l → ℕ) → Module.End V A)
    {m : (Fin l → ℕ) → (Fin l → ℕ) → V}
    {C : CochainComplex (ModuleCat.{1} V) ℤ}
    (hC : BarCoordinates t Z m C)
    (x : A) (r : ℕ) : {a | ¬ ∃ y, Z a x = t ^ r • y}.Finite := by
  classical
  let y : restrictedFamilies t
      (fun _ : Fin 0 → NonzeroMultiIndex l => A) :=
    ⟨fun _ => x, fun _ => Set.toFinite _⟩
  let z := (hC.equiv 0).symm y
  let w := hC.equiv (0+1) (C.d (0 : ℕ) (0+1 : ℕ) z)
  refine (((w.property r).image (fun a => (a 0).val)).insert 0).subset ?_
  intro a ha
  by_cases h : a = 0
  · exact Or.inl h
  let s : Fin (0+1) → NonzeroMultiIndex l := fun _ => ⟨a, h⟩
  refine Or.inr ⟨s, ?_, rfl⟩
  rintro ⟨b, hb⟩
  have he : w.val s = Z a x := by
    refine (hC.differential 0 ((hC.equiv 0).symm y) s).trans ?_
    rw [LinearEquiv.apply_symm_apply, barFace, Fintype.sum_empty, add_zero]
    rfl
  rw [he] at hb
  exact ha ⟨b, hb⟩

/-- Paper: Complete Proposition III.4.2.3.3, pp. 320–321. The algebraic
comparison matrices restrict to the completed cochains. -/
theorem restrictBarTate {t : V} {Z : (Fin l → ℕ) → Module.End V A}
    {m : (Fin l → ℕ) → (Fin l → ℕ) → V} {p : ℕ}
    {X : Idx → Module.End V A} {lam : ℕ → V}
    {C D : CochainComplex (ModuleCat.{1} V) ℤ}
    (hC : BarCoordinates t Z m C) (hD : TateCoordinates t p X lam D)
    (H : DistributionComparison Z (barRows Z m) (tateRows p X lam)) :
    ∃ f : C ⟶ D, QuasiIso f := by
  refine restrictMatrices (C := C) (D := D) ?_ ?_ (barAction_finite t Z hC) H
  · exact ⟨hC.negative, hC.equiv, fun k x => funext (hC.differential k x)⟩
  · exact ⟨negativeTate hD, fun k => hD.equiv k, fun k x => funext (hD.differential k x)⟩

end Application

end Masullo.ADIII.IntegralTate
