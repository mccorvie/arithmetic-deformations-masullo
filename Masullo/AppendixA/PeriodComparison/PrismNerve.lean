module

public import Masullo.AppendixA.PeriodComparison.TestPrisms
import Masullo.AppendixA.PeriodComparison.PrismNerve_Imports

/-! Complete, Appendix A.

ADI v1, §7.6.2 "The geometric base change in this case" (second part), p. 102 (TeX lines
7666–7717): Lemma 7.6.6 (`lem:i7-prism-lifts`), characterizing the cosimplicial prism nerve `E_B^•`
with the canonical mark induced by `R` and separating the arbitrary transversal oriented prism
helper from the two Definition 7.6.4 specializations `(D_p, (d))` and `(A_inf, (ξ̃))`.

Conventions are in the header of `Sec7h2`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem)
open Masullo.ADIV.PrimeComparison (RelativeMark)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)

/-! ### Lemma 7.6.6: the cosimplicial prism nerve `E_B^•` representing lifts of parameters -/

section PrismLifts

/-- Paper: Complete Lemma A.7.6.7, p. 593, `lem:i7-prism-lifts`. A cosimplicial commutative `B`-algebra `E`
is the prism nerve `E_B^•` attached to étale coordinates `F : ZFrame r R` over `(B, (t))` when:
1. each `E.obj a` is isomorphic to `E_B^{a.len}` equipped with a bounded prism structure
   `M a : RelativeMark p (baseModRingAlg p B t R) (prismNerveAlg p B t R r a.len)` whose mark on
   `R` is the canonical map `prismNerveRingMap` modulo `t` ("with the point induced by `R`"),
   satisfying `δ(x_{i,k}) = x_{i,k+1}`, `δ(u_{i,j,l}) = u_{i,j,l+1}`, lift residue compatibility,
   and flatness at every `(pᵃ, tᵇ)`-precision;
2. every cosimplicial structure map `E.map θ` is a `δ`-map compatible with `mark` sending the
   `j`-th lift to the `θ(j)`-th lift;
3. for every test prism `(Q, Z)` over `R(B/t)`, `E_B^n` represents `(n + 1)`-tuples of lifts of
   `(x₁, …, x_r)` in `Q` (in particular `E_B^0` represents single lifts and `E_B^n` represents its
   `(n + 1)`-fold product). -/
@[expose] def IsPrismNerve (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (E : CosimplicialObject (CommAlgCat.{0} B)) : Prop :=
  ∃ (e : ∀ a : SimplexCategory, E.obj a ≅ prismNerveAlg p B t R r a.len)
    (M : ∀ a : SimplexCategory,
      RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
        (prismNerveAlg p B t R r a.len)),
    (∀ (a : SimplexCategory) (z : R),
      (M a).mark (baseModRingOfR p B t R z) =
        Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
          (prismNerveRingMap p B t R r a.len z)) ∧
    (∀ (a : SimplexCategory) (i : Fin r) (k : ℕ),
      prismVarX p B t R a.len F i (k + 1) = (M a).delta.delta (prismVarX p B t R a.len F i k)) ∧
    (∀ (a : SimplexCategory) (i : Fin r) (j : Fin a.len) (l : ℕ),
      prismVarU p B t R a.len i j (l + 1) =
        (M a).delta.delta (prismVarU p B t R a.len i j l)) ∧
    (∀ (a : SimplexCategory) (i : Fin r) (j : Fin (a.len + 1)),
      Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
          (prismLift p B t R a.len F i j) =
        (M a).mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) ∧
    (∀ (n a b : ℕ),
      let IB : Ideal B := Ideal.span {((p.val : ℕ) : B) ^ a, t ^ b}
      let IE : Ideal (prismNerveRing p B t R r n) := IB.map (prismNerveBaseMap p B t R r n)
      let _ : Algebra (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE) :=
        (Ideal.quotientMap IE (prismNerveBaseMap p B t R r n) Ideal.le_comap_map).toAlgebra
      Module.Flat (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE)) ∧
    (∀ {a b : SimplexCategory} (θ : a ⟶ b),
      let φ := (e a).inv ≫ E.map θ ≫ (e b).hom
      (∀ x, φ.hom ((M a).delta.delta x) = (M b).delta.delta (φ.hom x)) ∧
      (∀ (i : Fin r) (j : Fin (a.len + 1)),
        φ.hom (prismLift p B t R a.len F i j) =
          prismLift p B t R b.len F i (θ.toOrderHom j)) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M b).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r b.len)))
              (φ.hom y))) ∧
    (∀ (a : SimplexCategory) (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q)
        (v : Fin r → Fin (a.len + 1) → Q),
      (∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
          Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∃! g : prismNerveAlg p B t R r a.len ⟶ Q,
        (∀ x, g.hom ((M a).delta.delta x) = Z.delta.delta (g.hom x)) ∧
        (∀ i j, g.hom (prismLift p B t R a.len F i j) = v i j) ∧
        (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
          (M a).mark x =
              Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
            Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y)))

section

private theorem sec7h2b_isPrismNerve_unique (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (E₁ E₂ : CosimplicialObject (CommAlgCat.{0} B))
    (h₁ : IsPrismNerve p t F E₁) (h₂ : IsPrismNerve p t F E₂) :
    Nonempty (E₁ ≅ E₂) := by
  rcases h₁ with ⟨e₁, M₁, -, -, -, hlift₁, -, hmap₁, huniv₁⟩
  rcases h₂ with ⟨e₂, M₂, -, -, -, hlift₂, -, hmap₂, huniv₂⟩
  let g : ∀ a : SimplexCategory, prismNerveAlg p B t R r a.len ⟶ prismNerveAlg p B t R r a.len :=
    fun a ↦ (huniv₁ a (prismNerveAlg p B t R r a.len) (M₂ a)
      (prismLift p B t R a.len F) (hlift₂ a)).exists.choose
  have hg : ∀ a : SimplexCategory,
      (∀ x, (g a).hom ((M₁ a).delta.delta x) = (M₂ a).delta.delta ((g a).hom x)) ∧
      (∀ i j, (g a).hom (prismLift p B t R a.len F i j) = prismLift p B t R a.len F i j) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M₁ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M₂ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
              ((g a).hom y)) :=
    fun a ↦ (huniv₁ a (prismNerveAlg p B t R r a.len) (M₂ a)
      (prismLift p B t R a.len F) (hlift₂ a)).exists.choose_spec
  let h : ∀ a : SimplexCategory, prismNerveAlg p B t R r a.len ⟶ prismNerveAlg p B t R r a.len :=
    fun a ↦ (huniv₂ a (prismNerveAlg p B t R r a.len) (M₁ a)
      (prismLift p B t R a.len F) (hlift₁ a)).exists.choose
  have hh : ∀ a : SimplexCategory,
      (∀ x, (h a).hom ((M₂ a).delta.delta x) = (M₁ a).delta.delta ((h a).hom x)) ∧
      (∀ i j, (h a).hom (prismLift p B t R a.len F i j) = prismLift p B t R a.len F i j) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M₂ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M₁ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
              ((h a).hom y)) :=
    fun a ↦ (huniv₂ a (prismNerveAlg p B t R r a.len) (M₁ a)
      (prismLift p B t R a.len F) (hlift₁ a)).exists.choose_spec
  have hgh : ∀ a : SimplexCategory, g a ≫ h a = 𝟙 (prismNerveAlg p B t R r a.len) := fun a ↦ by
    refine (huniv₁ a (prismNerveAlg p B t R r a.len) (M₁ a)
      (prismLift p B t R a.len F) (hlift₁ a)).unique ?_ ?_
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg (h a).hom ((hg a).1 x)).trans ((hh a).1 ((g a).hom x))
      · exact (congrArg (h a).hom ((hg a).2.1 i j)).trans ((hh a).2.1 i j)
      · exact (hh a).2.2 x ((g a).hom y) ((hg a).2.2 x y hy)
    · exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hy ↦ hy⟩
  have hhg : ∀ a : SimplexCategory, h a ≫ g a = 𝟙 (prismNerveAlg p B t R r a.len) := fun a ↦ by
    refine (huniv₂ a (prismNerveAlg p B t R r a.len) (M₂ a)
      (prismLift p B t R a.len F) (hlift₂ a)).unique ?_ ?_
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg (g a).hom ((hh a).1 x)).trans ((hg a).1 ((h a).hom x))
      · exact (congrArg (g a).hom ((hh a).2.1 i j)).trans ((hg a).2.1 i j)
      · exact (hg a).2.2 x ((h a).hom y) ((hh a).2.2 x y hy)
    · exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hy ↦ hy⟩
  let isoA : ∀ a : SimplexCategory, prismNerveAlg p B t R r a.len ≅ prismNerveAlg p B t R r a.len :=
    fun a ↦ ⟨g a, h a, hgh a, hhg a⟩
  refine ⟨NatIso.ofComponents (fun a ↦ e₁ a ≪≫ isoA a ≪≫ (e₂ a).symm) ?_⟩
  intro a b θ
  have hnat : ((e₁ a).inv ≫ E₁.map θ ≫ (e₁ b).hom) ≫ g b =
      g a ≫ ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom) := by
    refine (huniv₁ a (prismNerveAlg p B t R r b.len) (M₂ b)
      (fun i j ↦ prismLift p B t R b.len F i (θ.toOrderHom j))
      (fun i j ↦ hlift₂ b i (θ.toOrderHom j))).unique ?_ ?_
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg (g b).hom ((hmap₁ θ).1 x)).trans ((hg b).1 _)
      · exact (congrArg (g b).hom ((hmap₁ θ).2.1 i j)).trans ((hg b).2.1 i (θ.toOrderHom j))
      · exact (hg b).2.2 x _ ((hmap₁ θ).2.2 x y hy)
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom).hom ((hg a).1 x)).trans ((hmap₂ θ).1 _)
      · exact (congrArg ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom).hom ((hg a).2.1 i j)).trans
          ((hmap₂ θ).2.1 i j)
      · exact (hmap₂ θ).2.2 x _ ((hg a).2.2 x y hy)
  calc
    E₁.map θ ≫ (e₁ b ≪≫ isoA b ≪≫ (e₂ b).symm).hom
        = (e₁ a).hom ≫ (((e₁ a).inv ≫ E₁.map θ ≫ (e₁ b).hom) ≫ g b) ≫ (e₂ b).inv := by
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, isoA]
    _ = (e₁ a).hom ≫ (g a ≫ ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom)) ≫ (e₂ b).inv := by
          rw [hnat]
    _ = (e₁ a ≪≫ isoA a ≪≫ (e₂ a).symm).hom ≫ E₂.map θ := by
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
            isoA]

private theorem sec7h2b_exists_prismNerve_of_degreewise (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (M : ∀ n : ℕ, RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
      (prismNerveAlg p B t R r n))
    (hmark : ∀ (n : ℕ) (z : R),
      (M n).mark (baseModRingOfR p B t R z) =
        Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r n)))
          (prismNerveRingMap p B t R r n z))
    (hX : ∀ (n : ℕ) (i : Fin r) (k : ℕ),
      prismVarX p B t R n F i (k + 1) = (M n).delta.delta (prismVarX p B t R n F i k))
    (hU : ∀ (n : ℕ) (i : Fin r) (j : Fin n) (l : ℕ),
      prismVarU p B t R n i j (l + 1) = (M n).delta.delta (prismVarU p B t R n i j l))
    (hlift : ∀ (n : ℕ) (i : Fin r) (j : Fin (n + 1)),
      Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r n)))
          (prismLift p B t R n F i j) =
        (M n).mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))))
    (hflat : ∀ (n a b : ℕ),
      let IB : Ideal B := Ideal.span {((p.val : ℕ) : B) ^ a, t ^ b}
      let IE : Ideal (prismNerveRing p B t R r n) := IB.map (prismNerveBaseMap p B t R r n)
      let _ : Algebra (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE) :=
        (Ideal.quotientMap IE (prismNerveBaseMap p B t R r n) Ideal.le_comap_map).toAlgebra
      Module.Flat (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE))
    (huniv : ∀ (n : ℕ) (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q)
        (v : Fin r → Fin (n + 1) → Q),
      (∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
          Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∃! g : prismNerveAlg p B t R r n ⟶ Q,
        (∀ x, g.hom ((M n).delta.delta x) = Z.delta.delta (g.hom x)) ∧
        (∀ i j, g.hom (prismLift p B t R n F i j) = v i j) ∧
        (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r n),
          (M n).mark x =
              Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r n))) y →
            Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y))) :
    ∃ E : CosimplicialObject (CommAlgCat.{0} B), IsPrismNerve p t F E := by
  let mapFn : ∀ {a b : SimplexCategory}, (a ⟶ b) →
      (prismNerveAlg p B t R r a.len ⟶ prismNerveAlg p B t R r b.len) :=
    fun {a b} θ ↦ (huniv a.len (prismNerveAlg p B t R r b.len) (M b.len)
      (fun i j ↦ prismLift p B t R b.len F i (θ.toOrderHom j))
      (fun i j ↦ hlift b.len i (θ.toOrderHom j))).exists.choose
  have hmapFn : ∀ {a b : SimplexCategory} (θ : a ⟶ b),
      (∀ x, (mapFn θ).hom ((M a.len).delta.delta x) = (M b.len).delta.delta ((mapFn θ).hom x)) ∧
      (∀ i j, (mapFn θ).hom (prismLift p B t R a.len F i j) =
        prismLift p B t R b.len F i (θ.toOrderHom j)) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M a.len).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M b.len).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r b.len)))
              ((mapFn θ).hom y)) :=
    fun {a b} θ ↦ (huniv a.len (prismNerveAlg p B t R r b.len) (M b.len)
      (fun i j ↦ prismLift p B t R b.len F i (θ.toOrderHom j))
      (fun i j ↦ hlift b.len i (θ.toOrderHom j))).exists.choose_spec
  let E : CosimplicialObject (CommAlgCat.{0} B) :=
    { obj := fun a ↦ prismNerveAlg p B t R r a.len
      map := fun θ ↦ mapFn θ
      map_id := fun a ↦ by
        refine (huniv a.len (prismNerveAlg p B t R r a.len) (M a.len)
          (fun i j ↦ prismLift p B t R a.len F i ((𝟙 a : a ⟶ a).toOrderHom j))
          (fun i j ↦ hlift a.len i ((𝟙 a : a ⟶ a).toOrderHom j))).unique (hmapFn (𝟙 a)) ?_
        exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hy ↦ hy⟩
      map_comp := fun {a b c} θ η ↦ by
        refine (huniv a.len (prismNerveAlg p B t R r c.len) (M c.len)
          (fun i j ↦ prismLift p B t R c.len F i ((θ ≫ η).toOrderHom j))
          (fun i j ↦ hlift c.len i ((θ ≫ η).toOrderHom j))).unique (hmapFn (θ ≫ η)) ?_
        refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
        · exact (congrArg (mapFn η).hom ((hmapFn θ).1 x)).trans ((hmapFn η).1 _)
        · exact (congrArg (mapFn η).hom ((hmapFn θ).2.1 i j)).trans
            ((hmapFn η).2.1 i (θ.toOrderHom j))
        · exact (hmapFn η).2.2 x _ ((hmapFn θ).2.2 x y hy) }
  refine ⟨E, fun a ↦ Iso.refl _, fun a ↦ M a.len, fun a z ↦ hmark a.len z,
    fun a i k ↦ hX a.len i k, fun a i j l ↦ hU a.len i j l, fun a i j ↦ hlift a.len i j,
    hflat, fun {a b} θ ↦ ?_, fun a Q Z v hv ↦ huniv a.len Q Z v hv⟩
  have hφ : (Iso.refl (E.obj a)).inv ≫ E.map θ ≫ (Iso.refl (E.obj b)).hom = mapFn θ := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id, E]
  rw [hφ]
  exact hmapFn θ

private theorem sec7h2b_covers_of_eq_mark0 (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (M M0 : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
      (prismNerveAlg p B t R r 0))
    (huniv0 : ∀ (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q)
        (v : Fin r → Fin 1 → Q),
      (∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
          Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∃! g : prismNerveAlg p B t R r 0 ⟶ Q,
        (∀ x, g.hom (M.delta.delta x) = Z.delta.delta (g.hom x)) ∧
        (∀ i j, g.hom (prismLift p B t R 0 F i j) = v i j) ∧
        (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r 0),
          M.mark x =
              Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0))) y →
            Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y)))
    (hδ : ∀ x, M0.delta.delta x = M.delta.delta x)
    (hm : ∀ x, M0.mark x = M.mark x)
    (Q : CommAlgCat.{0} B)
    (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q) :
    ∃ g : prismNerveAlg p B t R r 0 ⟶ Q,
      (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r 0),
        M0.mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0))) y →
          Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y)) := by
  let v : Fin r → Fin 1 → Q := fun i _ ↦
    (Ideal.Quotient.mk_surjective (Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))))).choose
  have hv : ∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
      Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))) :=
    fun i _ ↦
      (Ideal.Quotient.mk_surjective
        (Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))))).choose_spec
  obtain ⟨g, ⟨hgδ, -, hgm⟩, -⟩ := huniv0 Q Z v hv
  exact ⟨g, fun x ↦ by rw [hδ x]; exact hgδ x, fun x y hy ↦ hgm x y ((hm x).symm.trans hy)⟩

end

namespace Nerve

open Masullo.ADII.Scholze Masullo.ADII.Scholze.PeriodEnvelope
open TauCeti RingTheory.Sequence
open scoped TensorProduct

/-! The generators are handled before specializing to the nerve. This keeps the
ring structures on the completions abstract throughout the Frobenius construction. -/

section Completion

variable {A E T : Type} [CommRing A] [CommRing E] [CommRing T] {I : Ideal A}

/-- An abstract presentation of a ring by a specified completion map. -/
private def Presents (I : Ideal A) (i : A →+* E) : Prop :=
  ∃ e : E ≃+* AdicCompletion I A, e.toRingHom.comp i = algebraMap A _

variable {i : A →+* E}

private theorem Presents.complete (h : Presents I i) (fg : I.FG) :
    IsAdicComplete (I.map i) E := by
  obtain ⟨e, he⟩ := h
  apply (IsAdicComplete.congr_ringEquiv _ e).mp
  change IsAdicComplete ((I.map i).map e.toRingHom) _
  rw [Ideal.map_map, he]
  exact AdicCompletion.isAdicComplete_self _ fg

private theorem Presents.lift (h : Presents I i) {J : Ideal T} [IsAdicComplete J T]
    (f : A →+* T) (hf : I.map f ≤ J) : ∃ g : E →+* T, ∀ x, g (i x) = f x := by
  obtain ⟨e, he⟩ := h
  refine ⟨(AdicCompletion.liftOfComplete f hf).comp e.toRingHom, fun x => ?_⟩
  rw [RingHom.comp_apply, ← RingHom.comp_apply e.toRingHom i, he,
    AdicCompletion.liftOfComplete_algebraMap]

private theorem Presents.dense (h : Presents I i) (fg : I.FG) (x : E) (n : ℕ) :
    ∃ y, x - i y ∈ (I.map i) ^ n := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg n (e x)
  refine ⟨y, ?_⟩
  have h' : e (x - i y) ∈ ((I.map i) ^ n).map e.toRingHom := by
    rw [map_sub, Ideal.map_pow, Ideal.map_map, he, ← Ideal.map_pow]
    exact (RingHom.congr_fun he y).symm ▸ hy
  obtain ⟨u, hu, heq⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h'
  exact e.injective heq ▸ hu

private theorem Presents.ext (h : Presents I i) (fg : I.FG) {J : Ideal T} [IsHausdorff J T]
    {f g : E →+* T} (hf : I.map i ≤ J.comap f) (hg : I.map i ≤ J.comap g)
    (he : f.comp i = g.comp i) : f = g := by
  refine RingHom.ext fun x => (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n => ?_
  obtain ⟨y, hy⟩ := h.dense fg x n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  have h₁ := Ideal.map_mem_pow_of_le_comap f hf hy
  have h₂ := Ideal.map_mem_pow_of_le_comap g hg hy
  rw [map_sub, ← RingHom.comp_apply, he] at h₁
  rw [map_sub] at h₂
  simpa only [RingHom.comp_apply, sub_sub_sub_cancel_right] using (J ^ n).sub_mem h₁ h₂

/-- A quotient by an open ideal is unchanged by completion. -/
private theorem Presents.bijective (h : Presents I i) (fg : I.FG) {K : Ideal A}
    (hK : ∃ n : ℕ, I ^ n ≤ K) :
    Function.Bijective (Ideal.quotientMap (K.map i) i Ideal.le_comap_map) := by
  constructor
  · obtain ⟨e, he⟩ := h
    refine Ideal.quotientMap_injective' fun x hx => ?_
    have hm := Ideal.mem_map_of_mem e.toRingHom (show i x ∈ K.map i from hx)
    rw [Ideal.map_map, he, ← AdicCompletion.ker_toQuotient I hK fg, RingHom.mem_ker,
      ← RingHom.comp_apply e.toRingHom i, he] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((AdicCompletion.toQuotient_of I hK x).symm.trans hm)
  · intro x
    obtain ⟨n, hn⟩ := hK
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := h.dense fg x n
    rw [← Ideal.map_pow] at hy
    exact ⟨Ideal.Quotient.mk K y, (Ideal.Quotient.eq.mpr (Ideal.map_mono hn hy)).symm⟩

private theorem Presents.flat {B : Type} [CommRing B] (h : Presents I i) (fg : I.FG)
    (f : B →+* A) (hf : f.Flat) (L : Ideal B) (hL : ∃ n : ℕ, I ^ n ≤ L.map f) :
    (Ideal.quotientMap (L.map (i.comp f)) (i.comp f) Ideal.le_comap_map).Flat := by
  have aux (M : Ideal E) (eM : M = (L.map f).map i) (hl : L ≤ M.comap (i.comp f)) :
      (Ideal.quotientMap M (i.comp f) hl).Flat := by
    subst M
    have eq : Ideal.quotientMap ((L.map f).map i) (i.comp f) hl =
        (Ideal.quotientMap _ i (Ideal.le_comap_map (I := L.map f))).comp
          (Ideal.quotientMap _ f Ideal.le_comap_map) := by
      apply RingHom.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    rw [eq]
    exact (RingHom.flat_quotientMap f hf L).comp (RingHom.Flat.of_bijective (h.bijective fg hL))
  exact aux _ (Ideal.map_map f i).symm _

end Completion

section Regular

variable {A E : Type} [CommRing A] [CommRing E] {a b : A}

private theorem flat_pair (h : IsWeaklyRegular A [a, b]) (i : A →+* E) (hi : i.Flat) :
    IsWeaklyRegular E [i a, i b] := by
  let := i.toAlgebra
  have : Module.Flat A E := hi
  exact h.of_flat («S» := E)

private theorem regular_pair_iff : IsWeaklyRegular A [a, b] ↔
    IsLeftRegular a ∧ IsLeftRegular (Ideal.Quotient.mk (Ideal.span {a}) b) := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top, isLeftRegular_iff_right_eq_zero_of_mul
      (R := A ⧸ Ideal.span {a})]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h x hx)
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (h _ (by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx))

private theorem Presents.pair {i : A →+* E} (h : Presents (Ideal.span {b, a}) i)
    (hr : IsWeaklyRegular A [a, b]) : IsWeaklyRegular E [i b, i a] := by
  obtain ⟨e, he⟩ := h
  have hh := flat_pair (completion_pair_swap hr) e.symm.toRingHom
    (RingHom.Flat.of_bijective e.symm.bijective)
  have eq (x : A) : e.symm.toRingHom (algebraMap A _ x) = i x :=
    e.symm_apply_eq.mpr (RingHom.congr_fun he x).symm
  rwa [eq, eq] at hh

private theorem pair_swap (h : IsWeaklyRegular A [a, b]) [IsAdicComplete (Ideal.span {a, b}) A] :
    IsWeaklyRegular A [b, a] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact ⟨(divisionBound_second h).regular.left.isSMulRegular, by
    have hs := h.isSMulRegular_quotSMulTop_pow_swap 1 1
    rw [pow_one, pow_one] at hs
    exact hs⟩

end Regular

section Charts

variable {B R E T σ : Type} [CommRing B] [CommRing R] [CommRing E] [CommRing T]
    {p : ℕ} {t : B} {b : B →+* E} {z : R →+* E} {v : σ → E} {r : ℕ}

private theorem tensor_ext {f g : B ⊗[ℤ] R →+* T}
    (hl : ∀ x, f (x ⊗ₜ[ℤ] 1) = g (x ⊗ₜ[ℤ] 1))
    (hr : ∀ x, f (1 ⊗ₜ[ℤ] x) = g (1 ⊗ₜ[ℤ] x)) : f = g :=
  Algebra.TensorProduct.ringHom_ext (RingHom.ext hl) (RingHom.ext hr)

private theorem tensor_lift (f : B →+* T) (g : R →+* T) :
    ∃ l : B ⊗[ℤ] R →+* T, (∀ x, l (x ⊗ₜ[ℤ] 1) = f x) ∧ (∀ x, l (1 ⊗ₜ[ℤ] x) = g x) := by
  refine ⟨(Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom, fun x => ?_, fun y => ?_⟩
  · change f x * g 1 = f x
    rw [map_one, mul_one]
  · change f 1 * g y = g y
    rw [map_one, one_mul]

private theorem coord_ext (f g : MvPolynomial (Fin r) ℤ →+* T)
    (h : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext
    (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (g.comp MvPolynomial.C))) h

private theorem etale_ext (F : ZFrame r R) {f g : R →+* T}
    (hx : ∀ i, f (F.x (MvPolynomial.X i)) = g (F.x (MvPolynomial.X i)))
    (he : ∀ x, f x - g x ∈ Ring.jacobson T) : f = g :=
  sec9h_etale_ext F.x.toRingHom F.etale f g (coord_ext _ _ hx) he

private theorem etale_lift (F : ZFrame r R) (J : Ideal T) [IsAdicComplete J T]
    (f : R →+* T ⧸ J) (a : Fin r → T)
    (ha : ∀ i, Ideal.Quotient.mk J (a i) = f (F.x (MvPolynomial.X i))) :
    ∃ l : R →+* T, (∀ i, l (F.x (MvPolynomial.X i)) = a i) ∧
      ∀ x, Ideal.Quotient.mk J (l x) = f x := by
  let g := (MvPolynomial.aeval (R := ℤ) a).toRingHom
  have hg (i : Fin r) : g (MvPolynomial.X i) = a i := MvPolynomial.aeval_X _ _
  have he : f.comp F.x.toRingHom = (Ideal.Quotient.mk J).comp g :=
    coord_ext _ _ fun i => (ha i).symm.trans (congrArg (Ideal.Quotient.mk J) (hg i).symm)
  let P := MvPolynomial (Fin r) ℤ
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P T := g.toAlgebra
  have : Algebra.Etale P R := F.etale
  let u : R →ₐ[P] T ⧸ J := { f with commutes' := RingHom.congr_fun he }
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete u
  exact ⟨l.toRingHom, fun i => (l.commutes (MvPolynomial.X i)).trans (hg i), AlgHom.congr_fun hl⟩

local notation "Poly" => MvPolynomial σ (B ⊗[ℤ] R)
local notation "inc" => (MvPolynomial.C.comp Algebra.TensorProduct.includeLeftRingHom : B →+* Poly)

/-- A chart presented by completing a polynomial algebra over the tensor product. -/
private structure CompletedChart (p : ℕ) (t : B) (b : B →+* E) (z : R →+* E) (v : σ → E) where
  poly : Poly →+* E
  presentation : Presents (Ideal.span {(p : Poly), inc t}) poly
  base (x : B) : poly (MvPolynomial.C (x ⊗ₜ[ℤ] 1)) = b x
  coeff (x : R) : poly (MvPolynomial.C (1 ⊗ₜ[ℤ] x)) = z x
  var (i : σ) : poly (MvPolynomial.X i) = v i

namespace CompletedChart

private theorem ideal (C : CompletedChart p t b z v) :
    (Ideal.span {(p : Poly), inc t}).map C.poly = Ideal.span {(p : E), b t} := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
    show C.poly (inc t) = b t from C.base t]

private theorem complete (C : CompletedChart p t b z v) :
    IsAdicComplete (Ideal.span {(p : E), b t}) E := by
  rw [← C.ideal]
  exact C.presentation.complete (Submodule.fg_span (Set.toFinite _))

private theorem dense (C : CompletedChart p t b z v) (x : E) (n : ℕ) :
    ∃ y, x - C.poly y ∈ Ideal.span {(p : E), b t} ^ n := by
  rw [← C.ideal]
  exact C.presentation.dense (Submodule.fg_span (Set.toFinite _)) x n

private theorem poly_ext (C : CompletedChart p t b z v) {f g : E →+* T} (hb : ∀ x, f (b x) = g (b x))
    (hz : ∀ x, f (z x) = g (z x)) (hv : ∀ i, f (v i) = g (v i)) :
    f.comp C.poly = g.comp C.poly := by
  apply MvPolynomial.ringHom_ext
  · suffices (f.comp C.poly).comp MvPolynomial.C = (g.comp C.poly).comp MvPolynomial.C from
      RingHom.congr_fun this
    exact tensor_ext (fun x => by simp only [RingHom.comp_apply, C.base, hb])
      (fun x => by simp only [RingHom.comp_apply, C.coeff, hz])
  · intro i
    simp only [RingHom.comp_apply, C.var, hv]

private theorem lift (C : CompletedChart p t b z v) (J : Ideal T) [IsAdicComplete J T] (f : B →+* T)
    (hf : (p : T) ∈ J) (ht : f t ∈ J) (g : R →+* T) (w : σ → T) :
    ∃ l : E →+* T, (∀ x, l (b x) = f x) ∧ (∀ x, l (z x) = g x) ∧ ∀ i, l (v i) = w i := by
  obtain ⟨d, hd, hd'⟩ := tensor_lift f g
  let a := MvPolynomial.eval₂Hom d w
  have ha : (Ideal.span {(p : Poly), inc t}).map a ≤ J := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, Ideal.span_insert,
      sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    refine ⟨hf, ?_⟩
    change a (MvPolynomial.C (t ⊗ₜ[ℤ] (1 : R))) ∈ J
    rw [MvPolynomial.eval₂Hom_C, hd]
    exact ht
  obtain ⟨l, hl⟩ := C.presentation.lift a ha
  refine ⟨l, fun x => ?_, fun x => ?_, fun i => ?_⟩
  · rw [← C.base, hl, MvPolynomial.eval₂Hom_C, hd]
  · rw [← C.coeff, hl, MvPolynomial.eval₂Hom_C, hd']
  · rw [← C.var, hl, MvPolynomial.eval₂Hom_X']

private theorem map_joint {f : E →+* T} {J : Ideal T} (hp : (p : T) ∈ J)
    (ht : f (b t) ∈ J) : Ideal.span {(p : E), b t} ≤ J.comap f := by
  rw [Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact ⟨hp, ht⟩

private theorem ext (C : CompletedChart p t b z v) {f g : E →+* T} {J : Ideal T} [IsHausdorff J T]
    (hp : (p : T) ∈ J) (ht : f (b t) ∈ J) (hb : ∀ x, f (b x) = g (b x))
    (hz : ∀ x, f (z x) = g (z x)) (hv : ∀ i, f (v i) = g (v i)) : f = g := by
  apply C.presentation.ext (Submodule.fg_span (Set.toFinite _)) (J := J) _ _ (C.poly_ext hb hz hv)
  · rw [C.ideal]
    exact map_joint hp ht
  · rw [C.ideal]
    exact map_joint hp ((hb t) ▸ ht)

private theorem poly_flat [Algebra.Smooth ℤ R] : (inc).Flat := by
  have h₁ : (algebraMap B (B ⊗[ℤ] R)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have h₂ : (algebraMap (B ⊗[ℤ] R) Poly).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  exact h₁.comp h₂

/-- Rectangular reductions of the completed chart are flat by base change,
since the extended ideal contains the joint power of exponent `a + k`. -/
private theorem flat (C : CompletedChart p t b z v) [Algebra.Smooth ℤ R] (a k : ℕ) :
    let L : Ideal B := Ideal.span {(p : B) ^ a, t ^ k}
    (Ideal.quotientMap (L.map b) b Ideal.le_comap_map).Flat := by
  intro L
  have he : b = C.poly.comp inc := RingHom.ext fun x => (C.base x).symm
  rw [he]
  refine C.presentation.flat (Submodule.fg_span (Set.toFinite _)) inc poly_flat L
    ⟨a + k, ?_⟩
  dsimp only [L]
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_pow, map_pow, map_natCast]
  exact Ideal.span_pair_pow_add_le_span_pow_pair _ _ _ _

private theorem regular (C : CompletedChart p t b z v) [Algebra.Smooth ℤ R]
    (hr : IsWeaklyRegular B [t, (p : B)]) :
    IsWeaklyRegular E [(p : E), b t] ∧ IsWeaklyRegular E [b t, (p : E)] := by
  have h := flat_pair hr inc poly_flat
  rw [map_natCast] at h
  have hh := C.presentation.pair h
  rw [map_natCast, show C.poly (inc t) = b t from C.base _] at hh
  have := C.complete
  exact ⟨hh, pair_swap hh⟩

end CompletedChart
end Charts

section Frobenius

variable {p : ℕ} [Fact p.Prime] {B R E σ : Type} [CommRing B] [CommRing R] [CommRing E]
    {t : B} {b : B →+* E} {z : R →+* E} {v : σ → E} {r : ℕ}

local notation "P(" A ")" => Ideal.span {(p : A)}
local notation "K" => Ideal.span {(p : E), b t}

private def modFrob (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    A →+* A ⧸ Ideal.span {(p : A)} where
  toFun x := Ideal.Quotient.mk _ (x ^ p)
  map_one' := by rw [one_pow, map_one]
  map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero, map_zero]
  map_mul' x y := by rw [mul_pow, map_mul]
  map_add' x y := by
    rw [← map_add]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨_, (DeltaRing.natCast_mul_addCorrection (p := p) x y).symm⟩)).symm

private theorem modFrob_eq (x y : E) :
    Ideal.Quotient.mk P(E) (x ^ p + p * y) = modFrob p E x := by
  apply Ideal.Quotient.eq.mpr
  rw [add_sub_cancel_left]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

namespace CompletedChart

/-- The division estimate makes congruence modulo p closed for the joint topology. -/
private theorem frob_of_poly (C : CompletedChart p t b z v)
    (hr : IsWeaklyRegular E [b t, (p : E)]) (φ : E →+* E)
    (ht : φ (b t) ∈ K) (hφ : ((Ideal.Quotient.mk P(E)).comp φ).comp C.poly =
      (modFrob p E).comp C.poly) : DeltaRing.IsFrobeniusLift p φ := by
  have hd : DivisionBound K (p : E) := by
    rw [Ideal.span_pair_comm]
    exact divisionBound_second hr
  have := C.complete
  have hc : K ≤ (K).comap φ := map_joint (Ideal.subset_span (Set.mem_insert _ _)) ht
  refine ⟨fun x => hd.dvd fun n => ?_⟩
  obtain ⟨y, hy⟩ := C.dense x n
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (RingHom.congr_fun hφ y))
  change φ (C.poly y) - C.poly y ^ p = p * u at hu
  have h₁ := Ideal.map_mem_pow_of_le_comap φ hc hy
  rw [map_sub] at h₁
  have h₂ : x ^ p - C.poly y ^ p ∈ K ^ n := Ideal.Quotient.eq.mp (by
    rw [map_pow, map_pow, Ideal.Quotient.eq.mpr hy])
  refine ⟨u, ?_⟩
  rw [← hu, sub_sub_sub_comm]
  exact (K ^ n).sub_mem h₁ h₂

variable [DeltaRing p B]

/-- First lift Frobenius on the étale coefficient ring with the specified
coordinate values, then extend over the free variables and complete. -/
private theorem frob (C : CompletedChart p t b z v) (F : ZFrame r R)
    (hr : IsWeaklyRegular E [b t, (p : E)]) (a : Fin r → E) (w : σ → E) :
    ∃ φ : E →+* E, DeltaRing.IsFrobeniusLift p φ ∧
      (∀ x, φ (b x) = b (DeltaRing.frobenius p B x)) ∧
      (∀ i, φ (z (F.x (MvPolynomial.X i))) = z (F.x (MvPolynomial.X i)) ^ p + p * a i) ∧
      ∀ i, φ (v i) = v i ^ p + p * w i := by
  have := C.complete
  have hp : (p : E) ∈ K := Ideal.subset_span (Set.mem_insert _ _)
  have ht : b t ∈ K := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have : IsAdicComplete P(E) E := IsAdicComplete.of_fg_le (Submodule.fg_span_singleton _)
    ((Ideal.span_singleton_le_iff_mem K).mpr hp)
  obtain ⟨g, hg, hg'⟩ := etale_lift F P(E) ((modFrob p E).comp z)
    (fun i => z (F.x (MvPolynomial.X i)) ^ p + p * a i) (fun i => modFrob_eq _ _)
  let f := b.comp (DeltaRing.frobenius p B)
  have hf (x : B) : f x = b x ^ p + p * b (DeltaRing.delta p x) := by
    rw [RingHom.comp_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast]
  have hft : f t ∈ K := by
    rw [hf]
    exact (K).add_mem ((K).pow_mem_of_mem ht _ (Fact.out : p.Prime).pos) ((K).mul_mem_right _ hp)
  obtain ⟨φ, hb, hz, hv⟩ := C.lift K f hp hft g (fun i => v i ^ p + p * w i)
  refine ⟨φ, C.frob_of_poly hr φ (by rw [hb]; exact hft) ?_, hb,
    fun i => (hz _).trans (hg i), hv⟩
  apply C.poly_ext
  · intro x
    rw [RingHom.comp_apply, hb, hf, modFrob_eq]
  · intro x
    rw [RingHom.comp_apply, hz]
    exact hg' x
  · intro i
    rw [RingHom.comp_apply, hv, modFrob_eq]

private theorem exists_delta (C : CompletedChart p t b z v) (F : ZFrame r R)
    (hr : IsWeaklyRegular E [b t, (p : E)]) (hp : IsRegular (p : E)) (a : Fin r → E) (w : σ → E) :
    ∃ d : DeltaRing p E, (∀ x, d.delta (b x) = b (DeltaRing.delta p x)) ∧
      (∀ i, d.delta (z (F.x (MvPolynomial.X i))) = a i) ∧ ∀ i, d.delta (v i) = w i := by
  obtain ⟨φ, hφ, hb, hx, hv⟩ := C.frob F hr a w
  let d := DeltaRing.ofFrobeniusLift hp φ hφ
  have hd (x y : E) (h : φ x = x ^ p + p * y) : d.delta x = y := by
    apply hp.left
    exact (DeltaRing.natCast_mul_delta_ofFrobeniusLift hp φ hφ x).trans
      (by rw [h, add_sub_cancel_left])
  refine ⟨d, fun x => hd _ _ ?_, fun i => hd _ _ (hx i), fun i => hd _ _ (hv i)⟩
  rw [hb, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast]

end CompletedChart
end Frobenius

section Witt

variable {p : ℕ} [Fact p.Prime] {B R E T σ : Type} [CommRing B] [CommRing R] [CommRing E]
    [CommRing T] {t : B} {b : B →+* E} {z : R →+* E} {v : σ → E} {r : ℕ}

open TruncatedWittVector DeltaRing

/-- Over a ring with p in its Jacobson radical, an element of the Verschiebung
ideal is in the Jacobson radical of the length-two Witt ring. -/
private theorem witt_radical (hp : (p : T) ∈ Ring.jacobson T)
    (u : TruncatedWittVector p 2 T) (hu : u.coeff 0 = 0) :
    u ∈ Ring.jacobson (TruncatedWittVector p 2 T) := by
  refine Ring.mem_jacobson_iff.mpr fun y => (isUnit_iff_isUnit_ghostComponents _).mpr ⟨?_, ?_⟩
  · rw [add_coeff_zero, mul_coeff_zero, one_coeff_zero, hu, zero_mul, zero_add]
    exact isUnit_one
  · rw [map_add, map_mul, map_one, ghostComponent_one u, hu,
      zero_pow (Fact.out : p.Prime).ne_zero, zero_add]
    exact Ring.mem_jacobson_iff.mp ((Ring.jacobson T).mul_mem_right _ hp) _

/-- Two Witt lifts of a point on the chart coincide if they agree on coordinates. -/
private theorem witt_ext (F : ZFrame r R) (hp : (p : T) ∈ Ring.jacobson T)
    {f g : E →+* TruncatedWittVector p 2 T} (h₀ : ∀ x, (f x).coeff 0 = (g x).coeff 0)
    (hx : ∀ i, f (z (F.x (MvPolynomial.X i))) = g (z (F.x (MvPolynomial.X i)))) :
    ∀ x, f (z x) = g (z x) := by
  suffices f.comp z = g.comp z from RingHom.congr_fun this
  apply etale_ext F hx
  intro x
  apply witt_radical hp
  rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply, sub_eq_zero]
  exact h₀ _

variable [DeltaRing p E] [DeltaRing p T]

/-- Check the two Witt sections on the polynomial subring. On passing to the
completion, precision `n + 1` before applying δ suffices for precision `n`. -/
private theorem CompletedChart.isDeltaMap (C : CompletedChart p t b z v) (F : ZFrame r R)
    (J : Ideal T) [IsAdicComplete J T] (hp : (p : T) ∈ J)
    (g : E →+* T) (ht : g (b t) ∈ J)
    (hb : ∀ x, g (delta p (b x)) = delta p (g (b x)))
    (hx : ∀ i, g (delta p (z (F.x (MvPolynomial.X i)))) =
      delta p (g (z (F.x (MvPolynomial.X i)))))
    (hv : ∀ i, g (delta p (v i)) = delta p (g (v i))) :
    IsDeltaMap p g := by
  let f := (TruncatedWittVector.map 2 g).comp (wittSection p E)
  let l := (wittSection p T).comp g
  have hw (x : E) (h : g (delta p x) = delta p (g x)) : f x = l x := by
    ext i
    fin_cases i <;> simp [f, l, h]
  have he : f.comp C.poly = l.comp C.poly := by
    apply C.poly_ext (fun x => hw _ (hb x)) _ (fun i => hw _ (hv i))
    exact witt_ext F (IsAdicComplete.le_jacobson J hp)
      (fun x => by simp only [f, l, RingHom.comp_apply, map_coeff, wittSection_coeff_zero])
      (fun i => hw _ (hx i))
  have hd (y) : g (delta p (C.poly y)) = delta p (g (C.poly y)) := by
    simpa only [f, l, RingHom.comp_apply, map_coeff, wittSection_coeff_one] using
      congrArg (fun u : TruncatedWittVector p 2 T => u.coeff 1) (RingHom.congr_fun he y)
  refine ⟨fun x => (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n => ?_⟩
  obtain ⟨y, hy⟩ := C.dense x (n + 1)
  have hc := CompletedChart.map_joint hp ht
  have h₁ := Ideal.map_mem_pow_of_le_comap g hc
    (delta_sub_delta_mem_pow (Ideal.subset_span (Set.mem_insert (p : E) _)) hy)
  have h₂ := Ideal.map_mem_pow_of_le_comap g hc hy
  rw [map_sub] at h₂
  rw [map_sub, hd] at h₁
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  simpa only [sub_sub_sub_cancel_right] using
    (J ^ n).sub_mem h₁ (delta_sub_delta_mem_pow hp h₂)

end Witt

section Residue

variable {p : Nat.Primes} {B R T : Type} [CommRing B] {t : B} [CommRing R] [CommRing T]

private theorem base_ext [IsHausdorff (Ideal.span {(p.val : T)}) T]
    {f g : baseModRing p B t R →+* T}
    (hr : ∀ x, f (baseModRingOfR p B t R x) = g (baseModRingOfR p B t R x))
    (hb : ∀ x : B, f (baseModRingBaseMap p B t R (Ideal.Quotient.mk _ x)) =
      g (baseModRingBaseMap p B t R (Ideal.Quotient.mk _ x))) : f = g := by
  obtain ⟨i, hi, h₁, h₂⟩ := baseModRing_presentation p B t R
  have h : Presents (baseModIdeal p B t R) i := hi
  apply h.ext (Submodule.fg_span_singleton _) (J := Ideal.span {(p.val : T)})
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, baseModIdeal, Ideal.map_span,
      Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, baseModIdeal, Ideal.map_span,
      Set.image_singleton, map_natCast]
  apply Algebra.TensorProduct.ringHom_ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, h₁]
    exact RingHom.ext hr
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, h₂]
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hb x

private theorem base_lift (p : Nat.Primes) [IsAdicComplete (Ideal.span {(p.val : T)}) T]
    (f : R →+* T) (g : (B ⧸ Ideal.span {t}) →+* T) :
    ∃ l : baseModRing p B t R →+* T, (∀ x, l (baseModRingOfR p B t R x) = f x) ∧
      ∀ x, l (baseModRingBaseMap p B t R x) = g x := by
  obtain ⟨i, hi, h₁, h₂⟩ := baseModRing_presentation p B t R
  have h : Presents (baseModIdeal p B t R) i := hi
  obtain ⟨a, ha, ha'⟩ := tensor_lift f g
  obtain ⟨l, hl⟩ := h.lift (J := Ideal.span {(p.val : T)}) a (by
    rw [baseModIdeal, Ideal.map_span, Set.image_singleton, map_natCast])
  rw [← h₁, ← h₂]
  exact ⟨l, fun x => (hl _).trans (ha x), fun x => (hl _).trans (ha' x)⟩

end Residue

section Mark

open Masullo.ADIV.PrimeComparison (boundedPrism_complete boundedPrism_residue_complete)

variable {p : Nat.Primes} [Fact p.val.Prime] {B R : Type} [CommRing B] [DeltaRing p.val B]
    {t : B} [CommRing R] {Q : CommAlgCat.{0} B}

local notation "H(" A ")" => Ideal.map (algebraMap B A) (Ideal.span (singleton t))
local notation "Mark(" A ")" => RelativeMark (T := B) (H := Ideal.span (singleton t)) p
  (baseModRingAlg p B t R) A

private theorem mark_ideal (Z : Mark(Q)) :
    letI := Z.delta; Z.prism.ideal = Ideal.span {algebraMap B Q t} := by
  rw [Z.ideal_eq, Ideal.map_span, Set.image_singleton]

private theorem mark_complete (Z : Mark(Q)) :
    IsAdicComplete (Ideal.span {(p.val : Q), algebraMap B Q t}) Q := by
  let := Z.delta
  have h := boundedPrism_complete Z.prism Z.bounded ⟨algebraMap B Q t, mark_ideal Z⟩
  rwa [mark_ideal Z, ← Ideal.span_insert] at h

private theorem mark_residue (Z : Mark(Q)) :
    IsAdicComplete (Ideal.span {(p.val : Q ⧸ H(Q))}) (Q ⧸ H(Q)) := by
  let := Z.delta
  have h := boundedPrism_residue_complete Z.prism Z.bounded ⟨algebraMap B Q t, mark_ideal Z⟩
  rwa [Z.ideal_eq] at h

/-- The base orientation stays distinguished. Transversality of the chart
gives boundedness, so the map on the residue tensor product extends p-adically. -/
private theorem exists_mark (PB : Prism p.val B) (ht : PB.ideal = Ideal.span {t})
    (d : DeltaRing p.val Q)
    (hb : ∀ x, d.delta (algebraMap B Q x) = algebraMap B Q (DeltaRing.delta p.val x))
    (hr : IsWeaklyRegular Q [algebraMap B Q t, (p.val : Q)])
    (hc : IsAdicComplete (Ideal.span {(p.val : Q), algebraMap B Q t}) Q)
    (z : R →+* Q) :
    ∃ M : Mark(Q), M.delta = d ∧ ∀ x,
      M.mark (baseModRingOfR p B t R x) = Ideal.Quotient.mk H(Q) (z x) := by
  let := d
  let O : PB.Orientation := ⟨t, ht⟩
  have hδ : DeltaRing.IsDeltaMap p.val (algebraMap B Q) := ⟨fun x => (hb x).symm⟩
  have hd : DeltaRing.IsDistinguished p.val (algebraMap B Q t) := O.isDistinguished.map hδ
  have hreg := regular_pair_iff.mp hr
  rw [Ideal.span_insert] at hc
  let P := Prism.ofIsDistinguished (isLeftRegular_iff_isRegular.mp hreg.1) hd
    IsDerivedComplete.of_isAdicComplete
  have he : P.ideal = Ideal.span {algebraMap B Q t} := Prism.ofIsDistinguished_ideal _ _ _
  have hP : P.IsBounded := P.isBounded_of_isLeftRegular (by
    rw [he, ← map_natCast (Ideal.Quotient.mk (Ideal.span {algebraMap B Q t}))]
    exact hreg.2)
  have hI : P.ideal = H(Q) := by rw [he, Ideal.map_span, Set.image_singleton]
  have hq := boundedPrism_residue_complete P hP ⟨_, he⟩
  rw [hI] at hq
  let c := Ideal.quotientMap H(Q) (algebraMap B Q) (Ideal.le_comap_map (I := Ideal.span {t}))
  obtain ⟨l, hl, hl'⟩ := base_lift p ((Ideal.Quotient.mk H(Q)).comp z) c
  exact ⟨⟨d, P, hP, hI, hb, l, fun x => hl' (Ideal.Quotient.mk _ x)⟩, rfl, hl⟩

end Mark

section Degree

variable {p : Nat.Primes} [Fact p.val.Prime] {B R : Type} [CommRing B] [DeltaRing p.val B]
    {t : B} [CommRing R] {r n : ℕ}

local notation "EA" => prismNerveAlg p B t R r n
local notation "ER" => prismNerveRing p B t R r n
local notation "bE" => prismNerveBaseMap p B t R r n
local notation "zE" => prismNerveRingMap p B t R r n
local notation "H(" A ")" => Ideal.map (algebraMap B A) (Ideal.span (singleton t))
local notation "Mark(" A ")" => RelativeMark (T := B) (H := Ideal.span (singleton t)) p
  (baseModRingAlg p B t R) A
local notation "res" => baseModRingOfR p B t R
local notation "varX" => prismVarX p B t R n
local notation "varU" => prismVarU p B t R n
local notation "liftX" => prismLift p B t R n

private def chart (p : Nat.Primes) {B : Type} [CommRing B] (t : B) (R : Type) [CommRing R]
    (r n : ℕ) : CompletedChart p.val t (prismNerveBaseMap p B t R r n)
      (prismNerveRingMap p B t R r n)
      (fun i => prismNerveOfPoly p B t R r n (MvPolynomial.X i)) where
  poly := prismNerveOfPoly p B t R r n
  presentation := ⟨prismNerveCompletionEquiv p B t R r n,
    prismNerveCompletionEquiv_ofPoly p B t R r n⟩
  base x := RingHom.congr_fun (prismNerveBaseMap_def p B t R r n).symm x
  coeff x := RingHom.congr_fun (prismNerveRingMap_def p B t R r n).symm x
  var _ := rfl

private theorem make_mark [Algebra.Smooth ℤ R] (PB : Prism p.val B)
    (ht : PB.ideal = Ideal.span {t}) (hP : PB.IsTransversal) (F : ZFrame r R) (n : ℕ) :
    ∃ M : Mark(prismNerveAlg p B t R r n),
      (∀ x, M.mark (res x) =
        Ideal.Quotient.mk H(prismNerveAlg p B t R r n) (prismNerveRingMap p B t R r n x)) ∧
      (∀ i k, prismVarX p B t R n F i (k + 1) =
        M.delta.delta (prismVarX p B t R n F i k)) ∧
      (∀ i j l, prismVarU p B t R n i j (l + 1) =
        M.delta.delta (prismVarU p B t R n i j l)) := by
  let O : PB.Orientation := ⟨t, ht⟩
  have hr : IsWeaklyRegular B [t, (p.val : B)] := by
    refine regular_pair_iff.mpr ⟨O.isRegular.left, ?_⟩
    rw [map_natCast, ← ht]
    exact PB.isTransversal_iff.mp hP
  let C := chart p t R r n
  obtain ⟨h₁, h₂⟩ := C.regular hr
  let w : PrismNerveVar r n → prismNerveRing p B t R r n
    | .inl (i, k) => prismVarX p B t R n F i (k.val + 1)
    | .inr (i, j, l) => prismVarU p B t R n i j (l + 1)
  have hp := isLeftRegular_iff_isRegular.mp (regular_pair_iff.mp h₁).1
  obtain ⟨d, hb, hx, hw⟩ := C.exists_delta F h₂ hp (fun i => prismVarX p B t R n F i 1) w
  obtain ⟨M, hM, hm⟩ := exists_mark (Q := prismNerveAlg p B t R r n) PB ht d hb h₂
    C.complete (prismNerveRingMap p B t R r n)
  refine ⟨M, hm, fun i k => ?_, fun i j l => ?_⟩
  · rw [hM]
    cases k with
    | zero => exact (hx i).symm
    | succ k => exact (hw (.inl (i, ⟨k + 1, Nat.succ_pos _⟩))).symm
  · rw [hM]
    exact (hw (.inr (i, j, l))).symm

private theorem lift_succ (F : ZFrame r R) (i : Fin r) (j : Fin n) :
    liftX F i j.succ = zE (F.x (MvPolynomial.X i)) + bE t * varU i j 0 := rfl

private theorem lift_residue (F : ZFrame r R) (M : Mark(EA))
    (hm : ∀ x, M.mark (res x) = Ideal.Quotient.mk H(EA) (zE x)) (i : Fin r) (j : Fin (n + 1)) :
    Ideal.Quotient.mk H(EA) (liftX F i j) = M.mark (res (F.x (MvPolynomial.X i))) := by
  rw [hm]
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    have ht : bE t ∈ H(ER) := Ideal.mem_map_of_mem (algebraMap B ER)
      (Ideal.mem_span_singleton_self t)
    change Ideal.Quotient.mk H(ER) (liftX F i j.succ) =
      Ideal.Quotient.mk H(ER) (zE (F.x (MvPolynomial.X i)))
    rw [lift_succ, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_mul, add_zero]


variable {Q : CommAlgCat.{0} B}

private theorem var_cases (F : ZFrame r R) (P : ER → Prop)
    (hx : ∀ i k, P (varX F i (k + 1))) (hu : ∀ i j l, P (varU i j l))
    (i : PrismNerveVar r n) : P (prismNerveOfPoly p B t R r n (MvPolynomial.X i)) := by
  rcases i with ⟨i, ⟨_ | k, hk⟩⟩ | ⟨i, j, l⟩
  · exact (Nat.not_lt_zero _ hk).elim
  · exact hx i k
  · exact hu i j l

/-- The map extending choices of the first lift and its divided differences
takes each higher variable to the corresponding iterate of delta. -/
private theorem map_variables (F : ZFrame r R) (Z : Mark(Q))
    (a : Fin r → Q) (u : Fin r → Fin n → Q)
    (ha : ∀ i, Ideal.Quotient.mk H(Q) (a i) = Z.mark (res (F.x (MvPolynomial.X i)))) :
    ∃ g : ER →+* Q, (∀ x, g (bE x) = algebraMap B Q x) ∧
      (∀ x, Ideal.Quotient.mk H(Q) (g (zE x)) = Z.mark (res x)) ∧
      (∀ i k, g (varX F i k) = Z.delta.delta^[k] (a i)) ∧
      ∀ i j l, g (varU i j l) = Z.delta.delta^[l] (u i j) := by
  let J := Ideal.span {(p.val : Q), algebraMap B Q t}
  have : IsAdicComplete J Q := mark_complete Z
  have hp : (p.val : Q) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have ht : algebraMap B Q t ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have : IsAdicComplete H(Q) Q := by
    rw [Ideal.map_span, Set.image_singleton]
    exact IsAdicComplete.of_fg_le (I := J) (Submodule.fg_span_singleton _)
      ((Ideal.span_singleton_le_iff_mem J).mpr ht)
  obtain ⟨f, hx, hf⟩ := etale_lift F H(Q) (Z.mark.comp res) a ha
  let w : PrismNerveVar r n → Q
    | .inl (i, k) => Z.delta.delta^[k.val] (a i)
    | .inr (i, j, l) => Z.delta.delta^[l] (u i j)
  obtain ⟨g, hb, hz, hw⟩ := (chart p t R r n).lift J (algebraMap B Q) hp ht f w
  refine ⟨g, hb, fun x => ?_, fun i k => ?_, fun i j l => hw (.inr (i, j, l))⟩
  · exact (congrArg (Ideal.Quotient.mk H(Q)) (hz x)).trans (hf x)
  · cases k with
    | zero => exact (hz _).trans (hx i)
    | succ k => exact hw (.inl (i, ⟨k + 1, Nat.succ_pos _⟩))

private theorem map_delta (F : ZFrame r R) (M : Mark(EA))
    (hX : ∀ i k, varX F i (k + 1) = M.delta.delta (varX F i k))
    (hU : ∀ i j l, varU i j (l + 1) = M.delta.delta (varU i j l))
    (Z : Mark(Q)) (a : Fin r → Q) (u : Fin r → Fin n → Q) (g : ER →+* Q)
    (hb : ∀ x, g (bE x) = algebraMap B Q x)
    (hx : ∀ i k, g (varX F i k) = Z.delta.delta^[k] (a i))
    (hu : ∀ i j l, g (varU i j l) = Z.delta.delta^[l] (u i j)) :
    ∀ x, g (M.delta.delta x) = Z.delta.delta (g x) := by
  let J := Ideal.span {(p.val : Q), algebraMap B Q t}
  have : IsAdicComplete J Q := mark_complete Z
  let _ : DeltaRing p.val ER := M.delta
  let _ : DeltaRing p.val Q := Z.delta
  have hd (i k) : g (M.delta.delta (varX F i k)) = Z.delta.delta (g (varX F i k)) := by
    rw [← hX, hx, hx, Function.iterate_succ_apply']
  refine ((chart p t R r n).isDeltaMap F J (Ideal.subset_span (Set.mem_insert _ _)) g
    (by rw [hb]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ?_
    (fun i => hd i 0) ?_).map_delta
  · intro x
    have e : M.delta.delta (bE x) = bE (DeltaRing.delta p.val x) := M.delta_base x
    change g (M.delta.delta (bE x)) = Z.delta.delta (g (bE x))
    rw [e, hb, hb, Z.delta_base]
  · refine var_cases F (fun x => g (M.delta.delta x) = Z.delta.delta (g x))
      (fun i k => hd i (k + 1)) ?_
    intro i j l
    rw [← hU, hu, hu, Function.iterate_succ_apply']

private theorem map_mark (M : Mark(EA))
    (hm : ∀ x, M.mark (res x) = Ideal.Quotient.mk H(EA) (zE x))
    (Z : Mark(Q)) (g : ER →+* Q) (hb : ∀ x, g (bE x) = algebraMap B Q x)
    (hz : ∀ x, Ideal.Quotient.mk H(Q) (g (zE x)) = Z.mark (res x)) :
    ∀ (x : baseModRing p B t R) (y : ER), M.mark x = Ideal.Quotient.mk H(EA) y →
      Z.mark x = Ideal.Quotient.mk H(Q) (g y) := by
  have := mark_residue Z
  have hg : H(ER) ≤ (H(Q)).comap g := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
      show g.comp (algebraMap B ER) = algebraMap B Q from RingHom.ext hb]
  let q := Ideal.quotientMap H(Q) g hg
  have h : q.comp M.mark = Z.mark := by
    apply base_ext
    · intro x
      exact (congrArg q (hm x)).trans (hz x)
    · intro x
      exact (congrArg q (M.over_base x)).trans
        ((congrArg (Ideal.Quotient.mk H(Q)) (hb x)).trans (Z.over_base x).symm)
  intro x y hxy
  exact (RingHom.congr_fun h x).symm.trans (congrArg q hxy)

private theorem eq_coordinates (F : ZFrame r R) (Z : Mark(Q)) (f g : ER →+* Q)
    (h₁ : ∀ x, Ideal.Quotient.mk H(Q) (f (zE x)) = Z.mark (res x))
    (h₂ : ∀ x, Ideal.Quotient.mk H(Q) (g (zE x)) = Z.mark (res x))
    (hx : ∀ i, f (varX F i 0) = g (varX F i 0)) :
    ∀ x, f (zE x) = g (zE x) := by
  let _ := Z.delta
  suffices f.comp zE = g.comp zE from RingHom.congr_fun this
  apply etale_ext F hx
  intro x
  apply Z.prism.ideal_le_jacobson
  rw [Z.ideal_eq]
  exact Ideal.Quotient.eq.mp ((h₁ x).trans (h₂ x).symm)

/-- The regularity of t forces the images of the divided differences. The
δ-relations then determine all remaining polynomial variables. -/
private theorem hom_ext (F : ZFrame r R) (M : Mark(EA))
    (hX : ∀ i k, varX F i (k + 1) = M.delta.delta (varX F i k))
    (hU : ∀ i j l, varU i j (l + 1) = M.delta.delta (varU i j l))
    (Z : Mark(Q)) (f g : ER →+* Q)
    (hf : ∀ x, f (bE x) = algebraMap B Q x) (hg : ∀ x, g (bE x) = algebraMap B Q x)
    (h₁ : ∀ x, Ideal.Quotient.mk H(Q) (f (zE x)) = Z.mark (res x))
    (h₂ : ∀ x, Ideal.Quotient.mk H(Q) (g (zE x)) = Z.mark (res x))
    (hδf : ∀ x, f (M.delta.delta x) = Z.delta.delta (f x))
    (hδg : ∀ x, g (M.delta.delta x) = Z.delta.delta (g x))
    (hv : ∀ i j, f (liftX F i j) = g (liftX F i j)) : f = g := by
  let J := Ideal.span {(p.val : Q), algebraMap B Q t}
  have : IsAdicComplete J Q := mark_complete Z
  have step (x : ER) (h : f x = g x) : f (M.delta.delta x) = g (M.delta.delta x) :=
    (hδf x).trans ((congrArg Z.delta.delta h).trans (hδg x).symm)
  have hx (i k) : f (varX F i k) = g (varX F i k) := by
    induction k with
    | zero => exact hv i 0
    | succ k ih => rw [hX]; exact step _ ih
  refine (chart p t R r n).ext (J := J) (Ideal.subset_span (Set.mem_insert _ _))
    (by rw [hf]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    (fun x => (hf x).trans (hg x).symm) (eq_coordinates F Z f g h₁ h₂ (fun i => hx i 0)) ?_
  refine var_cases F (fun x => f x = g x) (fun i k => hx i (k + 1)) ?_
  intro i j l
  induction l with
  | zero =>
    let _ := Z.delta
    let O : Z.prism.Orientation := ⟨algebraMap B Q t, mark_ideal Z⟩
    have hh := hv i j.succ
    rw [lift_succ, map_add, map_add, map_mul, map_mul, hf, hg,
      show f (zE (F.x (MvPolynomial.X i))) = g (zE (F.x (MvPolynomial.X i))) from hx i 0] at hh
    exact O.isRegular.left (add_left_cancel hh)
  | succ l ih => rw [hU]; exact step _ ih

/-- A tuple is determined by its first lift and the differences divided by t.
The universal property applies to any mark with the prescribed values on R and
delta on the variables, also in degree zero. -/
private theorem universal (F : ZFrame r R) (M : Mark(EA))
    (hm : ∀ x, M.mark (res x) = Ideal.Quotient.mk H(EA) (zE x))
    (hX : ∀ i k, varX F i (k + 1) = M.delta.delta (varX F i k))
    (hU : ∀ i j l, varU i j (l + 1) = M.delta.delta (varU i j l))
    (Q : CommAlgCat.{0} B) (Z : Mark(Q)) (v : Fin r → Fin (n + 1) → Q)
    (hv : ∀ i j, Ideal.Quotient.mk H(Q) (v i j) = Z.mark (res (F.x (MvPolynomial.X i)))) :
    ∃! g : EA ⟶ Q, (∀ x, g.hom (M.delta.delta x) = Z.delta.delta (g.hom x)) ∧
      (∀ i j, g.hom (liftX F i j) = v i j) ∧
      (∀ (x : baseModRing p B t R) (y : EA), M.mark x = Ideal.Quotient.mk H(EA) y →
        Z.mark x = Ideal.Quotient.mk H(Q) (g.hom y)) := by
  have hd (i : Fin r) (j : Fin n) : algebraMap B Q t ∣ v i j.succ - v i 0 := by
    have hh := Ideal.Quotient.eq.mp ((hv i j.succ).trans (hv i 0).symm)
    rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hh
  choose u hu using hd
  obtain ⟨g, hb, hz, hx, hu'⟩ := map_variables F Z (fun i => v i 0) u (fun i => hv i 0)
  have hδ := map_delta F M hX hU Z (fun i => v i 0) u g hb hx hu'
  have hl (i j) : g (liftX F i j) = v i j := by
    cases j using Fin.cases with
    | zero => exact hx i 0
    | succ j =>
      have h₀ : g (zE (F.x (MvPolynomial.X i))) = v i 0 := hx i 0
      have h₁ : g (varU i j 0) = u i j := hu' i j 0
      rw [lift_succ, map_add, map_mul, h₀, hb, h₁, ← hu, add_comm, sub_add_cancel]
  let G : ER →ₐ[B] Q := { g with commutes' := hb }
  refine ⟨CommAlgCat.ofHom G, ⟨hδ, hl, map_mark M hm Z g hb hz⟩, ?_⟩
  rintro f ⟨hf, hf', hf''⟩
  have e := hom_ext F M hX hU Z f.hom.toRingHom g f.hom.commutes hb
    (fun x => (hf'' _ _ (hm x)).symm) hz hf hδ (fun i j => (hf' i j).trans (hl i j).symm)
  exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun e))

end Degree

end Nerve

/-- Auxiliary generalization of Lemma 7.6.6, p. 102, to an arbitrary transversal oriented base
prism `(B, (t))`: for a smooth `ℤ`-algebra `R` with étale coordinates `F : ZFrame r R`, the prism
nerve `E_B^•` exists, is unique up to cosimplicial isomorphism, and `E_B^0` (equipped with the
canonical mark induced by `R`) covers the terminal sheaf in the relative prismatic site. -/
theorem prism_lifts_aux (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B]
    (PB : TauCeti.Prism p.val B) (t : B) (_ht : PB.ideal = Ideal.span {t})
    (_hPB : PB.IsTransversal)
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R) :
    (∃ E : CosimplicialObject (CommAlgCat.{0} B), IsPrismNerve p t F E) ∧
    (∀ E₁ E₂, IsPrismNerve p t F E₁ → IsPrismNerve p t F E₂ → Nonempty (E₁ ≅ E₂)) ∧
    (∀ (M0 : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
        (prismNerveAlg p B t R r 0)),
      (∀ i k, prismVarX p B t R 0 F i (k + 1) = M0.delta.delta (prismVarX p B t R 0 F i k)) →
      (∀ z : R, M0.mark (baseModRingOfR p B t R z) =
          Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0)))
            (prismNerveRingMap p B t R r 0 z)) →
      (∀ i, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0)))
          (prismLift p B t R 0 F i 0) =
        M0.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∀ (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q),
        ∃ g : prismNerveAlg p B t R r 0 ⟶ Q,
          (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
          (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r 0),
            M0.mark x =
                Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0))) y →
              Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y))) := by
  choose M hm hX hU using Nerve.make_mark PB _ht _hPB F
  refine ⟨sec7h2b_exists_prismNerve_of_degreewise p t F M hm hX hU
    (fun n => Nerve.lift_residue F (M n) (hm n)) ?_
    (fun n => Nerve.universal F (M n) (hm n) (hX n) (hU n)),
    sec7h2b_isPrismNerve_unique p t F, ?_⟩
  · intro n a b
    exact (Nerve.chart p t R r n).flat a b
  · intro M0 hx hm0 _ Q Z
    exact sec7h2b_covers_of_eq_mark0 p t F M0 M0
      (Nerve.universal F M0 hm0 hx (fun _ j => Fin.elim0 j))
      (fun _ => rfl) (fun _ => rfl) Q Z

/-- Paper: Complete Lemma A.7.6.7, p. 593, `lem:i7-prism-lifts`, first Definition 7.6.4 base `(D_p, (d))`.
For a smooth `ℤ`-algebra `R` with étale coordinates `F : ZFrame r R`, the prism nerve `E_{D_p}^•`
exists, is unique up to cosimplicial isomorphism, and `E_{D_p}^0` (with the point induced by `R`)
covers the terminal sheaf in the relative prismatic site over `(D_p, (d))`. -/
theorem prism_lifts_Dp (p : Nat.Primes) [Fact p.val.Prime]
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R) :
    letI := deltaRingDp p
    let d := qDeRhamGen p
    (∃ E : CosimplicialObject (CommAlgCat.{0} Dp[p]), IsPrismNerve p d F E) ∧
    (∀ E₁ E₂, IsPrismNerve p d F E₁ → IsPrismNerve p d F E₂ → Nonempty (E₁ ≅ E₂)) ∧
    (∀ (M0 : RelativeMark (T := Dp[p]) (H := Ideal.span {d}) p (baseModRingAlg p Dp[p] d R)
        (prismNerveAlg p Dp[p] d R r 0)),
      (∀ i k, prismVarX p Dp[p] d R 0 F i (k + 1) =
        M0.delta.delta (prismVarX p Dp[p] d R 0 F i k)) →
      (∀ z : R, M0.mark (baseModRingOfR p Dp[p] d R z) =
          Ideal.Quotient.mk ((Ideal.span {d}).map (algebraMap Dp[p] (prismNerveAlg p Dp[p] d R r 0)))
            (prismNerveRingMap p Dp[p] d R r 0 z)) →
      (∀ i, Ideal.Quotient.mk ((Ideal.span {d}).map (algebraMap Dp[p] (prismNerveAlg p Dp[p] d R r 0)))
          (prismLift p Dp[p] d R 0 F i 0) =
        M0.mark (baseModRingOfR p Dp[p] d R (F.x (MvPolynomial.X i)))) →
      ∀ (Q : CommAlgCat.{0} Dp[p])
        (Z : RelativeMark (T := Dp[p]) (H := Ideal.span {d}) p (baseModRingAlg p Dp[p] d R) Q),
        ∃ g : prismNerveAlg p Dp[p] d R r 0 ⟶ Q,
          (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
          (∀ (x : baseModRing p Dp[p] d R) (y : prismNerveAlg p Dp[p] d R r 0),
            M0.mark x =
                Ideal.Quotient.mk ((Ideal.span {d}).map
                  (algebraMap Dp[p] (prismNerveAlg p Dp[p] d R r 0))) y →
              Z.mark x = Ideal.Quotient.mk ((Ideal.span {d}).map (algebraMap Dp[p] Q)) (g.hom y))) := by
  let _ : TauCeti.DeltaRing p.val Dp[p] := deltaRingDp p
  have ht : (qDeRhamPrism p).ideal = Ideal.span {qDeRhamGen p} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have hT : (qDeRhamPrism p).IsTransversal := by
    rw [TauCeti.Prism.isTransversal_iff, ht]
    exact (qDeRhamPrism_spec p).2.2.2
  exact prism_lifts_aux p (qDeRhamPrism p) (qDeRhamGen p) ht hT _hR F

/-- Paper: Complete Lemma A.7.6.7, p. 593, `lem:i7-prism-lifts`, second Definition 7.6.4 base `(A_inf, (ξ̃))`.
For a smooth `ℤ`-algebra `R` with étale coordinates `F : ZFrame r R`, the prism nerve
`E_{A_inf}^•` exists, is unique up to cosimplicial isomorphism, and `E_{A_inf}^0` (with the point
induced by `R`) covers the terminal sheaf in the relative prismatic site over `(A_inf, (ξ̃))`. -/
theorem prism_lifts_Ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R) :
    letI := deltaRingAinf p C
    let t := periodXiTilde p C ε hε
    let A := Ainf(p.val, C)
    (∃ E : CosimplicialObject (CommAlgCat.{0} A), IsPrismNerve p t F E) ∧
    (∀ E₁ E₂, IsPrismNerve p t F E₁ → IsPrismNerve p t F E₂ → Nonempty (E₁ ≅ E₂)) ∧
    (∀ (M0 : RelativeMark (T := A) (H := Ideal.span {t}) p (baseModRingAlg p A t R)
        (prismNerveAlg p A t R r 0)),
      (∀ i k, prismVarX p A t R 0 F i (k + 1) = M0.delta.delta (prismVarX p A t R 0 F i k)) →
      (∀ z : R, M0.mark (baseModRingOfR p A t R z) =
          Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A (prismNerveAlg p A t R r 0)))
            (prismNerveRingMap p A t R r 0 z)) →
      (∀ i, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A (prismNerveAlg p A t R r 0)))
          (prismLift p A t R 0 F i 0) =
        M0.mark (baseModRingOfR p A t R (F.x (MvPolynomial.X i)))) →
      ∀ (Q : CommAlgCat.{0} A)
        (Z : RelativeMark (T := A) (H := Ideal.span {t}) p (baseModRingAlg p A t R) Q),
        ∃ g : prismNerveAlg p A t R r 0 ⟶ Q,
          (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
          (∀ (x : baseModRing p A t R) (y : prismNerveAlg p A t R r 0),
            M0.mark x =
                Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A (prismNerveAlg p A t R r 0))) y →
              Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A Q)) (g.hom y))) := by
  let _ : TauCeti.DeltaRing p.val (Ainf(p.val, C)) := deltaRingAinf p C
  have ht : (periodPrismXiTilde p C ε hε).ideal = Ideal.span {periodXiTilde p C ε hε} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have hT : (periodPrismXiTilde p C ε hε).IsTransversal := by
    rw [TauCeti.Prism.isTransversal_iff, ht]
    exact (periodPrisms_spec p C ε hε).2.2.2.2
  exact prism_lifts_aux p (periodPrismXiTilde p C ε hε) (periodXiTilde p C ε hε) ht hT _hR F

end PrismLifts

end Masullo.ADI.Scholze
