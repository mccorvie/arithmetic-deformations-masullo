module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeNerve
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeDerived
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.IntegralSymbols_Imports

/-! Complete Theorem I.3.1.4.1, pp. 79–80. Coordinates of the original common
nerve, and the criterion on representatives for a comparison with differential forms. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" n "]" => algebraMap S Habiro (cycl n)
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "B[" A "]" => common habiroData A
local notation "J[" A "," m "]" => HomologicalComplex.extendXIso (totalComplex habiroData A)
  upN (i := m) (i' := (Int.ofNat m)) rfl
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

section Coordinates

open ToricPresentation
variable {A B : SmoothZ} {m k : ℕ}

local notation "P[" e "]" => MvPolynomial (Fin e) S

private def ofPolynomial {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (x : P[e]) : U.habiroEnvelope :=
  U.toHabiroEnvelope (algebraMap P[e] _ x)

private theorem map_ofPolynomial {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : MvPolynomial (Fin e) S) :
    ToricPresentation.habiroEnvelopeMap g (ofPolynomial U x) = ofPolynomial V (g.toRingHom x) := by
  unfold ofPolynomial
  rw [ToricPresentation.habiroEnvelopeMap_apply]
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply congrArg V.toHabiroEnvelope
  rw [← (U.toAmbient.includeFraction U.J p).commutes x,
    ToricPresentation.fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  exact congrArg (V.toAmbient.includeFraction V.J p) (Subtype.ext
    (IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
      (g.maps_denoms p) x))

private def variableAt (A : SmoothZ) (V : generatingSets A.obj) {m : ℕ}
    (b : Fin (m+1)) (j : Fin V.val.card) : ((stage A V).blocks m).habiroEnvelope :=
  ofPolynomial ((stage A V).blocks m) (MvPolynomial.X (finProdFinEquiv (b, j)))

private def image (A : SmoothZ) (V : generatingSets A.obj) {m : ℕ}
    (b : Fin (m+1)) (j : Fin V.val.card) : (B[A]).obj ⦋m⦌ :=
  ((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom (variableAt A V b j)

private theorem map_image (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (b : Fin (m+1)) (i : Fin V.val.card) :
    ((commonMap habiroData f).app ⦋m⦌).hom (image A V b i) =
      image B W b (labelMap f V W hw i) := by
  obtain ⟨g, hg, hrename, hφ⟩ := substitution_app habiroData (stage A V) (stage B W)
    (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom)
    (labelMap f V W hw) (stage_eval_labelMap f V W hw) ⦋m⦌
  have h := NatTrans.congr_app (Hab.ι_commonMap habiroData f V W hw) ⦋m⦌
  refine (ConcreteCategory.congr_hom h (variableAt A V b i)).trans ?_
  apply congrArg ((colimit.ι (stages habiroData B) W).app ⦋m⦌).hom
  refine (ConcreteCategory.congr_hom hφ (variableAt A V b i)).trans ?_
  refine (map_ofPolynomial g (MvPolynomial.X (finProdFinEquiv (b, i)))).trans ?_
  rw [hrename]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    Equiv.symm_apply_apply]
  rfl

private theorem exists_label (A : SmoothZ) (a : A.obj) :
    ∃ (V : generatingSets A.obj) (j : Fin V.val.card), (V.val.equivFin.symm j).val = a := by
  classical
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  let W : generatingSets A.obj := ⟨insert a V.val,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono (Finset.subset_insert _ _)))⟩
  exact ⟨W, W.val.equivFin ⟨a, Finset.mem_insert_self ..⟩,
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩

/-- The coordinate for a label at a vertex, viewed in the common nerve. -/
def coord (A : SmoothZ) {m : ℕ} (b : Fin (m+1)) (a : A.obj) : (B[A]).obj ⦋m⦌ :=
  image A (exists_label A a).choose b (exists_label A a).choose_spec.choose

private theorem coord_eq (V : generatingSets A.obj) (b : Fin (m+1)) (i : Fin V.val.card)
    (x : A.obj) (hx : (V.val.equivFin.symm i).val = x) : coord A b x = image A V b i := by
  let := generatingSets_filtered A
  let W := (exists_label A x).choose
  let j := (exists_label A x).choose_spec.choose
  have hj : (W.val.equivFin.symm j).val = x := (exists_label A x).choose_spec.choose_spec
  let T := IsFiltered.max V W
  have hv : ∀ a ∈ V.val, a ∈ T.val := fun _ ha => leOfHom (IsFiltered.leftToMax V W) ha
  have hw : ∀ a ∈ W.val, a ∈ T.val := fun _ ha => leOfHom (IsFiltered.rightToMax V W) ha
  have h : labelMap (𝟙 A) V T hv i = labelMap (𝟙 A) W T hw j :=
    congrArg T.val.equivFin (Subtype.ext (hx.trans hj.symm))
  have he : commonMap habiroData (𝟙 A) = 𝟙 (B[A]) := (commonFunctor habiroData).map_id A
  change image A W b j = _
  have h1 := map_image (𝟙 A) V T hv b i
  have h2 := map_image (𝟙 A) W T hw b j
  rw [he, h] at h1
  rw [he] at h2
  exact h2.trans h1.symm

/-- Ring maps relabel coordinates in the common nerve. -/
theorem coord_natural (f : A ⟶ B) (b : Fin (m+1)) (x : A.obj) :
    ((commonMap habiroData f).app ⦋m⦌).hom (coord A b x) = coord B b (f.hom.hom x) := by
  obtain ⟨V, i, hi⟩ := exists_label A x
  obtain ⟨W, hw⟩ := exists_targetStage f V
  rw [coord_eq V b i x hi, map_image f V W hw]
  exact (coord_eq W b (labelMap f V W hw i) _
    ((congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)).trans
      (congrArg f.hom.hom hi))).symm

/-- A simplex map moves the vertex carrying a coordinate. -/
theorem coord_map (g : ⦋m⦌ ⟶ ⦋k⦌) (b : Fin (m+1)) (x : A.obj) :
    ((B[A]).map g).hom (coord A b x) = coord A (m := k) (g.toOrderHom b) x := by
  obtain ⟨V, i, hi⟩ := exists_label A x
  rw [coord_eq V b i x hi, coord_eq V _ i x hi]
  let φ := colimit.ι (stages habiroData A) V
  refine (ConcreteCategory.congr_hom (φ.naturality g).symm (variableAt A V b i)).trans ?_
  apply congrArg (φ.app ⦋k⦌).hom
  refine (map_ofPolynomial (blockPresentationMap (stage A V) g.toOrderHom)
    (MvPolynomial.X (finProdFinEquiv (b, i)))).trans ?_
  rw [blockPresentationMap_toRingHom]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    blockIndex, Equiv.symm_apply_apply]
  rfl

end Coordinates

section Fractions

variable {A : SmoothZ} {m : ℕ} (p : Nat.Primes)
local notation "P[" e "]" => MvPolynomial (Fin e) S

private theorem fraction {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (x : P[e]) (hx : x ∈ U.J) :
    ∃ y : U.toAmbient.Bf U.J, U.scalar (cycl p.val) * y =
      algebraMap P[e] _ (U.toAmbient.lambda.adams p.val x) := by
  have ht : cycl p.val = qInt p.val := by
    have : Fact p.val.Prime := ⟨p.property⟩
    rw [cycl, Polynomial.cyclotomic_prime, qInt_eq_sum]
  let L := U.toAmbient
  let d : L.denoms p := ⟨algebraMap S P[e] (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  let ι := L.includeFraction U.J p
  let y := L.fractionGenerator U.J p x hx 0
  have hy : algebraMap P[e] (L.Ef U.J p) d.val * y =
      algebraMap P[e] _ (L.lambda.adams p.val x) := by
    apply Subtype.ext
    exact (congrArg (algebraMap P[e] (Localization (L.denoms p)) d.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
        (IsLocalization.mk'_spec' _ _ d)
  refine ⟨ι y, ?_⟩
  rw [ht]
  exact (congrArg (· * ι y) (ι.commutes d.val).symm).trans
    ((map_mul ι _ _).symm.trans ((congrArg ι hy).trans (ι.commutes _)))

private theorem diff_fraction (V : generatingSets A.obj) (b c : Fin (m+1)) (i : Fin V.val.card) :
    let U := (stage A V).blocks m
    ∃ y : U.toAmbient.Bf U.J, U.scalar (cycl p.val) * y =
      algebraMap P[(m+1)*V.val.card] _ (MvPolynomial.X (finProdFinEquiv (c, i)) ^ p.val -
        MvPolynomial.X (finProdFinEquiv (b, i)) ^ p.val) := by
  intro U
  have h : MvPolynomial.X (finProdFinEquiv (c, i)) -
      MvPolynomial.X (finProdFinEquiv (b, i)) ∈ U.J := by
    apply RingHom.mem_ker.mpr
    change U.ε _ = 0
    rw [show U.ε = _ from (stage A V).blocks_eval m, map_sub, ToricPresentation.blockEval,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, sub_self]
  obtain ⟨y, hy⟩ := fraction p U _ h
  rw [map_sub, U.toric p, U.toric p] at hy
  exact ⟨y, hy⟩

private theorem choose_labels (A : SmoothZ) (x y : A.obj) :
    ∃ (V : generatingSets A.obj) (i j k : Fin V.val.card),
      (V.val.equivFin.symm i).val = x ∧ (V.val.equivFin.symm j).val = y ∧
      (V.val.equivFin.symm k).val = x*y := by
  classical
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  let W : generatingSets A.obj := ⟨V.val ∪ {x, y, x*y},
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_left))⟩
  have H (a : A.obj) (ha : a ∈ W.val) : ∃ i, (W.val.equivFin.symm i).val = a :=
    ⟨W.val.equivFin ⟨a, ha⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩
  obtain ⟨i, hi⟩ := H x (by simp [W])
  obtain ⟨j, hj⟩ := H y (by simp [W])
  obtain ⟨k, hk⟩ := H (x*y) (by simp [W])
  exact ⟨W, i, j, k, hi, hj, hk⟩

/-- Powered coordinates give a multiplicative map modulo the prime divisor. -/
theorem coord_mul (A : SmoothZ) (b c : Fin (m+1)) (x y : A.obj) :
    ∃ z : (B[A]).obj ⦋m⦌, t[p.val] • z =
      coord A b x ^ p.val * coord A c y ^ p.val - coord A b (x*y) ^ p.val := by
  obtain ⟨V, i, j, k, hi, hj, hk⟩ := choose_labels A x y
  let U := (stage A V).blocks m
  let X (b : Fin (m+1)) (i : Fin V.val.card) : P[(m+1)*V.val.card] :=
    MvPolynomial.X (finProdFinEquiv (b,i))
  have h : X b i * X c j - X b k ∈ U.J := by
    apply RingHom.mem_ker.mpr
    change U.ε _ = 0
    rw [show U.ε = _ from (stage A V).blocks_eval m, map_sub, map_mul,
      ToricPresentation.blockEval]
    simp only [X, MvPolynomial.aeval_X, Equiv.symm_apply_apply, stage_eval,
      hi, hj, hk, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sub_self]
  obtain ⟨z, hz⟩ := fraction p U _ h
  have hψ : U.toAmbient.lambda.adams p.val (X b i * X c j) =
      X b i ^ p.val * X c j ^ p.val := by
    rw [← U.toAmbient.special.coe_adamsRingHom p.property.ne_zero, map_mul,
      U.toAmbient.special.coe_adamsRingHom]
    exact congrArg₂ (· * ·) (U.toric p _) (U.toric p _)
  rw [map_sub, hψ, show U.toAmbient.lambda.adams p.val (X b k) = X b k ^ p.val
    from U.toric p _] at hz
  let ι := ((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom
  let q : U.toAmbient.Bf U.J →+* (B[A]).obj ⦋m⦌ := ι.toRingHom.comp U.toHabiroEnvelope
  refine ⟨q z, ?_⟩
  rw [coord_eq V b i _ hi, coord_eq V c j _ hj, coord_eq V b k _ hk]
  have ht : q (U.scalar (cycl p.val)) =
      algebraMap Habiro ((B[A]).obj ⦋m⦌) t[p.val] :=
    (congrArg ι (U.toHabiroEnvelope_algebraMap _)).trans (ι.commutes _)
  rw [Algebra.smul_def, ← ht, ← map_mul, hz]
  simp only [map_sub, map_mul, map_pow]
  rfl

/-- At arbitrary vertices the difference of two powered copies of a label is
divisible by the prime cyclotomic polynomial. -/
theorem coord_difference (A : SmoothZ) (b c : Fin (m+1)) (x : A.obj) :
    ∃ z : (B[A]).obj ⦋m⦌, t[p.val] • z =
      coord A c x ^ p.val - coord A b x ^ p.val := by
  obtain ⟨V, i, hi⟩ := exists_label A x
  obtain ⟨z, hz⟩ := diff_fraction p V b c i
  let U := (stage A V).blocks m
  let ι := ((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom
  let q : U.toAmbient.Bf U.J →+* (B[A]).obj ⦋m⦌ := ι.toRingHom.comp U.toHabiroEnvelope
  refine ⟨q z, ?_⟩
  rw [coord_eq V b i _ hi, coord_eq V c i _ hi]
  have ht : q (U.scalar (cycl p.val)) =
      algebraMap Habiro ((B[A]).obj ⦋m⦌) t[p.val] :=
    (congrArg ι (U.toHabiroEnvelope_algebraMap _)).trans (ι.commutes _)
  rw [Algebra.smul_def, ← ht, ← map_mul, hz]
  simp only [map_sub, map_pow]
  rfl

end Fractions

section Representatives

variable {A : SmoothZ} {m : ℕ} (p : Nat.Primes)

/-- Clear one copy of the prime divisor for each edge of the symbol. -/
@[expose] def numerator (A : SmoothZ) (m : ℕ) (a : A.obj) (x : Fin m → A.obj) :
    (B[A]).obj ⦋m⦌ :=
  coord A (m := m) 0 a ^ p.val *
    ∏ i, (coord A (m := m) i.succ (x i) ^ p.val - coord A (m := m) i.castSucc (x i) ^ p.val)

private theorem clear (R : Type) [CommRing R] [Algebra Habiro R] (t : Habiro)
    (a : R) (x : Fin m → R) :
    (t ^ m) • (a * ∏ i, x i) = a * ∏ i, (algebraMap Habiro R t * x i) := by
  rw [Algebra.smul_def, map_pow, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_left_comm]

/-- The cleared symbol is represented by a product of actual fractions in the
original algebra, prior to completion. -/
theorem numerator_fraction (V : generatingSets A.obj) (m : ℕ)
    (j : Fin (m+1) → Fin V.val.card) :
    let U := (stage A V).blocks m
    let P := MvPolynomial (Fin ((m+1) * V.val.card)) S
    let a := fun i => (V.val.equivFin.symm (j i)).val
    let c := U.toHabiroEnvelope (algebraMap P _
      (MvPolynomial.X (finProdFinEquiv ((0 : Fin (m+1)), j 0)) ^ p.val))
    let ι : U.habiroEnvelope →+* (B[A]).obj ⦋m⦌ :=
      ((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom.toRingHom
    ∃ u : Fin m → U.toAmbient.Bf U.J,
      (∀ i, U.scalar (cycl p.val) * u i =
        algebraMap P _ (MvPolynomial.X (finProdFinEquiv (i.succ, j i.succ)) ^ p.val -
          MvPolynomial.X (finProdFinEquiv (i.castSucc, j i.succ)) ^ p.val)) ∧
      (t[p.val] ^ m) • ι (c * ∏ i, U.toHabiroEnvelope (u i)) =
        numerator p A m (a 0) (fun i => a i.succ) := by
  intro U P a c ι
  choose u hu using fun i : Fin m => diff_fraction p V i.castSucc i.succ (j i.succ)
  refine ⟨u, hu, ?_⟩
  let q : U.toAmbient.Bf U.J →+* (B[A]).obj ⦋m⦌ := ι.comp U.toHabiroEnvelope
  have ht : q (U.scalar (cycl p.val)) = algebraMap Habiro ((B[A]).obj ⦋m⦌) t[p.val] :=
    (congrArg ι (U.toHabiroEnvelope_algebraMap _)).trans (((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom.commutes _)
  have hcoord (b : Fin (m+1)) (i : Fin (m+1)) :
      coord A b (a i) = q (algebraMap P _ (MvPolynomial.X (finProdFinEquiv (b, j i)))) :=
    coord_eq V b (j i) (a i) rfl
  have hc : ι c = coord A (m := m) 0 (a 0) ^ p.val := by
    rw [hcoord]
    dsimp only [c]
    rw [map_pow, map_pow, map_pow]
    rfl
  rw [map_mul, map_prod, hc]
  change (t[p.val] ^ m) • (_ * ∏ i, q (u i)) = _
  rw [clear, numerator]
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ht, ← map_mul, hu]
  simp only [map_sub, map_pow, hcoord]
  rfl

end Representatives

/-- Elementary form with entries from the integral algebra. -/
@[expose] def form (O : Type) [CommRing O] (A : SmoothZ) (m : ℕ) (a : A.obj)
    (x : Fin m → A.obj) : (deRhamComplexOver O A).X m :=
  ((1 : O) ⊗ₜ[ℤ] a) • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) m
    (fun i => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) ((1 : O) ⊗ₜ[ℤ] x i))

local notation "W[" p "," A "]" => bockstein t[Subtype.val p] E[A]
  (habiro_nerve_regular A (Nat.Prime.one_lt (Subtype.property p))
    (isCyclOrQInt_cycl (Subtype.val p)))
local notation "F[" O "," A "," m "]" => HomologicalComplex.extendXIso (deRhamComplexOver O A)
  upN (i := m) (i' := (Int.ofNat m)) rfl

/-- The comparison sends each elementary form to the indicated ordered product
of divided differences. Clearing the scalar determines the lift uniquely. -/
@[expose] def Represents (p : Nat.Primes) {O : Type} [CommRing O] (f : Habiro →+* O)
    (A : SmoothZ) (θ : (deRhamComplexOver O A).extend upN ≅ G[f].obj (W[p,A])) : Prop :=
  ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj),
    ∃ y : decalageCycles t[p.val] E[A] m,
      (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x ∧
      θ.hom.f m ((F[O,A,m]).inv (form O A m a x)) =
        (1 : O) ⊗ₜ[Habiro,f] (Submodule.Quotient.mk (p := bocksteinRel t[p.val] E[A] m) y)

section Naturality

variable (p : Nat.Primes) {O : Type} [CommRing O] (f : Habiro →+* O)

/-- Regularity permits cancellation after clearing all the edge denominators. -/
theorem regular (A : SmoothZ) (m : ℕ) :
    IsSMulRegular ((B[A]).obj ⦋m⦌) (t[p.val] ^ m) := by
  let e := (J[A,m]).symm.toLinearEquiv
  exact IsSMulRegular.of_injective e e.injective (IsSMulRegular.pow m
    (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val) m))

/-- The clearing identity recovers exactly the cochain of a finite presentation. -/
theorem Represents.labels {A : SmoothZ}
    {θ : (deRhamComplexOver O A).extend upN ≅ G[f].obj (W[p,A])}
    (hθ : Represents p f A θ) (V : generatingSets A.obj) (m : ℕ)
    (j : Fin (m+1) → Fin V.val.card) :
    let U := (stage A V).blocks m
    let P := MvPolynomial (Fin ((m+1) * V.val.card)) S
    let a := fun i => (V.val.equivFin.symm (j i)).val
    let c := U.toHabiroEnvelope (algebraMap P _
      (MvPolynomial.X (finProdFinEquiv ((0 : Fin (m+1)), j 0)) ^ p.val))
    let ι : U.habiroEnvelope →+* (B[A]).obj ⦋m⦌ :=
      ((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom.toRingHom
    ∃ (u : Fin m → U.toAmbient.Bf U.J) (x : decalageCycles t[p.val] E[A] m),
      (∀ i, U.scalar (cycl p.val) * u i =
        algebraMap P _ (MvPolynomial.X (finProdFinEquiv (i.succ, j i.succ)) ^ p.val -
          MvPolynomial.X (finProdFinEquiv (i.castSucc, j i.succ)) ^ p.val)) ∧
      x.val = (J[A,m]).inv (ι (c * ∏ i, U.toHabiroEnvelope (u i))) ∧
      θ.hom.f m ((F[O,A,m]).inv (form O A m (a 0) (fun i => a i.succ))) =
        (1 : O) ⊗ₜ[Habiro,f] (Submodule.Quotient.mk (p := bocksteinRel t[p.val] E[A] m) x) := by
  intro U P a c ι
  obtain ⟨u, hu, he⟩ := numerator_fraction p V m j
  obtain ⟨x, hx, h⟩ := hθ m (a 0) (fun i => a i.succ)
  refine ⟨u, x, hu, ?_, h⟩
  exact (J[A,m]).toLinearEquiv.eq_symm_apply.mpr (regular p A m (hx.trans he.symm))
end Naturality

section Generators

open KaehlerDifferential

variable {k R : Type} [CommRing k] [CommRing R]

-- The degreewise version of labelForm_ext, also for maps which do not commute with d.
private theorem span_D_labels :
    Submodule.span (k ⊗[ℤ] R) (Set.range (fun a : R =>
      D k (k ⊗[ℤ] R) ((1 : k) ⊗ₜ[ℤ] a))) = ⊤ := by
  rw [← span_range_derivation k (k ⊗[ℤ] R)]
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_subset_iff.mpr fun a => ⟨_, rfl⟩)
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun z => ?_)
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    have he : c ⊗ₜ[ℤ] a = c • ((1 : k) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, Derivation.map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

private theorem tensor_form_ext {M : Type} [AddCommGroup M] [Module k M] (n : ℕ)
    (f g : ⋀[(k ⊗[ℤ] R)]^n Ω[(k ⊗[ℤ] R)⁄k] →ₗ[k] M)
    (h : ∀ b : Fin (n+1) → R,
      let a := fun i => (1 : k) ⊗ₜ[ℤ] b i
      let ω := a 0 • exteriorPower.ιMulti (k ⊗[ℤ] R) n (fun i => D k (k ⊗[ℤ] R) (a i.succ))
      f ω = g ω) : f = g := by
  apply LinearMap.ext
  intro x
  suffices hh : ∀ a : (k ⊗[ℤ] R), f (a • x) = g (a • x) by
    simpa only [one_smul] using hh 1
  have mem : x ∈ Submodule.span (k ⊗[ℤ] R) (exteriorPower.ιMulti (k ⊗[ℤ] R) n ''
      {v : Fin n → Ω[(k ⊗[ℤ] R)⁄k] | Set.range v ⊆
        Set.range (fun a : R => D k (k ⊗[ℤ] R) ((1 : k) ⊗ₜ[ℤ] a))}) := by
    rw [exteriorPower.ιMulti_span_of_span _ n _ span_D_labels]
    trivial
  induction mem using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    choose b hb using fun i => hv (Set.mem_range_self i)
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      have h1 : f (((1 : k) ⊗ₜ[ℤ] a) • exteriorPower.ιMulti (k ⊗[ℤ] R) n v) =
          g (((1 : k) ⊗ₜ[ℤ] a) • exteriorPower.ιMulti (k ⊗[ℤ] R) n v) := by
        simpa only [Fin.cons_zero, Fin.cons_succ, hb] using h (Fin.cons a b)
      have he : c ⊗ₜ[ℤ] a = c • ((1 : k) ⊗ₜ[ℤ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, smul_assoc, map_smul f c, map_smul g c, h1]
    | add _ _ hx hy => rw [add_smul, map_add, map_add, hx, hy]
  | zero => intro a; rw [smul_zero, map_zero, map_zero]
  | add _ _ _ _ hx hy => intro a; rw [smul_add, map_add, map_add, hx, hy]
  | smul b _ _ hx => intro a; rw [← mul_smul, hx]

/-- The elementary forms over the integral algebra span after scalar extension. -/
theorem form_ext {A : SmoothZ} {m : ℕ} {M : Type} [AddCommGroup M] [Module k M]
    (f g : (deRhamComplexOver k A).X m →ₗ[k] M)
    (h : ∀ a x, f (form k A m a x) = g (form k A m a x)) : f = g :=
  tensor_form_ext (R := A.obj) m f g (fun b => h (b 0) (fun i => b i.succ))

end Generators

section Comparison

variable (p : Nat.Primes) {O : Type} [CommRing O] (f : Habiro →+* O)

private theorem map_lift {A B : SmoothZ} (u : A ⟶ B)
    (m : ℕ) (a : A.obj) (x : Fin m → A.obj)
    (y : E[A].X m) (z : E[B].X m)
    (hy : (t[p.val] ^ m) • (J[A,m]).hom y = numerator p A m a x)
    (hz : (t[p.val] ^ m) • (J[B,m]).hom z =
      numerator p B m (u.hom.hom a) (fun j => u.hom.hom (x j))) :
    (extendMap (Original.ordinary.map u) upN).f m y = z := by
  let v := ((commonMap habiroData u).app ⦋m⦌).hom
  have h : v (numerator p A m a x) = numerator p B m (u.hom.hom a)
      (fun j => u.hom.hom (x j)) := by
    simp only [v, numerator, map_mul, map_pow, map_prod, map_sub, coord_natural]
  apply (J[B,m]).toLinearEquiv.injective
  apply regular p B m
  have he : (J[B,m]).hom ((extendMap (Original.ordinary.map u) upN).f m y) =
      v ((J[A,m]).hom y) := by
    let w : totalComplex habiroData A ⟶ totalComplex habiroData B := Original.ordinary.map u
    change (J[B,m]).hom ((extendMap w upN).f (Int.ofNat m) y) = _
    rw [← ModuleCat.comp_apply, extendMap_f w upN (i := m) (i' := Int.ofNat m) rfl,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  change (t[p.val] ^ m) • (J[B,m]).hom _ = (t[p.val] ^ m) • (J[B,m]).hom z
  rw [he, hz]
  exact (map_smul v _ _).symm.trans ((congrArg v hy).trans h)

private theorem map_class {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ} (u : K ⟶ L)
    (m : ℤ) (x : K.X m) (y : L.X m) (h : u.f m x = y)
    (z : (G[f].obj K).cycles m) (w : (G[f].obj L).cycles m)
    (hz : (G[f].obj K).iCycles m z = (1 : O) ⊗ₜ[Habiro,f] x)
    (hw : (G[f].obj L).iCycles m w = (1 : O) ⊗ₜ[Habiro,f] y) :
    (G[f].obj L).homologyπ m w = homologyMap (G[f].map u) m ((G[f].obj K).homologyπ m z) := by
  subst y
  let r := G[f].map u
  have he : cyclesMap r m z = w := by
    apply (ModuleCat.mono_iff_injective ((G[f].obj L).iCycles m)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i r m) z).trans ?_
    rw [ModuleCat.comp_apply, hz, hw]
    exact ModuleCat.ExtendScalars.map_tmul f (u.f m) 1 x
  have hh := ConcreteCategory.congr_hom (homologyπ_naturality r m) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, he] at hh
  exact hh.symm

/-- Naturality on cohomology is forced by the prescribed representatives, even when
the isomorphisms with the Bockstein terms were chosen independently. -/
theorem natural {A B : SmoothZ} (u : A ⟶ B)
    (v : deRhamComplexOver O A ⟶ deRhamComplexOver O B)
    (hv : let g := Algebra.TensorProduct.map (AlgHom.id O O) u.hom.hom.toIntAlgHom
          ∀ m (b : O ⊗[ℤ] A.obj) (x : Fin m → O ⊗[ℤ] A.obj),
            v.f m (b • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) m
              (fun i => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) (x i))) =
              g b • exteriorPower.ιMulti (O ⊗[ℤ] B.obj) m
                (fun i => KaehlerDifferential.D O (O ⊗[ℤ] B.obj) (g (x i))))
    (m : ℕ)
    {θ : ∀ Z, (deRhamComplexOver O Z).extend upN ≅ G[f].obj (W[p,Z])}
    (hθ : ∀ Z, Represents p f Z (θ Z))
    {ρ : ∀ Z, (G[f].obj (W[p,Z])).X m ≅ (G[f].obj E[Z]).homology m}
    (hρ : ∀ Z (x : decalageCycles t[p.val] E[Z] m),
      ∃ z : (G[f].obj E[Z]).cycles m,
        (G[f].obj E[Z]).iCycles m z = (1 : O) ⊗ₜ[Habiro,f] x.val ∧
        (ρ Z).hom ((1 : O) ⊗ₜ[Habiro,f]
          (Submodule.Quotient.mk (p := bocksteinRel t[p.val] E[Z] m) x)) =
          (G[f].obj E[Z]).homologyπ m z) :
    v.f m ≫ (F[O,B,m]).inv ≫ (θ B).hom.f m ≫ (ρ B).hom =
      (F[O,A,m]).inv ≫ (θ A).hom.f m ≫ (ρ A).hom ≫
        homologyMap (G[f].map (extendMap (Original.ordinary.map u) upN)) m := by
  apply ModuleCat.hom_ext
  refine form_ext (A := A) (m := m) _ _ ?_
  intro a x
  have he : v.f m (form O A m a x) = form O B m (u.hom.hom a) (fun i => u.hom.hom (x i)) := by
    unfold form
    rw [hv]
    simp only [Algebra.TensorProduct.map_tmul]
    rfl
  obtain ⟨y, hy, h₁⟩ := hθ A m a x
  obtain ⟨z, hz, h₂⟩ := hθ B m (u.hom.hom a) (fun i => u.hom.hom (x i))
  obtain ⟨c, hc, h₃⟩ := hρ A y
  obtain ⟨b, hb, h₄⟩ := hρ B z
  change (ρ B).hom ((θ B).hom.f m ((F[O,B,m]).inv (v.f m (form O A m a x)))) =
    homologyMap (G[f].map (extendMap (Original.ordinary.map u) upN)) m
      ((ρ A).hom ((θ A).hom.f m ((F[O,A,m]).inv (form O A m a x))))
  rw [he, h₁, h₂]
  refine h₄.trans (Eq.trans ?_ (congrArg
    (homologyMap (G[f].map (extendMap (Original.ordinary.map u) upN)) m) h₃.symm))
  exact map_class f (extendMap (Original.ordinary.map u) upN) m y.val z.val
    (map_lift p u m a x _ _ hy hz) c b hc hb

end Comparison

end Masullo.ADII.Hab.PrimePower.Symbols
