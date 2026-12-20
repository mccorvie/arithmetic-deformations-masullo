module

public import Masullo.PartIII.Chapter4.DecalageComparison.CompletionAtPlace
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tate_Imports

/-! Complete, Theorem III.4.5.2.1, pp. 345–347. Restricted Tate cochains and their blocks.

The coefficient model uses a single exterior basis ordered first by direction and then by
Tate index, equivalent to the tensor-product basis of §III.4.2.3.6. After the triangular
exterior substitution, a nonconstant pair of multiplicity m is a scalar cone shifted
by -2m. A restricted sum of these finite blocks inherits the componentwise scalar
null-homotopies, and projection onto any one block has a section.
-/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

open CategoryTheory Limits CochainComplex HomComplex

attribute [local instance] HasDerivedCategory.standard

section
variable {V : Type 1} [CommRing V]
local notation "CC" => CochainComplex (ModuleCat V) ℤ

private def scalarConeHomotopy (a b : V) (K : CC) :
    Homotopy ((a * b) • 𝟙 (mappingCone (b • 𝟙 K))) 0 := by
  let φ : K ⟶ K := b • 𝟙 K
  refine mappingCone.descHomotopy φ _ _ 0 (a • mappingCone.inl φ) ?_ ?_
  · ext p
    simp [φ, smul_smul]
  · ext p
    simp [φ, smul_smul]

section Restricted

variable {ι : Type} {A B : ι → Type 1}
variable [∀ b, AddCommGroup (A b)] [∀ b, Module V (A b)]
variable [∀ b, AddCommGroup (B b)] [∀ b, Module V (B b)]

/-- Families whose reductions modulo every power of the scalar have finite support. -/
@[expose] def restrictedFamilies (t : V) (A : ι → Type 1)
    [∀ b, AddCommGroup (A b)] [∀ b, Module V (A b)] : Submodule V (∀ b, A b) where
  carrier := {x | ∀ r : ℕ, {b | ¬ ∃ y : A b, x b = (t ^ r) • y}.Finite}
  zero_mem' r := by
    apply Set.Finite.subset Set.finite_empty
    intro b hb
    exact (hb ⟨0, (smul_zero _).symm⟩).elim
  add_mem' {x y} hx hy r := by
    apply ((hx r).union (hy r)).subset
    intro b hb
    by_contra hn
    have hx' : ∃ u : A b, x b = (t ^ r) • u := by
      by_contra h
      exact hn (Or.inl h)
    have hy' : ∃ v : A b, y b = (t ^ r) • v := by
      by_contra h
      exact hn (Or.inr h)
    obtain ⟨u, hu⟩ := hx'
    obtain ⟨v, hv⟩ := hy'
    exact hb ⟨u + v, by rw [Pi.add_apply, hu, hv, smul_add]⟩
  smul_mem' a {x} hx r := by
    apply (hx r).subset
    intro b hb
    change ¬ (∃ u : A b, x b = (t ^ r) • u)
    intro hn
    obtain ⟨u, hu⟩ := hn
    exact hb ⟨a • u, by rw [Pi.smul_apply, hu, smul_comm]⟩

/-- Componentwise application of linear maps preserves restricted families. -/
@[expose] def restrictedMap (t : V) (f : ∀ b, A b →ₗ[V] B b) :
    restrictedFamilies t A →ₗ[V] restrictedFamilies t B where
  toFun x := ⟨fun b => f b (x.val b), fun r => (x.property r).subset fun b hb => by
    intro h
    obtain ⟨y, hy⟩ := h
    exact hb ⟨f b y, by change f b (x.val b) = _; rw [hy, map_smul]⟩⟩
  map_add' x y := Subtype.ext (funext fun b => (f b).map_add _ _)
  map_smul' a x := Subtype.ext (funext fun b => (f b).map_smul _ _)

end Restricted

/-- The restricted sum of complexes with the componentwise differential. -/
@[expose] def restrictedBlockSum {ι : Type} (t : V) (K : ι → CC) : CC where
  X n := ModuleCat.of V (restrictedFamilies t fun b => (K b).X n)
  d i j := ModuleCat.ofHom (restrictedMap t fun b => ((K b).d i j).hom)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext b
    change ((K b).d i j) (x.val b) = 0
    rw [(K b).shape i j hij]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext b
    have h := congrArg (fun f : (K b).X i ⟶ (K b).X k => f (x.val b)) ((K b).d_comp_d i j k)
    exact h

private def restrictedBlockSum_nullHomotopy {ι : Type} (t a : V) (K : ι → CC)
    (h : ∀ b, Homotopy (a • 𝟙 (K b)) 0) :
    Homotopy (a • 𝟙 (restrictedBlockSum t K)) 0 where
  hom i j := ModuleCat.ofHom (restrictedMap t fun b => ((h b).hom i j).hom)
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext b
    change ((h b).hom i j) (x.val b) = 0
    rw [(h b).zero i j hij]
    rfl
  comm i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext b
    exact congrArg (fun f : (K b).X i ⟶ (K b).X i => f (x.val b)) ((h b).comm i)

end

section TateCoordinates

variable {V : Type 1} [CommRing V]
variable {A : Type 1} [AddCommGroup A] [Module V A]
local notation "CC" => CochainComplex (ModuleCat V) ℤ

local notation "TIdx[" l "]" => (Fin l × ℕ)
local notation "TMon[" l "]" => (Finset TIdx[l] × (TIdx[l] →₀ ℕ))

/-- Cohomological degree of a Tate monomial, with exterior degree one and polynomial degree two. -/
@[expose] def tateDegree {l : ℕ} (b : TMon[l]) : ℤ :=
  (b.1.card : ℤ) + 2 * b.2.sum (fun _ m => (m : ℤ))

/-- The exterior sign uses the order by direction and then by Tate index. -/
@[expose] def tateSign {l : ℕ} (E : Finset (TIdx[l])) (j : TIdx[l]) : ℤ :=
  (-1) ^ (E.filter fun i => i.1 < j.1 ∨ (i.1 = j.1 ∧ i.2 < j.2)).card

@[expose] def tateNext {l : ℕ} (j : TIdx[l]) : TIdx[l] := (j.1, j.2 + 1)

/-- Extend the degree-n coefficient family by zero in other degrees. -/
@[expose] def tateCoeff {l : ℕ} {t : V} {n : ℤ}
    (f : restrictedFamilies t (fun _ : {b : TMon[l] // tateDegree b = n} => A)) :
    TMon[l] → A := fun b =>
  if h : tateDegree b = n then f.val ⟨b, h⟩ else 0

/-- Paper: Complete (III.4.5.2.3), p. 345. Coefficient at the output monomial
of the Tate differential with operators X_j and relation scalars lam_j. -/
@[expose] def tateDiffCoeff {l : ℕ} (p : ℕ) (X : TIdx[l] → Module.End V A) (lam : ℕ → V)
    (f : TMon[l] → A) (b : TMon[l]) : A :=
  (∑ j ∈ b.1, tateSign b.1 j • X j (f (b.1.erase j, b.2))) +
    ∑ j ∈ b.2.support,
      let B := b.2.update j (b.2 j - 1)
      (if j ∈ b.1 then 0 else
        tateSign b.1 j • (X j ^ (p - 1)) (f (insert j b.1, B))) -
      (if tateNext j ∈ b.1 then 0 else
        tateSign b.1 (tateNext j) •
          (lam j.2 • f (insert (tateNext j) b.1, B)))

/-- Paper: Complete (III.4.5.2.3), p. 345. Coordinate description of a cochain
model by restricted families in the Tate exterior/polynomial basis. -/
structure TateCoordinates {l : ℕ} (t : V) (p : ℕ)
    (X : TIdx[l] → Module.End V A) (lam : ℕ → V) (K : CC) where
  equiv : ∀ n : ℤ, (K.X n) ≃ₗ[V]
    restrictedFamilies t (fun _ : {b : TMon[l] // tateDegree b = n} => A)
  differential : ∀ (n : ℤ) (x : K.X n) (b : {b : TMon[l] // tateDegree b = n + 1}),
    (equiv (n + 1) (K.d n (n + 1) x)).val b =
      tateDiffCoeff p X lam (tateCoeff (equiv n x)) b.val

end TateCoordinates

section TateBlocks

variable {V : Type 1} [CommRing V]
local notation "CC" => CochainComplex (ModuleCat V) ℤ

/-- Form the tensor factors of the nonconstant Tate pairs as iterated cones.
The even shift for their polynomial degrees is applied after forming the cones. -/
@[expose] def tatePairCones {ι : Type} (lam : ι → V) (A : CC) : List ι → CC
  | [] => A
  | j :: js =>
    let B := tatePairCones lam A js
    mappingCone ((-lam j) • 𝟙 B)

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. The block with the prescribed nonconstant
pairs of multiplicities m. Each positive multiplicity contributes degrees 2m-1 and 2m. -/
@[expose] def tatePairBlock {ι : Type} (lam : ι → V) (A : CC) (m : ι →₀ ℕ) : CC :=
  (tatePairCones lam A m.support.toList)⟦-(2 * m.sum (fun _ n => (n : ℤ)))⟧

private theorem tatePairCones_nullHomotopy {ι : Type} (lam : ι → V) (A : CC)
    (a : V) (ha : ∀ j, lam j ∣ a) (js : List ι) (hjs : js ≠ []) :
    Nonempty (Homotopy (a • 𝟙 (tatePairCones lam A js)) 0) := by
  cases js with
  | nil => exact (hjs rfl).elim
  | cons j js =>
    obtain ⟨b, hb⟩ := ha j
    have h : a = (-b) * (-lam j) := by rw [neg_mul_neg, mul_comm, ← hb]
    rw [h]
    exact ⟨scalarConeHomotopy (-b) (-lam j) (tatePairCones lam A js)⟩

private theorem tatePairBlock_nullHomotopy {ι : Type} (lam : ι → V) (A : CC)
    (a : V) (ha : ∀ j, lam j ∣ a) (m : ι →₀ ℕ) (hm : m ≠ 0) :
    Nonempty (Homotopy (a • 𝟙 (tatePairBlock lam A m)) 0) := by
  have hjs : m.support.toList ≠ [] := by
    intro h
    apply hm
    simpa only [Finset.toList_eq_nil, Finsupp.support_eq_empty] using h
  obtain ⟨h⟩ := tatePairCones_nullHomotopy lam A a ha _ hjs
  refine ⟨?_⟩
  let n := -(2 * m.sum (fun _ n => (n : ℤ)))
  let B := tatePairCones lam A m.support.toList
  let S := CategoryTheory.shiftFunctor CC n
  have hh : Homotopy (S.map (a • 𝟙 B)) (S.map 0) := h.shift n
  rw [Functor.map_smul, S.map_id, S.map_zero] at hh
  exact hh

/-- The restricted sum of the blocks with at least one nonconstant pair. -/
@[expose] def tatePairComplement {ι : Type} (t : V) (lam : ι → V) (A : CC) : CC :=
  restrictedBlockSum t (fun m : {m : ι →₀ ℕ // m ≠ 0} => tatePairBlock lam A m.val)

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. A scalar divisible by all the
relation scalars acts null-homotopically on the restricted sum of nonconstant pairs. -/
theorem tatePairComplement_nullHomotopy {ι : Type} (t a : V) (lam : ι → V)
    (A : CC) (ha : ∀ j, lam j ∣ a) :
    Nonempty (Homotopy (a • 𝟙 (tatePairComplement t lam A)) 0) :=
  ⟨restrictedBlockSum_nullHomotopy t a _ (fun m => (tatePairBlock_nullHomotopy lam A a ha m.val m.property).some)⟩

end TateBlocks

section

variable {V : Type 1} [CommRing V]

private theorem quotientSummand_of_detector (a : V) (L : ModuleCat.{1} V) (z : L)
    (hz : a • z = 0) (detect : L →ₗ[V] V ⧸ Ideal.span {a})
    (detect_z : detect z = 1) :
    ∃ N : ModuleCat.{1} V, Nonempty (L ≅ biprod (ModuleCat.of V (V ⧸ Ideal.span {a})) N) := by
  let Q := ModuleCat.of V (V ⧸ Ideal.span {a})
  let fromQuotient : (V ⧸ Ideal.span {a}) →ₗ[V] L :=
    Submodule.liftQSpanSingleton a (LinearMap.toSpanSingleton V L z) hz
  let i : Q ⟶ L := ModuleCat.ofHom fromQuotient
  let r : L ⟶ Q := ModuleCat.ofHom detect
  have hi : i ≫ r = 𝟙 Q := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change detect (fromQuotient (Submodule.Quotient.mk y)) = Ideal.Quotient.mk _ y
    rw [show fromQuotient (Submodule.Quotient.mk y) =
      LinearMap.toSpanSingleton V L z y from Submodule.liftQSpanSingleton_apply _ _ _ _, LinearMap.toSpanSingleton_apply, map_smul, detect_z,
      Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
  let : IsSplitMono i := ⟨⟨⟨r, hi⟩⟩⟩
  exact ⟨cokernel i, ⟨biprod.uniqueUpToIso Q (cokernel i)
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i))⟩⟩

private theorem homologySummand_of_detector (a : V) (S : ShortComplex (ModuleCat.{1} V))
    (z : S.X₂) (hz : S.g z = 0) (y : S.X₁) (hy : S.f y = a • z)
    (detect : S.X₂ →ₗ[V] V ⧸ Ideal.span {a})
    (hbound : ∀ x, detect (S.f x) = 0) (hdetect : detect z = 1) :
    ∃ N : ModuleCat.{1} V, Nonempty (S.homology ≅ biprod (ModuleCat.of V (V ⧸ Ideal.span {a})) N) := by
  let cyc : LinearMap.ker S.g.hom := ⟨z, hz⟩
  let B := LinearMap.range S.moduleCatToCycles
  let Q := ModuleCat.of V (LinearMap.ker S.g.hom ⧸ B)
  let d := detect.comp (LinearMap.ker S.g.hom).subtype
  have hd : B ≤ LinearMap.ker d := by
    rintro _ ⟨x, rfl⟩
    exact hbound x
  let d' := B.liftQ d hd
  have hcyc : a • cyc ∈ B := by
    refine ⟨y, Subtype.ext ?_⟩
    exact hy
  let zbar : Q := B.mkQ cyc
  have hzbar : a • zbar = 0 := by
    change a • B.mkQ cyc = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hcyc
  have hdet : d' zbar = 1 := by
    exact hdetect
  obtain ⟨N, ⟨e⟩⟩ := quotientSummand_of_detector a Q zbar hzbar d' hdet
  exact ⟨N, ⟨S.moduleCatHomologyIso ≪≫ e⟩⟩

end

section
variable {V : Type 1} [CommRing V]
local notation "CC" => CochainComplex (ModuleCat V) ℤ

private theorem quotient_scalar_zero (a : V) (x : V ⧸ Ideal.span {a}) : a • x = 0 := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a), zero_mul]

/-- Two scalar null-homotopies give one on the binary biproduct. -/
def biprodScalarNullHomotopy (a : V) (B T : CC)
    (hB : Homotopy (a • 𝟙 B) 0) (hT : Homotopy (a • 𝟙 T) 0) :
    Homotopy (a • 𝟙 (biprod B T)) 0 := by
  have h₁ := ((hB.compLeft (biprod.fst : biprod B T ⟶ B)).compRight biprod.inl).add
    ((hT.compLeft (biprod.snd : biprod B T ⟶ T)).compRight biprod.inr)
  simpa only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, ← smul_add,
    biprod.total, comp_zero, zero_comp, add_zero] using h₁

end

section

variable {Λ : Type 1} [CommRing Λ]
local notation "LMod" => ModuleCat Λ
local notation "CC" => CochainComplex LMod ℤ
local notation "D" => DerivedCategory LMod
local notation "Q" => (DerivedCategory.Q : CC ⥤ D)
local notation "H" n => (DerivedCategory.homologyFunctor LMod n)

private theorem homologyKilledOfHomotopy (a : Λ) (T : CC)
    (h : Homotopy (a • 𝟙 T) 0) (n : ℤ) :
    a • 𝟙 ((H n).obj ((Q).obj T)) = 0 := by
  let e := (DerivedCategory.homologyFunctorFactors (LMod) n).app T
  have h' := congrArg (fun f => (H n).map f ≫
    (DerivedCategory.homologyFunctorFactors LMod n).hom.app T)
    (DerivedCategory.Q_map_eq_of_homotopy LMod h)
  rw [DerivedCategory.homologyFunctorFactors_hom_naturality,
    DerivedCategory.homologyFunctorFactors_hom_naturality, HomologicalComplex.homologyMap_zero,
    comp_zero] at h'
  have hz : HomologicalComplex.homologyMap (a • 𝟙 T) n = 0 :=
    (cancel_epi e.hom).mp h'
  have hSc : (HomologicalComplex.shortComplexFunctor LMod (ComplexShape.up ℤ) n).map
      (a • 𝟙 T) = a • 𝟙 (T.sc n) := by
    ext <;> rfl
  rw [HomologicalComplex.homologyMap, hSc, ShortComplex.homologyMap_smul,
    ShortComplex.homologyMap_id] at hz
  change a • 𝟙 (T.homology n) = 0 at hz
  apply (cancel_mono e.hom).mp
  calc
    (a • 𝟙 _) ≫ e.hom = e.hom ≫ (a • 𝟙 (T.homology n)) := by
      rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul]
      exact (Category.comp_id _).symm
    _ = 0 ≫ e.hom := by rw [hz, comp_zero, zero_comp]

/-- A split cochain model and a scalar null-homotopy of its complement give the
corresponding derived decomposition with scalar-annihilated cohomology. -/
theorem derivedDecomposition_of_cochainSplit (a : Λ) (K A T : CC) (C X : D)
    (eC : C ≅ (Q).obj K) (eA : (Q).obj A ≅ X)
    (eSplit : K ≅ biprod A T) (h : Homotopy (a • 𝟙 T) 0) :
    ∃ U : D, Nonempty (C ≅ biprod X U) ∧ ∀ n : ℤ, a • 𝟙 ((H n).obj U) = 0 := by
  let b := (Q).mapBinaryBicone (BinaryBiproduct.bicone A T)
  have hb : b.IsBilimit := by
    apply isBinaryBilimitOfTotal
    change (Q).map (biprod.fst : A ⊞ T ⟶ A) ≫ (Q).map biprod.inl +
      (Q).map biprod.snd ≫ (Q).map biprod.inr = 𝟙 _
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total]
    exact (Q).map_id _
  refine ⟨(Q).obj T, ⟨eC ≪≫ (Q).mapIso eSplit ≪≫ biprod.uniqueUpToIso _ _ hb ≪≫
    biprod.mapIso eA (Iso.refl _)⟩, homologyKilledOfHomotopy a T h⟩

end

section Completion
variable {Λ : Type 1} [CommRing Λ]
local notation "CC" => CochainComplex (ModuleCat Λ) ℤ

private theorem mappingCone_quasiIso_of_quasiIso {K L K' L' : CC} (f : K ⟶ L) (g : K' ⟶ L')
    (u : K ⟶ K') (v : L ⟶ L') (comm : f ≫ v = u ≫ g) [QuasiIso u] [QuasiIso v] :
    QuasiIso (CochainComplex.mappingCone.map f g u v comm) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let t := DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap f g u v comm)
  exact Pretriangulated.isIso₃_of_isIso₁₂ t
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished g)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map u)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map v)))

private theorem derivedElemCompletion_quasiIso (t : Λ) {K L : CC} (f : K ⟶ L) [QuasiIso f] :
    ∃ g : derivedElemCompletion t K ⟶ derivedElemCompletion t L, QuasiIso g := by
  let q (m : ℕ) : derivedElemStage t K m ⟶ derivedElemStage t L m :=
    CochainComplex.mappingCone.map _ _ f f
      (by simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  have hq (m : ℕ) : QuasiIso (q m) := mappingCone_quasiIso_of_quasiIso _ _ f f _
  have hstep (m : ℕ) : derivedElemStep t K m ≫ q m = q (m + 1) ≫ derivedElemStep t L m := by
    rw [derivedElemStep_def, derivedElemStep_def]
    dsimp only [q, derivedElemStage]
    rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
    congr 1; simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have hprod : QuasiIso (Limits.Pi.map q) := by
    let := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
      (A := ModuleCat.{1} Λ) (I := ℕ)
    let τ : Discrete.functor (derivedElemStage t K) ⟶ Discrete.functor (derivedElemStage t L) :=
      Discrete.natTrans fun n ↦ q n.as
    exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ (.up ℤ)) τ
      fun n ↦ (HomologicalComplex.mem_quasiIso_iff _).mpr (hq n.as)
  have hcomm : derivedElemOneMinusShift t K ≫ Limits.Pi.map q =
      Limits.Pi.map q ≫ derivedElemOneMinusShift t L := by
    apply Pi.hom_ext
    intro m
    rw [Category.assoc, Pi.map_π, ← Category.assoc, derivedElemOneMinusShift_π,
      Preadditive.sub_comp, Category.assoc (Limits.Pi.map q), derivedElemOneMinusShift_π,
      Preadditive.comp_sub, Pi.map_π, Pi.map_π_assoc, Category.assoc, hstep]
  let g := CochainComplex.mappingCone.map _ _ (Limits.Pi.map q) (Limits.Pi.map q) hcomm
  have hg : QuasiIso g := mappingCone_quasiIso_of_quasiIso _ _ _ _ hcomm
  exact ⟨g⟦(-1 : ℤ)⟧', (CochainComplex.quasiIso_shift_iff _ (-1)).mpr hg⟩

end Completion

section ScalarExtension
variable {B V : Type 1} [CommRing B] [CommRing V]

private theorem completionAfterExact_iso
    (E : ModuleCat.{1} B ⥤ ModuleCat.{1} V) [E.Additive] [E.PreservesHomology]
    (t : V) {K L : CochainComplex (ModuleCat.{1} B) ℤ}
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion t
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj (derivedElemCompletion t
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj L))) := by
  obtain ⟨X, s, hs, g, hfac⟩ := DerivedCategory.right_fac e.hom
  have hg : IsIso (DerivedCategory.Q.map g) := by
    have he : DerivedCategory.Q.map g = DerivedCategory.Q.map s ≫ e.hom := by
      rw [hfac, IsIso.hom_inv_id_assoc]
    rw [he]
    infer_instance
  have hs' : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hs
  have hg' : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hg
  let E' := E.mapHomologicalComplex (ComplexShape.up ℤ)
  have hsE : QuasiIso (E'.map s) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology s E
  have hgE : QuasiIso (E'.map g) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology g E
  obtain ⟨s', hs'⟩ := derivedElemCompletion_quasiIso t (E'.map s)
  obtain ⟨g', hg'⟩ := derivedElemCompletion_quasiIso t (E'.map g)
  exact ⟨(asIso (DerivedCategory.Q.map s')).symm ≪≫ asIso (DerivedCategory.Q.map g')⟩

/-- Flat scalar extension followed by the elementary derived completion respects
isomorphisms of derived objects represented by cochain complexes. -/
theorem completionAfterFlat_iso (f : B →+* V) (hf : f.Flat) (t : V)
    {K L : CochainComplex (ModuleCat.{1} B) ℤ}
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion t
      (((ModuleCat.extendScalars.{1,1,1} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj (derivedElemCompletion t
      (((ModuleCat.extendScalars.{1,1,1} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj L))) := by
  let E := ModuleCat.extendScalars.{1,1,1} f
  have : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : PreservesFiniteColimits E := inferInstance
  have : E.PreservesHomology := inferInstance
  have : E.Additive := Functor.additive_of_preserves_binary_products E
  exact completionAfterExact_iso E t e

end ScalarExtension

section
variable {V : Type 1} [CommRing V]
variable {A : Type 1} [AddCommGroup A] [Module V A]
variable {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Mon" => (Finset Idx × (Idx →₀ ℕ))

private def betaMon (j : Idx) (m : ℕ) : Mon := (∅, Finsupp.single j m)
private def epsBetaMon (i j : Idx) (m : ℕ) : Mon := ({i}, Finsupp.single j m)

private theorem betaMon_deg (j : Idx) (m : ℕ) : tateDegree (betaMon j m) = 2 * (m : ℤ) := by
  simp [tateDegree, betaMon]

private theorem epsBetaMon_deg (i j : Idx) (m : ℕ) :
    tateDegree (epsBetaMon i j m) = 1 + 2 * (m : ℤ) := by
  simp [tateDegree, epsBetaMon]

private def monCoeff (b : Mon) (x : A) : Mon → A := fun q => if q = b then x else 0

private theorem next_injective : Function.Injective (tateNext (l := l)) := by
  intro i j h
  have h1 := congrArg (fun k : Idx => k.1) h
  have h2 := congrArg (fun k : Idx => k.2) h
  change i.2 + 1 = j.2 + 1 at h2
  exact Prod.ext h1 (Nat.add_right_cancel h2)

private theorem dec_eq_single_iff (B : Idx →₀ ℕ) (j : Idx) (m : ℕ) (hj : B j ≠ 0)
    (hm : m ≠ 0) :
    B.update j (B j - 1) = Finsupp.single j (m - 1) ↔ B = Finsupp.single j m := by
  constructor
  · intro h
    ext k
    have hk := congrArg (fun w : Idx →₀ ℕ => w k) h
    by_cases hkj : k = j
    · subst k
      simp only [Finsupp.update_apply, ite_true, Finsupp.single_eq_same] at hk ⊢
      omega
    · simp only [Finsupp.update_apply, ite_eq_right hkj, Finsupp.single_eq_of_ne hkj] at hk ⊢
      exact hk
  · rintro rfl
    ext k
    by_cases hkj : k = j
    · subst k
      simp only [Finsupp.update_apply, ite_true, Finsupp.single_eq_same]
    · simp only [Finsupp.update_apply, ite_eq_right hkj, Finsupp.single_eq_of_ne hkj]

private theorem diff_betaMon (p m : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V)
    (j : Idx) (x : A) (hx : ∀ k, X k x = 0) (b : Mon) :
    tateDiffCoeff p X lam (monCoeff (betaMon j m) x) b = 0 := by
  rw [tateDiffCoeff]
  have h1 : ∀ k q, X k (monCoeff (betaMon j m) x q) = 0 := by
    intro k q
    by_cases h : q = betaMon j m
    · simp only [monCoeff, ite_eq_left h, hx]
    · simp only [monCoeff, ite_eq_right h, map_zero]
  have h2 (k : Idx) (B : Idx →₀ ℕ) :
      monCoeff (betaMon j m) x (insert k b.1, B) = 0 := by
    apply ite_eq_right
    intro h
    have hmem : k ∈ (insert k b.1 : Finset Idx) := Finset.mem_insert_self _ _
    rw [show insert k b.1 = ∅ from congrArg Prod.fst h] at hmem
    exact Finset.notMem_empty _ hmem
  simp only [h1, h2, map_zero, smul_zero, ite_self, sub_zero, Finset.sum_const_zero, add_zero]

private theorem diff_epsBetaMon (p m : ℕ) (hp : 1 < p) (hm : m ≠ 0)
    (X : Idx → Module.End V A) (lam : ℕ → V)
    (j : Idx) (x : A) (hx : ∀ k, X k x = 0) (b : Mon) :
    tateDiffCoeff p X lam (monCoeff (epsBetaMon (tateNext j) j (m-1)) x) b =
      monCoeff (betaMon j m) (-(lam j.2 • x)) b := by
  have h1 : ∀ k q, X k (monCoeff (epsBetaMon (tateNext j) j (m-1)) x q) = 0 := by
    intro k q
    by_cases h : q = epsBetaMon (tateNext j) j (m-1)
    · simp only [monCoeff, ite_eq_left h, hx]
    · simp only [monCoeff, ite_eq_right h, map_zero]
  have h2 (k : Idx) (q : Mon) :
      (X k ^ (p - 1)) (monCoeff (epsBetaMon (tateNext j) j (m-1)) x q) = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show p - 1 ≠ 0 by omega)
    rw [hn, pow_succ, mul_apply_eq_comp, h1, map_zero]
  simp only [tateDiffCoeff, h1, h2, smul_zero, ite_self, Finset.sum_const_zero, zero_add, zero_sub]
  by_cases hb : b = betaMon j m
  · subst b
    have hdec := (dec_eq_single_iff (Finsupp.single j m) j m
      (by rwa [Finsupp.single_eq_same]) hm).mpr rfl
    simp only [betaMon, Finsupp.support_single _ hm, Finset.sum_singleton, Finset.notMem_empty,
      ite_false, tateSign, Finset.filter_empty, Finset.card_empty, pow_zero, one_zsmul,
      hdec, Finset.insert_empty, monCoeff, epsBetaMon, ite_true]
  · rw [monCoeff, ite_eq_right hb]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hmem : tateNext k ∈ b.1
    · simp only [hmem, ite_true, neg_zero]
    · rw [ite_eq_right hmem]
      have hn : (insert (tateNext k) b.1, b.2.update k (b.2 k - 1)) ≠
          epsBetaMon (tateNext j) j (m - 1) := by
        intro he
        have hE : insert (tateNext k) b.1 = {tateNext j} := congrArg Prod.fst he
        have hk' : tateNext k ∈ ({tateNext j} : Finset Idx) := hE ▸ Finset.mem_insert_self _ _
        have hkj : k = j := next_injective (Finset.mem_singleton.mp hk')
        subst k
        have hE' : b.1 = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro q hq
          have hm' : q ∈ ({tateNext j} : Finset Idx) := hE ▸ Finset.mem_insert_of_mem hq
          exact hmem (Finset.mem_singleton.mp hm' ▸ hq)
        have hB := (dec_eq_single_iff b.2 j m (Finsupp.mem_support_iff.mp hk) hm).mp
          (congrArg Prod.snd he)
        exact hb (Prod.ext hE' hB)
      simp only [monCoeff, ite_eq_right hn, smul_zero, neg_zero]

private theorem diff_at_betaMon (p m : ℕ) (hm : m ≠ 0)
    (X : Idx → Module.End V A) (lam : ℕ → V) (j : Idx) (f : Mon → A) :
    tateDiffCoeff p X lam f (betaMon j m) =
      (X j ^ (p - 1)) (f (epsBetaMon j j (m-1))) -
      lam j.2 • f (epsBetaMon (tateNext j) j (m-1)) := by
  have hdec := (dec_eq_single_iff (Finsupp.single j m) j m
    (by rwa [Finsupp.single_eq_same]) hm).mpr rfl
  simp only [tateDiffCoeff, betaMon, Finset.sum_empty, Finsupp.support_single _ hm,
    Finset.sum_singleton, Finset.notMem_empty, ite_false, tateSign, Finset.filter_empty,
    Finset.card_empty, pow_zero, one_zsmul, hdec, Finset.insert_empty, epsBetaMon, zero_add]

end

section
variable {V : Type 1} [CommRing V]
variable {A : Type 1} [AddCommGroup A] [Module V A]
variable {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Mon" => (Finset Idx × (Idx →₀ ℕ))
local notation "CC" => CochainComplex (ModuleCat V) ℤ

private def monSingle (t : V) {n : ℤ} (b : {q : Mon // tateDegree q = n}) (x : A) :
    restrictedFamilies t (fun _ : {q : Mon // tateDegree q = n} => A) :=
  ⟨fun q => monCoeff b.val x q.val, fun r => (Set.finite_singleton b).subset fun q h => by
    by_contra hn
    have hne : q.val ≠ b.val := fun he => hn (Set.mem_singleton_iff.mpr (Subtype.ext he))
    exact h ⟨0, by change monCoeff b.val x q.val = _; simp only [monCoeff, ite_eq_right hne, smul_zero]⟩⟩

private theorem tateCoeff_monSingle (t : V) {n : ℤ} (b : {q : Mon // tateDegree q = n}) (x : A) :
    tateCoeff (monSingle t b x) = monCoeff b.val x := by
  funext q
  by_cases h : tateDegree q = n
  · rw [tateCoeff, dite_eq_left h]
    rfl
  · rw [tateCoeff, dite_eq_right h]
    symm
    apply ite_eq_right
    intro he
    exact h (he ▸ b.property)

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. The pure polynomial Tate monomial
is a cycle giving a scalar quotient summand, detected by its coefficient. This
calculation takes place before the exterior basis change. -/
theorem tateHomologySummand (t a : V) (p : ℕ) (hp : 1 < p)
    (X : Idx → Module.End V A) (lam : ℕ → V) (K : CC)
    (hK : TateCoordinates t p X lam K)
    (j : Idx) (hassoc : Associated (lam j.2) a)
    (x : A) (hx : ∀ k, X k x = 0)
    (detect : A →ₗ[V] V ⧸ Ideal.span {a}) (hdetect : detect x = 1)
    (hkill : ∀ y, detect ((X j ^ (p - 1)) y) = 0)
    (m : ℕ) (hm : m ≠ 0) :
    ∃ N : ModuleCat.{1} V, Nonempty (K.homology (2 * (m : ℤ)) ≅
      biprod (ModuleCat.of V (V ⧸ Ideal.span {a})) N) := by
  let n : ℤ := 2 * (m : ℤ) - 1
  let b0 : {b : Mon // tateDegree b = n + 1} := ⟨betaMon j m, by rw [betaMon_deg]; dsimp [n]; omega⟩
  let b1 : {b : Mon // tateDegree b = n} :=
    ⟨epsBetaMon (tateNext j) j (m-1), by rw [epsBetaMon_deg]; dsimp [n]; omega⟩
  obtain ⟨u, hu⟩ := hassoc.neg_left.dvd
  let z : K.X (n+1) := (hK.equiv (n+1)).symm (monSingle t b0 x)
  let y : K.X n := (hK.equiv n).symm (monSingle t b1 (u • x))
  have hZ : tateCoeff (hK.equiv (n+1) z) = monCoeff (betaMon j m) x := by
    change tateCoeff (hK.equiv (n+1) ((hK.equiv (n+1)).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact tateCoeff_monSingle t b0 x
  have hY : tateCoeff (hK.equiv n y) = monCoeff (epsBetaMon (tateNext j) j (m-1)) (u • x) := by
    change tateCoeff (hK.equiv n ((hK.equiv n).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact tateCoeff_monSingle t b1 (u • x)
  have hz : K.d (n+1) ((n+1)+1) z = 0 := by
    apply (hK.equiv _).injective
    apply Subtype.ext
    funext b
    rw [hK.differential, hZ, diff_betaMon p m X lam j x hx]
    rw [map_zero]
    rfl
  have hy : K.d n (n+1) y = a • z := by
    have hx' : ∀ k, X k (u • x) = 0 := fun k => by rw [map_smul, hx, smul_zero]
    have hcalc : -(lam j.2 • (u • x)) = a • x := by
      rw [← neg_smul, smul_smul, ← hu]
    apply (hK.equiv _).injective
    apply Subtype.ext
    funext b
    rw [hK.differential, hY, diff_epsBetaMon p m hp hm X lam j (u • x) hx', hcalc, map_smul]
    change monCoeff (betaMon j m) (a • x) b.val =
      a • ((hK.equiv (n+1)) ((hK.equiv (n+1)).symm (monSingle t b0 x))).val b
    rw [LinearEquiv.apply_symm_apply]
    change monCoeff (betaMon j m) (a • x) b.val = a • monCoeff (betaMon j m) x b.val
    by_cases h : b.val = betaMon j m
    · simp only [monCoeff, ite_eq_left h]
    · simp only [monCoeff, ite_eq_right h, smul_zero]
  let det := detect.comp ((LinearMap.proj b0).comp
    ((restrictedFamilies t _).subtype.comp (hK.equiv (n+1)).toLinearMap))
  have hdet : det z = 1 := by
    change detect ((hK.equiv (n+1) z).val b0) = 1
    change detect ((hK.equiv (n+1) ((hK.equiv (n+1)).symm _)).val b0) = 1
    rw [LinearEquiv.apply_symm_apply]
    change detect (monCoeff (betaMon j m) x (betaMon j m)) = 1
    simpa only [monCoeff, ite_true] using hdetect
  have hbound (w : K.X n) : det (K.d n (n+1) w) = 0 := by
    change detect ((hK.equiv (n+1) (K.d n (n+1) w)).val b0) = 0
    rw [hK.differential]
    change detect (tateDiffCoeff p X lam (tateCoeff (hK.equiv n w)) (betaMon j m)) = 0
    rw [diff_at_betaMon p m hm X lam j, map_sub, hkill, map_smul]
    obtain ⟨v, hv⟩ := hassoc.dvd'
    rw [hv, mul_smul, quotient_scalar_zero, sub_zero]
  obtain ⟨N, ⟨e⟩⟩ := homologySummand_of_detector a (K.sc' n (n+1) ((n+1)+1)) z hz y hy det hbound hdet
  have e' := K.homologyIsoSc' n (n+1) ((n+1)+1) (ComplexShape.prev_eq' _ (by rfl))
    (ComplexShape.next_eq' _ (by rfl)) ≪≫ e
  have hn : n+1 = 2*(m : ℤ) := by dsimp [n]; omega
  rw [← hn]
  exact ⟨N, ⟨e'⟩⟩

/-- A detector into the scalar quotient annihilates the stated power of a scaled operator. -/
theorem detector_kills_scaled_power (t : V) (c u k : ℕ) (h : c ≤ u * k)
    (D : Module.End V A) (det : A →ₗ[V] V ⧸ Ideal.span {t ^ c}) (y : A) :
    det (((t ^ u • D) ^ k) y) = 0 := by
  rw [smul_pow, ← pow_mul, LinearMap.smul_apply, map_smul]
  obtain ⟨d, hd⟩ := pow_dvd_pow t h
  rw [hd, mul_smul, quotient_scalar_zero]

end

end Masullo.ADIII.IntegralTate
