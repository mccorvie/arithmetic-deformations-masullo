module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.AdicCompletion.Basic
import Masullo.PartIII.Chapter4.FormalGroupDerivative_WeightRecursion_Imports

/-! Local contraction and parameter-adic summation for the integral comparison,
Complete, Theorem III.4.1.2.1, pp. 305–307. -/

public section
noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open CategoryTheory CochainComplex HomComplex
open scoped Pointwise

universe u
variable {S : Type u} [CommRing S]
variable {X Y Z : CochainComplex (ModuleCat.{u} S) ℤ}

section CochainCompletion

/-- Division of a cochain by a scalar can be performed on values if the scalar
acts injectively in the target. -/
theorem cochain_divide {n : ℤ} (s : S) (reg : ∀ i, IsSMulRegular (Y.X i) s)
    (f : Cochain X Y n) (h : ∀ i j (e : i+n = j) (x : X.X i),
      ∃ y : Y.X j, f.v i j e x = s • y) :
    ∃ g : Cochain X Y n, f = s • g := by
  choose a ha using h
  let b (i j : ℤ) (e : i+n = j) : X.X i →ₗ[S] Y.X j :=
    { toFun := a i j e
      map_add' := fun x y ↦ reg j (by
        change s • a i j e (x+y) = s • (a i j e x + a i j e y)
        rw [smul_add, ← ha, ← ha, ← ha, map_add])
      map_smul' := fun r x ↦ reg j (by
        change s • a i j e (r • x) = s • r • a i j e x
        rw [smul_comm s r, ← ha, ← ha, map_smul]) }
  refine ⟨Cochain.mk (fun i j e ↦ ModuleCat.ofHom (b i j e)), ?_⟩
  apply Cochain.ext
  intro i j e
  apply ModuleCat.hom_ext
  exact LinearMap.ext (ha i j e)

private theorem cochain_reg {n : ℤ} (s : S) (reg : ∀ i, IsSMulRegular (Y.X i) s) :
    IsSMulRegular (Cochain X Y n) s := by
  intro f g h
  apply Cochain.ext
  intro i j e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact reg j (congrArg (fun a : Cochain X Y n ↦ a.v i j e x) h)

private theorem cochain_smod {n : ℤ} (h : S) (reg : ∀ i, IsSMulRegular (Y.X i) h)
    (k : ℕ) (f g : Cochain X Y n) :
    f ≡ g [SMOD ((Ideal.span {h}) ^ k • ⊤ : Submodule S (Cochain X Y n))] ↔
      ∀ i j (e : i+n = j) (x : X.X i), f.v i j e x ≡ g.v i j e x
        [SMOD ((Ideal.span {h}) ^ k • ⊤ : Submodule S (Y.X j))] := by
  simp only [SModEq.sub_mem, mem_principal_pow]
  constructor
  · rintro ⟨b, hb⟩ i j e x
    exact ⟨b.v i j e x, congrArg (fun a : Cochain X Y n ↦ a.v i j e x) hb⟩
  · exact cochain_divide (h ^ k) (fun i ↦ (reg i).pow k) (f-g)

/-- Parameter completeness passes to all degrees of the Hom complex. The source
terms need not be finite or projective. -/
theorem cochain_complete (h : S) (hc : ∀ i, IsAdicComplete (Ideal.span {h}) (Y.X i))
    (reg : ∀ i, IsSMulRegular (Y.X i) h) (n : ℤ) :
    IsAdicComplete (Ideal.span {h}) (Cochain X Y n) where
  toIsHausdorff := ⟨fun f hf ↦ by
    apply Cochain.ext
    intro i j e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact IsHausdorff.haus (hc j).toIsHausdorff (f.v i j e x) fun k ↦
      (cochain_smod h reg k f 0).mp (hf k) i j e x⟩
  toIsPrecomplete := ⟨fun f hf ↦ by
    let I := Ideal.span {h}
    let a (i j : ℤ) (e : i+n = j) (k : ℕ) :
        X.X i →ₗ[S] Y.X j ⧸ (I ^ k • ⊤ : Submodule S (Y.X j)) :=
      (Submodule.mkQ _).comp ((f k).v i j e).hom
    have ha (i j : ℤ) (e : i+n = j) {m k : ℕ} (hm : m ≤ k) :
        Submodule.factorPow I (Y.X j) hm ∘ₗ a i j e k = a i j e m := by
      apply LinearMap.ext
      intro x
      exact ((cochain_smod h reg m _ _).mp (hf hm) i j e x).symm
    let b (i j : ℤ) (e : i+n = j) : X.X i ⟶ Y.X j :=
      have := hc j
      ModuleCat.ofHom (IsAdicComplete.lift I (a i j e) (ha i j e))
    refine ⟨Cochain.mk b, fun k ↦ (cochain_smod h reg k _ _).mpr ?_⟩
    intro i j e x
    have := hc j
    exact (LinearMap.congr_fun (IsAdicComplete.mkQ_comp_lift I (ha i j e) k) x).symm⟩

end CochainCompletion

section Sums
variable {T : Type*} [AddCommGroup T] [Module S T]

/-- Sum a parameter-adically decreasing sequence, retaining the congruence
to each partial sum with the indicated precision. -/
theorem sum_powers (h : S) [IsAdicComplete (Ideal.span {h}) T]
    (f : ℕ → T) (hf : ∀ n, ∃ x, f n = h ^ n • x) :
    ∃ y : T, ∀ n, ∃ z : T, y = ∑ k ∈ Finset.range n, f k + h ^ n • z := by
  let a (n : ℕ) := ∑ k ∈ Finset.range n, f k
  have ha {m n : ℕ} (hmn : m ≤ n) :
      a m ≡ a n [SMOD ((Ideal.span {h}) ^ m • ⊤ : Submodule S T)] := by
    induction n, hmn using Nat.le_induction with
    | base => exact SModEq.refl _
    | succ n hn ih =>
      apply ih.trans
      symm
      rw [SModEq.sub_mem, mem_principal_pow, show a (n+1) = a n + f n from
        Finset.sum_range_succ _ _, add_sub_cancel_left]
      obtain ⟨x,hx⟩ := hf n
      exact ⟨h ^ (n-m) • x, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hn, hx]⟩
  obtain ⟨y,hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {h}) T) ha
  refine ⟨y, fun n ↦ ?_⟩
  obtain ⟨z,hz⟩ := (mem_principal_pow h n _).mp (SModEq.sub_mem.mp (hy n).symm)
  exact ⟨z, by rw [← hz, add_sub_cancel]⟩

end Sums

/-- Paper: Complete (III.4.1.2.3–5), pp. 305–306. The projections retain weights
divisible by `p^a`. In the original complex the differential on this summand
has the factor `s a = [p^a](h)/h`. Thus a contraction for the divided differential
has boundary `s a` times the difference of consecutive projections. -/
structure WeightTower (s : ℕ → S) (X : CochainComplex (ModuleCat.{u} S) ℤ) where
  proj : ℕ → (X ⟶ X)
  start : proj 0 = 𝟙 X
  idem : ∀ a, proj a ≫ proj a = proj a
  left : ∀ a, proj (a+1) ≫ proj a = proj (a+1)
  right : ∀ a, proj a ≫ proj (a+1) = proj (a+1)
  divides : ∀ a i j, ∃ d : X.X i ⟶ X.X j, (proj a).f i ≫ X.d i j = s a • d
  hom : ℕ → Cochain X X (-1)
  boundary : ∀ a, δ (-1) 0 (hom a) = s a • Cochain.ofHom (proj a - proj (a+1))

section Recursion

variable {s : ℕ → S} (P : WeightTower s X) (T : WeightTower s Y)

private theorem integral_boundary (a : ℕ) (b : Cochain X Y 0)
    (hb : (Cochain.ofHom (P.proj a)).comp b (zero_add 0) = b)
    (hb' : b.comp (Cochain.ofHom (T.proj a)) (add_zero 0) = b) :
    ∃ c : Cochain X Y 1, δ 0 1 b = s a • c := by
  choose d hd using P.divides a
  choose d' hd' using T.divides a
  refine ⟨Cochain.mk (fun i j _ ↦
    b.v i i (add_zero i) ≫ d' i j - d i j ≫ b.v j j (add_zero j)), ?_⟩
  apply Cochain.ext
  intro i j e
  have hl : (P.proj a).f j ≫ b.v j j (add_zero j) = b.v j j (add_zero j) := by
    simpa only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using
      Cochain.congr_v hb j j (add_zero j)
  have hr : b.v i i (add_zero i) ≫ (T.proj a).f i = b.v i i (add_zero i) := by
    simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] using
      Cochain.congr_v hb' i i (add_zero i)
  rw [δ_zero_cochain_v, Cochain.smul_v, Cochain.mk_v, smul_sub, ← Linear.comp_smul,
    ← Linear.smul_comp, ← hd, ← hd', ← Category.assoc, hr, (P.proj a).comm, Category.assoc, hl]

-- The signed homotopy formula (III.4.1.2.5), applied to a possibly
-- nonclosed approximation. The two error terms are multiples of s.
private def contract (k : Cochain X X (-1)) (l : Cochain Y Y (-1)) (e : X ⟶ X)
    (b : Cochain X Y 0) : Cochain X Y (-1) :=
  k.comp b (add_zero _) +
    ((Cochain.ofHom e).comp b (zero_add _)).comp l (zero_add _)

private theorem contract_integral (a : ℕ) (b : Cochain X Y 0)
    (hb : ∃ c : Cochain X Y 1, δ 0 1 b = s a • c) :
    ∃ c : Cochain X Y 0,
      δ (-1) 0 (contract (P.hom a) (T.hom a) (P.proj (a+1)) b) = s a • c := by
  obtain ⟨c,hc⟩ := hb
  rw [contract, δ_add, δ_comp_zero_cochain _ _ _ (by decide),
    δ_zero_cochain_comp _ _ _ (by decide),
    δ_zero_cochain_comp _ _ 1 (zero_add 1), δ_ofHom, Cochain.zero_comp, smul_zero, add_zero,
    P.boundary, T.boundary, hc]
  simp only [Cochain.comp_smul, Cochain.smul_comp, smul_comm ((-1 : ℤ).negOnePow) (s a),
    ← smul_add]
  exact ⟨_, rfl⟩

private theorem contract_closed (a : ℕ) (A : X ⟶ Y)
    (hA : P.proj a ≫ A = A) (hA' : A ≫ T.proj a = A) :
    δ (-1) 0 (contract (P.hom a) (T.hom a) (P.proj (a+1)) (Cochain.ofHom A)) =
      s a • Cochain.ofHom (A - P.proj (a+1) ≫ A ≫ T.proj (a+1)) := by
  rw [contract, δ_add, δ_comp_zero_cochain _ _ _ (by decide), δ_ofHom, Cochain.comp_zero,
    zero_add, ← Cochain.ofHom_comp, δ_zero_cochain_comp _ _ _ (by decide), δ_ofHom,
    Cochain.zero_comp, smul_zero, add_zero, P.boundary, T.boundary, Cochain.smul_comp,
    Cochain.comp_smul, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← smul_add,
    ← Cochain.ofHom_add, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    Category.assoc, hA, hA', sub_add_sub_cancel]

variable (Q : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [Q.Additive] [Q.Linear S]
  (η : 𝟭 (ModuleCat.{u} S) ⟶ Q)

local notation "QZ" => Q.mapHomologicalComplex (ComplexShape.up ℤ)

private def mapTower : WeightTower s ((QZ).obj Y) where
  proj a := (QZ).map (T.proj a)
  start := by rw [T.start, CategoryTheory.Functor.map_id]
  idem a := by rw [← Functor.map_comp, T.idem]
  left a := by rw [← Functor.map_comp, T.left]
  right a := by rw [← Functor.map_comp, T.right]
  divides a i j := by
    obtain ⟨d,hd⟩ := T.divides a i j
    exact ⟨Q.map d, by
      rw [Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_d,
        ← Functor.map_comp, hd, Functor.map_smul]⟩
  hom a := (T.hom a).map Q
  boundary a := by
    rw [δ_map, T.boundary, ← Functor.map_sub, ← Cochain.map_ofHom]
    ext i
    rw [Cochain.map_v, Cochain.smul_v, Functor.map_smul, Cochain.smul_v, Cochain.map_v]

/-- The coefficient unit on a complex. -/
@[expose] def comparisonUnit (η : 𝟭 (ModuleCat.{u} S) ⟶ Q)
    (Y : CochainComplex (ModuleCat.{u} S) ℤ) : Y ⟶ (QZ).obj Y where
  f i := η.app (Y.X i)
  comm' i j _ := (η.naturality (Y.d i j)).symm

private theorem contract_map (a : ℕ) (b : Cochain X Y 0) :
    contract (P.hom a) ((mapTower T Q).hom a) (P.proj (a+1))
        (b.comp (Cochain.ofHom (comparisonUnit Q η Y)) (add_zero _)) =
      (contract (P.hom a) (T.hom a) (P.proj (a+1)) b).comp
        (Cochain.ofHom (comparisonUnit Q η Y)) (add_zero _) := by
  have hn : (Cochain.ofHom (comparisonUnit Q η Y)).comp
      ((mapTower T Q).hom a) (zero_add _) =
      (T.hom a).comp (Cochain.ofHom (comparisonUnit Q η Y)) (add_zero _) := by
    apply Cochain.ext
    intro i j e
    rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
      Cochain.ofHom_v, Cochain.ofHom_v]
    exact (η.naturality ((T.hom a).v i j e)).symm
  rw [contract, contract, Cochain.add_comp,
    Cochain.comp_assoc_of_third_is_zero_cochain, Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.comp_assoc_of_first_is_zero_cochain _ b,
    Cochain.comp_assoc_of_second_is_zero_cochain _ (Cochain.ofHom (comparisonUnit Q η Y)), hn]

/-- Paper: Complete (III.4.1.2.6), p. 306. Approximation of the restricted
comparison through order `r-1` by an integral graded map on the same summand.
The approximation need not commute with either differential. -/
@[expose] def WeightApproximation (h : S) (a r : ℕ) (A : X ⟶ (QZ).obj Y) : Prop :=
  ∃ (b : Cochain X Y 0) (c : Cochain X ((QZ).obj Y) 0),
    (Cochain.ofHom (P.proj a)).comp b (zero_add 0) = b ∧
    b.comp (Cochain.ofHom (T.proj a)) (add_zero 0) = b ∧
    Cochain.ofHom (P.proj a ≫ A ≫ (QZ).map (T.proj a)) =
      b.comp (Cochain.ofHom (comparisonUnit Q η Y)) (add_zero _) + h ^ r • c

private theorem contract_diff (k : Cochain X X (-1)) (l : Cochain Y Y (-1)) (e : X ⟶ X)
    (b c : Cochain X Y 0) (u : S) :
    contract k l e (b + u • c) = contract k l e b + u • contract k l e c := by
  simp only [contract, Cochain.comp_add, Cochain.comp_smul, Cochain.add_comp, Cochain.smul_comp,
    smul_add]
  abel

private theorem post_boundary (c : Cochain X Y (-1)) (j : Y ⟶ Z) :
    δ (-1) 0 (c.comp (Cochain.ofHom j) (add_zero _)) =
      (δ (-1) 0 c).comp (Cochain.ofHom j) (add_zero _) := by
  rw [δ_comp_zero_cochain _ _ _ (by decide), δ_ofHom, Cochain.comp_zero, zero_add]

private theorem contract_step (h : S) (a r : ℕ) (A : X ⟶ (QZ).obj Y)
    (hb : WeightApproximation P T Q η h a r A)
    (hs : ∀ i, Function.Bijective (fun y : ((QZ).obj Y).X i ↦ s a • y)) :
    let D (i : ℕ) := P.proj i ≫ A ≫ (QZ).map (T.proj i)
    ∃ (w : Cochain X ((QZ).obj Y) (-1)) (b : Cochain X Y 0),
      δ (-1) 0 (h ^ r • w) + (Cochain.ofHom (D a) - Cochain.ofHom (D (a+1))) =
        b.comp (Cochain.ofHom (comparisonUnit Q η Y)) (add_zero _) := by
  intro D
  let U := mapTower T Q
  have hL : P.proj a ≫ D a = D a := by
    dsimp only [D]
    rw [← Category.assoc, P.idem]
  have hR : D a ≫ U.proj a = D a := by
    change D a ≫ (QZ).map (T.proj a) = D a
    dsimp only [D]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, T.idem]
  have hS : P.proj (a+1) ≫ D a ≫ U.proj (a+1) = D (a+1) := by
    change P.proj (a+1) ≫ D a ≫ (QZ).map (T.proj (a+1)) = D (a+1)
    dsimp only [D]
    rw [Category.assoc, Category.assoc, ← Category.assoc (P.proj (a+1)), P.left,
      ← Functor.map_comp, T.right]
  obtain ⟨b,c,bl,br,he⟩ := hb
  have hδ := contract_closed P U a (D a) hL hR
  rw [hS, Cochain.ofHom_sub] at hδ
  obtain ⟨z,hz⟩ := contract_integral P T a b (integral_boundary P T a b bl br)
  let J := contract (P.hom a) (U.hom a) (P.proj (a+1)) c
  have hi := fun i ↦ (hs i).injective
  obtain ⟨w,hw⟩ := cochain_divide (s a) hi (-J)
    (fun i j e x ↦ ((hs j).surjective ((-J).v i j e x)).imp fun _ hy ↦ hy.symm)
  refine ⟨w,z,?_⟩
  change Cochain.ofHom (D a) = _ at he
  conv_lhs at hδ => rw [he, contract_diff, contract_map, δ_add, post_boundary, hz,
    Cochain.smul_comp]
  have hJ : J = -(s a • w) := neg_eq_iff_eq_neg.mp hw
  change s a • _ + δ (-1) 0 (h ^ r • J) = _ at hδ
  rw [hJ, smul_neg, smul_comm (h ^ r) (s a), δ_neg, δ_smul] at hδ
  apply cochain_reg (s a) hi
  change s a • (_ + _) = s a • _
  rw [smul_add, ← hδ, add_left_comm, add_neg_cancel, add_zero]

end Recursion

section LocalComparison

variable {s : ℕ → S} (P : WeightTower s X) (T : WeightTower s Y)
  (Q : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [Q.Additive] [Q.Linear S]
  (η : 𝟭 (ModuleCat.{u} S) ⟶ Q)
local notation "QZ" => Q.mapHomologicalComplex (ComplexShape.up ℤ)

private def postUnit (X Y : CochainComplex (ModuleCat.{u} S) ℤ) :
    Cochain X Y 0 →ₗ[S] Cochain X ((QZ).obj Y) 0 where
  toFun b := b.comp (Cochain.ofHom (comparisonUnit Q η Y)) (add_zero _)
  map_add' _ _ := Cochain.add_comp ..
  map_smul' _ _ := Cochain.smul_comp ..

private theorem lower_precision {N : Type*} [AddCommGroup N] [Module S N]
    (h : S) {m n : ℕ} (hmn : m ≤ n) (x : N) :
    h ^ n • x = h ^ m • h ^ (n-m) • x := by
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn]

/-- Paper: Complete (III.4.1.2.7–8), p. 307. Apply the contraction to the
error of an integral approximation at each level, divide by the scalar of
that level and sum in the Hom complex. The result vanishes through order
`b-1` and the corrected comparison is integral at every precision. -/
theorem weight_recursion (h : S) (b : ℕ) (r : ℕ → ℕ)
    (hr : ∀ a, a ≤ r a) (hb : ∀ a, b ≤ r a)
    (A : X ⟶ (QZ).obj Y)
    (ha : ∀ a, WeightApproximation P T Q η h a (r a) A)
    (hs : ∀ a i, Function.Bijective (fun y : ((QZ).obj Y).X i ↦ s a • y))
    (hc : ∀ i, IsAdicComplete (Ideal.span {h}) (((QZ).obj Y).X i))
    (hg : ∀ i, IsSMulRegular (((QZ).obj Y).X i) h) :
    ∃ w : Cochain X ((QZ).obj Y) (-1), ∀ n : ℕ,
      ∃ (u : Cochain X Y 0) (v : Cochain X ((QZ).obj Y) 0),
        δ (-1) 0 (h ^ b • w) + Cochain.ofHom A =
          u.comp (Cochain.ofHom (comparisonUnit Q η Y)) (add_zero _) + h ^ n • v := by
  let D (i : ℕ) := P.proj i ≫ A ≫ (QZ).map (T.proj i)
  let J := postUnit Q η X Y
  choose w z hw using fun i ↦ contract_step P T Q η h i (r i) A (ha i) (hs i)
  let f (i : ℕ) := h ^ r i • w i
  have := cochain_complete (X := X) h hc hg (-1)
  obtain ⟨y,hy⟩ := sum_powers h f (fun i ↦ ⟨_, lower_precision h (hr i) (w i)⟩)
  obtain ⟨v,hv⟩ := hy b
  have hf (i : ℕ) : f i = h ^ b • h ^ (r i-b) • w i := lower_precision h (hb i) _
  refine ⟨(∑ i ∈ Finset.range b, h ^ (r i-b) • w i) + v, fun n ↦ ?_⟩
  rw [smul_add, Finset.smul_sum, ← Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range b) ↦ hf i),
    ← hv]
  have hsum : δ (-1) 0 (∑ i ∈ Finset.range n, f i) +
      (Cochain.ofHom A - Cochain.ofHom (D n)) = J (∑ i ∈ Finset.range n, z i) := by
    have h0 : D 0 = A := by
      dsimp only [D]
      rw [P.start, T.start, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    have hd : δ (-1) 0 (∑ i ∈ Finset.range n, f i) =
        ∑ i ∈ Finset.range n, δ (-1) 0 (f i) := map_sum (δ_hom S X ((QZ).obj Y) (-1) 0) f _
    have htel := Finset.sum_range_sub' (fun i ↦ Cochain.ofHom (D i)) n
    rw [h0] at htel
    rw [hd, ← htel, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hw i
  obtain ⟨t,ht⟩ := hy n
  obtain ⟨u',v',_,_,he⟩ := ha n
  change Cochain.ofHom (D n) = J u' + h ^ r n • v' at he
  refine ⟨(∑ i ∈ Finset.range n, z i) + u', δ (-1) 0 t + h ^ (r n-n) • v', ?_⟩
  change _ = J _ + _
  rw [ht, δ_add, δ_smul, map_add, ← hsum, he, lower_precision h (hr n) v', smul_add]
  abel

end LocalComparison

end Masullo.ADIII.FormalGroupDerivativeAux
