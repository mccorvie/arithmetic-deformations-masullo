module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Operators
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Convolution
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Faces

/-! Complete III.4.2.3.5. Comparing transport along the three edges of a triangle. -/

public section

noncomputable section

namespace Masullo.ADIII.TransportCoefficients

open NumberField AlgebraicGeometry CategoryTheory Opposite
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {l : ℕ} {N : Type*} [AddCommGroup N] [Module (𝓞 H) N]
    (D : TransportCoefficients M N l)

local notation "J" => Fin l → ℕ

private def scale (a b : J) : 𝓞 H := ∏ i, ramifiedAddCoeff M (a i) (b i)

private theorem cutoff (x : N) (r : ℕ) :
    ∃ s : Finset (Fin l → ℕ), ∀ a b : J, (a ∉ s ∨ b ∉ s) →
      (∃ y, D.op a (D.op b x) = scalarFactorial M r • y) ∧
      (∃ y, D.op (a+b) x = scalarFactorial M r • y) ∧
      (∃ i, r < a i ∨ r < b i) := by
  classical
  have hf := (D.restricted x r).biUnion fun b _ ↦ D.restricted (D.op b x) r
  obtain ⟨m, hm⟩ := ((hf.union (D.restricted x r)).insert (fun _ ↦ r)).bddAbove
  have hh : ∀ i, r ≤ m i := hm (Set.mem_insert _ _)
  have hx (b : J) (hb : ¬ ∃ y, D.op b x = scalarFactorial M r • y) : b ≤ m :=
    hm (Set.mem_insert_of_mem _ (Or.inr hb))
  refine ⟨Fintype.piFinset fun i ↦ Finset.Iic (m i), fun a b h ↦ ?_⟩
  have hn : ¬(a ≤ m ∧ b ≤ m) := by
    intro he
    exact (not_and_or.mpr h) ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (he.1 i),
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (he.2 i)⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra he
    have hb : ¬ ∃ y, D.op b x = scalarFactorial M r • y := by
      rintro ⟨y, hy⟩
      exact he ⟨D.op a y, by rw [hy, map_smul]⟩
    exact hn ⟨hm (Set.mem_insert_of_mem _ (Or.inl (Set.mem_iUnion₂.mpr ⟨b, hb, he⟩))), hx b hb⟩
  · by_contra he
    have ha := hx (a+b) he
    exact hn ⟨fun i ↦ (Nat.le_add_right _ _).trans (ha i), fun i ↦ (Nat.le_add_left _ _).trans (ha i)⟩
  · by_contra! he
    exact hn ⟨fun i ↦ (he i).1.trans (hh i), fun i ↦ (he i).2.trans (hh i)⟩

variable {N' : Type*} [AddCommGroup N'] [Module (𝓞 H) N']

/-- In degree two the difference between the successive transport
and the long edge is a restricted family. -/
theorem discrepancy (e : N ≃ₗ[𝓞 H] N') (x : N) :
    ∃ u : dividedDiffCochains M N' l 2, ∀ ν : Fin 2 → NonzeroMultiIndex l,
      dividedDiffCochainsCoeff M u ν = e (D.op (ν 0).1 (D.op (ν 1).1 x) -
        (∏ i, ramifiedAddCoeff M ((ν 0).1 i) ((ν 1).1 i)) • D.op ((ν 0).1 + (ν 1).1) x) := by
  classical
  obtain ⟨b, hb⟩ := dividedDiffCochainsCoeff_equiv M (N := N') (l := l) (a := 2)
  let f (ν : Fin 2 → NonzeroMultiIndex l) := e (D.op (ν 0).1 (D.op (ν 1).1 x) -
      scale M (ν 0).1 (ν 1).1 • D.op ((ν 0).1 + (ν 1).1) x)
  have hm : f ∈ dividedDiffSubmodule M N' l 2 := by
    rw [mem_dividedDiffSubmodule_iff]
    intro r
    obtain ⟨s, hs⟩ := cutoff M D x r
    let g (ν : Fin 2 → NonzeroMultiIndex l) := ((ν 0).1, (ν 1).1)
    have hg : Function.Injective g := by
      intro p q h
      funext i
      fin_cases i
      · exact Subtype.ext (congrArg Prod.fst h)
      · exact Subtype.ext (congrArg Prod.snd h)
    refine ((s ×ˢ s).finite_toSet.preimage hg.injOn).subset fun ν h ↦ ?_
    by_contra hn
    have hh := mt Finset.mem_product.mpr (show g ν ∉ s ×ˢ s from hn)
    obtain ⟨⟨y,hy⟩, ⟨z,hz⟩, _⟩ := hs _ _ (not_and_or.mp hh)
    apply h
    refine ⟨e (y - scale M (ν 0).1 (ν 1).1 • z), ?_⟩
    unfold f
    rw [hy, hz, smul_comm (scale M _ _), ← smul_sub, map_smul]
  exact ⟨b.symm ⟨_, hm⟩, fun ν ↦ by rw [← hb, b.apply_symm_apply]; rfl⟩

theorem edge_zero (a b : J) (h : a = 0 ∨ b = 0) (x : N) :
    D.op a (D.op b x) = (∏ i, ramifiedAddCoeff M (a i) (b i)) • D.op (a + b) x := by
  have ha : (∏ i, ramifiedAddCoeff M (a i) (b i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    apply mul_right_cancel₀ (scalarFactorial_ne_zero M (a i + b i))
    rcases h with rfl | rfl
    · rw [Pi.zero_apply, ramifiedAddCoeff_spec, Nat.choose_zero_right, Nat.cast_one,
        scalarFactorial_zero, one_mul, one_mul, one_mul, zero_add]
    · rw [Pi.zero_apply, ramifiedAddCoeff_spec, add_zero, Nat.choose_self, Nat.cast_one,
        scalarFactorial_zero, one_mul, mul_one]
  rw [ha, one_smul]
  rcases h with rfl | rfl <;> simp only [D.op_zero, LinearMap.id_apply, zero_add, add_zero]

section Weights

variable {W : Type} [CommRing W] [Algebra (𝓞 H) W] {I : Ideal W} (γ : RamifiedDividedPowers M I)
  {L : Type*} [AddCommGroup L] [Module W L] [Module (𝓞 H) L] [IsScalarTower (𝓞 H) W L]

private def weight (v : Fin l → W) (a : J) : W := ∏ i, γ.dpow (a i) (v i)

private theorem large (v w : Fin l → W) (hv : ∀ i, v i ∈ I) (hw : ∀ i, w i ∈ I)
    (r : ℕ) (hr : γ.factorialFiltration (r+1) = ⊥)
    (a b : J) (h : ∃ i, r+1 < a i ∨ r+1 < b i) (y : L) :
    (weight M γ v a * weight M γ w b) • (scalarFactorial M (r+1) • y) = 0 := by
  have hm (v : Fin l → W) (hv : ∀ i, v i ∈ I) (a : J) (i) (hi : r+1 < a i) :
      weight M γ v a ∈ γ.dpFiltration (r+1) := by
    refine Ideal.prod_mem _ (Finset.mem_univ i) ?_
    apply Ideal.subset_span
    exact ⟨1, fun _ ↦ v i, fun _ ↦ a i, fun _ ↦ hv i,
      by rw [Fin.sum_univ_one]; exact hi.le, by rw [Fin.prod_univ_one]⟩
  have hk : algebraMap (𝓞 H) W (scalarFactorial M (r+1)) *
      (weight M γ v a * weight M γ w b) = 0 := by
    rw [← Ideal.mem_bot, ← hr]
    apply Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨i, hi|hi⟩ := h
    · exact Ideal.mul_mem_right _ _ (hm v hv a i hi)
    · exact Ideal.mul_mem_left _ _ (hm w hw b i hi)
  rw [← IsScalarTower.algebraMap_smul W (scalarFactorial M (r+1)), ← mul_smul, mul_comm, hk, zero_smul]

private def total {ι : Type} {A : Type*} [AddCommMonoid A] (f : ι → A) (x : A) : Prop :=
  ∃ s : Finset ι, (∀ i ∉ s, f i = 0) ∧ x = ∑ i ∈ s, f i

private theorem total_eq {ι : Type} {A : Type*} [AddCommMonoid A]
    {f : ι → A} {x : A} (h : total f x) (s : Finset ι) (hs : ∀ i ∉ s, f i = 0) :
    x = ∑ i ∈ s, f i := by
  obtain ⟨t, ht, hx⟩ := h
  exact hx.trans (Finset.sum_congr_of_eq_on_inter (fun i _ hi ↦ hs i hi)
    (fun i _ hi ↦ ht i hi) (fun _ _ _ ↦ rfl))

private theorem double_sum (v w : Fin l → W) (P : N →ₗ[𝓞 H] L) (Q : N → L) (x : N) (y : L)
    (hv : ∀ b, total (fun a ↦ weight M γ v a • P (D.op a (D.op b x))) (Q (D.op b x)))
    (hw : total (fun b ↦ weight M γ w b • Q (D.op b x)) y)
    (s : Finset (Fin l → ℕ))
    (hs : ∀ a b, (a ∉ s ∨ b ∉ s) →
      (weight M γ v a * weight M γ w b) • P (D.op a (D.op b x)) = 0) :
    y = ∑ a ∈ s, ∑ b ∈ s, (weight M γ v a * weight M γ w b) • P (D.op a (D.op b x)) := by
  have eq (b : J) : weight M γ w b • Q (D.op b x) =
      ∑ a ∈ s, (weight M γ v a * weight M γ w b) • P (D.op a (D.op b x)) := by
    obtain ⟨t, ht, hy⟩ := hv b
    refine total_eq (f := fun a ↦ (weight M γ v a * weight M γ w b) • P (D.op a (D.op b x)))
      ⟨t, ?_, ?_⟩ s (fun a ha ↦ hs a b (Or.inl ha))
    · intro a ha
      dsimp only at ht ⊢
      rw [mul_comm, mul_smul, ht a ha, smul_zero]
    · rw [hy, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only; rw [mul_comm, mul_smul]
  rw [total_eq hw s (fun b hb ↦ (eq b).trans (Finset.sum_eq_zero fun a _ ↦ hs a b (Or.inr hb))),
    Finset.sum_comm (s := s) (t := s)]
  exact Finset.sum_congr rfl (fun b _ ↦ eq b)

private theorem long_sum (v w : Fin l → W) (hv : ∀ i, v i ∈ I) (hw : ∀ i, w i ∈ I)
    (P : N →ₗ[𝓞 H] L) (x : N) (y : L)
    (h : total (fun a ↦ weight M γ (v+w) a • P (D.op a x)) y)
    (s : Finset (Fin l → ℕ))
    (hs : ∀ a b, (a ∉ s ∨ b ∉ s) →
      (weight M γ v a * weight M γ w b) • P (scale M a b • D.op (a+b) x) = 0) :
    y = ∑ a ∈ s, ∑ b ∈ s, (weight M γ v a * weight M γ w b) •
      P (scale M a b • D.op (a+b) x) := by
  let f (a b : J) := (weight M γ v a * weight M γ w b) • P (scale M a b • D.op (a+b) x)
  let g (a : J) := weight M γ (v+w) a • P (D.op a x)
  have he (ν : J) : g ν = ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
      f (fun i ↦ (p i).1) (fun i ↦ (p i).2) := by
    simp only [g, f, weight, Pi.add_apply, γ.dpow_add (hv _) (hw _)]
    rw [Finset.prod_univ_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hν : (fun i ↦ (p i).1) + (fun i ↦ (p i).2) = ν :=
      funext fun i ↦ Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hp i)
    rw [hν, map_smul, ← IsScalarTower.algebraMap_smul W (scale M _ _), ← mul_smul,
      mul_comm _ (algebraMap _ _ _), scale, map_prod, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
  obtain ⟨t, ht, he'⟩ := regroup s s f g (fun a b hn ↦
    ⟨Classical.byContradiction fun ha ↦ hn (hs a b (Or.inl ha)), Classical.byContradiction fun hb ↦ hn (hs a b (Or.inr hb))⟩) he
  exact (total_eq h t ht).trans he'.symm

private theorem reindex (f : J → J → L) (s : Finset (Fin l → ℕ))
    (hs : ∀ a b, (a ∉ s ∨ b ∉ s) → f a b = 0)
    (he : ∀ a b, (a = 0 ∨ b = 0) → f a b = 0)
    (y : L) (hy : total (fun ν : Fin 2 → NonzeroMultiIndex l ↦ f (ν 0).1 (ν 1).1) y) :
    y = ∑ a ∈ s, ∑ b ∈ s, f a b := by
  obtain ⟨t, ht, h⟩ := hy
  rw [h, ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun ν _ _ ↦ ((ν 0).1,(ν 1).1)) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · exact fun ν _ hn ↦ Finset.mem_product.mpr
      ⟨Classical.byContradiction fun h ↦ hn (hs _ _ (Or.inl h)), Classical.byContradiction fun h ↦ hn (hs _ _ (Or.inr h))⟩
  · intro p _ _ q _ _ hp
    funext i
    fin_cases i
    · exact Subtype.ext (congrArg Prod.fst hp)
    · exact Subtype.ext (congrArg Prod.snd hp)
  · rintro ⟨a,b⟩ _ hn
    let ν : Fin 2 → NonzeroMultiIndex l :=
      ![⟨a, fun h ↦ hn (he a b (Or.inl h))⟩, ⟨b, fun h ↦ hn (he a b (Or.inr h))⟩]
    exact ⟨ν, Classical.byContradiction fun hh ↦ hn (ht ν hh), hn, rfl⟩

private theorem triangle (z : Fin 2 → Fin l → W) (hz : ∀ k i, z k i ∈ I)
    (r : ℕ) (hr : γ.factorialFiltration (r+1) = ⊥)
    (e : N ≃ₗ[𝓞 H] N') (P : N' →ₗ[𝓞 H] L) (Q : N → L) (x : N) (y : L)
    (hv : ∀ b, total (fun a ↦ weight M γ (z 0) a • P (e (D.op a (D.op b x)))) (Q (D.op b x)))
    (hw : total (fun b ↦ weight M γ (z 1) b • Q (D.op b x)) y)
    (hl : total (fun a ↦ weight M γ (z 0 + z 1) a • P (e (D.op a x))) y)
    (u : dividedDiffCochains M N' l 2)
    (hu : ∀ ν : Fin 2 → NonzeroMultiIndex l,
      dividedDiffCochainsCoeff M u ν = e (D.op (ν 0).1 (D.op (ν 1).1 x) -
        (∏ i, ramifiedAddCoeff M ((ν 0).1 i) ((ν 1).1 i)) • D.op ((ν 0).1 + (ν 1).1) x))
    (m : L) (hm : total (fun ν : Fin 2 → NonzeroMultiIndex l ↦
      (∏ k, ∏ i, γ.dpow ((ν k).1 i) (z k i)) • P (dividedDiffCochainsCoeff M u ν)) m) :
    m = 0 := by
  obtain ⟨s, hs⟩ := cutoff M D x (r+1)
  let p := P.comp e.toLinearMap
  let f (a b : J) := (weight M γ (z 0) a * weight M γ (z 1) b) • p (D.op a (D.op b x))
  let g (a b : J) := (weight M γ (z 0) a * weight M γ (z 1) b) • p (scale M a b • D.op (a+b) x)
  have hf (a b) (h : a ∉ s ∨ b ∉ s) : f a b = 0 := by
    obtain ⟨⟨u,hu⟩, _, hh⟩ := hs a b h
    unfold f
    rw [hu, map_smul]
    exact large M γ _ _ (hz 0) (hz 1) r hr a b hh _
  have hg (a b) (h : a ∉ s ∨ b ∉ s) : g a b = 0 := by
    obtain ⟨_, ⟨u,hu⟩, hh⟩ := hs a b h
    unfold g
    rw [hu, smul_comm (scale M _ _), map_smul]
    exact large M γ _ _ (hz 0) (hz 1) r hr a b hh _
  have h₁ : y = ∑ a ∈ s, ∑ b ∈ s, f a b := double_sum M D γ _ _ p Q x y hv hw s hf
  have h₂ : y = ∑ a ∈ s, ∑ b ∈ s, g a b := long_sum M D γ _ _ (hz 0) (hz 1) p x y hl s hg
  have hm' : total (fun ν : Fin 2 → NonzeroMultiIndex l ↦
      f (ν 0).1 (ν 1).1 - g (ν 0).1 (ν 1).1) m := by
    simpa only [Fin.prod_univ_two, hu, map_sub, smul_sub, f, g, p, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, weight, scale] using hm
  refine (reindex (fun a b ↦ f a b - g a b) s ?_ ?_ m hm').trans ?_
  · intro a b h
    rw [hf a b h, hg a b h, sub_self]
  · intro a b h
    unfold f g scale
    rw [edge_zero M D a b h, sub_self]
  · simp only [Finset.sum_sub_distrib, ← h₁, ← h₂, sub_self]

end Weights

section Simplicial

variable {X : Over (specB H)} (C : RamifiedCrisCrystal M X)
    (B : SimplexCategory ⥤ (RamifiedCrisObj M X)ᵒᵖ)

local notation "T" => fun (n : ℕ) ↦ Opposite.unop (CategoryTheory.Functor.obj B ⦋n⦌)
local notation "vtx" => fun (n : ℕ) (i : Fin (n+1)) ↦
  CategoryTheory.Functor.map B (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
local notation "res" => ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := 𝓞 H))))

/-- Paper: Complete III.4.2.3.5. Pullback along the three edges identifies
the sum of the discrepancy at this bound with the difference between
two restrictions to the last vertex. -/
theorem triangle_at_level (z : ∀ n, Fin n → Fin l → Γ((T n).T.left, ⊤))
    (hz : ∀ n k i, z n k i ∈ RingHom.ker ((T n).i.app ⊤).hom)
    (v : ∀ n, Fin (n+1) → Fin l → Γ((T n).T.left, ⊤))
    (hv : ∀ {m n} (g : ⦋m⦌ ⟶ ⦋n⦌) k i, (B.map g).unop.t.left.appTop (v m k i) =
      v n (g.toOrderHom k) i)
    (hd : ∀ n k i, z n k i = v n k.succ i - v n k.castSucc i)
    (r : ℕ) (hr : letI : Algebra (𝓞 H) Γ((T 2).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      ((T 2).dpow ⊤).factorialFiltration (r+1) = ⊥)
    (e : N ≃ₗ[𝓞 H] N')
    (p : N' →ₗ[𝓞 H] (res).obj (C.sheaf.obj.obj (Opposite.op (T 0))))
    (h : ∀ y : N, letI := C.modStruct (T 1)
      letI : Algebra (𝓞 H) Γ((T 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      let f := fun ν : Fin l → ℕ ↦ (∏ i, ((T 1).dpow ⊤).dpow (ν i) (z 1 0 i)) •
        C.sheaf.obj.map (vtx 1 0) (p (e (D.op ν y)))
      ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, f ν = 0) ∧
        C.sheaf.obj.map (vtx 1 1) (p (e y)) = ∑ ν ∈ q, f ν)
    (x : N) (u : dividedDiffCochains M N' l 2)
    (hu : ∀ ν : Fin 2 → NonzeroMultiIndex l,
      dividedDiffCochainsCoeff M u ν = e (D.op (ν 0).1 (D.op (ν 1).1 x) -
        (∏ i, ramifiedAddCoeff M ((ν 0).1 i) ((ν 1).1 i)) • D.op ((ν 0).1 + (ν 1).1) x))
    (m : C.sheaf.obj.obj (Opposite.op (T 2)))
    (hm : HasDividedExpansion M C (T 2) (z 2) (fun w ↦ C.sheaf.obj.map (vtx 2 0) (p w)) u m) :
    m = 0 := by
  have h₀ (i) : (B.map (SimplexCategory.δ (2 : Fin 3))).unop.t.left.appTop (z 1 0 i) =
      z 2 0 i := by
    rw [hd, hd, map_sub, hv, hv]
    rfl
  have h₁ (i) : (B.map (SimplexCategory.δ (0 : Fin 3))).unop.t.left.appTop (z 1 0 i) =
      z 2 1 i := by
    rw [hd, hd, map_sub, hv, hv]
    rfl
  have hl (i) : (B.map (SimplexCategory.δ (1 : Fin 3))).unop.t.left.appTop (z 1 0 i) =
      (z 2 0 + z 2 1) i := by
    rw [Pi.add_apply, hd, hd, hd, map_sub, hv, hv]
    change v 2 2 i - v 2 0 i = v 2 1 i - v 2 0 i + (v 2 2 i - v 2 1 i)
    rw [add_comm (v 2 1 i - v 2 0 i), sub_add_sub_cancel]
  let S := T 2
  let L := C.sheaf.obj.obj (Opposite.op S)
  let : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (ULift.{1} (𝓞 H)) Γ(S.T.left, ⊤) :=
    ((overSpecBAlgMap ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := C.modStruct S
  let : Module (𝓞 H) L := Module.compHom L (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
  have : IsScalarTower (𝓞 H) Γ(S.T.left, ⊤) L :=
    ⟨fun b w y ↦ (C.scalarTower S).smul_assoc (ULift.up.{1} b) w y⟩
  let P : N' →ₗ[𝓞 H] L := ((res).map (C.sheaf.obj.map (vtx 2 0))).hom.comp p
  let Q (i : Fin 3) (y : N) := C.sheaf.obj.map (vtx 2 i) (p (e y))
  refine triangle M D (S.dpow ⊤) (z 2) (hz 2) r hr e P (Q 1) x (Q 2 x) ?_ ?_ ?_ u hu m hm
  · intro b
    let y := D.op b x
    exact DividedFaces.pull_transport M C B z hz (SimplexCategory.δ 2) _ h₀
      (p (e y)) (fun a ↦ p (e (D.op a y))) (h y)
  · exact DividedFaces.pull_transport M C B z hz (SimplexCategory.δ 0) _ h₁
      (p (e x)) (fun a ↦ p (e (D.op a x))) (h x)
  · exact DividedFaces.pull_transport M C B z hz (SimplexCategory.δ 1) _ hl
      (p (e x)) (fun a ↦ p (e (D.op a x))) (h x)

end Simplicial

end Masullo.ADIII.TransportCoefficients
