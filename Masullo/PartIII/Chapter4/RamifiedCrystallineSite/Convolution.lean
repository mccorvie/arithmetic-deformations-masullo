module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Operators

/-! Complete III.4.2.3.5. Multiplication of restricted expansions in divided powers. -/

public section

noncomputable section

namespace Masullo.ADIII.TransportCoefficients

open NumberField AlgebraicGeometry CategoryTheory Opposite

variable {l : ℕ}

/-- Regroup a finite rectangular sum by total multi-index. -/
theorem regroup {L : Type*} [AddCommMonoid L] (s t : Finset (Fin l → ℕ))
    (f : (Fin l → ℕ) → (Fin l → ℕ) → L) (g : (Fin l → ℕ) → L)
    (hf : ∀ a b, f a b ≠ 0 → a ∈ s ∧ b ∈ t)
    (hg : ∀ ν, g ν = ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
      f (fun i ↦ (p i).1) (fun i ↦ (p i).2)) :
    ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, g ν = 0) ∧
      (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ ν ∈ q, g ν := by
  classical
  let add := fun p : (Fin l → ℕ) × (Fin l → ℕ) ↦ p.1 + p.2
  let q := (s ×ˢ t).image add
  have ha (ν : Fin l → ℕ) (p : Fin l → ℕ × ℕ)
      (hp : p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i))) :
      (fun i ↦ (p i).1) + (fun i ↦ (p i).2) = ν :=
    funext fun i ↦ Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hp i)
  refine ⟨q, ?_, ?_⟩
  · intro ν hν
    rw [hg]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_contra h
    exact hν (Finset.mem_image.mpr ⟨((fun i ↦ (p i).1), fun i ↦ (p i).2), Finset.mem_product.mpr (hf _ _ h), ha ν p hp⟩)
  simp only [hg]
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨add p, fun i ↦ (p.1 i, p.2 i)⟩) ?_ ?_ ?_ ?_
  · exact fun p hp _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem add hp,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_antidiagonal.mpr rfl⟩
  · intro p _ _ q _ _ h
    have he := congrArg Sigma.snd h
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun he i))
      (funext fun i ↦ congrArg Prod.snd (congrFun he i))
  · rintro ⟨ν, p⟩ hp h
    exact ⟨((fun i ↦ (p i).1), fun i ↦ (p i).2), Finset.mem_product.mpr (hf _ _ h), h,
      congrArg (fun v ↦ Sigma.mk (β := fun _ : Fin l → ℕ ↦ Fin l → ℕ × ℕ) v p)
        (ha ν p (Finset.mem_sigma.mp hp).2)⟩
  · exact fun _ _ _ ↦ rfl

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {N : Type*} [AddCommGroup N] [Module (𝓞 H) N]
    {R : Type} [CommRing R] [Algebra (𝓞 H) R] [Module R N] [IsScalarTower (𝓞 H) R N]
    (C : TransportCoefficients M R l) (D : TransportCoefficients M N l)

/-- The coefficient obtained by multiplying two restricted series. -/
@[expose] def convolution (b : R) (x : N) (ν : Fin l → ℕ) : N :=
  ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
    (∏ i, ramifiedMulCoeff M (p i).1 (p i).2) •
      (C.op (fun i ↦ (p i).1) b • D.op (fun i ↦ (p i).2) x)

theorem convolution_zero (b : R) (x : N) : convolution M C D b x 0 = b • x := by
  have h : ramifiedMulCoeff M 0 0 = 1 := by
    simpa only [Nat.zero_add, scalarFactorial_zero, mul_one] using ramifiedMulCoeff_spec M 0 0
  let p : Fin l → ℕ × ℕ := fun _ ↦ (0, 0)
  rw [convolution, Finset.sum_eq_single p]
  · simp only [p, h, Finset.prod_const_one, show (fun _ : Fin l ↦ (0 : ℕ)) = 0 from rfl,
      C.op_zero, D.op_zero, LinearMap.id_apply, one_smul]
  · intro q hq ne
    apply False.elim ∘ ne
    funext i
    have hi : (q i).1 + (q i).2 = 0 := Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hq i)
    exact Prod.ext (Nat.eq_zero_of_add_eq_zero_right hi) (Nat.eq_zero_of_add_eq_zero_left hi)
  · exact fun hn ↦ False.elim (hn (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_antidiagonal.mpr rfl))

theorem convolution_restricted (b : R) (x : N) (r : ℕ) :
    {ν | ¬ ∃ y, convolution M C D b x ν = scalarFactorial M r • y}.Finite := by
  classical
  refine (((C.restricted b r).prod (D.restricted x r)).image (fun p ↦ p.1 + p.2)).subset ?_
  intro ν hν
  by_contra hn
  apply hν
  let s := Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i))
  have h (p : s) : ∃ y, C.op (fun i ↦ (p.val i).1) b • D.op (fun i ↦ (p.val i).2) x =
      scalarFactorial M r • y := by
    by_cases hh : ∃ y, C.op (fun i ↦ (p.val i).1) b = scalarFactorial M r • y
    · obtain ⟨y, hy⟩ := hh
      exact ⟨y • D.op (fun i ↦ (p.val i).2) x, by rw [hy, smul_assoc]⟩
    have hd : ∃ y, D.op (fun i ↦ (p.val i).2) x = scalarFactorial M r • y := by
      by_contra h
      exact hn ⟨((fun i ↦ (p.val i).1), fun i ↦ (p.val i).2), ⟨hh, h⟩,
        funext fun i ↦ Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp p.property i)⟩
    obtain ⟨y, hy⟩ := hd
    exact ⟨C.op (fun i ↦ (p.val i).1) b • y, by rw [hy, smul_comm]⟩
  choose y hy using h
  refine ⟨∑ p : s, (∏ i, ramifiedMulCoeff M (p.val i).1 (p.val i).2) • y p, ?_⟩
  rw [convolution, ← Finset.sum_attach, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hy p, smul_comm]

section Evaluation

variable {W : Type} [CommRing W] [Algebra (𝓞 H) W] {I : Ideal W} (γ : RamifiedDividedPowers M I)
    {L : Type*} [AddCommGroup L] [Module W L] [Module (𝓞 H) L] [IsScalarTower (𝓞 H) W L]

theorem convolution_expansion (z : Fin l → W) (hz : ∀ i, z i ∈ I)
    (Q : R → W) (P : N →ₗ[𝓞 H] L) (hP : ∀ b x, P (b • x) = Q b • P x)
    (b : R) (x : N) (w : W) (y : L)
    (hw : let f := fun ν : Fin l → ℕ ↦ (∏ i, γ.dpow (ν i) (z i)) * Q (C.op ν b)
      ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, f ν = 0) ∧ w = ∑ ν ∈ s, f ν)
    (hy : let f := fun ν : Fin l → ℕ ↦ (∏ i, γ.dpow (ν i) (z i)) • P (D.op ν x)
      ∃ t : Finset (Fin l → ℕ), (∀ ν ∉ t, f ν = 0) ∧ y = ∑ ν ∈ t, f ν) :
    let f := fun ν : Fin l → ℕ ↦ (∏ i, γ.dpow (ν i) (z i)) • P (convolution M C D b x ν)
    ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, f ν = 0) ∧ w • y = ∑ ν ∈ q, f ν := by
  intro f
  obtain ⟨s, hs, hw⟩ := hw
  obtain ⟨t, ht, hy⟩ := hy
  rw [hw, hy, Finset.sum_smul]
  dsimp only at hs ht
  simp only [Finset.smul_sum]
  apply regroup
  · intro a b h
    exact ⟨Classical.byContradiction fun ha ↦ h (by rw [hs a ha, zero_smul]),
      Classical.byContradiction fun hb ↦ h (by rw [ht b hb, smul_zero])⟩
  · intro ν
    simp only [f, convolution, map_sum, map_smul, Finset.smul_sum, hP]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have he : (∏ i, γ.dpow ((p i).1) (z i)) * (∏ i, γ.dpow ((p i).2) (z i)) =
        algebraMap (𝓞 H) W (∏ i, ramifiedMulCoeff M (p i).1 (p i).2) *
          ∏ i, γ.dpow (ν i) (z i) := by
      rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [γ.mul_dpow (hz i), Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hp i)]
    rw [← IsScalarTower.algebraMap_smul W (∏ i, ramifiedMulCoeff M (p i).1 (p i).2),
      ← mul_smul, mul_comm, ← he, ← mul_smul, ← mul_smul,
      mul_right_comm]

end Evaluation

section Uniqueness

variable {N' : Type*} [AddCommGroup N'] [Module (𝓞 H) N']

/-- The nonconstant part of the difference of two restricted expansions. -/
theorem difference (e : N ≃ₗ[𝓞 H] N') (u v : (Fin l → ℕ) → N)
    (hu : ∀ r, {ν | ¬ ∃ y, u ν = scalarFactorial M r • y}.Finite)
    (hv : ∀ r, {ν | ¬ ∃ y, v ν = scalarFactorial M r • y}.Finite) :
    ∃ d : dividedDiffCochains M N' l 1, ∀ ν : Fin 1 → NonzeroMultiIndex l,
      dividedDiffCochainsCoeff M d ν = e (u (ν 0).1 - v (ν 0).1) := by
  obtain ⟨b, hb⟩ := dividedDiffCochainsCoeff_equiv M (N := N') (l := l) (a := 1)
  let f := fun ν : Fin 1 → NonzeroMultiIndex l ↦ (ν 0).1
  have hf : Function.Injective f := by
    intro p q h
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext h
  have hm : (fun ν ↦ e (u (f ν) - v (f ν))) ∈ dividedDiffSubmodule M N' l 1 := by
    rw [mem_dividedDiffSubmodule_iff]
    intro r
    refine (((hu r).union (hv r)).preimage hf.injOn).subset fun ν h ↦ ?_
    by_contra hn
    have he : (∃ y, u (f ν) = scalarFactorial M r • y) ∧
        ∃ y, v (f ν) = scalarFactorial M r • y := by
      simpa only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] using hn
    obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := he
    exact h ⟨e (x-y), by rw [hx, hy, ← smul_sub, map_smul]⟩
  exact ⟨b.symm ⟨_, hm⟩, fun ν ↦ by rw [← hb, b.apply_symm_apply]⟩

private theorem support_difference {L : Type*} [AddCommGroup L] (u v : (Fin l → ℕ) → L)
    (h₀ : u 0 = v 0) (s t : Finset (Fin l → ℕ))
    (hs : ∀ ν ∉ s, u ν = 0) (ht : ∀ ν ∉ t, v ν = 0) (h : ∑ ν ∈ s, u ν = ∑ ν ∈ t, v ν)
    (q : Finset (Fin 1 → NonzeroMultiIndex l))
    (hq : ∀ ν ∉ q, u (ν 0).1 - v (ν 0).1 = 0) :
    (∑ ν ∈ q, (u (ν 0).1 - v (ν 0).1)) = 0 := by
  classical
  have he : ∑ ν ∈ s ∪ t, (u ν - v ν) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ hs i hi),
      ← Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ ht i hi), h, sub_self]
  refine Eq.trans ?_ he
  refine Finset.sum_bij_ne_zero (fun ν _ _ ↦ (ν 0).1) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro ν _ hv
    by_contra hn
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt Finset.mem_union.mpr hn)
    exact hv (by rw [hs _ h₁, ht _ h₂, sub_zero])
  · intro p _ _ q _ _ hp
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext hp
  · intro ν _ hn
    have hν : ν ≠ 0 := fun hh ↦ hn (by rw [hh, h₀, sub_self])
    let w : Fin 1 → NonzeroMultiIndex l := fun _ ↦ ⟨ν, hν⟩
    exact ⟨w, Classical.byContradiction fun hh ↦ hn (hq w hh), hn, rfl⟩

/-- Equal expansions with the same constant coefficient have zero normalized difference. -/
theorem difference_zero {W : Type} [CommRing W] [Algebra (𝓞 H) W]
    {I : Ideal W} (γ : RamifiedDividedPowers M I) {L : Type*} [AddCommGroup L] [Module W L]
    (z : Fin 1 → Fin l → W) (P : N' → L) (hp : ∀ x y, P (x - y) = P x - P y)
    (e : N ≃ₗ[𝓞 H] N') (u v : (Fin l → ℕ) → N) (h₀ : u 0 = v 0)
    (d : dividedDiffCochains M N' l 1)
    (hd : ∀ ν : Fin 1 → NonzeroMultiIndex l,
      dividedDiffCochainsCoeff M d ν = e (u (ν 0).1 - v (ν 0).1))
    (x y : L)
    (hu : let f := fun ν : Fin l → ℕ ↦ (∏ i, γ.dpow (ν i) (z 0 i)) • P (e (u ν))
      ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, f ν = 0) ∧ x = ∑ ν ∈ s, f ν)
    (hv : let f := fun ν : Fin l → ℕ ↦ (∏ i, γ.dpow (ν i) (z 0 i)) • P (e (v ν))
      ∃ t : Finset (Fin l → ℕ), (∀ ν ∉ t, f ν = 0) ∧ x = ∑ ν ∈ t, f ν)
    (hy : let f := fun ν : Fin 1 → NonzeroMultiIndex l ↦
        (∏ k, ∏ i, γ.dpow ((ν k).1 i) (z k i)) • P (dividedDiffCochainsCoeff M d ν)
      ∃ q : Finset (Fin 1 → NonzeroMultiIndex l), (∀ ν ∉ q, f ν = 0) ∧ y = ∑ ν ∈ q, f ν) :
    y = 0 := by
  obtain ⟨s, hs, hx⟩ := hu
  obtain ⟨t, ht, hx'⟩ := hv
  obtain ⟨q, hq, hy⟩ := hy
  simp only [Fin.prod_univ_one, hd, map_sub, hp, smul_sub] at hy hq
  exact hy.trans (support_difference _ _ (by rw [h₀]) s t hs ht (hx.symm.trans hx') q hq)

/-- Paper: Complete III.4.2.3.5. At one bound, the expansion of a scalar
multiple agrees with the product of the two expansions. Thus their
normalized difference vanishes at this bound. -/
theorem product_at_level {X : Over (specB H)} (A : RamifiedCrisCrystal M X)
    (T S : RamifiedCrisObj M X) (v : Fin 2 → (S ⟶ T))
    (z : Fin 1 → Fin l → Γ(S.T.left, ⊤))
    (hz : ∀ i, z 0 i ∈ RingHom.ker (S.i.app ⊤).hom)
    (e : N ≃ₗ[𝓞 H] N') (q : R → Γ(T.T.left, ⊤)) (p : N' → A.sheaf.obj.obj (Opposite.op T))
    (hadd : ∀ x y, p (x + y) = p x + p y)
    (hlin : ∀ (a : 𝓞 H) x, p (a • x) = ULift.up.{1} a • p x)
    (hp : ∀ b x, p (e (b • x)) = (A.modStruct T).smul (q b) (p (e x)))
    (b : R) (x : N)
    (hc : letI : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      let f := fun ν : Fin l → ℕ ↦ (∏ i, (S.dpow ⊤).dpow (ν i) (z 0 i)) *
        (v 0).t.left.appTop (q (C.op ν b))
      ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, f ν = 0) ∧
        (v 1).t.left.appTop (q b) = ∑ ν ∈ s, f ν)
    (hd : ∀ y, letI := A.modStruct S
      letI : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      let f := fun ν : Fin l → ℕ ↦ (∏ i, (S.dpow ⊤).dpow (ν i) (z 0 i)) •
        A.sheaf.obj.map (v 0).op (p (e (D.op ν y)))
      ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, f ν = 0) ∧
        A.sheaf.obj.map (v 1).op (p (e y)) = ∑ ν ∈ s, f ν)
    (d : dividedDiffCochains M N' l 1)
    (hd' : ∀ ν : Fin 1 → NonzeroMultiIndex l, dividedDiffCochainsCoeff M d ν =
      e (D.op (ν 0).1 (b • x) - convolution M C D b x (ν 0).1))
    (y : A.sheaf.obj.obj (Opposite.op S))
    (hy : HasDividedExpansion M A S z (fun w ↦ A.sheaf.obj.map (v 0).op (p w)) d y) :
    y = 0 := by
  let L := A.sheaf.obj.obj (Opposite.op S)
  let : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (ULift.{1} (𝓞 H)) Γ(S.T.left, ⊤) :=
    ((overSpecBAlgMap ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := A.modStruct S
  let : Module (𝓞 H) L := Module.compHom L (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
  have : IsScalarTower (𝓞 H) Γ(S.T.left, ⊤) L :=
    ⟨fun b w y ↦ (A.scalarTower S).smul_assoc (ULift.up.{1} b) w y⟩
  let P : N' →ₗ[𝓞 H] L :=
    { toFun w := A.sheaf.obj.map (v 0).op (p w)
      map_add' w w' := by rw [hadd, map_add]
      map_smul' a w := by rw [hlin, map_smul]; rfl }
  have Hs (k) (b : R) (x : N) : A.sheaf.obj.map (v k).op (p (e (b • x))) =
      (v k).t.left.appTop (q b) • A.sheaf.obj.map (v k).op (p (e x)) := by
    rw [hp]
    exact A.map_smul _ _ _
  refine difference_zero M (S.dpow ⊤) z P (map_sub P) e (fun ν ↦ D.op ν (b • x))
    (convolution M C D b x) ?_ d hd' _ y (hd (b • x)) ?_ hy
  · rw [D.op_zero, LinearMap.id_apply, convolution_zero]
  · rw [Hs]
    exact convolution_expansion M C D (S.dpow ⊤) _ hz (fun b ↦ (v 0).t.left.appTop (q b))
      (P.comp e.toLinearMap) (Hs 0) b x _ _ hc (hd x)

end Uniqueness

end Masullo.ADIII.TransportCoefficients
