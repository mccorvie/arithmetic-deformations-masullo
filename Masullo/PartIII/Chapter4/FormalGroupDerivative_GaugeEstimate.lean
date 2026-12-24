module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrimeComparison
import Masullo.PartIII.Chapter4.FormalGroupDerivative_GaugeEstimate_Imports

/-! Denominators in a product of directional gauges, Complete, (III.4.1.2.2,6),
pp. 305–306. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux

open CategoryTheory

universe u
variable {S : Type u} [CommRing S]

section Congruences

variable {A B C : ModuleCat.{u} S} {d : S}

/-- Congruence in a module of linear maps, written with a divisible error. -/
@[expose] public def DivCong (d : S) (f g : A ⟶ B) : Prop := ∃ b : A ⟶ B, f - g = d • b

namespace DivCong

variable {f g k : A ⟶ B}

public theorem refl (d : S) (f : A ⟶ B) : DivCong d f f :=
  ⟨0,by rw [sub_self, smul_zero]⟩

public theorem trans (a : DivCong d f g) (b : DivCong d g k) : DivCong d f k := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨x+y,by rw [smul_add, ← hx, ← hy, sub_add_sub_cancel]⟩

public theorem symm (a : DivCong d f g) : DivCong d g f := by
  obtain ⟨x,hx⟩ := a
  exact ⟨-x,by rw [smul_neg, ← hx, neg_sub]⟩

public theorem smul (a : DivCong d f g) (r : S) : DivCong d (r • f) (r • g) := by
  obtain ⟨x,hx⟩ := a
  exact ⟨r • x,by rw [← smul_sub, hx, smul_comm]⟩

public theorem add {f' g' : A ⟶ B} (a : DivCong d f g) (b : DivCong d f' g') :
    DivCong d (f + f') (g + g') := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨x+y,by rw [smul_add, ← hx, ← hy]; abel⟩

public theorem sub {f' g' : A ⟶ B} (a : DivCong d f g) (b : DivCong d f' g') :
    DivCong d (f - f') (g - g') := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨x-y,by rw [smul_sub, ← hx, ← hy]; abel⟩

public theorem pre (a : DivCong d f g) (t : C ⟶ A) : DivCong d (t ≫ f) (t ≫ g) := by
  obtain ⟨x,hx⟩ := a
  exact ⟨t ≫ x, by rw [← Preadditive.comp_sub, hx, Linear.comp_smul]⟩

public theorem post (a : DivCong d f g) (t : B ⟶ C) : DivCong d (f ≫ t) (g ≫ t) := by
  obtain ⟨x,hx⟩ := a
  exact ⟨x ≫ t, by rw [← Preadditive.sub_comp, hx, Linear.smul_comp]⟩

public theorem sum {ι : Type*} (s : Finset ι) {a b : ι → (A ⟶ B)}
    (e : ∀ i ∈ s, DivCong d (a i) (b i)) :
    DivCong d (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact refl _ _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (e i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ e j (Finset.mem_insert_of_mem hj))

public theorem mul_precision {j n : ℕ} (a : DivCong (d ^ (n+1)) f g) :
    DivCong (d ^ (n+j+1)) (d ^ j • f) (d ^ j • g) := by
  obtain ⟨x,hx⟩ := a
  exact ⟨x, by rw [← smul_sub, hx, ← mul_smul, ← pow_add, show j+(n+1) = n+j+1 by omega]⟩

end DivCong
end Congruences

section Operators
variable {A B : ModuleCat.{u} S}
  (Q : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [Q.Additive] [Q.Linear S]
  (h d : S)

/-- The first `n` positive-degree terms of a cleared directional gauge. -/
@[expose] public def gaugeTail (h d : S) (U : ℕ → (A ⟶ A)) (n : ℕ) : A ⟶ A :=
  ∑ j ∈ Finset.range n, h ^ (j+1) • (d ^ (n-(j+1)) • U (j+1))

/-- The coefficient at each positive order `j` has been multiplied by `d^j`. -/
@[expose] public def Expands (N : ℕ) (U : ℕ → (A ⟶ A)) (u : Q.obj A ⟶ Q.obj A) : Prop :=
  ∀ n ≤ N, DivCong (h ^ (n+1)) (d ^ n • u)
    (Q.map (d ^ n • 𝟙 A + gaugeTail h d U n))

private theorem tail_left {x : Q.obj A ⟶ Q.obj B} (n : ℕ) (U : ℕ → (A ⟶ A))
    (F : ℕ → (A ⟶ B))
    (hF : ∀ k < n, DivCong (h ^ (k+1)) (d ^ k • x) (Q.map (F k))) :
    DivCong (h ^ (n+1)) (Q.map (d ^ n • 𝟙 A + gaugeTail h d U n) ≫ x)
      (d ^ n • x + Q.map (∑ j ∈ Finset.range n, h ^ (j+1) • (U (j+1) ≫ F (n-(j+1))))) := by
  rw [Functor.map_add, Functor.map_smul, CategoryTheory.Functor.map_id, Preadditive.add_comp,
    Linear.smul_comp, Category.id_comp, gaugeTail, Functor.map_sum, Preadditive.sum_comp,
    Functor.map_sum]
  apply (DivCong.refl _ _).add
  apply DivCong.sum
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.smul_comp,
    ← Linear.comp_smul, Functor.map_smul, Functor.map_comp]
  have he := ((hF (n-(j+1)) (by omega)).pre (Q.map (U (j+1)))).mul_precision (j := j+1)
  rw [Nat.sub_add_cancel hj] at he
  exact he

private theorem tail_right {x : Q.obj A ⟶ Q.obj B} (n : ℕ) (U : ℕ → (B ⟶ B))
    (F : ℕ → (A ⟶ B))
    (hF : ∀ k ≤ n, DivCong (h ^ (k+1)) (d ^ k • x) (Q.map (F k))) :
    DivCong (h ^ (n+1)) (x ≫ Q.map (d ^ n • 𝟙 B + gaugeTail h d U n))
      (Q.map (F n + ∑ j ∈ Finset.range n, h ^ (j+1) • (F (n-(j+1)) ≫ U (j+1)))) := by
  rw [Functor.map_add, Functor.map_smul, CategoryTheory.Functor.map_id, Preadditive.comp_add,
    Linear.comp_smul, Category.comp_id, gaugeTail, Functor.map_sum, Preadditive.comp_sum,
    Functor.map_add, Functor.map_sum]
  apply (hF n le_rfl).add
  apply DivCong.sum
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Functor.map_smul, Functor.map_smul, Linear.comp_smul, Linear.comp_smul,
    ← Linear.smul_comp, Functor.map_smul, Functor.map_comp]
  have he := ((hF (n-(j+1)) (by omega)).post (Q.map (U (j+1)))).mul_precision (j := j+1)
  rw [Nat.sub_add_cancel hj] at he
  exact he

private theorem commuted {x y : Q.obj A ⟶ Q.obj B} {u : Q.obj A ⟶ Q.obj A}
    {v : Q.obj B ⟶ Q.obj B} {U : ℕ → (A ⟶ A)} {V : ℕ → (B ⟶ B)} {N n : ℕ}
    (hn : n ≤ N) (hu : Expands Q h d N U u) (hv : Expands Q h d N V v)
    (he : u ≫ y = x ≫ v) (F G : ℕ → (A ⟶ B))
    (hF : ∀ k ≤ n, DivCong (h ^ (k+1)) (d ^ k • x) (Q.map (F k)))
    (hG : ∀ k < n, DivCong (h ^ (k+1)) (d ^ k • y) (Q.map (G k))) :
    DivCong (h ^ (n+1)) (d ^ n • y)
      (Q.map (F n + ∑ j ∈ Finset.range n, h ^ (j+1) •
        (F (n-(j+1)) ≫ V (j+1) - U (j+1) ≫ G (n-(j+1))))) := by
  have hl := (tail_left Q h d n U G hG).symm.trans ((hu n hn).symm.post y)
  have hr := ((hv n hn).pre x).trans (tail_right Q h d n V F hF)
  rw [Linear.smul_comp, he, ← Linear.comp_smul] at hl
  simp only [smul_sub, Finset.sum_sub_distrib, ← add_sub_assoc, Functor.map_sub]
  have h₁ := hl.trans hr
  obtain ⟨z,hz⟩ := h₁
  exact ⟨z,by rw [← hz]; abel⟩

end Operators

section Projected

variable {A B C D : ModuleCat.{u} S}
  (Q : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [Q.Additive] [Q.Linear S]
  (F : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [F.Additive] [F.Linear S]
  (h d c : S) (N : ℕ) (P : C ⟶ F.obj A) (T : F.obj B ⟶ D)

/-- At each precision the rational map has an integral numerator. Between
the chosen projections this is congruent to the scaled constant term. -/
@[expose] public def ProjectedBound (x : Q.obj A ⟶ Q.obj B) (z : C ⟶ D) : Prop :=
  ∀ n ≤ N, ∃ f : A ⟶ B, DivCong (h ^ (n+1)) (d ^ n • x) (Q.map f) ∧
    DivCong c (P ≫ F.map f ≫ T) (d ^ n • z)

public theorem projected_base (α : A ⟶ B) :
    ProjectedBound Q F h d c N P T (Q.map α) (P ≫ F.map α ≫ T) := by
  intro n _
  refine ⟨d ^ n • α, ?_, ?_⟩
  · rw [Functor.map_smul]
    exact DivCong.refl _ _
  · rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    exact DivCong.refl _ _

private theorem projected_error {x y : A ⟶ B} {u : A ⟶ A} {v : B ⟶ B}
    {s : S} {z : C ⟶ D}
    (hx : DivCong c (P ≫ F.map x ≫ T) z) (hy : DivCong c (P ≫ F.map y ≫ T) z)
    (hu : DivCong c (P ≫ F.map u) (s • P)) (hv : DivCong c (F.map v ≫ T) (s • T)) :
    DivCong c (P ≫ F.map (x ≫ v - u ≫ y) ≫ T) 0 := by
  have h₁ := hv.pre (P ≫ F.map x)
  have h₂ := hu.post (F.map y ≫ T)
  rw [Category.assoc, Linear.comp_smul, Category.assoc] at h₁
  rw [Category.assoc, Linear.smul_comp] at h₂
  have he := (h₁.trans (hx.smul s)).sub (h₂.trans (hy.smul s))
  rw [sub_self] at he
  rw [Functor.map_sub, Functor.map_comp, Functor.map_comp, Preadditive.sub_comp,
    Preadditive.comp_sub, Category.assoc, Category.assoc]
  exact he

private theorem choices {α : Type*} [Zero α] (D : ℕ → Prop) (R : ℕ → α → Prop)
    (h : ∀ k, D k → ∃ x, R k x) : ∃ f : ℕ → α, ∀ k, D k → R k (f k) := by
  classical
  have hh (k : ℕ) : ∃ x, D k → R k x := by
    by_cases e : D k
    · exact (h k e).imp fun _ g _ ↦ g
    · exact ⟨0,fun d ↦ (e d).elim⟩
  exact Classical.axiomOfChoice hh

/-- Paper: Complete (III.4.1.2.6), p. 306. When one more pair of directional
gauges is conjugated across the comparison, the common scalar coefficient
cancels between the projected terms. The numerator bound is unchanged. -/
public theorem projected_step {x y : Q.obj A ⟶ Q.obj B} {z : C ⟶ D}
    {u : Q.obj A ⟶ Q.obj A} {v : Q.obj B ⟶ Q.obj B}
    {U : ℕ → (A ⟶ A)} {V : ℕ → (B ⟶ B)}
    (hx : ProjectedBound Q F h d c N P T x z)
    (hu : Expands Q h d N U u) (hv : Expands Q h d N V v)
    (hs : ∀ j, 0 < j → j ≤ N → ∃ s : S,
      DivCong c (P ≫ F.map (U j)) (s • P) ∧ DivCong c (F.map (V j) ≫ T) (s • T))
    (he : u ≫ y = x ≫ v) : ProjectedBound Q F h d c N P T y z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    obtain ⟨f,hf⟩ := choices (fun k ↦ k ≤ N) _ hx
    obtain ⟨g,hg⟩ := choices (fun k ↦ k < n) _
      (fun k hk ↦ ih k hk (le_trans (le_of_lt hk) hn))
    refine ⟨_,commuted Q h d hn hu hv he f g
      (fun k hk ↦ (hf k (hk.trans hn)).1) (fun k hk ↦ (hg k hk).1),?_⟩
    rw [Functor.map_add, Functor.map_sum, Preadditive.add_comp, Preadditive.sum_comp,
      Preadditive.comp_add, Preadditive.comp_sum]
    have hz (j : ℕ) (hj : j ∈ Finset.range n) :
        DivCong c (P ≫ F.map (h ^ (j+1) •
          (f (n-(j+1)) ≫ V (j+1) - U (j+1) ≫ g (n-(j+1)))) ≫ T) 0 := by
      rw [Finset.mem_range] at hj
      obtain ⟨s,h₁,h₂⟩ := hs (j+1) (by omega) (by omega)
      have hr := projected_error F c P T (hf (n-(j+1)) (by omega)).2
        (hg (n-(j+1)) (by omega)).2 h₁ h₂
      rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      simpa only [smul_zero] using hr.smul (h ^ (j+1))
    simpa only [Finset.sum_const_zero, add_zero] using
      (hf n hn).2.add (DivCong.sum (Finset.range n) hz)

end Projected

section Denominators

local notation "Pr" => {p : ℕ // p.Prime}

/-- At order `j` we need all factorial denominators up to `(j+1)!`. -/
@[expose] public def Clears (N D : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ N → (j+1).factorial ∣ D ^ j

private theorem denominators (p : Pr) (a : ℕ) :
    ∃ D b N : ℕ, D ≠ 0 ∧ b.Coprime p.val ∧ N+1 = max (a+1) (p.val-1) ∧
      Clears N D ∧ D ^ N ∣ p.val ^ a * b := by
  have hp := p.property
  have hp2 := hp.two_le
  have : Fact (Nat.Prime p.val) := ⟨hp⟩
  by_cases h : a+1 < p.val
  · let N := p.val-2
    let D := (N+1).factorial
    have hd : D.Coprime p.val := (hp.coprime_factorial_of_lt (show N+1 < p.val by
      dsimp only [N]; omega)).symm
    refine ⟨D,D^N,N,Nat.factorial_ne_zero _,hd.pow_left _,by dsimp only [N]; omega,?_,
      dvd_mul_left _ _⟩
    intro j hj hj'
    exact (Nat.factorial_dvd_factorial (Nat.succ_le_succ hj')).trans
      (dvd_pow_self D (by omega : j ≠ 0))
  obtain ⟨e,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero (a+1))
    p.val hp.ne_one
  have hb0 : b ≠ 0 := fun eq ↦ hb (by rw [eq]; exact dvd_zero _)
  refine ⟨p.val*b,b^a,a,mul_ne_zero hp.ne_zero hb0,
    (hp.coprime_iff_not_dvd.mpr hb).symm.pow_left _,by omega,?_,by rw [mul_pow]⟩
  intro j hj hj'
  obtain ⟨k,r,hr,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero (j+1))
    p.val hp.ne_one
  have hf : FiniteMultiplicity p.val (j+1).factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos _⟩
  have hkj := hf.le_multiplicity_of_pow_dvd (show p.val^k ∣ (j+1).factorial by
    rw [hk]; exact dvd_mul_right _ _)
  have hlt := multiplicity_factorial_lt_of_ne_zero p.val (n := j+1) (by omega)
  have hrd : r ∣ p.val^e*b := by
    rw [← he]
    apply dvd_trans _ (Nat.factorial_dvd_factorial (Nat.succ_le_succ hj'))
    rw [hk]
    exact dvd_mul_left _ _
  have hrb := ((hp.coprime_iff_not_dvd.mpr hr).pow_left e).symm.dvd_of_dvd_mul_left hrd
  rw [hk, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hrb.trans (dvd_pow_self b (by omega)))

variable {A B : ModuleCat.{u} S}

private theorem numerator (h : S) (n m : ℕ)
    (x : (parameterRationalModules S h).obj A ⟶ (parameterRationalModules S h).obj B)
    (f : A ⟶ B)
    (hx : DivCong (h ^ n) ((m : S) • x) ((parameterRationalModules S h).map f)) :
    HasNumerator h n ((parameterRationalUnit S h).app A ≫ x) m f := by
  rw [HasNumerator, SModEq.sub_mem, mem_principal_pow]
  have hh := hx.pre ((parameterRationalUnit S h).app A)
  rw [Linear.comp_smul, ← NatTrans.naturality, Functor.id_map] at hh
  exact hh

private theorem divide_projected (p : Pr) {a m b : ℕ} (hb : b.Coprime p.val)
    (hm : m ∣ p.val^a * b) {f g : A ⟶ (primeFunctor S p).obj B}
    (he : DivCong ((p.val : S) ^ a) f ((m : S) • g)) :
    ∃ y : A ⟶ (primeFunctor S p).obj B, f = (m : S) • y := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨z,hz⟩ := prime_coprime_div p hb x
  obtain ⟨w,hw⟩ := hm
  refine ⟨(w : S) • z + g, ?_⟩
  rw [smul_add, ← sub_eq_iff_eq_add, hx, hz, ← mul_smul, ← mul_smul, ← Nat.cast_pow,
    ← Nat.cast_mul, hw, Nat.cast_mul]

end Denominators

section Products
variable {A B C E : ModuleCat.{u} S}
  (Q : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [Q.Additive] [Q.Linear S]
  (F : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [F.Additive] [F.Linear S]
  (h c : S) (D N : ℕ) {k : ℕ} (P : C ⟶ F.obj A) (T : F.obj B ⟶ E)

/-- The integral coefficient of a gauge after clearing denominators.
Writing the factor `D^j/r` this way exhibits the falling factorial. -/
@[expose] public def clearedSlot (W : ℕ → ℕ → (A ⟶ A)) (j : ℕ) : A ⟶ A :=
  ∑ r ∈ Finset.Icc 1 (j+1), ((D ^ j / r.factorial : ℕ) : S) •
    (((r-1).factorial : S) • W j r)

/-- Successive directional gauges in the slots of a form, with the
coefficient formula up to a given precision. -/
@[expose] public def SlotProduct (W : Fin k → ℕ → ℕ → (A ⟶ A))
    (G : Finset (Fin k) → (Q.obj A ≅ Q.obj A)) : Prop :=
  G ∅ = Iso.refl _ ∧ ∀ s i, i ∉ s → ∃ u : Q.obj A ⟶ Q.obj A,
    (G (insert i s)).hom = (G s).hom ≫ u ∧
    Expands Q h (D : S) N (clearedSlot D (W i)) u

private theorem scalar_pair {U : ℕ → ℕ → (A ⟶ A)} {V : ℕ → ℕ → (B ⟶ B)}
    (b : ℕ → ℕ → S)
    (hu : ∀ j r, 0 < r → r ≤ j+1 →
      DivCong c (((r-1).factorial : S) • (P ≫ F.map (U j r))) (b j r • P))
    (hv : ∀ j r, 0 < r → r ≤ j+1 →
      DivCong c (((r-1).factorial : S) • (F.map (V j r) ≫ T)) (b j r • T))
    (j : ℕ) : ∃ s : S, DivCong c (P ≫ F.map (clearedSlot D U j)) (s • P) ∧
        DivCong c (F.map (clearedSlot D V j) ≫ T) (s • T) := by
  refine ⟨∑ r ∈ Finset.Icc 1 (j+1), ((D ^ j / r.factorial : ℕ) : S) * b j r, ?_, ?_⟩
  · rw [clearedSlot, Functor.map_sum, Preadditive.comp_sum, Finset.sum_smul]
    apply DivCong.sum
    intro r hr
    rw [Functor.map_smul, Functor.map_smul, Linear.comp_smul, Linear.comp_smul, mul_smul]
    exact (hu j r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).smul _
  · rw [clearedSlot, Functor.map_sum, Preadditive.sum_comp, Finset.sum_smul]
    apply DivCong.sum
    intro r hr
    rw [Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.smul_comp, mul_smul]
    exact (hv j r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).smul _

private theorem projected_product {U : Fin k → ℕ → ℕ → (A ⟶ A)}
    {V : Fin k → ℕ → ℕ → (B ⟶ B)}
    (b : ℕ → ℕ → S)
    (hu : ∀ l j r, 0 < r → r ≤ j+1 →
      DivCong c (((r-1).factorial : S) • (P ≫ F.map (U l j r))) (b j r • P))
    (hv : ∀ l j r, 0 < r → r ≤ j+1 →
      DivCong c (((r-1).factorial : S) • (F.map (V l j r) ≫ T)) (b j r • T))
    {G : Finset (Fin k) → (Q.obj A ≅ Q.obj A)} {H : Finset (Fin k) → (Q.obj B ≅ Q.obj B)}
    (hg : SlotProduct Q h D N U G) (hh : SlotProduct Q h D N V H) (α : A ⟶ B)
    (s : Finset (Fin k)) :
    ProjectedBound Q F h (D : S) c N P T ((G s).inv ≫ Q.map α ≫ (H s).hom)
      (P ≫ F.map α ≫ T) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [hg.1, hh.1, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    exact projected_base Q F h D c N P T α
  | insert i s hi ih =>
    obtain ⟨u,he,hex⟩ := hg.2 s i hi
    obtain ⟨v,he',hex'⟩ := hh.2 s i hi
    apply projected_step Q F h D c N P T ih hex hex'
      (fun j _ _ ↦ scalar_pair F c D P T b (hu i) (hv i) j)
    apply (cancel_epi (G s).hom).mp
    rw [← Category.assoc, ← he, he']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Products

section Numerator

local notation "Pr" => {p : ℕ // p.Prime}
variable {X Y A B : ModuleCat.{u} S} {k : ℕ}
  (Q : ModuleCat.{u} S ⥤ ModuleCat.{u} S)
  (h : S) (e : X ⟶ A) (e' : B ⟶ Y)
  (U : Fin k → ℕ → ℕ → (A ⟶ A)) (V : Fin k → ℕ → ℕ → (B ⟶ B))

/-- A rational comparison in degree `k` is a change of coordinates around
a coefficientwise integral map, with one directional gauge per form slot. -/
@[expose] public def GaugePresentation (x : Q.obj X ⟶ Q.obj Y) : Prop :=
  ∀ D N : ℕ, Clears N D → ∃ (α : A ⟶ B) (G : Finset (Fin k) → (Q.obj A ≅ Q.obj A))
    (H : Finset (Fin k) → (Q.obj B ≅ Q.obj B)),
    SlotProduct Q h D N U G ∧ SlotProduct Q h D N V H ∧
    x = Q.map e ≫ ((G Finset.univ).inv ≫ Q.map α ≫ (H Finset.univ).hom) ≫ Q.map e'

variable (p : Pr) (a : ℕ)
local notation "F" => primeFunctor S p
local notation "Qh" => parameterRationalModules S h

/-- Paper: Complete (III.4.1.2.6), p. 306. Conjugation by all form slots
leaves an integral matrix between the projected terms up to the required
order. This uses only the two scalar congruences for the weighted Taylor
operators and the rational formula, independently of the differentials. -/
public theorem projected_numerator (P : (F).obj X ⟶ (F).obj X)
    (T : (F).obj Y ⟶ (F).obj Y) (b : ℕ → ℕ → S)
    (hu : ∀ l j r, 0 < r → r ≤ j+1 → DivCong ((p.val : S)^a)
      (((r-1).factorial : S) • ((P ≫ (F).map e) ≫ (F).map (U l j r)))
      (b j r • (P ≫ (F).map e)))
    (hv : ∀ l j r, 0 < r → r ≤ j+1 → DivCong ((p.val : S)^a)
      (((r-1).factorial : S) • ((F).map (V l j r) ≫ (F).map e' ≫ T))
      (b j r • ((F).map e' ≫ T)))
    (x : (Qh).obj X ⟶ (Qh).obj Y)
    (hx : GaugePresentation (Qh) h e e' U V x) :
    ∃ (m : ℕ) (f : X ⟶ Y), m ≠ 0 ∧
      HasNumerator h (max (a+1) (p.val-1)) ((parameterRationalUnit S h).app X ≫ x) m f ∧
      ∃ g : (F).obj X ⟶ (F).obj Y, P ≫ (F).map f ≫ T = (m : S) • g := by
  have := parameterRational_linear h
  obtain ⟨D,q,N,hd,hq,hn,hc,hdiv⟩ := denominators p a
  obtain ⟨α,G,H,hg,hh,he⟩ := hx D N hc
  obtain ⟨f,hf,hp⟩ := projected_product (Qh) (F) h ((p.val : S)^a) D N
    (P ≫ (F).map e) ((F).map e' ≫ T) b hu hv hg hh α Finset.univ N le_rfl
  refine ⟨D^N,e ≫ f ≫ e',pow_ne_zero N hd,?_,?_⟩
  · apply numerator
    rw [← hn, he, Nat.cast_pow, Functor.map_comp, Functor.map_comp]
    have h₁ := (hf.post ((Qh).map e')).pre ((Qh).map e)
    rw [Linear.smul_comp, Linear.comp_smul] at h₁
    exact h₁
  · rw [Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc] at hp ⊢
    rw [← Nat.cast_pow D] at hp
    exact divide_projected p hq hdiv hp

end Numerator

end Masullo.ADIII.FormalGroupDerivativeAux
