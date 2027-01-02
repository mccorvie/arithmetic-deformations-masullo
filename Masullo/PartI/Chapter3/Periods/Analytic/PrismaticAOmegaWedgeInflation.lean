module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaWedgeExtension

/-!
# Inflation and the comparison to the Koszul complex

Paper: Complete, I.3.5.3.1, p. 102. The generators of the larger group
project to the original generators followed by identity elements. Work
at each step in the homogeneous cochain resolution so that the comparison
is for the given cochain map, including its signs.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison
open CategoryTheory PeriodChart TopRep

namespace Inflation
variable {k G H : Type} [CommRing k] [TopologicalSpace k]
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  {d m : ℕ} {X : TopRep.{0} k G} {Y : TopRep.{0} k H}
  (π : H →* G) (f : X.V →ₗ[k] Y.V)
local notation "ι₀" => Fin.castLEOrderEmb (Nat.le_add_right d m)
local notation "R" b:max => TopRep.V (resolutionX X b)
local notation "T" b:max => TopRep.V (resolutionX Y b)

/-- Equality after applying the coefficient map and pulling the arguments
back along the group homomorphism. -/
def values (n : ℕ) : AddSubgroup (R n × T n) where
  carrier := {z | ∀ t : Fin n → H, resolutionEval Y n z.2 t =
    f (resolutionEval X n z.1 (π ∘ t))}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro u v hu hv t
    simp only [Prod.snd_add, Prod.fst_add, map_add, Pi.add_apply, hu t, hv t]
  neg_mem' := by
    intro u hu t
    simp only [Prod.snd_neg, Prod.fst_neg, map_neg, Pi.neg_apply, hu t]

theorem values_iff {n : ℕ} {x : R n} {y : T n} :
    (x, y) ∈ values π f n ↔ ∀ t : Fin n → H, resolutionEval Y n y t =
      f (resolutionEval X n x (π ∘ t)) := Iff.rfl

theorem contract {n : ℕ} {x : R (n+1)} {y : T (n+1)}
    (h : (x, y) ∈ values π f (n+1)) : (x 1, y 1) ∈ values π f n := by
  apply (values_iff π f).mpr
  intro t
  have hh := (values_iff π f).mp h (Fin.cons 1 t)
  rw [resolutionEval_succ_apply, resolutionEval_succ_apply, Function.comp_apply, Fin.cons_zero,
    map_one π, Fin.tail_cons] at hh
  have ht : Fin.tail (π ∘ Fin.cons (1 : H) t) = π ∘ t := by
    funext i
    simp only [Fin.tail, Function.comp_apply, Fin.cons_succ]
  rw [ht] at hh
  exact hh

theorem act (e : ∀ (v : H) (x : X.V), f (X.ρ (π v) x) = Y.ρ v (f x)) (v : H) {n : ℕ} {x : R n} {y : T n}
    (h : (x, y) ∈ values π f n) :
    ((resolutionX X n).ρ (π v) x, (resolutionX Y n).ρ v y) ∈ values π f n := by
  rw [values_iff] at h ⊢
  intro t
  rw [resolutionEval_ρ_apply, resolutionEval_ρ_apply, h, e]
  simp only [Function.comp_def, map_mul, map_inv]

theorem coord (e : ∀ (v : H) (x : X.V), f (X.ρ (π v) x) = Y.ρ v (f x))
    (g : Fin d → G) (g' : Fin (d+m) → H)
    (hg : ∀ i, π (g' (ι₀ i)) = g i)
    (n : ℕ) (i : Fin d) (x : R n) (y : T n) (h : (x, y) ∈ values π f n) :
    (generatorDiff g (resolutionX X n) i x,
      generatorDiff g' (resolutionX Y n) (ι₀ i) y) ∈ values π f n := by
  have hh := act π f e (g' (Fin.castLEOrderEmb (Nat.le_add_right d m) i)) h
  have hv : ((resolutionX X n).ρ (g i) x,
      (resolutionX Y n).ρ (g' (Fin.castLEOrderEmb (Nat.le_add_right d m) i)) y)
      ∈ values π f n := (hg i) ▸ hh
  exact (values π f n).sub_mem hv h

theorem aux (e : ∀ (v : H) (x : X.V), f (X.ρ (π v) x) = Y.ρ v (f x))
    (g' : Fin (d+m) → H) (ha : ∀ i, d ≤ i.val → π (g' i) = 1)
    (n : ℕ) (i : Fin (d+m)) (hi : d ≤ i.val) (x : R n) (y : T n)
    (h : (x, y) ∈ values π f n) : generatorDiff g' (resolutionX Y n) i y = 0 := by
  have hh := act π f e (g' i) h
  rw [ha i hi, map_one] at hh
  apply sub_eq_zero.mpr
  apply resolutionEval_injective
  funext t
  exact ((values_iff π f).mp hh t).trans ((values_iff π f).mp h t).symm

theorem contract_wedges {n a : ℕ}
    {x : (Fin a ↪o Fin d) → R (n+1)} {y : (Fin a ↪o Fin (d+m)) → T (n+1)}
    (h : WedgeExtension (values π f (n+1)) x y) :
    WedgeExtension (values π f n) (fun I => x I 1) (fun J => y J 1) where
  coord I := contract π f (h.coord I)
  aux J hJ := by rw [h.aux J hJ]; rfl

theorem step (e : ∀ (v : H) (x : X.V), f (X.ρ (π v) x) = Y.ρ v (f x))
    (g : Fin d → G) (g' : Fin (d+m) → H)
    (hg : ∀ i, π (g' (ι₀ i)) = g i)
    (ha : ∀ i, d ≤ i.val → π (g' i) = 1)
    (b a t : ℕ) (he : b+a = t)
    (x : (Fin a ↪o Fin d) → R (b+1)) (y : (Fin a ↪o Fin (d+m)) → T (b+1))
    (h : WedgeExtension (values π f (b+1)) x y) :
    WedgeExtension (values π f 0)
      (resolutionStep g X b a t he x) (resolutionStep g' Y b a t he y) := by
  induction b generalizing a with
  | zero =>
    have ht : a = t := (Nat.zero_add a).symm.trans he
    cases ht
    rw [resolutionStep_zero, resolutionStep_zero]
    exact contract_wedges π f h
  | succ b ih =>
    rw [resolutionStep_succ, resolutionStep_succ]
    apply ih
    apply WedgeExtension.smul
    exact WedgeExtension.differential_ext _ _ (coord π f e g g' hg (b+1))
      (aux π f e g' ha (b+1)) (contract_wedges π f h)

theorem comparison (e : ∀ (v : H) (x : X.V), f (X.ρ (π v) x) = Y.ρ v (f x))
    (g : Fin d → G) (g' : Fin (d+m) → H)
    (hg : ∀ i, π (g' (ι₀ i)) = g i)
    (ha : ∀ i, d ≤ i.val → π (g' i) = 1)
    (hx : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hy : Continuous fun z : H × Y.V => Y.ρ z.1 z.2)
    (n : ℕ) (x : C(Fin n → G, X.V)) (y : C(Fin n → H, Y.V))
    (h : ∀ t, y t = f (x (π ∘ t))) :
    WedgeExtension (values π f 0)
      (((continuousKoszulMap g X hx).f n).hom x)
      (((continuousKoszulMap g' Y hy).f n).hom y) := by
  rw [← resolutionStep_start, ← resolutionStep_start]
  apply step π f e g g' hg ha
  constructor
  · intro I
    rw [values_iff]
    intro t
    rw [resolutionEval_homogenization, resolutionEval_homogenization, h]
    simp only [Function.comp_def, map_mul, map_inv, e]
  · rintro J ⟨i, hi⟩
    exact i.elim0

theorem values_zero {x : X.V} {y : Y.V} :
    (x, y) ∈ values π f 0 ↔ y = f x := by
  rw [values_iff]
  constructor
  · intro h
    have h0 := h Fin.elim0
    rw [resolutionEval_zero_apply, resolutionEval_zero_apply] at h0
    exact h0
  · intro h t
    rw [resolutionEval_zero_apply, resolutionEval_zero_apply]
    exact h

end Inflation
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison
