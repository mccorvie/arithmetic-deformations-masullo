module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaWedgeExtension

/-!
# The chain map adjoining extra operators

Paper: Complete, I.3.5.3.1, p. 102. A map of coefficients intertwining
the original operators and annihilated by the extra ones induces a map
on the actual ordered Koszul complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.WedgeExtension
open CategoryTheory PeriodChart

variable {k M N : Type} [CommRing k] [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] {d m : ℕ} (f : M →ₗ[k] N)
local notation "ι₀" => Fin.castLEOrderEmb (Nat.le_add_right d m)

private def coeffs : AddSubgroup (M × N) where
  carrier := {z | z.2 = f z.1}
  zero_mem' := (map_zero f).symm
  add_mem' := fun {u v} hu hv => (congrArg₂ (· + ·) hu hv).trans (map_add f u.1 v.1).symm
  neg_mem' := fun {u} hu => (congrArg Neg.neg hu).trans (map_neg f u.1).symm

private def original {a : ℕ} (J : Fin a ↪o Fin (d+m))
    (h : ∀ i, (J i).val < d) : Fin a ↪o Fin d :=
  OrderEmbedding.ofStrictMono (fun i => (J i).castLT (h i)) (fun _ _ e => J.strictMono e)

/-- Extension by zero on the auxiliary wedges. -/
def extend (m a : ℕ) :
    ((Fin a ↪o Fin d) → M) →ₗ[k] ((Fin a ↪o Fin (d+m)) → N) :=
  LinearMap.pi fun J => if h : ∀ i, (J i).val < d
    then f.comp (LinearMap.proj (original J h)) else 0

theorem extend_coord (m a : ℕ) (x : (Fin a ↪o Fin d) → M) (I : Fin a ↪o Fin d) :
    extend f m a x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d m))) = f (x I) := by
  have h : ∀ i, ((I.trans (Fin.castLEOrderEmb (Nat.le_add_right d m))) i).val < d := fun i => (I i).isLt
  have hi : original (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d m))) h = I := by ext; rfl
  simp only [extend, LinearMap.pi_apply, dite_eq_left h, hi, LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem extend_aux (a : ℕ) (x : (Fin a ↪o Fin d) → M) (J : Fin a ↪o Fin (d+m))
    (hJ : ∃ i, d ≤ (J i).val) : extend f m a x J = 0 := by
  obtain ⟨i, hi⟩ := hJ
  have h : ¬ ∀ i, (J i).val < d := fun he => hi.not_gt (he i)
  simp only [extend, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]

theorem extend_unique {a : ℕ} (x : (Fin a ↪o Fin d) → M) (y : (Fin a ↪o Fin (d+m)) → N)
    (hc : ∀ I, y (I.trans ι₀) = f (x I))
    (ha : ∀ J, (∃ i, d ≤ (J i).val) → y J = 0) : y = extend f m a x := by
  funext J
  by_cases h : ∀ i, (J i).val < d
  · have hJ : (original J h).trans ι₀ = J := by ext; rfl
    exact (congrArg y hJ.symm).trans ((hc _).trans
      ((extend_coord f m a x (original J h)).symm.trans (congrArg _ hJ)))
  · have hJ : ∃ i, d ≤ (J i).val := by simpa only [not_forall, Nat.not_lt] using h
    exact (ha J hJ).trans (extend_aux f a x J hJ).symm

variable {D : Fin d → Module.End k M} {E : Fin (d+m) → Module.End k N}

private theorem commute
    (hc : ∀ i u, f (D i u) = E (ι₀ i) (f u))
    (ha : ∀ j, d ≤ j.val → ∀ u, E j (f u) = 0)
    (a : ℕ) (x : (Fin a ↪o Fin d) → M) :
    differential E a (extend f m a x) = extend f m (a+1) (differential D a x) := by
  have h : WedgeExtension (coeffs f) x (extend f m a x) :=
    ⟨extend_coord f m a x, extend_aux f a x⟩
  have hj := differential_ext D E (fun i u v (hv : v = f u) =>
    (congrArg (E (ι₀ i)) hv).trans (hc i u).symm)
    (fun j h u v (hv : v = f u) => (congrArg (E j) hv).trans (ha j h u)) h
  exact extend_unique f _ _ hj.coord hj.aux

/-- The corresponding map of Koszul complexes. -/
def koszulExtension (hD : ∀ i j, Function.Commute (D i) (D j))
    (hE : ∀ i j, Function.Commute (E i) (E j))
    (hc : ∀ i u, f (D i u) = E (ι₀ i) (f u))
    (ha : ∀ j, d ≤ j.val → ∀ u, E j (f u) = 0) :
    koszul D hD ⟶ koszul E hE :=
  CochainComplex.ofHom (fun a => ModuleCat.ofHom (extend f m a)) (fun a => by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    simp only [koszul, CochainComplex.of_d]
    exact (commute f hc ha a x).symm)

theorem koszulExtension_f (hD : ∀ i j, Function.Commute (D i) (D j))
    (hE : ∀ i j, Function.Commute (E i) (E j))
    (hc : ∀ i u, f (D i u) = E (ι₀ i) (f u))
    (ha : ∀ j, d ≤ j.val → ∀ u, E j (f u) = 0)
    (a : ℕ) (x : (Fin a ↪o Fin d) → M) :
    (koszulExtension f hD hE hc ha).f a x = extend f m a x := by rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.WedgeExtension
