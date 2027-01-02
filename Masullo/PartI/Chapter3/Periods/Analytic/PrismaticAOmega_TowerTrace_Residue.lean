module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Stages

/-!
# Weighted projection traces modulo p

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {A : Set C} {X Y : C} {d : X ⟶ Y}
  {U V : (objects S).FullSubcategory} {a : V ⟶ (ν S).obj X} {q : V ⟶ U}
  {b : U ⟶ (ν S).obj Y}
local notation "L" => integralPresheaf S Γ

variable (p : ℕ) [Fact p.Prime]
local notation "M" => modPresheaf S Γ p
local notation "red" Z:max => modClass S Γ p (op Z)

section Reduction

private theorem descend (f : (L).obj (op V) →+ (L).obj (op U)) :
    ∃ g : (M).obj (op V) →+ (M).obj (op U), ∀ x, g ((red V) x) = (red U) (f x) := by
  have he {x y : (L).obj (op V)} (h : (red V) x = (red V) y) : (red U) (f x) = (red U) (f y) := by
    rw [modClass_eq, ← map_sub]
    obtain ⟨z, hz⟩ := (modClass_eq S Γ p).mp h
    refine ⟨f z, ?_⟩
    rw [hz, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  choose r hr using modClass_surjective S Γ p (op V)
  let g (x : (M).obj (op V)) := (red U) (f (r x))
  have hg (x) : g ((red V) x) = (red U) (f x) := he (hr _)
  refine ⟨AddMonoidHom.mk' g ?_, hg⟩
  intro x y
  obtain ⟨x, rfl⟩ := modClass_surjective S Γ p (op V) x
  obtain ⟨y, rfl⟩ := modClass_surjective S Γ p (op V) y
  rw [← map_add, hg, hg, hg, map_add, map_add]

private def multiplyTrace (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b) (w : (L).obj (op V)) :
    (L).obj (op V) →+ (L).obj (op U) :=
  (trace G t s).comp (AddMonoidHom.mulLeft w)

/-- Multiply by the integral weight, then trace, both before reduction. -/
def weighted (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b) (w : (L).obj (op V)) :
    (M).obj (op V) →+ (M).obj (op U) :=
  (descend p (multiplyTrace G t s w)).choose

theorem weighted_apply (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b) (w z : (L).obj (op V)) :
    weighted p G t s w ((red V) z) = (red U) (trace G t s (w * z)) :=
  (descend p (multiplyTrace G t s w)).choose_spec z

theorem weighted_proj (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b) (w : (L).obj (op V)) (z : (M).obj (op U)) :
    weighted p G t s w ((M).map q.op z) = (red U) (trace G t s w) * z := by
  obtain ⟨y, rfl⟩ := modClass_surjective S Γ p (op U) z
  rw [modClass_map, weighted_apply, projection, map_mul]

theorem weighted_change (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b)
    {U₁ V₁ : (objects S).FullSubcategory} {a₁ : V₁ ⟶ (ν S).obj X}
    {q₁ : V₁ ⟶ U₁} {b₁ : U₁ ⟶ (ν S).obj Y}
    (s₁ : Square S A d a₁ q₁ b₁) (v : V₁ ⟶ V) (u : U₁ ⟶ U)
    (ha : v ≫ a = a₁) (hb : u ≫ b = b₁) (hq : v ≫ q = q₁ ≫ u)
    (w : (L).obj (op V)) (z : (M).obj (op V)) :
    weighted p G t s₁ ((L).map v.op w) ((M).map v.op z) =
      (M).map u.op (weighted p G t s w z) := by
  obtain ⟨y, rfl⟩ := modClass_surjective S Γ p (op V) z
  rw [modClass_map, weighted_apply, weighted_apply, modClass_map, ← map_mul,
    baseChange G t s s₁ v u ha hb hq]

end Reduction

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
