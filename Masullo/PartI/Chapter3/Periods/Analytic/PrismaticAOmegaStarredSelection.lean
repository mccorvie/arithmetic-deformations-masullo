module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Boundary

/-!
# Vertex selections on continuous inhomogeneous cochains

The initial vertex contributes its action. The successive quotients
are the edges in the new simplex, also for repeated vertices.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Selection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k n m : ℕ}

theorem path_continuous (i : Fin (n+1)) :
    Continuous (fun g : Fin n → G => Fin.partialProd g i) := by
  induction i using Fin.induction with
  | zero => simp only [Fin.partialProd_zero]; exact continuous_const
  | succ i ih =>
    simp only [Fin.partialProd_succ]
    exact ih.mul (continuous_apply _)

/-- The vertex acting on coefficients at the new origin. -/
def start (σ : Fin (k+1) → Fin (n+1)) : C(Fin n → G, G) :=
  ⟨fun g => Fin.partialProd g (σ 0), path_continuous _⟩

/-- Edges between the selected vertices. -/
def edges (σ : Fin (k+1) → Fin (n+1)) : C(Fin n → G, Fin k → G) :=
  ⟨fun g i => (Fin.partialProd g (σ i.castSucc))⁻¹ * Fin.partialProd g (σ i.succ),
    continuous_pi fun _ => (path_continuous _).inv.mul (path_continuous _)⟩

theorem vertices (σ : Fin (k+1) → Fin (n+1)) (g : Fin n → G) (i : Fin (k+1)) :
    Fin.partialProd g (σ i) = start σ g * Fin.partialProd (edges σ g) i :=
  (congrFun (Fin.partialProd_left_inv (Fin.partialProd g ∘ σ)) i).symm

theorem start_id (g : Fin n → G) : start id g = 1 := Fin.partialProd_zero g

theorem edges_id (g : Fin n → G) : edges id g = g :=
  funext (Fin.partialProd_right_inv g)

theorem start_comp (σ : Fin (k+1) → Fin (n+1)) (τ : Fin (n+1) → Fin (m+1)) (g : Fin m → G) :
    start (τ ∘ σ) g = start τ g * start σ (edges τ g) :=
  vertices τ g (σ 0)

theorem edges_comp (σ : Fin (k+1) → Fin (n+1)) (τ : Fin (n+1) → Fin (m+1)) (g : Fin m → G) :
    edges (τ ∘ σ) g = edges σ (edges τ g) := by
  funext i
  change (Fin.partialProd g (τ (σ i.castSucc)))⁻¹ * Fin.partialProd g (τ (σ i.succ)) = _
  rw [vertices τ g, vertices τ g, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rfl

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

theorem map_vertex (f : G →* D) (g : Fin n → G) (i : Fin (n+1)) :
    f (Fin.partialProd g i) = Fin.partialProd (f ∘ g) i := by
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, Fin.partialProd_zero, map_one]
  | succ j ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih]; rfl

theorem map_start (f : G →* D) (σ : Fin (k+1) → Fin (n+1)) (g : Fin n → G) :
    f (start σ g) = start σ (f ∘ g) := map_vertex f g (σ 0)

theorem map_edges (f : G →* D) (σ : Fin (k+1) → Fin (n+1)) (g : Fin n → G) :
    f ∘ edges σ g = edges σ (f ∘ g) := by
  funext i
  change f ((Fin.partialProd g (σ i.castSucc))⁻¹ * Fin.partialProd g (σ i.succ)) = _
  rw [map_mul, map_inv, map_vertex, map_vertex]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Selection
