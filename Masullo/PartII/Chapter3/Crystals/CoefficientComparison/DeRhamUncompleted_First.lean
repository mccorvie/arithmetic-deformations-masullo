module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Vertices
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Operators
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Fibre
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory
open scoped Classical Simplicial TensorProduct
universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
local notation "R₀" => A ⧸ G.I
local notation "RingAt" C:arg n:arg => etalePDRing f (C,SimplexCategory.mk n)


local notation "inc" C:arg n:arg => CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2)))
local notation "drop" C:arg n:arg => CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin (n+1)))

variable (T : EtaleStratified N f) (C : Chart f) (n : ℕ)

@[expose] public def mult (r : RingAt C n) (x : (((Adic.pdDiagram f N).obj T).obj (C,⦋n⦌))) : (((Adic.pdDiagram f N).obj T).obj (C,⦋n⦌)) :=
  let P : ModuleCat.{u} (RingAt C n) := T.obj.obj (op (op (C,⦋n⦌)))
  r • (show P from x)

@[expose] public def gen (s : RingAt C (n+1)) (x : (((Adic.pdDiagram f N).obj T).obj (C,⦋n⦌))) : (((Adic.pdDiagram f N).obj T).obj (C,⦋(n+1)⦌)) :=
  mult f N T C (n+1) s (((Adic.pdDiagram f N).obj T).map (inc C n) x)

private theorem extend :
    letI := (subst f (𝟙 C) (δ (0 : Fin (n+2)))).toAlgebra
    let P : ModuleCat.{u} (RingAt C n) := T.obj.obj (op (op (C,⦋n⦌)))
    let Q : ModuleCat.{u} (RingAt C (n+1)) := T.obj.obj (op (op (C,⦋n+1⦌)))
    ∃ e : RingAt C (n+1) ⊗[RingAt C n] P ≃ₗ[RingAt C (n+1)] Q,
      ∀ s x, e (s ⊗ₜ[RingAt C n] x) = gen f N T C n s x := by
  intro P Q
  let g := Quiver.Hom.op (Quiver.Hom.op (inc C n))
  have h := T.property.2 g
  rw [chartPullback_eq] at h
  exact DiagonalChart.scalar_extension_tmul (subst f (𝟙 C) (δ (0 : Fin (n+2))))
    (P := P) (Q := Q) (T.obj.map g) h

public theorem induction {p : ((((Adic.pdDiagram f N).obj T).obj (C,⦋(n+1)⦌))) → Prop}
    (hg : ∀ s x, p (gen f N T C n s x)) (ha : ∀ x y, p x → p y → p (x+y)) :
    ∀ z, p z := by
  let := (subst f (𝟙 C) (δ (0 : Fin (n+2)))).toAlgebra
  obtain ⟨e,he⟩ := extend f N T C n
  intro z
  obtain ⟨w,hw⟩ := e.surjective z
  rw [← hw]
  clear hw z
  induction w using TensorProduct.inductionOn with
  | tmul s x => rw [he]; exact hg s x
  | add a b ha' hb' => rw [map_add]; exact ha _ _ ha' hb'

public theorem commute :
    ∃ E : C.V → ((((Adic.pdDiagram f N).obj T).obj (C,⦋(n+1)⦌))) →ₗ[R₀] ((((Adic.pdDiagram f N).obj T).obj (C,⦋(n+1)⦌))),
      (∀ i s x, E i (gen f N T C n s x) = gen f N T C n (deriv f C (n+1) i s) x) ∧
      (∀ i j x, E i (E j x) = E j (E i x)) ∧
      (∀ i, ∃ H : ((((Adic.pdDiagram f N).obj T).obj (C,⦋(n+1)⦌))) →ₗ[R₀] ((((Adic.pdDiagram f N).obj T).obj (C,⦋(n+1)⦌))), (∀ x, E i (H x) = x) ∧
        ∀ j, i ≠ j → ∀ x, E j (H x) = H (E j x)) ∧
      (∀ x, (∀ i, E i x = 0) → ((Adic.pdDiagram f N).obj T).map ((drop C n) ≫ (inc C n)) x = x) := by
  let g := inc C n
  let θ := σ (0 : Fin (n+1)) ≫ δ (0 : Fin (n+2))
  let q := CategoryTheory.Prod.mkHom (𝟙 C) θ
  have hq : (drop C n) ≫ g = q := Prod.ext (Category.id_comp _) rfl
  rw [hq]
  let ρ := subst f (𝟙 C) (δ (0 : Fin (n+2)))
  let α := completedPDScalars f (C,⦋n+1⦌)
  let := ρ.toAlgebra
  let P : ModuleCat.{u} (RingAt C n) := T.obj.obj (op (op (C,⦋n⦌)))
  let Q : ModuleCat.{u} (RingAt C (n+1)) := T.obj.obj (op (op (C,⦋n+1⦌)))
  let t : P → Q := fun x => ((Adic.pdDiagram f N).obj T).map g x
  have : Module.Finite (RingAt C n) P := (T.property.1 (op (op (C,⦋n⦌)))).1
  have : Module.Projective (RingAt C n) P := (T.property.1 (op (op (C,⦋n⦌)))).2
  obtain ⟨e, he⟩ := extend f N T C n
  obtain ⟨m, v, u, hd, hb⟩ := coordinates t e he
  let : Module R₀ Q := Module.compHom Q α
  let b : Q →+ Q := (((Adic.pdDiagram f N).obj T).map q).hom.toAddMonoidHom
  refine liftOperators ρ α t (deriv f C (n+1)) (fun _ _ => rfl) ?_
    (scalar f C (n+1)) (comm f C (n+1)) (primitive f C n) (subst f (𝟙 C) θ)
    b (fixed f C n) ?_ v u hd hb
  · intro i s r
    rw [mul, show deriv f C (n+1) i (ρ r) = 0 from constant f n C i r,
      mul_zero, zero_add, mul_comm]
  · intro s x
    have h : g ≫ q = g := by
      rw [← hq, ← Category.assoc]
      have e : g ≫ (drop C n) = 𝟙 _ := Prod.ext (Category.id_comp _) δ_comp_σ_self
      rw [e, Category.id_comp]
    have hy : b (t x) = t x := by
      exact (ConcreteCategory.congr_hom (((Adic.pdDiagram f N).obj T).map_comp g q).symm x).trans
        (congrArg (fun z => ((Adic.pdDiagram f N).obj T).map z x) h)
    exact (T.obj.map_smul q.op.op s (t x)).trans
      (congrArg (fun y : Q => subst f (𝟙 C) θ s • y) hy)


/-- Differentiate in vertex zero, holding coefficients from the remaining
vertices constant. -/
@[expose] public def partials :=
  (commute f N T C n).choose

public theorem on_gen (i : C.V) (s : RingAt C (n+1)) (x : ((Adic.pdDiagram f N).obj T).obj (C,⦋n⦌)) :
    partials f N T C n i (gen f N T C n s x) = gen f N T C n (deriv f C (n+1) i s) x :=
  (commute f N T C n).choose_spec.1 i s x

public theorem constGen (i : C.V) (x : ((Adic.pdDiagram f N).obj T).obj (C,⦋n⦌)) :
    partials f N T C n i (((Adic.pdDiagram f N).obj T).map (inc C n) x) = 0 := by
  let P : ModuleCat.{u} (RingAt C (n+1)) := T.obj.obj (op (op (C,⦋n+1⦌)))
  let y : P := ((Adic.pdDiagram f N).obj T).map (inc C n) x
  have h : gen f N T C n 1 x = y := one_smul (RingAt C (n+1)) y
  have he : deriv f C (n+1) i 1 = 0 := by
    simpa only [map_one] using constant f n C i 1
  exact (congrArg (partials f N T C n i) h.symm).trans
    ((on_gen f N T C n i 1 x).trans (he.symm ▸ (zero_smul (RingAt C (n+1)) y)))

variable {T C n}
variable {D : Chart f} {S : EtaleStratified N f} {m : ℕ}

private def timesGen (T : EtaleStratified N f) (C : Chart f) (n : ℕ)
    (x : ((Adic.pdDiagram f N).obj T).obj (C,⦋n⦌)) :
    RingAt C (n+1) →+ ((Adic.pdDiagram f N).obj T).obj (C,⦋n+1⦌) := by
  let P : ModuleCat.{u} (RingAt C (n+1)) := T.obj.obj (op (op (C,⦋n+1⦌)))
  let y : P := ((Adic.pdDiagram f N).obj T).map (inc C n) x
  exact ⟨⟨fun s => gen f N T C n s x, zero_smul (RingAt C (n+1)) y⟩, fun _ _ => add_smul _ _ y⟩

public theorem transport (g : C ⟶ D) (θ : ⦋n+1⦌ ⟶ ⦋m+1⦌)
    (hθ : ∀ i, θ.toOrderHom i = 0 ↔ i = 0)
    (t : ((Adic.pdDiagram f N).obj T).obj (C,⦋n+1⦌) ⟶
      ((Adic.pdDiagram f N).obj S).obj (D,⦋m+1⦌))
    (l : ((Adic.pdDiagram f N).obj T).obj (C,⦋n⦌) ⟶
      ((Adic.pdDiagram f N).obj S).obj (D,⦋m⦌))
    (h : ∀ s x, t (gen f N T C n s x) = gen f N S D m (subst f g θ s) (l x))
    (j : D.V) (x : ((Adic.pdDiagram f N).obj T).obj (C,⦋n+1⦌)) :
    partials f N S D m j (t x) =
      ∑ i, @ite _ (labels f g i = j) (Classical.propDecidable _)
        (t (partials f N T C n i x)) 0 := by
  induction x using induction f N T C n with
  | hg s x =>
    rw [h, on_gen, natural f g θ hθ]
    let a := timesGen f N S D m (l x)
    refine (map_sum a _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [on_gen, h]
    split
    · rfl
    · exact map_zero a
  | ha x y hx hy =>
    rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp only [map_add, add_zero]

public theorem transportChart (T : EtaleStratified N f) (g : C ⟶ D)
    (θ : ⦋n+1⦌ ⟶ ⦋m+1⦌) (a : ⦋n⦌ ⟶ ⦋m⦌)
    (ha : δ (0 : Fin (n+2)) ≫ θ = a ≫ δ (0 : Fin (m+2))) (s x) :
    ((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g θ) (gen f N T C n s x) =
      gen f N T D m (subst f g θ s)
        (((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g a) x) := by
  let P := (Adic.pdDiagram f N).obj T
  let u := CategoryTheory.Prod.mkHom g θ
  let v := CategoryTheory.Prod.mkHom g a
  have he : (inc C n) ≫ u = v ≫ (inc D m) :=
    Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm) ha
  have hw : P.map (inc C n) ≫ P.map u = P.map v ≫ P.map (inc D m) := by
    rw [← P.map_comp, ← P.map_comp, he]
  exact (T.obj.map_smul u.op.op s (P.map (inc C n) x)).trans
    (congrArg (mult f N T D (m+1) (subst f g θ s)) (ConcreteCategory.congr_hom hw x))

public theorem transportCoeff (T S : EtaleStratified N f) (b : T ⟶ S)
    (C : Chart f) (n : ℕ) (s x) :
    ((Adic.pdDiagram f N).map b).app (C,⦋n+1⦌) (gen f N T C n s x) =
      gen f N S C n (subst f (𝟙 C) (𝟙 ⦋n+1⦌) s)
        (((Adic.pdDiagram f N).map b).app (C,⦋n⦌) x) := by
  have h : subst f (𝟙 C) (𝟙 ⦋n+1⦌) s = s :=
    ConcreteCategory.congr_hom ((etaleCompletedPD f).map_id (op (op (C,⦋n+1⦌)))) s
  rw [h]
  let u := ((Adic.pdDiagram f N).obj T).map (inc C n) x
  exact ((b.hom.app (op (op (C,⦋n+1⦌)))).hom.map_smul s u).trans
    (congrArg (mult f N S C (n+1) s)
      (ConcreteCategory.congr_hom (((Adic.pdDiagram f N).map b).naturality (inc C n)) x))

end Masullo.ADIV.UncompletedCoefficientComparison.First
