module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Open
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Substitutions
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartI.Chapter1.TaylorModel.DeRham.PDCompletion
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

/-! # The connection on the closed fibre

For Complete II.3.4.1.3, evaluate the two pullbacks on first-order
principal parts. The evaluation factors through factorial order two.
The difference of the two restrictions gives the connection, with the
second vertex held fixed.
-/

noncomputable section

/-! ## First-order differences and chart evaluation -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
open Masullo.PartII.Chapter2 SimplexCategory

section
variable {R : DividedPowerRing.{u}} {S : CrisBase R} [Algebra.FiniteType R S.R]
  (F : Crystal S) (X : Cris S)

/-- Identify the connection using the injective conormal map from GB §3.1. -/
private theorem difference (l r : X ⟶ X.firstOrder)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    {ι : Type u} [Fintype ι] (x : F.value X) (y : ι → F.value X) (t : ι → X.B)
    (h : (show F.value X.firstOrder from F.obj.map l.op.op x) - (show F.value X.firstOrder from F.obj.map r.op.op x) =
      ∑ i, (l.hom (t i) - r.hom (t i)) • (show F.value X.firstOrder from F.obj.map r.op.op (y i))) :
    F.connection X x = ∑ i, y i ⊗ₜ[X.B] X.d (t i) := by
  obtain ⟨j,hj,ht,hd⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  apply hj
  refine (hd x).trans (h.trans ?_)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hz,hz'⟩ := X.d_apply (t i)
  rw [hz',ht]
  exact congrArg (fun a : X.firstOrder.B => a • (show F.value X.firstOrder from
    F.obj.map r.op.op (y i))) ((congrArg₂ (· - ·) (RingHom.congr_fun hl (t i))
      (RingHom.congr_fun hr (t i))).trans (map_sub (Ideal.Quotient.mk X.dividedSquare)
        (X.inclusion .left (t i)) (X.inclusion .right (t i))).symm)
end
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable [Smooth f] (D : AdicCharts (completedCrystalSpace N f)) (H : TaylorModel D)
  (T : EtaleStratified N f)
local notation "B" => completedCrystalSpace N f
local notation "OpC" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f))
local notation "et" => openToEtale f N

local notation "L" => bundle f N D H T
local notation "J" => TaylorModel.identification H (L)
local notation "Tower" => (OpC × SimplexCategory) × ℕ+ᵒᵈ
local notation "pt" i:arg => op (op i)
local notation "cmp" => openPDComparison f N D
local notation "q" i:arg => CommRingCat.Hom.hom (NatTrans.app (Iso.inv (cmp)) (pt i))
local notation "smp" i:arg => CategoryTheory.Functor.obj (openSimplex f N) i
local notation "two" c:arg => ((c,⦋1⦌),OrderDual.toDual (2 : ℕ+))
local notation "Coeffs" => GlobalCris.coefficients (specialFibreSituation (B))
local notation "K" => CategoryTheory.Functor.obj (Coeffs) (TaylorIdentification.crystal (J))
local notation "W" i:arg => CategoryTheory.Functor.obj (FactorialCharts.chart (TaylorIdentification.charts (J))) (op i)

local notation "src" i:arg => etalePDRing f (smp (Prod.fst i))

/-- The transition from the étale completion to a factorial chart. -/
private def toLevel (V : FactorialCharts (B)) (i : Tower) :
    src i →+* (V.chart.obj (op i)).D.B :=
  (factorialScalar D V i).comp (q i.1)

private theorem toLevel_surj (V : FactorialCharts (B)) (i : Tower) :
    Function.Surjective (toLevel f N D V i) := by
  let e := ((openPDComparison f N D).symm.app (pt i.1)).commRingCatIsoToRingEquiv
  exact (factorialScalar_surjective D V i).comp e.surjective

private theorem toLevel_nat (V : FactorialCharts (B)) (hV : V.Compatible)
    {i j : Tower} (t : i ⟶ j) (x : src i) :
    (V.chart.map t.op).ring (toLevel f N D V i x) =
      toLevel f N D V j (subst f ((et).map t.1.1) t.1.2 x) := by
  exact (RingHom.congr_fun (factorialScalar_natural D V hV t) ((q i.1) x)).trans
    (congrArg (factorialScalar D V j) (ConcreteCategory.congr_hom
      ((cmp).inv.naturality t.1.op.op).symm x))

section
open ModuleCat
variable {R S : Type u} [CommRing R] [CommRing S] {P : ModuleCat.{u} R} {Q : ModuleCat.{u} S}
  {p : R →+* S} {r : P → Q}

private theorem ExtendsAlong.linear (h : ExtendsAlong p P Q r) :
    (∀ x y, r (x+y) = r x + r y) ∧ ∀ a x, r (a • x) = p a • r x := by
  obtain ⟨e,he⟩ := h
  let t : P ⟶ (restrictScalars p).obj Q := (extendRestrictScalarsAdj p).homEquiv P Q e.hom
  have ht : r = fun x => t x := funext fun x => (he x).symm
  rw [ht]
  exact ⟨t.hom.map_add, t.hom.map_smul⟩
end

local notation "atE" i:arg => PresheafOfModules.obj T.obj (pt (smp (Prod.fst i)))
local notation "Sp" => specialFibreSituation (B)
local notation "U" i:arg => toLevel f N D (TaylorIdentification.charts (J)) i

/-- Evaluate a section after restriction from the factorial chart. -/
private def via {Y : GlobalCris.Object Sp} {i : Tower} (p : Y ⟶ W i)
    (x : atE i) : (K).obj (op Y) :=
  (K).map p.op ((J).eval i (transportTo f N D H T i.1 x))

private theorem via_extends {Y : GlobalCris.Object Sp} {i : Tower} (p : Y ⟶ W i) :
    ExtendsAlong (p.ring.comp (U i)) (atE i) ((K).obj (op Y)) (via f N D H T p) := by
  have ht : ExtendsAlong (factorialScalar D (J).charts i) ((H.diagram (L)).obj (pt i.1))
      ((K).obj (op (W i))) ((J).eval i) :=
    ⟨(PresheafOfModules.evaluation _ (pt i)).mapIso (J).iso,fun _ => rfl⟩
  exact ((transport_extends f N D H T i.1).thenMap ht).thenMap (baseChange (J).crystal p)

private theorem via_nat {Y : GlobalCris.Object Sp} {i j : Tower} (t : i ⟶ j)
    (p : Y ⟶ W j) (x : atE i) :
    via f N D H T p (T.obj.map ((openSimplex f N).map t.1).op.op x) =
      via f N D H T (i := i) (p ≫ (J).charts.chart.map t.op) x := by
  refine (congrArg ((K).map p.op) ((congrArg ((J).eval j)
    (transport_natural f N D H T t.1 x)).trans ((J).eval_natural t _).symm)).trans ?_
  exact ((K).map_comp_apply ((J).charts.chart.map t.op).op p.op ((J).eval i (transportTo f N D H T i.1 x))).symm

section
variable (C : Chart f)
local notation "R" => etalePDRing f (C,⦋0⦌)
local notation "Q" => etalePDRing f (C,⦋1⦌)
local notation "diag" => subst f (𝟙 C) (σ (0 : Fin 1))
local notation "v₁" => subst f (𝟙 C) (δ (0 : Fin 2))
local notation "m₀" => CategoryTheory.Prod.mkHom (𝟙 C) (δ (1 : Fin 2))
local notation "m₁" => CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin 2))
local notation "πₜ" => CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin 1))
local notation "F" => CategoryTheory.Functor.obj (Adic.pdDiagram f N) T
local notation "Eₜ" => partials f N T C 0

private theorem contract (j : Fin 2) (x : ((F).obj (C,⦋0⦌))) :
    (F).map (πₜ) ((F).map (CategoryTheory.Prod.mkHom (𝟙 C) (δ j)) x) = x := by
  have he : CategoryTheory.Prod.mkHom (𝟙 C) (δ j) ≫ (πₜ) = 𝟙 (C,⦋0⦌) :=
    Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)
  rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,he,CategoryTheory.Functor.map_id]
  rfl

/-- Expand a section by linearity on generators from the second vertex. -/
private theorem linearize {S P : Type u} [CommRing S] [AddCommGroup P] [Module S P]
    (w : (((Adic.pdDiagram f N).obj T).obj (C,⦋1⦌)) → P) (v : R →+* S) (d : C.V → S)
    (ha : ∀ y z, w (y+z) = w y + w z)
    (hs : ∀ s y, w (mult f N T C 1 s y) =
      (v ((diag) s) + ∑ i, d i * v ((diag) (deriv f C 1 i s))) • w y)
    (hr : ∀ s y, w (mult f N T C 1 ((v₁) s) y) = v s • w y)
    (x : ((F).obj (C,⦋0⦌))) :
    w ((F).map (m₀) x) - w ((F).map (m₁) x) =
      ∑ i, d i • w ((F).map (m₁) (show (F).obj (C,⦋0⦌) from connection f N T C i x)) := by
  let g : (((Adic.pdDiagram f N).obj T).obj (C,⦋1⦌)) → P := fun y => w ((F).map (m₁) ((F).map (πₜ) y))
  have hg (s : Q) (z : ((F).obj (C,⦋0⦌))) :
      g (gen f N T C 0 s z) = v ((diag) s) • w ((F).map (m₁) z) := by
    have he : (F).map (πₜ) (gen f N T C 0 s z) =
        mult f N T C 0 ((diag) s) z :=
      (T.obj.map_smul (πₜ).op.op s _).trans
        (congrArg (mult f N T C 0 ((diag) s)) (contract f N T C 0 z))
    exact (congrArg (fun u => w ((F).map (m₁) u)) he).trans
      ((congrArg w (T.obj.map_smul (m₁).op.op ((diag) s) z)).trans (hr _ _))
  have ga (y z : (((Adic.pdDiagram f N).obj T).obj (C,⦋1⦌))) : g (y+z) = g y + g z := by simp only [g,map_add,ha]
  have h (y : (((Adic.pdDiagram f N).obj T).obj (C,⦋1⦌))) : w y = g y + ∑ i, d i • g ((Eₜ) i y) := by
    induction y using First.induction f N T C 0 with
    | ha a b h k =>
      simp only [ha,ga,h,k,map_add,smul_add,Finset.sum_add_distrib]
      abel
    | hg s z =>
      refine (hs s ((F).map (m₁) z)).trans ?_
      simp only [add_smul,Finset.sum_smul,mul_smul,on_gen,hg]
  refine sub_eq_iff_eq_add.mpr ((h _).trans ?_)
  have hx : g ((F).map (m₀) x) = w ((F).map (m₁) x) :=
    congrArg (fun z => w ((F).map (m₁) z)) (contract f N T C 1 x)
  rw [hx,add_comm]
  rfl
end
end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Comparing the vertices -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
open Masullo.PartII.Chapter2 SimplexCategory
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable [Smooth f] (D : AdicCharts (completedCrystalSpace N f)) (H : TaylorModel D)
  (T : EtaleStratified N f)
local notation "B" => completedCrystalSpace N f
local notation "et" => openToEtale f N
local notation "ord" c:arg => ((c,⦋0⦌),OrderDual.toDual (1 : ℕ+))

local notation "L" => bundle f N D H T
local notation "SC" => specialFibreChart (B)
local notation "J" => TaylorModel.identification H (L)
local notation "pt" i:arg => op (op i)
local notation "two" c:arg => ((c,⦋1⦌),OrderDual.toDual (2 : ℕ+))
local notation "Coeffs" => GlobalCris.coefficients (specialFibreSituation (B))
local notation "K" => CategoryTheory.Functor.obj (Coeffs) (TaylorIdentification.crystal (J))
local notation "W" i:arg => CategoryTheory.Functor.obj (FactorialCharts.chart (TaylorIdentification.charts (J))) (op i)

variable (c : DiagonalChart (completedCrystalSpace N f).toBase)
local notation "C" => CategoryTheory.Functor.obj (et) c
local notation "a₀" => SC c
local notation "U" i:arg => toLevel f N D (TaylorIdentification.charts (J)) i
local notation "R" => etalePDRing f (C,⦋0⦌)
local notation "diag" => subst f (𝟙 (C)) (σ (0 : Fin 1))
local notation "v₀" => subst f (𝟙 (C)) (δ (1 : Fin 2))
local notation "v₁" => subst f (𝟙 (C)) (δ (0 : Fin 2))
local notation "F" => CategoryTheory.Functor.obj (Adic.pdDiagram f N) T
local notation "ε" => residue f (C)
local notation "Y₀" y:arg => CategoryTheory.Functor.obj (GlobalCris.Chart.fixed (a₀)) (op y)
local notation "X₀" => CrystalPresentation.fiber (GlobalCris.EmbeddedChart.P (embedded (a₀))) 0
local notation "pr" => point (TaylorIdentification.charts (J)) (TaylorIdentification.compatible (J)) (ord c)

local notation "i₀" => ((c,⦋0⦌),OrderDual.toDual (2 : ℕ+))
private def truncateTwo : OrderDual.toDual (2 : ℕ+) ⟶ OrderDual.toDual (1 : ℕ+) := homOfLE (by decide)
local notation "tr" => CategoryTheory.Prod.mkHom (𝟙 (c,⦋0⦌))
  truncateTwo
local notation "δ₀" j:arg => CategoryTheory.Prod.mkHom (CategoryTheory.Prod.mkHom (𝟙 c) (δ j))
  (𝟙 (OrderDual.toDual (2 : ℕ+)))

private theorem vertex_eq (V : FactorialCharts (B)) (hV : V.Compatible)
    (Y : Cris (a₀).base) (p : Y₀ Y ⟶ V.chart.obj (op (two c)))
    (b : Y₀ Y ⟶ V.chart.obj (op (ord c))) (j : Fin 2)
    (h : ∀ x : R, p.ring (toLevel f N D V (two c) (subst f (𝟙 (C)) (δ j) x)) =
      b.ring (toLevel f N D V (ord c) x)) :
    p ≫ V.chart.map (δ₀ j).op = b ≫ V.chart.map (tr).op := by
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro y
  obtain ⟨r,rfl⟩ := toLevel_surj f N D V (i₀) y
  have h₁ := toLevel_nat f N D V hV (δ₀ j) r
  have h₂ := toLevel_nat f N D V hV (tr) r
  have ht : subst f ((et).map (𝟙 c)) (δ j) r = subst f (𝟙 (C)) (δ j) r :=
    congrArg (fun g => subst f g (δ j) r) ((et).map_id c)
  have e : subst f ((et).map (𝟙 c)) (𝟙 ⦋0⦌) r = r := by
    rw [CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom ((etaleCompletedPD f).map_id (pt (C,⦋0⦌))) r
  exact (congrArg p.ring (h₁.trans (congrArg (toLevel f N D V (two c)) ht))).trans
    ((h r).trans (congrArg b.ring (h₂.trans (congrArg (toLevel f N D V (ord c)) e)).symm))

/-- Transport the two pullbacks through a test map into the chart at order two. -/
private theorem via_vertex (Y : Cris (a₀).base) (p : Y₀ Y ⟶ W (two c))
    (l : X₀ ⟶ Y) (j : Fin 2)
    (h : ∀ x : R, p.ring ((U (two c)) (subst f (𝟙 (C)) (δ j) x)) =
      l.hom ((pr).ring ((U (ord c)) x)))
    (x : terms f N T (C)) :
    via f N D H T p ((F).map (CategoryTheory.Prod.mkHom (𝟙 (C)) (δ j)) x) =
      (K).map ((a₀).fixed.map l.op).op (via f N D H T (pr) x) := by

  let b := (a₀).fixed.map l.op
  let g := b ≫ (pr)
  have eq := vertex_eq f N D c (J).charts (J).compatible Y p g j h
  have k := via_nat f N D H T (δ₀ j) p x
  have k' := via_nat f N D H T (tr) g x
  rw [eq] at k
  have ht : (openSimplex f N).map (δ₀ j).1 = CategoryTheory.Prod.mkHom (𝟙 (C)) (δ j) :=
    Prod.ext ((et).map_id c) rfl
  have hs : (openSimplex f N).map (tr).1 = 𝟙 (C,⦋0⦌) := (openSimplex f N).map_id _
  have he : (F).map ((openSimplex f N).map (tr).1) x = x := by
    rw [hs]
    exact ConcreteCategory.congr_hom ((F).map_id (C,⦋0⦌)) x
  have hz : (F).map (CategoryTheory.Prod.mkHom (𝟙 (C)) (δ j)) x =
      (F).map ((openSimplex f N).map (δ₀ j).1) x :=
    congrArg (fun a => (F).map a x) ht.symm
  exact (congrArg (via f N D H T p) hz).trans (k.trans (k'.symm.trans
    ((congrArg (via f N D H T g) he).trans ((K).map_comp_apply (pr).op b.op
      ((J).eval (ord c) (transportTo f N D H T (c,⦋0⦌) x))))))

/-- A pair of sections of a thickening with vanishing second divided
filtration can be evaluated in the two-vertex factorial chart. -/
private def PairEvaluation (V : FactorialCharts (B)) : Prop :=
  ∀ (Y : Cris (a₀).base), Y.B.dividedPowers.pdFiltration 2 = ⊥ →
    ∀ (u v : (a₀).base.R →ₐ[(a₀).A] Y.B),
      (∀ t, Y.augmentation (u t) = t) → (∀ t, Y.augmentation (v t) = t) →
    ∃ p : Y₀ Y ⟶ V.chart.obj (op (two c)),
      let w := p.ring.comp (toLevel f N D V (two c))
      (∀ x, w ((v₀) x) = u ((ε) x)) ∧ (∀ x, w ((v₁) x) = v ((ε) x)) ∧
      ∀ s, w s = v ((ε) ((diag) s)) + ∑ i : c.V, (u i.val - v i.val) *
        v ((ε) ((diag) (deriv f (C) 1 i s)))

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Square-zero lifts -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
open Masullo.PartII.Chapter2 SimplexCategory
open DividedPowers PDCoordinate
open scoped Pointwise
attribute [local instance] dpMorphismRingHomClass

section
variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
  {γ : DividedPowers I} {β : DividedPowers J}

private theorem square (h : β.pdFiltration 2 = ⊥) {x y : S} (hx : x ∈ J) (hy : y ∈ J) :
    x * y = 0 := by
  have e := β.pdFiltration_mul_le 1 1
  rw [β.pdFiltration_one,show 1+1 = 2 from rfl,h] at e
  exact Ideal.mem_bot.mp (e (Ideal.mul_mem_mul hx hy))

private theorem powers (h : β.pdFiltration 2 = ⊥) {x : S} (hx : x ∈ J) (n : ℕ)
    (hn : 2 ≤ n) : β.dpow n x = 0 :=
  Ideal.mem_bot.mp (h.le ((β.pdFiltration_antitone hn) (β.dpow_mem_pdFiltration hx)))

variable {ι : Type u} [Fintype ι] (f : R →+* S) (d : ι → S)
  (D : ι → R →+ R)

private theorem parts (x : R) (hd : ∀ i, d i ∈ J) :
    (∑ i, d i * f (D i x)) ∈ J :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hd i)

/-- First-order evaluation with an increment for each coordinate. -/
private theorem expansion (h : β.pdFiltration 2 = ⊥) (hd : ∀ i, d i ∈ J)
    (hm : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hk : I ≤ RingHom.ker f)
    (hp : ∀ i n, 0 < n → ∀ x ∈ I, D i (γ.dpow n x) = γ.dpow (n-1) x * D i x) :
    ∃ w : R →+* S, γ.IsDPMorphism β w ∧
      ∀ s, w s = f s + ∑ i, d i * f (D i s) := by
  let a (s) := ∑ i, d i * f (D i s)
  have he (i) : D i 1 = 0 := by
    have e := hm i 1 1
    rw [mul_one,one_mul,eq_comm,add_eq_left] at e
    exact e
  have hl (x y) : a (x*y) = f x * a y + a x * f y := by
    unfold a
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hm,map_add,map_mul,map_mul]
    ring
  let w : R →+* S := {
    toFun := fun s => f s + a s
    map_one' := by simp only [a,map_one,he,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    map_zero' := by simp only [a,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    map_add' := by
      intro x y
      simp only [a,map_add,mul_add,Finset.sum_add_distrib]
      abel
    map_mul' := by
      intro x y
      have hz : a x * a y = 0 := square h (parts f d D x hd) (parts f d D y hd)
      rw [map_mul,hl,add_mul,mul_add,mul_add,hz,add_zero,add_assoc] }
  have hw (x) (hx : x ∈ I) : w x ∈ J := by
    have e : w x = a x := by
      change f x + a x = _
      rw [RingHom.mem_ker.mp (hk hx),zero_add]
    rw [e]
    exact parts f d D _ hd
  refine ⟨w,?_,fun _ => rfl⟩
  rw [isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => hw x hx),?_⟩
  intro n hn x hx
  by_cases heq : n = 1
  · subst n
    rw [γ.dpow_one hx,β.dpow_one (hw x hx)]
  have hn' : 2 ≤ n := by omega
  rw [powers h (hw x hx) n hn']
  change 0 = f _ + a _
  rw [RingHom.mem_ker.mp (hk (γ.dpow_mem hn hx)),zero_add]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hp i n (Nat.pos_of_ne_zero hn) _ hx,map_mul,RingHom.mem_ker.mp (hk (γ.dpow_mem (by omega) hx)),
    zero_mul,mul_zero]

end

section
variable {A R S : Type u} [CommRing A] [CommRing R] [Algebra A R] [CommRing S]
  {ι : Type u} [Fintype ι]

/-- The difference between two lifts to a square-zero thickening
factors through the universal derivation. -/
private theorem lifts (u v : R →+* S)
    (hu : ∀ a, u (algebraMap A R a) = v (algebraMap A R a))
    (hz : ∀ x y, (u x - v x)*(u y - v y) = 0)
    (b : R) (x y : ι → R)
    (hd : KaehlerDifferential.D A R b = ∑ i, y i • KaehlerDifferential.D A R (x i)) :
    v b + ∑ i, (u (x i) - v (x i)) * v (y i) = u b := by
  let := v.toAlgebra
  let := (v.comp (algebraMap A R)).toAlgebra
  let : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let d : Derivation A R S := {
    toFun := fun t => u t - v t
    map_add' := fun x y => by rw [map_add,map_add]; abel
    map_smul' := fun a x => by
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,hu,mul_sub]
      rfl
    map_one_eq_zero' := by change u 1 - v 1 = 0; rw [map_one,map_one,sub_self]
    leibniz' := fun x y => by
      change u (x*y) - v (x*y) = x • (u y - v y) + y • (u x - v x)
      rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
      change u x * u y - v x * v y = v x * (u y - v y) + v y * (u x - v x)
      linear_combination hz x y }
  have ht := congrArg d.liftKaehlerDifferential hd
  rw [d.liftKaehlerDifferential_comp_D,map_sum] at ht
  refine (congrArg (v b + ·) (Eq.trans ?_ ht.symm)).trans (add_sub_cancel _ _)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,d.liftKaehlerDifferential_comp_D,Algebra.smul_def,mul_comm]
  rfl

end
end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Taylor expansion in the first vertex -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
open Masullo.PartII.Chapter2 SimplexCategory
open DividedPowers PDCoordinate
open scoped Pointwise
attribute [local instance] dpMorphismRingHomClass

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (C : Chart f)
local notation "R₀" => A ⧸ G.I
local notation "R" => etalePDRing f (C,⦋0⦌)
local notation "Q" => etalePDRing f (C,⦋1⦌)
local notation "ε" => residue f C
local notation "diag" => subst f (𝟙 C) (σ (0 : Fin 1))
local notation "v₀" => subst f (𝟙 C) (δ (1 : Fin 2))
local notation "v₁" => subst f (𝟙 C) (δ (0 : Fin 2))
local notation "πₜ" => CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin 1))
local notation "Env" => diagonalPD (etaleKernel f (C,⦋1⦌))
local notation "γ" => DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (Env))
local notation "E" => pdSystem (γ)
local notation "ρ" => RingHom.comp (ε) (diag)

private theorem diagonal_ker :
    completedPDIdeal (γ) ≤ RingHom.ker (ρ) := by
  obtain ⟨_,hk,_,_,he⟩ := (etalePDMap_exists f (πₜ)).choose_spec
  change _ ≤ Ideal.comap (etalePDMap_exists f (πₜ)).choose (RingHom.ker (ε))
  rw [he]
  exact Ideal.map_le_iff_le_comap.mp
    ((ADII.Affine.ClassicalCech.pdMap_isDPMorphism hk).ideal_comp.trans
      (residue_exists f C).choose_spec.2.2.1.ge)

private theorem retract (j : Fin 2) (x : R) :
    (diag) (subst f (𝟙 C) (δ j) x) = x := by
  let t := CategoryTheory.Prod.mkHom (𝟙 C) (δ j)
  let F := etaleCompletedPD f
  have h : t.op.op ≫ (πₜ).op.op = 𝟙 (op (op (C,⦋0⦌))) :=
    congrArg (fun a => Quiver.Hom.op (Quiver.Hom.op a))
      (show t ≫ (πₜ) = 𝟙 (C,⦋0⦌) from Prod.ext (Category.id_comp _) (Subsingleton.elim _ _))
  exact (ConcreteCategory.congr_hom (F.map_comp t.op.op (πₜ).op.op).symm x).trans
    (ConcreteCategory.congr_hom ((congrArg F.map h).trans (F.map_id _)) x)

variable (Y : DividedPowerRing.{u}) (u v : C.U.left.unop →+* Y)

private theorem first_vertex
    (hu : ∀ a, u (chartScalars f C.U a) = v (chartScalars f C.U a))
    (hz : ∀ x y, (u x - v x)*(u y - v y) = 0)
    (x : R) :
    v ((ρ) ((v₀) x)) + ∑ i : C.V, (u i.val - v i.val) *
        v ((ρ) (First.deriv f C 1 i ((v₀) x))) = u ((ε) x) := by
  let := (chartScalars f C.U).toAlgebra
  refine Eq.trans ?_ (lifts (A := R₀) u v hu hz ((ε) x)
    (fun i : C.V => i.val) (fun i => (ε) (First.deriv f C 0 i x)) (residue_d f C x))
  simp only [RingHom.comp_apply, First.left_d, retract]

/-- Evaluation on two lifts, with first vertex the variable and second
vertex constant. Its scalar formula is valid for the completed envelope. -/
private theorem compute (h : Y.dividedPowers.pdFiltration 2 = ⊥)
    (hu : ∀ a, u (chartScalars f C.U a) = v (chartScalars f C.U a))
    (hd : ∀ x, u x - v x ∈ Y.ideal) :
    ∃ w : Q →+* Y, (completedDividedPowers (γ)).IsDPMorphism Y.dividedPowers w ∧
      (∀ x, w ((v₀) x) = u ((ε) x)) ∧ (∀ x, w ((v₁) x) = v ((ε) x)) ∧
      ∀ s, w s = v ((ρ) s) + ∑ i : C.V, (u i.val - v i.val) *
        v ((ρ) (First.deriv f C 1 i s)) := by
  let d : C.V → Y := fun i => u i.val - v i.val
  have hk : completedPDIdeal (γ) ≤ RingHom.ker (v.comp (ρ)) := by
    intro x hx
    exact RingHom.mem_ker.mpr ((congrArg v (RingHom.mem_ker.mp
      (diagonal_ker f C hx))).trans (map_zero v))
  obtain ⟨w,hw,he⟩ := expansion («γ» := completedDividedPowers (γ))
    (v.comp (ρ)) d (First.deriv f C 1) h (fun i => hd i.val) (First.mul f C 1)
    hk (fun i => First.Pair.deriv_dpow (A := botDPRing R₀) (ι := Fin 2 × C.V)
      (Env) (0,i))
  refine ⟨w,hw,fun x => (he _).trans (first_vertex f C Y u v hu
    (fun x y => square h (hd x) (hd y)) x),?_,he⟩
  intro x
  refine (he ((v₁) x)).trans ?_
  refine (congrArg₂ (· + ·) (congrArg v (congrArg (ε) (retract f C 0 x))) ?_).trans
    (add_zero (v ((ε) x)))
  refine Finset.sum_eq_zero fun i _ => ?_
  exact (congrArg (d i * ·) (congrArg (v.comp (ρ)) (First.constant f 0 C i x))).trans
    (by rw [map_zero,mul_zero])

/-- The residue and the residues of all first partial derivatives depend
only on factorial order two. -/
private theorem precision (x y : (E).limit) (h : x.val 2 = y.val 2) :
    (ρ) x = (ρ) y ∧
      ∀ i, (ρ) (First.deriv f C 1 i x) = (ρ) (First.deriv f C 1 i y) := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (y.val 2)
  have hx := h.trans ha.symm
  have h₀ (z : (E).limit) (hz : z.val 2 = Ideal.Quotient.mk _ a) :
      (ρ) z = (ρ) ((E).of a) :=
    first_order _ (diagonal_ker f C) z a (by
      rw [← (E).compat z (show 1 ≤ 2 by decide),hz,Ideal.Quotient.factor_mk])
  refine ⟨(h₀ x hx).trans (h₀ y ha.symm).symm,?_⟩
  intro i
  have h₁ (z : (E).limit) (hz : z.val 2 = Ideal.Quotient.mk _ a) :=
    first_order _ (diagonal_ker f C) (First.deriv f C 1 i z) _
      (deriv_val (A := botDPRing R₀) (ι := Fin 2 × C.V) (Env) (0,i) z 1 a hz)
  exact (h₁ x hx).trans (h₁ y ha.symm).symm

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Descent through a factorial quotient -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
open Masullo.PartII.Chapter2 SimplexCategory
open DividedPowers PDCoordinate
open scoped Pointwise
attribute [local instance] dpMorphismRingHomClass

section
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "Env" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i))
  (SimplexCategory.len (Prod.snd (Prod.fst i)))
local notation "SC" => specialFibreChart B

private theorem scalar_onto (U : (Sp).S.scheme.Opens) (hu : U = ⊤) :
    Function.Surjective (openScalars (G := B.prism) (𝟙 _) U) := by
  subst U
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  change Function.Surjective (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of (A₀))).inv ≫
    (Spec (CommRingCat.of (A₀))).presheaf.map (𝟙 (op ⊤))))
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective

variable (V : FactorialCharts B) (i : (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ)
local notation "E" => Env i
local notation "a" => SC (Prod.fst (Prod.fst i))
local notation "W" => CategoryTheory.Functor.obj V.chart (op i)
local notation "n" => PNat.val (OrderDual.ofDual (Prod.snd i))

/-- The map from an ordinary PD envelope to the chart at a finite order. -/
private def quotientAt : (E).object →+* (W).D.B :=
  (V.identify i).toRingHom.comp
    (Ideal.Quotient.mk ((pdSystem (E).object.dividedPowers).level n))

private theorem onto : Function.Surjective (quotientAt V i) :=
  (V.identify i).surjective.comp Ideal.Quotient.mk_surjective

private theorem finite_kernel (hV : V.Compatible) :
    RingHom.ker (finiteScalar V hV i) = (E).object.ideal := by
  obtain ⟨ε,_,hk,he⟩ := DiagonalChart.pdEnvelope_residue i.1.1 i.1.2.len
  have h : finiteScalar V hV i = ε := by
    refine FactorialCharts.augmentation_ext (E) _ _ (finite_ideal V hV i) hk.ge ?_
    refine Eq.trans ?_ he.symm
    apply MvPolynomial.ringHom_ext
    · intro z
      have hz := finite_base V hV i z
      rw [← (E).algebraMap_comp] at hz
      exact hz.trans (MvPolynomial.eval₂Hom_C (openScalars B.toBase i.1.1.U) (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val) z).symm
    · intro j
      exact (finite_variable V hV i j).trans (MvPolynomial.eval₂Hom_X' (openScalars B.toBase i.1.1.U)
        (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val) j).symm
  exact (congrArg RingHom.ker h).trans hk

private theorem ideal (hV : V.Compatible) :
    (W).D.B.ideal = (E).object.ideal.map (quotientAt V i) := by
  have h : (W).D.B.ideal.comap (quotientAt V i) ≤ (E).object.ideal := by
    rw [← finite_kernel V i hV]
    intro x hx
    exact ((embedded (a)).P.fiber 0).ker_eq.ge
      ((point V hV i).pd.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_comap.mp hx)))
  have hp := ((V.compatible_iff.mp hV).1 i).comp _ (RelativeDiagonal.factorialPDBase_powers _ _ _)
  exact le_antisymm ((Ideal.map_comap_of_surjective _ (onto V i) _).symm.le.trans
    (Ideal.map_mono h)) hp.ideal_comp

/-- A PD map respecting scalars and the augmentation descends to a
morphism of thickenings when the target filtration vanishes at this order. -/
private theorem descend (hV : V.Compatible) (Y : Cris (a).base)
    (hy : Y.B.dividedPowers.pdFiltration n = ⊥) (q : (E).object →+* Y.B)
    (hq : (E).object.dividedPowers.IsDPMorphism Y.B.dividedPowers q)
    (ha : ∀ x, Y.augmentation (q x) = finiteScalar V hV i x)
    (hb : ∀ z : A₀, q ((E).structureMap.toRingHom z) =
      algebraMap (a).A Y.B (openScalars (G := B.prism) (𝟙 _) (a).V.1 z)) :
    ∃ p : (a).fixed.obj (op Y) ⟶ (W), p.ring.comp (quotientAt V i) = q := by
  let F := pdSystem (E).object.dividedPowers
  have hk : F.level n ≤ RingHom.ker q := by
    intro x hx
    have hz := Ideal.mem_comap.mp (pd_le hq n hx)
    change q x ∈ ((n).factorial : Y.B) • Y.B.dividedPowers.pdFiltration n at hz
    rw [hy,Submodule.smul_bot'] at hz
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp hz)
  let t := Ideal.Quotient.lift _ q hk
  let b := t.comp (V.identify i).symm.toRingHom
  have he : b.comp (quotientAt V i) = q :=
    RingHom.ext fun x => congrArg t ((V.identify i).symm_apply_apply (Ideal.Quotient.mk _ x))
  have hd := DividedPowers.IsDPMorphism.of_comp _ _ Y.B.dividedPowers _ b (ideal V i hV)
    (((V.compatible_iff.mp hV).1 i).comp _ (RelativeDiagonal.factorialPDBase_powers _ _ _))
    (by rw [he]; exact hq)
  let p := point V hV i
  refine ⟨⟨p.baseLE,p.openLE,b,hd,?_,?_⟩,he⟩
  · intro s
    obtain ⟨z,rfl⟩ := scalar_onto (B := B) _ ((V.compatible_iff.mp hV).2.1 i) s
    refine (congrArg b ((V.compatible_iff.mp hV).2.2.choose_spec.1 i z)).symm.trans ?_
    exact (RingHom.congr_fun he _).trans ((hb z).trans
      (congrArg (algebraMap (a).A Y.B) (scalar_restrict (B := B) (𝟙 _) p.baseLE z).symm))
  · intro y
    obtain ⟨x,rfl⟩ := onto V i y
    exact (congrArg Y.augmentation (RingHom.congr_fun he x)).trans
      ((ha x).trans (p.aug_comm _))
end

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## The two lifts as a map of thickenings -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
open Masullo.PartII.Chapter2 SimplexCategory
open DividedPowers PDCoordinate
open scoped Pointwise
attribute [local instance] dpMorphismRingHomClass
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable [Smooth f] (D : AdicCharts (completedCrystalSpace N f)) (H : TaylorModel D)
  (T : EtaleStratified N f)
local notation "B" => completedCrystalSpace N f
local notation "et" => openToEtale f N

local notation "L" => bundle f N D H T
local notation "SC" => specialFibreChart (B)
local notation "J" => TaylorModel.identification H (L)
local notation "two" c:arg => ((c,⦋1⦌),OrderDual.toDual (2 : ℕ+))

variable (c : DiagonalChart (completedCrystalSpace N f).toBase)
local notation "C" => CategoryTheory.Functor.obj (et) c
local notation "a₀" => SC c
local notation "U" i:arg => toLevel f N D (TaylorIdentification.charts (J)) i
local notation "R" => etalePDRing f (C,⦋0⦌)
local notation "Q" => etalePDRing f (C,⦋1⦌)
local notation "diag" => subst f (𝟙 (C)) (σ (0 : Fin 1))
local notation "v₁" => subst f (𝟙 (C)) (δ (0 : Fin 2))
local notation "m₁" => CategoryTheory.Prod.mkHom (𝟙 (C)) (δ (0 : Fin 2))
local notation "πₜ" => CategoryTheory.Prod.mkHom (𝟙 (C)) (σ (0 : Fin 1))
local notation "ε" => residue f (C)

local notation "E" => DiagonalChart.pdEnvelope c 1
local notation "Env" => diagonalPD (etaleKernel f (C,⦋1⦌))
local notation "γ" => DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (Env))
local notation "β" => DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (E))
local notation "ρ" => RingHom.comp (ε) (diag)
local notation "m" => Exists.choose (openPDEquiv_exists f N (c,⦋1⦌))
variable (V : FactorialCharts (completedCrystalSpace N f))

/-- The ordinary envelope used to present the order-two chart maps to
the étale completion by the change of residue ring. -/
private def raw : (E).object →+* (Q) :=
  (m).toRingHom.comp (pdSystem (β)).of

private theorem raw_pd :
    (β).IsDPMorphism (completedDividedPowers (γ)) (raw f N c) := by
  obtain ⟨k,hk,_,_,he⟩ := (openPDEquiv_exists f N (c,⦋1⦌)).choose_spec
  have h : (completedDividedPowers (β)).IsDPMorphism (completedDividedPowers (γ)) (m).toRingHom :=
    he.symm ▸ (ADII.Affine.ClassicalCech.pdMap_isDPMorphism hk)
  exact h.comp _ (isDPMorphism_completedDividedPowers (β))

private theorem raw_scalar (z : (B).ring ⧸ (B).prism.I) :
    raw f N c ((E).structureMap.toRingHom z) =
      (v₁) (completedPDScalars f (C,⦋0⦌) (completedSpecialFibreEquiv N z)) := by
  obtain ⟨k,hk,hc,_,he⟩ := (openPDEquiv_exists f N (c,⦋1⦌)).choose_spec
  have hz : k ((E).structureMap.toRingHom z) =
      (Env).structureMap.toRingHom (completedSpecialFibreEquiv N z) := by
    rw [← (E).algebraMap_comp]
    exact (hc z).trans (RingHom.congr_fun (Env).algebraMap_comp _)
  refine (RingHom.congr_fun he ((pdSystem (β)).of ((E).structureMap.toRingHom z))).trans ?_
  exact (pdMap_of hk _).trans ((congrArg (pdSystem (γ)).of hz).trans
    (Adic.scalar_map f (m₁) (completedSpecialFibreEquiv N z)).symm)

private theorem raw_var (j : Fin 2 × c.V) :
    (ρ) (raw f N c ((E).algebraMap.toRingHom (MvPolynomial.X j))) = j.2.val := by
  obtain ⟨k,hk,_,hx,he⟩ := (openPDEquiv_exists f N (c,⦋1⦌)).choose_spec
  obtain ⟨l,hl,_,hv,hl'⟩ := (etalePDMap_exists f (πₜ)).choose_spec
  let a := (E).algebraMap.toRingHom (MvPolynomial.X j)
  have hr : raw f N c a = (pdSystem (γ)).of ((Env).algebraMap.toRingHom (MvPolynomial.X j)) :=
    (RingHom.congr_fun he _).trans ((pdMap_of hk a).trans (congrArg (pdSystem (γ)).of (hx j)))
  let F₀ := pdSystem (diagonalPD (etaleKernel f (C,⦋0⦌))).object.dividedPowers
  have ht := (congrArg (diag) hr).trans ((RingHom.congr_fun hl' _).trans
    ((pdMap_of hl _).trans (congrArg F₀.of (hv j))))
  exact (congrArg (ε) ht).trans (((residue_exists f (C)).choose_spec.2.1 _
    (MvPolynomial.X (Chart.substitute (𝟙 (C)) (σ (0 : Fin 1)) j)) rfl).trans
      (MvPolynomial.eval₂Hom_X' _ _ _))

private theorem raw_augmentation (hV : V.Compatible) :
    (ρ).comp (raw f N c) = finiteScalar V hV (two c) := by
  refine FactorialCharts.augmentation_ext (E) _ _ ?_ (finite_ideal V hV (two c)) ?_
  · change _ ≤ Ideal.comap (raw f N c) (RingHom.ker (ρ))
    exact Ideal.map_le_iff_le_comap.mp ((raw_pd f N c).ideal_comp.trans (diagonal_ker f (C)))
  apply MvPolynomial.ringHom_ext
  · intro z
    have h := finite_base V hV (two c) z
    rw [← (E).algebraMap_comp] at h
    refine Eq.trans ?_ h.symm
    have hd : (diag) ((v₁) (completedPDScalars f (C,⦋0⦌) (completedSpecialFibreEquiv N z))) =
        completedPDScalars f (C,⦋0⦌) (completedSpecialFibreEquiv N z) :=
      (congrArg (diag) (Adic.scalar_map f (m₁) _)).trans (Adic.scalar_map f (πₜ) _)
    have hs := (congrArg (ρ) (raw_scalar f N c z)).trans
      ((congrArg (ε) hd).trans ((residue_scalar f (C) _).trans
        (RingHom.congr_fun (affineOpenChart_scalars f N c) z)))
    rw [← (E).algebraMap_comp] at hs
    exact hs
  · exact fun j => (raw_var f N c j).trans (finite_variable V hV (two c) j).symm

private theorem projection (x : (pdSystem (β)).limit) :
    toLevel f N D V (two c) ((m) x) = V.identify (two c) (x.val 2) := by
  let e := D.fibre (c,⦋1⦌)
  have h : e ((e.trans (m)).symm ((m) x)) = x :=
    (e.apply_symm_apply _).trans ((m).symm_apply_apply x)
  let t := RelativeDiagonal.pdProjection c ⦋1⦌ 2
  have hz : t x = x.val 2 := by
    unfold t
    rw [RelativeDiagonal.pdProjection_def]
    rfl
  exact congrArg (V.identify (two c)) ((congrArg t h).trans hz)

/-- Choose a representative at order two before changing the base ring. -/
private theorem representative (z : Q) :
    ∃ x : (E).object, toLevel f N D V (two c) z = quotientAt V (two c) x ∧
      (ρ) z = (ρ) (raw f N c x) ∧
      ∀ i, (ρ) (First.deriv f (C) 1 i z) = (ρ) (First.deriv f (C) 1 i (raw f N c x)) := by
  obtain ⟨y,rfl⟩ := (m).surjective z
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (y.val 2)
  refine ⟨x,(projection f N D c V y).trans (congrArg (V.identify (two c)) hx.symm),?_⟩
  apply precision f (C)
  obtain ⟨k,hk,_,_,he⟩ := (openPDEquiv_exists f N (c,⦋1⦌)).choose_spec
  let FQ := pdSystem (γ)
  have hm (r : (pdSystem (β)).limit) :
      ((show FQ.limit from (m) r).val 2) =
        Ideal.quotientMap (FQ.level 2) k (pd_le hk 2) (r.val 2) :=
    congrArg (fun t : FQ.limit => t.val 2) (RingHom.congr_fun he r)
  exact (hm y).trans ((congrArg (Ideal.quotientMap (FQ.level 2) k (pd_le hk 2)) hx.symm).trans
    (hm ((pdSystem (β)).of x)).symm)

private theorem base_lift (Y : Cris (a₀).base) (v : (a₀).base.R →ₐ[(a₀).A] Y.B)
    (z : (B).ring ⧸ (B).prism.I) :
    v (chartScalars f (C).U (completedSpecialFibreEquiv N z)) =
      algebraMap (a₀).A Y.B (openScalars (G := (B).prism) (𝟙 _) (a₀).V.1 z) :=
  (congrArg v ((RingHom.congr_fun (affineOpenChart_scalars f N c) z).trans
    (scalar_over (a₀) z).symm)).trans (v.commutes _)

private theorem pair_evaluation (hV : V.Compatible) : PairEvaluation f N D c V := by
  intro Y hy u v hu hv
  have hd (x) : u x - v x ∈ Y.B.ideal := by
    rw [← Y.ker_eq,RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ((hu x).trans (hv x).symm)
  have hb (z) : u (chartScalars f (C).U z) = v (chartScalars f (C).U z) := by
    obtain ⟨z,rfl⟩ := (completedSpecialFibreEquiv N).surjective z
    exact (base_lift f N c Y u z).trans (base_lift f N c Y v z).symm
  obtain ⟨w,hpd,hl,hr,he⟩ := compute f (C) Y.B u.toRingHom v.toRingHom hy hb hd
  have ha (s : Q) : Y.augmentation (w s) = (ρ) s := by
    have hz (i : (C).V) : Y.augmentation (u i.val - v i.val) = 0 := Y.ker_eq.ge (hd _)
    have h := congrArg Y.augmentation (he s)
    refine h.trans ?_
    rw [map_add,map_sum,Finset.sum_eq_zero,add_zero]
    · exact hv _
    · intro i _
      exact (map_mul Y.augmentation _ _).trans
        ((congrArg (· * _) (hz i)).trans (zero_mul _))
  have hq := hpd.comp _ (raw_pd f N c)
  obtain ⟨p,hp⟩ := descend V (two c) hV Y hy (w.comp (raw f N c)) hq
    (fun x => (ha _).trans (RingHom.congr_fun (raw_augmentation f N c V hV) x))
    (fun z => (congrArg w (raw_scalar f N c z)).trans ((hr _).trans
      ((congrArg v (residue_scalar f (C) _)).trans (base_lift f N c Y v z))))
  have ht (s : Q) : p.ring (toLevel f N D V (two c) s) = w s := by
    obtain ⟨x,hx,h₀,h₁⟩ := representative f N D c V s
    refine (congrArg p.ring hx).trans ((RingHom.congr_fun hp x).trans ?_)
    refine (he _).trans (Eq.trans ?_ (he s).symm)
    exact congrArg₂ (· + ·) (congrArg v h₀.symm) (Finset.sum_congr rfl fun i _ =>
      congrArg ((u i.val - v i.val) * ·) (congrArg v (h₁ i).symm))
  exact ⟨p, fun x => (ht _).trans (hl x), fun x => (ht _).trans (hr x),
    fun x => (ht _).trans (he x)⟩

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Identification of connections -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
open Masullo.PartII.Chapter2 SimplexCategory
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable [Smooth f] (D : AdicCharts (completedCrystalSpace N f)) (H : TaylorModel D)
  (T : EtaleStratified N f)
local notation "B" => completedCrystalSpace N f
local notation "et" => openToEtale f N
local notation "ord" c:arg => ((c,⦋0⦌),OrderDual.toDual (1 : ℕ+))

local notation "L" => bundle f N D H T
local notation "SC" => specialFibreChart (B)
local notation "sect" => sections f N D H T
local notation "J" => TaylorModel.identification H (L)
local notation "pt" i:arg => op (op i)
local notation "smp" i:arg => CategoryTheory.Functor.obj (openSimplex f N) i
local notation "two" c:arg => ((c,⦋1⦌),OrderDual.toDual (2 : ℕ+))
local notation "Coeffs" => GlobalCris.coefficients (specialFibreSituation (B))
local notation "K" => CategoryTheory.Functor.obj (Coeffs) (TaylorIdentification.crystal (J))
local notation "W" i:arg => CategoryTheory.Functor.obj (FactorialCharts.chart (TaylorIdentification.charts (J))) (op i)

variable (c : DiagonalChart (completedCrystalSpace N f).toBase)
local notation "C" => CategoryTheory.Functor.obj (et) c
local notation "a₀" => SC c
local notation "U" i:arg => toLevel f N D (TaylorIdentification.charts (J)) i
local notation "atE" i:arg => PresheafOfModules.obj T.obj (pt (smp (Prod.fst i)))
local notation "R" => etalePDRing f (C,⦋0⦌)
local notation "Q" => etalePDRing f (C,⦋1⦌)
local notation "diag" => subst f (𝟙 (C)) (σ (0 : Fin 1))
local notation "v₀" => subst f (𝟙 (C)) (δ (1 : Fin 2))
local notation "v₁" => subst f (𝟙 (C)) (δ (0 : Fin 2))
local notation "F" => CategoryTheory.Functor.obj (Adic.pdDiagram f N) T
local notation "ε" => residue f (C)
local notation "Y₀" y:arg => CategoryTheory.Functor.obj (GlobalCris.Chart.fixed (a₀)) (op y)
local notation "X₀" => CrystalPresentation.fiber (GlobalCris.EmbeddedChart.P (embedded (a₀))) 0
local notation "pr" => point (TaylorIdentification.charts (J)) (TaylorIdentification.compatible (J)) (ord c)

open scoped Pointwise
local notation "e₀" => AlgEquiv.ofBijective (Cris.augmentation (X₀)) (augBij (a₀))
local notation "x₀" => via f N D H T (pr)
local notation "d₀" i:arg => AlgEquiv.symm (e₀) (Subtype.val i)

private theorem vertex_val (s : R) : (e₀).symm ((ε) s) = (pr).ring ((U (ord c)) s) :=
  (e₀).symm_apply_eq.mpr (RingHom.congr_fun (scalar_eq f N c (J)) s).symm

attribute [local instance_reducible] embedded

/-- Send the two vertices to the canonical splittings of principal parts. -/
private theorem principalPartsMap (h : PairEvaluation f N D c (J).charts)
    (Y : Cris (a₀).base) (hy : Y.B.dividedPowers.pdFiltration 2 = ⊥) (l r : X₀ ⟶ Y) :
    ∃ (p : Y₀ Y ⟶ W (two c)) (v : R →+* Y.B),
      let w := p.ring.comp (U (two c))
      (∀ s : R, w ((v₀) s) = l.hom ((pr).ring ((U (ord c)) s))) ∧
      (∀ s : R, w ((v₁) s) = r.hom ((pr).ring ((U (ord c)) s))) ∧
      (∀ s : R, w ((v₁) s) = v s) ∧
      ∀ s, w s = v ((diag) s) + ∑ i : c.V, (l.hom (d₀ i) - r.hom (d₀ i)) *
        v ((diag) (First.deriv f (C) 1 i s)) := by
  let : Algebra.FiniteType (a₀).A (a₀).base.R := (embedded (a₀)).finiteType
  let O : Cris (a₀).base := X₀
  let m : (a₀).base.R →ₐ[(a₀).A] O.B := (e₀).symm.toAlgHom
  let lift (t : X₀ ⟶ Y) := (show O.B →ₐ[(a₀).A] Y.B from t.hom).comp m
  have ht (t : X₀ ⟶ Y) (s) : Y.augmentation ((lift t) s) = s :=
    (DFunLike.congr_fun t.over (m s)).trans ((e₀).apply_symm_apply s)
  obtain ⟨p,hl,hr,he⟩ := h Y hy (lift l) (lift r) (ht l) (ht r)
  exact ⟨p,(lift r).toRingHom.comp (ε),
    fun s => (hl s).trans (congrArg l.hom (vertex_val f N D H T c s)),
    fun s => (hr s).trans (congrArg r.hom (vertex_val f N D H T c s)),hr,he⟩

private theorem linearize_map (C' : Chart f)
    {S : Type u} [CommRing S] (P : ModuleCat.{u} S)
    (w : T.obj.obj (pt (C',⦋1⦌)) → P)
    (m : etalePDRing f (C',⦋1⦌) →+* S)
    (v : etalePDRing f (C',⦋0⦌) →+* S) (d : C'.V → S)
    (l r : terms f N T C' → P)
    (h : ExtendsAlong m (T.obj.obj (pt (C',⦋1⦌))) P w)
    (hv : ∀ s, m (subst f (𝟙 C') (δ (0 : Fin 2)) s) = v s)
    (he : ∀ s, m s = v (subst f (𝟙 C') (σ (0 : Fin 1)) s) +
      ∑ i, d i * v (subst f (𝟙 C') (σ (0 : Fin 1)) (First.deriv f C' 1 i s)))
    (hl : ∀ z, w ((F).map (CategoryTheory.Prod.mkHom (𝟙 C') (δ (1 : Fin 2))) z) = l z)
    (hr : ∀ z, w ((F).map (CategoryTheory.Prod.mkHom (𝟙 C') (δ (0 : Fin 2))) z) = r z)
    (x : terms f N T C') :
    l x - r x = ∑ i, d i • r (connection f N T C' i x) := by
  obtain ⟨ha,hs⟩ := h.linear
  have hd := linearize f N T C' (S := S) (P := P) w v d ha
    (fun s y => (hs s y).trans (congrArg (fun a : S => a • w y) (he s)))
    (fun s y => (hs _ y).trans (congrArg (fun a : S => a • w y) (hv s))) x
  refine (congrArg₂ (fun y z : P => y-z) (hl x).symm (hr x).symm).trans (hd.trans ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : P => d i • z) (hr (connection f N T C' i x))

private def coeffModule (Y : Cris (a₀).base) : ModuleCat.{u} Y.B :=
  (K).obj (op (Y₀ Y))

local notation "P₀" y:arg => coeffModule f N D H T c y

private def atVertex (Y : Cris (a₀).base) (t : X₀ ⟶ Y) (z : terms f N T (C)) : P₀ Y :=
  (K).map ((a₀).fixed.map t.op).op ((x₀) z)

private def evalPair (Y : Cris (a₀).base) (p : Y₀ Y ⟶ W (two c)) :
    atE (two c) → P₀ Y := fun x => via f N D H T (Y := Y₀ Y) (i := two c) p x

private def ringPair (Y : Cris (a₀).base) (p : Y₀ Y ⟶ W (two c)) :
    Q →+* Y.B := p.ring.comp (U (two c))

local notation "av" => atVertex f N D H T c
local notation "wp" => evalPair f N D H T c
local notation "mp" => ringPair f N D H T c

private theorem via_pair (Y : Cris (a₀).base) (p : Y₀ Y ⟶ W (two c)) :
    ExtendsAlong ((mp) Y p) (T.obj.obj (pt (C,⦋1⦌))) (P₀ Y) ((wp) Y p) :=
  via_extends f N D H T (Y := Y₀ Y) (i := two c) p

private theorem coeff_pair (Y : Cris (a₀).base) (l : X₀ ⟶ Y) (j : Fin 2)
    (p : Y₀ Y ⟶ W (two c))
    (hl : ∀ s : R, p.ring ((U (two c)) (subst f (𝟙 (C)) (δ j) s)) = l.hom ((pr).ring ((U (ord c)) s))) :
    ∀ z : (F).obj (C,⦋0⦌), (wp) Y p ((F).map (CategoryTheory.Prod.mkHom (𝟙 (C)) (δ j)) z) =
      (av) Y l z :=
  via_vertex f N D H T c Y p l j hl

/-- The difference of restrictions on coefficients is the sum of partial
derivatives multiplied by the differences of the corresponding coordinates. -/
private theorem delta (Y : Cris (a₀).base) (l r : X₀ ⟶ Y)
    (p : Y₀ Y ⟶ W (two c)) (v : R →+* Y.B)
    (hl : ∀ s : R, p.ring ((U (two c)) ((v₀) s)) = l.hom ((pr).ring ((U (ord c)) s)))
    (hr : ∀ s : R, p.ring ((U (two c)) ((v₁) s)) = r.hom ((pr).ring ((U (ord c)) s)))
    (hv : ∀ s : R, (mp) Y p ((v₁) s) = v s)
    (he : ∀ s : Q, (mp) Y p s = v ((diag) s) + ∑ i : (C).V,
      (l.hom (d₀ i) - r.hom (d₀ i)) * v ((diag) (First.deriv f (C) 1 i s)))
    (x : terms f N T (C)) :
    (av) Y l x - (av) Y r x =
      ∑ i : (C).V, (l.hom (d₀ i) - r.hom (d₀ i)) • (av) Y r (connection f N T (C) i x) :=
  linearize_map f N T (C) (S := Y.B) (P₀ Y) ((wp) Y p) ((mp) Y p) v
    (fun i => l.hom (d₀ i) - r.hom (d₀ i)) ((av) Y l) ((av) Y r) (via_pair f N D H T c Y p) hv he
    (coeff_pair f N D H T c Y l 1 p hl) (coeff_pair f N D H T c Y r 0 p hr) x

private theorem principalPartsBound [Algebra.FiniteType (a₀).A (a₀).base.R] :
    (X₀).firstOrder.B.dividedPowers.pdFiltration 2 = ⊥ := by
  have h : (X₀).B.ideal = ⊥ := (X₀).ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot _).mp (augBij (a₀)).1)
  have hb := (X₀).principalParts_bound 1 1 (by
    rw [PNat.one_coe,Nat.cast_one,one_smul,DividedPowers.pdFiltration_one,h])
  rw [PNat.one_coe,Nat.cast_one,one_smul] at hb
  exact hb

private theorem formula_of_pair (h : PairEvaluation f N D c (J).charts) :
    Formula f N D H T c := by
  intro x
  let a := a₀
  let : Algebra.FiniteType (a₀).A (a₀).base.R := (embedded (a₀)).finiteType
  let E := GlobalCris.fixedCrystal (J).crystal (a₀)
  obtain ⟨_,_,hs⟩ := (X₀).firstOrder_sections
  obtain ⟨l,hl,_⟩ := hs .left
  obtain ⟨r,hr,_⟩ := hs .right
  let y : c.V → E.value (X₀) := fun i => (x₀) (connection f N T (C) i x)
  obtain ⟨p,v,ha,hb,hv,he⟩ := principalPartsMap f N D H T c h _ (principalPartsBound f N c) l r
  have hd := difference E (X₀) l r hl hr ((x₀) x) y (fun i => d₀ i)
    (delta f N D H T c _ l r p v ha hb hv he x)
  obtain ⟨e,ht,hc⟩ := (J).assoc.laws.connection (embedded (a₀))
  refine (hc ((x₀) x)).symm.trans ((congrArg e hd).trans ((map_sum e _ _).trans ?_))
  apply Finset.sum_congr rfl
  intro i _
  exact (ht (y i) (d₀ i)).trans (congrArg (fun t : a.base.R =>
    (sect) c (connection f N T (C) i x) ⊗ₜ[a.base.R] KaehlerDifferential.D a.A a.base.R t)
      ((e₀).apply_symm_apply i.val))

/-- The first-order difference defining the connection is precisely
the specialization of the derivative with the other vertex held fixed. -/
public theorem formula : Formula f N D H T c :=
  formula_of_pair f N D H T c (pair_evaluation f N D c (J).charts (J).compatible)
end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
