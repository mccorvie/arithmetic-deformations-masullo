module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_ChartTensor
public import Masullo.PartIII.Chapter4.LubinTateCrystals_Interleaving
public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic

/-! Evaluation of a Cartesian module on a system of divided thickenings,
Complete III.4.3.5.1, pp. 334–335. The first vertex generates the module. The relation
with the other vertices is tested in degree one. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open CategoryTheory Opposite NumberField IsDedekindDomain AlgebraicGeometry
open ChartLimit Pullback
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory}

local notation "S" => PowerSeries (𝓞 H)
local notation "Ch" => (DeformationChart X)ᵒᵖ
local notation "LC" => ObjectProperty.FullSubcategory (IsLocallyFreeCrystal M X)

theorem chart_finite (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (i : (DeformationChart X)ᵒᵖ) :
    Module.Finite ((chartRings M X).obj i) ((wholeRestriction.obj A.obj).obj i) ∧
      Module.Projective ((chartRings M X).obj i) ((wholeRestriction.obj A.obj).obj i) := by
  let o := wholeChart (M := M) i.unop
  let e : (chartRings M X).obj i ≃+* (siteRings M X).obj (op o) :=
    (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M i.unop))).symm.commRingCatIsoToRingEquiv
  have ho : IsAffine o.etale.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (deformationChartRing M i.unop))))
  obtain ⟨hf, hj⟩ := A.property.2 o ho
  have : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  have : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  let v : ((wholeRestriction.obj A.obj).obj i) ≃ₛₗ[e.toRingHom] A.obj.obj (op o) :=
    { __ := AddEquiv.refl _, map_smul' := fun _ _ ↦ rfl }
  exact ⟨Module.Finite.of_surjective v.symm.toLinearMap v.symm.surjective,
    Module.Projective.of_equiv (σ' := e.toRingHom) v.symm⟩

@[expose] def rawVertex (A : (IsLocallyFreeCrystal M X).FullSubcategory) (i : ConnIndex X) :
    Value ((evaluation M X).obj A.obj) i ≃ₗ[ringAt M i 0]
      secAt (wholeRestriction.obj A.obj) i 0 :=
  { __ := evaluationEquiv A.obj i
    map_smul' := evaluationEquiv_smul A.obj i }

/-- Presentation of a chart, forgetting its order and degree. -/
@[expose] def pres (i : Ch) : Presentation X := ⟨i.unop.Y, i.unop.U, i.unop.gen⟩

@[expose] def idx (i : Ch) := (pres i).index i.unop.r

@[expose] def subst {i j : Ch} (a : i ⟶ j) : Presentation.Hom (pres j) (pres i) :=
  ⟨a.unop.y, a.unop.genMap⟩

@[expose] def vertex (i : Ch) (k : Fin (i.unop.a.len + 1)) :
    op ((idx i).chart ⦋0⦌) ⟶ i :=
  (ConnIndex.chartHom (𝟙 (idx i)) (SimplexCategory.const ⦋0⦌ i.unop.a k)).op

@[expose] def edge (i : Ch) (k : Fin (i.unop.a.len + 1)) :
    op ((idx i).chart ⦋1⦌) ⟶ i :=
  (ConnIndex.chartHom (𝟙 (idx i)) (SimplexCategory.mkOfLe 0 k (Fin.zero_le _))).op

@[expose] def firstImage {i j : Ch} (a : i ⟶ j) : Fin (j.unop.a.len + 1) := a.unop.θ.toOrderHom 0

theorem vertex_comp {i j : Ch} (a : i ⟶ j) :
    vertex i 0 ≫ a = (ConnIndex.chartHom ((subst a).atLevel a.unop.levelLE) (𝟙 ⦋0⦌)).op ≫
      vertex j (firstImage a) := by
  apply Quiver.Hom.unop_inj
  exact DeformationChartHom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (SimplexCategory.Hom.ext _ _ (by ext; rfl))

/-- The sections on a chart, with scalars in its presentation ring. -/
@[expose] def raw (A : LC) (i : Ch) : ModuleCat.{0} ((chartRings M X).obj i) :=
  (wholeRestriction.obj A.obj).obj i

@[expose] def along (A : LC) {i j : Ch} (a : i ⟶ j) :
    raw A i →ₛₗ[((chartRings M X).map a).hom] raw A j :=
  (wholeRestriction.obj A.obj).restrictₛₗ a

@[expose] def generator (A : LC) (i : Ch) (k : Fin (i.unop.a.len + 1))
    (m : Value ((evaluation M X).obj A.obj) (idx i)) : raw A i :=
  along A (vertex i k) (rawVertex A (idx i) m)

theorem generator_change (A : LC) {i j : Ch} (a : i ⟶ j)
    (m : Value ((evaluation M X).obj A.obj) (idx i)) :
    along A a (generator A i 0 m) = generator A j (firstImage a)
      (Value.change _ ((subst a).atLevel a.unop.levelLE) m) := by
  let P := wholeRestriction.obj A.obj
  let b := (ConnIndex.chartHom ((subst a).atLevel a.unop.levelLE) (𝟙 ⦋0⦌)).op
  let x := rawVertex A (idx i) m
  exact (P.map_comp_apply (vertex i 0) a x).symm.trans
    ((P.congr_map_apply (vertex_comp a) x).trans ((P.map_comp_apply b (vertex j (firstImage a)) x).trans
      (congrArg (along A (vertex j (firstImage a)))
        (evaluationEquiv_change A.obj ((subst a).atLevel a.unop.levelLE) m).symm)))

theorem generator_map {A B : LC} (φ : A ⟶ B) (i : (DeformationChart X)ᵒᵖ)
    (m : Value ((evaluation M X).obj A.obj) (idx i)) :
    ((wholeRestriction.map φ.hom).app i (generator A i 0 m) : raw B i) =
      generator B i 0 (Value.map ((evaluation M X).map φ.hom) (idx i) m) := by
  let f := wholeRestriction.map φ.hom
  refine (ConcreteCategory.congr_hom (f.naturality (vertex i 0)) (rawVertex A (idx i) m)).trans ?_
  exact congrArg (along B (vertex i 0)) (evaluationEquiv_map φ.hom (idx i) m).symm

theorem generator_span (A : LC) (i : Ch) (y : raw A i) :
    ∃ (n : ℕ) (b : Fin n → (chartRings M X).obj i)
      (x : Fin n → Value ((evaluation M X).obj A.obj) (idx i)),
      y = ∑ l, b l • generator A i 0 (x l) := by
  have := wholeRestriction_cartesian A.obj A.property.1 (vertex i 0)
  obtain ⟨n, b, x, he⟩ := chart_span _ (wholeRestriction.obj A.obj) (vertex i 0) y
  let e := rawVertex A (idx i)
  refine ⟨n, b, fun l ↦ e.symm (x l), he.trans ?_⟩
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (fun z ↦ b l • along A (vertex i 0) z)
    (e.apply_symm_apply (x l)).symm

/-- The relation in the double chart and its pullback along the edge from 0 to k. -/
theorem edge_relation (A : LC) (i : Ch) (k : Fin (i.unop.a.len + 1))
    (m : Value ((evaluation M X).obj A.obj) (idx i)) :
    ∃ (n : ℕ) (b : Fin n → ringAt M (idx i) 1)
      (x : Fin n → Value ((evaluation M X).obj A.obj) (idx i)),
      vertexSection A.obj (idx i) 1 m =
        ∑ l, (edgeFunction (idx i) (b l) • vertexSection A.obj (idx i) 0 (x l) :
          A.obj.obj (op (wholeChart ((idx i).chart ⦋1⦌)))) ∧
      generator A i k m = ∑ l, ((chartRings M X).map (edge i k)).hom (b l) •
        generator A i 0 (x l) := by
  let j := op ((idx i).chart ⦋1⦌)
  obtain ⟨n, b, x, he⟩ := generator_span A j (generator A j 1 m)
  have hv (l : Fin 2) (u : Value ((evaluation M X).obj A.obj) (idx i)) :
      generator A j l u = vertexSection A.obj (idx i) l u :=
    (vertexSection_apply _ _ _ _).symm
  have ha (l : Fin 2) (z : Fin (i.unop.a.len + 1)) (h : vertex j l ≫ edge i k = vertex i z)
      (u : Value ((evaluation M X).obj A.obj) (idx i)) :
      along A (edge i k) (generator A j l u) = generator A i z u :=
    let P := wholeRestriction.obj A.obj
    (P.map_comp_apply (vertex j l) (edge i k) _).symm.trans (P.congr_map_apply h _)
  have h₀ : vertex j 0 ≫ edge i k = vertex i 0 := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext (Category.id_comp _) (SimplexCategory.Hom.ext _ _ (by ext; rfl))
  have h₁ : vertex j 1 ≫ edge i k = vertex i k := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext (Category.id_comp _) (SimplexCategory.Hom.ext _ _ (by ext; rfl))
  refine ⟨n, b, x, (hv 1 m).symm.trans (he.trans ?_), (ha 1 k h₁ m).symm.trans
    ((congrArg (along A (edge i k)) he).trans ?_)⟩
  · exact Finset.sum_congr rfl fun l _ ↦ congrArg (fun z : raw A j ↦ b l • z) (hv 0 (x l))
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ ((along A (edge i k)).map_smulₛₗ (b l) _).trans
    (congrArg (fun z : raw A i ↦ ((chartRings M X).map (edge i k)).hom (b l) • z) (ha 0 0 h₀ (x l)))

@[expose] def scalar (M : IntegralModel c) (i : Ch) : S →+* (chartRings M X).obj i :=
  algebraMap S (deformationChartRing M i.unop)

/-- The ring comparison with a diagram of affine divided thickenings. The final
condition is the kernel bound from (III.4.3.5.4) before pulling back coefficients. -/
structure DividedCharts (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) where
  diagram : (DeformationChart X)ᵒᵖ ⥤ (RamifiedCrisObj M X.obj)ᵒᵖ
  affine (i) : IsAffine (diagram.obj i).unop.T.left
  p (i) : (chartRings M X).obj i →+* Γ((diagram.obj i).unop.T.left, ⊤)
  comm {i j} (a : i ⟶ j) (x : (chartRings M X).obj i) :
    res (diagram.map a).unop (p i x) = p j (((chartRings M X).map a).hom x)
  onto (i) : Function.Surjective (p i)
  base (i) (s : S) : p i (scalar M i s) =
    overSpecBAlgMap (T := (diagram.obj i).unop.T) ⊤ s.constantCoeff
  ker (i : Index X) (n : ℕ) (x : (chartRings M X).obj ((level X (3*n)).obj i)) :
    p _ x = 0 →
    scalar M ((level X n).obj i) PowerSeries.X ∣
      ((chartRings M X).map (lower i (three n))).hom x

namespace DividedCharts

variable (E : DividedCharts M X)

@[expose] def arrow {i j : Ch} (a : i ⟶ j) : (E.diagram.obj j).unop ⟶ (E.diagram.obj i).unop :=
  (E.diagram.map a).unop

/-- Evaluation on the quotient of one chart. -/
structure Evaluation (A : LC) (N : RamifiedCrisCrystal M X.obj) (i : Ch) where
  app : raw A i →+ N.sheaf.obj.obj (op (E.diagram.obj i).unop)
  smul (b : (chartRings M X).obj i) (x : raw A i) :
    app (b • x) = (N.modStruct (E.diagram.obj i).unop).smul (E.p i b) (app x)
  onto : Function.Surjective app
  ker (x : raw A i) : app x = 0 → VertexTensor.tmul (E.p i) (1 : Γ((E.diagram.obj i).unop.T.left, ⊤)) x = 0

variable {E}

/-- Use a single vertex to evaluate the whole simplex. -/
theorem evaluation_exists (A : LC) (N : RamifiedCrisCrystal M X.obj) (i : Ch)
    (t : ringAt M (idx i) 0 →+* Γ((E.diagram.obj i).unop.T.left, ⊤))
    (ht : ∀ b, t b = E.p i (((chartRings M X).map (vertex i 0)).hom b))
    (e : VertexTensor t Γ((E.diagram.obj i).unop.T.left, ⊤) (Value ((evaluation M X).obj A.obj) (idx i)) ≃+
      N.sheaf.obj.obj (op (E.diagram.obj i).unop))
    (he : ∀ b x, e (b • x) = (N.modStruct (E.diagram.obj i).unop).smul b (e x)) :
    ∃ w : E.Evaluation A N i, ∀ m, w.app (generator A i 0 m) = e (VertexTensor.tmul t 1 m) := by
  let P := wholeRestriction.obj A.obj
  let B := Γ((E.diagram.obj i).unop.T.left, ⊤)
  have hi : IsIso (Masullo.ADIV.chartPullback (chartRings M X) P (vertex i 0)) :=
    wholeRestriction_cartesian A.obj A.property.1 (vertex i 0)
  let t' : (chartRings M X).obj (op ((idx i).chart ⦋0⦌)) →+* B := t
  let f := LinearEquiv.ofBijective (Lifts.change (p := t') (q := E.p i) P (vertex i 0) ht)
    (change_bijective (p := t') (q := E.p i) P (vertex i 0) ht)
  let g := (retag t (rawVertex A (idx i))).trans f
  let u : raw A i →+ VertexTensor (E.p i) B (raw A i) :=
    AddMonoidHom.mk' (VertexTensor.tmul (E.p i) (1 : B)) (VertexTensor.tmul_add _ _)
  let v := g.symm.toAddEquiv.trans e
  refine ⟨⟨v.toAddMonoidHom.comp u, ?_, v.surjective.comp (unit_onto (E.p i) (E.onto i)), ?_⟩, ?_⟩
  · intro b x
    have hu : u (b • x) = E.p i b • u x :=
      (VertexTensor.tmul_smul (E.p i) b (1 : B) x).trans
        (VertexTensor.smul_tmul (E.p i) _ _ _).symm
    exact (congrArg v hu).trans ((congrArg e (g.symm.map_smul _ _)).trans (he _ _))
  · intro x hx
    exact v.injective (hx.trans (map_zero v).symm)
  intro m
  apply congrArg e
  apply g.symm_apply_eq.mpr
  exact ((congrArg f (retag_tmul t (rawVertex A (idx i)) 1 m)).trans
    (Lifts.change_tmul (p := t') (q := E.p i) P (vertex i 0) ht 1 (rawVertex A (idx i) m))).symm

theorem Evaluation.kernel {A : LC} {N : RamifiedCrisCrystal M X.obj}
    {i : Index X} {n : ℕ} (e : E.Evaluation A N ((level X (3*n)).obj i))
    (x : raw A ((level X (3*n)).obj i)) (hx : e.app x = 0) :
    ∃ y : raw A ((level X n).obj i), along A (lower i (three n)) x =
      scalar M ((level X n).obj i) PowerSeries.X • y := by
  let k := (level X (3*n)).obj i
  have hf : Module.Finite ((chartRings M X).obj k) (raw A k) := (chart_finite A k).1
  have hp : Module.Projective ((chartRings M X).obj k) (raw A k) := (chart_finite A k).2
  exact unit_kernel (E.p k) _ _ (E.ker i n) (along A _) x (e.ker x hx)

theorem Evaluation.scalar {A : LC} {N : RamifiedCrisCrystal M X.obj} {i : Ch}
    (e : E.Evaluation A N i) (s : S) (x : raw A i) :
    e.app (Points.scalar M i s • x) =
      (ULift.up s.constantCoeff : ULift.{1} (𝓞 H)) • e.app x := by
  let T := (E.diagram.obj i).unop
  let : Algebra (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) :=
    ((overSpecBAlgMap (T := T.T) ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := N.modStruct T
  have := N.scalarTower T
  exact (e.smul _ _).trans ((congrArg (fun b : Γ(T.T.left, ⊤) ↦ b • e.app x) (E.base i s)).trans
    (IsScalarTower.algebraMap_smul Γ(T.T.left, ⊤) (ULift.up s.constantCoeff) (e.app x)))

end DividedCharts

namespace DividedCharts.Evaluation

variable {E : DividedCharts M X} {A B : (IsLocallyFreeCrystal M X).FullSubcategory}
    {N L : RamifiedCrisCrystal M X.obj} {i j : (DeformationChart X)ᵒᵖ}

theorem natural (a : i ⟶ j) (u : E.Evaluation A N i) (v : E.Evaluation A N j)
    (h : ∀ m : Value ((evaluation M X).obj A.obj) (idx i), v.app (generator A j (firstImage a)
      (Value.change _ ((subst a).atLevel a.unop.levelLE) m)) =
      N.sheaf.obj.map (E.arrow a).op (u.app (generator A i 0 m))) (x : raw A i) :
    v.app (along A a x) = N.sheaf.obj.map (E.arrow a).op (u.app x) := by
  obtain ⟨n, b, y, rfl⟩ := generator_span A i x
  let w := (N.sheaf.obj.map (E.diagram.map a)).hom
  rw [map_sum, map_sum, map_sum]
  refine Eq.trans ?_ (map_sum w _ _).symm
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smulₛₗ, v.smul, u.smul, generator_change, h]
  refine Eq.trans ?_ (N.map_smul (E.arrow a) (E.p i (b l)) _).symm
  exact congrArg (fun z ↦ (N.modStruct (E.diagram.obj j).unop).smul z
    (w (u.app (generator A i 0 (y l))))) (E.comm a _).symm

@[expose] def coeffMap (φ : A ⟶ B) (i : (DeformationChart X)ᵒᵖ) :
    raw A i →ₗ[↑((chartRings M X).obj i)] raw B i :=
  ((wholeRestriction.map φ.hom).app i).hom

theorem coeff (φ : A ⟶ B) (u : E.Evaluation A N i) (v : E.Evaluation B L i)
    (f : N.sheaf.obj.obj (E.diagram.obj i) ⟶ L.sheaf.obj.obj (E.diagram.obj i))
    (hf : ∀ b x, f ((N.modStruct (E.diagram.obj i).unop).smul b x) =
      (L.modStruct (E.diagram.obj i).unop).smul b (f x))
    (h : ∀ m : Value ((evaluation M X).obj A.obj) (idx i), v.app (generator B i 0
      (Value.map ((evaluation M X).map φ.hom) (idx i) m)) = f (u.app (generator A i 0 m)))
    (x : raw A i) : v.app (coeffMap φ i x) = f (u.app x) := by
  obtain ⟨n, b, y, rfl⟩ := generator_span A i x
  rw [map_sum, map_sum, map_sum]
  refine Eq.trans ?_ (map_sum f.hom _ _).symm
  apply Finset.sum_congr rfl
  intro l _
  have he : coeffMap φ i (generator A i 0 (y l)) = _ := generator_map φ i (y l)
  rw [map_smul, v.smul, u.smul, he, h]
  exact (hf _ _).symm

end DividedCharts.Evaluation
