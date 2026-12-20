module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Universal

/-! Complete III.4.3.5.1, p. 335. On bounded affines the category of maps
into the diagram of divided envelopes contracts by natural transformations.
Pass from ring-valued points to actual maps using affine targets. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open CategoryTheory Opposite AlgebraicGeometry NumberField ChartLimit

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory}
    {D : Lifts M X.obj (chartRings M X)}
    {T : RamifiedCrisObj M X.obj}

local notation "Ch" => (DeformationChart X)ᵒᵖ

/-- The identity is joined to a constant functor by a zigzag of natural transformations. -/
@[expose] def Contracts (C : Type*) [Category* C] : Prop :=
  ∃ x : C, Relation.EqvGen (fun A B : C ⥤ C ↦ Nonempty (A ⟶ B)) (𝟭 C) ((Functor.const C).obj x)

/-- Every thickening has a cover on which maps to the diagram form a contractible category. -/
@[expose] def LocalContraction {I : Type 1} [Category.{0} I]
    (K : I ⥤ (RamifiedCrisObj M X.obj)ᵒᵖ) : Prop :=
  ∀ (T : RamifiedCrisObj M X.obj) (s : Sieve T),
    (∀ ⦃U : RamifiedCrisObj M X.obj⦄ (f : U ⟶ T), Contracts (CostructuredArrow K (op U)) → s f) →
      s ∈ ramifiedCrisTopology M X.obj T

namespace DividedCharts
open Lifts.Point

variable (E : DividedCharts M X)

/-- Actual morphisms to the divided envelopes, recorded by their maps on functions. -/
@[expose] def realized : Lifts M X.obj (chartRings M X) where
  ok T i p := ∃ f : T ⟶ (E.diagram.obj i).unop, ∀ z, res f (E.p i z) = p z
  stable u := by
    rintro i p ⟨f, hf⟩
    exact ⟨u ≫ f, fun z ↦ (res_comp f u _).trans (congrArg (res u) (hf z))⟩

private theorem detects_maps {i : Ch} {f g : T ⟶ (E.diagram.obj i).unop}
    (h : ∀ z, res f (E.p i z) = res g (E.p i z)) : f = g := by
  let V := (E.diagram.obj i).unop
  have := E.affine i
  have := V.isClosed
  have ht : f.t.left = g.t.left := by
    apply ext_of_isAffine
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := E.onto i x
    exact h z
  refine RamifiedCrisHom.ext (MorphismProperty.Over.Hom.ext ?_) (Over.OverMorphism.ext ht)
  rw [← cancel_mono V.i]
  exact f.comm.symm.trans ((congrArg (T.i ≫ ·) ht).trans g.comm)

local notation "Maps" => CostructuredArrow E.diagram (op T)

private def point (x : Maps) : E.realized.Point T :=
  ⟨x.left, (res x.hom.unop).comp (E.p x.left), x.hom.unop, fun _ ↦ rfl⟩

private def changePoint {x y : Maps} (u : x ⟶ y) :
    Lifts.Point.Arrow (E.point x) (E.point y) := by
  refine ⟨u.left, fun b ↦ ?_⟩
  have e : y.hom.unop ≫ E.arrow u.left = x.hom.unop :=
    congrArg Quiver.Hom.unop (CostructuredArrow.w u)
  exact (congrArg (fun k ↦ res k (E.p x.left b)) e.symm).trans
    ((res_comp _ _ _).trans (congrArg (res y.hom.unop) (E.comm u.left b)))

private def toMaps (x : E.realized.Point T) : Maps :=
  CostructuredArrow.mk (S := E.diagram) x.ok.choose.op

private def liftArrow {x y : E.realized.Point T} (u : Lifts.Point.Arrow x y) :
    E.toMaps x ⟶ E.toMaps y :=
  CostructuredArrow.homMk u.a (Quiver.Hom.unop_inj (E.detects_maps (i := x.i)
    (fun z ↦ (res_comp (E.arrow u.a) y.ok.choose _).trans
      ((congrArg (res y.ok.choose) (E.comm u.a z)).trans
        ((y.ok.choose_spec _).trans ((u.comm z).symm.trans (x.ok.choose_spec z).symm))))))

private def act (A : Diagram E.realized T) : Maps ⥤ Maps where
  obj x := E.toMaps (A.obj (E.point x))
  map u := E.liftArrow (A.map (E.changePoint u))
  map_id x := CostructuredArrow.hom_ext _ _ (A.unit (E.point x))
  map_comp u v := CostructuredArrow.hom_ext _ _ (A.chain (E.changePoint u) (E.changePoint v))

private def actTransform {A B : Diagram E.realized T} (a : Transformation A B) :
    E.act A ⟶ E.act B where
  app x := E.liftArrow (a.app (E.point x))
  naturality _ _ u := CostructuredArrow.hom_ext _ _ (a.square (E.changePoint u))

private def compareId (T : RamifiedCrisObj M X.obj) :
    E.act (identity E.realized T) ⟶ 𝟭 (CostructuredArrow E.diagram (op T)) where
  app x := CostructuredArrow.homMk (𝟙 x.left) (by
    have he : x.hom.unop = (E.point x).ok.choose :=
      E.detects_maps (i := x.left) (fun z ↦ ((E.point x).ok.choose_spec z).symm)
    change E.diagram.map (𝟙 x.left) ≫ x.hom = (E.point x).ok.choose.op
    rw [E.diagram.map_id, Category.id_comp]
    exact Quiver.Hom.unop_inj he)
  naturality x y u := CostructuredArrow.hom_ext _ _ ((Category.comp_id u.left).trans
    (Category.id_comp u.left).symm)

theorem contracts (h : Contractible E.realized T) : Contracts (CostructuredArrow E.diagram (op T)) := by
  obtain ⟨o, h⟩ := h
  refine ⟨E.toMaps o, .trans _ _ _ (.symm _ _ (.rel _ _ ⟨E.compareId T⟩)) ?_⟩
  have aux {A B : Diagram E.realized T}
      (k : Relation.EqvGen (fun A B ↦ Nonempty (Transformation A B)) A B) :
      Relation.EqvGen (fun P Q : Maps ⥤ Maps ↦ Nonempty (P ⟶ Q)) (E.act A) (E.act B) := by
    induction k with
    | rel _ _ a => exact .rel _ _ ⟨E.actTransform a.some⟩
    | refl => exact .refl _
    | symm _ _ _ e => exact .symm _ _ e
    | trans _ _ _ _ _ e f => exact .trans _ _ _ e f
  exact aux h

/-- The maps of affine rings are onto along changes of order. -/
theorem transition (i : Index X) (n : ℕ) :
    Function.Surjective (res (E.diagram.map ((step X n).app i)).unop) := by
  intro x
  obtain ⟨z, rfl⟩ := E.onto _ x
  obtain ⟨w, hw⟩ := (i.P.toRing_surjective_ker M i.a.len n.succPNat).1 z
  exact ⟨E.p _ (i.P.toRing M i.a.len (n + 1).succPNat w), (E.comm ((step X n).app i) _).trans
    (congrArg (E.p _) ((i.P.toRing_compatible M i.a.len w
      (show n.succPNat ≤ (n + 1).succPNat from Nat.le_succ _)).trans hw))⟩

open scoped TensorProduct

private theorem tmul_onto {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {N : Type 1} [AddCommGroup N] [Module A N] (h : Function.Surjective (algebraMap A B)) :
    Function.Surjective (fun x : N ↦ (1 : B) ⊗ₜ[A] x) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    obtain ⟨a, rfl⟩ := h b
    exact ⟨a • x, (TensorProduct.tmul_smul _ _ _).trans (by rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one])⟩
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, TensorProduct.tmul_add _ _ _⟩

private theorem restriction_onto {Z : RamifiedCrisObj M X.obj} (f : T ⟶ Z)
    (A : RamifiedCrisCrystal M X.obj) (hT : IsAffine T.T.left) (hZ : IsAffine Z.T.left)
    (hs : Function.Surjective (res f)) : Function.Surjective (A.sheaf.obj.map f.op) := by
  let : Algebra Γ(Z.T.left, ⊤) Γ(T.T.left, ⊤) := (res f).toAlgebra
  let := A.modStruct T
  let := A.modStruct Z
  intro x
  obtain ⟨w, hw⟩ := (A.baseChange_bijective f hT hZ).2 x
  obtain ⟨y, rfl⟩ := tmul_onto (A := ↑Γ(Z.T.left, ⊤)) (B := ↑Γ(T.T.left, ⊤)) hs w
  exact ⟨y, (one_smul Γ(T.T.left, ⊤) _).symm.trans hw⟩

/-- The ordinary limit takes a surjective tower of coefficient modules. -/
theorem step_surjective (A : RamifiedCrisCrystal M X.obj) (i : Index X) (n : ℕ) :
    Function.Surjective (A.sheaf.obj.map (E.diagram.map ((step X n).app i))) :=
  restriction_onto _ A (E.affine _) (E.affine _) (E.transition i n)

end DividedCharts

namespace Universal

variable {E : DividedCharts M X}

private def underlying (U : Universal E D) (x : E.realized.Point T) : D.Point T := by
  have he : (res x.ok.choose).comp (E.p x.i) = x.p := RingHom.ext x.ok.choose_spec
  exact ⟨x.i, x.p, he ▸ D.stable _ (U.lift x.i)⟩

private theorem promote (x : E.realized.Point T) (s : ℕ+) (h : x.i.unop.r ≤ s) :
    E.realized.ok T (atOrder x.i s) (x.p.comp ((chartRings M X).map (orderArrow x.i h)).hom) :=
  ⟨x.ok.choose ≫ E.arrow (orderArrow x.i h), fun b ↦
    (res_comp _ _ _).trans ((congrArg (res x.ok.choose) (E.comm (orderArrow x.i h) b)).trans
      (x.ok.choose_spec _))⟩

private theorem lists (U : Universal E D) (hT : IsAffine T.T.left) :
    AllLists E.realized T := by
  intro i hr y hy v hv
  obtain ⟨f, hf, _⟩ := U.represents i T hT hr y hy v hv
  exact ⟨(res f).comp (E.p i), ⟨f, fun _ ↦ rfl⟩, hf⟩

/-- Paper: Complete III.4.3.5.1, p. 335. Simultaneous changes of presentation,
simplex and precision yield a contractible category of maps on bounded affines. -/
theorem contracts (U : Universal E D) (hT : IsAffine T.T.left)
    (r : ℕ+) (hr : Bounded (X := X) T r)
    (detect : ∀ (x y : D.Point T) (a : x.i ⟶ y.i),
      (∀ k b, coords x k b = coords y (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) →
        ∀ z, x.p z = y.p (((chartRings M X).map a).hom z))
    (red : ∀ x : D.Point T, ∃ y : T.U.left ⟶ Scheme.Spec.obj x.i.unop.Y.left,
      y ≫ x.i.unop.Y.hom = T.U.hom ∧ Reduces (T := T) x.i y (coords x)) :
    Contracts (CostructuredArrow E.diagram (op T)) := by
  obtain ⟨Q, e, he⟩ := affine_presentation (X := X) T
  exact E.contracts (contractible Q e (U.lists hT) he hT r hr
    (fun x y ↦ detect (U.underlying x) (U.underlying y)) (fun x ↦ red (U.underlying x)) promote)

end Universal
end Masullo.ADIII.LTCrystals.Points
