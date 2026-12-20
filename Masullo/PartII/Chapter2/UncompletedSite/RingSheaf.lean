module

public import Masullo.Foundations.ChartSite.RingSheaf
public import Masullo.PartII.Chapter2.UncompletedSite.Topology

/-! # The structure sheaf of the site `𝒫_fac(X/A)`: étale descent of scalars, essential smallness.

Part of `Masullo.PartII.Chapter2.UncompletedSite`. The declarations instantiate
`Masullo.Foundations.ChartSite.RingSheaf` at the diagram of rings `levelFunctor f N k`. Only the
essential smallness of the presentations `(U, V)` and of the indices is proved here. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open TauCeti AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section RingSheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

/-- A compatible action of the constant ring `A` on a presheaf of rings. -/
@[expose] def ScalarAction (A : Type u) [CommRing A] (O : Cᵒᵖ ⥤ RingCat.{u}) :=
  Foundations.ChartSite.ScalarAction A O

namespace ScalarAction

/-- An action of `A` from its structure maps and their compatibility with restriction. -/
@[expose, reducible] def mk {A : Type u} [CommRing A] {O : Cᵒᵖ ⥤ RingCat.{u}}
    (hom : ∀ Y : Cᵒᵖ, A →+* O.obj Y)
    (map : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), (O.map g).hom.comp (hom Y) = hom Y') : ScalarAction A O :=
  Foundations.ChartSite.ScalarAction.mk hom map

/-- The structure map `A → O(Y)` of an action. -/
@[expose, reducible] def hom {A : Type u} [CommRing A] {O : Cᵒᵖ ⥤ RingCat.{u}}
    (φ : ScalarAction A O) (Y : Cᵒᵖ) : A →+* O.obj Y :=
  Foundations.ChartSite.ScalarAction.hom φ Y

/-- The structure maps of an action are compatible with restriction. -/
theorem map {A : Type u} [CommRing A] {O : Cᵒᵖ ⥤ RingCat.{u}} (φ : ScalarAction A O)
    {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') : (O.map g).hom.comp (φ.hom Y) = φ.hom Y' :=
  Foundations.ChartSite.ScalarAction.map φ g

end ScalarAction

/-- The presheaf of `A`-modules underlying a presheaf of `O`-modules. -/
@[expose] def ScalarAction.presheaf {O : Cᵒᵖ ⥤ RingCat.{u}} (φ : ScalarAction A O) :
    PresheafOfModules.{u} O ⥤ Cᵒᵖ ⥤ ModuleCat.{u} A :=
  Foundations.ChartSite.ScalarAction.presheaf φ

/-- The sheaf of `A`-modules underlying a sheaf of `O`-modules. -/
@[expose] def ScalarAction.sheaf {O : Sheaf J RingCat.{u}} (φ : ScalarAction A O.obj) :
    SheafOfModules.{u} O ⥤ Sheaf J (ModuleCat.{u} A) :=
  Foundations.ChartSite.ScalarAction.sheaf φ

/-- Passing to the underlying sheaf of `A`-modules is additive. -/
instance instAdditiveScalarSheaf {O : Sheaf J RingCat.{u}} (φ : ScalarAction A O.obj) :
    φ.sheaf.Additive :=
  Foundations.ChartSite.instAdditiveScalarSheaf φ

end RingSheaf

namespace EtaleChart

variable (f) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. "By étale descent on each `T_i`, `O_fac` is a
sheaf." -/
theorem sections_isSheaf :
    Presheaf.IsSheaf (topology f N k) (sections f N k ⋙ forget₂ CommRingCat RingCat) :=
  Foundations.ChartSite.EtaleChart.sections_isSheaf (levelFunctor f N k)

variable (f) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. The structure sheaf `O_fac` as a sheaf of
rings. -/
@[expose] def ringSheaf : Sheaf (topology f N k) RingCat.{u} :=
  Foundations.ChartSite.EtaleChart.ringSheaf (levelFunctor f N k)

/-- The structure map `A → B^a_{U,V,r} → Γ(W, O_W)`. -/
@[expose] def scalars (Y : EtaleChart f N k) : A →+* Y.W.left.unop :=
  Foundations.ChartSite.EtaleChart.scalars (levelFunctor f N k) Y

variable {N k} in
/-- The structure maps from `A` are compatible with restriction. -/
theorem scalars_comp {Y' Y : EtaleChart f N k} (g : Y' ⟶ Y) :
    g.pullback.hom.comp (scalars N k Y) = scalars N k Y' :=
  Foundations.ChartSite.EtaleChart.scalars_comp g

variable (f) in
/-- The ring `A` acts on `O_fac`. -/
@[expose] def scalarAction : ScalarAction A (ringSheaf f N k).obj :=
  Foundations.ChartSite.EtaleChart.scalarAction (levelFunctor f N k)

variable (f) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. The structure sheaf `O_fac` as a sheaf of
`A`-modules. -/
@[expose] def structureSheaf : Sheaf (topology f N k) (ModuleCat.{u} A) :=
  Foundations.ChartSite.EtaleChart.structureSheaf (levelFunctor f N k)

end EtaleChart

/-! ### Essential smallness -/

private theorem essentiallySmall_of_representatives {C : Type*} [Category.{u} C]
    (S : Type u) (s : S → C) (h : ∀ c, ∃ x, Nonempty (c ≅ s x)) : EssentiallySmall.{u} C := by
  rw [essentiallySmall_iff]
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  obtain ⟨x, ⟨e⟩⟩ := h ((fromSkeleton C).obj y)
  exact ⟨x, toSkeleton_eq_iff.mpr ⟨e.symm⟩⟩

private theorem Chart.exists_transport (C : Chart f) {U' : X.AffineEtale} (e : C.U ≅ U') :
    ∃ (V : Finset U'.left.unop) (h : Function.Surjective (MvPolynomial.eval₂Hom
      (chartScalars f U') (Subtype.val : V → U'.left.unop))),
      Nonempty (C ≅ ⟨U', V, h⟩) := by
  classical
  have h1 (x) : e.hom.left.unop (e.inv.left.unop x) = x := by
    have h : e.inv.left.unop ≫ e.hom.left.unop = 𝟙 _ :=
      congrArg (fun t => t.left.unop) e.hom_inv_id
    exact congrArg (fun t => t.hom x) h
  have h2 (x) : e.inv.left.unop (e.hom.left.unop x) = x := by
    have h : e.hom.left.unop ≫ e.inv.left.unop = 𝟙 _ :=
      congrArg (fun t => t.left.unop) e.inv_hom_id
    exact congrArg (fun t => t.hom x) h
  let V := C.V.image (fun v => e.inv.left.unop v)
  have hmem (v : C.V) : e.inv.left.unop v.val ∈ V := Finset.mem_image_of_mem _ v.property
  refine ⟨V, fun y => ?_, ⟨?_⟩⟩
  · obtain ⟨x, hx⟩ := C.generates (e.hom.left.unop y)
    refine ⟨MvPolynomial.rename (fun v : C.V => (⟨_, hmem v⟩ : V)) x, ?_⟩
    rw [← h2 y, ← hx, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename,
      ← chartScalars_comp f e.inv]
    exact (MvPolynomial.hom_eval₂ x (chartScalars f C.U) e.inv.left.unop.hom _).symm
  · exact
      { hom := (⟨e.inv, fun v hv => hmem ⟨v, hv⟩⟩ : Chart.Hom _ _)
        inv := (⟨e.hom, fun v hv => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
          rw [h1]
          exact hw⟩ : Chart.Hom _ _)
        hom_inv_id := Chart.Hom.ext e.hom_inv_id
        inv_hom_id := Chart.Hom.ext e.inv_hom_id }

/-- The presentations `(U, V)` form an essentially small category. -/
instance instEssentiallySmallChart : EssentiallySmall.{u} (Chart f) := by
  let M := SmallModel.{u} X.AffineEtale
  let U (x : M) : X.AffineEtale := (equivSmallModel.{u} X.AffineEtale).inverse.obj x
  refine essentiallySmall_of_representatives
    (Σ x : M, {V : Finset (U x).left.unop // Function.Surjective (MvPolynomial.eval₂Hom
      (chartScalars f (U x)) (Subtype.val : V → (U x).left.unop))})
    (fun x => ⟨U x.1, x.2.val, x.2.property⟩) fun C => ?_
  obtain ⟨V, h, e⟩ := C.exists_transport ((equivSmallModel.{u} X.AffineEtale).unitIso.app C.U)
  exact ⟨⟨_, V, h⟩, e⟩

/-- The indices `(U, V, a, r)` form an essentially small category. -/
instance instEssentiallySmallIndex : EssentiallySmall.{u} (Index f) := by
  let M := SmallModel.{u} (Chart f)
  let e := equivSmallModel.{u} (Chart f)
  refine essentiallySmall_of_representatives ((M × ℕ) × ℕ+)
    (fun x => ((e.inverse.obj x.1.1, .mk x.1.2), OrderDual.toDual x.2)) fun i => ?_
  refine ⟨((e.functor.obj i.1.1, i.1.2.len), OrderDual.ofDual i.2), ⟨?_⟩⟩
  exact Iso.prod (Iso.prod (e.unitIso.app i.1.1) (Iso.refl _)) (Iso.refl _)

/-- Isomorphic indices give isomorphic schemes `T_i`. -/
instance instIsIsoChartSchemeMap {i j : Index f} (g : i ⟶ j) [IsIso g] :
    IsIso (chartSchemeMap N k g) :=
  Foundations.ChartSite.instIsIsoChartSchemeMap (levelFunctor f N k) g

variable {N k} in
/-- The global prismatic site is essentially small. -/
instance instEssentiallySmallEtaleChart : EssentiallySmall.{u} (EtaleChart f N k) :=
  Foundations.ChartSite.instEssentiallySmallEtaleChart (D := levelFunctor f N k)

end Masullo.PartII.Chapter2
