module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Reduction
public import Masullo.PartIII.Chapter4.LubinTateCrystals_Points

/-! Complete (III.4.3.5.4), pp. 334–335. A levelwise quotient identifies the two limits
when its kernel at order 3r − 2 maps to zero at order r. The map on compatible
families is natural for the whole category of presentations and simplices. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.ChartLimit

open CategoryTheory Opposite NumberField IsDedekindDomain AlgebraicGeometry
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

section Orders

variable {H : Type} [Field H] [NumberField H]
    {X : (smoothBSchemes H).FullSubcategory}
    {B : Type 1} [CommRing B]
    {G K : (DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} B}

/-- Change the order while retaining the presentation and simplex. -/
@[expose] def lower (i : Index X) {n m : ℕ} (h : n ≤ m) :
    (level X m).obj i ⟶ (level X n).obj i :=
  (ConnIndex.chartHom (i.P.idHom.atLevel (show n.succPNat ≤ m.succPNat from Nat.succ_le_succ h))
    (𝟙 i.a)).op

private theorem lower_comp (i : Index X) {n m k : ℕ} (h : n ≤ m) (e : m ≤ k) :
    lower i e ≫ lower i h = lower i (h.trans e) := by
  apply Quiver.Hom.unop_inj
  exact DeformationChartHom.ext (Category.id_comp _) (Category.id_comp _)

private theorem compatible_lower (i : Index X) (x : families (level X) (step X) G i)
    {n m : ℕ} (h : n ≤ m) : G.map (lower i h) (x.val m) = x.val n := by
  induction h with
  | refl =>
    change G.map (𝟙 ((level X n).obj i)) (x.val n) = x.val n
    rw [G.map_id]
    rfl
  | @step m h ih =>
    have e : lower i (Nat.le.step h) = (step X m).app i ≫ lower i h :=
      (lower_comp i h (Nat.le_succ _)).symm
    rw [e, G.map_comp, ModuleCat.comp_apply, x.property, ih]

theorem three (n : ℕ) : n ≤ 3 * n := by omega

private theorem families_iso (φ : G ⟶ K) (i : Index X)
    (hs : ∀ n, Function.Surjective (φ.app ((level X n).obj i)))
    (hk : ∀ n (x : G.obj ((level X (3*n)).obj i)),
      φ.app _ x = 0 → G.map (lower i (three n)) x = 0) :
    IsIso (((diagrams (level X) (step X)).map φ).app i) := by
  have eq {n : ℕ} (x y : G.obj ((level X (3*n)).obj i)) (h : φ.app _ x = φ.app _ y) :
      G.map (lower i (three n)) x = G.map (lower i (three n)) y := by
    have he := hk n (x - y) (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at he
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    apply Subtype.ext
    funext n
    exact (compatible_lower i x (three n)).symm.trans ((eq _ _
      (congrArg (fun z : families (level X) (step X) K i ↦ z.val (3*n)) h)).trans
      (compatible_lower i y (three n)))
  intro y
  choose x hx using fun n ↦ hs n (y.val n)
  let z := fun n ↦ G.map (lower i (three n)) (x (3*n))
  have hz (n : ℕ) : G.map ((step X n).app i) (z (n+1)) = z n := by
    have e : 3*n ≤ 3*(n+1) := by omega
    have h : φ.app _ (G.map (lower i e) (x (3*(n+1)))) = φ.app _ (x (3*n)) := by
      rw [← ModuleCat.comp_apply, φ.naturality, ModuleCat.comp_apply, hx, hx]
      exact compatible_lower i y e
    refine Eq.trans ?_ (eq _ _ h)
    change G.map (lower i (Nat.le_succ n)) (G.map (lower i (three (n+1))) _) = _
    rw [← ModuleCat.comp_apply, ← G.map_comp, lower_comp, ← ModuleCat.comp_apply,
      ← G.map_comp, lower_comp]
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  funext n
  change φ.app _ (G.map (lower i (three n)) (x (3*n))) = _
  rw [← ModuleCat.comp_apply, φ.naturality, ModuleCat.comp_apply, hx]
  exact compatible_lower i y _

end Orders

section Comparison

variable {H : Type} [Field H] [NumberField H]
    {X : (smoothBSchemes H).FullSubcategory}
    {A B : Type 1} [CommRing A] [CommRing B] (q : A →+* B)
    {C : Type*} [Category* C]
    (G : C ⥤ ((DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} A))
    (K : C ⥤ ((DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} B))

/-- A comparison before scalar extension. -/
structure Comparison where
  app (c : C) (i : (DeformationChart X)ᵒᵖ) :
    (G.obj c).obj i ⟶ (ModuleCat.restrictScalars.{1, 1, 1} q).obj ((K.obj c).obj i)
  chart (c : C) {i j : (DeformationChart X)ᵒᵖ} (a : i ⟶ j) (x : (G.obj c).obj i) :
    app c j ((G.obj c).map a x) = (K.obj c).map a (app c i x)
  coeff {c d : C} (f : c ⟶ d) (i : (DeformationChart X)ᵒᵖ) (x : (G.obj c).obj i) :
    app d i ((G.map f).app i x) = (K.map f).app i (app c i x)
  onto (c : C) (i : (DeformationChart X)ᵒᵖ) : Function.Surjective (app c i)
  kernel (c : C) (i : Index X) (n : ℕ) (x : (G.obj c).obj ((level X (3*n)).obj i)) :
    app c _ x = 0 →
      (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.app _
        ((G.obj c).map (lower i (three n)) x) = 0

variable {G K q}

private def Comparison.induced (u : Comparison q G K) : reduced q G ⟶ K where
  app c :=
    { app := fun i ↦ ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).homEquiv _ _).symm (u.app c i)
      naturality := by
        intro i j a
        let e := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q
        refine (e.homEquiv_naturality_left_symm ((G.obj c).map a) (u.app c j)).symm.trans
          ((congrArg (e.homEquiv _ _).symm ?_).trans
            (e.homEquiv_naturality_right_symm (u.app c i) ((K.obj c).map a)))
        exact ModuleCat.hom_ext (LinearMap.ext (u.chart c a)) }
  naturality := by
    intro c d f
    apply NatTrans.ext
    funext i
    let e := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q
    refine (e.homEquiv_naturality_left_symm ((G.map f).app i) (u.app d i)).symm.trans
      ((congrArg (e.homEquiv _ _).symm ?_).trans
        (e.homEquiv_naturality_right_symm (u.app c i) ((K.map f).app i)))
    exact ModuleCat.hom_ext (LinearMap.ext (u.coeff f i))

private theorem unit_surj (hs : Function.Surjective q) (V : ModuleCat.{1} A) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.app V) := by
  let := q.toAlgebra
  intro z
  suffices ∃ x : V, (1 : B) ⊗ₜ[A] x = z by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, (ModuleCat.extendRestrictScalarsAdj_unit_app_apply.{1,1,1} q V x).trans hx⟩
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨a • x, (TensorProduct.smul_tmul a (1 : B) x).symm.trans
      (congrArg (· ⊗ₜ[A] x) (mul_one _))⟩
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x+y, TensorProduct.tmul_add _ _ _⟩

private theorem induced_iso (u : Comparison q G K) (hs : Function.Surjective q) (c : C) (i : Index X) :
    IsIso (((diagrams (level X) (step X)).map (u.induced.app c)).app i) := by
  let e := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q
  have he (j) (z : (G.obj c).obj j) :
      (u.induced.app c).app j (e.unit.app _ z) = u.app c j z :=
    ConcreteCategory.congr_hom ((e.homEquiv_unit _ _ ((u.induced.app c).app j)).symm.trans
      ((e.homEquiv _ _).apply_symm_apply (u.app c j))) z
  apply families_iso
  · intro n y
    obtain ⟨x, hx⟩ := u.onto c ((level X n).obj i) y
    exact ⟨e.unit.app _ x, (he _ _).trans hx⟩
  intro n x hx
  obtain ⟨z, hz⟩ := unit_surj hs ((G.obj c).obj ((level X (3*n)).obj i)) x
  have hz' : u.app c _ z = 0 := (he _ _).symm.trans
    ((congrArg ((u.induced.app c).app _) hz).trans hx)
  exact (congrArg (((reduced q G).obj c).map (lower i (three n))) hz.symm).trans
    ((ConcreteCategory.congr_hom (e.unit.naturality ((G.obj c).map (lower i (three n)))).symm z).trans
      (u.kernel c i n z hz'))

/-- Paper: Complete III.4.3.5.1, p. 335. Pass to the limit before forming the Roos
complex, using order 3r − 2 to remove the kernel at r. -/
theorem Comparison.iso (u : Comparison q G K) (hs : Function.Surjective q) :
    Nonempty (model (level X) (step X) (reduced q G) ≅ model (level X) (step X) K) := by
  let t := Functor.whiskerRight u.induced (diagrams (level X) (step X))
  have hi (c : C) : IsIso (t.app c) :=
    by
      have : ∀ i, IsIso ((t.app c).app i) := induced_iso u hs c
      exact NatIso.isIso_of_isIso_app _
  have ht := NatIso.isIso_of_isIso_app t
  exact ⟨Functor.isoWhiskerRight (asIso t)
    (Roos.complexFunctor ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)⟩

end Comparison
