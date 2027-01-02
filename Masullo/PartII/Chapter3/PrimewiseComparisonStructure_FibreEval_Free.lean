module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Points
public import Masullo.PartII.Chapter2.UncompletedSite.Charts
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Free tests on affine charts

A free test on a presentation carries a lift of each generator at each vertex and maps uniquely
to every other test with such lifts. The universal property makes these tests a diagram on all
presentations and degrees. Over a test with affine label, the category of free tests mapping to
it is contracted by adding a vertex, passing to that vertex and enlarging the generating set.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open PrimeComparison CompletedSupplements Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 (Chart chartScalars)

universe u

section Cone

/-- Add an initial vertex to a simplex. -/
private def cone : SimplexCategory ⥤ SimplexCategory where
  obj a := SimplexCategory.mk (a.len + 1)
  map {a b} θ := SimplexCategory.mkHom
    { toFun := Fin.cases 0 fun k => (θ.toOrderHom k).succ
      monotone' := by
        intro i j
        induction i using Fin.cases with
        | zero => exact fun _ => Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact fun h => (Nat.not_succ_le_zero _ h).elim
          | succ j =>
            exact fun h => Fin.succ_le_succ_iff.mpr (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)) }
  map_id a := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    induction i using Fin.cases <;> rfl
  map_comp θ η := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    induction i using Fin.cases <;> rfl

private def base (a : SimplexCategory) : a ⟶ cone.obj a :=
  SimplexCategory.mkHom ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

private def apex (a : SimplexCategory) : SimplexCategory.mk 0 ⟶ cone.obj a :=
  SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private theorem base_natural {a b : SimplexCategory} (θ : a ⟶ b) :
    θ ≫ base b = base a ≫ cone.map θ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

private theorem apex_natural {a b : SimplexCategory} (θ : a ⟶ b) :
    apex b = apex a ≫ cone.map θ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

end Cone

variable {A₀ : Type u} [CommRing A₀] {G₀ : AllOrders.Prism A₀} {X : Scheme.{u}}
  {A : Type u} [CommRing A] {G : GlobalPrism A}

section Family

local notation "ℰ" => Scheme.AffineEtale.Spec X

/-- Tests on all presentations and degrees, free on lifts of the generators at the vertices. -/
structure FreeTests (f₀ : X ⟶ Spec (CommRingCat.of (A₀ ⧸ G₀.I)))
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes) where
  test : Chart f₀ → SimplexCategory → PrismTest f N p
  label (C : Chart f₀) (a : SimplexCategory) : (test C a).space ⟶ (ℰ).obj C.U
  gen (C : Chart f₀) (a : SimplexCategory) : C.Variables a.len → (test C a).ring
  residue (C : Chart f₀) (a : SimplexCategory)
    (ρ : C.U.left.unop →+* (test C a).ring ⧸ cartierIdeal G p (test C a).ring)
    (hρ : IsMark (test C a) (label C a) ρ) (i : C.Variables a.len) :
    Ideal.Quotient.mk _ (gen C a i) = ρ i.2.val
  univ (C : Chart f₀) (a : SimplexCategory) (t : PrismTest f N p) (g : t.space ⟶ (ℰ).obj C.U)
    (ρ : C.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring) (hρ : IsMark t g ρ)
    (s : C.Variables a.len → t.ring) (hs : ∀ i, Ideal.Quotient.mk _ (s i) = ρ i.2.val) :
    ∃! h : test C a ⟶ t, PrismTest.Hom.space h ≫ label C a = g ∧
      ∀ i, (PrismTest.Hom.ring h).hom (gen C a i) = s i

end Family

variable {f₀ : X ⟶ Spec (CommRingCat.of (A₀ ⧸ G₀.I))}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

local notation "ℰ" => Scheme.AffineEtale.Spec X

/-- The presentations with their maps lifted to the universe of the tests. -/
@[expose] def Charts (f₀ : X ⟶ Spec (CommRingCat.of (A₀ ⧸ G₀.I))) : Type (u+1) :=
  ULiftHom.{u+1} (Chart f₀)

/-- The category of presentations, with maps in the universe of the tests. -/
instance instSmallCategoryFibreCharts : SmallCategory (Charts f₀) :=
  inferInstanceAs (Category.{u+1} (ULiftHom.{u+1} (Chart f₀)))

namespace Charts

/-- A presentation as an object of the lifted category. -/
@[expose] def up (C : Chart f₀) : Charts f₀ := C

/-- The underlying presentation. -/
@[expose] def down (C : Charts f₀) : Chart f₀ := C

/-- A map of presentations in the lifted category. -/
@[expose] def homUp {C D : Charts f₀} (φ : down C ⟶ down D) : C ⟶ D := ULift.up φ

/-- The underlying map of presentations. -/
@[expose] def homDown {C D : Charts f₀} (φ : C ⟶ D) : down C ⟶ down D := ULift.down φ

theorem hom_ext {C D : Charts f₀} {φ ψ : C ⟶ D} (h : homDown φ = homDown ψ) : φ = ψ :=
  ULift.down_injective h

/-- Forget the change of universe. -/
@[expose] def forget (f₀ : X ⟶ Spec (CommRingCat.of (A₀ ⧸ G₀.I))) : Charts f₀ ⥤ Chart f₀ where
  obj := down
  map := homDown

end Charts

namespace FreeTests

variable (F : FreeTests f₀ f N p)

theorem hom_ext {C : Chart f₀} {a : SimplexCategory} {t : PrismTest f N p}
    {h h' : F.test C a ⟶ t}
    (e : PrismTest.Hom.space h ≫ F.label C a = PrismTest.Hom.space h' ≫ F.label C a)
    (e' : ∀ i, (PrismTest.Hom.ring h).hom (F.gen C a i) =
      (PrismTest.Hom.ring h').hom (F.gen C a i)) : h = h' := by
  obtain ⟨ρ, hρ⟩ := exists_isMark (F.test C a) (F.label C a)
  refine (F.univ C a t _ _ (hρ.map h) (fun i => (PrismTest.Hom.ring h).hom (F.gen C a i))
    fun i => ?_).unique ⟨rfl, fun _ => rfl⟩ ⟨e.symm, fun i => (e' i).symm⟩
  exact congrArg (cartierMap (PrismTest.Hom.ring h)) (F.residue C a ρ hρ i)

theorem exists_map {C D : Chart f₀} {a b : SimplexCategory} (g : C ⟶ D) (θ : a ⟶ b) :
    ∃ h : F.test C a ⟶ F.test D b,
      PrismTest.Hom.space h ≫ F.label C a = F.label D b ≫ (ℰ).map g.base ∧
      ∀ i, (PrismTest.Hom.ring h).hom (F.gen C a i) = F.gen D b (Chart.substitute g θ i) := by
  obtain ⟨ρ, hρ⟩ := exists_isMark (F.test D b) (F.label D b)
  exact (F.univ C a _ _ _ (hρ.label g.base) (fun i => F.gen D b (Chart.substitute g θ i))
    fun i => F.residue D b ρ hρ _).exists

/-- The diagram of free tests on all presentations and degrees. -/
@[expose] def functor : Charts f₀ × SimplexCategory ⥤ PrismTest f N p where
  obj i := F.test i.1.down i.2
  map φ := (F.exists_map (Charts.homDown φ.1) φ.2).choose
  map_id i := by
    have h := (F.exists_map (Charts.homDown (𝟙 i.1)) (𝟙 i.2)).choose_spec
    refine F.hom_ext (h.1.trans ?_) fun j => h.2 j
    refine (congrArg (F.label _ _ ≫ ·) ((ℰ).map_id _)).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {i j k} φ ψ := by
    have h := (F.exists_map (Charts.homDown (φ ≫ ψ).1) (φ ≫ ψ).2).choose_spec
    have h₁ := (F.exists_map (Charts.homDown φ.1) φ.2).choose_spec
    have h₂ := (F.exists_map (Charts.homDown ψ.1) ψ.2).choose_spec
    refine F.hom_ext (h.1.trans ?_) fun l => (h.2 l).trans ?_
    · refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁.1).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ _) h₂.1).symm
      exact (congrArg (F.label _ _ ≫ ·) ((ℰ).map_comp _ _)).trans (Category.assoc _ _ _).symm
    · exact ((congrArg (PrismTest.Hom.ring _).hom (h₁.2 l)).trans (h₂.2 _)).symm

theorem functor_label {i j : Charts f₀ × SimplexCategory} (φ : i ⟶ j) :
    PrismTest.Hom.space (F.functor.map φ) ≫ F.label i.1.down i.2 =
      F.label j.1.down j.2 ≫ (ℰ).map (Charts.homDown φ.1).base :=
  (F.exists_map (Charts.homDown φ.1) φ.2).choose_spec.1

theorem functor_gen {i j : Charts f₀ × SimplexCategory} (φ : i ⟶ j)
    (l : i.1.down.Variables i.2.len) :
    (PrismTest.Hom.ring (F.functor.map φ)).hom (F.gen i.1.down i.2 l) =
      F.gen j.1.down j.2 (Chart.substitute (Charts.homDown φ.1) φ.2 l) :=
  (F.exists_map (Charts.homDown φ.1) φ.2).choose_spec.2 l

section Contraction

variable {t : PrismTest f N p} {C₀ : Chart f₀}
  (e : t.space ≅ (Scheme.AffineEtale.Spec X).obj C₀.U)

local notation "𝒥" => CostructuredArrow F.functor t

/-- The label of an arrow into a test with affine label. -/
private def lab (j : 𝒥) : C₀.U ⟶ (Charts.down j.left.1).U :=
  (ℰ).preimage (e.inv ≫ PrismTest.Hom.space j.hom ≫ F.label _ _)

private theorem lab_map (j : 𝒥) : e.hom ≫ (ℰ).map (F.lab e j) =
    PrismTest.Hom.space j.hom ≫ F.label (Charts.down j.left.1) j.left.2 := by
  refine (congrArg (e.hom ≫ ·) ((ℰ).map_preimage _)).trans ?_
  exact e.hom_inv_id_assoc _

/-- The lifts of the generators given by an arrow into a test. -/
private def lifts (j : 𝒥) (i : (Charts.down j.left.1).Variables j.left.2.len) : t.ring :=
  (PrismTest.Hom.ring j.hom).hom (F.gen _ _ i)

private theorem lifts_residue {ρ : C₀.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring}
    (hρ : IsMark t e.hom ρ) (j : 𝒥) (i : (Charts.down j.left.1).Variables j.left.2.len) :
    Ideal.Quotient.mk _ (F.lifts j i) = ρ ((F.lab e j).left.unop i.2.val) := by
  obtain ⟨σ, hσ⟩ := exists_isMark (F.test (Charts.down j.left.1) j.left.2) (F.label _ _)
  have h := hρ.label (F.lab e j)
  have h' : IsMark t (e.hom ≫ (ℰ).map (F.lab e j)) ((cartierMap (PrismTest.Hom.ring j.hom)).comp σ) :=
    (congrArg (fun k => IsMark t k _) (F.lab_map e j)).mpr (hσ.map j.hom)
  exact (congrArg (cartierMap (PrismTest.Hom.ring j.hom)) (F.residue _ _ σ hσ i)).trans
    (RingHom.congr_fun (h'.unique h) i.2.val)

private theorem lab_natural {j j' : 𝒥} (ψ : j ⟶ j') :
    F.lab e j' ≫ (Charts.homDown ψ.left.1).base = F.lab e j := by
  apply (ℰ).map_injective
  rw [← cancel_epi e.hom, F.lab_map, (ℰ).map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (F.lab_map e j')).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (F.functor_label ψ.left).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ F.label _ _) (congrArg PrismTest.Hom.space (CostructuredArrow.w ψ))

private theorem lifts_natural {j j' : 𝒥} (ψ : j ⟶ j')
    (i : (Charts.down j.left.1).Variables j.left.2.len) :
    F.lifts j' (Chart.substitute (Charts.homDown ψ.left.1) ψ.left.2 i) = F.lifts j i := by
  refine (congrArg (PrismTest.Hom.ring j'.hom).hom (F.functor_gen ψ.left i)).symm.trans ?_
  exact congrArg (fun h : F.functor.obj j.left ⟶ t => (PrismTest.Hom.ring h).hom (F.gen _ _ i))
    (CostructuredArrow.w ψ)

private def arrowMk {j j' : 𝒥} (φ : j.left ⟶ j'.left)
    (h : F.lab e j' ≫ (Charts.homDown φ.1).base = F.lab e j)
    (h' : ∀ i, F.lifts j' (Chart.substitute (Charts.homDown φ.1) φ.2 i) = F.lifts j i) : j ⟶ j' :=
  CostructuredArrow.homMk φ (by
    refine F.hom_ext ?_ fun i => ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (F.functor_label φ)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (F.lab_map e j')).symm.trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (F.lab_map e j))
      exact congrArg (e.hom ≫ ·) (((ℰ).map_comp _ _).symm.trans (congrArg (ℰ).map h))
    · exact (congrArg (PrismTest.Hom.ring j'.hom).hom (F.functor_gen φ i)).trans (h' i))

private theorem exists_point {ρ : C₀.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring}
    (hρ : IsMark t e.hom ρ) (C : Chart f₀) (a : SimplexCategory) (γ : C₀.U ⟶ C.U)
    (s : C.Variables a.len → t.ring)
    (hs : ∀ i, Ideal.Quotient.mk _ (s i) = ρ (γ.left.unop i.2.val)) :
    ∃ h : F.test C a ⟶ t, PrismTest.Hom.space h ≫ F.label C a = e.hom ≫ (ℰ).map γ ∧
      ∀ i, (PrismTest.Hom.ring h).hom (F.gen C a i) = s i :=
  (F.univ C a t _ _ (hρ.label γ) s hs).exists

private def pt {ρ : C₀.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring}
    (hρ : IsMark t e.hom ρ) (C : Chart f₀) (a : SimplexCategory) (γ : C₀.U ⟶ C.U)
    (s : C.Variables a.len → t.ring)
    (hs : ∀ i, Ideal.Quotient.mk _ (s i) = ρ (γ.left.unop i.2.val)) : 𝒥 :=
  CostructuredArrow.mk (S := F.functor) (Y := (Charts.up C, a))
    (F.exists_point e hρ C a γ s hs).choose

private theorem pt_lab {ρ : C₀.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring}
    (hρ : IsMark t e.hom ρ) (C : Chart f₀) (a : SimplexCategory) (γ : C₀.U ⟶ C.U)
    (s : C.Variables a.len → t.ring)
    (hs : ∀ i, Ideal.Quotient.mk _ (s i) = ρ (γ.left.unop i.2.val)) :
    F.lab e (F.pt e hρ C a γ s hs) = γ := by
  apply (ℰ).map_injective
  rw [← cancel_epi e.hom, F.lab_map]
  exact (F.exists_point e hρ C a γ s hs).choose_spec.1

private theorem pt_lifts {ρ : C₀.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring}
    (hρ : IsMark t e.hom ρ) (C : Chart f₀) (a : SimplexCategory) (γ : C₀.U ⟶ C.U)
    (s : C.Variables a.len → t.ring)
    (hs : ∀ i, Ideal.Quotient.mk _ (s i) = ρ (γ.left.unop i.2.val)) (i : C.Variables a.len) :
    F.lifts (F.pt e hρ C a γ s hs) i = s i :=
  (F.exists_point e hρ C a γ s hs).choose_spec.2 i

private def ptMap {ρ : C₀.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring}
    (hρ : IsMark t e.hom ρ) {C D : Chart f₀} {a b : SimplexCategory} {γ : C₀.U ⟶ C.U}
    {γ' : C₀.U ⟶ D.U} {s : C.Variables a.len → t.ring} {s' : D.Variables b.len → t.ring}
    (hs : ∀ i, Ideal.Quotient.mk _ (s i) = ρ (γ.left.unop i.2.val))
    (hs' : ∀ i, Ideal.Quotient.mk _ (s' i) = ρ (γ'.left.unop i.2.val))
    (g : C ⟶ D) (θ : a ⟶ b) (h : γ' ≫ g.base = γ)
    (h' : ∀ i, s' (Chart.substitute g θ i) = s i) :
    F.pt e hρ C a γ s hs ⟶ F.pt e hρ D b γ' s' hs' :=
  F.arrowMk e (j := F.pt e hρ C a γ s hs) (j' := F.pt e hρ D b γ' s' hs') (Charts.homUp g, θ)
    ((congrArg (· ≫ g.base) (F.pt_lab e hρ D b γ' s' hs')).trans
      (h.trans (F.pt_lab e hρ C a γ s hs).symm))
    fun i => (F.pt_lifts e hρ D b γ' s' hs' _).trans
      ((h' i).trans (F.pt_lifts e hρ C a γ s hs i).symm)

private theorem arrow_ext {j j' : 𝒥} {ψ ψ' : j ⟶ j'}
    (h : (Charts.homDown ψ.left.1).base = (Charts.homDown ψ'.left.1).base)
    (h' : ψ.left.2 = ψ'.left.2) : ψ = ψ' :=
  CostructuredArrow.hom_ext _ _ (Prod.ext (Charts.hom_ext (Chart.Hom.ext h)) h')

section Zigzag

variable {ρ : C₀.U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring} {ℓ : C₀.U.left.unop → t.ring}

private def conedLift (ℓ : C₀.U.left.unop → t.ring) (j : 𝒥)
    (i : (Charts.down j.left.1).Variables (cone.obj j.left.2).len) : t.ring :=
  Fin.cases (motive := fun _ => t.ring) (ℓ ((F.lab e j).left.unop i.2.val))
    (fun k => F.lifts j (k, i.2)) i.1

private theorem coned_residue (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r)
    (j : 𝒥) (i : (Charts.down j.left.1).Variables (cone.obj j.left.2).len) :
    Ideal.Quotient.mk _ (F.conedLift e ℓ j i) = ρ ((F.lab e j).left.unop i.2.val) := by
  obtain ⟨i, v⟩ := i
  induction i using Fin.cases with
  | zero => exact hℓ _
  | succ i => exact F.lifts_residue e hρ j (i, v)

/-- Add a vertex with the chosen lifts. -/
private def coned (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) (j : 𝒥) : 𝒥 :=
  F.pt e hρ (Charts.down j.left.1) (cone.obj j.left.2) (F.lab e j)
    (F.conedLift e ℓ j) (F.coned_residue e hρ hℓ j)

private def coneFunctor (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) :
    𝒥 ⥤ 𝒥 where
  obj := F.coned e hρ hℓ
  map {j j'} ψ := F.ptMap e hρ (F.coned_residue e hρ hℓ j)
    (F.coned_residue e hρ hℓ j') (Charts.homDown ψ.left.1) (cone.map ψ.left.2)
    (F.lab_natural e ψ) (by
      rintro ⟨i, v⟩
      induction i using Fin.cases with
      | zero =>
        exact congrArg (fun γ : C₀.U ⟶ (Charts.down j.left.1).U => ℓ (γ.left.unop v.val))
          (F.lab_natural e ψ)
      | succ i => exact F.lifts_natural ψ (i, v))
  map_id _ := F.arrow_ext rfl (cone.map_id _)
  map_comp _ _ := F.arrow_ext rfl (cone.map_comp _ _)

private def toCone (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) :
    𝟭 𝒥 ⟶ F.coneFunctor e hρ hℓ where
  app j := F.arrowMk e (j := j) (j' := F.coned e hρ hℓ j) (𝟙 _, base j.left.2)
    ((Category.comp_id _).trans (F.pt_lab ..)) fun _ => F.pt_lifts ..
  naturality _ _ ψ := F.arrow_ext
    ((Category.id_comp _).trans (Category.comp_id _).symm) (base_natural ψ.left.2)

/-- The added vertex alone. -/
private def tip (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) (j : 𝒥) : 𝒥 :=
  F.pt e hρ (Charts.down j.left.1) (SimplexCategory.mk 0) (F.lab e j)
    (fun i => ℓ ((F.lab e j).left.unop i.2.val)) fun _ => hℓ _

private def tipFunctor (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) :
    𝒥 ⥤ 𝒥 where
  obj := F.tip e hρ hℓ
  map {j _} ψ := F.ptMap e hρ (fun _ => hℓ _) (fun _ => hℓ _) (Charts.homDown ψ.left.1) (𝟙 _)
    (F.lab_natural e ψ)
    fun i => congrArg (fun γ : C₀.U ⟶ (Charts.down j.left.1).U => ℓ (γ.left.unop i.2.val))
      (F.lab_natural e ψ)
  map_id _ := F.arrow_ext rfl rfl
  map_comp _ _ := F.arrow_ext rfl (Category.comp_id _).symm

private def tipToCone (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) :
    F.tipFunctor e hρ hℓ ⟶ F.coneFunctor e hρ hℓ where
  app j := F.ptMap e hρ (fun _ => hℓ _) (F.coned_residue e hρ hℓ j)
    (𝟙 (Charts.down j.left.1)) (apex j.left.2)
    (Category.comp_id (F.lab e j)) fun _ => rfl
  naturality _ _ ψ := F.arrow_ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (apex_natural ψ.left.2))

private theorem generates_of_subset (C : Chart f₀) (V : Finset C.U.left.unop) (h : C.V ⊆ V) :
    Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f₀ C.U) (Subtype.val : V → C.U.left.unop)) := by
  intro y
  obtain ⟨x, hx⟩ := C.generates y
  refine ⟨MvPolynomial.rename (fun v : C.V => (⟨v.val, h v.property⟩ : V)) x, ?_⟩
  exact (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hx

open Classical in
/-- Enlarge the generating set of the label of a test by those of an arrow. -/
private def enlarged (j : 𝒥) : Chart f₀ where
  U := C₀.U
  V := C₀.V ∪ (Charts.down j.left.1).V.image fun v => (F.lab e j).left.unop v
  generates := generates_of_subset C₀ _ Finset.subset_union_left

private def vertex (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) (j : 𝒥) : 𝒥 :=
  F.pt e hρ (F.enlarged e j) (SimplexCategory.mk 0) (𝟙 _) (fun i => ℓ i.2.val) fun _ => hℓ _

private def vertexFunctor (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) :
    𝒥 ⥤ 𝒥 where
  obj := F.vertex e hρ hℓ
  map {j j'} ψ := F.ptMap e hρ (C := F.enlarged e j) (D := F.enlarged e j') (fun _ => hℓ _)
    (fun _ => hℓ _) ⟨𝟙 C₀.U, by
      classical
      intro v hv
      change v ∈ C₀.V ∪ (Charts.down j'.left.1).V.image fun v => (F.lab e j').left.unop v
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ hv
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨_, (Charts.homDown ψ.left.1).labels w hw, ?_⟩)
        exact congrArg (fun γ : C₀.U ⟶ (Charts.down j.left.1).U => γ.left.unop w)
          (F.lab_natural e ψ)⟩ (𝟙 _) (Category.comp_id (𝟙 C₀.U)) fun _ => rfl
  map_id _ := F.arrow_ext rfl rfl
  map_comp _ _ := F.arrow_ext (Category.comp_id _).symm (Category.comp_id _).symm

private def tipToVertex (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) :
    F.tipFunctor e hρ hℓ ⟶ F.vertexFunctor e hρ hℓ where
  app j := F.ptMap e hρ (C := Charts.down j.left.1) (D := F.enlarged e j) (fun _ => hℓ _)
    (fun _ => hℓ _) ⟨F.lab e j, fun v hv => by
      classical
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩ (𝟙 _)
    (Category.id_comp (F.lab e j)) fun _ => rfl
  naturality _ _ ψ := F.arrow_ext
    ((F.lab_natural e ψ).trans (Category.id_comp _).symm) rfl

private def constToVertex (hρ : IsMark t e.hom ρ) (hℓ : ∀ r, Ideal.Quotient.mk _ (ℓ r) = ρ r) :
    (Functor.const 𝒥).obj (F.pt e hρ C₀ (SimplexCategory.mk 0) (𝟙 _) (fun i => ℓ i.2.val)
      fun _ => hℓ _) ⟶ F.vertexFunctor e hρ hℓ where
  app j := F.ptMap e hρ (C := C₀) (D := F.enlarged e j) (fun _ => hℓ _)
    (fun _ => hℓ _) ⟨𝟙 C₀.U, fun v hv => by
      classical
      exact Finset.mem_union_left _ hv⟩ (𝟙 _) (Category.comp_id (𝟙 C₀.U)) fun _ => rfl
  naturality _ _ _ := F.arrow_ext rfl rfl

end Zigzag

include e in
/-- The free tests mapping to a test with affine label form a contractible category. -/
theorem contracts : Contracts (CostructuredArrow F.functor t) := by
  obtain ⟨ρ, hρ⟩ := exists_isMark t e.hom
  choose ℓ hℓ using fun r => Ideal.Quotient.mk_surjective (ρ r)
  refine ⟨_, (Zigzag.of_hom (F.toCone e hρ hℓ)).trans
    ((Zigzag.of_inv (F.tipToCone e hρ hℓ)).trans
      ((Zigzag.of_hom (F.tipToVertex e hρ hℓ)).trans (Zigzag.of_inv (F.constToVertex e hρ hℓ))))⟩

end Contraction

end FreeTests

end Masullo.ADIV.FibreEval
