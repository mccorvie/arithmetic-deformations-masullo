module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Orders

/-!
# Elementwise computation of the termwise limit
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open CategoryTheory Limits Opposite
universe u
local notation "upZ" => ComplexShape.up ℤ
local notation "CAb" => CochainComplex Ab ℤ

variable {K L : ℕ → CochainComplex Ab.{u} ℤ} (p : (n : ℕ) → K (n+1) ⟶ K n)
    (q : (n : ℕ) → L (n+1) ⟶ L n) {X Y : CochainComplex Ab.{u} ℤ}
    (c : (n : ℕ) → X ⟶ K n) (d : (n : ℕ) → Y ⟶ L n)

local notation "limC(" t ")" => Functor.obj (CategoryTheory.Functor.mapHomologicalComplex lim upZ) (orders t)

/-- The cone of compatible elements in each degree. -/
@[expose] def cone (hc : ∀ n, c (n+1) ≫ p n = c n) (i : ℤ) : Cone ((orders p).X i) where
  pt := X.X i
  π := NatTrans.ofOpSequence (fun n ↦ (c n).f i) (fun n ↦ by
    dsimp only [orders, Functor.const_obj_map]
    erw [Category.id_comp, Functor.ofOpSequence_map_homOfLE_succ]
    exact (HomologicalComplex.congr_hom (hc n) i).symm)

/-- Comparison with the ordinary termwise limit. -/
@[expose] def comparison (hc : ∀ n, c (n+1) ≫ p n = c n) : X ⟶ limC(p) where
  f i := limit.lift _ (cone p c hc i)
  comm' i j _ := by
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π, Category.assoc, limit.lift_π]
    exact (c n.unop).comm i j

/-- The degreewise universal property in elements. -/
@[expose] def Lifts : Prop :=
  ∀ i (y : ∀ n, (K n).X i), (∀ n, (p n).f i (y (n+1)) = y n) →
    ∃! x : X.X i, ∀ n, (c n).f i x = y n

theorem comparison_iso (hc : ∀ n, c (n+1) ≫ p n = c n) (hl : Lifts p c) :
    IsIso (comparison p c hc) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro i
  change IsIso (limit.lift _ (cone p c hc i))
  rw [ConcreteCategory.isIso_iff_bijective]
  let P := (orders p).X i
  have hp (n : ℕ) (x : X.X i) :
      limit.π P (op n) (limit.lift _ (cone p c hc i) x) = (c n).f i x :=
    ConcreteCategory.congr_hom (limit.lift_π (cone p c hc i) (op n)) x
  have hlift (z : (limit P : Ab.{u})) : ∃! x : X.X i, ∀ n, (c n).f i x = limit.π P (op n) z := by
    refine hl i _ fun n ↦ ?_
    have h := limit.w P (homOfLE (Nat.le_succ n)).op
    have ht : P.map (homOfLE (Nat.le_succ n)).op = (p n).f i :=
      Functor.ofOpSequence_map_homOfLE_succ (X := fun n ↦ (K n).X i) (fun n ↦ (p n).f i) n
    erw [ht] at h
    exact ConcreteCategory.congr_hom h z
  constructor
  · intro x y h
    exact (hlift (limit.lift _ (cone p c hc i) y)).unique
      (fun n ↦ (hp n x).symm.trans (congrArg (limit.π P (op n)) h))
      (fun n ↦ (hp n y).symm)
  · intro z
    obtain ⟨x, hx, _⟩ := hlift z
    exact ⟨x, Concrete.limit_ext P _ _ (fun n ↦ (hp n.unop x).trans (hx n.unop))⟩

theorem limits_quasi (hc : ∀ n, c (n+1) ≫ p n = c n) (hd : ∀ n, d (n+1) ≫ q n = d n)
    (hl : Lifts p c) (hm : Lifts q d)
    (a : ∀ n, K n ⟶ L n) (ha : ∀ n, p n ≫ a n = a (n+1) ≫ q n)
    (v : X ⟶ Y) (hv : ∀ n, v ≫ d n = c n ≫ a n)
    (hp : ∀ n i, Function.Surjective ((p n).f i))
    (hq : ∀ n i, Function.Surjective ((q n).f i))
    (hb : ∀ n, (K n).IsStrictlyGE 0) (he : ∀ n, (L n).IsStrictlyGE 0)
    (h : ∀ n, QuasiIso (a n)) : QuasiIso v := by
  have e : v ≫ comparison q d hd =
      comparison p c hc ≫ (lim.mapHomologicalComplex upZ).map (ordersMap p q a ha) := by
    apply HomologicalComplex.hom_ext
    intro i
    apply limit.hom_ext
    intro n
    dsimp only [comparison, HomologicalComplex.comp_f]
    erw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc (limit.lift _ _), limit.lift_π, limit.lift_π]
    exact HomologicalComplex.congr_hom (hv n.unop) i
  have := comparison_iso p c hc hl
  have := comparison_iso q d hd hm
  have := orders_quasi p q a ha hp hq hb he h
  apply (quasiIso_iff_comp_right v (comparison q d hd)).mp
  rw [e]
  infer_instance

end Masullo.PartII.Chapter3.EtaleMixed.Sections
