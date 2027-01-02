module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Diagram
public import TauCeti.Data.Finset.Basic

/-!
# The universal coherent cone over a coherent diagram

The components of the total complex are cochains to the complexes of the diagram. They satisfy the
equation of the differential graded nerve for the strings with one additional first vertex.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

theorem ev_ext {X Y : KInj R} {e : ℤ} {z z' : DGHom R e X Y}
    (h : ∀ (p q : ℤ) (hq : p + e = q) (x : X.obj.X p), ev R x e q hq z = ev R x e q hq z') :
    z = z' := by
  refine Cochain.ext (F := X.obj) (G := Y.obj) _ _ fun p q hq ↦ ?_
  ext x
  have := h p q hq x
  rwa [ev_apply, ev_apply] at this

namespace Diagram

variable (D : Diagram R J)

/-- The total complex of a diagram, as an object of the category of K-injective complexes. -/
abbrev holim (hT : D.system.lim.IsKInjective) : KInj R := ⟨D.system.lim, hT⟩

/-- The component of an element of the total complex, as a linear map. -/
@[expose] def coord (hT : D.system.lim.IsKInjective)
    {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (p q : ℤ) : (D.holim hT).obj.X p →ₗ[R] (D.X (κ.obj j)).obj.X q :=
  { toFun := fun c : D.system.total p ↦ c.val _ κ j S q
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

theorem coord_apply (hT : D.system.lim.IsKInjective)
    {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p q : ℤ) (c : D.system.total p) :
    D.coord hT κ j S p q c = c.val _ κ j S q := rfl

/-- Elements of the total complex with equal components are equal. -/
theorem coord_ext (hT : D.system.lim.IsKInjective)
    {p : ℤ} {a b : (D.holim hT).obj.X p}
    (h : ∀ (k : ℕ) (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
      (d : ℤ), S ⊆ Iio j → d + #S = p → D.coord hT κ j S p d a = D.coord hT κ j S p d b) :
    a = b := System.total_ext _ h

/-- The differential of the total complex in components. -/
theorem coord_d (hT : D.system.lim.IsKInjective)
    {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p p' q q' : ℤ) (hp : p + 1 = p') (hq : q' + 1 = q)
    (hS : S ⊆ Iio j) (h : q + #S = p') (c : (D.holim hT).obj.X p) :
    D.coord hT κ j S p' q (((D.holim hT).obj.d p p').hom c) =
      (#S : ℤ).negOnePow • (((D.X (κ.obj j)).obj.d q' q).hom (D.coord hT κ j S p q' c) -
        ∑ t ∈ S, sg S t • (D.coord hT κ j (S.erase t) p q c -
          D.act κ t j {s ∈ S | t < s} (p - #{s ∈ S | s < t}) q
            (D.coord hT κ t {s ∈ S | s < t} p (p - #{s ∈ S | s < t}) c))) := by
  subst hp
  obtain rfl : q' = q - 1 := by omega
  exact D.system.lim_d_apply p c κ j S q hS h

/-- The component at a string `κ`, a vertex `j` and earlier vertices `S`, a cochain of degree
`-#S` from the total complex. -/
def proj (hT : D.system.lim.IsKInjective)
    {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) :
    DGHom R d (D.holim hT) (D.X (κ.obj j)) :=
  (Cochain.mk fun p q _ ↦ ModuleCat.ofHom (D.coord hT κ j S p q) :
    Cochain D.system.lim (D.X (κ.obj j)).obj d)

theorem ev_proj (hT : D.system.lim.IsKInjective)
    {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (d p q : ℤ) (hq : p + d = q) (c : (D.holim hT).obj.X p) :
    ev R c d q hq (D.proj hT κ j S d) = D.coord hT κ j S p q c := by
  rw [ev_apply]
  rfl

/-- A morphism to the total complex is determined by its components. -/
theorem proj_ext (hT : D.system.lim.IsKInjective)
    {Y : KInj R} {e : ℤ} {z z' : DGHom R e Y (D.holim hT)}
    (h : ∀ (k : ℕ) (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
      (d : ℤ), S ⊆ Iio j → d + #S = 0 →
        dgComp R z (D.proj hT κ j S d) rfl = dgComp R z' (D.proj hT κ j S d) rfl) : z = z' := by
  refine ev_ext fun p q hq x ↦ D.coord_ext hT fun k κ j S d hS hd ↦ ?_
  have := congrArg (ev R x (e + (d - q)) d (by omega)) (h k κ j S (d - q) hS (by omega))
  rw [ev_comp R x _ _ _ hq (by omega), ev_comp R x _ _ _ hq (by omega), D.ev_proj,
    D.ev_proj] at this
  exact (MulAction.injective _) this

/-- The components satisfy the equation of the differential graded nerve. -/
theorem proj_d (hT : D.system.lim.IsKInjective)
    {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (d : ℤ) (hS : S ⊆ Iio j) (hd : d + #S = 0) :
    dgDifferential R d (D.proj hT κ j S d) =
      ∑ t ∈ S.attach, sg S t.val •
        (D.proj hT κ j (S.erase t) (d + 1) -
          (#{s ∈ S | s < t.val} * #{s ∈ S | t.val < s} : ℤ).negOnePow •
            dgComp R (D.proj hT κ t.val {s ∈ S | s < t.val} (-#{s ∈ S | s < t.val}))
              (D.coh κ t.val j {s ∈ S | t.val < s} (-#{s ∈ S | t.val < s})
                (mem_Iio.1 (hS t.property)).le (fun s hs ↦ mem_Ioo.2 ⟨(mem_filter.1 hs).2,
                  mem_Iio.1 (hS (mem_filter.1 hs).1)⟩) (neg_add_cancel _))
              (by
                have := Finset.card_filter_lt_add_card_filter_gt_add_one t.property
                omega)) := by
  refine ev_ext fun p q hq c ↦ ?_
  rw [ev_d R c _ hq rfl (Int.sub_add_cancel q 1), D.ev_proj, D.ev_proj,
    D.coord_d hT κ j S p (p + 1) q (q - 1) rfl (Int.sub_add_cancel q 1) hS (by omega), smul_smul,
    ← Int.negOnePow_add, show d + 1 + #S = 1 by omega, Int.negOnePow_one, Units.neg_smul, one_smul,
    neg_sub, add_sub_cancel, map_sum, ← sum_attach S]
  refine sum_congr rfl fun t _ ↦ ?_
  have hc := Finset.card_filter_lt_add_card_filter_gt_add_one t.property
  have h₂ : {s ∈ S | t.val < s} ⊆ Ioo t.val j := fun s hs ↦
    mem_Ioo.2 ⟨(mem_filter.1 hs).2, mem_Iio.1 (hS (mem_filter.1 hs).1)⟩
  rw [map_zsmul_unit, map_sub, map_zsmul_unit, D.ev_proj,
    ev_comp R c _ _ _ (r := p - #{s ∈ S | s < t.val}) (by omega) (by omega), D.ev_proj,
    ← D.act_ev κ t.val j {s ∈ S | t.val < s} _ q _ _ (mem_Iio.1 (hS t.property)).le h₂ (by omega),
    smul_smul, neg_mul_neg, Int.units_mul_self, one_smul]

/-- The components of a reindexed string. -/
theorem proj_pull (hT : D.system.lim.IsKInjective)
    {m k : ℕ} (κ : ComposableArrows J k) (α : Fin (m + 1) →o Fin (k + 1))
    (j : Fin (m + 1)) (S : Finset (Fin (m + 1))) (d : ℤ) (hS : S ⊆ Iio j) :
    D.proj hT (pull κ α) j S d =
      if KeepsTo α j S then D.proj hT κ (α j) (S.image α) d else 0 := by
  refine ev_ext fun p q hq c ↦ ?_
  have h := (c : D.system.total p).property.natural κ α j S q hS
  rw [D.ev_proj hT (pull κ α) j S d p q hq c]
  refine (D.coord_apply hT (pull κ α) j S p q c).trans (h.trans ?_)
  split_ifs
  · exact (D.ev_proj hT κ _ _ d p q hq c).symm
  · exact (map_zero (ev R c d q hq)).symm

end Diagram

end Masullo.Complete.EInfinity.Holim
