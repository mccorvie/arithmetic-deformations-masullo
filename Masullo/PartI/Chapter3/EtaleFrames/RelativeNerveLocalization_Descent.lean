module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Mapping
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Prism

/-!
# Localization on each mapping simplex

Paper: HinichDK, §2.2.4, p. 20. Localize at the vertical marked edges.
The extensions on prisms are chosen backwards from the last vertex.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeNerve.Mapping

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open SSet TauCeti
open scoped Simplicial

universe u
variable {B : Type u} [Category.{u} B] (M : B ⥤ MarkedSSet.{u}) {n : ℕ}
  (b : (nerve B) _⦋n⦌)

local notation "F" => M ⋙ MarkedSSet.forget
local notation "G" => M ⋙ functorialLoc

/-- Localization as a map of diagrams. -/
@[expose] def units : (F) ⟶ (G) := CategoryTheory.Functor.whiskerLeft M localizationMap

/-- A vertical copy of a fibre in a prism. -/
@[expose] def copyAt (i : Fin (n + 1)) (t : (tail i : SSet.{u}) _⦋0⦌) :
    (M.obj (b.obj i)).toSSet ⟶ mappingSimplex (F) b :=
  lift (𝟙 _) (SSet.const t) ≫ prism (F) b i

/-- Only vertical edges are inverted, including images of marked edges
under any transition to a later vertex. -/
@[expose] def verticalMarking : Set ((mappingSimplex (F) b) _⦋1⦌) :=
  {w | ∃ i t, ∃ v ∈ (M.obj (b.obj i)).marked, (copyAt M b i t).app _ v = w}

theorem map_inverts (w : (mappingSimplex (F) b) _⦋1⦌) (hw : w ∈ verticalMarking M b) :
    ((Edge.mk' w).map (map b (units M))).IsEquivalence := by
  obtain ⟨i,t,v,hv,rfl⟩ := hw
  have h : copyAt M b i t ≫ map b (units M) = unitMap (M.obj (b.obj i)) ≫
      lift (𝟙 _) (SSet.const t) ≫ prism (G) b i := by
    unfold copyAt
    erw [Category.assoc, prism_map]
    rfl
  have he := ((unitMap_loc (M.obj (b.obj i))).isEquivalence_map v hv).map
    (lift (𝟙 _) (SSet.const t) ≫ prism (G) b i)
  exact (Edge.isEquivalence_iff_of_edge_eq (e' := _) (ConcreteCategory.congr_hom
    (congr_app h _) v)).mpr he

section Lifts

variable {K L Y : SSet.{u}} (j : K ⟶ L)
  (f : mappingSimplex (M ⋙ MarkedSSet.forget) b ⟶ (ihom L).obj Y)
  (g : mappingSimplex (M ⋙ functorialLoc) b ⟶ (ihom K).obj Y)

private def Piece (i : Fin (n + 1)) :=
  {r : (G).obj (b.obj i) ⊗ (tail i : SSet) ⟶ (ihom L).obj Y //
    (units M).app (b.obj i) ▷ (tail i : SSet) ≫ r = prism (F) b i ≫ f ∧
    r ≫ (pre j).app Y = prism (G) b i ≫ g}

private theorem leg_sq (e : map b (units M) ≫ g = f ≫ (pre j).app Y) (i : Fin (n + 1)) :
    (units M).app (b.obj i) ▷ (tail i : SSet) ≫ prism (G) b i ≫ g =
      (prism (F) b i ≫ f) ≫ (pre j).app Y := by
  rw [← Category.assoc, ← prism_map, Category.assoc, e, Category.assoc]

private theorem leg_inverts
    (hf : ∀ w ∈ verticalMarking M b, ((Edge.mk' w).map f).IsEquivalence) (i : Fin (n + 1)) :
    InvertsOn (M.obj (b.obj i)) (prism (F) b i ≫ f) := by
  intro t v hv
  exact (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' v).map (copyAt M b i t ≫ f))
    (e' := (Edge.mk' ((copyAt M b i t).app _ v)).map f)
    rfl).mpr (hf _ ⟨i,t,v,hv,rfl⟩)

private theorem next_sq {i k : Fin (n + 1)} (h : i ≤ k)
    (r : Piece M b j f g k) :
    (units M).app (b.obj i) ▷ (tail k : SSet) ≫ push (G) b h ▷ (tail k : SSet) ≫ r.val =
      (F).obj (b.obj i) ◁ inc h ≫ prism (F) b i ≫ f := by
  have he : (units M).app (b.obj i) ≫ push (G) b h =
      push (F) b h ≫ (units M).app (b.obj k) := ((units M).naturality _).symm
  rw [← comp_whiskerRight_assoc, he, comp_whiskerRight_assoc, r.property.1,
    ← Category.assoc, ← prism_glue, Category.assoc]

private theorem next_edge {i k : Fin (n + 1)} (h : i ≤ k)
    (r : Piece M b j f g k) :
    (G).obj (b.obj i) ◁ inc h ≫ prism (G) b i ≫ g =
      (push (G) b h ▷ (tail k : SSet) ≫ r.val) ≫ (pre j).app Y := by
  rw [Category.assoc, r.property.2, ← Category.assoc, prism_glue, Category.assoc]

private theorem pieces [Quasicategory Y] [Mono j]
    (e : map b (units M) ≫ g = f ≫ (pre j).app Y)
    (hf : ∀ w ∈ verticalMarking M b, ((Edge.mk' w).map f).IsEquivalence) :
    ∃ H : Gluing (G) b ((ihom L).obj Y), ∀ i,
      (units M).app (b.obj i) ▷ (tail i : SSet) ≫ H.leg i = prism (F) b i ≫ f ∧
      H.leg i ≫ (pre j).app Y = prism (G) b i ≫ g := by
  let P := Piece M b j f g
  let z := Fin.last n
  obtain ⟨a,ha⟩ := product_lift (M.obj (b.obj z)) j (prism (F) b z ≫ f)
    (prism (G) b z ≫ g) (leg_inverts M b f hf z) (leg_sq M b j f g e z)
  let a₀ : P z := ⟨a,ha⟩
  have step (i : Fin n) (r : P i.succ) :
      ∃ s : P i.castSucc, (G).obj (b.obj i.castSucc) ◁ inc (Fin.castSucc_lt_succ (i := i)).le ≫
        s.val = push (G) b Fin.castSucc_lt_succ.le ▷ (tail i.succ : SSet) ≫ r.val := by
    let h := (Fin.castSucc_lt_succ (i := i)).le
    obtain ⟨l,h₁,h₂,h₃⟩ := prism_lift (M.obj (b.obj i.castSucc)) (inc h) j
      (prism (F) b i.castSucc ≫ f) (prism (G) b i.castSucc ≫ g)
      (push (G) b h ▷ (tail i.succ : SSet) ≫ r.val)
      (leg_inverts M b f hf _) (leg_sq M b j f g e _) (next_sq M b j f g h r)
      (next_edge M b j f g h r)
    exact ⟨⟨l,h₁,h₂⟩,h₃⟩
  choose s hs using step
  let r := Fin.reverseInduction (motive := P) a₀ s
  refine ⟨⟨fun i ↦ (r i).val, glue_of_adjacent («F» := (G)) b (fun i ↦ (r i).val) ?_⟩,
    fun i ↦ (r i).property⟩
  intro i
  dsimp only [r]
  rw [Fin.reverseInduction_castSucc]
  exact hs i _

/-- Strict extension of a family over the entire mapping simplex. -/
theorem lift_family [Quasicategory Y] [Mono j]
    (e : map b (units M) ≫ g = f ≫ (pre j).app Y)
    (hf : ∀ w ∈ verticalMarking M b, ((Edge.mk' w).map f).IsEquivalence) :
    ∃ l : mappingSimplex (G) b ⟶ (ihom L).obj Y,
      map b (units M) ≫ l = f ∧ l ≫ (pre j).app Y = g := by
  obtain ⟨H,hH⟩ := pieces M b j f g e hf
  refine ⟨H.desc, Mapping.hom_ext fun i ↦ ?_, Mapping.hom_ext fun i ↦ ?_⟩
  · rw [← Category.assoc, prism_map, Category.assoc, H.fac, (hH i).1]
  · rw [← Category.assoc, H.fac, (hH i).2]

end Lifts

/-- Paper: HinichDK, §§2.2.4–2.2.5, p. 20. On a chain the mapping
simplex of the localized diagram is a localization of the mapping simplex
at the vertical markings. This statement allows nonfibrant simplicial targets
of the localization map, as in TauCeti's definition. -/
theorem map_isLocalization :
    IsLocalization (map b (units M)) (verticalMarking M b) where
  isIso_homotopyCategoryHomMk_map w hw := (map_inverts M b w hw).isIso_homotopyCategoryHomMk
  isCategoricalEquivalence Y _ := by
    apply QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    intro K L j (_ : Mono j)
    refine ⟨fun {a c} sq ↦ ?_⟩
    let p := map b (units M)
    let V := verticalMarking M b
    let c' := c ≫ (functorsInverting V Y).ι
    have hw : a ≫ (pre p).app Y = j ≫ c' := by
      rw [← functorsInverting.precomp_ι p (fun w hw ↦ (map_inverts M b w hw).isIso_homotopyCategoryHomMk)]
      exact sq.w_assoc _
    obtain ⟨l,hl,hlp⟩ := lift_family M b j (ihomSwapEquiv _ _ Y c') (ihomSwapEquiv _ _ Y a)
      (by rw [← ihomSwapEquiv_comp_pre_app, hw, ihomSwapEquiv_comp]) (by
        intro w hw'
        apply (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2
        intro x
        have he := (ihomObj₀Equiv_symm_mem_functorsInverting_iff V
          (ihomObj₀Equiv _ _ (c.app _ x).val)).1
          (by rw [Equiv.symm_apply_apply]; exact (c.app _ x).property) w hw'
        have hv : ihomObj₀Equiv _ _ (c.app _ x).val =
            ihomSwapEquiv _ _ Y c' ≫ evalAt x Y := (ihomSwapEquiv_evalAt c' x).symm
        rw [hv] at he
        exact (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' w).map
          (ihomSwapEquiv _ _ Y c' ≫ evalAt x Y)) (e' :=
          ((Edge.mk' w).map (ihomSwapEquiv _ _ Y c')).map (evalAt x Y)) rfl).1 he)
    refine ⟨⟨{ l := (ihomSwapEquiv _ L Y).symm l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (ihomSwapEquiv _ K Y).injective
      rw [ihomSwapEquiv_comp, Equiv.apply_symm_apply, hlp]
    · erw [← cancel_mono (functorsInverting V Y).ι, Category.assoc, functorsInverting.precomp_ι]
      apply (ihomSwapEquiv _ L Y).injective
      rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, hl]

end Masullo.Complete.EInfinity.RelativeNerve.Mapping
