module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Fibre
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# Initial vertices and left anodyne maps

The inclusion of an initial vertex is left anodyne. In particular this holds for the canonical
vertex of the simplices of a nerve which extend a given simplex.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Initial

variable {X S : SSet.{u}}

private theorem leftAnodyne_initial {y : X _⦋0⦌} (hy : X.IsInitialVertex y) :
    leftAnodyneExtensions (yonedaEquiv.symm y) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro E T q hq
  have : LeftFibration q := ⟨hq⟩
  refine ⟨fun {e b} sq ↦ ?_⟩
  let r := coslice.π (yonedaEquiv.symm y)
  have hr := (isInitialVertex_iff_rlp_monomorphisms_π y).1 hy
  have : Mono (yonedaEquiv.symm y) := stdSimplex.isTerminalObj₀.mono_from _
  let w : Δ[0] ⟶ coslice (yonedaEquiv.symm y) := coslice.homEquiv.symm
    ⟨SSet.const y, by rw [comp_const, yonedaEquiv_symm_zero]⟩
  have h₁ : CommSq w (yonedaEquiv.symm y) r (𝟙 X) := ⟨by
    rw [coslice.comp_π, Equiv.apply_symm_apply, comp_const, Category.comp_id,
      yonedaEquiv_symm_zero]⟩
  have := hr _ (MorphismProperty.monomorphisms.infer_property (yonedaEquiv.symm y))
  let s := h₁.lift
  let m : coslice (yonedaEquiv.symm y) ⟶ coslice (e ≫ q) :=
    coslice.map (𝟙 _) b (by rw [Category.id_comp, sq.w])
  let n : coslice e ⟶ coslice (e ≫ q) := coslice.map (𝟙 _) q (by rw [Category.id_comp])
  have hn := coslice.rlp_map_of_leftFibration q e (y := e ≫ q) (by rw [Category.id_comp])
  let w' : Δ[0] ⟶ coslice e := coslice.homEquiv.symm
    ⟨SSet.const (yonedaEquiv e), by
      rw [comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  have h₂ : CommSq w' (yonedaEquiv.symm y) n (s ≫ m) := ⟨by
    rw [h₁.fac_left_assoc]
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, const_comp, const_comp, comp_const, comp_const]
    congr 1
    have := congrArg yonedaEquiv sq.w
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this⟩
  have := hn _ (MorphismProperty.monomorphisms.infer_property (yonedaEquiv.symm y))
  refine ⟨⟨{ l := h₂.lift ≫ coslice.π e, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [h₂.fac_left_assoc, coslice.comp_π, Equiv.apply_symm_apply, comp_const,
      ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rw [Category.assoc, ← coslice.map_π (𝟙 _) q (by rw [Category.id_comp]), h₂.fac_right_assoc,
      Category.assoc, coslice.map_π, h₁.fac_right_assoc, Category.id_comp]

private theorem rightAnodyne_terminal {y : X _⦋0⦌} (hy : X.IsTerminalVertex y) :
    rightAnodyneExtensions (yonedaEquiv.symm y) := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E T q hq
  have : RightFibration q := ⟨hq⟩
  refine ⟨fun {e b} sq ↦ ?_⟩
  let r := slice.π (yonedaEquiv.symm y)
  have hr := (isTerminalVertex_iff_rlp_monomorphisms_π y).1 hy
  have : Mono (yonedaEquiv.symm y) := stdSimplex.isTerminalObj₀.mono_from _
  let w : Δ[0] ⟶ slice (yonedaEquiv.symm y) := slice.homEquiv.symm
    ⟨SSet.const y, by rw [comp_const, yonedaEquiv_symm_zero]⟩
  have h₁ : CommSq w (yonedaEquiv.symm y) r (𝟙 X) := ⟨by
    rw [slice.comp_π, Equiv.apply_symm_apply, comp_const, Category.comp_id,
      yonedaEquiv_symm_zero]⟩
  have := hr _ (MorphismProperty.monomorphisms.infer_property (yonedaEquiv.symm y))
  let s := h₁.lift
  let m : slice (yonedaEquiv.symm y) ⟶ slice (e ≫ q) :=
    slice.map (𝟙 _) b (by rw [Category.id_comp, sq.w])
  let n : slice e ⟶ slice (e ≫ q) := slice.map (𝟙 _) q (by rw [Category.id_comp])
  have hn := slice.rlp_map_of_rightFibration q e (y := e ≫ q) (by rw [Category.id_comp])
  let w' : Δ[0] ⟶ slice e := slice.homEquiv.symm
    ⟨SSet.const (yonedaEquiv e), by
      rw [comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  have h₂ : CommSq w' (yonedaEquiv.symm y) n (s ≫ m) := ⟨by
    rw [h₁.fac_left_assoc]
    apply slice.hom_ext
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, const_comp, const_comp, comp_const, comp_const]
    congr 1
    have := congrArg yonedaEquiv sq.w
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this⟩
  have := hn _ (MorphismProperty.monomorphisms.infer_property (yonedaEquiv.symm y))
  refine ⟨⟨{ l := h₂.lift ≫ slice.π e, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [h₂.fac_left_assoc, slice.comp_π, Equiv.apply_symm_apply, comp_const,
      ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rw [Category.assoc, ← slice.map_π (𝟙 _) q (by rw [Category.id_comp]), h₂.fac_right_assoc,
      Category.assoc, slice.map_π, h₁.fac_right_assoc, Category.id_comp]

/-- The canonical vertex of the simplicial set of simplices extending `β`: the degenerate one,
which repeats the last vertex of `β`. -/
noncomputable def repeatLast {n : ℕ} (β : Δ[n] ⟶ S) : Δ[0] ⟶ coslice β :=
  coslice.homEquiv.symm ⟨collapse n Δ[0] ≫ β, by rw [inl_collapse_assoc]⟩

theorem homEquiv_repeatLast {n : ℕ} (β : Δ[n] ⟶ S) :
    (coslice.homEquiv (repeatLast β)).val = collapse n Δ[0] ≫ β := by
  rw [repeatLast, Equiv.apply_symm_apply]

/-- In a nerve, the canonical vertex of the simplices extending `β` is initial, so its inclusion
is left anodyne. -/
theorem leftAnodyne_repeatLast {C : Type u} [Category.{u} C] {n : ℕ} (β : Δ[n] ⟶ nerve C) :
    leftAnodyneExtensions (repeatLast β) := by
  let last : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last n)
  let x : C := nerveEquiv (β.app _ last)
  have hx : yonedaEquiv.symm last ≫ β ≫ 𝟙 _ = SSet.const (nerveEquiv.symm x) := by
    rw [Category.comp_id, yonedaEquiv_symm_comp, yonedaEquiv_symm_zero]
    exact congrArg (fun a ↦ SSet.const a) (Equiv.symm_apply_apply nerveEquiv _).symm
  let r : coslice β ⟶ coslice (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C) :=
    coslice.map (yonedaEquiv.symm last) (𝟙 _) hx
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    have h (q : Δ[0] ⟶ nerve C) (hq : yonedaEquiv.symm last ≫ β ≫ 𝟙 _ = q) :
        (MorphismProperty.monomorphisms SSet.{u}).rlp
          (coslice.map (yonedaEquiv.symm last) (𝟙 _) hq) := by
      have hq' : yonedaEquiv.symm last ≫ β = q := by rwa [Category.comp_id] at hq
      subst hq'
      exact coslice.rlp_map_of_rightAnodyneExtensions β
        (rightAnodyne_terminal (stdSimplex.isTerminalVertex_last n))
    exact h _ hx
  have h : (coslice β).IsInitialVertex (yonedaEquiv (repeatLast β)) := by
    rw [← isInitialVertex_app_iff_of_rlp_monomorphisms hr]
    have h₀ := (nerve.isInitialVertex_iff (Under.mk (𝟙 x))).2 ⟨Under.mkIdInitial⟩
    have h₁ := h₀.map_iso (nerve.cosliceIso x)
    have h₂ : (nerve.cosliceIso x).hom.app (op ⦋0⦌)
          (show ComposableArrows (Under x) 0 from nerveEquiv.symm (Under.mk (𝟙 x))) =
        r.app _ (yonedaEquiv (repeatLast β)) := by
      apply coslice.objEquiv.injective
      apply Subtype.ext
      refine (nerve.objEquiv_cosliceIso_hom_app_coe x _).trans ?_
      have h₃ : ((ComposableArrows.underEquiv x 0).symm
          (nerveEquiv.symm (Under.mk (𝟙 x)))).val =
            yonedaEquiv (SSet.const (nerveEquiv.symm x) : Δ[1] ⟶ nerve C) := by
        refine (ComposableArrows.underEquiv_symm_mk₀_coe x (Under.mk (𝟙 x))).trans ?_
        exact (nerve.σ_zero_nerveEquiv_symm x).symm.trans
          (yonedaEquiv_const_one (X := nerve C) (nerveEquiv.symm x)).symm
      have h₄ : (join.coneIso 0).hom ≫ yonedaEquiv.symm ((ComposableArrows.underEquiv x 0).symm
          (nerveEquiv.symm (Under.mk (𝟙 x)))).val =
            (SSet.const (nerveEquiv.symm x) : join Δ[0] Δ[0] ⟶ nerve C) := by
        refine (congrArg (fun a ↦ (join.coneIso 0).hom ≫ yonedaEquiv.symm a) h₃).trans ?_
        exact (congrArg ((join.coneIso 0).hom ≫ ·) (Equiv.symm_apply_apply _ _)).trans
          (comp_const _ _)
      refine h₄.trans ?_
      have h₅ : join.map (yonedaEquiv.symm last) (𝟙 Δ[0]) ≫ collapse n Δ[0] = SSet.const last := by
        apply join.hom_ext_stdSimplex
        · rw [join.inl_map_assoc, inl_collapse, Category.comp_id, comp_const, yonedaEquiv_symm_zero]
        · rw [join.inr_map_assoc, inr_collapse, comp_const, comp_const]
      rw [← SSet.yonedaEquiv_comp, coslice.objEquiv_apply, Equiv.symm_apply_apply]
      refine Eq.symm ((coslice.homEquiv_comp_map_coe _ _ _ hx).trans ?_)
      rw [homEquiv_repeatLast, Category.comp_id, reassoc_of% h₅, const_comp]
      exact congrArg (fun a ↦ SSet.const a) (Equiv.symm_apply_apply nerveEquiv _).symm
    have h₆ : (coslice (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C)).IsInitialVertex
        (r.app _ (yonedaEquiv (repeatLast β))) := h₂ ▸ h₁
    exact h₆
  have h' := leftAnodyne_initial h
  rwa [Equiv.symm_apply_apply] at h'

end Initial

end Masullo.Complete.EInfinity.SectionLimit
