module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Discrete
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Transformation

/-!
# Comparison of cone maps at the vertex

Paper: Complete I.3.5.5.1, pp. 107–108. An arrow over the same diagram into a limiting
cone is determined on its vertex up to homotopy.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

/-- The class of the edge in the homotopy category is an identity after
identifying its endpoints. -/
@[expose] def IsIdentity {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
  ∃ h : HomotopyCategory.mk x = HomotopyCategory.mk y, homMk e = eqToHom h

theorem IsIdentity.map {x y : X _⦋0⦌} {e : Edge x y} (h : IsIdentity e) (f : X ⟶ Y) :
    IsIdentity (e.map f) := by
  obtain ⟨p,h⟩ := h
  refine ⟨congrArg (mapHomotopyCategory f).obj p, ?_⟩
  rw [← mapHomotopyCategory_map_homMk, h, eqToHom_map]
  rfl

theorem identity_of_terminal {x y : X _⦋0⦌} (e : Edge x y) (h : x = y)
    (hy : X.IsTerminalVertex y) : IsIdentity e := by
  subst x
  obtain ⟨s⟩ := hy.nonempty_compStruct (Edge.id y) (Edge.id y) e
  refine ⟨rfl, ?_⟩
  rw [← homMk_comp_homMk s, homMk_id, Category.id_comp, eqToHom_refl]

theorem identity_in_slice {p : K ⟶ X} {a b : (slice p) _⦋0⦌} (e : Edge a b)
    (f : X ⟶ Y)
    (h : (slice.objEquiv a).val ≫ f = (slice.objEquiv b).val ≫ f)
    (hb : IsLimitCone ((slice.objEquiv b).val ≫ f)) :
    IsIdentity ((e.map (slice.π p)).map f) := by
  let t : slice p ⟶ slice (p ≫ f) := slice.map (𝟙 K) f (Category.id_comp _)
  have ht (x : (slice p) _⦋0⦌) :
      (slice.objEquiv (t.app _ x)).val = (slice.objEquiv x).val ≫ f := by
    unfold t
    rw [slice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  have hx : t.app _ a = t.app _ b :=
    slice.objEquiv.injective (Subtype.ext ((ht a).trans (h.trans (ht b).symm)))
  have hy : (slice (p ≫ f)).IsTerminalVertex (t.app _ b) := by
    rw [← slice.isLimit_iff, ← isLimitCone_objEquiv, ht]
    exact hb
  have hh := (identity_of_terminal (e.map t) hx hy).map (slice.π (p ≫ f))
  change IsIdentity (e.map (t ≫ slice.π (p ≫ f))) at hh
  unfold t at hh
  rw [slice.map_π] at hh
  exact hh

theorem IsIdentity.ofEq {x y x' y' : X _⦋0⦌} {e : Edge x y} (h : IsIdentity e)
    (a : x = x') (b : y = y') : IsIdentity (e.ofEq a b) := by
  subst x' y'
  exact h

theorem identity_ends {c d : join Δ[0] K ⟶ (ihom Δ[1]).obj Y} [Y.Quasicategory]
    (h : join.inr _ _ ≫ c = join.inr _ _ ≫ d)
    (he : ∀ i : Fin 2, c ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y =
      d ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y)
    (hd : ∀ i : Fin 2, IsLimitCone (d ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y)) :
    ∃ b : Edge (apex c) (apex d),
      ∀ i : Fin 2, IsIdentity (b.map (evalAt (stdSimplex.obj₀Equiv.symm i) Y)) := by
  let p := join.inr Δ[0] K ≫ d
  let x : (slice p) _⦋0⦌ := slice.objEquiv.symm ⟨c, h⟩
  have hx : (slice.objEquiv x).val = c := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  obtain ⟨y, hy, hy'⟩ := (isLimitCone_iff_exists (q := p) rfl).mp (isLimitCone_of_ends hd)
  obtain ⟨e⟩ := hy.nonempty_edge x
  have h₁ : (slice.π p).app _ x = apex c := by rw [slice.π_app, hx]; rfl
  have h₂ : (slice.π p).app _ y = apex d := by rw [slice.π_app, hy']; rfl
  refine ⟨(e.map (slice.π p)).ofEq h₁ h₂, ?_⟩
  · intro i
    let V := evalAt (stdSimplex.obj₀Equiv.symm i) Y
    have hV : (slice.objEquiv x).val ≫ V = (slice.objEquiv y).val ≫ V := by
      rw [hx, hy']; exact he i
    have hl : IsLimitCone ((slice.objEquiv y).val ≫ V) := by
      rw [hy']; exact hd i
    have ha := identity_in_slice e V hV hl
    exact IsIdentity.ofEq ha (congrArg (V.app _) h₁) (congrArg (V.app _) h₂)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
