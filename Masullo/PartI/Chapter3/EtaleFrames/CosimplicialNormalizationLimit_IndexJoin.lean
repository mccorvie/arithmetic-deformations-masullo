module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexCell

/-!
# Assembling indexed simplices into a coherent cone

Paper: Complete I.1.6.4.3, p. 46. A compatible collection on the
joins with the parameter simplices defines one cone in the functor category.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


open Simplicial SSet Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace Indexed

variable {K : SSet.{1}}

/-- The functor simplex viewed on a join. -/
@[expose] def joinMap (D : Indexed R C (n + m + 1)) :
    join Δ[n] Δ[m] ⟶ (ihom (nerve C)).obj (dgNerve R (KInj R)) :=
  (join.stdSimplexIso n m).hom ≫ D.simplexMap

theorem joinMap_left (D : Indexed R C (n + m + 1)) :
    join.inl Δ[n] Δ[m] ≫ D.joinMap = (D.pullback (lh n m)).simplexMap := by
  rw [joinMap, ← Category.assoc, inl_stdSimplexIso, simplexMap_reindex]
  rfl

theorem joinMap_right (D : Indexed R C (n + m + 1)) :
    join.inr Δ[n] Δ[m] ≫ D.joinMap = (D.pullback (rh n m)).simplexMap := by
  rw [joinMap, ← Category.assoc, inr_stdSimplexIso, simplexMap_reindex]
  rfl

theorem joinMap_map {l : ℕ} (D : Indexed R C (n + m + 1)) (β : ⦋l⦌ ⟶ ⦋m⦌) :
    join.map (𝟙 Δ[n]) (stdSimplex.map β) ≫ D.joinMap =
      (D.pullback (star OrderHom.id β.toOrderHom)).joinMap := by
  have e := map_stdSimplexIso (𝟙 ⦋n⦌) β
  rw [CategoryTheory.Functor.map_id] at e
  rw [joinMap, ← Category.assoc, e, Category.assoc, simplexMap_reindex]
  rfl

/-- The cone point and its compatible simplices on the joins. -/
structure ConeParts (R : Type) [CommRing R] (C : Type 1) [Category.{0} C] (n : ℕ)
    (K : SSet.{1}) where
  base : Indexed R C n
  faces : ∀ {k : ℕ}, K _⦋k⦌ → Indexed R C (n + k + 1)
  left : ∀ {k : ℕ} (κ : K _⦋k⦌), (faces κ).pullback (lh n k) = base
  reindex : ∀ {k l : ℕ} (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : K _⦋k⦌),
    faces (K.map β.op κ) = (faces κ).pullback (star OrderHom.id β.toOrderHom)

namespace ConeParts
variable (A : ConeParts R C n K)

/-- The cone with the prescribed indexed simplices. -/
@[expose] def stitch : join Δ[n] K ⟶ (ihom (nerve C)).obj (dgNerve R (KInj R)) :=
  (coslice.homEquiv (p := A.base.simplexMap)
    { app := fun Δ ↦ TypeCat.ofHom fun κ ↦ coslice.objEquiv.symm ⟨(A.faces (k := Δ.unop.len) κ).joinMap, by
        rw [joinMap_left, A.left]⟩
      naturality := fun Δ Δ' f ↦ by
        ext κ
        refine coslice.objEquiv.injective (Subtype.ext ?_)
        refine Eq.trans ?_ (coslice.objEquiv_map_coe f _).symm
        refine (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans
          (Eq.trans ?_ (congrArg (fun t ↦ join.map (𝟙 _) (stdSimplex.map f.unop) ≫ Subtype.val t)
            (Equiv.apply_symm_apply _ _)).symm)
        exact (congrArg joinMap (A.reindex f.unop κ)).trans (joinMap_map _ f.unop).symm }).val

theorem stitch_left :
    join.inl Δ[n] K ≫ A.stitch = A.base.simplexMap :=
  (coslice.homEquiv _).property

theorem stitch_part {k : ℕ} (κ : K _⦋k⦌) :
    join.map (𝟙 Δ[n]) (yonedaEquiv.symm κ) ≫ A.stitch = (A.faces κ).joinMap := by
  rw [stitch, ← coslice.objEquiv_app_coe]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

theorem stitch_right {k : ℕ} (κ : K _⦋k⦌) :
    (join.inr Δ[n] K ≫ A.stitch).app _ κ =
      yonedaEquiv ((A.faces κ).pullback (rh n k)).simplexMap := by
  rw [← joinMap_right, ← stitch_part A, join.inr_map_assoc]
  exact ((yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv.apply_symm_apply κ))).symm

theorem stitch_eval_part {k : ℕ} (κ : K _⦋k⦌) (a : C) :
    part (A.stitch ≫ evalAt (nerveEquiv.symm a) _) κ = (A.faces κ).value a := by
  rw [part, ← Category.assoc, stitch_part, joinMap, Category.assoc, simplexMap_eval]
  exact ofJoin_toJoin _

end ConeParts
end Indexed
end Masullo.Complete.EInfinity.Holim
