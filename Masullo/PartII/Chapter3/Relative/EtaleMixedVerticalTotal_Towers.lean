module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalForms_Levels
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothRetract
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalForms

/-! # The smooth presentation tower at each simplex -/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal

open CategoryTheory CategoryTheory.Limits AffineCris AffineCris.HorizontalForms
open CrystalPresentation
open scoped Simplicial TensorProduct

universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (P : CrystalPresentation S)

attribute [local instance] ModuleCat.hasLimitsOfShape

/-- Paper: GB Proposition 5.2.1, p. 28. The smooth tensor presentation
in simplex degree q, with the given augmentation on each copy. -/
@[expose] def tensorPresentation (q : SimplexCategory) : CrystalPresentation S where
  P := ⨂[A] _ : Fin (q.len+1), P.P
  smooth := tensorPower_smooth (A := A) (P := P.P) q.len
  π := tensorAugmentation S P.π q.len
  surjective := tensorAugmentation_surjective S P.π P.surjective q.len

section

private theorem tensor_ext (q : SimplexCategory) (n : ℕ) {X : Cris S}
    (hx : Slot.Bound X n) (f g : (tensorPresentation P q).fiber n ⟶ X)
    (h : ∀ i x, f.hom (factor S P.π P.surjective q.len n i x) =
      g.hom (factor S P.π P.surjective q.len n i x)) : f = g := by
  let T := tensorPresentation P q
  have eq : f.hom.comp (T.parameters n) = g.hom.comp (T.parameters n) :=
    PiTensorProduct.algHom_ext (R := A) (A := fun _ : Fin (q.len+1) ↦ P.P)
      (fun i ↦ AlgHom.ext (h i))
  exact T.fiber_ext hx f g (AlgHom.congr_fun eq)

private theorem transition (q : SimplexCategory) {n m : ℕᵒᵖ} (a : n ⟶ m) :
    (Prod.sectR q ℕᵒᵖ ⋙ levels P.π P.surjective).map a =
      (tensorPresentation P q).factorialTower.map a := by
  let T := tensorPresentation P q
  apply tensor_ext P q n.unop ((T.fiber_bound m.unop).mono (leOfHom a.unop))
  intro i x
  exact (RingHom.congr_fun (levels_map_factor P.π P.surjective
    (Prod.mkHom (𝟙 q) a) i) x).trans
    (T.factorialTower_map a (PiTensorProduct.singleAlgHom (R := A)
      (A := fun _ : Fin (q.len+1) ↦ P.P) i x)).symm

end

/-- The nerve restricted to one simplex is the factorial tower, by the
identity at every precision. The transition check uses all tensor factors. -/
@[expose] def towerIso (q : SimplexCategory) :
    Prod.sectR q ℕᵒᵖ ⋙ levels P.π P.surjective ≅ (tensorPresentation P q).factorialTower :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro n m a
    erw [Category.comp_id, Category.id_comp]
    exact transition P q a)

section

private def slotEquiv : P.P ≃ₐ[A] (tensorPresentation P ⦋0⦌).P :=
  let f := PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin 1 ↦ P.P) 0
  AlgEquiv.ofBijective f (by
    let e := PiTensorProduct.subsingletonEquiv (R := A) (s := fun _ : Fin 1 ↦ P.P) 0
    have he : ⇑f = ⇑e.symm := by
      funext x
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      change e (PiTensorProduct.tprod A (MonoidHom.mulSingle _ 0 x)) = x
      rw [PiTensorProduct.subsingletonEquiv_apply_tprod, MonoidHom.mulSingle_apply,
        Pi.mulSingle_eq_same]
    erw [he]
    exact e.symm.bijective)

private theorem slot_over :
    (tensorPresentation P ⦋0⦌).π.comp (slotEquiv P).toAlgHom = P.π :=
  (exists_tensorAugmentation S P.π 0).exists.choose_spec 0

private def changeTower {T U : CrystalPresentation S} (e : T.P ≃ₐ[A] U.P)
    (h : U.π.comp e.toAlgHom = T.π) : T.factorialTower ≅ U.factorialTower := by
  have hrev : T.π.comp e.symm.toAlgHom = U.π := by
    rw [← h]
    exact AlgHom.ext fun x ↦ congrArg U.π (e.apply_symm_apply x)
  refine ⟨factorialTowerMap e.toAlgHom h, factorialTowerMap e.symm.toAlgHom hrev, ?_, ?_⟩
  · rw [factorialTowerMap_comp]
    have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id A T.P :=
      AlgHom.ext fun x ↦ e.symm_apply_apply x
    simpa only [he] using (factorialTowerMap_id T)
  · rw [factorialTowerMap_comp]
    have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id A U.P :=
      AlgHom.ext fun x ↦ e.apply_symm_apply x
    simpa only [he] using (factorialTowerMap_id U)

end

/-- Paper: GB Proposition 5.2.1, p. 28. Identify the one-slot tensor
presentation with the original presentation, compatibly with precision. -/
def oneSlotIso :
    Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ levels P.π P.surjective ≅ P.factorialTower :=
  towerIso P ⦋0⦌ ≪≫ (changeTower (T := P) (U := tensorPresentation P ⦋0⦌)
    (slotEquiv P) (slot_over P)).symm

/-- The inverse inserts the parameter in the sole slot. -/
theorem oneSlotIso_inv_apply (k : ℕᵒᵖ) (x : P.P) :
    ((oneSlotIso P).inv.app k).hom (P.parameterMap k.unop x) =
      factor S P.π P.surjective 0 k.unop 0 x :=
  factorialTowerMap_apply (T := P) (U := tensorPresentation P ⦋0⦌)
    (slotEquiv P).toAlgHom (slot_over P) k x

/-- The forward map reads the unique factor as the corresponding parameter. -/
theorem oneSlotIso_apply (k : ℕᵒᵖ) (x : P.P) :
    ((oneSlotIso P).hom.app k).hom (factor S P.π P.surjective 0 k.unop 0 x) =
      P.parameterMap k.unop x := by
  rw [← oneSlotIso_inv_apply]
  exact congrArg (fun f : P.fiber k.unop ⟶ P.fiber k.unop ↦ f.hom (P.parameterMap k.unop x))
    ((oneSlotIso P).app k).inv_hom_id

/-- Paper: Complete II.3.5.2.2, p. 189 and GB §4.3, pp. 21–23.
Every tower map between simplices induces a quasi-isomorphism on the
limits of forms. The return map is used only to certify invertibility. -/
theorem simplex_quasiIso (q r : SimplexCategory)
    (f : Prod.sectR q ℕᵒᵖ ⋙ levels P.π P.surjective ⟶
      Prod.sectR r ℕᵒᵖ ⋙ levels P.π P.surjective) :
    QuasiIso (lim.map (Functor.whiskerRight f (VerticalForms.D S))) := by
  obtain ⟨_, _, ⟨F⟩, ⟨i⟩⟩ := (tensorPresentation P q).framed_retract
  obtain ⟨_, _, ⟨G⟩, ⟨j⟩⟩ := (tensorPresentation P r).framed_retract
  obtain ⟨g⟩ := (tensorPresentation P r).nonempty_factorialTower_hom (tensorPresentation P q)
  exact VerticalForms.quasiIso F ((Retract.ofIso (towerIso P q)).trans i)
    G ((Retract.ofIso (towerIso P r)).trans j) f
    ((towerIso P r).hom ≫ g ≫ (towerIso P q).inv)

end Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal
