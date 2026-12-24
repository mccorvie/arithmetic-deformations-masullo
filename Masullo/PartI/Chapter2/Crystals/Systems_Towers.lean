module

public import Masullo.PartI.Chapter2.Crystals.Coefficients
import Masullo.PartI.Chapter2.CrystallineSite.Diagram
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Precision lifting and scalar-kernel density for the local towers
(Complete Theorem I.2.2.3.3, p. 62). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory MonoidalCategory Masullo.ADII Masullo.ADII.Site Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.PartII.Chapter2
open scoped Simplicial TensorProduct

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- Each projection from the completed coefficient algebra is surjective. -/
theorem coeffProj_surjective (r : ℕ+) : Function.Surjective (coeffProj ℓ r) := by
  intro a
  obtain ⟨b, hb⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) a
  let U := (labelPresentation ℓ).blocks 0
  refine ⟨U.fractional.GHEquiv (U.fractional.GSystem.of b), ?_⟩
  change (U.fractional.GHEquiv.symm (U.fractional.GHEquiv (U.fractional.GSystem.of b))).val r.val = a
  rw [RingEquiv.symm_apply_apply]
  exact hb

/-- The coefficient projections respect reduction of precision. -/
theorem coeffProj_precision {r s : ℕ+} (h : r ≤ s) (a : coeffA ℓ) :
    ((chartRings0 R).map (precisionHom ℓ h).op).hom (coeffProj ℓ s a) = coeffProj ℓ r a := by
  let U := (labelPresentation ℓ).blocks 0
  let z : U.fractional.GSystem.limit := U.fractional.GHEquiv.symm a
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z.val s.val)
  have hr := U.fractional.GSystem.compat z ((PNat.coe_le_coe _ _).mpr h)
  rw [← hx, Ideal.Quotient.factor_mk] at hr
  have hs_res : (⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R).res x = coeffProj ℓ s a := hx
  have hr_res : (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).res x = coeffProj ℓ r a := hr
  rw [← hs_res, ← hr_res]
  exact Index.ringMap_precision ℓ ⦋0⦌ h x

private theorem systemTrans_comp {r s t : ℕ+} (h : r ≤ s) (k : s ≤ t) (v : systemModule M ℓ t) :
    systemTrans M ℓ h (systemTrans M ℓ k v) = systemTrans M ℓ (h.trans k) v := by
  have he : (precisionHom ℓ k).op ≫ (precisionHom ℓ h).op = (precisionHom ℓ (h.trans k)).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Chart.Hom.ext (Category.id_comp (𝟙 ℓ)))
  exact (PresheafOfModules.map_comp_apply M (precisionHom ℓ k).op
    (precisionHom ℓ h).op v).symm.trans (M.congr_map_apply he v)

private theorem systemTrans_refl (r : ℕ+) (v : systemModule M ℓ r) :
    systemTrans M ℓ (le_rfl : r ≤ r) v = v :=
  by
    change (M.map (𝟙 (Opposite.op (⟨ℓ,r⟩ : Chart R)))).hom v = v
    simp only [PresheafOfModules.map_id]
    rfl

private theorem systemTrans_surjective (hM : TowerAt M ℓ) {r s : ℕ+} (h : r ≤ s) :
    Function.Surjective (systemTrans M ℓ h) := by
  let f := (chartRings0 R).map (precisionHom ℓ h).op
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨b, hb⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) y
    exact ⟨(⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R).res b, (Index.ringMap_precision ℓ ⦋0⦌ h b).trans hb⟩
  let A := systemModule M ℓ s
  let B := systemModule M ℓ r
  let E := (ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv A B
  let e := E.symm (M.map (precisionHom ℓ h).op)
  haveI : IsIso e := hM.bc h
  have hgen : Function.Surjective (pullGen f.hom A) := by
    intro y
    refine pull_induction f.hom A (P := fun y => ∃ x, pullGen f.hom A x = y) ?_ ?_ y
    · intro b v
      obtain ⟨a, ha⟩ := hf b
      refine ⟨a • v, ?_⟩
      rw [map_smulₛₗ]
      exact congrArg (· • pullGen f.hom A v) ha
    · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, map_add _ _ _⟩
  intro y
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso e).2 y
  obtain ⟨v, hv⟩ := hgen x
  have he : e (pullGen f.hom A v) = systemTrans M ℓ h v :=
    congrArg (fun g => g.hom v) (E.apply_symm_apply (M.map (precisionHom ℓ h).op))
  exact ⟨v, he.symm.trans ((congrArg e hv).trans hx)⟩

/-- Every finite-level section of a Cartesian tower lifts to the inverse limit. -/
theorem limit_lift (hM : TowerAt M ℓ) (r : ℕ+) (v : systemModule M ℓ r) :
    ∃ x : Mlim M ℓ, x.val r = v := by
  let level (n : ℕ) : ℕ+ := ⟨r.val + n, by have := r.pos; omega⟩
  have hlevel : Monotone level := fun _ _ h => Nat.add_le_add_left h _
  have hs (n : ℕ) : Function.Surjective (systemTrans M ℓ (hlevel (Nat.le_succ n))) :=
    systemTrans_surjective hM _
  let x : (n : ℕ) → systemModule M ℓ (level n) :=
    fun n => Nat.rec (motive := fun n => systemModule M ℓ (level n))
      (show systemModule M ℓ (level 0) from v)
      (fun n a => (hs n a).choose) n
  have hx (n : ℕ) : systemTrans M ℓ (hlevel (Nat.le_succ n)) (x (n+1)) = x n :=
    (hs n (x n)).choose_spec
  have hcomp {n m : ℕ} (h : n ≤ m) : systemTrans M ℓ (hlevel h) (x m) = x n := by
    induction h with
    | refl => exact systemTrans_refl _ _
    | @step m h ih =>
      rw [← systemTrans_comp (hlevel h) (hlevel (Nat.le_succ m)), hx, ih]
  have hu (s : ℕ+) : s ≤ level s.val := Nat.le_add_left _ _
  let y : SystemProd M ℓ := fun s => systemTrans M ℓ (hu s) (x s.val)
  have hy : systemCompat M ℓ y := by
    intro s t h
    have hst : s.val ≤ t.val := h
    change systemTrans M ℓ (hu s) (x s.val) =
      systemTrans M ℓ h (systemTrans M ℓ (hu t) (x t.val))
    rw [← hcomp hst, systemTrans_comp, systemTrans_comp]
  refine ⟨⟨y, hy⟩, ?_⟩
  change systemTrans M ℓ (hu r) (x r.val) = v
  exact (hcomp (Nat.zero_le r.val))


section

private theorem pullGen_kernel {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (P : ModuleCat.{0} A) (x : P)
    (hx : pullGen f P x = 0) : x ∈ RingHom.ker f • (⊤ : Submodule A P) := by
  letI := f.toAlgebra
  let I := RingHom.ker f
  let b := RingHom.quotientKerEquivOfSurjective hf
  let b' : (A ⧸ I) ≃ₐ[A] B :=
    { __ := b
      map_smul' := fun x y => (b.map_mul (Ideal.Quotient.mk I x) y).trans
        (congrArg (· * b y) (RingHom.quotientKerEquivOfSurjective_apply_mk hf x)) }
  let g := b'.toLinearEquiv.rTensor P
  have he : g ((1 : A ⧸ I) ⊗ₜ[A] x) = 0 := by
    rw [LinearEquiv.rTensor_tmul]
    exact (congrArg (fun b : B => b ⊗ₜ[A] x) (map_one b')).trans hx
  have he' : ((1 : A ⧸ I) ⊗ₜ[A] x) = 0 := g.injective (he.trans (map_zero g).symm)
  have he'' : x ∈ LinearMap.ker (TensorProduct.mk A (A ⧸ I) P 1) := he'
  rw [LinearMap.ker_tensorProductMk] at he''
  exact he''

private theorem systemTrans_kernel (hM : TowerAt M ℓ) {r s : ℕ+} (h : r ≤ s)
    (x : systemModule M ℓ s) (hx : systemTrans M ℓ h x = 0) :
    x ∈ RingHom.ker ((chartRings0 R).map (precisionHom ℓ h).op).hom •
      (⊤ : Submodule ((chartRings0 R).obj (Opposite.op ⟨ℓ,s⟩)) (systemModule M ℓ s)) := by
  let f := (chartRings0 R).map (precisionHom ℓ h).op
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨b,hb⟩ := Index.res_surjective (⟨⟨ℓ,r⟩,⦋0⦌⟩ : Index R) y
    exact ⟨(⟨⟨ℓ,s⟩,⦋0⦌⟩ : Index R).res b, (Index.ringMap_precision ℓ ⦋0⦌ h b).trans hb⟩
  let P := systemModule M ℓ s
  let Q := systemModule M ℓ r
  let adj := (ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv P Q
  let e := adj.symm (M.map (precisionHom ℓ h).op)
  haveI : IsIso e := hM.bc h
  have he : e (pullGen f.hom P x) = systemTrans M ℓ h x :=
    congrArg (fun g => g.hom x) (adj.apply_symm_apply (M.map (precisionHom ℓ h).op))
  have hz : pullGen f.hom P x = 0 :=
    (ConcreteCategory.bijective_of_isIso e).1 (he.trans (hx.trans e.hom.map_zero.symm))
  exact pullGen_kernel f.hom hf P x hz

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. For a finite projective tower,
multiples of the scalar projection kernel are dense in the module projection kernel. -/
theorem TowerAt.scalarKernel_dense (hM : TowerAt M ℓ) {r s : ℕ+} (h : r ≤ s)
    (v : Mlim M ℓ) (hv : v.val r = 0) :
    ∃ w : Mlim M ℓ, w ∈ RingHom.ker (coeffProj ℓ r) • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ)) ∧
      w.val s = v.val s := by
  have hmem := systemTrans_kernel hM h (v.val s) ((v.property h).symm.trans hv)
  let I := RingHom.ker (coeffProj ℓ r)
  let J := I • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ))
  refine Submodule.smul_induction_on hmem (p := fun x => ∃ w : Mlim M ℓ, w ∈ J ∧ w.val s = x)
    (fun b hb x hx => ?_) (fun x y hx hy => ?_)
  · obtain ⟨a,ha⟩ := coeffProj_surjective (ℓ := ℓ) s b
    obtain ⟨w,hw⟩ := limit_lift hM s x
    have ha0 : coeffProj ℓ r a = 0 :=
      (coeffProj_precision h a).symm.trans ((congrArg ((chartRings0 R).map (precisionHom ℓ h).op).hom ha).trans hb)
    exact ⟨a • w, Submodule.smul_mem_smul ha0 Submodule.mem_top, congrArg₂ (· • ·) ha hw⟩
  · obtain ⟨u,hu,hux⟩ := hx
    obtain ⟨w,hw,hwy⟩ := hy
    exact ⟨u+w, J.add_mem hu hw, congrArg₂ (· + ·) hux hwy⟩

end
end Masullo.Complete.Crystals
