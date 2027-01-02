module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedJointForms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal_Towers

/-!
# Substitution in all slots of a crystalline presentation

Complete II.3.5.2.2, p. 189 and GB Proposition 5.2.1, p. 28.
The simplex map can identify slots. Multiplication in the target then
combines their images. The precision index counts the order minus one.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange

open CategoryTheory AffineCris AffineCris.HorizontalForms VerticalTotal JointForms
open scoped Simplicial TensorProduct

universe u

local notation "Idx" => SimplexCategory × ℕᵒᵖ

section

variable {R B T : Type u} [CommRing R] [CommRing B] [Algebra R B] [CommRing T]
  {k : ℕ}

private theorem liftSlots [Algebra R T] (g : Fin (k+1) → B →ₐ[R] T) :
    ∃ a : (⨂[R] _ : Fin (k+1), B) →ₐ[R] T,
      ∀ j, a.comp (PiTensorProduct.singleAlgHom j) = g j := by
  let m := (MultilinearMap.mkPiAlgebra R (Fin (k+1)) T).compLinearMap
    (fun j ↦ (g j).toLinearMap)
  have hm (x : Fin (k+1) → B) : m x = ∏ j, g j (x j) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y ↦ by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  refine ⟨a, fun j ↦ AlgHom.ext fun x ↦ ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod R (MonoidHom.mulSingle _ j x)) = g j x
  rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single j]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro l _ hl
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hl, map_one]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

private theorem slotsExt {g h : (⨂[R] _ : Fin (k+1), B) →+* T}
    (e : ∀ j x, g (PiTensorProduct.singleAlgHom j x) =
      h (PiTensorProduct.singleAlgHom j x)) : g = h := by
  let := (g.comp (algebraMap R _)).toAlgebra
  let u : (⨂[R] _ : Fin (k+1), B) →ₐ[R] T := { __ := g, commutes' := fun _ ↦ rfl }
  let v : (⨂[R] _ : Fin (k+1), B) →ₐ[R] T :=
    { __ := h, commutes' := fun a ↦ by
        change h _ = g (algebraMap R _ a)
        rw [← (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Fin (k+1) ↦ B) 0).commutes]
        exact (e 0 _).symm }
  have eq : u = v := PiTensorProduct.algHom_ext (fun j ↦ AlgHom.ext (e j))
  exact congrArg AlgHom.toRingHom eq

end

variable {A C : DividedPowerRing.{u}} {S : CrisBase A} {U : CrisBase C}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType C U.R]
  {c : BaseMap S U} {P : CrystalPresentation S} {Q : CrystalPresentation U}
  (p : Change c P Q) {q r : SimplexCategory}

local notation "slot(" baseRing "," pres "," j ")" => PiTensorProduct.singleAlgHom
  (R := baseRing) (A := fun _ ↦ CrystalPresentation.P pres) j

section

private theorem powerExists (α : q ⟶ r) :
    ∃ a : (tensorPresentation P q).P →+* (tensorPresentation Q r).P,
      (∀ x, a (algebraMap A _ x) = algebraMap C _ (c.σ x)) ∧
      ∀ j : Fin (q.len+1), ∀ x, a (slot(A,P,j) x) =
        slot(C,Q,α.toOrderHom j) (p.hom x) := by
  let T := (tensorPresentation Q r).P
  let := ((algebraMap C T).comp c.σ).toAlgebra
  let g (j : Fin (q.len+1)) : P.P →ₐ[A] T :=
    { __ := (slot(C,Q,α.toOrderHom j)).toRingHom.comp p.hom
      commutes' := fun x ↦ (congrArg (slot(C,Q,α.toOrderHom j)) (p.base x)).trans
        ((slot(C,Q,α.toOrderHom j)).commutes _) }
  obtain ⟨a, ha⟩ := liftSlots g
  exact ⟨a.toRingHom, a.commutes, fun j ↦ AlgHom.congr_fun (ha j)⟩

private theorem powerOver (α : q ⟶ r) :
    (tensorPresentation Q r).π.toRingHom.comp (powerExists p α).choose =
      c.closed.comp (tensorPresentation P q).π.toRingHom := by
  refine slotsExt (R := A) (B := P.P) (k := q.len) fun j x ↦ ?_
  exact (congrArg (tensorPresentation Q r).π ((powerExists p α).choose_spec.2 j x)).trans
    ((AlgHom.congr_fun ((exists_tensorAugmentation U Q.π r.len).exists.choose_spec
      (α.toOrderHom j)) _).trans ((p.over x).trans
        (congrArg c.closed (AlgHom.congr_fun
          ((exists_tensorAugmentation S P.π q.len).exists.choose_spec j) x)).symm))

end

/-- Apply the change in every slot, sending slot j to slot α(j). -/
def power (α : q ⟶ r) :
    Change c (tensorPresentation P q) (tensorPresentation Q r) where
  hom := (powerExists p α).choose
  base := (powerExists p α).choose_spec.1
  over := RingHom.congr_fun (powerOver p α)

/-- The action on single factors determines the tensor substitution. -/
theorem power_apply (α : q ⟶ r) (j : Fin (q.len+1)) (x : P.P) :
    (power p α).hom (slot(A,P,j) x) =
      slot(C,Q,α.toOrderHom j) (p.hom x) :=
  (powerExists p α).choose_spec.2 j x

/-- The PD map at a finite precision acts by substitution in every factor. -/
theorem power_factor (α : q ⟶ r) (n : ℕ) (j : Fin (q.len+1)) (x : P.P) :
    (power p α).level n (factor S P.π P.surjective q.len n j x) =
      factor U Q.π Q.surjective r.len n (α.toOrderHom j) (p.hom x) :=
  ((power p α).level_parameter n (slot(A,P,j) x)).trans
    (congrArg ((tensorPresentation Q r).parameterMap n) (power_apply p α j x))

/-- Two PD maps out of a finite tensor envelope agree if both implement
the given change on all factors. -/
theorem factor_ext (α : q ⟶ r) {n m : ℕ} (h : m ≤ n)
    {g l : ((tensorPresentation P q).fiber n).B →+* ((tensorPresentation Q r).fiber m).B}
    (hg : ((tensorPresentation P q).fiber n).B.dividedPowers.IsDPMorphism
      ((tensorPresentation Q r).fiber m).B.dividedPowers g)
    (hl : ((tensorPresentation P q).fiber n).B.dividedPowers.IsDPMorphism
      ((tensorPresentation Q r).fiber m).B.dividedPowers l)
    (eg : ∀ j x, g (factor S P.π P.surjective q.len n j x) =
      factor U Q.π Q.surjective r.len m (α.toOrderHom j) (p.hom x))
    (el : ∀ j x, l (factor S P.π P.surjective q.len n j x) =
      factor U Q.π Q.surjective r.len m (α.toOrderHom j) (p.hom x)) : g = l := by
  have aux (b : ((tensorPresentation P q).fiber n).B →+* ((tensorPresentation Q r).fiber m).B)
      (hb : ∀ j x, b (factor S P.π P.surjective q.len n j x) =
        factor U Q.π Q.surjective r.len m (α.toOrderHom j) (p.hom x)) :
      b.comp ((tensorPresentation P q).parameterMap n) =
        ((tensorPresentation Q r).parameterMap m).comp (power p α).hom :=
    slotsExt (R := A) (B := P.P) (k := q.len) fun j x ↦ (hb j x).trans
      (congrArg ((tensorPresentation Q r).parameterMap m) (power_apply p α j x)).symm
  exact ((power p α).unique h).unique
    ⟨RingHom.congr_fun (aux g eg), hg⟩ ⟨RingHom.congr_fun (aux l el), hl⟩

local notation "N(" T ")" => HorizontalForms.levels (CrystalPresentation.π T)
  (CrystalPresentation.surjective T)
local notation "atLevel(" i ")" => Change.level (power p (𝟙 (Prod.fst i))) (Opposite.unop (Prod.snd i))

/-- Joint naturality for arbitrary simplex operators and precision transitions. -/
theorem power_natural {i j : Idx} (t : i ⟶ j) :
    (atLevel(j)).comp ((N(P)).map t).hom.toRingHom =
      ((N(Q)).map t).hom.toRingHom.comp atLevel(i) := by
  refine factor_ext p t.1 (leOfHom t.2.unop)
    (((power p (𝟙 j.1)).level_pd _).comp _ ((N(P)).map t).pd)
    (((N(Q)).map t).pd.comp _ ((power p (𝟙 i.1)).level_pd _)) ?_ ?_
  · intro a x
    exact (congrArg atLevel(j) (RingHom.congr_fun
      (levels_map_factor P.π P.surjective t a) x)).trans (power_factor p (𝟙 j.1) _ _ x)
  · intro a x
    exact (congrArg ((N(Q)).map t).hom (power_factor p (𝟙 i.1) _ a x)).trans
      (RingHom.congr_fun (levels_map_factor Q.π Q.surjective t _) (p.hom x))

/-- The small module diagram of the finite tensor envelopes changes semilinearly. -/
@[expose] def powerRings : N(P) ⋙ VerticalForms.rings S ⟶
    N(Q) ⋙ VerticalForms.rings U ⋙ ModuleCat.restrictScalars c.σ where
  app i := ModuleCat.ofHom (X := (VerticalForms.rings S).obj ((N(P)).obj i))
    (Y := (ModuleCat.restrictScalars c.σ).obj ((VerticalForms.rings U).obj ((N(Q)).obj i)))
    { toFun := atLevel(i)
      map_add' := map_add _
      map_smul' := (power p (𝟙 i.1)).level_smul i.2.unop }
  naturality _ _ t := ModuleCat.hom_ext (LinearMap.ext (RingHom.congr_fun (power_natural p t)))

/-- Semilinear substitution on the joint diagram of complexes of forms. -/
@[expose] def powerForms : N(P) ⋙ VerticalForms.D S ⟶
    N(Q) ⋙ VerticalForms.D U ⋙ JointForms.restrict c.σ where
  app i := (power p (𝟙 i.1)).levels.app i.2
  naturality i j t := forms_square c.σ ((N(P)).map t) ((N(Q)).map t)
    ((power p (𝟙 i.1)).level_pd _) ((power p (𝟙 i.1)).level_base _)
    ((power p (𝟙 j.1)).level_pd _) ((power p (𝟙 j.1)).level_base _) (power_natural p t)

/-- Reading the only slot commutes with the PD change of presentation. -/
theorem oneSlot (k : ℕᵒᵖ) :
    (p.level k.unop).comp ((oneSlotIso P).hom.app k).hom.toRingHom =
      ((oneSlotIso Q).hom.app k).hom.toRingHom.comp ((power p (𝟙 ⦋0⦌)).level k.unop) := by
  let u := (oneSlotIso P).app k
  let v := (oneSlotIso Q).app k
  let l := (power p (𝟙 ⦋0⦌)).level k.unop
  have h : (p.level k.unop) = v.hom.hom.toRingHom.comp (l.comp u.inv.hom.toRingHom) := by
    apply (p.unique (le_refl k.unop)).unique
    · exact ⟨p.level_parameter _, p.level_pd _⟩
    refine ⟨fun x ↦ ?_, v.hom.pd.comp _
      (((power p (𝟙 ⦋0⦌)).level_pd _).comp _ u.inv.pd)⟩
    exact (congrArg (v.hom.hom.toRingHom.comp l) (oneSlotIso_inv_apply P k x)).trans
      ((congrArg v.hom.hom (power_factor p (𝟙 ⦋0⦌) k.unop 0 x)).trans
        (oneSlotIso_apply Q k (p.hom x)))
  exact RingHom.ext fun x ↦ (RingHom.congr_fun h (u.hom.hom x)).trans
    (congrArg (v.hom.hom.toRingHom.comp l)
      (congrArg (fun f ↦ Cris.Hom.hom f x) u.hom_inv_id))

section

private theorem compareForms {P₀ : CrystalPresentation S} {Q₀ : CrystalPresentation U}
    (p₀ : Change c P₀ Q₀) (k : ℕᵒᵖ) (i : P₀.fiber k.unop ⟶ P.fiber k.unop)
    (j : Q₀.fiber k.unop ⟶ Q.fiber k.unop)
    (h : (p.level k.unop).comp i.hom.toRingHom = j.hom.toRingHom.comp (p₀.level k.unop)) :
    (VerticalForms.D S).map i ≫ p.levels.app k =
      p₀.levels.app k ≫ (JointForms.restrict c.σ).map ((VerticalForms.D U).map j) :=
  forms_square c.σ i j (p₀.level_pd _) (p₀.level_base _) (p.level_pd _) (p.level_base _) h

end

/-- The forward arrow of the one-slot isomorphism with explicit tensor source. -/
@[expose] def readSlot (P : CrystalPresentation S) (k : ℕᵒᵖ) :
    (tensorPresentation P ⦋0⦌).fiber k.unop ⟶ P.fiber k.unop :=
  (oneSlotIso P).hom.app k

/-- The same square in every degree of the de Rham complex. -/
theorem oneSlot_forms (k : ℕᵒᵖ) :
    (VerticalForms.D S).map (readSlot P k) ≫ p.levels.app k =
      (power p (𝟙 ⦋0⦌)).levels.app k ≫ (JointForms.restrict c.σ).map
        ((VerticalForms.D U).map (readSlot Q k)) :=
  compareForms p (power p (𝟙 ⦋0⦌)) k (readSlot P k)
    (readSlot Q k) (oneSlot p k)

section Laws

variable {E : DividedPowerRing.{u}} {V : CrisBase E} [Algebra.FiniteType E V.R]
  {T : CrystalPresentation V} {d : BaseMap U V} {b : BaseMap S V}

/-- A change fixing the parameters induces the identity on each finite envelope. -/
theorem level_id {c₀ : BaseMap S S} (p₀ : Change c₀ P P)
    (h : ∀ x, p₀.hom x = x) (n : ℕ) : p₀.level n = RingHom.id _ :=
  (p₀.unique (le_refl n)).unique ⟨p₀.level_parameter _, p₀.level_pd _⟩
    ⟨fun x ↦ (congrArg (P.parameterMap n) (h x)).symm,
      (DividedPowers.DPMorphism.id _).isDPMorphism⟩

/-- Composition can be tested on the original presentation. -/
theorem level_comp (v : Change d Q T) (w : Change b P T)
    (h : ∀ x, v.hom (p.hom x) = w.hom x) (n : ℕ) :
    (v.level n).comp (p.level n) = w.level n :=
  (w.unique (le_refl n)).unique
    ⟨fun x ↦ (congrArg (v.level n) (p.level_parameter n x)).trans
      ((v.level_parameter n _).trans (congrArg (T.parameterMap n) (h x))),
      (v.level_pd n).comp _ (p.level_pd n)⟩ ⟨w.level_parameter _, w.level_pd _⟩

/-- Identity substitution on all tensor powers. -/
theorem power_id {c₀ : BaseMap S S} (p₀ : Change c₀ P P)
    (h : ∀ x, p₀.hom x = x) (q : SimplexCategory) :
    (power p₀ (𝟙 q)).hom = RingHom.id _ :=
  slotsExt (R := A) (B := P.P) (k := q.len) fun j x ↦
    (power_apply p₀ (𝟙 q) j x).trans (congrArg (slot(A,P,j)) (h x))

/-- Composition including simultaneous reindexing of tensor factors. -/
theorem power_comp (v : Change d Q T) (w : Change b P T)
    (h : ∀ x, v.hom (p.hom x) = w.hom x) {s : SimplexCategory} (α : q ⟶ r) (β : r ⟶ s) :
    (power v β).hom.comp (power p α).hom = (power w (α ≫ β)).hom :=
  slotsExt (R := A) (B := P.P) (k := q.len) fun j x ↦
    (congrArg (power v β).hom (power_apply p α j x)).trans
      ((power_apply v β _ _).trans ((congrArg (slot(E,T,β.toOrderHom (α.toOrderHom j)))
        (h x)).trans (power_apply w (α ≫ β) j x).symm))

end Laws

end Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange
