module

public import Masullo.GeneralBases.Sec6_SlotTower
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Vertical forms on mixed crystalline towers

For the affine calculation in Complete II.3.5.2.2, p. 189, we use GB (3.1.1)
with the structure crystal. The functor has the actual tensor complexes as
values, so both the formulas on words and the additive slot model use the
same generators. The comparison of towers concerns ordinary inverse limits.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.VerticalForms

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u
variable {A : DividedPowerRing.{u}} (S : CrisBase A) [Algebra.FiniteType A S.R]

/-- Paper: GB (3.1.1), p. 10. Transport the chosen functor along its specified
objectwise isomorphisms to the complexes with structure coefficients. -/
@[expose] def D : Cris S ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  let h := (structureCrystal S).exists_deRhamFunctor
  let G := h.choose
  let e := h.choose_spec.choose
  { obj := (structureCrystal S).deRhamComplex
    map := fun {X Y} f ↦ (e X).inv ≫ G.map f ≫ (e Y).hom
    map_id := fun X ↦ by rw [G.map_id, Category.id_comp, Iso.inv_hom_id]
    map_comp := fun f g ↦ by
      rw [G.map_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc] }

variable {S}

/-- The form with coefficient m and ordered list of exact factors dw. -/
@[expose] def word (X : Cris S) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    ((D S).obj X).X k :=
  Slot.word (structureCrystal S) X m w

/-- Paper: GB §3.1, p. 10. Substitution acts on the coefficient and each parameter. -/
theorem map_word {X Y : Cris S} (f : X ⟶ Y) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    ((D S).map f).f k (word X m w) = word Y (f.hom m) (f.hom ∘ w) :=
  (structureCrystal S).exists_deRhamFunctor.choose_spec.choose_spec f k m w

/-- The underlying additive diagram with its differential and restriction formulas. -/
@[expose] def model (S : CrisBase A) [Algebra.FiniteType A S.R] :
    Slot.Model (structureCrystal S) where
  D := D S ⋙ (forget₂ (ModuleCat A) AddCommGrpCat).mapHomologicalComplex (.up ℕ)
  read _ _ := AddEquiv.refl _
  d X k x := by
    have h : ((D S).obj X).d k (k+1) =
        X.covariantDifferential ((structureCrystal S).connection X) k :=
      CochainComplex.of_d _ _ k
    exact ConcreteCategory.congr_hom h x
  map f _ m w := map_word f m w

section

private theorem connection (X : Cris S) (m : X.B) :
    (structureCrystal S).connection X m = (1 : X.B) ⊗ₜ[X.B] X.d m := by
  let F := structureCrystal S
  have unit : F.connection X (1 : X.B) = 0 := by
    obtain ⟨_, _, h⟩ := X.firstOrder_sections
    obtain ⟨l, hl, _⟩ := h .left
    obtain ⟨r, hr, _⟩ := h .right
    obtain ⟨ι, hi, _, hd⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
    apply hi
    exact (hd (1 : X.B)).trans (((congrArg₂ (fun a b : X.firstOrder.B ↦ a - b)
      l.hom.map_one r.hom.map_one).trans (sub_self _)).trans ι.map_zero.symm)
  have hm : m • (1 : X.B) = m := mul_one _
  exact (congrArg (F.connection X) hm.symm).trans
    (((F.connection X).leibniz m (1 : X.B)).trans (by rw [unit, smul_zero, zero_add]; rfl))

end

/-- Paper: GB (3.1.1), p. 10. The differential wedges dm on the left. -/
theorem d_word (X : Cris S) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    ((D S).obj X).d k (k+1) (word X m w) = word X 1 (Fin.cons m w) := by
  let F := structureCrystal S
  have h : ((D S).obj X).d k (k+1) = X.covariantDifferential (F.connection X) k :=
    CochainComplex.of_d _ _ k
  rw [h]
  refine ((X.existsUnique_covariantDifferential (F.connection X) k).exists.choose_spec m w).trans ?_
  let one : F.value X := (1 : X.B)
  have hc : F.connection X m = one ⊗ₜ[X.B] X.d m := connection X m
  rw [hc, LinearMap.lTensor_tmul, (X.exists_wedgeLeft _).choose_spec]
  exact congrArg (fun v ↦ (1 : X.B) ⊗ₜ[X.B] X.wedge v) (Fin.comp_cons X.d.toDerivation m w).symm

section Towers

variable {T V U W : ℕᵒᵖ ⥤ Cris S} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Endomorphisms of a retract act homotopically on the additive limit.
Extend them to the framed tower and restrict the resulting homotopy. -/
theorem homotopic (R : Slot.Framing U ι) (a : Retract T U) (f g : T ⟶ T) :
    Nonempty (Homotopy (lim.map (Functor.whiskerRight f (model S).D))
      (lim.map (Functor.whiskerRight g (model S).D))) := by
  let L := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (model S).D ⋙ lim
  have h : Nonempty (Homotopy (L.map (a.r ≫ f ≫ a.i)) (L.map (a.r ≫ g ≫ a.i))) :=
    R.homotopic (model S) _ _
  obtain ⟨p⟩ := h
  have q := (p.compLeft (L.map a.i)).compRight (L.map a.r)
  have eq (v : T ⟶ T) : (L.map a.i ≫ L.map (a.r ≫ v ≫ a.i)) ≫ L.map a.r = L.map v := by
    rw [← L.map_comp, ← L.map_comp, ← Category.assoc a.i a.r, a.retract, Category.id_comp,
      Category.assoc, a.retract, Category.comp_id]
  rw [eq, eq] at q
  exact ⟨q⟩

section

/-- A round trip acts by the identity up to additive homotopy whenever
the starting tower is a retract of a finitely framed tower. -/
theorem homotopyComp (R : Slot.Framing U ι) (a : Retract T U)
    (f : T ⟶ V) (g : V ⟶ T) :
    Nonempty (Homotopy (lim.map (Functor.whiskerRight f (model S).D) ≫
      lim.map (Functor.whiskerRight g (model S).D)) (𝟙 _)) := by
  let L := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (model S).D ⋙ lim
  change Nonempty (Homotopy (L.map f ≫ L.map g) (𝟙 (L.obj T)))
  rw [← L.map_comp, ← L.map_id]
  exact homotopic R a _ _

private theorem reflectLimit {B : Type u} [CommRing B]
    {X Y : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} B) ℕ} (p : X ⟶ Y)
    (h : QuasiIso (lim.map (Functor.whiskerRight p
      ((forget₂ (ModuleCat B) AddCommGrpCat).mapHomologicalComplex (.up ℕ))))) :
    QuasiIso (lim.map p) := by
  let F := forget₂ (ModuleCat B) AddCommGrpCat
  let e := preservesLimitNatIso (J := ℕᵒᵖ) (F.mapHomologicalComplex (.up ℕ))
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).mp
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app X) (e.app Y)
    (e.hom.naturality p).symm)).mpr h

end

/-- Any return map gives a homotopy inverse after passing to the additive limits. -/
@[expose] def homotopyEquiv (R : Slot.Framing U ι) (a : Retract T U)
    (P : Slot.Framing W κ) (b : Retract V W) (f : T ⟶ V) (g : V ⟶ T) :
    HomotopyEquiv (limit (T ⋙ (model S).D)) (limit (V ⋙ (model S).D)) where
  hom := lim.map (Functor.whiskerRight f (model S).D)
  inv := lim.map (Functor.whiskerRight g (model S).D)
  homotopyHomInvId := (homotopyComp R a f g).some
  homotopyInvHomId := (homotopyComp P b g f).some

/-- Paper: Complete II.3.5.2.2, p. 189, using GB §4.3, pp. 21–23.
For two retracts of finitely framed towers, a map in each direction suffices
for the induced linear comparison on completed forms to be a quasi-isomorphism. -/
theorem quasiIso (R : Slot.Framing U ι) (a : Retract T U)
    (P : Slot.Framing W κ) (b : Retract V W) (f : T ⟶ V) (g : V ⟶ T) :
    QuasiIso (lim.map (Functor.whiskerRight f (D S))) := by
  apply reflectLimit
  exact (homotopyEquiv R a P b f g).quasiIso_hom

end Towers

section Terms

/-- Linear maps out of a term are determined on the words, including in degree zero. -/
theorem word_ext (X : Cris S) (k : ℕ) {M : ModuleCat.{u} A}
    {r s : ((D S).obj X).X k ⟶ M}
    (h : ∀ m (w : Fin k → X.B), r (word X m w) = s (word X m w)) : r = s :=
  ModuleCat.hom_ext (LinearMap.ext fun z ↦ DFunLike.congr_fun
    (Slot.word_ext (structureCrystal S) X k
      (f := r.hom.toAddMonoidHom) (g := s.hom.toAddMonoidHom) h) z)

/-- Paper: GB (3.1.1), p. 10. Cancel the free rank-one coefficient and
identify the alternating quotient with the ordinary exterior power. -/
def exterior (X : Cris S) (k : ℕ) :
    ((D S).obj X).X k ≃ₗ[A] RestrictScalars A X.B (⋀[X.B]^k X.Omega) :=
  let e := (TensorProduct.lid X.B (X.forms k)).trans (Slot.formsEquivExteriorPower X k).choose
  { toAddEquiv := e.toAddEquiv
    map_smul' := fun a t ↦ e.map_smul (algebraMap A X.B a) t }

/-- The coefficient acts by multiplication on the ordered wedge. -/
theorem exterior_apply (X : Cris S) {k : ℕ} (m : X.B) (ω : Fin k → X.Omega) :
    exterior X k (m ⊗ₜ[X.B] X.wedge ω) = m • exteriorPower.ιMulti X.B k ω := by
  let e := (Slot.formsEquivExteriorPower X k).choose
  exact (congrArg e (TensorProduct.lid_tmul (X.wedge ω) m)).trans
    ((e.map_smul m _).trans (congrArg (m • ·) ((Slot.formsEquivExteriorPower X k).choose_spec ω)))

/-- The exterior-power identification on the generators of the complex. -/
theorem exterior_word (X : Cris S) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    exterior X k (word X m w) = m • exteriorPower.ιMulti X.B k (fun i ↦ X.d (w i)) :=
  exterior_apply X m _

/-- Naturality of the exterior-power description on all words. -/
theorem exterior_map_word {X Y : Cris S} (f : X ⟶ Y) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    exterior Y k (((D S).map f).f k (word X m w)) =
      f.hom m • exteriorPower.ιMulti Y.B k (fun i ↦ Y.d (f.hom (w i))) := by
  rw [map_word, exterior_word]
  rfl

/-- The rings of the thickenings as modules over the fixed base. -/
@[expose] def rings (S : CrisBase A) : Cris S ⥤ ModuleCat.{u} A where
  obj X := ModuleCat.of A X.B
  map f := ModuleCat.ofHom f.hom.toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The zeroth exterior power identifies degree zero with the underlying ring. -/
def zeroEquiv (X : Cris S) : ((D S).obj X).X 0 ≃ₗ[A] X.B :=
  let t := exteriorPower.zeroEquiv X.B X.Omega
  (exterior X 0).trans
    { toAddEquiv := t.toAddEquiv
      map_smul' := fun a x ↦ (t.map_smul (algebraMap A X.B a) x).trans
        (Algebra.smul_def a _).symm }

/-- Evaluating the empty word returns its coefficient. -/
theorem zeroEquiv_apply (X : Cris S) (m : X.B) (w : Fin 0 → X.B) :
    zeroEquiv X (word X m w) = m := by
  let t := exteriorPower.zeroEquiv X.B X.Omega
  exact (congrArg t (exterior_word X m w)).trans
    ((t.map_smul m _).trans ((congrArg (m • ·) (exteriorPower.zeroEquiv_ιMulti _)).trans
      (mul_one m)))

/-- The linear degree-zero identification is natural in the thickening. -/
@[expose] def degreeZero (S : CrisBase A) [Algebra.FiniteType A S.R] :
    D S ⋙ HomologicalComplex.eval _ _ 0 ≅ rings S :=
  NatIso.ofComponents (fun X ↦ (zeroEquiv X).toModuleIso) (by
    intro X Y f
    apply word_ext X 0
    intro m w
    change zeroEquiv Y (((D S).map f).f 0 (word X m w)) = f.hom (zeroEquiv X (word X m w))
    rw [map_word, zeroEquiv_apply, zeroEquiv_apply])

/-- Paper: GB (3.1.1), p. 10. Project the linear complex onto the
underlying ring placed in degree zero. -/
def evaluation (S : CrisBase A) [Algebra.FiniteType A S.R] :
    D S ⟶ rings S ⋙ CochainComplex.single₀ _ where
  app X := (CochainComplex.toSingle₀Equiv _ _).symm ((degreeZero S).hom.app X)
  naturality X Y f := by
    apply (CochainComplex.toSingle₀Equiv _ _).injective
    simp only [CochainComplex.toSingle₀Equiv_apply, HomologicalComplex.comp_f, Functor.comp_map,
      CochainComplex.toSingle₀Equiv_symm_apply_f_zero, CochainComplex.single₀_map_f_zero]
    exact (degreeZero S).hom.naturality f

/-- Evaluation is the chain map specified by the degree-zero isomorphism. -/
theorem evaluation_apply (X : Cris S) :
    (evaluation S).app X =
      (CochainComplex.toSingle₀Equiv _ _).symm ((degreeZero S).hom.app X) := by rfl

/-- The component in degree zero is the natural identification with the ring. -/
theorem evaluation_f_zero (X : Cris S) :
    ((evaluation S).app X).f 0 = (degreeZero S).hom.app X :=
  CochainComplex.toSingle₀Equiv_symm_apply_f_zero _

/-- All positive-degree components vanish. -/
theorem evaluation_f_succ (X : Cris S) (k : ℕ) :
    ((evaluation S).app X).f (k+1) = 0 :=
  CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _

/-- The evaluation of a degree-zero word is its coefficient. -/
theorem evaluation_word (X : Cris S) (m : X.B) (w : Fin 0 → X.B) :
    ((evaluation S).app X).f 0 (word X m w) = m := by
  rw [evaluation_f_zero]
  exact zeroEquiv_apply X m w

end Terms

end Masullo.PartII.Chapter3.EtaleMixed.VerticalForms
