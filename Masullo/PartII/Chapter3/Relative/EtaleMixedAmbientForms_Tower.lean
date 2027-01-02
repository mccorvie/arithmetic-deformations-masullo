module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Differentials
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothRetract

/-!
# Stabilization of the ambient presentation

For an extended PD ideal, the parameters themselves define a cone in the
crystalline category. GB Remark 2.2.2 identifies its legs beyond the
factorial bound as isomorphisms. We keep the formulas even below the bound.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientForms

open CategoryTheory Limits Opposite Crystalline DividedPowers VerticalForms

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (X : Cris S) [Algebra.Smooth A X.B]

/-- Use the smooth thickening itself as the algebra presenting the closed chart. -/
@[expose] def presentation : CrystalPresentation S where
  P := X.B
  π := X.augmentation
  surjective := X.surjective

section

private theorem basePD (Y : Cris S) (h : A.ideal.map (algebraMap A Y.B) ≤ Y.B.ideal) :
    A.dividedPowers.IsDPMorphism Y.B.dividedPowers (algebraMap A Y.B) := by
  obtain ⟨δ, ha, hb⟩ := Y.compatible
  exact ⟨h, fun y hy ↦ (hb.dpow_comp _ (h (Ideal.mem_map_of_mem _ hy))).symm.trans
    (ha.dpow_comp y hy)⟩

private theorem liftPD (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) (Y : Cris S)
    (f : X.B →ₐ[A] Y.B) (hf : Y.augmentation.comp f = X.augmentation) :
    X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f.toRingHom := by
  have hi : X.B.ideal.map f.toRingHom ≤ Y.B.ideal := by
    rw [← Y.ker_eq, Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    change X.B.ideal ≤ RingHom.ker (Y.augmentation.comp f).toRingHom
    rw [hf, X.ker_eq]
  have hy : A.ideal.map (algebraMap A Y.B) ≤ Y.B.ideal := by
    rwa [h, Ideal.map_map, AlgHom.toRingHom_eq_coe, f.comp_algebraMap] at hi
  refine IsDPMorphism.on_span _ _ (S := (algebraMap A X.B) '' A.ideal) h ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact hi (Ideal.mem_map_of_mem _ (h.ge (Ideal.mem_map_of_mem _ ha)))
  · rintro k _ ⟨a, ha, rfl⟩
    rw [(basePD X h.ge).dpow_comp _ ha, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      f.commutes, f.commutes, (basePD Y hy).dpow_comp _ ha]

end

/-- The canonical reduction of the ambient object at every precision. -/
def project (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) (r : ℕ) :
    X ⟶ (presentation X).fiber r where
  hom := (presentation X).parameters r
  pd := liftPD X h _ _ ((presentation X).augmentation_parameters r)
  over := (presentation X).augmentation_parameters r

theorem project_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) (r : ℕ) (x : X.B) :
    (project X h r).hom x = (presentation X).parameterMap r x := by rfl

/-- Paper: Complete II.3.5.2.2, p. 189. The finite thickening at order
`r+1` is already the original thickening when the factorial ideal vanishes. -/
def stable (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) {r : ℕ} (hr : Slot.Bound X r) :
    X ≅ (presentation X).fiber r :=
  let T := presentation X
  let l := T.fiber_lifts r X hr (AlgHom.id A X.B) rfl
  { hom := project X h r
    inv := l.choose
    hom_inv_id := Cris.Hom.ext (AlgHom.ext l.choose_spec.1)
    inv_hom_id := T.fiber_ext (T.fiber_bound r) _ _ fun t ↦
      congrArg (T.parameterMap r) (l.choose_spec.1 t) }

theorem stable_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) (x : X.B) :
    (stable X h hr).hom.hom x = (presentation X).parameterMap r x := by rfl

theorem stable_inv_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) (x : X.B) :
    (stable X h hr).inv.hom ((presentation X).parameterMap r x) = x :=
  ((presentation X).fiber_lifts r X hr (AlgHom.id A X.B) rfl).choose_spec.1 x

/-- The ordinary limit of the vertical complexes of the smooth presentation. -/
@[expose] def L (T : CrystalPresentation S) := limit (T.factorialTower ⋙ D S)

section

private def formsCone (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) :
    Cone ((presentation X).factorialTower ⋙ D S) where
  pt := (D S).obj X
  π := {
    app := fun i ↦ (D S).map (project X h i.unop)
    naturality := by
      intro i j f
      erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← Functor.map_comp]
      exact congrArg (D S).map (Cris.Hom.ext (AlgHom.ext
        (fun x ↦ ((presentation X).factorialTower_map f x).symm))) }

private theorem coneIsIso (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) :
    IsIso ((formsCone X h).π.app (op r)) :=
  (D S).mapIso (stable X h hr) |>.isIso_hom

private def formsIsLimit (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) : IsLimit (formsCone X h) := by
  let c := formsCone X h
  haveI : IsIso (c.π.app (op r)) := coneIsIso X h hr
  refine { lift := fun s ↦ s.π.app (op r) ≫ inv (c.π.app (op r))
           fac := ?_
           uniq := ?_ }
  · intro s j
    let m := max r j.unop
    let a : op m ⟶ op r := (homOfLE (le_max_left _ _)).op
    let b : op m ⟶ j := (homOfLE (le_max_right _ _)).op
    have : IsIso (c.π.app (op m)) := coneIsIso X h (hr.mono (le_max_left _ _))
    have e : s.π.app (op r) ≫ inv (c.π.app (op r)) =
        s.π.app (op m) ≫ inv (c.π.app (op m)) := by
      apply (cancel_mono (c.π.app (op r))).mp
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
        ← c.w a, IsIso.inv_hom_id_assoc, s.w]
    change _ ≫ c.π.app j = _
    rw [e, Category.assoc, ← c.w b, IsIso.inv_hom_id_assoc, s.w]
  · intro s m hm
    exact (IsIso.eq_comp_inv (c.π.app (op r))).mpr (hm (op r))

end

/-- Paper: Complete II.3.5.2.2, p. 189, with GB (6.2.1), p. 32.
The ordinary limit is the relative de Rham complex of the ambient algebra. -/
def comparison (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) :
    L (presentation X) ≅ KaehlerDifferential.deRhamComplex A X.B :=
  (limit.isoLimitCone ⟨formsCone X h, formsIsLimit X h hr⟩) ≪≫ ordinary X h

/-- An ambient word as a compatible family, without choosing a bound. -/
def limitWord (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {k : ℕ} (m : X.B) (w : Fin k → X.B) : (L (presentation X)).X k :=
  (limit.lift _ (formsCone X h)).f k (word X m w)

/-- Each form on the lift reduces to the word in the finite parameters. -/
theorem limitWord_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    (i : ℕᵒᵖ) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    (limit.π ((presentation X).factorialTower ⋙ D S) i).f k (limitWord X h m w) =
    word ((presentation X).fiber i.unop) ((presentation X).parameterMap i.unop m)
      ((presentation X).parameterMap i.unop ∘ w) :=
  (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f k)
    (limit.lift_π (formsCone X h) i)) (word X m w)).trans
      (map_word (project X h i.unop) m w)

/-- The differential in the limit puts the coefficient at the head of the list. -/
theorem d_limitWord (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    (L (presentation X)).d k (k+1) (limitWord X h m w) =
      limitWord X h 1 (Fin.cons m w) :=
  by
    let f : (D S).obj X ⟶ L (presentation X) := limit.lift _ (formsCone X h)
    change (L (presentation X)).d k (k+1) (f.f k (word X m w)) =
      f.f (k+1) (word X 1 (Fin.cons m w))
    rw [← d_word]
    exact ConcreteCategory.congr_hom (f.comm k (k+1)) (word X m w)

/-- The inverse comparison takes an ordinary decomposable form to its family. -/
theorem comparison_inv_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    (comparison X h hr).inv.f k
      (m • exteriorPower.ιMulti X.B k (fun j ↦ KaehlerDifferential.D A X.B (w j))) =
      limitWord X h m w := by
  rw [← ordinary_apply X h]
  have he : (ordinary X h).hom ≫ (comparison X h hr).inv = limit.lift _ (formsCone X h) := by
    erw [comparison, Iso.trans_inv, Iso.hom_inv_id_assoc]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f k) he) (word X m w)

/-- The limit comparison on all words, including the empty one. -/
theorem comparison_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    (comparison X h hr).hom.f k (limitWord X h m w) =
      m • exteriorPower.ιMulti X.B k (fun j ↦ KaehlerDifferential.D A X.B (w j)) := by
  rw [← comparison_inv_apply X h hr]
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f k) (comparison X h hr).inv_hom_id) _

/-- In degree zero the comparison is evaluation in the ambient ring. -/
def zero (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) {r : ℕ} (hr : Slot.Bound X r) :
    (L (presentation X)).X 0 ≅ ModuleCat.of A X.B :=
  ((HomologicalComplex.eval _ _ 0).mapIso
    (limit.isoLimitCone ⟨formsCone X h, formsIsLimit X h hr⟩)) ≪≫ (zeroEquiv X).toModuleIso

theorem zero_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {r : ℕ} (hr : Slot.Bound X r) (m : X.B) (w : Fin 0 → X.B) :
    (zero X h hr).hom (limitWord X h m w) = m := by
  let e := limit.isoLimitCone ⟨formsCone X h, formsIsLimit X h hr⟩
  exact (congrArg (zeroEquiv X) (ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.f 0) e.inv_hom_id) (word X m w))).trans (zeroEquiv_apply X m w)

section Parameters

variable (P : CrystalPresentation S)

private theorem existsParameterWord {k : ℕ} (m : P.P) (w : Fin k → P.P) :
    ∃! x : (L P).X k, ∀ i : ℕᵒᵖ, (limit.π (P.factorialTower ⋙ D S) i).f k x =
      word (P.fiber i.unop) (P.parameterMap i.unop m) (P.parameterMap i.unop ∘ w) := by
  let F := P.factorialTower ⋙ D S
  let E := HomologicalComplex.eval (ModuleCat.{u} A) (.up ℕ) k ⋙ forget (ModuleCat.{u} A)
  let e := Types.isLimitEquivSections (isLimitOfPreserves E (limit.isLimit F))
  let z : (F ⋙ E).sections := ⟨fun i ↦
    word (P.fiber i.unop) (P.parameterMap i.unop m) (P.parameterMap i.unop ∘ w), by
      intro i j f
      refine (map_word (P.factorialTower.map f) _ _).trans ?_
      exact congrArg₂ (word (P.fiber j.unop)) (P.factorialTower_map f m)
        (funext fun l ↦ P.factorialTower_map f (w l))⟩
  refine ⟨e.symm z, fun i ↦ ?_, fun y hy ↦ e.injective ?_⟩
  · exact congrFun (congrArg Subtype.val (e.apply_symm_apply z)) i
  · rw [e.apply_symm_apply]
    exact Subtype.ext (funext hy)

/-- A word in any presenting algebra defines a completed form, by substituting
its entries at each finite stage. No bound on the presentation is needed. -/
def parameterWord {k : ℕ} (m : P.P) (w : Fin k → P.P) : (L P).X k :=
  (existsParameterWord P m w).choose

theorem parameterWord_apply (i : ℕᵒᵖ) {k : ℕ} (m : P.P) (w : Fin k → P.P) :
    (limit.π (P.factorialTower ⋙ D S) i).f k (parameterWord P m w) =
      word (P.fiber i.unop) (P.parameterMap i.unop m) (P.parameterMap i.unop ∘ w) :=
  (existsParameterWord P m w).choose_spec.1 i

/-- The actual map of limits induced by a presentation map into the ambient
algebra sends parameter words to their evaluated compatible families. -/
theorem map_parameterWord (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    (f : P.P →ₐ[A] (presentation X).P) (hf : (presentation X).π.comp f = P.π)
    {k : ℕ} (m : P.P) (w : Fin k → P.P) :
    (lim.map (Functor.whiskerRight (CrystalPresentation.factorialTowerMap f hf) (D S))).f k
      (parameterWord P m w) = limitWord X h (f m) (f ∘ w) := by
  let q := CrystalPresentation.factorialTowerMap f hf
  refine (existsParameterWord (presentation X) (f m) (f ∘ w)).unique
    (fun i ↦ ?_) (fun i ↦ limitWord_apply X h i _ _)
  have e := limMap_π (Functor.whiskerRight q (D S)) i
  refine (ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f k) e) (parameterWord P m w)).trans ?_
  change ((D S).map (q.app i)).f k
    ((limit.π (P.factorialTower ⋙ D S) i).f k (parameterWord P m w)) = _
  rw [parameterWord_apply]
  refine (map_word (q.app i) _ _).trans ?_
  exact congrArg₂ (word ((presentation X).fiber i.unop))
    (CrystalPresentation.factorialTowerMap_apply f hf i m)
    (funext fun j ↦ CrystalPresentation.factorialTowerMap_apply f hf i (w j))

end Parameters

end Masullo.PartII.Chapter3.EtaleMixed.AmbientForms
