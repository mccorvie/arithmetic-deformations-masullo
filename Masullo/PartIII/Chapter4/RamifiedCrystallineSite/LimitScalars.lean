module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Complete §III.4.2.3.4, pp. 318–319. Scalars on the inverse limit
of crystal values along a tower of thickenings. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

section LimitAction

variable {B : Type 1} [CommRing B]
    (R : ℕᵒᵖ ⥤ CommRingCat.{0}) (V : ℕᵒᵖ ⥤ ModuleCat.{1} B)
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} B) ℕ)
    (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V)

/-- The degree-zero projections composed with a diagram isomorphism
jointly identify the limit with all compatible families. -/
private theorem zero_limit_families (y : ∀ j, V.obj j)
    (hy : ∀ {i j} (f : i ⟶ j), V.map f (y i) = y j) :
    ∃! x : (limit T).X 0, ∀ j, e.hom.app j ((limit.π T j).f 0 x) = y j := by
  let E := HomologicalComplex.eval (ModuleCat.{1} B) (ComplexShape.up ℕ) 0
  let L := (IsLimit.postcomposeHomEquiv e _).symm (isLimitOfPreserves E (limit.isLimit T))
  let h := isLimitOfPreserves (forget (ModuleCat.{1} B)) L
  exact (Types.isLimit_iff _).mp ⟨h⟩ y (fun f ↦ hy f)

/-- The pointwise action on compatible families is a module structure
over the inverse limit of the rings. -/
private theorem zero_limit_module
    (m : ∀ j, Module (R.obj j) (V.obj j))
    (hm : ∀ {i j} (f : i ⟶ j) (a : R.obj i) (x : V.obj i),
      V.map f ((m i).smul a x) = (m j).smul (R.map f a) (V.map f x)) :
    let p (j) (x : (limit T).X 0) := e.hom.app j ((limit.π T j).f 0 x)
    ∃ action : Module ↥(limit R) ((limit T).X 0),
      letI := action
      ∀ j (a : ↥(limit R)) (x : (limit T).X 0),
        p j (a • x) = (m j).smul (limit.π R j a) (p j x) := by
  intro p
  let π (j) := (limit.π T j).f 0 ≫ e.hom.app j
  have hp {i j} (f : i ⟶ j) (x : (limit T).X 0) : V.map f (p i x) = p j x := by
    have hw : π i ≫ V.map f = π j := by
      dsimp only [π]
      rw [Category.assoc, ← e.hom.naturality, ← Category.assoc]
      exact congrArg (fun g ↦ g.f 0 ≫ e.hom.app j) (limit.w T f)
    exact ConcreteCategory.congr_hom hw x
  have ext {x y : (limit T).X 0} (h : ∀ j, π j x = π j y) : x = y :=
    (zero_limit_families V T e (fun j ↦ p j y) (fun f ↦ hp f y)).unique h (fun _ ↦ rfl)
  have ex (a : ↥(limit R)) (x : (limit T).X 0) :
      ∃! z : (limit T).X 0, ∀ j, π j z = (m j).smul (limit.π R j a) (π j x) := by
    apply zero_limit_families V T e
    intro i j f
    have ha : R.map f (limit.π R i a) = limit.π R j a := ConcreteCategory.congr_hom (limit.w R f) a
    have hx : V.map f (π i x) = π j x := hp f x
    rw [hm, ha, hx]
  let : SMul ↥(limit R) ((limit T).X 0) := ⟨fun a x ↦ (ex a x).exists.choose⟩
  have hs (j) (a : ↥(limit R)) (x : (limit T).X 0) :
      π j (a • x) = (m j).smul (limit.π R j a) (π j x) := (ex a x).exists.choose_spec j
  refine ⟨{ one_smul := ?_, mul_smul := ?_, smul_zero := ?_, smul_add := ?_,
            add_smul := ?_, zero_smul := ?_ }, hs⟩
  · intro a b x
    apply ext
    intro j
    let := m j
    rw [hs, hs, hs, map_mul]
    exact mul_smul _ _ _
  · intro x
    apply ext
    intro j
    let := m j
    rw [hs, map_one]
    exact one_smul _ _
  · intro a
    apply ext
    intro j
    let := m j
    rw [hs, map_zero]
    exact smul_zero _
  · intro a x y
    apply ext
    intro j
    let := m j
    rw [hs, map_add, map_add, hs, hs]
    exact smul_add _ _ _
  · intro a b x
    apply ext
    intro j
    let := m j
    rw [hs, map_add, map_add, hs, hs]
    exact add_smul _ _ _
  · intro x
    apply ext
    intro j
    let := m j
    rw [hs, map_zero, map_zero]
    exact zero_smul _ _

end LimitAction

section AmbientRing

private theorem limit_ring_map (P : Type) [CommRing P] (R : ℕᵒᵖ ⥤ CommRingCat.{0})
    (p : ∀ i, CommRingCat.of P ⟶ R.obj i)
    (hp : ∀ {i j} (f : i ⟶ j), p i ≫ R.map f = p j) :
    ∃ a : P →+* ↥(limit R), ∀ i x, limit.π R i (a x) = p i x := by
  let c : Cone R :=
    { pt := CommRingCat.of P
      π := { app := p
             naturality := fun i j f ↦ (Category.id_comp _).trans (hp f).symm } }
  exact ⟨(limit.lift R c).hom, fun i x ↦ ConcreteCategory.congr_hom (limit.lift_π c i) x⟩

private theorem ambient_sections_comm (P : Type) [CommRing P] [Algebra (𝓞 H) P]
    (Y : Over (specB H)) (hY : Y = Over.mk (Scheme.Spec.map
      (CommRingCat.ofHom (algebraMap (𝓞 H) P)).op)) {S : Over (specB H)}
    (q : S ⟶ Y) (b : 𝓞 H) :
    q.left.appTop (((Scheme.ΓSpecIso (CommRingCat.of P)).inv ≫
      (eqToHom (congrArg Over.left hY)).appTop) (algebraMap (𝓞 H) P b)) =
      overSpecBAlgMap (T := S) ⊤ b := by
  subst Y
  let a := CommRingCat.ofHom (algebraMap (𝓞 H) P)
  have h : a ≫ (Scheme.ΓSpecIso (CommRingCat.of P)).inv ≫ q.left.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv ≫ S.hom.appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Scheme.Hom.comp_appTop, show q.left ≫ Spec.map a = S.hom from Over.w q]
    rfl
  have hs : S.hom.appLE ⊤ ⊤ (by simp) = S.hom.appTop := Scheme.Hom.appLE_eq_app _ (U := ⊤)
  rw [eqToHom_refl, Scheme.Hom.id_appTop, overSpecBAlgMap, hs]
  exact ConcreteCategory.congr_hom h b

end AmbientRing

section CompatibleScalars

variable {B P : Type} [CommRing B] [CommRing P] [Algebra B P]
    (R : ℕᵒᵖ ⥤ CommRingCat.{0}) (V : ℕᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} B))
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} B)) ℕ)
    (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V)

private theorem zero_limit_scalars (ambient : P →+* ↥(limit R))
    (m : ∀ j, Module (R.obj j) (V.obj j))
    (hm : ∀ {i j} (f : i ⟶ j) (a : R.obj i) (x : V.obj i),
      V.map f ((m i).smul a x) = (m j).smul (R.map f a) (V.map f x))
    (hb : ∀ j (b : B) (x : V.obj j),
      (m j).smul (limit.π R j (ambient (algebraMap B P b))) x = (ULift.up.{1} b) • x) :
    let D := limit R
    let N := (ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := B)).symm.toRingHom).obj
      ((limit T).X 0)
    letI : Algebra B D := (ambient.comp (algebraMap B P)).toAlgebra
    letI : Module P D := Module.compHom D ambient
    let p (j) (x : N) := e.hom.app j ((limit.π T j).f 0 x)
    ∃ action : Module D N,
      letI := action
      letI : Module P N := Module.compHom N ambient
      IsScalarTower B P D ∧ IsScalarTower B P N ∧ IsScalarTower B D N ∧
      ∀ j (a : D) (x : N), p j (a • x) = (m j).smul (limit.π R j a) (p j x) := by
  intro D N p
  let : Algebra B D := (ambient.comp (algebraMap B P)).toAlgebra
  let : Module P D := Module.compHom D ambient
  obtain ⟨action, ha⟩ := zero_limit_module R V T e m hm
  let : Module D N := action
  let : Module P N := Module.compHom N ambient
  have he (b : B) (x : N) : ambient (algebraMap B P b) • x = b • x := by
    let y := b • x
    let L (j) := (limit.π T j).f 0 ≫ e.hom.app j
    have hl : ∀ j, L j (ambient (algebraMap B P b) • x) = L j y := by
      intro j
      exact (ha j _ x).trans ((hb j b _).trans (map_smul (L j).hom (ULift.up.{1} b)
        (show (limit T).X 0 from x)).symm)
    have hlim := (IsLimit.postcomposeHomEquiv e _).symm (isLimitOfPreserves
      (HomologicalComplex.eval (ModuleCat.{1} (ULift.{1} B)) (ComplexShape.up ℕ) 0)
      (limit.isLimit T))
    exact Concrete.isLimit_ext _ hlim _ _ hl
  refine ⟨action, ?_, ?_, ?_, ha⟩
  · apply IsScalarTower.of_algebraMap_smul
    exact fun _ _ ↦ rfl
  · apply IsScalarTower.of_algebraMap_smul
    exact he
  · apply IsScalarTower.of_algebraMap_smul
    exact he

end CompatibleScalars

section BaseScalars

private theorem crystal_base_smul {X : Over (specB H)} (ℳ : RamifiedCrisCrystal M X)
    (W : RamifiedCrisObj M X) (b : 𝓞 H) (x : ℳ.sheaf.obj.obj (op W)) :
    (ℳ.modStruct W).smul (overSpecBAlgMap (T := W.T) ⊤ b) x = ULift.up.{1} b • x := by
  let : Algebra (ULift.{1} (𝓞 H)) Γ(W.T.left, ⊤) :=
    ((overSpecBAlgMap (T := W.T) ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := ℳ.modStruct W
  have := ℳ.scalarTower W
  exact IsScalarTower.algebraMap_smul Γ(W.T.left, ⊤) (ULift.up.{1} b) x

end BaseScalars

/-- Paper: Complete III.4.2.3.4, pp. 318–319. For any tower of thickenings
with a compatible map to an affine ambient scheme, the limit of the section
rings receives the ambient ring. It acts on the limit of the crystal values
in degree zero, compatibly with the projections and the base scalars. -/
theorem RamifiedCrisCrystal.exists_limit_scalars {X Y : Over (specB H)}
    (P : Type) [CommRing P] [Algebra (𝓞 H) P]
    (hY : Y = Over.mk (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) P)).op))
    (V : ℕᵒᵖ ⥤ (RamifiedCrisObj M X)ᵒᵖ)
    (q : ∀ i, (V.obj i).unop.T ⟶ Y)
    (hq : ∀ {i k} (g : i ⟶ k), (V.map g).unop.t ≫ q i = q k)
    (ℳ : RamifiedCrisCrystal M X)
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℕ) :
    let thickening : RamifiedCrisObj M X ⥤ Scheme :=
      { obj := fun A ↦ A.T.left
        map := fun g ↦ g.t.left
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let rings := V ⋙ thickening.op ⋙ Scheme.Γ
    let D := lim.obj rings
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    let N := res.obj ((lim.obj T).X 0)
    let σ := (Scheme.ΓSpecIso (CommRingCat.of P)).inv ≫
      (eqToHom (congrArg Over.left hY)).appTop
    ∃ ambient : P →+* D,
      (∀ i b, limit.π rings i (ambient b) = (q i).left.appTop (σ b)) ∧
      ∀ e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj,
        letI : Algebra (𝓞 H) D := (ambient.comp (algebraMap (𝓞 H) P)).toAlgebra
        letI : Module P D := Module.compHom D ambient
        let project i (x : N) := e.hom.app i ((limit.π T i).f 0 x)
        ∃ action : Module D N,
          letI := action
          letI : Module P N := Module.compHom N ambient
          IsScalarTower (𝓞 H) P D ∧ IsScalarTower (𝓞 H) P N ∧ IsScalarTower (𝓞 H) D N ∧
          ∀ i (b : D) (x : N), project i (b • x) =
            (ℳ.modStruct (V.obj i).unop).smul (limit.π rings i b) (project i x) := by
  intro thickening rings D res N σ
  let p (i : ℕᵒᵖ) : CommRingCat.of P ⟶ rings.obj i := σ ≫ (q i).left.appTop
  have hp {i k} (g : i ⟶ k) : p i ≫ rings.map g = p k := by
    have hw : (V.map g).unop.t.left ≫ (q i).left = (q k).left :=
      congrArg (fun f ↦ f.left) (hq g)
    change (σ ≫ (q i).left.appTop) ≫ (V.map g).unop.t.left.appTop = _
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hw]
    rfl
  obtain ⟨ambient, ha⟩ := limit_ring_map P rings p hp
  refine ⟨ambient, ha, ?_⟩
  intro e
  let m (i : ℕᵒᵖ) := ℳ.modStruct (V.obj i).unop
  have hb (i : ℕᵒᵖ) (b : 𝓞 H) (x : ℳ.sheaf.obj.obj (V.obj i)) :
      (m i).smul (limit.π rings i (ambient (algebraMap (𝓞 H) P b))) x = ULift.up.{1} b • x := by
    have h := (ha i (algebraMap (𝓞 H) P b)).trans (ambient_sections_comm P Y hY (q i) b)
    exact (congrArg (fun a ↦ (m i).smul a x) h).trans (crystal_base_smul M ℳ _ b x)
  exact zero_limit_scalars rings (V ⋙ ℳ.sheaf.obj) T e ambient m
    (fun g ↦ ℳ.map_smul (V.map g).unop) hb

end Masullo.ADIII
