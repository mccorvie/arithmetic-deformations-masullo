module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Modules

/-! # The cup product by composition of linear maps

Complete, Theorem II.2.3.2.1, pp. 166–167. Let `F` be a presheaf of algebras and `M` an injective
resolution of the unit by presheaves of `F`-modules. A cocycle `ξ` of degree `i` in the global
sections of `M` is the value at `1` of a family of `F`-linear maps `ψₚ : Mᵖ → Mⁱ⁺ᵖ` which commute with
the differentials up to the sign `(-1)ⁱ`. The cup product of `ξ` with a cocycle `η` of degree `j` is
the class of `ψⱼ(η)`. This is the composition product on `Ext_F(F, F)`. It does not depend on the
cocycles nor on the maps `ψ`, and it is preserved by maps of resolutions.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts scalarsDown_additive

variable {B : Type u} [CommRing B] {C : Type (u + 1)} [Category.{u} C]
variable {F : Cᵒᵖ ⥤ CommAlgCat.{u} B}

section Global

variable {N N' : PresheafOfModules.{u + 1} (functionRings F)}

variable (N) in
/-- The module of global sections of a presheaf of modules. -/
@[expose] def globalSections : ModuleCat.{u + 1} B := limit ((scalarsDown F).obj N)

/-- The value of a global section on an object. -/
@[expose] def component (x : globalSections N) (W : Cᵒᵖ) : N.obj W :=
  (limit.π ((scalarsDown F).obj N) W).hom x

theorem component_ext {x y : globalSections N} (h : ∀ W, component x W = component y W) : x = y :=
  lim_ext h

theorem component_add (x y : globalSections N) (W : Cᵒᵖ) :
    component (x + y) W = component x W + component y W :=
  map_add (limit.π ((scalarsDown F).obj N) W).hom x y

theorem component_sub (x y : globalSections N) (W : Cᵒᵖ) :
    component (x - y) W = component x W - component y W :=
  map_sub (limit.π ((scalarsDown F).obj N) W).hom x y

theorem component_zero (W : Cᵒᵖ) : component (0 : globalSections N) W = 0 :=
  map_zero (limit.π ((scalarsDown F).obj N) W).hom

theorem component_zsmul (m : ℤ) (x : globalSections N) (W : Cᵒᵖ) :
    component (m • x) W = m • component x W :=
  map_zsmul (limit.π ((scalarsDown F).obj N) W).hom m x

theorem component_map (x : globalSections N) {W W' : Cᵒᵖ} (f : W ⟶ W') :
    N.map f (component x W) = component x W' :=
  ConcreteCategory.congr_hom (limit.w ((scalarsDown F).obj N) f) x

/-- The action of a map of presheaves of modules on global sections. -/
@[expose] def globalMap (χ : N ⟶ N') : globalSections N ⟶ globalSections N' :=
  limMap ((scalarsDown F).map χ)

theorem component_globalMap (χ : N ⟶ N') (x : globalSections N) (W : Cᵒᵖ) :
    component ((globalMap χ).hom x) W = (χ.app W).hom (component x W) :=
  ConcreteCategory.congr_hom (limMap_π ((scalarsDown F).map χ) W) x

/-- A compatible family of sections is a global section. -/
theorem exists_global (s : ∀ W, N.obj W) (hs : ∀ {W W' : Cᵒᵖ} (f : W ⟶ W'), N.map f (s W) = s W') :
    ∃ x : globalSections N, ∀ W, component x W = s W := by
  let s' (W : Cᵒᵖ) : ((scalarsDown F).obj N).obj W := s W
  let l (W : Cᵒᵖ) : ModuleCat.of B (ULift.{u + 1} B) ⟶ ((scalarsDown F).obj N).obj W :=
    ModuleCat.ofHom (X := ULift.{u + 1} B) (Y := ((scalarsDown F).obj N).obj W)
      { toFun := fun b => b.down • s' W
        map_add' := fun _ _ => add_smul _ _ _
        map_smul' := fun _ _ => mul_smul _ _ _ }
  let c : Cone ((scalarsDown F).obj N) :=
    { pt := ModuleCat.of B (ULift.{u + 1} B)
      π :=
        { app := l
          naturality := fun W W' f => ModuleCat.hom_ext (LinearMap.ext fun b =>
            ((map_smul (((scalarsDown F).obj N).map f).hom b.down (s' W)).trans
              (congrArg (fun t : ((scalarsDown F).obj N).obj W' => b.down • t) (hs f))).symm) } }
  refine ⟨(limit.lift _ c).hom (ULift.up 1), fun W => ?_⟩
  refine (ConcreteCategory.congr_hom (limit.lift_π c W) (ULift.up 1)).trans ?_
  exact one_smul B (s' W)

end Global

section Unit

variable {N : PresheafOfModules.{u + 1} (functionRings F)}

/-- The unit section. -/
@[expose] def unitSection (W : Cᵒᵖ) : (unitModule F).obj W := ULift.up (1 : F.obj W)

private theorem unit_generates (W : Cᵒᵖ) (r : (unitModule F).obj W) :
    r = (show (functionRings F).obj W from ULift.down r) • unitSection W :=
  congrArg ULift.up (mul_one (ULift.down r)).symm

/-- Maps from the unit module are determined by the value at `1`. -/
theorem unit_hom_ext {f f' : unitModule F ⟶ N}
    (h : ∀ W, (f.app W).hom (unitSection W) = (f'.app W).hom (unitSection W)) : f = f' := by
  refine PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  rw [unit_generates W r, map_smul, map_smul, h]

/-- A global section gives a map from the unit module. -/
theorem exists_unit_hom (x : globalSections N) :
    ∃ f : unitModule F ⟶ N, ∀ W, (f.app W).hom (unitSection W) = component x W := by
  let f : unitModule F ⟶ N :=
    { app := fun W =>
        letI := unitAction F W
        ModuleCat.ofHom (X := ULift.{u + 1} (F.obj W))
          { toFun := fun r => (show (functionRings F).obj W from r.down) • component x W
            map_add' := fun _ _ => add_smul _ _ _
            map_smul' := fun _ _ => mul_smul _ _ _ }
      naturality := fun {W W'} q => ModuleCat.hom_ext (LinearMap.ext fun r =>
        ((N.map_smul q (show (functionRings F).obj W from r.down) (component x W)).trans
          (congrArg (fun t : N.obj W' => (functionRings F).map q
            (show (functionRings F).obj W from r.down) • t) (component_map x q))).symm) }
  exact ⟨f, fun W => (N.obj W).isModule.toDistribMulAction.toMulAction.one_smul _⟩

theorem unitSection_map {W W' : Cᵒᵖ} (f : W ⟶ W') :
    (unitModule F).map f (unitSection W) = unitSection W' :=
  congrArg ULift.up (map_one (F.map f).hom)

end Unit

variable (F) in
/-- An injective resolution of the unit by presheaves of modules. -/
structure ModuleResolution where
  complex : CochainComplex (PresheafOfModules.{u + 1} (functionRings F)) ℕ
  unit : unitModule F ⟶ complex.X 0
  injective : ∀ n, Injective (complex.X n)
  unit_d : unit ≫ complex.d 0 1 = 0
  resolves : Resolves unit (fun n => complex.d n (n + 1))

/-- A homotopy for a map which is a boundary on the resolved object. -/
theorem Resolves.exists_homotopy_sub {A : Type*} [Category* A] [Abelian A] {X : A} {K : ℕ → A}
    {a : X ⟶ K 0} {d : ∀ n, K n ⟶ K (n + 1)} {N : ℕ → A} {e : ∀ n, N n ⟶ N (n + 1)}
    (h : Resolves a d) (hN : ∀ n, Injective (N n)) (he : ∀ n, e n ≫ e (n + 1) = 0)
    (φ : ∀ n, K n ⟶ N n) (hφ : ∀ n, φ n ≫ e n = d n ≫ φ (n + 1)) {P : A} (δ : P ⟶ N 0)
    (hδ : δ ≫ e 0 = 0) (θ : K 0 ⟶ P) (h₀ : a ≫ φ 0 = a ≫ θ ≫ δ) :
    ∃ k : ∀ n, K (n + 1) ⟶ N n, φ 0 = θ ≫ δ + d 0 ≫ k 0 ∧
      ∀ n, φ (n + 1) = k n ≫ e n + d (n + 1) ≫ k (n + 1) := by
  let φ' : ∀ n, K n ⟶ N n := fun n => match n with
    | 0 => φ 0 - θ ≫ δ
    | n + 1 => φ (n + 1)
  obtain ⟨k, hk, hk'⟩ := h.exists_homotopy hN he φ'
    (by change a ≫ (φ 0 - θ ≫ δ) = 0; rw [Preadditive.comp_sub, h₀, sub_self]) (by
      rintro (_ | n)
      · change (φ 0 - θ ≫ δ) ≫ e 0 = d 0 ≫ φ 1
        rw [Preadditive.sub_comp, Category.assoc, hδ, comp_zero, sub_zero, hφ]
      · exact hφ (n + 1))
  exact ⟨k, by rw [← hk]; exact (add_sub_cancel _ _).symm, hk'⟩

namespace ModuleResolution

variable (M : ModuleResolution F)

/-- The global sections of the resolution. -/
@[expose] def sections : CochainComplex (ModuleCat.{u + 1} B) ℕ :=
  ((scalarsDown F ⋙ lim).mapHomologicalComplex (.up ℕ)).obj M.complex

theorem component_d {n m : ℕ} (x : globalSections (M.complex.X n)) (W : Cᵒᵖ) :
    component (N := M.complex.X m) ((M.sections.d n m).hom x) W =
      ((M.complex.d n m).app W).hom (component x W) :=
  component_globalMap (M.complex.d n m) x W

/-- The differential of degree `n` on the part of the resolution which starts in degree `i`. -/
@[expose] def signedDifferential (i n : ℕ) : M.complex.X (i + n) ⟶ M.complex.X (i + (n + 1)) :=
  (-1 : ℤ) ^ i • M.complex.d (i + n) (i + n + 1)

theorem signedDifferential_d (i n : ℕ) :
    M.signedDifferential i n ≫ M.signedDifferential i (n + 1) = 0 := by
  have h : M.complex.d (i + n) (i + n + 1) ≫ M.complex.d (i + (n + 1)) (i + (n + 1) + 1) = 0 :=
    M.complex.d_comp_d _ _ _
  rw [signedDifferential, signedDifferential, Preadditive.zsmul_comp, Preadditive.comp_zsmul, h,
    smul_zero, smul_zero]

theorem signedDifferential_apply (i n : ℕ) (W : Cᵒᵖ) (x : (M.complex.X (i + n)).obj W) :
    ((M.signedDifferential i n).app W).hom x =
      (-1 : ℤ) ^ i • ((M.complex.d (i + n) (i + n + 1)).app W).hom x :=
  zsmul_app_apply _ _ W x

/-- Linear maps out of a resolution of the unit, which shift the degree by `i` and whose value at
`1` is a coboundary, carry global cocycles to coboundaries. -/
theorem isCoboundary_of_linear {K : ℕ → PresheafOfModules.{u + 1} (functionRings F)}
    {a : unitModule F ⟶ K 0} {d : ∀ n, K n ⟶ K (n + 1)} (hK : Resolves a d) {i : ℕ}
    (Ψ : ∀ p, K p ⟶ M.complex.X (i + p))
    (hΨ : ∀ p, Ψ p ≫ M.signedDifferential i p = d p ≫ Ψ (p + 1))
    (x : globalSections (M.complex.X i)) (hx : IsCoboundary M.sections (n := i) x)
    (h₀ : ∀ W, ((Ψ 0).app W).hom ((a.app W).hom (unitSection W)) = component x W)
    {j : ℕ} (b : ∀ W, (K j).obj W)
    (hb : ∀ {W W' : Cᵒᵖ} (f : W ⟶ W'), (K j).map f (b W) = b W')
    (hdb : ∀ W, ((d j).app W).hom (b W) = 0) (z : globalSections (M.complex.X (i + j)))
    (hz : ∀ W, component z W = ((Ψ j).app W).hom (b W)) :
    IsCoboundary M.sections (n := i + j) z := by
  have image {j' : ℕ} {N : PresheafOfModules.{u + 1} (functionRings F)} (χ : K j' ⟶ N)
      (b : ∀ W, (K j').obj W)
      (hb : ∀ {W W' : Cᵒᵖ} (f : W ⟶ W'), (K j').map f (b W) = b W') :
      ∃ y : globalSections N, ∀ W, component y W = (χ.app W).hom (b W) :=
    exists_global _ fun f => (PresheafOfModules.naturality_apply χ f _).symm.trans
      (congrArg (χ.app _).hom (hb f))
  obtain ⟨P, δ, θ, hδ, hθ, hcob⟩ : ∃ (P : PresheafOfModules.{u + 1} (functionRings F))
      (δ : P ⟶ M.complex.X (i + 0)) (θ : K 0 ⟶ P), δ ≫ M.signedDifferential i 0 = 0 ∧
        a ≫ Ψ 0 = a ≫ θ ≫ δ ∧
          ∀ y : globalSections P, IsCoboundary M.sections (n := i + 0) ((globalMap δ).hom y) := by
    cases i with
    | zero =>
      have hx' : x = 0 := isCoboundary_zero_iff.1 hx
      refine ⟨M.complex.X 0, 0, 0, zero_comp, unit_hom_ext fun W => ?_, fun y => ?_⟩
      · refine (h₀ W).trans ?_
        rw [hx', component_zero]
        rfl
      · have : (globalMap (0 : M.complex.X 0 ⟶ M.complex.X 0)).hom y = 0 :=
          component_ext fun W => (component_globalMap _ y W).trans (component_zero W).symm
        exact isCoboundary_zero_iff.2 this
    | succ m =>
      obtain ⟨κ, hκ⟩ := isCoboundary_succ_iff.1 hx
      obtain ⟨f, hf⟩ := exists_unit_hom (N := M.complex.X m) κ
      obtain ⟨θ, hθ⟩ := hK.aug (M.injective m) f
      refine ⟨M.complex.X m, M.complex.d m (m + 1), θ, ?_, unit_hom_ext fun W => ?_, fun y =>
        isCoboundary_succ (K := M.sections) y⟩
      · rw [signedDifferential, Preadditive.comp_zsmul]
        exact (congrArg ((-1 : ℤ) ^ (m + 1) • ·) (M.complex.d_comp_d m (m + 1) (m + 2))).trans
          (smul_zero _)
      · refine (h₀ W).trans ?_
        rw [← hκ]
        refine (M.component_d (m := m + 1) κ W).trans ?_
        refine congrArg ((M.complex.d m (m + 1)).app W).hom ?_
        exact (hf W).symm.trans
          (congrArg (fun t => (PresheafOfModules.Hom.app t W).hom (unitSection W)) hθ.symm)
  obtain ⟨k, hk₀, hk⟩ := hK.exists_homotopy_sub (fun p => M.injective (i + p))
    (M.signedDifferential_d i) Ψ hΨ δ hδ θ hθ
  cases j with
  | zero =>
    obtain ⟨y, hy⟩ := image θ b hb
    have e : z = (globalMap δ).hom y := component_ext fun W => by
      rw [hz, hk₀, component_globalMap, hy]
      have h₁ : ((k 0).app W).hom (((d 0).app W).hom (b W)) = 0 := by rw [hdb, map_zero]
      exact (congrArg (((θ ≫ δ).app W).hom (b W) + ·) h₁).trans (add_zero _)
    exact e ▸ hcob y
  | succ n =>
    obtain ⟨y, hy⟩ := image (k n) b hb
    have e : z = (-1 : ℤ) ^ i • (M.sections.d (i + n) (i + n + 1)).hom y :=
      component_ext fun W => by
        refine (hz W).trans ?_
        rw [hk]
        have h₁ : ((k (n + 1)).app W).hom (((d (n + 1)).app W).hom (b W)) = 0 := by
          rw [hdb, map_zero]
        refine (congrArg (((k n ≫ M.signedDifferential i n).app W).hom (b W) + ·) h₁).trans
          ((add_zero _).trans ?_)
        refine (M.signedDifferential_apply i n W _).trans ?_
        refine ((component_zsmul _ _ W).trans (congrArg ((-1 : ℤ) ^ i • ·) ?_)).symm
        exact (M.component_d (m := i + n + 1) y W).trans (congrArg _ (hy W))
    exact e ▸ (isCoboundary_succ (K := M.sections) y).zsmul _

end ModuleResolution

end Masullo.PartII.Chapter2.AffineCup
