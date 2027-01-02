module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Comparison

/-! # Modules over a diagram of algebras

Complete, Theorem II.2.3.2.1, pp. 166–167. The local chains of a presheaf of algebras `F` form a
resolution of `F` by presheaves of `F`-modules. Injective presheaves of `F`-modules are retracts of
cofree ones. Hence they are acyclic for the limit, and their sections extend along monomorphisms.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open FactorialNerve FactorialNerve.Chains
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts enoughInjectives_diagrams

variable {B : Type u} [CommRing B] {C : Type (u + 1)} [Category.{u} C]
variable (F : Cᵒᵖ ⥤ CommAlgCat.{u} B)

section Rings

/-- The presheaf of rings underlying a presheaf of algebras. -/
@[expose] def functionRings : Cᵒᵖ ⥤ RingCat.{u} where
  obj W := RingCat.of (F.obj W)
  map f := RingCat.ofHom (F.map f).hom.toRingHom
  map_id W := RingCat.hom_ext (RingHom.ext fun x =>
    congrArg (fun t => CommAlgCat.Hom.hom t x) (F.map_id W))
  map_comp f g := RingCat.hom_ext (RingHom.ext fun x =>
    congrArg (fun t => CommAlgCat.Hom.hom t x) (F.map_comp f g))

/-- The structure map from the constants. -/
@[expose] def constantScalars (W : Cᵒᵖ) : B →+* (functionRings F).obj W :=
  algebraMap B (F.obj W)

theorem constantScalars_map {W W' : Cᵒᵖ} (f : W ⟶ W') (b : B) :
    (functionRings F).map f (constantScalars F W b) = constantScalars F W' b :=
  (F.map f).hom.commutes b

/-- Presheaves of modules over `F` as diagrams of `B`-modules. -/
@[expose] def scalarsDown :
    PresheafOfModules.{u + 1} (functionRings F) ⥤ (Cᵒᵖ ⥤ ModuleCat.{u + 1} B) where
  obj M :=
    { obj := fun W => (ModuleCat.restrictScalars (constantScalars F W)).obj (M.obj W)
      map := fun {W W'} f => ModuleCat.ofHom
        (X := (ModuleCat.restrictScalars (constantScalars F W)).obj (M.obj W))
        (Y := (ModuleCat.restrictScalars (constantScalars F W')).obj (M.obj W'))
        { toFun := fun x => M.map f x
          map_add' := fun x y => map_add (M.map f).hom x y
          map_smul' := fun b x => (M.map_smul f (constantScalars F W b) x).trans
            (congrArg (· • M.map f x) (constantScalars_map F f b)) }
      map_id := fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (M.presheaf.map_id W) x)
      map_comp := fun f g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        M.map_comp_apply f g x) }
  map φ :=
    { app := fun W => (ModuleCat.restrictScalars (constantScalars F W)).map (φ.app W)
      naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun x =>
        PresheafOfModules.naturality_apply φ f x) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem scalarsDown_additive : (scalarsDown F).Additive where
  map_add := rfl

/-- The action of functions on themselves, in a larger universe. -/
@[expose, instance_reducible] def unitAction (W : Cᵒᵖ) :
    Module ((functionRings F).obj W) (ULift.{u + 1} (F.obj W)) :=
  inferInstanceAs (Module (F.obj W) (ULift.{u + 1} (F.obj W)))

/-- The unit module with sections in the universe of the cochains. -/
@[expose] def unitModule : PresheafOfModules.{u + 1} (functionRings F) where
  obj W :=
    letI := unitAction F W
    ModuleCat.of ((functionRings F).obj W) (ULift.{u + 1} (F.obj W))
  map {W W'} f :=
    letI := unitAction F W
    letI := unitAction F W'
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((functionRings F).map f).hom).obj
        (ModuleCat.of ((functionRings F).obj W') (ULift.{u + 1} (F.obj W'))))
      { toFun := fun x => ULift.up ((F.map f).hom x.down)
        map_add' := fun _ _ => congrArg ULift.up (map_add _ _ _)
        map_smul' := fun _ _ => congrArg ULift.up (map_mul _ _ _) }
  map_id W := by
    let := unitAction F W
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun t => ULift.up (CommAlgCat.Hom.hom t x.down)) (F.map_id W))
  map_comp {W _ _} f g := by
    let := unitAction F W
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun t => ULift.up (CommAlgCat.Hom.hom t x.down)) (F.map_comp f g))

end Rings

section Chains

/-- The functions on `W` act on the chains under `W` through `scalar`. -/
@[expose, instance_reducible] def chainAction (W : Cᵒᵖ) (a : SimplexCategory) :
    Module ((functionRings F).obj W) ((localChains F W).obj a) :=
  Module.compHom _ (scalar F W a).toRingHom

/-- The module of cochains of degree `n` on chains under an object. -/
@[expose] def chainModules (n : ℕ) : PresheafOfModules.{u + 1} (functionRings F) where
  obj W :=
    letI := chainAction F W ⦋n⦌
    ModuleCat.of ((functionRings F).obj W) ((localChains F W).obj ⦋n⦌)
  map {W W'} f :=
    letI := chainAction F W ⦋n⦌
    letI := chainAction F W' ⦋n⦌
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((functionRings F).map f).hom).obj
        (ModuleCat.of ((functionRings F).obj W') ((localChains F W').obj ⦋n⦌)))
      { toFun := fun x => ((localMap F f).app ⦋n⦌).hom x
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun r x => (map_mul ((localMap F f).app ⦋n⦌).hom _ _).trans
          (congrArg (· * ((localMap F f).app ⦋n⦌).hom x) (localMap_scalar F f ⦋n⦌ r)) }
  map_id W := by
    let := chainAction F W ⦋n⦌
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun t => CommAlgCat.Hom.hom (NatTrans.app t ⦋n⦌) x) ((localDiagram F).map_id W))
  map_comp {W _ _} f g := by
    let := chainAction F W ⦋n⦌
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun t => CommAlgCat.Hom.hom (NatTrans.app t ⦋n⦌) x)
        ((localDiagram F).map_comp f g))

private theorem scalar_mul (W : Cᵒᵖ) {n m : ℕ} (h : 0 + n = m) (r : F.obj W)
    (x : (localChains F W).obj ⦋n⦌) (x' : (localChains F W).obj ⦋m⦌) (hx : n = m → x ≍ x') :
    frontBack (localChains F W) h (scalar F W ⦋0⦌ r) x = scalar F W ⦋m⦌ r * x' := by
  obtain rfl : n = m := by omega
  obtain rfl := eq_of_heq (hx rfl)
  have e : SimplexCategory.subinterval 0 n h.le = 𝟙 ⦋n⦌ := by
    ext v : 3
    exact Fin.ext (Nat.add_zero _)
  rw [frontBack_apply, map_scalar, e, (localChains F W).map_id]
  rfl

/-- The differential of the local cochains is linear over the functions on the object. -/
theorem d_scalar_mul (W : Cᵒᵖ) (n : ℕ) (r : F.obj W) (x : (localChains F W).obj ⦋n⦌) :
    ((algebraCochains.obj (localChains F W)).d n (n + 1)).hom (scalar F W ⦋n⦌ r * x) =
      scalar F W ⦋n + 1⦌ r * (show (localChains F W).obj ⦋n + 1⦌ from
        ((algebraCochains.obj (localChains F W)).d n (n + 1)).hom x) := by
  have h := frontBack_leibniz (localChains F W) (Nat.zero_add n) (scalar F W ⦋0⦌ r) x
  rw [d_scalar, pow_zero] at h
  have z (h' : 0 + 1 + n = n + 1) : frontBack (localChains F W) h' 0 x = 0 :=
    LinearMap.map_zero₂ _ _
  have h' := h.trans ((congrArg₂ (· + ·) (z _) (one_smul ℤ _)).trans (zero_add _))
  rw [scalar_mul F W (Nat.zero_add n) r x x fun _ => HEq.rfl] at h'
  exact h'.trans (scalar_mul F W _ r _ _ fun _ => HEq.rfl)

/-- The differential of the cochains on chains under an object is linear over its functions. -/
@[expose] def chainDifferential (n : ℕ) : chainModules F n ⟶ chainModules F (n + 1) where
  app W :=
    letI := chainAction F W ⦋n⦌
    letI := chainAction F W ⦋n + 1⦌
    ModuleCat.ofHom
      { toFun := fun x => ((algebraCochains.obj (localChains F W)).d n (n + 1)).hom x
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun r x => d_scalar_mul F W n r x }
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((algebraCochains.map (localMap F f)).comm n (n + 1)) x)

/-- The augmentation of the chains by the unit module. -/
@[expose] def chainAugmentation : unitModule F ⟶ chainModules F 0 where
  app W :=
    letI := unitAction F W
    letI := chainAction F W ⦋0⦌
    ModuleCat.ofHom
      { toFun := fun x => scalar F W ⦋0⦌ x.down
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun _ _ => map_mul _ _ _ }
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun x => (localMap_scalar F f ⦋0⦌ x.down).symm)

theorem chainAugmentation_d : chainAugmentation F ≫ chainDifferential F 0 = 0 :=
  PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun r =>
    d_scalar F W r.down)

theorem chainDifferential_d (n : ℕ) : chainDifferential F n ≫ chainDifferential F (n + 1) = 0 :=
  PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom
      ((algebraCochains.obj (localChains F W)).d_comp_d n (n + 1) (n + 2)) x)

end Chains

section Exact

variable {F}

/-- A short complex of presheaves of modules is exact if it is exact on every object. -/
theorem exact_of_sections (S : ShortComplex (PresheafOfModules.{u + 1} (functionRings F)))
    (h : ∀ W (x : S.X₂.obj W), (S.g.app W).hom x = 0 → ∃ y, (S.f.app W).hom y = x) :
    S.Exact := by
  have hW (W : Cᵒᵖ) : (S.map (PresheafOfModules.evaluation _ W)).Exact :=
    (ShortComplex.moduleCat_exact_iff _).2 (h W)
  rw [S.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine PresheafOfModules.hom_ext fun W => IsZero.eq_of_src ?_ _ _
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (hW W)).of_iso
    (S.mapHomologyIso (PresheafOfModules.evaluation _ W)).symm

theorem mono_of_sections {M N : PresheafOfModules.{u + 1} (functionRings F)} (f : M ⟶ N)
    (h : ∀ W, Function.Injective (f.app W).hom) : Mono f :=
  ⟨fun _ _ e => PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
    h W (congrArg (fun t => (PresheafOfModules.Hom.app t W).hom x) e))⟩

variable (F)

/-- The chains resolve the unit module by presheaves of modules. -/
theorem chain_resolves : Resolves (chainAugmentation F) (chainDifferential F) :=
  resolves_of_exact (chainAugmentation F) (chainDifferential F)
    (mono_of_sections _ fun W _ _ h => congrArg ULift.up (scalar_injective F W h))
    (chainAugmentation_d F)
    (exact_of_sections _ fun W x hx => ⟨ULift.up (x (ComposableArrows.mk₀ W) fun _ => 𝟙 W),
      (localChains_zero F W x hx).symm⟩)
    (chainDifferential_d F)
    (fun n => exact_of_sections _ fun W x hx => localChains_exact F W n x hx)

end Exact

section Down

/-- Constants act on the chains under `W` through the functions on `W`. -/
theorem chain_smul (W : Cᵒᵖ) (a : SimplexCategory) (b : B) (x : (localChains F W).obj a) :
    b • x = scalar F W a (algebraMap B (F.obj W) b) * x :=
  (Algebra.smul_def b x).trans (congrArg (· * x) (AlgHom.commutes _ b).symm)

/-- Constants act on the functions on `W` by multiplication. -/
theorem unit_smul (W : Cᵒᵖ) (b : B) (x : ULift.{u + 1} (F.obj W)) :
    b • x = ULift.up (algebraMap B (F.obj W) b * x.down) :=
  congrArg ULift.up (Algebra.smul_def b x.down)

variable {F}

/-- A linear map out of the chains as a map of diagrams of `B`-modules. -/
@[expose] def chainDown {n : ℕ} {N : PresheafOfModules.{u + 1} (functionRings F)}
    (φ : chainModules F n ⟶ N) : (resolution F).X n ⟶ (scalarsDown F).obj N where
  app W := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (constantScalars F W)).obj (N.obj W))
    { toFun := fun x => (φ.app W).hom x
      map_add' := fun x y => map_add (φ.app W).hom x y
      map_smul' := fun b x => (congrArg (φ.app W).hom (chain_smul F W ⦋n⦌ b x)).trans
        ((φ.app W).hom.map_smul (constantScalars F W b) x) }
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    PresheafOfModules.naturality_apply φ f x)

/-- The unit as a map of diagrams of `B`-modules. -/
@[expose] def unitDown {N : PresheafOfModules.{u + 1} (functionRings F)}
    (φ : unitModule F ⟶ N) : coefficients F ⟶ (scalarsDown F).obj N where
  app W := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (constantScalars F W)).obj (N.obj W))
    { toFun := fun x => (φ.app W).hom x
      map_add' := fun x y => map_add (φ.app W).hom x y
      map_smul' := fun b x => (congrArg (φ.app W).hom (unit_smul F W b x)).trans
        ((φ.app W).hom.map_smul (constantScalars F W b) x) }
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    PresheafOfModules.naturality_apply φ f x)

end Down

section Multiplication

variable {F} {i : ℕ} (a : (chains F).obj ⦋i⦌)

/-- The product with a cochain on all chains, on the chains under `W`. -/
@[expose] def multiply (n : ℕ) : chainModules F n ⟶ chainModules F (i + n) where
  app W :=
    letI := chainAction F W ⦋n⦌
    letI := chainAction F W ⦋i + n⦌
    ModuleCat.ofHom
      { toFun := fun x => frontBack (localChains F W) rfl (((spread F W).app ⦋i⦌).hom a) x
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun r x => frontBack_scalar F W rfl _ r x }
  naturality {W _} f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (map_frontBack (localMap F f) rfl (((spread F W).app ⦋i⦌).hom a) x).symm)

theorem multiply_apply (n : ℕ) (W : Cᵒᵖ) (x : (localChains F W).obj ⦋n⦌) :
    ((multiply a n).app W).hom x =
      frontBack (localChains F W) rfl (((spread F W).app ⦋i⦌).hom a) x := by rfl

theorem zsmul_app_apply {M N : PresheafOfModules.{u + 1} (functionRings F)} (m : ℤ) (φ : M ⟶ N)
    (W : Cᵒᵖ) (x : M.obj W) : ((m • φ).app W).hom x = m • (φ.app W).hom x :=
  map_zsmul ({ toFun := fun ψ => (ψ.app W).hom x
               map_zero' := rfl
               map_add' := fun _ _ => rfl } : (M ⟶ N) →+ N.obj W) m φ

/-- The product with a cocycle commutes with the differentials up to a sign. -/
theorem multiply_d (ha : ((algebraCochains.obj (chains F)).d i (i + 1)).hom a = 0) (n : ℕ) :
    multiply a n ≫ chainDifferential F (i + n) =
      chainDifferential F n ≫ ((-1 : ℤ) ^ i • multiply a (n + 1)) := by
  refine PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let a' : (localChains F W).obj ⦋i⦌ := ((spread F W).app ⦋i⦌).hom a
  have h := frontBack_leibniz (localChains F W) (rfl : i + n = i + n) a' x
  have h₀ : ((algebraCochains.obj (localChains F W)).d i (i + 1)).hom a' = 0 :=
    (ConcreteCategory.congr_hom ((algebraCochains.map (spread F W)).comm i (i + 1)) a).trans
      ((congrArg ((algebraCochains.map (spread F W)).f (i + 1)).hom ha).trans (map_zero _))
  rw [h₀] at h
  have z (h' : i + 1 + n = i + n + 1) : frontBack (localChains F W) h' 0 x = 0 :=
    LinearMap.map_zero₂ _ _
  refine h.trans ((congrArg (· + _) (z _)).trans ((zero_add _).trans ?_))
  exact (zsmul_app_apply ((-1 : ℤ) ^ i) (multiply a (n + 1)) W
    (((chainDifferential F n).app W).hom x)).symm

/-- The product with a cocycle carries the unit to the cochain. -/
theorem multiply_one (W : Cᵒᵖ) :
    ((multiply a 0).app W).hom ((chainAugmentation F).app W (ULift.up (1 : F.obj W))) =
      ((spread F W).app ⦋i⦌).hom a :=
  (congrArg (frontBack (localChains F W) rfl (((spread F W).app ⦋i⦌).hom a))
    (map_one (scalar F W ⦋0⦌))).trans (frontBack_unit F W _)

end Multiplication

section Cofree

variable {F}

/-- The action of functions on `W` on tuples indexed by arrows from `W`. -/
@[expose, instance_reducible] def cofreeAction
    (V : ∀ Y : Cᵒᵖ, ModuleCat.{u + 1} ((functionRings F).obj Y)) (W : Cᵒᵖ) :
    Module ((functionRings F).obj W) (∀ Y : Cᵒᵖ, (W ⟶ Y) → V Y) where
  smul r x Y f := (functionRings F).map f r • x Y f
  one_smul x := funext fun Y => funext fun f =>
    (congrArg (· • x Y f) (map_one ((functionRings F).map f).hom)).trans (one_smul _ _)
  mul_smul r s x := funext fun Y => funext fun f =>
    (congrArg (· • x Y f) (map_mul ((functionRings F).map f).hom r s)).trans (mul_smul _ _ _)
  smul_zero _ := funext fun _ => funext fun _ => smul_zero _
  smul_add _ _ _ := funext fun _ => funext fun _ => smul_add _ _ _
  add_smul r s x := funext fun Y => funext fun f =>
    (congrArg (· • x Y f) (map_add ((functionRings F).map f).hom r s)).trans (add_smul _ _ _)
  zero_smul x := funext fun Y => funext fun f =>
    (congrArg (· • x Y f) (map_zero ((functionRings F).map f).hom)).trans (zero_smul _ _)

/-- The cofree presheaf of modules `W ↦ ∏_{W → Y} V(Y)`. -/
@[expose] def cofreeModules (V : ∀ Y : Cᵒᵖ, ModuleCat.{u + 1} ((functionRings F).obj Y)) :
    PresheafOfModules.{u + 1} (functionRings F) where
  obj W :=
    letI := cofreeAction V W
    ModuleCat.of ((functionRings F).obj W) (∀ Y : Cᵒᵖ, (W ⟶ Y) → V Y)
  map {W W'} q :=
    letI := cofreeAction V W
    letI := cofreeAction V W'
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((functionRings F).map q).hom).obj
        (ModuleCat.of ((functionRings F).obj W') (∀ Y : Cᵒᵖ, (W' ⟶ Y) → V Y)))
      { toFun := fun x Y f => x Y (q ≫ f)
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => funext fun Y => funext fun f =>
          congrArg (fun t : (functionRings F).obj W ⟶ (functionRings F).obj Y =>
            t.hom r • x Y (q ≫ f)) ((functionRings F).map_comp q f) }
  map_id W := by
    let := cofreeAction V W
    exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun Y => funext fun f =>
      congrArg (x Y) (Category.id_comp f))
  map_comp {W _ _} q q' := by
    let := cofreeAction V W
    exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun Y => funext fun f =>
      congrArg (x Y) (Category.assoc q q' f))

/-- The embedding of a presheaf of modules in the cofree one on its sections. -/
@[expose] def cofreeUnit (N : PresheafOfModules.{u + 1} (functionRings F)) :
    N ⟶ cofreeModules N.obj where
  app W :=
    letI := cofreeAction N.obj W
    ModuleCat.ofHom
      { toFun := fun x _ f => N.map f x
        map_add' := fun x y => funext fun _ => funext fun f => map_add (N.map f).hom x y
        map_smul' := fun r x => funext fun _ => funext fun f => N.map_smul f r x }
  naturality q := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun _ => funext fun f =>
    (N.map_comp_apply q f x).symm)

theorem cofreeUnit_mono (N : PresheafOfModules.{u + 1} (functionRings F)) :
    Mono (cofreeUnit N) :=
  mono_of_sections _ fun W x y h => by
    have e (z : N.obj W) : N.map (𝟙 W) z = z :=
      ConcreteCategory.congr_hom (N.presheaf.map_id W) z
    exact (e x).symm.trans ((congrFun (congrFun h W) (𝟙 W)).trans (e y))

/-- The values of a cofree presheaf of modules as a family of `B`-modules. -/
@[expose] def cofreeValues (V : ∀ Y : Cᵒᵖ, ModuleCat.{u + 1} ((functionRings F).obj Y)) :
    Discrete Cᵒᵖ ⥤ ModuleCat.{u + 1} B :=
  Discrete.functor fun Y => (ModuleCat.restrictScalars (constantScalars F Y)).obj (V Y)

/-- Cofree presheaves of modules are cofree as diagrams of `B`-modules. -/
@[expose] def cofreeTo (V : ∀ Y : Cᵒᵖ, ModuleCat.{u + 1} ((functionRings F).obj Y)) :
    (scalarsDown F).obj (cofreeModules V) ⟶
      (cofree B (id : Cᵒᵖ → Cᵒᵖ)).obj (cofreeValues V) where
  app W := ModuleCat.ofHom
    (X := ((scalarsDown F).obj (cofreeModules V)).obj W)
    (Y := ((cofree B (id : Cᵒᵖ → Cᵒᵖ)).obj (cofreeValues V)).obj W)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun b x => funext fun Y => funext fun f =>
        congrArg (· • (show ∀ Y : Cᵒᵖ, (W ⟶ Y) → V Y from x) Y f) (constantScalars_map F f b) }
  naturality _ _ _ := rfl

/-- The inverse of `cofreeTo`. -/
@[expose] def cofreeFrom (V : ∀ Y : Cᵒᵖ, ModuleCat.{u + 1} ((functionRings F).obj Y)) :
    (cofree B (id : Cᵒᵖ → Cᵒᵖ)).obj (cofreeValues V) ⟶
      (scalarsDown F).obj (cofreeModules V) where
  app W := ModuleCat.ofHom
    (X := ((cofree B (id : Cᵒᵖ → Cᵒᵖ)).obj (cofreeValues V)).obj W)
    (Y := ((scalarsDown F).obj (cofreeModules V)).obj W)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun b x => funext fun Y => funext fun f =>
        congrArg (· • (show ∀ Y : Cᵒᵖ, (W ⟶ Y) → V Y from x) Y f)
          (constantScalars_map F f b).symm }
  naturality _ _ _ := rfl

private theorem exists_retraction (N : PresheafOfModules.{u + 1} (functionRings F))
    (hN : Injective N) :
    ∃ (s : (scalarsDown F).obj N ⟶ (cofree B (id : Cᵒᵖ → Cᵒᵖ)).obj (cofreeValues N.obj))
      (r : (cofree B (id : Cᵒᵖ → Cᵒᵖ)).obj (cofreeValues N.obj) ⟶ (scalarsDown F).obj N),
      s ≫ r = 𝟙 _ := by
  have := cofreeUnit_mono N
  let t : cofreeModules N.obj ⟶ N := Injective.factorThru (𝟙 N) (cofreeUnit N)
  have ht : cofreeUnit N ≫ t = 𝟙 N := Injective.comp_factorThru _ _
  exact ⟨(scalarsDown F).map (cofreeUnit N) ≫ cofreeTo N.obj,
    cofreeFrom N.obj ≫ (scalarsDown F).map t, congrArg (scalarsDown F).map ht⟩

/-- Injective presheaves of modules are acyclic for the limit of diagrams of `B`-modules. -/
theorem acyclic_of_injective (N : PresheafOfModules.{u + 1} (functionRings F))
    (hN : Injective N) :
    (lim : (Cᵒᵖ ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic ((scalarsDown F).obj N) := by
  obtain ⟨s, r, h⟩ := exists_retraction N hN
  exact acyclic_of_retract id _ s r h

/-- Sections of injective presheaves of modules extend along monomorphisms. -/
theorem surjective_of_injective (N : PresheafOfModules.{u + 1} (functionRings F))
    (hN : Injective N) {U V : C} (f : U ⟶ V) [Mono f] :
    Function.Surjective (((scalarsDown F).obj N).map f.op).hom := by
  obtain ⟨s, r, h⟩ := exists_retraction N hN
  exact surjective_of_retract id _ s r h f.op

end Cofree

end Masullo.PartII.Chapter2.AffineCup
