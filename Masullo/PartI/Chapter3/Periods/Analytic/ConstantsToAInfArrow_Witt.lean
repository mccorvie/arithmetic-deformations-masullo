module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega
public import TauCeti.RingTheory.WittVector.Truncated.Basic
public import Mathlib.RingTheory.WittVector.Compare

/-!
# Constant coefficients in the truncated Witt sheaves

Paper: BMS Theorem 5.7 and Complete I.3.5.3.2, p. 103. We work over a
universe lift of ℤₚ so the coefficient category has the same size as the
one used for the period sheaves. The structure maps on the tilted rings
also cover the zero ring on the empty object.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Modules

variable {R : Type 1} [CommRing R] {B E : Type 1} [CommRing B] [CommRing E]

/-- Read a section ring as a module via a specified scalar map. -/
@[expose] def via (a : R →+* B) : ModuleCat.{1} R :=
  letI := a.toModule
  ModuleCat.of R B

/-- A morphism of section rings over the given scalars. -/
@[expose] def overMap (a : R →+* B) (b : R →+* E) (f : B →+* E) (h : f.comp a = b) :
    via a ⟶ via b :=
  letI := a.toModule
  letI := b.toModule
  ModuleCat.ofHom (show B →ₗ[R] E from
    { f.toAddMonoidHom with
      map_smul' := fun r x => by
        change f (a r * x) = b r * f x
        rw [map_mul, ← RingHom.comp_apply, h] })

end Modules

variable (p : ℕ) [Fact p.Prime]

/-- The action of p-adic integers on the lifted finite coefficient ring. -/
@[expose] def modPower (k : ℕ) : (ULift.{1} ℤ_[p]) →+* ULift.{1} (ZMod (p ^ k)) :=
  ULift.ringEquiv.symm.toRingHom.comp ((PadicInt.toZModPow k).comp ULift.ringEquiv.toRingHom)

/-- Reduction on the lifted coefficient modules. -/
@[expose] def reduce (k : ℕ) : via (modPower p (k+1)) ⟶ via (modPower p k) :=
  overMap _ _ (ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (pow_dvd_pow p k.le_succ) _).comp ULift.ringEquiv.toRingHom))
    (RingHom.ext fun x => congrArg ULift.up (RingHom.congr_fun
      (PadicInt.zmod_cast_comp_toZModPow k (k+1) k.le_succ) x.down))

section Rings

variable {A B : Type 1} [CommRing A] [CommRing B]

/-- Paper: BMS Theorem 5.7, finite precision. The constant inclusion is
`ℤ/p^k = W_k(𝔽_p) → W_k(A)`. -/
@[expose] def finiteScalar (k : ℕ) (a : ZMod p →+* A) :
    ULift.{1} (ZMod (p ^ k)) →+* TruncatedWittVector p k A :=
  ((TruncatedWittVector.map k a).comp
    (TruncatedWittVector.zmodEquivTrunc p k).toRingHom).comp ULift.ringEquiv.toRingHom

/-- Naturality of finite constants under any homomorphism of section rings. -/
theorem finiteScalar_map (k : ℕ) (a : ZMod p →+* A) (b : ZMod p →+* B) (f : A →+* B) :
    (TruncatedWittVector.map k f).comp (finiteScalar p k a) = finiteScalar p k b := by
  rw [finiteScalar, finiteScalar, ← RingHom.comp_assoc, ← RingHom.comp_assoc,
    ← TruncatedWittVector.map_comp, RingHom.ext_zmod (f.comp a) b]

/-- Reduction from precision k+1 to k agrees with truncation. -/
theorem finiteScalar_reduce (k : ℕ) (a : ZMod p →+* A) (x : ULift.{1} (ZMod (p ^ (k+1)))) :
    TruncatedWittVector.truncate k.le_succ (finiteScalar p (k+1) a x) =
      finiteScalar p k a (ULift.up (ZMod.castHom (pow_dvd_pow p k.le_succ) _ x.down)) := by
  change TruncatedWittVector.truncate _ (TruncatedWittVector.map (k+1) a
    (TruncatedWittVector.zmodEquivTrunc p (k+1) x.down)) = _
  rw [← TruncatedWittVector.map_truncate, TruncatedWittVector.commutes']
  rfl

end Rings

section Sheaf

variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    (F : Sheaf J CommRingCat.{1}) (a : ∀ V, ZMod p →+* F.obj.obj V)

/-- Scalar action at a single object of the site. -/
@[expose] def action (k : ℕ) (V : Bᵒᵖ) : (ULift.{1} ℤ_[p]) →+* TruncatedWittVector p k (F.obj.obj V) :=
  (finiteScalar p k (a V)).comp (modPower p k)

/-- The truncated Witt presheaf with its p-adic scalar action. -/
@[expose] def truncPresheaf (k : ℕ) : Bᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ_[p]) where
  obj V := via (action p F a k V)
  map {U V} f := overMap _ _ (TruncatedWittVector.map k (F.obj.map f).hom) (by
    rw [action, action, ← RingHom.comp_assoc, finiteScalar_map p k _ (a V)])
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    change TruncatedWittVector.map k (F.obj.map (𝟙 V)).hom x = x
    rw [F.obj.map_id, CommRingCat.hom_id, TruncatedWittVector.map_id]
    rfl
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change TruncatedWittVector.map k (F.obj.map (f ≫ g)).hom x = _
    rw [F.obj.map_comp, CommRingCat.hom_comp, TruncatedWittVector.map_comp]
    rfl

section

private def coordinates (k : ℕ) :
    truncPresheaf p F a k ⋙ forget (ModuleCat (ULift.{1} ℤ_[p])) ≅
      (F.obj ⋙ forget CommRingCat) ⋙ coyoneda.obj (op (ULift.{1} (Fin k) : Type 1)) :=
  NatIso.ofComponents (fun V =>
    (show TruncatedWittVector p k (F.obj.obj V) ≃
        (ULift.{1} (Fin k) ⟶ (F.obj.obj V : Type 1)) from
      { toFun := fun x => ↾fun i => TruncatedWittVector.coeff i.down x
        invFun := fun f => TruncatedWittVector.mk p fun i => f ⟨i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).toIso) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro x
    apply ConcreteCategory.hom_ext
    intro i
    exact TruncatedWittVector.map_coeff k (F.obj.map f).hom x i.down)

end

/-- Descent for the Witt sheaf at precision k holds coordinate by coordinate. -/
@[expose] def truncSheaf (k : ℕ) : Sheaf J (ModuleCat.{1} (ULift.{1} ℤ_[p])) where
  obj := truncPresheaf p F a k
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat (ULift.{1} ℤ_[p])))).mpr
    apply (Presheaf.isSheaf_of_iso_iff (coordinates p F a k)).mpr
    exact Presheaf.isSheaf_comp_of_isSheaf _ (F.obj ⋙ forget CommRingCat)
      (coyoneda.obj (op (ULift.{1} (Fin k) : Type 1)))
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ _).mp F.property)

/-- Truncation of the sheaf of Witt vectors at successive levels. -/
@[expose] def truncation (k : ℕ) : truncSheaf p F a (k+1) ⟶ truncSheaf p F a k :=
  ⟨{ app := fun V => overMap _ _ (TruncatedWittVector.truncate k.le_succ) (by
       apply RingHom.ext
       intro x
       exact (finiteScalar_reduce p k (a V) (modPower p (k+1) x)).trans
         (congrArg (finiteScalar p k (a V)) (congrArg ULift.up
           (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow k (k+1) k.le_succ) x.down))))
     naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
       (TruncatedWittVector.map_truncate (p := p) k.le_succ (F.obj.map f).hom x).symm }⟩

/-- Constant sections as p-adic linear maps. -/
@[expose] def constantSections (k : ℕ) (V : Bᵒᵖ) :
    via (modPower p k) ⟶ (truncSheaf p F a k).obj.obj V :=
  overMap _ _ (finiteScalar p k (a V)) rfl

theorem constantSections_reduce (k : ℕ) (V : Bᵒᵖ) :
    reduce p k ≫ constantSections p F a k V =
      constantSections p F a (k+1) V ≫ (truncation p F a k).hom.app V :=
  ConcreteCategory.hom_ext _ _ fun x => (finiteScalar_reduce p k (a V) x).symm

end Sheaf

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
