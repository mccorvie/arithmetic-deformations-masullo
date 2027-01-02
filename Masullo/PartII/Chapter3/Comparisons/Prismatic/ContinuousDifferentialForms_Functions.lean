module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Affine
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Functions_Imports

/-!
# Continuous forms of degree zero

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385).

Relative forms of degree zero on a scheme over an affine base are its global functions, so the
sections of `omegaHat Y 0` on any formal étale chart `V`, affine or not, are the compatible systems
of functions on the reductions `V_n`. The differential from degree zero to degree one is `f ↦ df`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateCup

universe u

section Algebra

variable {k T E : Type u} [CommRing k] [CommRing T] [CommRing E] [Algebra k T] [Algebra k E]

variable (k T) in
/-- Elements of an algebra as forms of degree zero. -/
def zeroForm : T ≃ₗ[T] ⋀[T]^0 (KaehlerDifferential k T) :=
  (exteriorPower.zeroEquiv T (KaehlerDifferential k T)).symm

theorem zeroForm_eq (t : T) (v : Fin 0 → T) : zeroForm k T t =
    t • exteriorPower.ιMulti T 0 (fun i => KaehlerDifferential.D k T (v i)) := by
  rw [zeroForm, LinearEquiv.symm_apply_eq, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul,
    mul_one]

theorem pullForms_zeroForm (φ : T →ₐ[k] E) (t : T) :
    pullForms φ 0 (zeroForm k T t) = zeroForm k E (φ t) := by
  rw [zeroForm_eq t Fin.elim0, pullForms_smul, pullForms_apply]
  exact (zeroForm_eq (φ t) (fun i => φ (Fin.elim0 i))).symm

/-- The differential of a function. -/
theorem zeroForm_differential (t : T) :
    KaehlerDifferential.deRhamDifferential 0 (zeroForm k T t) =
      exteriorPower.ιMulti T 1 (fun _ => KaehlerDifferential.D k T t) := by
  rw [zeroForm_eq t (fun _ => t)]
  exact KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := k) 0 (fun _ => t)

end Algebra

section Schemes

variable {k : Type u} [CommRing k] {W W' : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of k))
  {g' : W' ⟶ Spec (CommRingCat.of k)}

theorem pointEval_map {g : W ⟶ Spec (CommRingCat.of k)} {x y : AffinePoint g}
    (φ : x.ring →ₐ[k] y.ring) (h : specMap φ ≫ x.map = y.map) (f : schemeFunctions g) :
    φ (pointEval x f) = pointEval y f := by
  have e : φ.comp (pointEval x) = pointEval y := by
    apply specMap_injective
    refine (specMap_comp _ _).trans ((congrArg (specMap φ ≫ ·) (specMap_pointEval x)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.toSpecΓ) h).trans (specMap_pointEval y).symm)
  exact DFunLike.congr_fun e f

theorem pointEval_push {g : W ⟶ Spec (CommRingCat.of k)} (h : W' ⟶ W) (w : h ≫ g = g')
    (x : AffinePoint g') (f : schemeFunctions g) :
    pointEval (x.push h w) f = pointEval x (functionsPull h w f) :=
  congrArg (fun a : Γ(W, ⊤) ⟶ _ => (Scheme.ΓSpecIso (CommRingCat.of x.ring)).hom.hom (a.hom f))
    (Scheme.Hom.comp_appTop x.map h)

/-- On an affine scheme, evaluation at the canonical presentation is the identity. -/
theorem pointEval_functionPoint [IsAffine W] (f : schemeFunctions g) :
    pointEval (functionPoint g) f = f := by
  have e : pointEval (functionPoint g) = AlgHom.id k (schemeFunctions g) := by
    apply specMap_injective (T := schemeFunctions g) (E := schemeFunctions g)
    exact (specMap_pointEval (functionPoint g)).trans
      ((Scheme.isoSpec_inv_toSpecΓ W).trans (specMap_id (schemeFunctions g)).symm)
  exact DFunLike.congr_fun e f

/-- Functions as relative forms of degree zero. -/
def functionForms : schemeFunctions g →ₗ[k] schemeForms g 0 where
  toFun f := ⟨fun x => zeroForm k x.ring (pointEval x f), fun _ _ φ h =>
    (pullForms_zeroForm φ _).trans (congrArg _ (pointEval_map φ h f))⟩
  map_add' f f' := Subtype.ext (funext fun x =>
    (congrArg (zeroForm k x.ring) (map_add (pointEval x) f f')).trans
      (map_add (zeroForm k x.ring) _ _))
  map_smul' c f := Subtype.ext (funext fun x =>
    (congrArg (zeroForm k x.ring) (map_smul (pointEval x) c f)).trans
      (((zeroForm k x.ring).restrictScalars k).map_smul c _))

theorem functionForms_val (f : schemeFunctions g) (x : AffinePoint g) :
    (functionForms g f).val x = zeroForm k x.ring (pointEval x f) := by rfl

variable {g} in
theorem functionForms_pull (h : W' ⟶ W) (w : h ≫ g = g') (f : schemeFunctions g) :
    schemePull 0 h w (functionForms g f) = functionForms g' (functionsPull h w f) :=
  Subtype.ext (funext fun x => congrArg (zeroForm k x.ring) (pointEval_push h w x f))

private theorem functionForms_injective : Function.Injective (functionForms g) := by
  intro f f' h
  refine Scheme.OpenCover.ext_elem (X := W) (U := ⊤) f f' W.affineCover fun i => ?_
  let q := W.affineCover.f i ≫ g
  have e : functionForms q (functionsPull (W.affineCover.f i) rfl f) =
      functionForms q (functionsPull (W.affineCover.f i) rfl f') := by
    rw [← functionForms_pull, ← functionForms_pull, h]
  have e' := (zeroForm k (schemeFunctions q)).injective
    (congrArg (fun s : schemeForms q 0 => s.val (functionPoint q)) e)
  exact (pointEval_functionPoint q _).symm.trans (e'.trans (pointEval_functionPoint q _))

/-- Maps to the affine line, read as functions. -/
private def lineMap (f : schemeFunctions g) : W ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  W.toSpecΓ ≫ specMap (T := Polynomial k) (E := schemeFunctions g) (Polynomial.aeval f)

variable {g} in
private theorem lineMap_pull (h : W' ⟶ W) (w : h ≫ g = g') (f : schemeFunctions g) :
    h ≫ lineMap g f = lineMap g' (functionsPull h w f) := by
  have e : Polynomial.aeval (R := k) (functionsPull h w f) =
      (functionsPull h w).comp (Polynomial.aeval f) :=
    Polynomial.algHom_ext (by
      rw [Polynomial.aeval_X, AlgHom.comp_apply, Polynomial.aeval_X])
  let m : Spec Γ(W, ⊤) ⟶ Spec (CommRingCat.of (Polynomial k)) :=
    specMap (T := Polynomial k) (E := schemeFunctions g) (Polynomial.aeval f)
  have e' : lineMap g' (functionsPull h w f) = W'.toSpecΓ ≫ Spec.map h.appTop ≫ m :=
    congrArg (W'.toSpecΓ ≫ ·) ((congrArg specMap e).trans (specMap_comp _ _))
  rw [e', ← Category.assoc W'.toSpecΓ, ← Scheme.toSpecΓ_naturality, Category.assoc]
  rfl

private def readLine (a : W ⟶ Spec (CommRingCat.of (Polynomial k))) : schemeFunctions g :=
  a.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X)

private theorem readLine_lineMap (f : schemeFunctions g) : readLine g (lineMap g f) = f := by
  let m : CommRingCat.of (Polynomial k) ⟶ Γ(W, ⊤) :=
    CommRingCat.ofHom (Polynomial.aeval (R := k) (A := schemeFunctions g) f).toRingHom
  have e : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv ≫
      (W.toSpecΓ ≫ Spec.map m).appTop = m := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Scheme.toSpecΓ_appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (ConcreteCategory.congr_hom e Polynomial.X).trans (Polynomial.aeval_X (R := k) f)

variable {g} in
private theorem readLine_pull (h : W' ⟶ W) (w : h ≫ g = g')
    (a : W ⟶ Spec (CommRingCat.of (Polynomial k))) :
    functionsPull h w (readLine g a) = readLine g' (h ≫ a) :=
  congrArg (fun b : _ ⟶ Γ(W', ⊤) =>
    b.hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X))
    (Scheme.Hom.comp_appTop h a).symm

private theorem functionForms_surjective : Function.Surjective (functionForms g) := by
  intro s
  let 𝒰 := W.affineCover
  let q (i : 𝒰.I₀) := 𝒰.f i ≫ g
  let t (i : 𝒰.I₀) : schemeFunctions (q i) :=
    (zeroForm k (schemeFunctions (q i))).symm
      ((schemePull 0 (𝒰.f i) rfl s).val (functionPoint (q i)))
  have ht (i : 𝒰.I₀) : functionForms (q i) (t i) = schemePull 0 (𝒰.f i) rfl s := by
    apply schemeForms_ext_point (functionPoint (q i))
    rw [functionForms_val, pointEval_functionPoint]
    exact LinearEquiv.apply_symm_apply _ _
  have hc (i i' : 𝒰.I₀) : pullback.fst (𝒰.f i) (𝒰.f i') ≫ lineMap (q i) (t i) =
      pullback.snd (𝒰.f i) (𝒰.f i') ≫ lineMap (q i') (t i') := by
    let r := (pullback.fst (𝒰.f i) (𝒰.f i') ≫ 𝒰.f i) ≫ g
    have w₁ : pullback.fst (𝒰.f i) (𝒰.f i') ≫ q i = r := (Category.assoc _ _ _).symm
    have w₂ : pullback.snd (𝒰.f i) (𝒰.f i') ≫ q i' = r :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) pullback.condition.symm)
    rw [lineMap_pull _ w₁, lineMap_pull _ w₂]
    refine congrArg (lineMap r) (functionForms_injective r ?_)
    rw [← functionForms_pull, ← functionForms_pull, ht, ht]
    have w₃ : (pullback.snd (𝒰.f i) (𝒰.f i') ≫ 𝒰.f i') ≫ g = r :=
      congrArg (· ≫ g) pullback.condition.symm
    exact (LinearMap.congr_fun (schemePull_comp _ rfl _ w₁ rfl) s).symm.trans
      ((LinearMap.congr_fun (schemePull_congr pullback.condition rfl w₃) s).trans
        (LinearMap.congr_fun (schemePull_comp _ rfl _ w₂ w₃) s))
  let a := 𝒰.glueMorphisms (fun i => lineMap (q i) (t i)) hc
  refine ⟨readLine g a, ?_⟩
  refine schemeForms_separated (g := g) (gU := q) 𝒰.f (fun _ => rfl) (fun i => ?_) (fun y => ?_)
    _ _ fun i => ?_
  · have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    infer_instance
  · obtain ⟨i, x, hx⟩ := 𝒰.exists_eq y
    exact ⟨i, x, hx⟩
  · rw [functionForms_pull, readLine_pull, 𝒰.ι_glueMorphisms, readLine_lineMap, ht]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, at finite precision. Relative forms of degree
zero on any scheme over an affine base are its global functions. -/
def functionFormsEquiv : schemeFunctions g ≃ₗ[k] schemeForms g 0 :=
  LinearEquiv.ofBijective (functionForms g)
    ⟨functionForms_injective g, functionForms_surjective g⟩

theorem functionFormsEquiv_apply (f : schemeFunctions g) :
    functionFormsEquiv g f = functionForms g f := by rfl

end Schemes

section Formal

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- Continuous functions on a formal scheme: compatible systems of functions on the reductions. -/
@[expose] def continuousFunctions (V : PadicFormalTarget P) :
    Subalgebra C (∀ n, schemeFunctions (levelBase V n)) where
  carrier := {f | ∀ n, functionsPull (V.step n) (step_levelBase V n) (f (n + 1)) = f n}
  add_mem' hs ht n := by rw [Pi.add_apply, map_add, hs n, ht n, Pi.add_apply]
  mul_mem' hs ht n := by rw [Pi.mul_apply, map_mul, hs n, ht n, Pi.mul_apply]
  algebraMap_mem' c n := AlgHom.commutes _ c

/-- Pullback of continuous functions. -/
@[expose] def continuousFunctionsPull {V W : PadicFormalTarget P} (f : V ⟶ W) :
    continuousFunctions W →ₐ[C] continuousFunctions V where
  toFun s := ⟨fun n => functionsPull (f.app n) (app_levelBase f n) (s.val n), fun n => by
    refine Eq.trans ?_ (congrArg (functionsPull (f.app n) (app_levelBase f n)) (s.property n))
    have e := (Scheme.Hom.comp_appTop (V.step n) (f.app (n + 1))).symm.trans
      ((congrArg Scheme.Hom.appTop (f.naturality n)).trans
        (Scheme.Hom.comp_appTop (f.app n) (W.step n)))
    exact ConcreteCategory.congr_hom e (s.val (n + 1))⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' c := Subtype.ext (funext fun _ => AlgHom.commutes _ c)

theorem continuousFunctionsPull_val {V W : PadicFormalTarget P} (f : V ⟶ W)
    (s : continuousFunctions W) (n : ℕ) : (continuousFunctionsPull f s).val n =
      functionsPull (f.app n) (app_levelBase f n) (s.val n) := by rfl

variable (V : PadicFormalTarget P)

private def zeroMap : continuousFunctions V →ₗ[C] continuousForms V 0 where
  toFun f := ⟨fun n => functionForms (levelBase V n) (f.val n), fun n =>
    (functionForms_pull (V.step n) (step_levelBase V n) (f.val (n + 1))).trans
      (congrArg (functionForms (levelBase V n)) (f.property n))⟩
  map_add' f f' := Subtype.ext (funext fun n =>
    map_add (functionForms (levelBase V n)) (f.val n) (f'.val n))
  map_smul' c f := Subtype.ext (funext fun n =>
    map_smul (functionForms (levelBase V n)) c (f.val n))

private theorem zeroMap_bijective : Function.Bijective (zeroMap V) := by
  constructor
  · intro f f' h
    exact Subtype.ext (funext fun n => functionForms_injective (levelBase V n)
      (congrArg (fun s : continuousForms V 0 => s.val n) h))
  · intro s
    choose f hf using fun n => functionForms_surjective (levelBase V n) (s.val n)
    refine ⟨⟨f, fun n => functionForms_injective (levelBase V n) ?_⟩, Subtype.ext (funext hf)⟩
    rw [← functionForms_pull, hf, hf]
    exact continuousForms_step s n

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. Continuous forms of degree zero on any formal
scheme are its continuous functions. -/
def continuousZeroEquiv : continuousFunctions V ≃ₗ[C] continuousForms V 0 :=
  LinearEquiv.ofBijective (zeroMap V) (zeroMap_bijective V)

theorem continuousZeroEquiv_val (f : continuousFunctions V) (n : ℕ)
    (x : AffinePoint (levelBase V n)) :
    ((continuousZeroEquiv V f).val n).val x = zeroForm C x.ring (pointEval x (f.val n)) := by rfl

variable {V} in
/-- The identification of degree zero commutes with pullback. -/
theorem continuousZeroEquiv_pull {W : PadicFormalTarget P} (h : V ⟶ W) (f : continuousFunctions W) :
    continuousPull h 0 (continuousZeroEquiv W f) =
      continuousZeroEquiv V (continuousFunctionsPull h f) :=
  Subtype.ext (funext fun n => functionForms_pull (h.app n) (app_levelBase h n) (f.val n))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. In degree zero the exterior differential is
`f ↦ df` at every precision and on every affine scheme over the reduction. -/
theorem continuousDifferential_zero (f : continuousFunctions V) (n : ℕ)
    (x : AffinePoint (levelBase V n)) :
    ((continuousDifferential 0 V (continuousZeroEquiv V f)).val n).val x =
      exteriorPower.ιMulti x.ring 1
        (fun _ => KaehlerDifferential.D C x.ring (pointEval x (f.val n))) :=
  zeroForm_differential (k := C) (pointEval x (f.val n))

variable {Y : PadicFormalTarget P}

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The sections of `Ω̂^0` on any formal étale
chart are the continuous functions on it. -/
def omegaHatZero (V : FormalEt Y) :
    continuousFunctions V.obj ≃ₗ[C] (omegaHat Y 0).obj.obj (op V) := continuousZeroEquiv V.obj

theorem omegaHatZero_apply (V : FormalEt Y) (f : continuousFunctions V.obj) :
    omegaHatZero V f = continuousZeroEquiv V.obj f := by rfl

/-- Restriction in degree zero is restriction of functions. -/
theorem omegaHatZero_map {V W : FormalEt Y} (h : V ⟶ W) (f : continuousFunctions W.obj) :
    (omegaHat Y 0).obj.map h.op (omegaHatZero W f) =
      omegaHatZero V (continuousFunctionsPull h.left f) := continuousZeroEquiv_pull h.left f

/-- On an affine presentation the function `f` gives `f_n` in `⋀^0`. -/
theorem omegaHatZero_eval (V : FormalEt Y) (a : AffinePresentation V.obj)
    (f : continuousFunctions V.obj) (n : ℕ) :
    (omegaHatEval 0 V a (omegaHatZero V f)).val n =
      zeroForm C (a.point n).ring (pointEval (a.point n) (f.val n)) :=
  (omegaHatEval_val 0 V a (continuousZeroEquiv V.obj f) n).trans
    (continuousZeroEquiv_val V.obj f n (a.point n))

/-- On an affine presentation the differential of `f` is `d f_n` at precision `p^(n+1)`. -/
theorem omegaHatZero_differential (V : FormalEt Y) (a : AffinePresentation V.obj)
    (f : continuousFunctions V.obj) (n : ℕ) :
    (omegaHatEval 1 V a ((omegaD 0 Y).hom.app (op V) (omegaHatZero V f))).val n =
      exteriorPower.ιMulti (a.point n).ring 1 (fun _ =>
        KaehlerDifferential.D C (a.point n).ring (pointEval (a.point n) (f.val n))) :=
  (omegaHatEval_val 1 V a (continuousDifferential 0 V.obj (continuousZeroEquiv V.obj f)) n).trans
    (continuousDifferential_zero V.obj f n (a.point n))

end Formal

end Masullo.Foundations.PrismaticSite.ContinuousForms
