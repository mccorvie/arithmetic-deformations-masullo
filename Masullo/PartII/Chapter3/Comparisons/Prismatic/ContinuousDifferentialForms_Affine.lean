module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Completion
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Continuous forms on affine formal charts

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385).

An affine presentation of a formal scheme consists of algebras `T_n` over the residue ring with
`Spec T_n ≅ V_n`, and algebra maps `T_{n+1} → T_n` which present the transitions. It exists when
every reduction is affine. The sections of `omegaHat` are then the compatible systems
`ω_n ∈ ⋀^j Ω_{T_n/C}`, and `Ω_{T_n/C}` is also the module of differentials over `C/p^(n+1)`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateCup

universe u

section Functions

variable {k : Type u} [CommRing k] {W W' W'' : Scheme.{u}}

/-- The algebra of global functions of a scheme over an affine base. -/
@[expose] def schemeFunctions (g : W ⟶ Spec (CommRingCat.of k)) : CommAlgCat.{u} k :=
  letI := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop).hom.toAlgebra
  CommAlgCat.of k Γ(W, ⊤)

/-- Pullback of functions along a map of schemes over the base. -/
@[expose] def functionsPull {g : W ⟶ Spec (CommRingCat.of k)} {g' : W' ⟶ Spec (CommRingCat.of k)}
    (h : W' ⟶ W) (w : h ≫ g = g') : schemeFunctions g →ₐ[k] schemeFunctions g' :=
  { h.appTop.hom with
    commutes' := fun r => by
      have e : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop) ≫ h.appTop =
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g'.appTop := by
        rw [Category.assoc, ← Scheme.Hom.comp_appTop, w]
      exact ConcreteCategory.congr_hom e r }

theorem functionsPull_apply {g : W ⟶ Spec (CommRingCat.of k)} {g' : W' ⟶ Spec (CommRingCat.of k)}
    (h : W' ⟶ W) (w : h ≫ g = g') (f : Γ(W, ⊤)) :
    functionsPull h w f = h.appTop.hom f := by rfl

/-- The value of a function on an affine scheme over `W`. -/
@[expose] def pointEval {g : W ⟶ Spec (CommRingCat.of k)} (x : AffinePoint g) :
    schemeFunctions g →ₐ[k] x.ring :=
  { (x.map.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of x.ring)).hom).hom with
    commutes' := fun r => by
      have e : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop) ≫ x.map.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of x.ring)).hom =
          CommRingCat.ofHom (algebraMap k x.ring) := by
        rw [Category.assoc, ← Category.assoc g.appTop, ← Scheme.Hom.comp_appTop, x.w, specBase,
          Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
      exact ConcreteCategory.congr_hom e r }

/-- The map of spectra given by evaluation is the canonical map to the affine hull. -/
theorem specMap_pointEval {g : W ⟶ Spec (CommRingCat.of k)} (x : AffinePoint g) :
    specMap (pointEval x) = x.map ≫ W.toSpecΓ := by
  change Spec.map (x.map.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of x.ring)).hom) = _
  rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]

theorem toSpecΓ_specBase (g : W ⟶ Spec (CommRingCat.of k)) :
    W.toSpecΓ ≫ specBase (schemeFunctions g) = g := by
  change W.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop) = g
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- The canonical presentation of an affine scheme over the base. -/
@[expose] def functionPoint (g : W ⟶ Spec (CommRingCat.of k)) [IsAffine W] : AffinePoint g :=
  ⟨schemeFunctions g, W.isoSpec.inv, (Iso.inv_comp_eq W.isoSpec).mpr (toSpecΓ_specBase g).symm⟩

instance functionPoint_isIso (g : W ⟶ Spec (CommRingCat.of k)) [IsAffine W] :
    IsIso (functionPoint g).map := inferInstanceAs (IsIso W.isoSpec.inv)

end Functions

/-- A form on an affine scheme is determined by its value on one presentation. -/
theorem schemeForms_ext_point {k : Type u} [CommRing k] {W : Scheme.{u}}
    {g : W ⟶ Spec (CommRingCat.of k)} {j : ℕ} (x : AffinePoint g) [IsIso x.map]
    {s t : schemeForms g j} (h : s.val x = t.val x) : s = t :=
  (schemeFormsEval j x).injective
    ((schemeFormsEval_apply x s).trans (h.trans (schemeFormsEval_apply x t).symm))

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- An affine presentation of a formal scheme: algebras presenting the reductions, with algebra
maps presenting the transitions. -/
structure AffinePresentation (V : PadicFormalTarget P) where
  point : ∀ n, AffinePoint (levelBase V n)
  iso : ∀ n, IsIso (point n).map
  step : ∀ n, (point (n + 1)).ring →ₐ[C] (point n).ring
  step_w : ∀ n, specMap (step n) ≫ (point (n + 1)).map = (point n).map ≫ V.step n

namespace AffinePresentation

variable {V W : PadicFormalTarget P} (a : AffinePresentation V) (b : AffinePresentation W) (j : ℕ)

/-- Global functions present a formal scheme whose reductions are affine. -/
@[expose] def ofAffine (V : PadicFormalTarget P) (h : ∀ n, IsAffine (V.level n)) :
    AffinePresentation V where
  point n := functionPoint (levelBase V n)
  iso _ := functionPoint_isIso _
  step n := functionsPull (V.step n) (step_levelBase V n)
  step_w n := Scheme.isoSpec_inv_naturality (V.step n)

/-- Compatible systems of relative forms on the algebras of a presentation. -/
@[expose] def forms : Submodule C
    (∀ n, ⋀[(a.point n).ring]^j (KaehlerDifferential C (a.point n).ring)) where
  carrier := {s | ∀ n, pullForms (a.step n) j (s (n + 1)) = s n}
  add_mem' hs ht n := by rw [Pi.add_apply, map_add, hs n, ht n, Pi.add_apply]
  zero_mem' n := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  smul_mem' c s hs n := by rw [Pi.smul_apply, map_smul, hs n, Pi.smul_apply]

/-- Transition of forms, read on the presentation. -/
theorem levelStep_point (n : ℕ) (s : levelForms V j (n + 1)) :
    (levelStep V j n s).val (a.point n) = pullForms (a.step n) j (s.val (a.point (n + 1))) :=
  (schemeForms_map s (y := (a.point n).push (V.step n) (step_levelBase V n)) (a.step n)
    (a.step_w n)).symm

private def evalMap : continuousForms V j →ₗ[C] a.forms j where
  toFun s := ⟨fun n => (s.val n).val (a.point n), fun n =>
    (a.levelStep_point j n (s.val (n + 1))).symm.trans
      (congrArg (fun t : levelForms V j n => t.val (a.point n)) (continuousForms_step s n))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalMap_bijective : Function.Bijective (a.evalMap j) := by
  have := a.iso
  constructor
  · intro s t h
    refine Subtype.ext (funext fun n => ?_)
    exact schemeForms_ext_point (a.point n) (congrArg (fun z : a.forms j => z.val n) h)
  · intro ω
    let s (n : ℕ) : levelForms V j n := (schemeFormsEval j (a.point n)).symm (ω.val n)
    have hs (n : ℕ) : (s n).val (a.point n) = ω.val n :=
      (schemeFormsEval_apply (a.point n) (s n)).symm.trans
        ((schemeFormsEval j (a.point n)).apply_symm_apply (ω.val n))
    refine ⟨⟨s, fun n => schemeForms_ext_point (a.point n) ?_⟩,
      Subtype.ext (funext hs)⟩
    exact ((a.levelStep_point j n (s (n + 1))).trans
      ((congrArg _ (hs (n + 1))).trans (ω.property n))).trans (hs n).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The sections of `Ω̂^j` on an affine formal
chart are the compatible systems of relative `j`-forms on the algebras of its reductions. -/
def eval : continuousForms V j ≃ₗ[C] a.forms j :=
  LinearEquiv.ofBijective (a.evalMap j) (a.evalMap_bijective j)

theorem eval_val (s : continuousForms V j) (n : ℕ) :
    (a.eval j s).val n = (s.val n).val (a.point n) := by rfl

/-- A map of formal schemes is presented by algebra maps at every precision. -/
theorem exists_algebraMaps (f : V ⟶ W) : ∃ φ : ∀ n, (b.point n).ring →ₐ[C] (a.point n).ring,
    ∀ n, specMap (φ n) ≫ (b.point n).map = (a.point n).map ≫ f.app n := by
  have := b.iso
  have h (n : ℕ) := exists_specMap (T := (b.point n).ring) (E := (a.point n).ring)
    ((a.point n).map ≫ f.app n ≫ inv (b.point n).map) (by
      rw [← (b.point n).w, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, app_levelBase,
        (a.point n).w])
  choose φ hφ using h
  refine ⟨φ, fun n => ?_⟩
  rw [hφ, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The algebra maps which present a map of formal schemes are unique. -/
theorem algebraMaps_unique (f : V ⟶ W) (n : ℕ) (φ ψ : (b.point n).ring →ₐ[C] (a.point n).ring)
    (hφ : specMap φ ≫ (b.point n).map = (a.point n).map ≫ f.app n)
    (hψ : specMap ψ ≫ (b.point n).map = (a.point n).map ≫ f.app n) : φ = ψ := by
  have := b.iso n
  exact specMap_injective ((cancel_mono (b.point n).map).mp (hφ.trans hψ.symm))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. Restriction of continuous forms between
affine formal charts is pullback along the algebra maps of the reductions. -/
theorem eval_pull (f : V ⟶ W) (n : ℕ) (φ : (b.point n).ring →ₐ[C] (a.point n).ring)
    (h : specMap φ ≫ (b.point n).map = (a.point n).map ≫ f.app n) (s : continuousForms W j) :
    (a.eval j (continuousPull f j s)).val n = pullForms φ j ((b.eval j s).val n) :=
  (schemeForms_map (s.val n) (x := b.point n)
    (y := (a.point n).push (f.app n) (app_levelBase f n)) φ h).symm

/-- The differential on an affine chart is the de Rham differential at every precision. -/
theorem eval_differential (s : continuousForms V j) (n : ℕ) :
    (a.eval (j + 1) (continuousDifferential j V s)).val n =
      KaehlerDifferential.deRhamDifferential j ((a.eval j s).val n) := by rfl

section Quotient

variable (n : ℕ)

private theorem exists_quotient : ∃ q : (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1)) →+* (a.point n).ring,
    Spec.map (CommRingCat.ofHom q) = (a.point n).map ≫ V.proj n :=
  ⟨(Spec.preimage ((a.point n).map ≫ V.proj n)).hom, Spec.map_preimage _⟩

/-- The structure of an algebra over `C/p^(n+1)` given by the structure map of the reduction. -/
def quotientMap : (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1)) →+* (a.point n).ring :=
  (a.exists_quotient n).choose

theorem specMap_quotientMap :
    Spec.map (CommRingCat.ofHom (a.quotientMap n)) = (a.point n).map ≫ V.proj n :=
  (a.exists_quotient n).choose_spec

theorem quotientMap_mk (c : C) :
    a.quotientMap n (Ideal.Quotient.mk _ c) = algebraMap C (a.point n).ring c := by
  have e : CommRingCat.ofHom (Ideal.Quotient.mk ((Ideal.span {(p : C)}) ^ (n + 1))) ≫
      CommRingCat.ofHom (a.quotientMap n) = CommRingCat.ofHom (algebraMap C (a.point n).ring) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ?_
    rw [specMap_quotientMap]
    exact (Category.assoc _ _ _).trans (a.point n).w
  exact ConcreteCategory.congr_hom e c

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. Forms on a reduction relative to the residue
ring are forms relative to its quotient by `p^(n+1)`. -/
def formsQuotientEquiv :
    letI := (a.quotientMap n).toAlgebra
    ⋀[(a.point n).ring]^j (KaehlerDifferential C (a.point n).ring) ≃ₗ[(a.point n).ring]
      ⋀[(a.point n).ring]^j (KaehlerDifferential (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1))
        (a.point n).ring) :=
  letI := (a.quotientMap n).toAlgebra
  have : IsScalarTower C (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1)) (a.point n).ring :=
    IsScalarTower.of_algebraMap_eq fun c => (a.quotientMap_mk n c).symm
  formsBaseEquiv j Ideal.Quotient.mk_surjective

theorem formsQuotientEquiv_ιMulti (v : Fin j → (a.point n).ring) :
    letI := (a.quotientMap n).toAlgebra
    a.formsQuotientEquiv j n
        (exteriorPower.ιMulti _ j (fun i => KaehlerDifferential.D C (a.point n).ring (v i))) =
      exteriorPower.ιMulti _ j (fun i =>
        KaehlerDifferential.D (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1)) (a.point n).ring (v i)) := by
  let := (a.quotientMap n).toAlgebra
  have : IsScalarTower C (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1)) (a.point n).ring :=
    IsScalarTower.of_algebraMap_eq fun c => (a.quotientMap_mk n c).symm
  exact formsBaseEquiv_ιMulti j Ideal.Quotient.mk_surjective v

end Quotient

end AffinePresentation

section Charts

variable {Y : PadicFormalTarget P} (j : ℕ)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The sections of the sheaf `Ω̂^j` on an affine
formal étale chart. -/
def omegaHatEval (V : FormalEt Y) (a : AffinePresentation V.obj) :
    (omegaHat Y j).obj.obj (op V) ≃ₗ[C] a.forms j := a.eval j

theorem omegaHatEval_val (V : FormalEt Y) (a : AffinePresentation V.obj)
    (s : continuousForms V.obj j) (n : ℕ) :
    (omegaHatEval j V a s).val n = (s.val n).val (a.point n) := by rfl

/-- Restriction in `Ω̂^j` between affine formal étale charts. -/
theorem omegaHatEval_map {V W : FormalEt Y} (f : V ⟶ W) (a : AffinePresentation V.obj)
    (b : AffinePresentation W.obj) (n : ℕ) (φ : (b.point n).ring →ₐ[C] (a.point n).ring)
    (h : specMap φ ≫ (b.point n).map = (a.point n).map ≫ f.left.app n)
    (s : (omegaHat Y j).obj.obj (op W)) :
    (omegaHatEval j V a ((omegaHat Y j).obj.map f.op s)).val n =
      pullForms φ j ((omegaHatEval j W b s).val n) :=
  a.eval_pull b j f.left n φ h s

/-- The differential of `Ω̂^•` on an affine formal étale chart. -/
theorem omegaHatEval_differential (V : FormalEt Y) (a : AffinePresentation V.obj)
    (s : (omegaHat Y j).obj.obj (op V)) (n : ℕ) :
    (omegaHatEval (j + 1) V a ((omegaD j Y).hom.app (op V) s)).val n =
      KaehlerDifferential.deRhamDifferential j ((omegaHatEval j V a s).val n) := by rfl

end Charts

end Masullo.Foundations.PrismaticSite.ContinuousForms
