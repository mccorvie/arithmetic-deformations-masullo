module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Algebra
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Schemes_Imports

/-!
# Relative differential forms on schemes over an affine base

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385).

A relative `j`-form on a scheme `W` over `Spec k` is a compatible family of elements of
`⋀^j Ω_{T/k}`, one for each map `Spec T ⟶ W` over `k`. Pullback is composition, so it is
functorial for all maps of schemes over `k`. On an affine scheme the family is determined by its
value on the identity (`schemeFormsEval`), and `schemeForms_glue` is étale descent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Masullo.ADIV.PrimeComparison.HodgeTateCup

universe u

variable {k : Type u} [CommRing k]

/-- The structure map of the spectrum of an algebra. -/
@[expose] def specBase (T : CommAlgCat.{u} k) : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k T))

/-- The map of spectra of an algebra map. -/
@[expose] def specMap {T E : Type u} [CommRing T] [CommRing E] [Algebra k T] [Algebra k E]
    (φ : T →ₐ[k] E) : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of T) :=
  Spec.map (CommRingCat.ofHom φ.toRingHom)

theorem specMap_id (T : CommAlgCat.{u} k) : specMap (AlgHom.id k T) = 𝟙 _ := Spec.map_id _

theorem specMap_comp {T E L : Type u} [CommRing T] [CommRing E] [CommRing L] [Algebra k T]
    [Algebra k E] [Algebra k L] (φ : T →ₐ[k] E) (ψ : E →ₐ[k] L) :
    specMap (ψ.comp φ) = specMap ψ ≫ specMap φ :=
  Spec.map_comp (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom)

theorem specMap_base {T E : CommAlgCat.{u} k} (φ : T →ₐ[k] E) :
    specMap φ ≫ specBase T = specBase E := by
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  ext a
  exact φ.commutes a

theorem specMap_injective {T E : CommAlgCat.{u} k} {φ ψ : T →ₐ[k] E}
    (h : specMap φ = specMap ψ) : φ = ψ :=
  AlgHom.ext fun x => ConcreteCategory.congr_hom (Spec.map_injective h) x

/-- Maps of affine schemes over the base come from algebra maps. -/
theorem exists_specMap {T E : CommAlgCat.{u} k}
    (a : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of T)) (h : a ≫ specBase T = specBase E) :
    ∃ φ : T →ₐ[k] E, specMap φ = a := by
  have e : CommRingCat.ofHom (algebraMap k T) ≫ Spec.preimage a =
      CommRingCat.ofHom (algebraMap k E) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact h
  exact ⟨{ (Spec.preimage a).hom with commutes' := fun r => ConcreteCategory.congr_hom e r },
    Spec.map_preimage a⟩

variable {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of k)) (j : ℕ)

/-- A map from the spectrum of a `k`-algebra to a scheme over `k`. -/
structure AffinePoint where
  ring : CommAlgCat.{u} k
  map : Spec (CommRingCat.of ring) ⟶ W
  w : map ≫ g = specBase ring

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, at finite precision. Relative `j`-forms on
a scheme over `k`, as compatible families of elements of `⋀^j Ω_{T/k}` on affine schemes
over `W`. -/
@[expose] def schemeForms :
    Submodule k (∀ x : AffinePoint g, ⋀[x.ring]^j (KaehlerDifferential k x.ring)) where
  carrier := {s | ∀ (x y : AffinePoint g) (φ : x.ring →ₐ[k] y.ring),
    specMap φ ≫ x.map = y.map → pullForms φ j (s x) = s y}
  add_mem' hs ht x y φ h := by
    rw [Pi.add_apply, map_add, hs x y φ h, ht x y φ h, Pi.add_apply]
  zero_mem' x y φ h := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  smul_mem' c s hs x y φ h := by
    rw [Pi.smul_apply, map_smul, hs x y φ h, Pi.smul_apply]

variable {g j}

/-- The value of a form on an affine scheme over `W`. -/
theorem schemeForms_map (s : schemeForms g j) {x y : AffinePoint g} (φ : x.ring →ₐ[k] y.ring)
    (h : specMap φ ≫ x.map = y.map) : pullForms φ j (s.val x) = s.val y :=
  s.property x y φ h

theorem schemeForms_congr (s : schemeForms g j) {T : CommAlgCat.{u} k}
    {a b : Spec (CommRingCat.of T) ⟶ W} (h : a = b) (ha : a ≫ g = specBase T)
    (hb : b ≫ g = specBase T) : s.val ⟨T, a, ha⟩ = s.val ⟨T, b, hb⟩ := by
  subst h
  rfl

section Pull

variable {W' W'' : Scheme.{u}} {g' : W' ⟶ Spec (CommRingCat.of k)}
  {g'' : W'' ⟶ Spec (CommRingCat.of k)}

/-- Compose an affine scheme over `W'` with a map to `W`. -/
@[expose] def AffinePoint.push (h : W' ⟶ W) (w : h ≫ g = g') (x : AffinePoint g') :
    AffinePoint g :=
  ⟨x.ring, x.map ≫ h, by rw [Category.assoc, w, x.w]⟩

variable (j) in
/-- Pullback of relative forms along a map of schemes over `k`. -/
@[expose] def schemePull (h : W' ⟶ W) (w : h ≫ g = g') : schemeForms g j →ₗ[k] schemeForms g' j where
  toFun s := ⟨fun x => s.val (x.push h w), fun x y φ e =>
    schemeForms_map s (x := x.push h w) (y := y.push h w) φ (by
      change specMap φ ≫ x.map ≫ h = y.map ≫ h
      rw [← e, Category.assoc])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem schemePull_val (h : W' ⟶ W) (w : h ≫ g = g') (s : schemeForms g j) (x : AffinePoint g') :
    (schemePull j h w s).val x = s.val (x.push h w) := by rfl

theorem schemePull_congr {h h' : W' ⟶ W} (e : h = h') (w : h ≫ g = g') (w' : h' ≫ g = g') :
    schemePull j h w = schemePull j h' w' := by
  subst e
  rfl

theorem schemePull_id : schemePull j (𝟙 W) (Category.id_comp g) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  exact schemeForms_congr s (Category.comp_id x.map) _ x.w

theorem schemePull_comp (h : W' ⟶ W) (w : h ≫ g = g') (h' : W'' ⟶ W') (w' : h' ≫ g' = g'')
    (w'' : (h' ≫ h) ≫ g = g'') :
    schemePull j (h' ≫ h) w'' = (schemePull j h' w').comp (schemePull j h w) := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  exact schemeForms_congr s (Category.assoc x.map h' h).symm _ _

end Pull

section Affine

/-- Two forms agree when they agree on one affine presentation. -/
private theorem eval_injective (x : AffinePoint g) [IsIso x.map] (s t : schemeForms g j)
    (h : s.val x = t.val x) : s = t := by
  apply Subtype.ext
  funext y
  obtain ⟨φ, hφ⟩ := exists_specMap (T := x.ring) (E := y.ring) (y.map ≫ inv x.map) (by
    rw [← x.w, Category.assoc, IsIso.inv_hom_id_assoc, y.w])
  have e : specMap φ ≫ x.map = y.map := by rw [hφ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← schemeForms_map s φ e, ← schemeForms_map t φ e, h]

private theorem eval_surjective (x : AffinePoint g) [IsIso x.map]
    (ω : ⋀[x.ring]^j (KaehlerDifferential k x.ring)) : ∃ s : schemeForms g j, s.val x = ω := by
  have hφ (y : AffinePoint g) := exists_specMap (T := x.ring) (E := y.ring) (y.map ≫ inv x.map) (by
    rw [← x.w, Category.assoc, IsIso.inv_hom_id_assoc, y.w])
  choose φ hφ using hφ
  refine ⟨⟨fun y => pullForms (φ y) j ω, fun y z ψ e => ?_⟩, ?_⟩
  · have : φ z = ψ.comp (φ y) := by
      apply specMap_injective
      rw [specMap_comp, hφ, hφ, ← e, Category.assoc]
    change pullForms ψ j (pullForms (φ y) j ω) = pullForms (φ z) j ω
    rw [this, pullForms_comp]
    rfl
  · have : φ x = AlgHom.id k x.ring := by
      apply specMap_injective
      rw [hφ, IsIso.hom_inv_id, specMap_id]
    change pullForms (φ x) j ω = ω
    rw [this, pullForms_id]
    rfl

variable (j) in
/-- Relative forms on an affine scheme, read on a presentation `Spec T ≅ W`. -/
def schemeFormsEval (x : AffinePoint g) [IsIso x.map] :
    schemeForms g j ≃ₗ[k] ⋀[x.ring]^j (KaehlerDifferential k x.ring) :=
  LinearEquiv.ofBijective ((LinearMap.proj x).comp (schemeForms g j).subtype)
    ⟨fun s t h => eval_injective x s t h, eval_surjective x⟩

theorem schemeFormsEval_apply (x : AffinePoint g) [IsIso x.map] (s : schemeForms g j) :
    schemeFormsEval j x s = s.val x := by rfl

end Affine

section Descent

/-- Refine a jointly surjective étale family over an affine scheme by a finite affine family. -/
private theorem refine_cover {κ : Type*} {Y : Scheme.{u}} {U : κ → Scheme.{u}} (h : ∀ i, U i ⟶ Y)
    (he : ∀ i, Etale (h i)) (hs : ∀ y : Y, ∃ i u, h i u = y) (T : CommAlgCat.{u} k)
    (a : Spec (CommRingCat.of T) ⟶ Y) :
    ∃ (ι : Type u) (_ : Finite ι) (E : ι → CommAlgCat.{u} k) (φ : ∀ c, T →ₐ[k] E c) (i : ι → κ)
      (b : ∀ c, Spec (CommRingCat.of (E c)) ⟶ U (i c)),
      JointlyEtale φ ∧ ∀ c, b c ≫ h (i c) = specMap (φ c) ≫ a := by
  have loc (t : Spec (CommRingCat.of T)) : ∃ (E : CommAlgCat.{u} k) (φ : T →ₐ[k] E) (i : κ)
      (b : Spec (CommRingCat.of E) ⟶ U i), Etale (specMap φ) ∧ b ≫ h i = specMap φ ≫ a ∧
        t ∈ Set.range (specMap φ) := by
    obtain ⟨i, v, hv⟩ := hs (a t)
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback t v hv.symm
    have := he i
    let Q := pullback a (h i)
    obtain ⟨m, y, hy⟩ := Q.affineOpenCover.openCover.exists_eq z
    let q : Spec (Q.affineOpenCover.X m) ⟶ Q := Q.affineOpenCover.f m
    let r := Spec.preimage (q ≫ pullback.fst a (h i))
    let := (r.hom.comp (algebraMap k T)).toAlgebra
    let ψ : T →ₐ[k] Q.affineOpenCover.X m := { r.hom with commutes' := fun _ => rfl }
    have hψ : specMap ψ = q ≫ pullback.fst a (h i) := Spec.map_preimage _
    refine ⟨CommAlgCat.of k (Q.affineOpenCover.X m), ψ, i, q ≫ pullback.snd a (h i), ?_, ?_, y, ?_⟩
    · have : IsOpenImmersion q := Q.affineOpenCover.map_prop m
      have : Etale (pullback.fst a (h i)) := inferInstance
      exact hψ ▸ (inferInstance : Etale (q ≫ pullback.fst a (h i)))
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ a) hψ.symm
    · refine (congrArg (fun f : Spec _ ⟶ Spec _ => f y) hψ).trans ?_
      exact (Scheme.Hom.comp_apply q (pullback.fst a (h i)) y).trans ((congrArg _ hy).trans hz)
  choose E φ i b h₁ h₂ h₃ using loc
  have ho (t) : IsOpen (Set.range (specMap (φ t))) := by
    have := h₁ t
    exact (specMap (φ t)).isOpenMap.isOpen_range
  obtain ⟨s, hs'⟩ := isCompact_univ.elim_finite_subcover (fun t => Set.range (specMap (φ t))) ho
    (fun t _ => Set.mem_iUnion.mpr ⟨t, h₃ t⟩)
  refine ⟨s, inferInstance, fun c => E c, fun c => φ c, fun c => i c, fun c => b c,
    ⟨fun c => ?_, fun x => ?_⟩, fun c => h₂ c⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp (h₁ c)
  · obtain ⟨c, hc, y, hy⟩ := Set.mem_iUnion₂.mp (hs' (Set.mem_univ (x : Spec (CommRingCat.of T))))
    exact ⟨⟨c, hc⟩, y, hy⟩

variable {κ : Type*} {U : κ → Scheme.{u}} {gU : ∀ i, U i ⟶ Spec (CommRingCat.of k)}
  (h : ∀ i, U i ⟶ W)

/-- A form on the affine scheme `x` which restricts to the given local forms. -/
private def Restricts (s : ∀ i, schemeForms (gU i) j) (x : AffinePoint g)
    (ω : ⋀[x.ring]^j (KaehlerDifferential k x.ring)) : Prop :=
  ∀ (i : κ) (y : AffinePoint (gU i)) (φ : x.ring →ₐ[k] y.ring),
    y.map ≫ h i = specMap φ ≫ x.map → pullForms φ j ω = (s i).val y

private theorem restricts_unique (he : ∀ i, Etale (h i)) (hs : ∀ y : W, ∃ i u, h i u = y)
    (w : ∀ i, h i ≫ g = gU i) (s : ∀ i, schemeForms (gU i) j) (x : AffinePoint g)
    (ω η : ⋀[x.ring]^j (KaehlerDifferential k x.ring)) (hω : Restricts h s x ω)
    (hη : Restricts h s x η) : ω = η := by
  obtain ⟨ι, _, E, φ, i, b, hφ, hb⟩ := refine_cover h he hs x.ring x.map
  apply forms_separated j φ hφ
  intro c
  have hy : b c ≫ gU (i c) = specBase (E c) := by
    rw [← w, ← Category.assoc, hb, Category.assoc, x.w, specMap_base]
  exact (hω (i c) ⟨E c, b c, hy⟩ (φ c) (hb c)).trans (hη (i c) ⟨E c, b c, hy⟩ (φ c) (hb c)).symm

private theorem restricts_exists (he : ∀ i, Etale (h i)) (hs : ∀ y : W, ∃ i u, h i u = y)
    (w : ∀ i, h i ≫ g = gU i) (s : ∀ i, schemeForms (gU i) j)
    (hc : ∀ (i i' : κ) (T : CommAlgCat.{u} k) (a : Spec (CommRingCat.of T) ⟶ U i)
      (b : Spec (CommRingCat.of T) ⟶ U i') (ha : a ≫ gU i = specBase T)
      (hb : b ≫ gU i' = specBase T), a ≫ h i = b ≫ h i' →
        (s i).val ⟨T, a, ha⟩ = (s i').val ⟨T, b, hb⟩) (x : AffinePoint g) :
    ∃ ω, Restricts h s x ω := by
  obtain ⟨ι, _, E, φ, i, b, hφ, hb⟩ := refine_cover h he hs x.ring x.map
  have hy (c : ι) : b c ≫ gU (i c) = specBase (E c) := by
    rw [← w, ← Category.assoc, hb, Category.assoc, x.w, specMap_base]
  obtain ⟨ω, hω⟩ := forms_glue j φ hφ (fun c => (s (i c)).val ⟨E c, b c, hy c⟩) (by
    intro c c' L _ _ p q e
    let L' := CommAlgCat.of k L
    have hp : (specMap p ≫ b c) ≫ gU (i c) = specBase L' := by
      rw [Category.assoc, hy]
      exact specMap_base (E := L') p
    have hq : (specMap q ≫ b c') ≫ gU (i c') = specBase L' := by
      rw [Category.assoc, hy]
      exact specMap_base (E := L') q
    rw [schemeForms_map (s (i c)) (x := ⟨E c, b c, hy c⟩) (y := ⟨L', specMap p ≫ b c, hp⟩) p rfl,
      schemeForms_map (s (i c')) (x := ⟨E c', b c', hy c'⟩) (y := ⟨L', specMap q ≫ b c', hq⟩) q rfl]
    apply hc
    rw [Category.assoc, Category.assoc, hb, hb, ← Category.assoc, ← Category.assoc,
      ← specMap_comp, ← specMap_comp, e])
  refine ⟨ω, fun i₀ y ψ hψ => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : Spec (CommRingCat.of y.ring) ⟶ Spec (CommRingCat.of x.ring),
      t = specMap ψ := ⟨_, rfl⟩
  obtain ⟨ι', _, E', φ', d, b', hφ', hb'⟩ := refine_cover (fun c => specMap (φ c))
    (fun c => (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (hφ.1 c))
    (fun z => hφ.2 z) y.ring t
  apply forms_separated j φ' hφ'
  intro m
  have hbm : b' m ≫ specBase (E (d m)) = specBase (E' m) := by
    rw [← specMap_base (φ (d m)), ← Category.assoc, hb', Category.assoc, ht, specMap_base,
      specMap_base]
  obtain ⟨θ, hθ⟩ := exists_specMap (T := E (d m)) (E := E' m) (b' m) hbm
  have hcomp : (φ' m).comp ψ = θ.comp (φ (d m)) := by
    apply specMap_injective (T := x.ring) (E := E' m)
    rw [specMap_comp, specMap_comp, hθ, hb', ht]
  have h₁ : pullForms (φ' m) j (pullForms ψ j ω) = pullForms θ j (pullForms (φ (d m)) j ω) := by
    have := congrArg (fun f => pullForms f j ω) hcomp
    rwa [pullForms_comp, pullForms_comp] at this
  have ha₁ : (specMap θ ≫ b (d m)) ≫ gU (i (d m)) = specBase (E' m) := by
    rw [Category.assoc, hy, specMap_base]
  have ha₂ : (specMap (φ' m) ≫ y.map) ≫ gU i₀ = specBase (E' m) := by
    rw [Category.assoc, y.w, specMap_base]
  rw [h₁, hω, schemeForms_map (s (i (d m))) (x := ⟨E (d m), b (d m), hy (d m)⟩)
      (y := ⟨E' m, specMap θ ≫ b (d m), ha₁⟩) θ rfl,
    schemeForms_map (s i₀) (x := y) (y := ⟨E' m, specMap (φ' m) ≫ y.map, ha₂⟩) (φ' m) rfl]
  apply hc
  rw [Category.assoc, Category.assoc, hb, hψ, ← Category.assoc, ← Category.assoc, ← specMap_comp,
    ← specMap_comp, hcomp]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, at finite precision. Étale descent for
relative differential forms. Compatibility of the local forms is tested on affine schemes over two
members of the family. There is no finiteness hypothesis on the schemes or on the family. -/
theorem schemeForms_glue (w : ∀ i, h i ≫ g = gU i)
    (he : ∀ i, Etale (h i)) (hs : ∀ y : W, ∃ i u, h i u = y)
    (s : ∀ i, schemeForms (gU i) j)
    (hc : ∀ (i i' : κ) (T : CommAlgCat.{u} k) (a : Spec (CommRingCat.of T) ⟶ U i)
      (b : Spec (CommRingCat.of T) ⟶ U i') (ha : a ≫ gU i = specBase T)
      (hb : b ≫ gU i' = specBase T), a ≫ h i = b ≫ h i' →
        (s i).val ⟨T, a, ha⟩ = (s i').val ⟨T, b, hb⟩) :
    ∃! t : schemeForms g j, ∀ i, schemePull j (h i) (w i) t = s i := by
  choose ω hω using restricts_exists h he hs w s hc
  refine ⟨⟨ω, fun x y φ e => ?_⟩, fun i => ?_, fun t ht => ?_⟩
  · apply restricts_unique h he hs w s y _ _ _ (hω y)
    intro i z ψ hz
    rw [← hω x i z (ψ.comp φ) (by rw [hz, specMap_comp, Category.assoc, e]), pullForms_comp]
    rfl
  · apply Subtype.ext
    funext y
    have e : y.map ≫ h i = specMap (AlgHom.id k y.ring) ≫ y.map ≫ h i :=
      (Category.id_comp _).symm.trans (congrArg (· ≫ y.map ≫ h i) (specMap_id y.ring).symm)
    exact (LinearMap.congr_fun (pullForms_id (k := k) (R := y.ring) j) _).symm.trans
      (hω (y.push (h i) (w i)) i y (AlgHom.id k y.ring) e)
  · apply Subtype.ext
    funext x
    apply restricts_unique h he hs w s x _ _ _ (hω x)
    intro i y φ e
    rw [← ht i]
    exact schemeForms_map t (x := x) (y := y.push (h i) (w i)) φ e.symm

/-- Forms are determined by their pullbacks along a jointly surjective étale family. -/
theorem schemeForms_separated (w : ∀ i, h i ≫ g = gU i)
    (he : ∀ i, Etale (h i)) (hs : ∀ y : W, ∃ i u, h i u = y)
    (t t' : schemeForms g j)
    (e : ∀ i, schemePull j (h i) (w i) t = schemePull j (h i) (w i) t') : t = t' := by
  apply Subtype.ext
  funext x
  apply restricts_unique h he hs w (fun i => schemePull j (h i) (w i) t) x
  · intro i y φ e
    exact schemeForms_map t (x := x) (y := y.push (h i) (w i)) φ e.symm
  · intro i y φ e'
    exact (schemeForms_map t' (x := x) (y := y.push (h i) (w i)) φ e'.symm).trans
      (congrArg (fun r : schemeForms (gU i) j => r.val y) (e i).symm)

end Descent

end Masullo.Foundations.PrismaticSite.ContinuousForms
