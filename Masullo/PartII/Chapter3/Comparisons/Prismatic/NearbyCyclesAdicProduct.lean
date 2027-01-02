module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic
public import Mathlib.Algebra.Polynomial.Derivative
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtaleNormal
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtalePolynomial
import TauCeti.Algebra.Ring.Hom

/-!
# Pointed finite étale products

Complete, Theorem II.3.8.4.1, p. 211. After a rational change of the first
chart, take the base change of the original finite étale algebra and adjoin
a root there. The original integral algebra and the new root both map into
the integral model by integral closedness.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory Polynomial TensorProduct

universe u

section Generic

variable {R S B Ω V : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing Ω] [CommRing V]

private theorem tensor_point (b : R →+* B) (hb : b.Finite) (het : b.Etale) (i : R →+* S)
    (x : S →+* Ω) (y : B →+* Ω) (h : y.comp b = x.comp i) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T),
      Module.Finite S T ∧ Algebra.Etale S T ∧ ∃ (j : B →+* T) (z : T →+* Ω),
        j.comp b = (algebraMap S T).comp i ∧ z.comp (algebraMap S T) = x ∧ z.comp j = y := by
  let algB : Algebra R B := b.toAlgebra
  let algS : Algebra R S := i.toAlgebra
  let algΩ : Algebra R Ω := (x.comp i).toAlgebra
  have : Module.Finite R B := hb
  have : Algebra.Etale R B := het
  let f : S →ₐ[R] Ω := { x with commutes' := fun _ ↦ rfl }
  let g : B →ₐ[R] Ω := { y with commutes' := RingHom.congr_fun h }
  let z := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
  let j : B →ₐ[R] S ⊗[R] B := Algebra.TensorProduct.includeRight
  refine ⟨S ⊗[R] B, inferInstance, inferInstance, inferInstance, inferInstance,
    j.toRingHom, z.toRingHom, ?_, ?_, ?_⟩
  · exact Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft f g
      (fun _ _ ↦ Commute.all _ _))
  · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight' f g
      (fun _ _ ↦ Commute.all _ _))

private theorem generic_product (b : R →+* B) (hb : b.Finite) (het : b.Etale) (i : R →+* S)
    (x : S →+* Ω) (y : B →+* Ω) (h : y.comp b = x.comp i)
    (f : V →+* S) {H A L : V[X]} {s : V} (hm : H.Monic)
    (he : A * H + L * H.derivative = Polynomial.C s) (hs : IsUnit (f s))
    (w : Ω) (hw : H.eval₂ (x.comp f) w = 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra S E),
      Module.Finite S E ∧ Algebra.Etale S E ∧ ∃ (j : B →+* E) (φ : E →+* Ω) (r : E),
        j.comp b = (algebraMap S E).comp i ∧ φ.comp (algebraMap S E) = x ∧ φ.comp j = y ∧
        H.eval₂ ((algebraMap S E).comp f) r = 0 ∧ φ r = w := by
  obtain ⟨T, _, _, hf, ht, j, z, hj, hz, hy⟩ := tensor_point b hb het i x y h
  let a := (algebraMap S T).comp f
  let F := H.map a
  obtain ⟨hfin, hetale⟩ := finiteEtale_adjoinRoot_of_bezout a hm he (hs.map (algebraMap S T))
  have hr : F.eval₂ z w = 0 := by
    rw [show F = H.map a from rfl, eval₂_map, show z.comp a = x.comp f from
      congrArg (fun g : S →+* Ω ↦ g.comp f) hz]
    exact hw
  let t := AdjoinRoot.of F
  let φ := AdjoinRoot.lift z w hr
  have hφ : φ.comp t = z := AdjoinRoot.lift_comp_of hr
  have hE : algebraMap S (AdjoinRoot F) = t.comp (algebraMap S T) :=
    AdjoinRoot.algebraMap_eq' S F
  refine ⟨AdjoinRoot F, inferInstance, inferInstance, Module.Finite.trans T _,
    Algebra.Etale.comp S T _, t.comp j, φ, AdjoinRoot.root F, ?_, ?_, ?_, ?_,
    AdjoinRoot.lift_root hr⟩
  · rw [hE, RingHom.comp_assoc, hj, RingHom.comp_assoc]
  · rw [hE, ← RingHom.comp_assoc, hφ, hz]
  · rw [← RingHom.comp_assoc, hφ, hy]
  · have hrF := AdjoinRoot.eval₂_root (H.map a)
    rw [eval₂_map] at hrF
    rw [hE]
    exact hrF

end Generic

section Localization

variable {V B R Ω : Type u} [CommRing V] [CommRing B] [CommRing R] [Field Ω] {p : ℕ}

private theorem extend_point (x : R →+* Ω) (hp : (p : Ω) ≠ 0) :
    ∃ z : Localization.Away (p : R) →+* Ω, z.comp (algebraMap R _) = x := by
  have hu : IsUnit (x (p : R)) := by rw [map_natCast]; exact hp.isUnit
  exact ⟨_, IsLocalization.Away.lift_comp (p : R) hu⟩

private theorem localized_product
    (b : V →+* B) (i : V →+* R)
    (g : Localization.Away (p : V) →+* Localization.Away (p : B))
    (hg : g.comp (algebraMap V _) = (algebraMap B _).comp b) (hf : g.Finite) (het : g.Etale)
    (x : R →+* Ω) (y : B →+* Ω) (h : y.comp b = x.comp i) (hp : (p : Ω) ≠ 0)
    {H A L : V[X]} {s : V} (hm : H.Monic) (he : A * H + L * H.derivative = Polynomial.C s)
    (hs : IsUnit (algebraMap R (Localization.Away (p : R)) (i s)))
    (w : Ω) (hw : H.eval₂ (x.comp i) w = 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra (Localization.Away (p : R)) E),
      Module.Finite (Localization.Away (p : R)) E ∧ Algebra.Etale (Localization.Away (p : R)) E ∧
      ∃ (j : B →+* E) (φ : E →+* Ω) (r : E),
        let a := (algebraMap (Localization.Away (p : R)) E).comp (algebraMap R _)
        j.comp b = a.comp i ∧ φ.comp a = x ∧ φ.comp j = y ∧
        H.eval₂ (a.comp i) r = 0 ∧ φ r = w := by
  obtain ⟨X, hX⟩ := extend_point x hp
  obtain ⟨Y, hY⟩ := extend_point y hp
  have hi : (invertMap p i).comp (algebraMap V _) = (algebraMap R _).comp i :=
    RingHom.ext (invertMap_apply p i)
  have hc : Y.comp g = X.comp (invertMap p i) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : V))
    rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hY, h,
      RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hX]
  let f := (algebraMap R (Localization.Away (p : R))).comp i
  have hr : H.eval₂ (X.comp f) w = 0 := by
    dsimp only [f]
    rw [← RingHom.comp_assoc, hX, hw]
  obtain ⟨E, _, _, hfin, hEt, j, φ, r, hj, hφ, hy, hroot, hwE⟩ :=
    generic_product g hf het (invertMap p i) X Y hc f hm he hs w hr
  refine ⟨E, inferInstance, inferInstance, hfin, hEt, j.comp (algebraMap B _), φ, r,
    ?_, ?_, ?_, hroot, hwE⟩
  · rw [RingHom.comp_assoc, ← hg, ← RingHom.comp_assoc, hj, RingHom.comp_assoc, hi]
    rfl
  · rw [← RingHom.comp_assoc, hφ, hX]
  · rw [← RingHom.comp_assoc, hy, hY]

end Localization

section Integral

variable {V B D E T : Type u} [CommRing V] [CommRing B] [CommRing D] [CommRing E]
  [CommRing T] [Algebra D T] [IsIntegrallyClosedIn D T]

private theorem integral_preimage (e : T ≃+* E) (r : E)
    (hr : (e.toRingHom.comp (algebraMap D T)).IsIntegralElem r) :
    ∃ u : D, (e.toRingHom.comp (algebraMap D T)) u = r := by
  have h : IsIntegral D (e.symm r) := by
    apply RingHom.IsIntegralElem.of_map (g := e.toRingHom) e.injective
    change (e.toRingHom.comp (algebraMap D T)).IsIntegralElem (e (e.symm r))
    rw [e.apply_symm_apply]
    exact hr
  obtain ⟨u, hu⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  exact ⟨u, (congrArg e hu).trans (e.apply_symm_apply r)⟩

private theorem integral_map (e : T ≃+* E) (b : V →+* B) (hb : b.IsIntegral)
    (a : V →+* D) (j : B →+* E) (hj : j.comp b = (e.toRingHom.comp (algebraMap D T)).comp a) :
    ∃ l : B →+* D, l.comp b = a ∧ (e.toRingHom.comp (algebraMap D T)).comp l = j := by
  let t := e.toRingHom.comp (algebraMap D T)
  have ht : Function.Injective t :=
    e.injective.comp (IsIntegralClosure.algebraMap_injective D D T)
  have h (v : B) : ∃ u : D, t u = j v := by
    have hv := (hb v).map j
    rw [hj] at hv
    exact integral_preimage e _ hv.of_comp
  let l := j.codRestrictOfInjective t ht h
  have hl : t.comp l = j := j.codRestrictOfInjective_comp t ht h
  refine ⟨l, RingHom.ext fun v ↦ ht ?_, hl⟩
  exact (RingHom.congr_fun hl (b v)).trans (RingHom.congr_fun hj v)

end Integral

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
  {V B R D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {W : Type u} [CommRing W] [IsDomain W] [IsIntegrallyClosed W]

section Restriction

private theorem integral_square (b : V ⟶ B) (a : V ⟶ D) (l : B →+* D)
    (hl : l.comp b.hom.toRingHom = a.hom.toRingHom) :
    ∃ j : B ⟶ D, j.hom.toRingHom = l ∧ b ≫ j = a := by
  have h (r) : l (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) B r) = algebraMap _ D r := by
    rw [← b.hom.commutes r]
    exact (RingHom.congr_fun hl _).trans (a.hom.commutes r)
  exact ⟨CommAlgCat.ofHom { l with commutes' := h }, rfl,
    CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun hl))⟩

private theorem restrict_product {E : Type u} [CommRing E] (e : Localization.Away (p : D) ≃+* E)
    (hD : PlusRing p D) {b : V ⟶ B} (hb : FiniteEtaleChart (P := P) b)
    (a : V ⟶ D) (y : B →+* W) (z : D →+* W) (w : W) {H : V[X]} (hm : H.Monic)
    (j : B →+* E) (φ : E →+* FractionRing W) (r : E)
    (hj : j.comp b.hom.toRingHom =
      (e.toRingHom.comp (algebraMap D _)).comp a.hom.toRingHom)
    (hφ : (algebraMap W (FractionRing W)).comp z =
      (φ.comp e.toRingHom).comp (algebraMap D _))
    (hy : φ.comp j = (algebraMap W (FractionRing W)).comp y)
    (hr : H.eval₂ ((e.toRingHom.comp (algebraMap D _)).comp a.hom.toRingHom) r = 0)
    (hw : φ r = algebraMap W (FractionRing W) w) :
    ∃ (l : B ⟶ D) (t : D), b ≫ l = a ∧ z.comp l.hom.toRingHom = y ∧ z t = w := by
  have : IsIntegrallyClosedIn D (Localization.Away (p : D)) := hD.2.2
  let m := e.toRingHom.comp (algebraMap D _)
  obtain ⟨g, hg, hgj⟩ := integral_map e b.hom.toRingHom hb.2.1 a.hom.toRingHom j hj
  obtain ⟨l, hl, hbl⟩ := integral_square b a g hg
  have hri : (m.comp a.hom.toRingHom).IsIntegralElem r := ⟨H, hm, hr⟩
  obtain ⟨t, ht⟩ := integral_preimage e r hri.of_comp
  have hz (v : D) : algebraMap W (FractionRing W) (z v) = φ (m v) :=
    RingHom.congr_fun hφ v
  have hinj := IsFractionRing.injective W (FractionRing W)
  refine ⟨l, t, hbl, ?_, hinj ((hz t).trans ((congrArg φ ht).trans hw))⟩
  rw [hl]
  exact RingHom.ext fun v ↦ hinj ((hz (g v)).trans
    ((congrArg φ (RingHom.congr_fun hgj v)).trans (RingHom.congr_fun hy v)))

end Restriction

/-- Realize a scaled root in a finite étale chart after inverting the Bézout
constant on the generic fibre. The chart also receives the given finite étale
algebra, compatibly with both integral points. -/
theorem finiteEtale_product {b : V ⟶ B} (hb : FiniteEtaleChart (P := P) b)
    (i : V ⟶ R) (hR : PlusRing p R) (x : R →+* W) (y : B →+* W)
    (h : y.comp b.hom.toRingHom = x.comp i.hom.toRingHom) (hp : (p : W) ≠ 0)
    {H A L : V[X]} {s : V} (hm : H.Monic) (he : A * H + L * H.derivative = Polynomial.C s)
    (hs : IsUnit (algebraMap R (Localization.Away (p : R)) (i.hom s)))
    (w : W) (hw : H.eval₂ (x.comp i.hom.toRingHom) w = 0) :
    ∃ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (d : R ⟶ D) (l : B ⟶ D) (z : D →+* W) (t : D),
      FiniteEtaleChart (P := P) d ∧ b ≫ l = i ≫ d ∧ z.comp l.hom.toRingHom = y ∧
      z.comp d.hom.toRingHom = x ∧ z t = w := by
  let u := algebraMap W (FractionRing W)
  have hpK : (p : FractionRing W) ≠ 0 := by
    rw [← map_natCast u]
    exact fun h ↦ hp (IsFractionRing.injective W _ (h.trans (map_zero u).symm))
  have hwK : H.eval₂ ((u.comp x).comp i.hom.toRingHom) (u w) = 0 := by
    rw [RingHom.comp_assoc, ← hom_eval₂, hw, map_zero]
  obtain ⟨g, hg, hf, het⟩ := hb.2.2
  obtain ⟨E, _, _, hfin, hEt, j, φ, r, hj, hφ, hy, hr, hwE⟩ :=
    localized_product b.hom.toRingHom i.hom.toRingHom g hg hf het (u.comp x) (u.comp y)
      (by rw [RingHom.comp_assoc, h, RingHom.comp_assoc]) hpK hm he hs (u w) hwK
  obtain ⟨D, d, e, hd, hdE⟩ := exists_finiteEtaleChart (P := P) (A := R) hR E
  obtain ⟨z, ⟨hz, hzE⟩, -⟩ := finiteEtaleChart_lift hd e hdE x φ (RingHom.congr_fun hφ)
  have hmap : (algebraMap (Localization.Away (p : R)) E).comp (algebraMap R _) =
      (e.toRingHom.comp (algebraMap D _)).comp d.hom.toRingHom := by
    rw [← hdE, RingHom.comp_assoc,
      show (invertMap p d.hom.toRingHom).comp (algebraMap R _) =
        (algebraMap D _).comp d.hom.toRingHom from RingHom.ext (invertMap_apply p _)]
    rfl
  rw [hmap] at hj hr
  obtain ⟨l, t, hl, hzl, ht⟩ :=
    restrict_product e hd.1 hb (i ≫ d) y z w hm j φ r hj hzE hy hr hwE
  exact ⟨D, d, l, z, t, hd, hl, hzl, hz, ht⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
