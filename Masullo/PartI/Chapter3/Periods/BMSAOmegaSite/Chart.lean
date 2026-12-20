module

public import Masullo.Foundations.PrismaticSite.QCrystalline
public import Masullo.PartI.Chapter1.Jackson.PolynomialComplex
public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.ProEtale

/-!
# The local comparison on lifted coordinates

BS Theorem 17.2, pp. 118–119, constructs μ₀ by extending the chart map
to the q-PD envelope. We work with pointed tests, so the residue map is
part of the construction. No isomorphism on cohomology is assumed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.PeriodChart

open CategoryTheory Opposite TauCeti
open Masullo.ADII (jacksonDifferential jacksonDifferential_sq)

variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p} {R : smoothZ.FullSubcategory}
  {t : QPresentation b R} {m : SimplexCategory}

/-- The full δ-ring as an algebra over the q-PD base. -/
@[expose] def algebra (E : ((qPoints b).obj (op R)).Elements) : CommAlgCat.{0} b.ring :=
  (underAlgebras b.P).obj E.obj.U

/-- On underlying algebras use the map of prisms, without reducing
modulo the prism ideal or the q-PD ideal. -/
@[expose] def onRings {E F : ((qPoints b).obj (op R)).Elements} (f : E ⟶ F) : algebra E →ₐ[b.ring] algebra F :=
  ((underAlgebras b.P).map f.hom.map).hom

variable (D : SmallEnvelope b R t m) {E F : ((qPoints b).obj (op R)).Elements}

/-- Paper: BS Theorem 17.2, p. 119. Extend the specified rank-one
lifts over the fixed residue point. In degree zero the intended lifts
are the Teichmüller lifts of the torus coordinates on the tower. -/
@[expose] def muZero (y : QLifts b R t m E) : D.test ⟶ E :=
  (D.universal E y).choose

theorem muZero_apply (y : QLifts b R t m E) (i j) :
    (muZero D y).hom.map.right.hom.toRingHom (D.lift.x i j) = y.x i j :=
  (D.universal E y).choose_spec.1 i j

theorem muZero_unique (y : QLifts b R t m E) (f : D.test ⟶ E)
    (h : ∀ i j, f.hom.map.right.hom.toRingHom (D.lift.x i j) = y.x i j) :
    f = muZero D y :=
  (D.universal E y).unique h (muZero_apply D y)

/-- Naturality in maps of tower rings preserving the specified lifts. -/
theorem muZero_natural (y : QLifts b R t m E) (z : QLifts b R t m F) (u : E ⟶ F)
    (h : ∀ i j, u.hom.map.right.hom.toRingHom (y.x i j) = z.x i j) :
    muZero D y ≫ u = muZero D z := by
  refine muZero_unique D z _ ?_
  intro i j
  exact (Prism.Hom.comp_apply u.hom.map.right.hom (muZero D y).hom.map.right.hom _).trans
    ((congrArg u.hom.map.right.hom.toRingHom (muZero_apply D y i j)).trans (h i j))

/-- The comparison commutes with the actual Frobenii of the two δ-rings. -/
theorem muZero_frobenius (y : QLifts b R t m E) (x : D.test.obj.U.right.obj.carrier) :
    (muZero D y).hom.map.right.hom.toRingHom (DeltaRing.frobenius p.val D.test.obj.U.right.obj.carrier x) =
      DeltaRing.frobenius p.val E.obj.U.right.obj.carrier ((muZero D y).hom.map.right.hom.toRingHom x) :=
  (muZero D y).hom.map.right.hom.map_frobenius x

/-- Scale exactly the indicated coordinate by q. Since q reduces to 1,
the resulting family lies over the same point. -/
@[expose] def scale (y : QLifts b R t m E) (s : Fin t.n) : QLifts b R t m E where
  x i j := if j = s then E.obj.U.hom.hom.toRingHom b.q * y.x i j else y.x i j
  delta i j := by
    split
    · rw [DeltaRing.delta_mul, E.obj.pair.delta_q, y.delta]
      simp
    · exact y.delta i j
  reduce i j := by
    split
    · have h := Ideal.Quotient.eq_zero_iff_mem.mpr E.obj.pair.sub_one
      rw [map_sub, map_one, sub_eq_zero] at h
      rw [map_mul, h, one_mul, y.reduce]
    · exact y.reduce i j

/-- The coordinate action on the envelope comes from its universal
property. -/
@[expose] def gamma (s : Fin t.n) : D.test ⟶ D.test :=
  muZero D (scale D.lift s)

theorem map_scale {y : QLifts b R t m E} {z : QLifts b R t m F} (f : E ⟶ F)
    (h : ∀ i j, f.hom.map.right.hom.toRingHom (y.x i j) = z.x i j)
    (s : Fin t.n) (i j) :
    f.hom.map.right.hom.toRingHom ((scale y s).x i j) = (scale z s).x i j := by
  have hq : f.hom.map.right.hom.toRingHom (E.obj.U.hom.hom.toRingHom b.q) =
      F.obj.U.hom.hom.toRingHom b.q := (onRings f).commutes b.q
  simp only [scale, apply_ite (f.hom.map.right.hom.toRingHom), map_mul, hq, h]

/-- Paper: BS Theorem 17.2, p. 119. Equivariance with a coordinate
action on the receiving test follows just from its values on the lifts. -/
theorem muZero_equivariant (y : QLifts b R t m E) (s : Fin t.n) (σ : E ⟶ E)
    (h : ∀ i j, σ.hom.map.right.hom.toRingHom (y.x i j) = (scale y s).x i j) :
    gamma D s ≫ muZero D y = muZero D y ≫ σ := by
  rw [muZero_natural D y _ σ h]
  exact muZero_natural D _ _ _ (map_scale (muZero D y) (muZero_apply D y) s)

theorem gamma_comm (s t' : Fin t.n) :
    gamma D s ≫ gamma D t' = gamma D t' ≫ gamma D s := by
  refine muZero_equivariant D (scale D.lift t') s (gamma D s) ?_
  intro i j
  rw [map_scale (z := scale D.lift s) (gamma D s) (muZero_apply D _) t']
  simp only [scale]
  split_ifs <;> rfl


theorem muZero_self : muZero D D.lift = 𝟙 D.test :=
  (muZero_unique D _ _ (fun _ _ => Prism.Hom.id_apply _ _)).symm


section Koszul

variable {A : Type} [CommRing A] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module A N] {n : ℕ}

/-- The cochain differential in the increasing exterior basis. -/
@[expose] def differential (d : Fin n → Module.End A M) (i : ℕ) :
    ((Fin i ↪o Fin n) → M) →ₗ[A] ((Fin (i+1) ↪o Fin n) → M) :=
  LinearMap.pi fun I => ∑ j : Fin (i+1), ((-1 : ℤ) ^ j.val) •
    ((d (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

/-- The sign cancellation is the same as in the Jackson complex.
Restricting the operators along ℤ[q] → A proves the equality of functions. -/
theorem differential_sq (d : Fin n → Module.End A M)
    (h : ∀ i j, Function.Commute (d i) (d j)) (i : ℕ) :
    (differential d (i+1)).comp (differential d i) = 0 := by
  let : Algebra (Polynomial ℤ) A := (Polynomial.aeval (1 : A)).toRingHom.toAlgebra
  let : Module (Polynomial ℤ) M := Module.compHom M (algebraMap (Polynomial ℤ) A)
  let : IsScalarTower (Polynomial ℤ) A M := IsScalarTower.of_compHom _ _ _
  let e := fun j => (d j).restrictScalars (Polynomial ℤ)
  have hd (k : ℕ) (x : (Fin k ↪o Fin n) → M) :
      differential d k x = jacksonDifferential e k x := by
    funext I
    simp only [differential, jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, hd, hd]
  exact LinearMap.congr_fun (jacksonDifferential_sq e h i) x

/-- Paper: BS Theorem 17.2, p. 118. The Koszul cochains of a commuting family. -/
@[expose] def koszul (d : Fin n → Module.End A M)
    (h : ∀ i j, Function.Commute (d i) (d j)) : CochainComplex (ModuleCat.{0} A) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of A ((Fin i ↪o Fin n) → M))
    (fun i => ModuleCat.ofHom (differential d i))
    (fun i => congrArg ModuleCat.ofHom (differential_sq d h i))

/-- Apply an equivariant map to each exterior coefficient. -/
@[expose] def koszulMap {d : Fin n → Module.End A M} {e : Fin n → Module.End A N}
    (hd : ∀ i j, Function.Commute (d i) (d j)) (he : ∀ i j, Function.Commute (e i) (e j))
    (g : M →ₗ[A] N) (hg : ∀ i x, g (d i x) = e i (g x)) : koszul d hd ⟶ koszul e he :=
  CochainComplex.ofHom
    (fun i => ModuleCat.ofHom (LinearMap.pi fun I => g.comp (LinearMap.proj I))) (fun i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext I
      let z : (Fin i ↪o Fin n) → M := x
      simp only [koszul, CochainComplex.of_d]
      change g (differential d i z I) = differential e i (fun J => g (z J)) I
      simp only [LinearMap.comp_apply, differential, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, map_sum, map_zsmul, hg])

end Koszul


theorem onRings_comp_apply {G : ((qPoints b).obj (op R)).Elements}
    (f : E ⟶ F) (g : F ⟶ G) (x : algebra E) :
    onRings (f ≫ g) x = onRings g (onRings f x) :=
  Prism.Hom.comp_apply g.hom.map.right.hom f.hom.map.right.hom x

/-- The operator used *before* décalage. -/
@[expose] def difference (f : E ⟶ E) : Module.End b.ring (algebra E) :=
  (onRings f).toLinearMap - LinearMap.id

theorem difference_comm {n : ℕ} (σ : Fin n → (E ⟶ E))
    (h : ∀ i j, σ i ≫ σ j = σ j ≫ σ i) (i j : Fin n) :
    Function.Commute (difference (σ i)) (difference (σ j)) := by
  intro x
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    map_sub, ← onRings_comp_apply, h i j]
  abel

theorem muZero_difference (y : QLifts b R t m E) (σ : Fin t.n → (E ⟶ E))
    (hs : ∀ s i j, (σ s).hom.map.right.hom.toRingHom (y.x i j) = (scale y s).x i j)
    (s : Fin t.n) (x : algebra D.test) :
    onRings (muZero D y) (difference (gamma D s) x) =
      difference (σ s) (onRings (muZero D y) x) := by
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    map_sub, ← onRings_comp_apply, muZero_equivariant D y s (σ s) (hs s)]

/-- Extend by zero and take derived décalage with respect to q − 1. -/
@[expose] def decalage (b : QBase p) :
    CochainComplex (ModuleCat.{0} b.ring) ℕ ⥤ CochainComplex (ModuleCat.{0} b.ring) ℤ :=
  ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat _ ⋙
    Masullo.ADI.Scholze.leta (b.q - (1 : b.P.obj.carrier))

/-- Paper: BS Theorem 17.2, pp. 118–119. The map on the two décalaged
Koszul complexes, for a pointed test with commuting coordinate actions.
The application to a tower requires the Witt test and its Kummer actions. -/
@[expose] def localPeriodMap (y : QLifts b R t m E) (σ : Fin t.n → (E ⟶ E))
    (hc : ∀ i j, σ i ≫ σ j = σ j ≫ σ i)
    (hs : ∀ s i j, (σ s).hom.map.right.hom.toRingHom (y.x i j) = (scale y s).x i j) :
    (decalage b).obj (koszul _ (difference_comm (gamma D) (gamma_comm D))) ⟶
      (decalage b).obj (koszul _ (difference_comm σ hc)) :=
  (decalage b).map (koszulMap _ _ (onRings (muZero D y)).toLinearMap
    (muZero_difference D y σ hs))

end Masullo.Foundations.PrismaticSite.PeriodChart
