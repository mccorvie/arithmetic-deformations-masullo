module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Lists

/-! Complete III.4.3.5.1, p. 334. Representability of coordinate lists on bounded
affines implies the contraction criterion. The closed subscheme of the thickening
itself gives the common affine presentation. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open CategoryTheory Opposite AlgebraicGeometry NumberField IsDedekindDomain

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory}
    {T : RamifiedCrisObj M X.obj} {D : Lifts M X.obj (chartRings M X)}

local notation "Ch" => (DeformationChart X)ᵒᵖ
local notation "B₀" => 𝓞 H

@[expose] def Bounded (T : RamifiedCrisObj M X.obj) (r : ℕ+) : Prop :=
  letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  (T.dpow ⊤).factorialFiltration r.val = ⊥

theorem increasing {r s : ℕ+} (hrs : r ≤ s) (hr : Bounded (X := X) T r) :
    Bounded (X := X) T s := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  let γ := T.dpow ⊤
  have hdiv : scalarFactorial M r.val ∣ scalarFactorial M s.val := by
    obtain ⟨k, hk⟩ := Nat.le.dest (show r.val ≤ s.val from hrs)
    rw [← hk, ← ramifiedMulCoeff_spec M r.val k]
    exact ⟨ramifiedMulCoeff M r.val k * scalarFactorial M k, by ring⟩
  have hle : γ.dpFiltration s.val ≤ γ.dpFiltration r.val := by
    rw [RamifiedDividedPowers.dpFiltration, RamifiedDividedPowers.dpFiltration]
    apply Ideal.span_mono
    rintro _ ⟨k, x, n, hx, hsum, rfl⟩
    exact ⟨k, x, n, hx, (show r.val ≤ s.val from hrs).trans hsum, rfl⟩
  have hf : γ.factorialFiltration s.val ≤ γ.factorialFiltration r.val := by
    rw [RamifiedDividedPowers.factorialFiltration, RamifiedDividedPowers.factorialFiltration]
    exact Ideal.mul_mono (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hdiv)) hle
  exact le_bot_iff.mp (hf.trans (le_of_eq hr))

/-- Coordinate condition for a point of the polynomial space over a given map
of the closed subscheme. -/
@[expose] def Reduces (i : Ch) (y : T.U.left ⟶ Scheme.Spec.obj i.unop.Y.left)
    (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(T.T.left, ⊤)) : Prop :=
  ∀ k b, T.i.appTop.hom (v k b) =
    y.appTop.hom ((Scheme.ΓSpecIso i.unop.Y.left.unop).inv.hom b.val)

/-- Representation of lifts by affine divided thickenings, at each order where
the factorial bound holds. The point of a divided thickening determines the
entire map out of the presentation envelope, even with torsion in the target. -/
structure Universal (E : DividedCharts M X) (D : Lifts M X.obj (chartRings M X)) where
  lift (i) : D.ok (E.diagram.obj i).unop i (E.p i)
  bound (i) : Bounded (X := X) (E.diagram.obj i).unop i.unop.r
  represents (i : Ch) (T : RamifiedCrisObj M X.obj) (_ : IsAffine T.T.left)
      (_ : Bounded (X := X) T i.unop.r) (y : T.U.left ⟶ Scheme.Spec.obj i.unop.Y.left)
      (_ : y ≫ i.unop.Y.hom = T.U.hom)
      (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(T.T.left, ⊤))
      (_ : Reduces (T := T) i y v) :
    ∃! f : T ⟶ (E.diagram.obj i).unop,
      ∀ k b, res f (E.p i (variableAt M i k b)) = v k b

/-- A presentation with the closed subscheme itself as the affine étale base. -/
theorem affine_presentation {X : (smoothBSchemes H).FullSubcategory}
    (T : RamifiedCrisObj M X.obj) [IsAffine T.T.left] :
    ∃ (P : Presentation X) (y : T.U.left ≅ Scheme.Spec.obj P.Y.left),
      y.hom ≫ P.Y.hom = T.U.hom := by
  let := T.isClosed
  let : IsAffine T.U.left := isAffine_of_isAffineHom T.i
  let : Etale T.U.hom := T.U.prop
  let Y : X.obj.left.AffineEtale :=
    @Scheme.AffineEtale.mk _ Γ(T.U.left, ⊤) (T.U.left.isoSpec.inv ≫ T.U.hom) inferInstance
  let a : CommRingCat.of B₀ ⟶ Y.left.unop := (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop
  let : Algebra B₀ Y.left.unop := a.hom.toAlgebra
  let : Etale Y.hom := Y.prop
  let : Smooth X.obj.hom := X.property
  have ha : Spec.map a = Y.hom ≫ X.obj.hom := Functor.map_preimage Scheme.Spec _
  have hs : Smooth (Spec.map a) := ha.symm ▸ (inferInstance : Smooth (Y.hom ≫ X.obj.hom))
  let : Algebra.Smooth B₀ Y.left.unop := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs
  obtain ⟨U, hU⟩ := Algebra.FiniteType.out (R := B₀) (A := Y.left.unop)
  exact ⟨⟨Y, U, hU⟩, T.U.left.isoSpec, T.U.left.isoSpec.hom_inv_id_assoc _⟩

namespace Universal

variable {E : DividedCharts M X}

/-- Each structural substitution gives another lift. -/
theorem restrict (U : Universal E D) {i j : Ch} (a : i ⟶ j) :
    D.ok (E.diagram.obj j).unop i ((E.p j).comp ((chartRings M X).map a).hom) := by
  have h : (res (E.arrow a)).comp (E.p i) = (E.p j).comp ((chartRings M X).map a).hom :=
    RingHom.ext (E.comm a)
  rw [← h]
  exact D.stable _ (U.lift _)

private theorem base_map {Q P : Presentation X} (f : Q.Y ⟶ P.Y) (s : B₀) :
    f.left.unop.hom (algebraMap B₀ P.ring s) = algebraMap B₀ Q.ring s := by
  have h : f.left ≫ Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom) =
      Scheme.Spec.preimage (Q.Y.hom ≫ X.obj.hom) := by
    apply Scheme.Spec.map_injective
    rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage, Scheme.Spec.map_preimage]
    have hw : Scheme.Spec.map f.left ≫ P.Y.hom = Q.Y.hom := f.w.trans (Category.comp_id _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.obj.hom) hw)
  exact congrArg (fun k ↦ k.unop.hom s) h

private theorem hom_ext {Q P : Presentation X} (f k : Q.Y ⟶ P.Y)
    (h : ∀ b : P.U, f.left.unop.hom b.val = k.left.unop.hom b.val) : f = k := by
  let F : P.ring →ₐ[B₀] Q.ring := { __ := f.left.unop.hom, commutes' := base_map f }
  let K : P.ring →ₐ[B₀] Q.ring := { __ := k.left.unop.hom, commutes' := base_map k }
  let s : Set P.ring := (P.U : Set P.Y.left.unop)
  have hg : Algebra.adjoin B₀ s = ⊤ := P.gen
  have he : F = K := AlgHom.ext_of_adjoin_eq_top (φ₁ := F) (φ₂ := K) hg
    (fun b hb ↦ h ⟨b, hb⟩)
  exact MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (CommRingCat.hom_ext (congrArg AlgHom.toRingHom he)))

variable (Q : Presentation X) (e : T.U.left ≅ Scheme.Spec.obj Q.Y.left)

private def rho : Q.Y.left.unop ⟶ Γ(T.U.left, ⊤) :=
  (Scheme.ΓSpecIso Q.Y.left.unop).inv ≫ e.hom.appTop

private theorem rho_apply {P : Presentation X} (f : Q.Y ⟶ P.Y) (b : P.Y.left.unop) :
    (rho Q e).hom (f.left.unop.hom b) =
      (e.hom ≫ Scheme.Spec.map f.left).appTop.hom ((Scheme.ΓSpecIso _).inv.hom b) := by
  have h : f.left.unop ≫ rho Q e =
      (Scheme.ΓSpecIso _).inv ≫ (e.hom ≫ Scheme.Spec.map f.left).appTop := by
    rw [rho, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, Scheme.Hom.comp_appTop]
    rfl
  exact ConcreteCategory.congr_hom h b

private theorem base_exists (he : e.hom ≫ Q.Y.hom = T.U.hom) (x : D.Point T)
    (y : T.U.left ⟶ Scheme.Spec.obj x.i.unop.Y.left) (hy : y ≫ x.i.unop.Y.hom = T.U.hom)
    (hv : Reduces (T := T) x.i y (coords x)) :
    ∃ f : Q.Y ⟶ x.i.unop.Y, ∀ k b,
      T.i.appTop.hom (coords x k b) = (rho Q e).hom (f.left.unop.hom b.val) := by
  let v := Scheme.Spec.preimage (e.inv ≫ y)
  have hw : Scheme.Spec.map v ≫ x.i.unop.Y.hom = Q.Y.hom := by
    rw [show Scheme.Spec.map v = e.inv ≫ y from Scheme.Spec.map_preimage _, Category.assoc,
      hy, ← he, e.inv_hom_id_assoc]
  let f : Q.Y ⟶ x.i.unop.Y := MorphismProperty.CostructuredArrow.homMk v trivial hw
  refine ⟨f, fun k b ↦ (hv k b).trans ?_⟩
  refine Eq.trans ?_ (rho_apply Q e (P := pres x.i) f b.val).symm
  have hz : e.hom ≫ Scheme.Spec.map f.left = y := by
    rw [show Scheme.Spec.map f.left = e.inv ≫ y from Scheme.Spec.map_preimage _, e.hom_inv_id_assoc]
  exact congrArg (fun a ↦ Scheme.Hom.appTop a ((Scheme.ΓSpecIso x.i.unop.Y.left.unop).inv b.val)) hz.symm

private theorem base_comm (a : ∀ x : D.Point T, Q.Y ⟶ x.i.unop.Y)
    (ha : ∀ x k b, T.i.appTop.hom (coords x k b) = (rho Q e).hom ((a x).left.unop.hom b.val))
    {x y : D.Point T} (u : Lifts.Point.Arrow x y) : a y ≫ u.a.unop.y = a x := by
  have h : Function.Injective (rho Q e) := by
    have hi : IsIso e.hom.appTop :=
      ⟨e.inv.appTop, by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop]⟩
    unfold rho
    exact (ConcreteCategory.bijective_of_isIso _).1
  apply hom_ext (P := pres x.i) (Q := Q)
  intro b
  apply h
  exact (ha y (u.a.unop.θ.toOrderHom 0) ((subst u.a).onVariables b)).symm.trans
    ((congrArg T.i.appTop.hom (coords_natural u 0 b).symm).trans (ha x 0 b))

/-- Every list on the closed subscheme lifts at the given bound. -/
@[expose] def AllLists (D : Lifts M X.obj (chartRings M X)) (T : RamifiedCrisObj M X.obj) : Prop :=
  ∀ (i : Ch), Bounded (X := X) T i.unop.r →
    ∀ (y : T.U.left ⟶ Scheme.Spec.obj i.unop.Y.left), y ≫ i.unop.Y.hom = T.U.hom →
      ∀ v, Reduces (T := T) i y v → ∃ p, D.ok T i p ∧ ∀ k b, p (variableAt M i k b) = v k b

private theorem lists_exist (U : AllLists D T) (he : e.hom ≫ Q.Y.hom = T.U.hom)
    (i : Ch) (hi : Bounded (X := X) T i.unop.r)
    (f : Q.Y ⟶ i.unop.Y) (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(T.T.left, ⊤))
    (hv : ∀ k b, T.i.appTop.hom (v k b) = (rho Q e).hom (f.left.unop.hom b.val)) :
    ∃ p, D.ok T i p ∧ ∀ k b, p (variableAt M i k b) = v k b := by
  let y := e.hom ≫ Scheme.Spec.map f.left
  have hy : y ≫ i.unop.Y.hom = T.U.hom :=
    (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (f.w.trans (Category.comp_id _))).trans he)
  exact U i hi y hy v
    (fun k b ↦ (hv k b).trans (rho_apply Q e (P := pres i) f b.val))

/-- The local geometric hypotheses give a contraction with no module coefficients. -/
theorem contractible (U : AllLists D T) (he : e.hom ≫ Q.Y.hom = T.U.hom)
    (hT : IsAffine T.T.left) (r : ℕ+) (hr : Bounded (X := X) T r)
    (detect : ∀ (x y : D.Point T) (a : x.i ⟶ y.i),
      (∀ k b, coords x k b = coords y (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) →
        ∀ z, x.p z = y.p (((chartRings M X).map a).hom z))
    (red : ∀ x : D.Point T, ∃ y : T.U.left ⟶ Scheme.Spec.obj x.i.unop.Y.left,
      y ≫ x.i.unop.Y.hom = T.U.hom ∧ Reduces (T := T) x.i y (coords x))
    (promote : ∀ (x : D.Point T) (s : ℕ+) (h : x.i.unop.r ≤ s),
      D.ok T (atOrder x.i s) (x.p.comp ((chartRings M X).map (orderArrow x.i h)).hom)) :
    Lifts.Point.Contractible D T := by
  have := T.isClosed
  choose a ha using fun x ↦ base_exists Q e he x (red x).choose (red x).choose_spec.1
    (red x).choose_spec.2
  choose σ hσ using fun b ↦ T.i.app_surjective ⊤ (isAffineOpen_top _) ((rho Q e).hom b)
  exact Lists.contractible
    { Q := Q, r := r, rho := (rho Q e).hom
      sectionOf := σ
      section_eq := hσ
      base := a
      base_comm := fun u ↦ base_comm Q e a ha u
      reduces := ha
      promote := promote
      exists_point := fun i hi ↦ lists_exist Q e U he i (increasing hi hr)
      detects := fun x y a _ ↦ detect x y a }

end Universal
end Masullo.ADIII.LTCrystals.Points
