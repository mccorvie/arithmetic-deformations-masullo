module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Masullo.PartIV.Chapter2.StrataGrassmannian_Affine_Imports

/-! Complete IV.2.4.1, pp. 418–419. Affine descent for truncation and the
reducedness criterion for a positive loop parametrization. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.SmithAux

open CategoryTheory AlgebraicGeometry
open scoped Matrix

universe u

local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R

section AffineGluing

open CategoryTheory.Limits

variable {X Y : Scheme.{u}} {E : Type u} [Field E]

-- It suffices to test equality on the members of the affine open cover.
private theorem affine_ext {f g : X ⟶ Y}
    (h : ∀ (A : CommRingCat.{u}) (a : Spec A ⟶ X), a ≫ f = a ≫ g) : f = g :=
  X.affineOpenCover.openCover.hom_ext _ _ fun _ => h _ _

-- Pull back the affine cover to verify the formula on an arbitrary test affine.
private theorem affine_glue (F : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ X) → (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{u}} (u : Spec B ⟶ Spec A) (a : Spec A ⟶ X),
      F (u ≫ a) = u ≫ F a) :
    ∃ φ : X ⟶ Y, ∀ (A : CommRingCat.{u}) (a : Spec A ⟶ X), a ≫ φ = F a := by
  let U := X.affineOpenCover
  have compat (i j : U.I₀) :
      pullback.fst (U.f i) (U.f j) ≫ F (U.f i) =
      pullback.snd (U.f i) (U.f j) ≫ F (U.f j) := by
    apply affine_ext
    intro A a
    rw [← Category.assoc, ← Category.assoc, ← h, ← h, Category.assoc, Category.assoc,
      pullback.condition]
  let φ := U.openCover.glueMorphisms (fun i => F (U.f i)) compat
  have hv (i : U.I₀) : U.f i ≫ φ = F (U.f i) :=
    U.openCover.ι_glueMorphisms _ compat i
  refine ⟨φ, fun A a => ?_⟩
  have key (i : U.I₀) (B : CommRingCat.{u}) (b : Spec B ⟶ pullback a (U.f i)) :
      b ≫ pullback.fst a (U.f i) ≫ a ≫ φ = b ≫ pullback.fst a (U.f i) ≫ F a := by
    rw [pullback.condition_assoc, hv, ← Category.assoc, ← Category.assoc, ← h, ← h,
      Category.assoc, Category.assoc, pullback.condition]
  exact Scheme.Cover.hom_ext (U.openCover.pullback₁ a) _ _ fun i => affine_ext (key i)

/-- An affine-point operation over a field that commutes with every coefficient
map is induced by a scheme map over that field. -/
theorem relative_glue (π : X ⟶ Spec (.of E)) (ρ : Y ⟶ Spec (.of E))
    (F : ∀ (A : Type u) [CommRing A] [Algebra E A],
      {a : Spec (.of A) ⟶ X // a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap E A))} →
      {b : Spec (.of A) ⟶ Y // b ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap E A))})
    (h : ∀ (A B : Type u) [CommRing A] [Algebra E A] [CommRing B] [Algebra E B]
      (u : A →ₐ[E] B) a b, b.val = Spec.map (CommRingCat.ofHom u.toRingHom) ≫ a.val →
      (F B b).val = Spec.map (CommRingCat.ofHom u.toRingHom) ≫ (F A a).val) :
    ∃ φ : X ⟶ Y, φ ≫ ρ = π ∧ ∀ (A : Type u) [CommRing A] [Algebra E A] a,
      a.val ≫ φ = (F A a).val := by
  let G (A : CommRingCat.{u}) (a : Spec A ⟶ X) : Spec A ⟶ Y :=
    let _ : Algebra E A := (Spec.preimage (a ≫ π)).hom.toAlgebra
    (F A ⟨a, by rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]⟩).val
  have eval (A : CommRingCat.{u}) [i : Algebra E A] (a : Spec A ⟶ X)
      (ha : a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap E A))) :
      G A a = (F A ⟨a,ha⟩).val := by
    have he : (Spec.preimage (a ≫ π)).hom.toAlgebra = i := by
      rw [ha, Spec.preimage_map, CommRingCat.hom_ofHom, toAlgebra_algebraMap]
    subst i
    rfl
  have natural {A B : CommRingCat.{u}} (u : Spec B ⟶ Spec A) (a : Spec A ⟶ X) :
      G B (u ≫ a) = u ≫ G A a := by
    obtain ⟨g,hg⟩ := Spec.map_surjective (a ≫ π)
    obtain ⟨f,rfl⟩ := Spec.map_surjective u
    let _ : Algebra E A := g.hom.toAlgebra
    let _ : Algebra E B := (f.hom.comp g.hom).toAlgebra
    let v : A →ₐ[E] B := { f.hom with commutes' := fun _ => rfl }
    have ha : a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap E A)) := by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, hg]
    have hb : (Spec.map f ≫ a) ≫ π = Spec.map (CommRingCat.ofHom (algebraMap E B)) := by
      rw [Category.assoc, ← hg, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
        CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom]
    have hv : CommRingCat.ofHom v.toRingHom = f := CommRingCat.ofHom_hom f
    rw [eval A a ha, eval B _ hb]
    simpa only [hv] using h A B v ⟨a,ha⟩ ⟨_,hb⟩ (by rw [hv])
  obtain ⟨φ,hφ⟩ := affine_glue (fun {A} => G A) natural
  refine ⟨φ, ?_, fun A _ _ a => (hφ _ _).trans (eval (.of A) a.val a.property)⟩
  apply affine_ext
  intro A a
  obtain ⟨g,hg⟩ := Spec.map_surjective (a ≫ π)
  let _ : Algebra E A := g.hom.toAlgebra
  have ha : a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap E A)) := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, hg]
  rw [← Category.assoc, hφ, eval A _ ha]
  exact (F A ⟨_,ha⟩).property.trans ha.symm

end AffineGluing

section Reduced

variable {E : Type u} [Field E] {r : ℕ}

private theorem det_constant_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Mat (PowerSeries R) r) :
    PowerSeries.constantCoeff (A.map (PowerSeries.map f)).det =
      f (PowerSeries.constantCoeff A.det) := by
  rw [← show PowerSeries.map f A.det = (A.map (PowerSeries.map f)).det from
    (PowerSeries.map f).map_det A, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem lift_loop_aux (E : Type u) [Field E] {R : Type u} [CommRing R] [Algebra E R]
    (A : GL (Fin r) (PowerSeries R)) {P : Type u} [CommRing P] [Algebra E P] [IsDomain P]
    (q : P →ₐ[E] R) (M : Mat (PowerSeries P) r)
    (hM : M.map (PowerSeries.map q.toRingHom) = A.val) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra E S) (_ : _root_.IsReduced S)
      (f : S →ₐ[E] R) (B : GL (Fin r) (PowerSeries S)),
      Matrix.GeneralLinearGroup.map (PowerSeries.map f.toRingHom) B = A := by
  let d := PowerSeries.constantCoeff M.det
  have hu : IsUnit (q d) := by
    change IsUnit (q.toRingHom (PowerSeries.constantCoeff M.det))
    rw [← det_constant_map, hM]
    exact PowerSeries.isUnit_iff_constantCoeff.mp (Matrix.isUnits_det_units A)
  let S := Localization.Away d
  let i := algebraMap P S
  let f : S →ₐ[E] R := IsLocalization.Away.liftAlgHom d hu
  have hf : f.toRingHom.comp i = q.toRingHom :=
    RingHom.ext fun x => IsLocalization.Away.lift_eq d (g := q.toRingHom) hu x
  have hB : IsUnit (M.map (PowerSeries.map i)).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, det_constant_map]
    exact IsLocalization.Away.algebraMap_isUnit d
  refine ⟨S, inferInstance, inferInstance, inferInstance, f,
    Matrix.GeneralLinearGroup.mk'' _ hB, ?_⟩
  apply Units.ext
  apply Matrix.ext
  intro j k
  change PowerSeries.map f.toRingHom (PowerSeries.map i (M j k)) = A.val j k
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, hf]
  exact congrArg (fun T => T j k) hM

-- Lift all coefficients independently, inverting just the constant determinant.
private theorem lift_loop (E : Type u) [Field E] {R : Type u} [CommRing R] [Algebra E R]
    (A : GL (Fin r) (PowerSeries R)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra E S) (_ : _root_.IsReduced S)
      (f : S →ₐ[E] R) (B : GL (Fin r) (PowerSeries S)),
      Matrix.GeneralLinearGroup.map (PowerSeries.map f.toRingHom) B = A := by
  let P := MvPolynomial R E
  let q : P →ₐ[E] R := MvPolynomial.aeval id
  let M : Mat (PowerSeries P) r := fun i j =>
    PowerSeries.mk fun n => MvPolynomial.X (PowerSeries.coeff n (A.val i j))
  have hM : M.map (PowerSeries.map q.toRingHom) = A.val := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    rw [Matrix.map_apply, PowerSeries.coeff_map]
    dsimp only [M]
    rw [PowerSeries.coeff_mk]
    exact MvPolynomial.aeval_X (R := E) (id : R → R) _
  exact lift_loop_aux E A q M hM

private theorem reduced_of_factors {X : Scheme.{u}} (x : X)
    {S : Scheme.{u}} [AlgebraicGeometry.IsReduced S]
    (a : Spec (X.presheaf.stalk x) ⟶ S) (b : S ⟶ X)
    (h : X.fromSpecStalk x = a ≫ b) : _root_.IsReduced (X.presheaf.stalk x) := by
  have hi : Function.Injective (Scheme.stalkClosedPointTo (X.fromSpecStalk x)).hom := by
    rw [Scheme.stalkClosedPointTo_fromSpecStalk]
    exact (X.presheaf.stalkCongr _).commRingCatIsoToRingEquiv.injective
  have he : (a ≫ b) (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x := by
    rw [← h, Scheme.fromSpecStalk_closedPoint]
  rw [h, Scheme.stalkClosedPointTo_comp] at hi
  have hj : Function.Injective (b.stalkMap (a (IsLocalRing.closedPoint (X.presheaf.stalk x)))).hom :=
    fun _ _ e => hi (congrArg (Scheme.stalkClosedPointTo a).hom e)
  have hr : _root_.IsReduced (X.presheaf.stalk ((a ≫ b) (IsLocalRing.closedPoint (X.presheaf.stalk x)))) :=
    isReduced_of_injective _ hj
  rwa [he] at hr

/-- A natural parametrization by positive loops which is surjective on local
rings forces reducedness. Apply it to each stalk and lift the loop coefficients
to a localization of a polynomial ring. -/
theorem reduced_of_loops {X : Scheme.{u}} (π : X ⟶ Spec (.of E))
    (p : ∀ (R : Type u) [CommRing R] [Algebra E R],
      GL (Fin r) (PowerSeries R) → (Spec (.of R) ⟶ X))
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
      (f : R →ₐ[E] S) A, p S (Matrix.GeneralLinearGroup.map (PowerSeries.map f.toRingHom) A) =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ p R A)
    (hs : ∀ (R : Type u) [CommRing R] [Algebra E R] [IsLocalRing R]
      (a : Spec (.of R) ⟶ X), a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap E R)) → ∃ A, p R A = a) :
    AlgebraicGeometry.IsReduced X := by
  suffices h : ∀ (R : CommRingCat.{u}) [IsLocalRing R] (a : Spec R ⟶ X),
      ∃ (T : Scheme.{u}) (_ : AlgebraicGeometry.IsReduced T)
        (b : Spec R ⟶ T) (c : T ⟶ X), a = b ≫ c by
    refine @isReduced_of_isReduced_stalk X ?_
    intro x
    obtain ⟨T,_,b,c,he⟩ := h _ (X.fromSpecStalk x)
    exact reduced_of_factors x b c he
  intro R _ a
  obtain ⟨g,hg⟩ := Spec.map_surjective (a ≫ π)
  let _ : Algebra E R := g.hom.toAlgebra
  obtain ⟨A,hA⟩ := hs R a
    (hg.symm.trans (by rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]))
  obtain ⟨S,_,_,_,f,B,hB⟩ := lift_loop E A
  exact ⟨Spec (.of S), inferInstance, Spec.map (CommRingCat.ofHom f.toRingHom), p S B,
    hA.symm.trans ((congrArg (p R) hB.symm).trans (hn S R f B))⟩

end Reduced

end Masullo.PartIV.Shtukas.SmithAux
