module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Parameter
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsError
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Away

/-!
# Degree-one surjectivity for a very small frame

Paper: Complete I.3.5.3.1–3, pp. 102–104, Sch1 §§3 and 9, BMS §5. The theorem
`frameAlpha_one_surjective_of_obligation` uses only the perfectoid Čech obligation
on the generic fibre. We use the given structure map throughout to define the scalars.

Multiplication by the tilted prime kills integral tilted first cohomology and is
invertible on the rational tilt. Thus the class maps to zero in rational tilted
cohomology. Lifting it through the boundary map for the cokernel of the constant
residues gives a symbol. Clearing a denominator of the symbol reduces the
construction of an Artin–Schreier root to one coefficient.
Integral evaluation represents this coefficient by a function on a frame level.

At this level we adjoin a root of `X ^ p - w ^ k * X - w ^ l * a` with positive
exponents and `w ^ N = p`, `k < N`. The root lies in the Jacobson radical of the
integral elements. Adding one gives a unit whose successive Kummer extensions can
be taken alongside the frame tower. All the maps to frame levels are faithfully
flat and finite étale, including on disconnected charts. A class killed at the
limit of this tower is therefore algebraic at a finite level. The formula
`frameAlpha_level` identifies its pullback with the required comparison class.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedSurjection
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
open Masullo.Complete.BettiLattices.ProperBeta
open KummerCircle AnalyticCover AnalyticFramedDescent AnalyticASRoot AnalyticCoker
open AnalyticImage AnalyticSurjection AnalyticLocalRoots AnalyticLocalRootsError
open scoped TensorProduct NormedField Valued nonZeroDivisors
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Algebra

private theorem jac_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.IsIntegral) {p : ℕ} (h : (p : A) ∈ Ring.jacobson A) :
    (p : B) ∈ Ring.jacobson B := by
  rw [← Ideal.jacobson_bot] at h ⊢
  refine Ideal.mem_sInf.mpr fun I hI ↦ ?_
  have : I.IsMaximal := hI.2
  have e : f (p : A) ∈ I := Ideal.mem_sInf.mp h (I := I.comap f)
    ⟨bot_le, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal f hf I⟩
  rwa [map_natCast] at e

private theorem jac_closure {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {p : ℕ} (h : (p : A) ∈ Ring.jacobson A) :
    (p : (integralClosure A B).toSubring) ∈ Ring.jacobson (integralClosure A B).toSubring :=
  jac_map (algebraMap A (integralClosure A B)) (fun x ↦ integralClosure.isIntegral x) h

private theorem jac_frame {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    [PeriodPair c] (E : smoothZ.FullSubcategory) :
    (p.val : (fibreTest c E).pair.plus) ∈ Ring.jacobson (fibreTest c E).pair.plus := by
  change (p.val : (affinePair c E).plus) ∈ Ring.jacobson (affinePair c E).plus
  rw [affinePair_plus]
  let A := CommAlgCat.carrier ((qTarget (QBase.period c)).obj E)
  have : IsAdicComplete (Ideal.span {(p.val : A)}) A := affineModel_complete c E
  let f := algebraMap A (GenericRing p.val A)
  exact jac_closure (jac_map f.rangeRestrict (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective)
    (IsAdicComplete.le_jacobson (Ideal.span {(p.val : A)}) (Ideal.subset_span (Set.mem_singleton _))))

private theorem jac_root {A : Type} [CommRing A] {x : A} {n : ℕ}
    (h : x ^ n ∈ Ring.jacobson A) : x ∈ Ring.jacobson A := by
  rw [← Ideal.jacobson_bot] at h ⊢
  exact Ideal.isRadical_jacobson _ ⟨n, h⟩

private theorem separant_unit {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {p N k : ℕ} (hp : 2 ≤ p) (hu : IsUnit (p : B)) (hj : (p : A) ∈ Ring.jacobson A)
    (w b : A) (hw : w ^ N = p) (hk : k < N) :
    IsUnit (separant p (f (w ^ k)) (f b)) := by
  have hwj := jac_root (x := w) (n := N) (hw ▸ hj : w ^ N ∈ Ring.jacobson A)
  let a := (1 - (p : A)) ^ (p - 1) - (w ^ (N - k)) ^ p * b ^ (p - 1)
  have ha : IsUnit a := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have e := (Ideal.Quotient.eq_zero_iff_mem).mpr hwj
    have e₁ := (Ideal.Quotient.eq_zero_iff_mem).mpr hj
    unfold a
    rw [map_sub, map_sub, map_pow, map_sub, map_one, e₁, sub_zero, one_pow,
      map_mul, map_pow, map_pow, e, zero_pow (Nat.sub_ne_zero_of_lt hk), zero_pow (by omega : p ≠ 0),
      zero_mul, sub_zero, sub_self]
  have hwU : IsUnit (f w) := (isUnit_pow_iff (by omega : N ≠ 0)).mp (by rw [← map_pow, hw, map_natCast]; exact hu)
  have e : separant p (f (w ^ k)) (f b) = f (-(w ^ k) ^ p * a) := by
    unfold a separant
    simp only [map_mul, map_neg, map_pow, map_sub, map_one, map_natCast]
    rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have he : (f w ^ k) ^ p * (f w ^ (N - k)) ^ p = (p : B) ^ p := by
      rw [← mul_pow, ← pow_add, Nat.add_sub_of_le hk.le, ← map_pow, hw, map_natCast]
    rw [← he]
    ring
  rw [e]
  rw [map_mul, map_neg, map_pow, map_pow]
  exact ((hwU.pow k).pow p).neg.mul (ha.map f)

variable {D : Test} {S : Type} [CommRing S] [Algebra D.R S]

private theorem root_integral {q : ℕ} (hq : 2 ≤ q) (a b : integralPart D S)
    {x : S} (hx : x ^ q - a.val * x = b.val) : x ∈ integralPart D S := by
  have hi : (integralPart D S).subtype.IsIntegralElem x := by
    refine ⟨rootPoly q a b, rootPoly_monic hq a b, ?_⟩
    simp only [rootPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Subring.subtype_apply, hx, sub_self]
  exact integral_trans (algebraMap D.pair.plus (integralClosure D.pair.plus S))
    (integralPart D S).subtype (fun x ↦ integralClosure.isIntegral x) hi

end Algebra

section Extensions

variable {D : Test}

/-- Finite étale algebras over the affinoid base. -/
private structure LevelRing (D : Test) where
  R : CommRingCat.{0}
  [alg : Algebra D.R R]
  [finite : Module.Finite D.R R]
  [etale : Algebra.Etale D.R R]

attribute [local instance] LevelRing.alg LevelRing.finite LevelRing.etale

private theorem finite_flat {A B : LevelRing D} (f : A.R →ₐ[D.R] B.R)
    (hf : Function.Injective f) : f.toRingHom.FaithfullyFlat := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower D.R A.R B.R := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Algebra.Etale A.R B.R := .of_restrictScalars D.R _ _
  have : Module.Finite A.R B.R := .of_restrictScalars_finite D.R _ _
  have he : f.toRingHom.Etale := RingHom.etale_algebraMap.mpr ‹_›
  have hm : f.toRingHom.Finite := RingHom.finite_algebraMap.mpr ‹_›
  exact RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨(RingHom.Etale.iff_flat_and_formallyUnramified.mp he).1, hm.to_isIntegral.comap_surjective hf⟩

private theorem extend_root (A : LevelRing D) {p : ℕ} (hp : 2 ≤ p)
    (a b : integralPart D A.R) (he : IsUnit (separant p a.val b.val)) :
    ∃ (B : LevelRing D) (f : A.R →ₐ[D.R] B.R) (x : integralPart D B.R), Function.Injective f ∧
      x ^ p - integralMap f a * x = integralMap f b := by
  let T := RootAlgebra p a.val b.val
  let i : A.R →+* T := rootBase p a.val b.val
  let := i.toAlgebra
  let := (i.comp (algebraMap D.R A.R)).toAlgebra
  have : IsScalarTower D.R A.R T := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite A.R T := RingHom.finite_algebraMap.mp (rootBase_finite hp _ _)
  have : Algebra.Etale A.R T := RingHom.etale_algebraMap.mp (rootBase_etale hp _ _ he)
  have : Module.Finite D.R T := .trans A.R _
  have : Algebra.Etale D.R T := .comp D.R A.R T
  let f := IsScalarTower.toAlgHom D.R A.R T
  have hx := theRoot_pow p a.val b.val
  exact ⟨⟨CommRingCat.of T⟩, f, ⟨_, root_integral hp (integralMap f a) (integralMap f b) hx⟩,
    (rootBase_faithfullyFlat hp _ _).injective, Subtype.ext hx⟩

/-- Tensoring over the common level preserves both injections by flatness. -/
private theorem extend_square {A B C : LevelRing D} (i : A.R →ₐ[D.R] B.R) (j : A.R →ₐ[D.R] C.R)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ (L : LevelRing D) (f : B.R →ₐ[D.R] L.R) (g : C.R →ₐ[D.R] L.R),
      Function.Injective f ∧ Function.Injective g ∧ f.comp i = g.comp j := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  have : IsScalarTower D.R A.R B.R := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : IsScalarTower D.R A.R C.R := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have : Algebra.Etale A.R B.R := .of_restrictScalars D.R _ _
  have : Algebra.Etale A.R C.R := .of_restrictScalars D.R _ _
  have : Module.Finite A.R C.R := .of_restrictScalars_finite D.R _ _
  let T := B.R ⊗[A.R] C.R
  have : Module.Finite D.R T := .trans B.R _
  have : Algebra.Etale D.R T := .comp D.R B.R T
  let f : B.R →ₐ[A.R] T := Algebra.TensorProduct.includeLeft
  let g : C.R →ₐ[A.R] T := Algebra.TensorProduct.includeRight
  exact ⟨⟨CommRingCat.of T⟩, f.restrictScalars D.R, g.restrictScalars D.R,
    Algebra.TensorProduct.includeLeft_injective hj, Algebra.TensorProduct.includeRight_injective hi,
    AlgHom.ext fun x ↦ (f.commutes x).trans (g.commutes x).symm⟩

/-- The initial extension supplies a root whose translate by one is a unit. -/
private theorem first_root (A : LevelRing D) {p N k l : ℕ} (hp : 2 ≤ p)
    (hu : IsUnit (p : D.R)) (hj : (p : D.pair.plus) ∈ Ring.jacobson D.pair.plus)
    (w b : integralPart D A.R) (hw : w ^ N = p) (hk : 0 < k) (hkN : k < N) (hl : 0 < l) :
    ∃ (B : LevelRing D) (f : A.R →ₐ[D.R] B.R) (x : integralPart D B.R), Function.Injective f ∧
      IsUnit x.val ∧ (x - 1) ^ p - integralMap f w ^ k * (x - 1) = integralMap f (w ^ l * b) := by
  have huA : IsUnit (p : A.R) := by simpa only [map_natCast] using hu.map (algebraMap D.R A.R)
  obtain ⟨B, f, x, hf, hx⟩ := extend_root A hp (w ^ k) (w ^ l * b)
    (separant_unit (integralPart D A.R).subtype hp huA (jac_closure hj) w (w ^ l * b) hw hkN)
  rw [map_pow, map_mul, map_pow] at hx
  have hwb : integralMap f w ∈ Ring.jacobson (integralPart D B.R) :=
    jac_root (n := N) (by rw [← map_pow, hw, map_natCast]; exact jac_closure hj)
  have hxj : x ∈ Ring.jacobson (integralPart D B.R) := by
    apply jac_root (n := p)
    rw [sub_eq_iff_eq_add.mp hx]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hwb l hl))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hwb k hk))
  have hunit := Ideal.isUnit_of_sub_one_mem_jacobson (x + 1) (by rwa [add_sub_cancel_right])
  refine ⟨B, f, x + 1, hf, hunit.map (integralPart D B.R).subtype, ?_⟩
  rw [add_sub_cancel_right, map_mul, map_pow, hx]

end Extensions

section Refinement
attribute [local instance] LevelRing.alg LevelRing.finite LevelRing.etale

variable {D : Test} (K : AlgebraTower D)

private def levelRing (n : ℕ) : LevelRing D := ⟨CommRingCat.of (K.level n)⟩

/-- An extension of a level carrying an integral function invertible on the generic fibre. -/
private structure LiftLevel (n : ℕ) where
  ring : LevelRing D
  incl : K.level n →ₐ[D.R] ring.R
  inj : Function.Injective incl
  x : integralPart D ring.R
  unit : IsUnit x.val

variable {K} {p : ℕ} {m : ℕ}

private structure LiftStep (p : ℕ) (U : LiftLevel K m) (V : LiftLevel K (m+1)) where
  f : U.ring.R →ₐ[D.R] V.ring.R
  inj : Function.Injective f
  square : f.comp U.incl = V.incl.comp (K.levelHom m.le_succ)
  power : V.x ^ p = integralMap f U.x

private theorem next_level (hp : 2 ≤ p) (hu : IsUnit (p : D.R))
    (ht : Function.Injective (K.levelHom m.le_succ)) (U : LiftLevel K m) :
    ∃ V, Nonempty (LiftStep p U V) := by
  obtain ⟨L, i, j, hi, hj, he⟩ := extend_square (A := levelRing K m) (B := U.ring)
    (C := levelRing K (m+1)) U.incl (K.levelHom m.le_succ) U.inj ht
  have hL : IsUnit (p : L.R) := by simpa only [map_natCast] using hu.map (algebraMap D.R L.R)
  obtain ⟨M, g, x, hg, hx⟩ := extend_root L hp 0 (integralMap i U.x)
    (separant_isUnit hL (U.unit.map i))
  rw [map_zero, zero_mul, sub_zero] at hx
  have hunit : IsUnit x.val := (isUnit_pow_iff (by omega : p ≠ 0)).mp
    (by change IsUnit (x ^ p).val; rw [hx]; exact (U.unit.map i).map g)
  exact ⟨⟨M, g.comp j, hg.comp hj, x, hunit⟩,
    ⟨g.comp i, hg.comp hi, congrArg g.comp he, hx⟩⟩

private structure RootSequence (p : ℕ) (K : AlgebraTower D) (m : ℕ) where
  level : ∀ n, LiftLevel K (m+n)
  step : ∀ n, LiftStep p (level n) (level (n+1))

private theorem sequence_exists (hp : 2 ≤ p) (hu : IsUnit (p : D.R))
    (ht : ∀ n : ℕ, Function.Injective (K.levelHom n.le_succ)) (U : LiftLevel K m) :
    ∃ Q : RootSequence p K m, Q.level 0 = U := by
  choose v hv using fun n (u : LiftLevel K n) ↦ next_level hp hu (ht n) u
  let L : ∀ n, LiftLevel K (m+n) := Nat.rec (motive := fun n ↦ LiftLevel K (m+n)) U
    (fun n ↦ v (m+n))
  exact ⟨⟨L, fun n ↦ (hv _ (L n)).some⟩, rfl⟩

end Refinement

section Spaces
attribute [local instance] LevelRing.alg LevelRing.finite LevelRing.etale
variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]
  {K : AlgebraTower D} {p m : ℕ}

local notation "hn" => test_noetherian D
local notation "νD" => ν_X D.space (test_noetherian D)
local notation "An" => AnalyticEtale.topology D.space
local notation "Pro" => ProEtale.analyticTopology D.space (test_noetherian D)
local notation "Ab₁" => (AddCommGrpCat : Type 2)

private theorem arrow_transition {A B : LevelRing D} (f : A.R →ₐ[D.R] B.R)
    (hf : Function.Injective f) :
    (analyticData D.space hn).transition (algebraArrow D f) := by
  let M := coordModel (D := D) (S := A.R) _ rfl
  let N := coordModel (D := D) (S := B.R) _ rfl
  rw [← coordModel_arrow (D := D) rfl rfl f _ rfl f.comp_algebraMap]
  exact ⟨affinoidFiniteEtale_of_chart (M.arrow_finite N _),
    M.arrow_surj N _ f.comp_algebraMap (finite_flat f hf)⟩

private def spaces (Q : RootSequence p K m) : ℕᵒᵖ ⥤ AnalyticEtale D.space :=
  Functor.ofOpSequence (X := fun n ↦ algebraSpace D (Q.level n).ring.R)
    (fun n ↦ algebraArrow D (Q.step n).f)

private theorem spaces_step (Q : RootSequence p K m) (n : ℕ) :
    (spaces Q).map (homOfLE n.le_succ).op = algebraArrow D (Q.step n).f :=
  Functor.ofOpSequence_map_homOfLE_succ (X := fun n ↦ algebraSpace D (Q.level n).ring.R)
    (fun n ↦ algebraArrow D (Q.step n).f) n

private theorem transitions (Q : RootSequence p K m) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (analyticData D.space hn).transition ((spaces Q).map f) := by
  refine sequence_transitions (analyticData D.space hn) (spaces Q) (fun n ↦ ?_) f
  rw [spaces_step]
  exact arrow_transition (A := (Q.level n).ring) (B := (Q.level (n+1)).ring) _ (Q.step n).inj

private def projection (Q : RootSequence p K m) (T : SpaceTower K) (n : ℕ) :
    (spaces Q).obj (op n) ⟶ T.space.obj (op (m+n)) :=
  algebraArrow D (Q.level n).incl ≫ (T.chart (m+n)).inv

private theorem projection_step (Q : RootSequence p K m) (T : SpaceTower K) (n : ℕ) :
    (spaces Q).map (homOfLE n.le_succ).op ≫ projection Q T n =
      projection Q T (n+1) ≫ T.space.map (homOfLE (m+n).le_succ).op := by
  have h := eq_algebraArrow _ (T.spaceMap_functions (m+n).le_succ)
  apply (cancel_mono (T.chart (m+n)).hom).mp
  erw [spaces_step, projection, projection, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, algebraArrow_comp, (Q.step n).square, ← algebraArrow_comp, ← h,
    Category.assoc, Category.assoc]
  rfl

private theorem sequence_natural {C : Type 1} [Category.{0} C] {A B : ℕᵒᵖ ⥤ C}
    (π : ∀ n : ℕ, A.obj (op n) ⟶ B.obj (op n))
    (h : ∀ n : ℕ, A.map (homOfLE n.le_succ).op ≫ π n = π (n+1) ≫ B.map (homOfLE n.le_succ).op)
    {i j : ℕᵒᵖ} (f : i ⟶ j) : A.map f ≫ π j.unop = π i.unop ≫ B.map f := by
  obtain ⟨n⟩ := i
  obtain ⟨k⟩ := j
  have e : k ≤ n := leOfHom f.unop
  induction e with
  | refl =>
    rw [Subsingleton.elim f (𝟙 _), A.map_id, B.map_id, Category.id_comp, Category.comp_id]
  | @step l e ih =>
    rw [Subsingleton.elim f ((homOfLE l.le_succ).op ≫ (homOfLE e).op), A.map_comp,
      B.map_comp, Category.assoc, ih, ← Category.assoc, h, Category.assoc]

private theorem projection_map (Q : RootSequence p K m) (T : SpaceTower K) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (spaces Q).map f ≫ projection Q T j.unop =
      projection Q T i.unop ≫ T.space.map ((shift m).map f) :=
  sequence_natural (A := spaces Q) (B := shift m ⋙ T.space) (projection Q T) (projection_step Q T) f

private def rootObject (Q : RootSequence p K m) := proTower hn (spaces Q) (transitions Q)

private def rootLeg (Q : RootSequence p K m) (n : ℕ) : rootObject Q ⟶ (νD).obj ((spaces Q).obj (op n)) :=
  proLeg hn (spaces Q) (transitions Q) n

private def rootCone (Q : RootSequence p K m) (T : SpaceTower K) : Cone (shift m ⋙ T.space ⋙ νD) where
  pt := rootObject Q
  π :=
    { app k := rootLeg Q k.unop ≫ (νD).map (projection Q T k.unop)
      naturality i j f := by
        have e : rootLeg Q i.unop ≫ (νD).map ((spaces Q).map f) = rootLeg Q j.unop :=
          proLeg_step hn (spaces Q) (transitions Q) (leOfHom f.unop)
        exact (Category.id_comp _).trans ((congrArg (· ≫ _) e.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((νD).map_comp _ _).symm.trans
            ((congrArg (νD).map (projection_map Q T f)).trans ((νD).map_comp _ _)))).trans
              (Category.assoc _ _ _).symm))) }

private def rootMap (Q : RootSequence p K m) (T : SpaceTower K) : rootObject Q ⟶ T.limitSpace :=
  (shiftLimit hn T.space T.transition m).lift (rootCone Q T)

private theorem rootMap_leg (Q : RootSequence p K m) (T : SpaceTower K) (n : ℕ) :
    rootMap Q T ≫ proLeg hn T.space T.transition (m+n) =
      rootLeg Q n ≫ (νD).map (projection Q T n) :=
  (shiftLimit hn T.space T.transition m).fac (rootCone Q T) (op n)

private theorem image_stage (Q : RootSequence p K m) (T : SpaceTower K)
    (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A] (n : ℕ)
    (z : Sheaf.H.{2} ((constantSheaf ((An).over (T.space.obj (op (m+n)))) Ab₁).obj A) 1)
    (hz : restrictOver.{2} An (projection Q T n) 1 A z = 0) :
    ∃ x, T.levelToPro hp (m+n) 1 A x = stageToPro hn T.space T.transition (m+n) 1 A z := by
  let f := (Q.level n).incl
  let := f.toRingHom.toAlgebra
  have : IsScalarTower D.R (K.level (m+n)) (Q.level n).ring.R :=
    .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have hf := finite_flat (A := levelRing K (m+n)) (B := (Q.level n).ring) f (Q.level n).inj
  have hs : Function.Surjective (sp f.toRingHom) :=
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hf).2
  obtain ⟨x, hx⟩ := levelMap_one_of_restrict D (K.model (m+n)) (spaceModel D (Q.level n).ring.R)
    hp A hs (algebraArrow D f) (algebraArrow_functions D f)
    (restrictOver.{2} An (T.chart (m+n)).inv 1 A z)
    ((restrictOver_comp An _ _ 1 A z).trans hz)
  refine ⟨x, ?_⟩
  refine congrArg (stageToPro hn T.space T.transition (m+n) 1 A)
    ((congrArg (restrictOver.{2} An (T.chart (m+n)).hom 1 A) hx).trans ?_)
  refine (restrictOver_comp An _ _ 1 A z).trans ?_
  rw [Iso.hom_inv_id, restrictOver_id]

/-- Vanishing on the refined tower descends to a finite étale extension of one level. -/
private theorem image (Q : RootSequence p K m) (T : SpaceTower K)
    (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (y : Sheaf.H.{2} ((constantSheaf ((Pro).over T.limitSpace) Ab₁).obj A) 1)
    (hy : restrictOver.{2} Pro (rootMap Q T) 1 A y = 0) :
    ∃ n x, T.levelToPro hp n 1 A x = y := by
  let := AnalyticEtale.finiteLimits hn
  obtain ⟨k, w, hw⟩ := stageToPro_surjective hn T.space T.transition T.space_affinoid 1 A y
  let z := restrictOver.{2} An (T.space.map (homOfLE (Nat.le_add_left k m)).op) 1 A w
  have hz : stageToPro hn T.space T.transition (m+k) 1 A z = y :=
    (stageToPro_restrict hn T.space T.transition (Nat.le_add_left k m) 1 A w).trans hw
  have he : stageToPro hn (spaces Q) (transitions Q) k 1 A
      (restrictOver.{2} An (projection Q T k) 1 A z) = 0 := by
    refine (pullOver_restrictOver A 1 (projection Q T k) (rootLeg Q k)
      (rootMap Q T ≫ proLeg hn T.space T.transition (m+k)) (rootMap_leg Q T k).symm z).trans ?_
    exact (restrictOver_comp Pro (rootMap Q T) (proLeg hn T.space T.transition (m+k)) 1 A _).symm.trans
      ((congrArg (restrictOver.{2} Pro (rootMap Q T) 1 A) hz).trans hy)
  obtain ⟨l, h, hl⟩ := stageToPro_eq_zero hn (spaces Q) (transitions Q)
    (fun n ↦ spaceModel_affinoid D (Q.level n).ring.R) k 1 A _ he
  obtain ⟨x, hx⟩ := image_stage Q T hp A l
    (restrictOver.{2} An (T.space.map ((shift m).map (homOfLE h).op)) 1 A z) (by
      refine (restrictOver_comp An _ _ 1 A z).trans ?_
      refine (congrArg (fun f ↦ restrictOver.{2} An f 1 A z)
        (projection_map Q T (homOfLE h).op).symm).trans ?_
      exact (restrictOver_comp An _ _ 1 A z).symm.trans hl)
  exact ⟨_, x, hx.trans ((stageToPro_restrict hn T.space T.transition
    (Nat.add_le_add_left h m) 1 A z).trans hz)⟩

end Spaces

section Values
attribute [local instance] LevelRing.alg LevelRing.finite LevelRing.etale
variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]
  [HasFiniteLimits (AnalyticEtale D.space)] {K : AlgebraTower D} {p m : ℕ}

local notation "hn" => test_noetherian D
local notation "νD" => ν_X D.space (test_noetherian D)
local notation "S" => analyticData D.space hn
local notation "Γ" => analyticPlus D.space
local notation "I" => integralPresheaf S Γ

private def value {A : Type} [CommRing A] [Algebra D.R A] [Module.Finite D.R A]
    [Algebra.Etale D.R A] {U : AnalyticProEtale D.space hn}
    (r : U ⟶ (νD).obj (algebraSpace D A)) :
    integralPart D A →+* (I).obj (op U) :=
  (stageMap S Γ r).hom.comp (plusCoord D A).symm.toRingHom

private theorem value_map {A B : LevelRing D} (f : A.R →ₐ[D.R] B.R)
    {U V : AnalyticProEtale D.space hn} (r : U ⟶ (νD).obj (algebraSpace D A.R))
    (s : V ⟶ (νD).obj (algebraSpace D B.R)) (g : V ⟶ U)
    (h : g ≫ r = s ≫ (νD).map (algebraArrow D f)) (x : integralPart D A.R) :
    ((I).map g.op).hom (value r x) = value s (integralMap f x) := by
  have e := plusCoord_natural f ((plusCoord D A.R).symm x)
  rw [RingEquiv.apply_symm_apply] at e
  refine (stageMap_source_apply S Γ g r _).trans ?_
  refine (congrArg (fun r ↦ (stageMap S Γ r).hom ((plusCoord D A.R).symm x)) h).trans ?_
  refine (stageMap_target_apply S Γ s (algebraArrow D f) _).symm.trans ?_
  exact congrArg (stageMap S Γ s).hom ((plusCoord D B.R).eq_symm_apply.mpr e)

private def baseLeg (T : SpaceTower K) (n : ℕ) :
    T.limitSpace ⟶ (νD).obj (algebraSpace D (K.level n)) :=
  proLeg hn T.space T.transition n ≫ (νD).map (T.chart n).hom

private theorem base_exists (T : SpaceTower K) (x : (I).obj (op T.limitSpace)) :
    ∃ (n : ℕ) (a : integralPart D (K.level n)), value (baseLeg T n) a = x := by
  obtain ⟨n, y, rfl⟩ := stage_exists S Γ (U := T.limitSpace) (towerStages T.space) x
  let z := ((Γ).map (T.chart n.unop).inv.op).hom y
  refine ⟨n.unop, plusCoord D _ z, ?_⟩
  change (stageMap S Γ (baseLeg T n.unop)).hom ((plusCoord D _).symm (plusCoord D _ z)) = _
  exact (congrArg (stageMap S Γ (baseLeg T n.unop)).hom ((plusCoord D _).symm_apply_apply z)).trans (by
    refine (stageMap_target_apply S Γ (baseLeg T n.unop) (T.chart n.unop).inv y).trans ?_
    erw [baseLeg, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl)

private theorem root_value (Q : RootSequence p K m) (T : SpaceTower K) (a : integralPart D (K.level m)) :
    ((I).map (rootMap Q T).op).hom (value (baseLeg T m) a) =
      value (rootLeg Q 0) (integralMap (Q.level 0).incl a) := by
  refine value_map (A := levelRing K m) (B := (Q.level 0).ring) _ _ _ _ ?_ _
  have e := rootMap_leg Q T 0
  erw [baseLeg, ← Category.assoc, e, Category.assoc, ← Functor.map_comp, projection,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem root_power (Q : RootSequence p K m) (n : ℕ) :
    value (rootLeg Q (n+1)) (Q.level (n+1)).x ^ p = value (rootLeg Q n) (Q.level n).x := by
  rw [← map_pow, (Q.step n).power]
  have e : rootLeg Q (n+1) ≫ (νD).map ((spaces Q).map (homOfLE n.le_succ).op) = rootLeg Q n :=
    proLeg_step hn (spaces Q) (transitions Q) n.le_succ
  rw [spaces_step] at e
  have h := value_map (A := (Q.level n).ring) (B := (Q.level (n+1)).ring) (Q.step n).f
    (rootLeg Q n) (rootLeg Q (n+1)) (𝟙 _) ((Category.id_comp _).trans e.symm) (Q.level n).x
  erw [op_id, CategoryTheory.Functor.map_id] at h
  exact h.symm

end Values

section Roots
attribute [local instance] LevelRing.alg LevelRing.finite LevelRing.etale
variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]
  [HasFiniteLimits (AnalyticEtale D.space)] {K : AlgebraTower D} (T : SpaceTower K)
  {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "hn" => test_noetherian D
local notation "S" => analyticData D.space hn
local notation "Γ" => analyticPlus D.space
local notation "I" => integralPresheaf S Γ
local notation "G" => tiltedSheaf S Γ p.val
variable (b : 𝒪[Cyclo.C c] →+* (analyticPlus D.space).obj (op (⊤_ (AnalyticEtale D.space))))
local notation "t" => tiltParameter S Γ c b (primeFlat c)
local notation "R" => rationalTilt S Γ c b (primeFlat c)

private theorem prime_at (m n : ℕ) :
    ∃ w : integralPart D (K.level m), w ^ p.val ^ n = p.val ∧
      value (baseLeg T m) w = proScalar S Γ c b T.limitSpace (primeRoots c n) := by
  let φ := stageScalar Γ c b (algebraSpace D (K.level m))
  refine ⟨plusCoord D _ (φ (primeRoots c n)), ?_, ?_⟩
  · rw [← map_pow, ← map_pow, primeRoots_prime, map_natCast, map_natCast]
  · change (stageMap S Γ (baseLeg T m)).hom
      ((plusCoord D _).symm (plusCoord D _ (φ (primeRoots c n)))) = _
    exact (congrArg (stageMap S Γ (baseLeg T m)).hom
      ((plusCoord D _).symm_apply_apply (φ (primeRoots c n)))).trans (stageMap_scalar _ _)

private theorem transport_equation {A B C H : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing H]
    (i : A →+* B) (v : A →+* C) (u : B →+* H) (r : C →+* H)
    (hv : ∀ x, r (v x) = u (i x)) {x : B} {w a : A} {s : C} {z : H} {p k l : ℕ}
    (hw : v w = s) (hz : r s = z) (e : (x - 1) ^ p - i w ^ k * (x - 1) = i (w ^ l * a)) :
    (u x - 1) ^ p - z ^ k * (u x - 1) = r (s ^ l * v a) := by
  have h := congrArg u e
  rw [map_sub, map_pow, map_sub, map_one, map_mul, map_pow, map_sub, map_one] at h
  rw [← hz, ← hw, hv, ← map_pow v, ← map_mul v, hv]
  exact h

private theorem solve_function
    (hu : IsUnit (p.val : D.R)) (hj : (p.val : D.pair.plus) ∈ Ring.jacobson D.pair.plus)
    (ht : ∀ n : ℕ, Function.Injective (K.levelHom n.le_succ))
    {n k l : ℕ} (hk : 0 < k) (hkN : k < p.val ^ n) (hl : 0 < l)
    (a : (I).obj (op T.limitSpace)) :
    ∃ (m : ℕ) (Q : RootSequence p.val K m) (y : (I).obj (op (rootObject Q))),
      y ^ p.val - proScalar S Γ c b (rootObject Q) (primeRoots c n) ^ k * y =
        ((I).map (rootMap Q T).op).hom (proScalar S Γ c b T.limitSpace (primeRoots c n) ^ l * a) ∧
      ∃ x : (G).obj.obj (op (rootObject Q)),
        classHom S Γ p (rootObject Q) y = coefficient S Γ p.val n (op (rootObject Q)) x := by
  obtain ⟨m, a, rfl⟩ := base_exists T a
  obtain ⟨w, hw, ew⟩ := prime_at T c b m n
  obtain ⟨B, f, x, hf, hx, e⟩ := first_root (levelRing K m) hp.out.two_le hu hj w a hw hk hkN hl
  obtain ⟨Q, hQ⟩ := sequence_exists hp.out.two_le hu ht (m := m) ⟨B, f, hf, x, hx⟩
  have eQ : ((Q.level 0).x - 1) ^ p.val -
      integralMap (Q.level 0).incl w ^ k * ((Q.level 0).x - 1) =
      integralMap (Q.level 0).incl (w ^ l * a) := by rw [hQ]; exact e
  let σ (j : ℕ) := value (rootLeg Q j) (Q.level j).x
  refine ⟨m, Q, σ 0 - 1, ?_, ?_⟩
  · exact transport_equation (integralMap (Q.level 0).incl) (value (baseLeg T m))
      (value (rootLeg Q 0)) ((I).map (rootMap Q T).op).hom (root_value Q T) ew
      (proScalar_map (b := b) (rootMap Q T) (primeRoots c n)) eQ
  · obtain ⟨z, hz⟩ := exists_section_of_roots S Γ c b n σ (root_power Q)
    exact ⟨z - 1, by rw [map_sub, map_one, map_sub, map_one, hz]⟩

/-- Taking the exponent one larger than the denominator keeps both exponents positive. -/
private theorem solve_coefficient
    (hu : IsUnit (p.val : D.R)) (hj : (p.val : D.pair.plus) ∈ Ring.jacobson D.pair.plus)
    (ht : ∀ n : ℕ, Function.Injective (K.levelHom n.le_succ))
    (a : (G).obj.obj (op T.limitSpace)) (d : ℕ)
    (he : ∀ n, ∃ f, classHom S Γ p T.limitSpace f = coefficient S Γ p.val n (op T.limitSpace) a) :
    ∃ (m : ℕ) (Q : RootSequence p.val K m) (j n : ℕ), d ≤ p.val * j ∧ p.val * j < p.val ^ n ∧
      ∃ x, IsCoefficientRoot S Γ c b (rootObject Q) (((G).obj.map (rootMap Q T).op).hom a) d j n x := by
  let j := d+1
  let n := p.val * j
  have h₁ : d < p.val * j := lt_of_lt_of_le d.lt_succ_self (Nat.le_mul_of_pos_left _ hp.out.pos)
  have h₂ : p.val * j < p.val ^ n := Nat.lt_pow_self hp.out.one_lt
  have h₃ : j * (p.val - 1) < p.val ^ n :=
    lt_of_le_of_lt ((Nat.mul_le_mul_left j (Nat.sub_le p.val 1)).trans (Nat.mul_comm _ _).le) h₂
  obtain ⟨f, hf⟩ := he n
  obtain ⟨m, Q, y, hy, x, hx⟩ := solve_function T c b hu hj ht
    (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hp.out.one_lt)) h₃ (Nat.sub_pos_of_lt h₁) f
  refine ⟨m, Q, j, n, h₁.le, h₂, x, isCoefficientRoot_of_function
    (((I).map (rootMap Q T).op).hom (proScalar S Γ c b T.limitSpace (primeRoots c n) ^
      (p.val*j-d) * f)) y ?_ hx ?_⟩
  · erw [← classHom_map, map_mul, map_pow, hf, map_mul, map_pow, classHom_map, proScalar_map,
      map_mul, map_pow, coefficient_parameter]
    exact congrArg (_ * ·) (coefficient_map S Γ p.val (rootMap Q T).op n a)
  · rw [sub_eq_zero.mpr hy]; exact dvd_zero _

private theorem map_denominator {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {a z w : A} {v : B} {d : ℕ} (ha : a = z * w ^ d) (hw : f w = v) :
    v ^ d * f z = f a := by rw [ha, map_mul, map_pow, hw, mul_comm]

private theorem solve_rational
    (hD : IsPseudoUniformizer (p.val : D.R)) (hj : (p.val : D.pair.plus) ∈ Ring.jacobson D.pair.plus)
    (ht : ∀ n : ℕ, Function.Injective (K.levelHom n.le_succ))
    (he : ∀ (a : (G).obj.obj (op T.limitSpace)) (n : ℕ),
      ∃ f, classHom S Γ p T.limitSpace f = coefficient S Γ p.val n (op T.limitSpace) a)
    (z : (R).obj.obj (op T.limitSpace)) :
    ∃ (m : ℕ) (Q : RootSequence p.val K m) (y : (R).obj.obj (op (rootObject Q))),
      y ^ p.val - y = ((R).obj.map (rootMap Q T).op).hom z := by
  have geom := analytic_stageGeometry D c hD b
  have hqc : (ProEtaleSite S).IsQuasiCompactObject T.limitSpace :=
    ProEtaleAcyclicity.chart_qc _ (ProEtaleAcyclicity.analyticGeometry _ hn)
      (ProEtaleAcyclicity.analytic_charts _ hn)
      ⟨ℕᵒᵖ, inferInstance, inferInstance, towerStages T.space, fun r ↦ T.transition r,
        fun i ↦ T.space_affinoid i.unop⟩
  obtain ⟨d, a, ha⟩ := away_exists_denominator G t
    (tilted_regular S c Γ b geom.regular (primeFlat c) (primeFlat_ne_zero c)) hqc z
  obtain ⟨m, Q, j, n, hd, hn₁, x, hx⟩ := solve_coefficient T c b hD.isUnit hj ht a d (he a)
  let r := rootMap Q T
  obtain ⟨y, _, _, hy⟩ := root_of_coefficientRoot geom hd hn₁ (((R).obj.map r.op).hom z) _ x (by
    have e₁ := away_natural G t r ((t).val (op T.limitSpace))
    rw [GlobalSection.map_val] at e₁
    exact (map_denominator ((R).obj.map r.op).hom ha e₁).trans (away_natural G t r a)) hx
  exact ⟨m, Q, y, hy⟩

end Roots

section Evaluation

private theorem completion_nonunit {A : Type} [CommRing A] (p : ℕ) (h : ¬ IsUnit (p : A)) :
    ¬ IsUnit (p : AdicCompletion (Ideal.span {(p : A)}) A) := by
  let I := Ideal.span {(p : A)}
  have : I ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp h
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr this
  let f : AdicCompletion I A →+* A ⧸ I :=
    (completionMod p A).toRingHom.comp (Ideal.Quotient.mk _)
  intro hu
  have e := hu.map f
  have hp : (p : A ⧸ I) = 0 := (map_natCast (Ideal.Quotient.mk I) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  rw [map_natCast, hp] at e
  exact e.ne_zero rfl

private theorem tower_nonunit {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]
    {K : AlgebraTower D} (T : SpaceTower K) {p : ℕ}
    (hj : (p : D.pair.plus) ∈ Ring.jacobson D.pair.plus) (ht : ∀ n, Nontrivial (K.level n)) :
    ¬ IsUnit (p : analyticPlusRing (test_noetherian D) p T.limitSpace) := by
  let := AnalyticEtale.finiteLimits (test_noetherian D)
  let S := analyticData D.space (test_noetherian D)
  let Γ := analyticPlus D.space
  refine completion_nonunit (A := (integralPresheaf S Γ).obj (op T.limitSpace)) p fun hu ↦ ?_
  obtain ⟨j, r, hr⟩ := stage_divides S Γ (U := T.limitSpace) (towerStages T.space)
    (i := op 0) (p : Γ.obj (op (T.space.obj (op 0)))) 1 (by
      erw [map_natCast]
      exact hu.dvd)
  erw [map_natCast, map_one] at hr
  let f := (plusCoord D (K.level j.unop)).toRingHom.comp (Γ.map (T.chart j.unop).inv.op).hom
  have e := (isUnit_of_dvd_one hr).map f
  erw [map_natCast] at e
  have := ht j.unop
  have h : (p : integralPart D (K.level j.unop)) ∈ Ring.jacobson (integralPart D (K.level j.unop)) :=
    jac_closure hj
  rw [← Ideal.jacobson_bot] at h
  exact bot_ne_top (Ideal.jacobson_eq_top_iff.mp (Ideal.eq_top_of_isUnit_mem _ h e))

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "Dc" => fibreTest c E
local notation "hn" => test_noetherian Dc
local notation "Sc" => analyticData (Test.space Dc) hn
local notation "Γc" => analyticPlus (Test.space Dc)

/-- Paper: Complete I.3.5.3.2, p. 103. On a nonempty chart the finite torsors have
nonzero rings. Thus the prime remains a nonunit in completed integral functions. -/
theorem frameObject_nonunit [Nontrivial (fibreTest c E).R] :
    ¬ IsUnit (p.val : analyticPlusRing hn p.val (frameObject c F)) := by
  refine tower_nonunit (frameSpaces c F) (jac_frame c E) fun n ↦ ?_
  have : NeZero (p.val ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := frameAction c F n
  have := frameAction_comm c F n
  obtain ⟨h, _, _⟩ := Algebra.isFiniteEtaleTorsor_iff.mp (frameLevel_torsor c F n)
  exact ((faithfulSMul_iff_algebraMap_injective _ _).mp h).nontrivial

/-- Paper: Complete I.3.5.3.1–2, pp. 102–103, BMS §5. The frame object is affinoid
perfectoid. Its completed ring is identified via the single-factor fibre power. -/
theorem frameObject_admissible :
    AdmissibleAffinoidPerfectoid hn p.val (frameObject c F) := by
  let := AnalyticEtale.finiteLimits hn
  obtain ⟨i, hi, _⟩ := (frameFibrePowers c F 0).fibre
  obtain ⟨_, R, ⟨e⟩, hR⟩ := FixedCech.frameFibrePowers_admissible c E F 0
  refine ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, towerStages (frameTower c F),
    fun r ↦ (frameSpaces c F).transition r, fun j ↦ ?_⟩,
    R, ⟨(completedColimit Sc Γc p.val).mapIso (asIso i).op ≪≫ e⟩, hR⟩
  obtain ⟨A, _, he⟩ := (frameSpaces c F).space_affinoid j.unop
  exact ⟨A, he⟩

end Evaluation

section Cokernel
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

/-- The cokernel boundary supplies a single symbol whose roots kill the given class. -/
private theorem killing_symbol {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    (V : C) (G : Sheaf J CommRingCat.{1}) (p : ℕ) [Fact p.Prime]
    (h : ∀ X, (p : G.obj.obj X) = 0) (hi : LocallyTrivialIdempotents G) (hz : LocallyNontrivial G)
    (y : Sheaf.H.{2} ((constantSheaf (J.over V) AddCommGrpCat.{1}).obj (Zm p)) 1)
    (hy : Sheaf.H.map.{2} (sliceUnit J V (residues G p h)) 1 y = 0) :
    ∃ z : G.obj.obj (op V), ∀ {U : C} (r : U ⟶ V) (x : G.obj.obj (op U)),
      x ^ p - x = (G.obj.map r.op).hom z → restrictOver.{2} J r 1 (Zm p) y = 0 := by
  have := residues_mono p h hz
  obtain ⟨a, rfl⟩ := exists_lift J V (residues G p h) y hy
  exact ⟨symbol J V _ _ (residues_artinSchreier G p h) a, fun r x hx ↦
    (restrictOver_boundary_iff J V _ _ _ (residues_exact p h hi) a r).mpr ⟨x, hx⟩⟩

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]
  [HasFiniteLimits (AnalyticEtale D.space)] {K : AlgebraTower D} (T : SpaceTower K)
  {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[Cyclo.C c] →+* (analyticPlus D.space).obj (op (⊤_ (AnalyticEtale D.space))))

local notation "hn" => test_noetherian D
local notation "S" => analyticData D.space hn
local notation "Γ" => analyticPlus D.space
local notation "G" => tiltedSheaf S Γ p.val
local notation "t" => tiltParameter S Γ c b (primeFlat c)

/-- Integral evaluation and annihilation suffice to descend every class to an algebraic
class on some level of the given tower. -/
private theorem tower_image
    (hD : IsPseudoUniformizer (p.val : D.R)) (hj : (p.val : D.pair.plus) ∈ Ring.jacobson D.pair.plus)
    (ht : ∀ n : ℕ, Function.Injective (K.levelHom n.le_succ))
    (he : ∀ (a : (G).obj.obj (op T.limitSpace)) (n : ℕ),
      ∃ f, classHom S Γ p T.limitSpace f = coefficient S Γ p.val n (op T.limitSpace) a)
    (hk : (objectCohomology (ProEtaleSite S) T.limitSpace 1).map (multiply G t) = 0)
    (y : T.limitCohomology p.val 1) :
    ∃ n x, T.levelToPro hD n 1 (Zm p.val) x = y := by
  have geom := analytic_stageGeometry D c hD b
  have hG : ∀ X, (p.val : (G).obj.obj X) = 0 := by
    intro X
    refine coefficient_ext S Γ p.val fun n ↦ ?_
    exact (map_natCast (coefficient S Γ p.val n X) p.val).trans
      ((mod_prime (p := p) S Γ X.unop).trans (map_zero _).symm)
  have hy := unit_class_eq_zero (ProEtaleSite S) p.val T.limitSpace (toRationalTilt S Γ c b (primeFlat c))
    hG (rationalTilt_prime geom) t (fun X ↦ away_isUnit G t X.unop) hk y
  obtain ⟨z, hz⟩ := killing_symbol T.limitSpace _ p.val (rationalTilt_prime geom)
    (rationalTilt_idempotents geom) (rationalTilt_nontrivial geom) y hy
  obtain ⟨m, Q, x, hx⟩ := solve_rational T c b hD hj ht he z
  have : Finite (Zm p.val) := inferInstanceAs (Finite (ULift (ZMod p.val)))
  exact image Q T hD (Zm p.val) y (hz (rootMap Q T) x hx)

end Cokernel

section Main
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "Dc" => fibreTest c E
local notation "hn" => test_noetherian Dc
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) hn
local notation "U" => frameObject c F

/-- Evaluation represents every individual coefficient by a function before completion. -/
private theorem represent_coefficient {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (Y : AnalyticProEtale X hX) [hN : Fact (¬ IsUnit (p.val : analyticPlusRing hX p.val Y))]
    (he : Function.Surjective (analyticTiltEvaluation hX p Y)) :
    letI := AnalyticEtale.finiteLimits hX
    let S := analyticData X hX
    ∀ (a : (tiltedSheaf S (analyticPlus X) p.val).obj.obj (op Y)) (n : ℕ),
      ∃ f, classHom S (analyticPlus X) p Y f = coefficient S (analyticPlus X) p.val n (op Y) a := by
  let := AnalyticEtale.finiteLimits hX
  let S := analyticData X hX
  let Γ := analyticPlus X
  let e : ModP (analyticPlusRing hX p.val Y) p.val ≃+*
      ModP ((integralPresheaf S Γ).obj (op Y)) p.val :=
    completionMod p.val ((integralPresheaf S Γ).obj (op Y))
  intro _ a n
  obtain ⟨x, rfl⟩ := he a
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e (PreTilt.coeff n x))
  refine ⟨y, Eq.trans ?_ (@tiltEvaluation_coeff _ _ _ S p hp Γ (op Y)
    (analyticPlusRing hX p.val Y) _ hN e x n).symm⟩
  exact congrArg (fun t ↦ ((toMod S Γ p.val).app (op Y)).hom (ULift.up t)) hy

open Masullo.Foundations.PrismaticSite.EnlargedKummer
variable [Nontrivial (fibreTest c E).R]

/-- Paper: Complete I.3.5.3.1–3, pp. 102–104, Sch1 §§3 and 9, BMS Lemma 5.5.
Surjectivity in degree one from the integral evaluation and annihilation by the tilted
prime in degree one. No hypothesis on sections over auxiliary covers is required. -/
theorem frameAlpha_one_surjective_of_eval
    {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (he : letI : Fact (¬ IsUnit (p.val : analyticPlusRing hn p.val U)) := ⟨frameObject_nonunit c F⟩
          Function.Surjective (analyticTiltEvaluation hn p U))
    (hk : (objectCohomology Pro U 1).map (scalarAction (F := analyticTilted hn p.val)
      (analyticTiltScalars c (geometricScalars c u) hn) (primeFlat c)) = 0) :
    Function.Surjective (frameAlpha c F p.val 1) := by
  let := AnalyticEtale.finiteLimits hn
  have : Fact (¬ IsUnit (p.val : analyticPlusRing hn p.val U)) := ⟨frameObject_nonunit c F⟩
  have ht (n : ℕ) : Function.Injective ((frameAlgebras c F).levelHom n.le_succ) :=
    (kummerStep_faithfullyFlat c (coeff c F) (frameUnits c F) n).injective
  intro y
  obtain ⟨n, x, hx⟩ := tower_image (frameSpaces c F) c
    (analyticScalars c (geometricScalars c u) hn) (fibreTest_uniformizer c E) (jac_frame c E) ht
    (represent_coefficient hn U he) hk y
  exact ⟨_, (frameAlpha_level c F p.val 1 n x).trans hx⟩

/-- Paper: Complete I.3.5.3.1–3, pp. 102–104, Sch1 Theorem 9.3, BMS Lemma 5.5.
It suffices to have the perfectoid Čech data on a collection containing the frame object. -/
theorem frameAlpha_one_surjective_of_cechData
    {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) hn)}
    (H : PerfectoidCechData c hn u B) (hB : U ∈ B) :
    Function.Surjective (frameAlpha c F p.val 1) := by
  have hN : Fact (¬ IsUnit (p.val : analyticPlusRing hn p.val U)) := ⟨frameObject_nonunit c F⟩
  exact frameAlpha_one_surjective_of_eval c F (u := u)
    (H.evaluation hB (specialMap_unfolded hn U hN.out)).2
    (H.higher hB 1 one_pos (primeFlat c) (primeFlat_nonunit c))

/-- Paper: Complete I.3.5.3.1–3, pp. 102–104, Sch1 Theorem 9.3, BMS §5.
For every very small frame on a nonempty affine chart, the perfectoid Čech obligation
implies surjectivity of the comparison map in degree one with coefficients ℤ/p. -/
theorem frameAlpha_one_surjective_of_obligation
    {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (H : PerfectoidCechObligation c hn u) :
    Function.Surjective (frameAlpha c F p.val 1) := by
  obtain ⟨B, hB, h⟩ := H
  exact frameAlpha_one_surjective_of_cechData c F h (hB _ (frameObject_admissible c F))

end Main
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedSurjection
