module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality
import Masullo.GeneralBases.Sec6_Zariski
import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Compare
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Strings
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Algebra.Homology.DerivedCategory.InjectiveResolutionDerived
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! # Affine crystalline pullback in Complete II.2.3.2.1

On an affine scheme the thickenings of the whole chart map both to the
small site (in ring direction) and to the category of all affine points
with a thickening. Both functors have right adjoints. On a point with
closed ring S and ambient ring D, the latter adjoint takes the fibre
product of D with the ring of the whole chart over S. Its first projection
gives the coefficient map for geometric pullback.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCrystallineFunctoriality

open CategoryTheory Limits Opposite AlgebraicGeometry Crystalline GlobalCris
open scoped AlgebraicGeometry Pointwise
attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u

/-! ## Changing the closed ring

The two projections detect the PD identities and the factorial bound.
This generalizes the fibre product in Part I, SpecialFibreSmallSite.
-/

section
/-- For a zero base ideal the given divided powers themselves witness compatibility. -/
private theorem botCompatible {A B : DividedPowerRing.{u}} (f : A →+* B) (h : A.ideal = ⊥) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have he : B.ideal + A.ideal.map f = B.ideal := by rw [h, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  unfold Crystalline.DividedPowerRing.IsCompatible
  generalize hx : B.ideal + A.ideal.map f = I at he ⊢
  clear hx
  subst I
  exact ⟨B.dividedPowers, DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim),
    (DividedPowers.DPMorphism.id B.dividedPowers).isDPMorphism⟩

end

section
variable {P B C : Type u} [CommRing P] [CommRing B] [CommRing C]
  {I : Ideal B} (δ : DividedPowers I) (j : P →+* B) (π : P →+* C)

/-- A pair of ring maps jointly detecting equality transports the divided powers
when the first projection identifies the kernel of the second with the PD ideal. -/
private theorem pairPD
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hj : ∀ x, π x = 0 → j x ∈ I)
    (hs : ∀ b ∈ I, ∃ x, j x = b ∧ π x = 0) :
    ∃ ε : DividedPowers (RingHom.ker π), ε.IsDPMorphism δ j := by
  classical
  let κ := dividedPowersBot C
  have ex (n : ℕ) (x : P) (hx : x ∈ RingHom.ker π) :
      ∃ y, j y = δ.dpow n (j x) ∧ π y = κ.dpow n (π x) := by
    have h : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
    by_cases hn : n = 0
    · subst n
      exact ⟨1, (map_one _).trans (δ.dpow_zero (hj x hx)).symm,
        (map_one _).trans (κ.dpow_zero h).symm⟩
    rw [Ideal.mem_bot.mp (κ.dpow_mem hn h)]
    exact hs _ (δ.dpow_mem hn (hj x hx))
  let d (n : ℕ) (x : P) := if hx : x ∈ RingHom.ker π then (ex n x hx).choose else 0
  have dj (n) {x} (hx : x ∈ RingHom.ker π) : j (d n x) = δ.dpow n (j x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.1
  have dp (n) {x} (hx : x ∈ RingHom.ker π) : π (d n x) = κ.dpow n (π x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.2
  have hp (x) (hx : x ∈ RingHom.ker π) : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
  have hd {n x} (hn : n ≠ 0) (hx : x ∈ RingHom.ker π) : d n x ∈ RingHom.ker π :=
    RingHom.mem_ker.mpr ((dp _ hx).trans (Ideal.mem_bot.mp (κ.dpow_mem hn (hp x hx))))
  refine ⟨{ dpow := d
            dpow_null := fun h => dite_eq_right h
            dpow_zero := ?_
            dpow_one := ?_
            dpow_mem := hd
            dpow_add := ?_
            dpow_mul := ?_
            mul_dpow := ?_
            dpow_comp := ?_ }, ?_⟩
  · intro x hx
    apply he <;> rw [map_one]
    · rw [dj _ hx, δ.dpow_zero (hj x hx)]
    · rw [dp _ hx, κ.dpow_zero (hp x hx)]
  · intro x hx
    exact he _ _ ((dj _ hx).trans (δ.dpow_one (hj x hx)))
      ((dp _ hx).trans (κ.dpow_one (hp x hx)))
  · intro n x y hx hy
    apply he
    · simp only [dj _ (Ideal.add_mem _ hx hy), map_add, δ.dpow_add (hj x hx) (hj y hy),
        map_sum, map_mul, dj _ hx, dj _ hy]
    · simp only [dp _ (Ideal.add_mem _ hx hy), map_add, κ.dpow_add (hp x hx) (hp y hy),
        map_sum, map_mul, dp _ hx, dp _ hy]
  · intro n a x hx
    apply he
    · rw [dj _ (Ideal.mul_mem_left _ a hx), map_mul, δ.dpow_mul (hj x hx), map_mul, map_pow, dj _ hx]
    · rw [dp _ (Ideal.mul_mem_left _ a hx), map_mul, κ.dpow_mul (hp x hx), map_mul, map_pow, dp _ hx]
  · intro m n x hx
    apply he
    · rw [map_mul, dj _ hx, dj _ hx, δ.mul_dpow (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [map_mul, dp _ hx, dp _ hx, κ.mul_dpow (hp x hx), map_mul, map_natCast, dp _ hx]
  · intro m n x hn hx
    apply he
    · rw [dj _ (hd hn hx), dj _ hx, δ.dpow_comp hn (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [dp _ (hd hn hx), dp _ hx, κ.dpow_comp hn (hp x hx), map_mul, map_natCast, dp _ hx]
  · rw [DividedPowers.isDPMorphism_iff]
    exact ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => hj x hx), fun n _ x hx => (dj n hx).symm⟩

private theorem pairBound (ε : DividedPowers (RingHom.ker π))
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hd : ε.IsDPMorphism δ j) (m n : ℕ+) (hb : ((m : ℕ) : B) • δ.pdFiltration n = ⊥) :
    ((m : ℕ) : P) • ε.pdFiltration n = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  apply Ideal.mem_bot.mpr
  apply he
  · rw [smul_eq_mul, map_mul, map_natCast, map_zero]
    apply Ideal.mem_bot.mp
    rw [← hb]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨j y, hd.map_pdFiltration_le n (Ideal.mem_map_of_mem _ hy), rfl⟩
  · rw [smul_eq_mul, map_mul, RingHom.mem_ker.mp (ε.pdFiltration_le_self n.ne_zero hy),
      mul_zero, map_zero]
end

section
variable {A : DividedPowerRing.{u}} (S : CrisBase A) {Z : DividedPowerRing.{u}} {U : CrisBase Z}
  (T : Cris U) (v : S.R →+* U.R)

/-- The pullback ring of the augmentation and the map on closed parts
gives a bounded thickening with the same divided power kernel. -/
private theorem changeClosed (hA : A.ideal = ⊥) (u : A →+* T.B)
    (hu : T.augmentation.toRingHom.comp u = v.comp (algebraMap A S.R)) :
    ∃ (D : Cris S) (i : D.B →+* T.B),
      D.B.dividedPowers.IsDPMorphism T.B.dividedPowers i ∧
      i.comp (algebraMap A D.B) = u ∧
      T.augmentation.toRingHom.comp i = v.comp D.augmentation.toRingHom ∧
      (∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y) ∧
      ∀ (C : Type u) [CommRing C] (f : C →+* T.B) (g : C →+* S.R),
        T.augmentation.toRingHom.comp f = v.comp g →
        ∃ l : C →+* D.B, i.comp l = f ∧ D.augmentation.toRingHom.comp l = g := by
  let B := T.B
  let w := T.augmentation.toRingHom
  let P := (w.comp (RingHom.fst B S.R)).eqLocus (v.comp (RingHom.snd B S.R))
  let a := (u.prod (algebraMap A S.R)).codRestrict P (RingHom.congr_fun hu)
  let : Algebra A P := a.toAlgebra
  let j := (RingHom.fst B S.R).comp P.subtype
  let π : P →ₐ[A] S.R := { __ := (RingHom.snd B S.R).comp P.subtype, commutes' := fun _ => rfl }
  have hπ : Function.Surjective π := fun x => by
    obtain ⟨b, hb⟩ := T.surjective (v x)
    exact ⟨⟨(b, x), hb⟩, rfl⟩
  have he (x y : P) (hj : j x = j y) (hp : π x = π y) : x = y := Subtype.ext (Prod.ext hj hp)
  have hj (x : P) (hx : π x = 0) : j x ∈ B.ideal := by
    rw [show B.ideal = RingHom.ker w from T.ker_eq.symm]
    exact RingHom.mem_ker.mpr (x.property.trans ((congrArg v hx).trans (map_zero v)))
  have hs (b : B) (hb : b ∈ B.ideal) : ∃ x : P, j x = b ∧ π x = 0 := by
    have hw : w b = 0 := RingHom.mem_ker.mp (T.ker_eq.symm ▸ hb)
    exact ⟨⟨(b, 0), hw.trans (map_zero v).symm⟩, rfl, rfl⟩
  obtain ⟨δ, hd⟩ := pairPD B.dividedPowers j π.toRingHom he hj hs
  obtain ⟨m, n, hb⟩ := T.bounded
  let D : Cris S := {
    B := .of P _ δ
    compatible := botCompatible _ hA
    augmentation := π
    surjective := hπ
    ker_eq := rfl
    bounded := ⟨m, n, pairBound B.dividedPowers j π.toRingHom δ he hd m n hb⟩ }
  exact ⟨D, j, hd, rfl, RingHom.ext fun x => x.property, he, fun _ _ f g h =>
    ⟨(f.prod g).codRestrict P (RingHom.congr_fun h), rfl, rfl⟩⟩

private theorem pairMap {D : Cris S} {C : DividedPowerRing.{u}} (i : D.B →+* T.B)
    (hi : D.B.dividedPowers.IsDPMorphism T.B.dividedPowers i)
    (he : ∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y)
    (l : C →+* D.B) (hl : ∀ x ∈ C.ideal, D.augmentation (l x) = 0)
    (hd : C.dividedPowers.IsDPMorphism T.B.dividedPowers (i.comp l)) :
    C.dividedPowers.IsDPMorphism D.B.dividedPowers l := by
  have h (x : C) (hx : x ∈ C.ideal) : l x ∈ D.B.ideal :=
    D.ker_eq ▸ RingHom.mem_ker.mpr (hl x hx)
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x => h x), fun n hn x hx => he _ _ ?_ ?_⟩
  · exact (hi.dpow_comp _ (h x hx)).symm.trans (hd.dpow_comp _ hx)
  · exact (RingHom.mem_ker.mp (D.ker_eq.symm ▸ D.B.dividedPowers.dpow_mem hn (h x hx))).trans
      (hl _ (C.dividedPowers.dpow_mem hn hx)).symm

private theorem universal (hA : A.ideal = ⊥) (a : A →+* T.B)
    (ha : T.augmentation.toRingHom.comp a = v.comp (algebraMap A S.R)) :
    ∃ (D : Cris S) (i : D.B →+* T.B),
      D.B.dividedPowers.IsDPMorphism T.B.dividedPowers i ∧
      i.comp (algebraMap A D.B) = a ∧
      T.augmentation.toRingHom.comp i = v.comp D.augmentation.toRingHom ∧
      (∀ (X : Cris S) (f g : X ⟶ D), i.comp f.hom.toRingHom = i.comp g.hom.toRingHom → f = g) ∧
      ∀ (X : Cris S) (f : X.B →+* T.B), X.B.dividedPowers.IsDPMorphism T.B.dividedPowers f →
        f.comp (algebraMap A X.B) = a →
        T.augmentation.toRingHom.comp f = v.comp X.augmentation.toRingHom →
        ∃ l : X ⟶ D, i.comp l.hom.toRingHom = f := by
  obtain ⟨D,i,hi,ia,iv,he,h⟩ := changeClosed S T v hA a ha
  refine ⟨D,i,hi,ia,iv,?_,?_⟩
  · intro X f g e
    exact Cris.Hom.ext (AlgHom.ext fun x => he _ _ (RingHom.congr_fun e x)
      (DFunLike.congr_fun (f.over.trans g.over.symm) x))
  intro X f hf fa fv
  obtain ⟨l,hl,hlv⟩ := h X.B f X.augmentation.toRingHom fv
  have hla (b : A) : l (algebraMap A X.B b) = algebraMap A D.B b := by
    apply he
    · exact (RingHom.congr_fun hl _).trans ((RingHom.congr_fun fa b).trans (RingHom.congr_fun ia b).symm)
    · exact (RingHom.congr_fun hlv _).trans
        ((X.augmentation.commutes b).trans (D.augmentation.commutes b).symm)
  refine ⟨⟨{ __ := l, commutes' := hla }, ?_, AlgHom.ext (RingHom.congr_fun hlv)⟩,hl⟩
  exact pairMap S T i hi he l (fun x hx => (RingHom.congr_fun hlv x).trans
    (RingHom.mem_ker.mp (X.ker_eq.symm ▸ hx))) (hl.symm ▸ hf)
end

section
variable {C D : Type*} [Category* C] [Category* D]

private theorem adjoint (F : C ⥤ D)
    (h : ∀ Y, ∃ (P : C) (p : F.obj P ⟶ Y), ∀ X, Function.Bijective
      (fun f : X ⟶ P => F.map f ≫ p)) : F.IsLeftAdjoint := by
  choose P p hp using h
  let e (X : C) (Y : D) := (Equiv.ofBijective _ (hp Y X)).symm
  apply (Adjunction.adjunctionOfEquivRight (F := F) e ?_).isLeftAdjoint
  intro X W Y f g
  apply (e X Y).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = F.map (f ≫ e W Y g) ≫ p Y
  rw [F.map_comp, Category.assoc]
  exact congrArg (F.map f ≫ ·) ((e W Y).symm_apply_apply g).symm
end

section
variable {B : Type u} [CommRing B] (R : SmoothAlgebra B)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap B R.ring))
local notation "H" => trivialSituation (g)
local notation "bIso" => Scheme.ΓSpecIso (CommRingCat.of B)
local notation "rIso" => Scheme.ΓSpecIso (CommRingCat.of R.ring)

private def whole : GlobalCris.Chart H where
  V := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩
  U := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R.ring))⟩
  «over» := by simp

local notation "c" => whole R
local notation "TopC" => Cris (GlobalCris.Chart.base (whole R))

private theorem zeroIdeal : (c).A.ideal = ⊥ := by
  exact (DividedPowerScheme.specDividedPowerIdeal_affine (botDPRing B) (c).V).symm.trans Ideal.map_bot

private theorem applyComp {P Q S : CommRingCat.{u}} (x : P) (m : P ⟶ Q) (n : Q ⟶ S)
    {U : Type u} [CommRing U] (k : P ⟶ CommRingCat.of U) (l : U →+* S)
    (h : m ≫ n = k ≫ CommRingCat.ofHom l) : n (m x) = l (k x) :=
  ConcreteCategory.congr_hom h x

private theorem scalars (a : (c).A) :
    (rIso).hom (algebraMap (c).A (c).base.R a) =
      algebraMap B R.ring ((bIso).hom a) := by
  have he : (H).f = g := by
    change (g) ≫ Spec.map (𝟙 (CommRingCat.of B)) = _
    rw [Spec.map_id, Category.comp_id]
  have ht : (H).f.appLE ⊤ ⊤ (c).over = (g).appTop :=
    (Scheme.Hom.appLE_eq_app (H).f (U := ⊤)).trans (congrArg Scheme.Hom.appTop he)
  have t : (H).f.appLE ⊤ ⊤ (c).over ≫ (rIso).hom =
      (bIso).hom ≫ CommRingCat.ofHom (algebraMap B R.ring) :=
    (congrArg (· ≫ (rIso).hom) ht).trans (Scheme.ΓSpecIso_naturality _)
  exact applyComp (P := Γ(Spec (CommRingCat.of B), ⊤)) (S := CommRingCat.of R.ring) a
    ((H).f.appLE ⊤ ⊤ (c).over) (rIso).hom (bIso).hom (algebraMap B R.ring) t

private def point (D : TopC) : Thickening R.ring where
  S := R.ring
  point := 𝟙 _
  D :=
    letI : Algebra (botDPRing B) D.B := ((algebraMap (c).A D.B).comp (bIso).inv.hom).toAlgebra
    {
      B := D.B
      alg := inferInstance
      compatible := botCompatible _ rfl
      augmentation := {
        __ := (rIso).hom.hom.comp D.augmentation.toRingHom
        commutes' := fun b => by
          exact (congrArg (rIso).hom (D.augmentation.commutes ((bIso).inv b))).trans
            ((scalars R _).trans (congrArg (algebraMap B R.ring) (CommRingCat.hom_inv_apply (bIso) b))) }
      surjective := fun y => by
        obtain ⟨x,hx⟩ := D.surjective ((rIso).inv y)
        exact ⟨x,(congrArg (rIso).hom hx).trans (CommRingCat.hom_inv_apply (rIso) y)⟩
      ker_eq := by
        rw [← D.ker_eq]
        ext x
        exact map_eq_zero_iff (rIso).hom.hom (ConcreteCategory.bijective_of_isIso (rIso).hom).1
      bounded := D.bounded }

private def includePoint : TopC ⥤ Thickening R.ring where
  obj := point R
  map f := {
    base := 𝟙 _
    under := Category.comp_id _
    ring := { __ := f.hom.toRingHom, commutes' := fun b => f.hom.commutes ((bIso).inv b) }
    pd := f.pd
    aug := fun x => congrArg (rIso).hom (DFunLike.congr_fun f.over x) }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem includePoint_left : (includePoint R).IsLeftAdjoint := by
  apply adjoint
  intro T
  let v := T.point.hom.toRingHom.comp (rIso).hom.hom
  let a := (algebraMap (botDPRing B) T.D.B).comp (bIso).hom.hom
  have ha : T.D.augmentation.toRingHom.comp a = v.comp (algebraMap (c).A (c).base.R) := by
    refine RingHom.ext fun b => (T.D.augmentation.commutes ((bIso).hom b)).trans ?_
    exact (T.point.hom.commutes ((bIso).hom b)).symm.trans
      (congrArg T.point.hom (scalars R b).symm)
  obtain ⟨D,i,hi,ia,iv,he,h⟩ := universal (c).base T.D v (zeroIdeal R) a ha
  let p : (includePoint R).obj D ⟶ T := {
    base := T.point
    under := Category.id_comp _
    ring := {
      __ := i
      commutes' := fun b => (RingHom.congr_fun ia ((bIso).inv b)).trans
        (congrArg (algebraMap (botDPRing B) T.D.B) (CommRingCat.hom_inv_apply (bIso) b)) }
    pd := hi
    aug := RingHom.congr_fun iv }
  refine ⟨D,p,fun X => ⟨fun f l e => he X f l
    (congrArg (fun k => Thickening.Hom.ring k |>.toRingHom) e), ?_⟩⟩
  intro f
  have hb : f.base = T.point := (Category.id_comp f.base).symm.trans f.under
  have fa : f.ring.toRingHom.comp (algebraMap (c).A X.B) = a := by
    refine RingHom.ext fun b => ?_
    exact (congrArg (fun z => f.ring (algebraMap (c).A X.B z))
      (CommRingCat.inv_hom_apply (bIso) b).symm).trans (f.ring.commutes ((bIso).hom b))
  obtain ⟨l,hl⟩ := h X f.ring.toRingHom f.pd fa (RingHom.ext fun x =>
    (f.aug x).trans (congrArg (fun k => CommAlgCat.Hom.hom k ((rIso).hom (X.augmentation x))) hb))
  exact ⟨l, Thickening.Hom.ext ((Category.id_comp _).trans hb.symm)
    (AlgHom.ext (RingHom.congr_fun hl))⟩

private def includeChart : TopC ⥤ (GlobalCris.Object H)ᵒᵖ :=
  (c).fixed.rightOp

private theorem includeChart_left : (includeChart R).IsLeftAdjoint := by
  apply adjoint
  intro T
  let b := T.unop.chart
  let v := ((H).X.presheaf.map (homOfLE (show b.U.1 ≤ (c).U.1 from le_top)).op).hom
  let w := ((H).S.scheme.presheaf.map (homOfLE (show b.V.1 ≤ (c).V.1 from le_top)).op).hom
  let a := (algebraMap b.A T.unop.D.B).comp w
  have ha : T.unop.D.augmentation.toRingHom.comp a = v.comp (algebraMap (c).A (c).base.R) := by
    refine RingHom.ext fun x => (T.unop.D.augmentation.commutes (w x)).trans ?_
    exact ConcreteCategory.congr_hom (((H).f.map_appLE b.over (homOfLE
      (show b.V.1 ≤ (c).V.1 from le_top)).op).trans
        ((H).f.appLE_map (c).over (homOfLE (show b.U.1 ≤ (c).U.1 from le_top)).op).symm) x
  obtain ⟨D,i,hi,ia,iv,he,h⟩ := universal (c).base T.unop.D v (zeroIdeal R) a ha
  let p : (includeChart R).obj D ⟶ T :=
    Quiver.Hom.op (show GlobalCris.Hom T.unop ⟨c,D⟩ from
      ⟨le_top,le_top,i,hi,RingHom.congr_fun ia,RingHom.congr_fun iv⟩)
  refine ⟨D,p,fun X => ⟨fun f l e => he X f l
    (congrArg (fun k => GlobalCris.Hom.ring (Quiver.Hom.unop k)) e), ?_⟩⟩
  intro f
  obtain ⟨l,hl⟩ := h X f.unop.ring f.unop.pd (RingHom.ext f.unop.base_comm)
    (RingHom.ext f.unop.aug_comm)
  exact ⟨l, Quiver.Hom.unop_inj (GlobalCris.Hom.ext hl)⟩
end

/-! ## Restricting strings along a left adjoint -/

open ADIV.FibreEval Roos AlgebraicTopology
local notation "upN" => ComplexShape.up ℕ

section
variable {B : Type u} [CommRing B]

private def forgetLift (B : Type u) [CommRing B] :
    ModuleCat.{u+1} (ULift.{u+1} B) ⥤ ModuleCat.{u+1} B :=
  ModuleCat.restrictScalars ULift.ringEquiv.symm.toRingHom

private local instance forgetLiftEquiv : (forgetLift B).IsEquivalence :=
  inferInstanceAs (ModuleCat.restrictScalars
    (ULift.ringEquiv.{u,u+1} (R := B)).symm.toRingHom).IsEquivalence

variable {J K : Type (u+1)} [Category.{u+1} J] [Category.{u+1} K]

private def strings (G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))) : DerivedCategory (ModuleCat.{u+1} B) :=
  representedBy.obj (((forgetLift B).mapHomologicalComplex upN).obj (complexFunctor.obj G))

private def act {G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))} {P : K ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))}
    (F : K ⥤ J) (e : F ⋙ G ⟶ P) :
    strings G ⟶ strings P :=
  representedBy.map (((forgetLift B).mapHomologicalComplex upN).map (pullComplex F e))

private theorem slide (G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))) {F E : K ⥤ J} (t : F ⟶ E) :
    act F (Functor.whiskerRight t G) = act (G := G) E (𝟙 (E ⋙ G)) := by
  obtain ⟨h⟩ := pullComplex_homotopy G t
  exact DerivedCategory.Q_map_eq_of_homotopy _ (((forgetLift B).mapHomotopy h).extend
    ComplexShape.embeddingUpNat)

private theorem act_comp {I : Type (u+1)} [Category.{u+1} I]
    {G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))} {P : K ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))}
    {Q : I ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))} (F : K ⥤ J) (E : I ⥤ K)
    (a : F ⋙ G ⟶ P) (b : E ⋙ P ⟶ Q) :
    act F a ≫ act E b = act (E ⋙ F) (Functor.whiskerLeft E a ≫ b) := by
  exact ((((forgetLift B).mapHomologicalComplex upN) ⋙ representedBy).map_comp
    (pullComplex F a) (pullComplex E b)).symm

private def restrictStrings (F : K ⥤ J) (G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))) :
    strings G ⟶ strings (F ⋙ G) := act (G := G) F (𝟙 (F ⋙ G))

private theorem act_id (G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))) : restrictStrings (𝟭 J) G = 𝟙 (strings G) := by
  have h : pullComplex (G := G) (𝟭 J) (𝟙 G) = 𝟙 (complexFunctor.obj G) := rfl
  exact (congrArg (fun z => representedBy.map
    (((forgetLift B).mapHomologicalComplex upN).map z)) h).trans
      (CategoryTheory.Functor.map_id (((forgetLift B).mapHomologicalComplex upN) ⋙ representedBy) _)

private theorem restrict_iso (F : K ⥤ J) [F.IsLeftAdjoint] (G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))) :
    IsIso (restrictStrings F G) := by
  let A := Adjunction.ofIsLeftAdjoint F
  let b := Functor.whiskerRight A.counit G
  refine ⟨act (G := F ⋙ G) F.rightAdjoint b, ?_, ?_⟩
  · rw [restrictStrings, act_comp]
    exact (slide G A.counit).trans (act_id G)
  · rw [restrictStrings, act_comp]
    let v := Functor.whiskerRight A.unit (F ⋙ G)
    let w := Functor.whiskerLeft F b
    have e : v ≫ w = 𝟙 (F ⋙ G) := by
      refine NatTrans.ext (funext fun X => ?_)
      exact (G.map_comp _ _).symm.trans ((G.congr_map (A.left_triangle_components X)).trans
        (G.map_id _))
    have h := congrArg (· ≫ act (G := (F ⋙ F.rightAdjoint) ⋙ F ⋙ G) (𝟭 K) w)
      (slide (F ⋙ G) A.unit).symm
    rw [act_comp, act_comp] at h
    refine h.trans ?_
    change act (G := F ⋙ G) (𝟭 K) (v ≫ w) = _
    rw [e]
    exact act_id (F ⋙ G)


/-- The comparison of Roos.Compare with the map retained. Lift the ratio
of the two augmentations into the K-injective complex, then take limits.
The choices of representatives here are all in a prescribed homotopy class. -/
private def fromCobar {S : Type (u+1)} [CommRing S] (V : J ⥤ ModuleCat.{u+1} S)
    (I : InjectiveResolution V) :
    representedBy.obj (complexFunctor.obj V) ≅
      DerivedCategory.Q.obj ((lim.mapHomologicalComplex _).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) := by
  let := HasDerivedCategory.standard (J ⥤ ModuleCat.{u+1} S)
  let e := ComplexShape.embeddingUpNat
  have h1 : QuasiIso (HomologicalComplex.extendMap (cobarι V) e) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr inferInstance
  have h2 : QuasiIso (HomologicalComplex.extendMap I.ι e) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr inferInstance
  let α : DerivedCategory.Q.obj ((cobar V).extend e) ⟶
      DerivedCategory.Q.obj (I.cocomplex.extend e) :=
    inv (DerivedCategory.Q.map (HomologicalComplex.extendMap (cobarι V) e)) ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap I.ι e)
  have hα : IsIso α := by dsimp only [α]; infer_instance
  let witness := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj ((cobar V).extend e)) (I.cocomplex.extend e)).2
    ((DerivedCategory.quotientCompQhIso _).hom.app _ ≫ α ≫
      (DerivedCategory.quotientCompQhIso _).inv.app _)
  let lift := (HomotopyCategory.quotient _ _).map_surjective witness.choose
  let φ := lift.choose
  have hf := (congrArg DerivedCategory.Qh.map lift.choose_spec).trans witness.choose_spec
  have hφ : QuasiIso φ := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,
      ← NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso _) φ]
    change IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map φ))
    rw [hf]
    infer_instance
  have hlim : QuasiIso ((lim.mapHomologicalComplex _).map φ) :=
    lim_quasiIso φ (isZero_extend_X_neg _) (isZero_extend_X_neg _)
      (roAcyclic_extend_X _ fun n => roAcyclic_cbObj V n)
      (roAcyclic_extend_X _ fun n => roAcyclic_injective (I.cocomplex.X n))
  exact DerivedCategory.Q.mapIso ((e.extendFunctor _).mapIso (limCobarIso V).symm) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso lim (cobar V) e).symm ≪≫
    asIso (DerivedCategory.Q.map ((lim.mapHomologicalComplex _).map φ))
/-- The Roos comparison uses a coefficient ring in the universe of the
diagram. Transport its resolution along the ring equivalence to `B`. -/
private def roosLift (G : J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))) :
    Σ I : InjectiveResolution (G ⋙ (forgetLift B)),
      (representedBy.obj (((forgetLift B).mapHomologicalComplex upN).obj (Roos.complexFunctor.obj G)) ≅
       representedBy.obj ((lim.mapHomologicalComplex upN).obj I.cocomplex)) := by
  let I₀ := InjectiveResolution.of G
  let e := fromCobar G I₀
  let W := (Functor.whiskeringRight J _ _).obj (forgetLift B)
  have : W.IsEquivalence := inferInstanceAs ((Functor.whiskeringRight J _ _).obj (forgetLift B)).IsEquivalence
  let I : InjectiveResolution (W.obj G) :=
    { cocomplex := (W.mapHomologicalComplex upN).obj I₀.cocomplex
      injective := fun n => W.injective_obj_of_injective (I₀.injective n)
      ι := (HomologicalComplex.singleMapHomologicalComplex W upN 0).inv.app G ≫
        (W.mapHomologicalComplex upN).map I₀.ι }
  refine ⟨I, ?_⟩
  let r := ComplexShape.embeddingUpNat
  let l := (lim : (J ⥤ (ModuleCat.{u+1} (ULift.{u+1} B))) ⥤ (ModuleCat.{u+1} (ULift.{u+1} B)))
  let i := e ≪≫ DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso l I₀.cocomplex r)
  let t := (forgetLift B).mapDerivedCategoryFactors
  let b := Roos.complexFunctor.obj G
  let a := (l.mapHomologicalComplex upN).obj I₀.cocomplex
  let v := (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := J) (forgetLift B)) upN).app I₀.cocomplex
  exact DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso (forgetLift B) b r).symm ≪≫
    (t.app (b.extend r)).symm ≪≫ (forgetLift B).mapDerivedCategory.mapIso i ≪≫ t.app (a.extend r) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso (forgetLift B) a r) ≪≫ representedBy.mapIso v

private def restrictResolution {C : Type (u+1)} [Category.{u} C]
    (F : J ⥤ C) [F.IsLeftAdjoint] {P : C ⥤ (ModuleCat.{u+1} B)} (I : InjectiveResolution P) :
    InjectiveResolution (F ⋙ P) := by
  let W := (Functor.whiskeringLeft J C (ModuleCat.{u+1} B)).obj F
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((Adjunction.ofIsLeftAdjoint F).whiskerLeft (ModuleCat.{u+1} B))
  have : QuasiIso ((W.mapHomologicalComplex upN).map I.ι) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j =>
      (HomologicalComplex.quasiIso_iff_evaluation I.ι).mp inferInstance (F.obj j)
  exact {
    cocomplex := (W.mapHomologicalComplex upN).obj I.cocomplex
    injective := fun n => W.injective_obj_of_injective (I.injective n)
    ι := (HomologicalComplex.singleMapHomologicalComplex W upN 0).inv.app P ≫
      (W.mapHomologicalComplex upN).map I.ι }

private def compareLimits {C : Type (u+1)} [Category.{u} C]
    (F : J ⥤ C) [F.IsLeftAdjoint] {P : C ⥤ (ModuleCat.{u+1} B)} (I : InjectiveResolution P)
    (D : InjectiveResolution (F ⋙ P)) :
    representedBy.obj ((lim.mapHomologicalComplex upN).obj D.cocomplex) ≅
    representedBy.obj ((lim.mapHomologicalComplex upN).obj I.cocomplex) := by
  let k := (lim : (J ⥤ (ModuleCat.{u+1} B)) ⥤ (ModuleCat.{u+1} B)).mapHomotopyEquiv
    (D.homotopyEquiv (restrictResolution F I))
  have : IsIso (representedBy.map k.hom) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff k.hom _).mpr k.quasiIso_hom)
  let e := (NatIso.mapHomologicalComplex (Functor.Initial.limIso (E := (ModuleCat.{u+1} B)) F) upN).app I.cocomplex
  exact asIso (representedBy.map k.hom) ≪≫ representedBy.mapIso e

end

section
attribute [local instance] hasSheafify_crystallineModules enoughInjectives_crystallineModules
variable {B : Type u} [CommRing B] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of B))

private theorem evalResolution (I : InjectiveResolution (crystallineModuleSheaf g)) :
    let G := sheafToPresheaf (GlobalCris.zariski (trivialSituation g)) (ModuleCat.{u+1} B)
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
  intro G
  let H := trivialSituation g
  let F := GlobalCris.structureCrystal H
  have e : ∃ e : ∀ T, (crystallineModuleSheaf g).obj.obj (op T) ≃+
      ((GlobalCris.coefficients H).obj F).obj (op T),
      ∀ T T' (f : T ⟶ T') m,
        e T ((crystallineModuleSheaf g).obj.map f.op m) =
          ((GlobalCris.coefficients H).obj F).map f.op (e T' m) := by
    rw [GlobalCris.coefficients_structureCrystal]
    exact ⟨fun _ => AddEquiv.ulift, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ := e
  exact (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun t =>
    GlobalCris.crystal_resolution_sections F (crystallineModuleSheaf g) e he I t.unop

private def smallResolution :
    Σ I : InjectiveResolution (crystallineModulePresheaf g),
      (representedBy.obj ((lim.mapHomologicalComplex upN).obj I.cocomplex) ≅
       DerivedCategory.Plus.ι.obj (crystallineModules g)) := by
  let J := GlobalCris.zariski (trivialSituation g)
  let G := sheafToPresheaf J (ModuleCat.{u+1} B)
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction J (ModuleCat.{u+1} B))
  let I := InjectiveResolution.of (crystallineModuleSheaf g)
  have : QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := evalResolution g I
  let K : InjectiveResolution (G.obj (crystallineModuleSheaf g)) :=
    { cocomplex := (G.mapHomologicalComplex upN).obj I.cocomplex
      injective := fun n => G.injective_obj_of_injective (I.injective n)
      ι := (HomologicalComplex.singleMapHomologicalComplex G upN 0).inv.app (crystallineModuleSheaf g) ≫
        (G.mapHomologicalComplex upN).map I.ι }
  exact ⟨K, DerivedCategory.Q.mapIso
    (HomologicalComplex.mapExtendIso (G ⋙ lim) I.cocomplex ComplexShape.embeddingUpNat).symm ≪≫
      I.toRightDerivedIso (G ⋙ lim)⟩

end

section
variable {B : Type u} [CommRing B] (R : SmoothAlgebra B)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap B R.ring))

private def liftIndex {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    ULiftHom.{u+1} C ⥤ ULiftHom.{u+1} D :=
  ULiftHom.down ⋙ F ⋙ ULiftHom.up

private def values : ULiftHom.{u+1} (Thickening R.ring) ⥤ ModuleCat.{u+1} (ULift.{u+1} B) :=
  ULiftHom.down ⋙ Thickening.sections R.ring ⋙ algebraModule B ⋙
    ModuleCat.uliftFunctor.{u+1,u} B ⋙ ModuleCat.restrictScalars ULift.ringEquiv.toRingHom

private def moduleIso (P Q : ModuleCat.{u+1} B) (e : P ≃ₗ[B] Q) : P ≅ Q := e.toModuleIso

attribute [local instance] forgetLiftEquiv

private def reindex (a : SimplexCategory) :
    (cosimplicialModule.obj (Thickening.chainAlgebras R.ring)).obj a ≅
    (cosimp (values R) ⋙ forgetLift B).obj a :=
  moduleIso _ _ {
    toFun := fun x τ => ULift.up (x (τ ⋙ ULiftHom.down))
    invFun := fun x σ => (x (σ ⋙ ULiftHom.up)).down
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def reindexIso :
    cosimplicialModule.obj (Thickening.chainAlgebras R.ring) ≅
      cosimp (values R) ⋙ forgetLift B :=
  NatIso.ofComponents (reindex R) (fun _ => rfl)

private def barIso : (crystallineDiagram B).obj R ≅ strings (values R) :=
  representedBy.mapIso ((alternatingCofaceMapComplex _).mapIso (reindexIso R) ≪≫
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (forgetLift B)).symm.app (cosimp (values R)))

private def topIndex := liftIndex (includePoint R)

private theorem topIndex_left : (topIndex R).IsLeftAdjoint := by
  have := includePoint_left R
  have : (ULiftHom.down : ULiftHom.{u+1} (Cris (whole R).base) ⥤ _).IsEquivalence :=
    inferInstanceAs (ULiftHom.equiv (C := Cris (whole R).base) : _ ≌ ULiftHom.{u+1} _).inverse.IsEquivalence
  have : (ULiftHom.up : Thickening R.ring ⥤ ULiftHom.{u+1} _).IsEquivalence :=
    inferInstanceAs (ULiftHom.equiv (C := Thickening R.ring) : _ ≌ ULiftHom.{u+1} _).functor.IsEquivalence
  unfold topIndex liftIndex
  infer_instance

private def chartIndex : ULiftHom.{u+1} (Cris (whole R).base) ⥤
    (GlobalCris.Object (trivialSituation (g)))ᵒᵖ := ULiftHom.down ⋙ includeChart R

private theorem chartIndex_left : (chartIndex R).IsLeftAdjoint := by
  have := includeChart_left R
  have : (ULiftHom.down : ULiftHom.{u+1} (Cris (whole R).base) ⥤ _).IsEquivalence :=
    inferInstanceAs (ULiftHom.equiv (C := Cris (whole R).base) : _ ≌ ULiftHom.{u+1} _).inverse.IsEquivalence
  unfold chartIndex
  infer_instance

private def coefficientsIso :
    chartIndex R ⋙ crystallineModulePresheaf (g) ≅
      (topIndex R ⋙ values R) ⋙ forgetLift B := by
  refine NatIso.ofComponents (fun T => moduleIso _ _ {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := ?_ }) (fun _ => rfl)
  intro b x
  have h := ConcreteCategory.congr_hom
    ((Spec (CommRingCat.of B)).presheaf.map_id (op ⊤))
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b)
  exact congrArg (fun z => ULift.up (algebraMap (whole R).A T.objDown.B z * (show T.objDown.B from x.down))) h

private def smallModel : DerivedCategory (ModuleCat.{u+1} B) :=
  strings (topIndex R ⋙ values R)

private def siteIso : smallModel R ≅ DerivedCategory.Plus.ι.obj (crystallineModules (g)) := by
  have := chartIndex_left R
  obtain ⟨D,e⟩ := roosLift (topIndex R ⋙ values R)
  obtain ⟨I,d⟩ := smallResolution (g)
  let K : InjectiveResolution (chartIndex R ⋙ crystallineModulePresheaf (g)) := {
    cocomplex := D.cocomplex
    injective := D.injective
    ι := (CochainComplex.single₀ _).map (coefficientsIso R).hom ≫ D.ι }
  exact e ≪≫ compareLimits (chartIndex R) I K ≪≫ d

attribute [local instance] topIndex_left

private def toWhole : (crystallineDiagram B).obj R ≅ smallModel R :=
  barIso R ≪≫ @asIso _ _ _ _ _ (restrict_iso (topIndex R) (values R))

/-- Paper: Complete II.2.3.2.1, pp. 166–167. Restriction of the complex of
all affine thickenings to the whole affine chart, which computes the derived
sections of the small crystalline structure sheaf. -/
def siteComparison :
    (crystallineDiagram B).obj R ≅ DerivedCategory.Plus.ι.obj (crystallineModules (g)) :=
  toWhole R ≪≫ siteIso R

end

section
attribute [local instance] topIndex_left forgetLiftEquiv
variable {B : Type u} [CommRing B] {R S T : SmoothAlgebra B}
local notation "site(" R ")" => DerivedCategory.Plus.ι.obj
  (crystallineModules (Spec.map (CommRingCat.ofHom (algebraMap B (SmoothAlgebra.ring R)))))

private def res (f : R ⟶ S) :
    ULiftHom.{u+1} (Thickening S.ring) ⥤ ULiftHom.{u+1} (Thickening R.ring) :=
  liftIndex (Thickening.restrict ((SmoothAlgebra.toAlgebra B).map f))

private def onWhole (f : R ⟶ S) : smallModel R ⟶ smallModel S :=
  let F := topIndex S ⋙ res f
  let A := Adjunction.ofIsLeftAdjoint (topIndex R)
  act (G := topIndex R ⋙ values R) (P := topIndex S ⋙ values S)
    (F ⋙ (topIndex R).rightAdjoint)
    (Functor.whiskerRight (Functor.whiskerLeft F A.counit) (values R))

private theorem onWhole_square (f : R ⟶ S) :
    restrictStrings (topIndex R) (values R) ≫ onWhole f =
      restrictStrings (res f) (values R) ≫ restrictStrings (topIndex S) (values S) := by
  let F := topIndex S ⋙ res f
  let A := Adjunction.ofIsLeftAdjoint (topIndex R)
  have h := slide (values R) (Functor.whiskerLeft F A.counit)
  unfold restrictStrings onWhole
  erw [act_comp, act_comp]
  exact h

private theorem bar_square (f : R ⟶ S) :
    (crystallineDiagram B).map f ≫ (barIso S).hom =
      (barIso R).hom ≫ restrictStrings (res f) (values R) := by
  let k (X : SmoothAlgebra B) := (alternatingCofaceMapComplex _).mapIso (reindexIso X) ≪≫
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (forgetLift B)).symm.app (cosimp (values X))
  let a := algebraCochains.map (Thickening.chainPullback ((SmoothAlgebra.toAlgebra B).map f))
  let b := ((forgetLift B).mapHomologicalComplex upN).map
    (pullComplex (G := values R) (res f) (𝟙 (res f ⋙ values R)))
  have h : a ≫ (k S).hom = (k R).hom ≫ b :=
    HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  exact (representedBy.map_comp a (k S).hom).symm.trans
    ((representedBy.congr_map h).trans (representedBy.map_comp (k R).hom b))

/-- Paper: Complete II.2.3.2.1, pp. 166–167. On strings of whole-chart
thickenings pull back along the change of closed ring and apply the first
projection on the ambient PD rings. -/
def pullback (f : R ⟶ S) : site(R) ⟶ site(S) :=
  (siteIso R).inv ≫ onWhole f ≫ (siteIso S).hom

/-- Restricting the point of a thickening gives the same pullback as
changing the closed ring on the small site. -/
theorem site_square (f : R ⟶ S) :
    (crystallineDiagram B).map f ≫ (siteComparison S).hom =
      (siteComparison R).hom ≫ pullback f := by
  have h : (crystallineDiagram B).map f ≫ (toWhole S).hom = (toWhole R).hom ≫ onWhole f := by
    change _ ≫ (barIso S).hom ≫ restrictStrings (topIndex S) (values S) =
      ((barIso R).hom ≫ restrictStrings (topIndex R) (values R)) ≫ _
    erw [← Category.assoc, bar_square, Category.assoc, Category.assoc, onWhole_square]
    rfl
  rw [siteComparison, siteComparison, Iso.trans_hom, Iso.trans_hom, pullback,
    ← Category.assoc, h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

/-- The identity of an affine scheme induces the identity on small-site sections. -/
theorem pullback_id (R : SmoothAlgebra B) : pullback (𝟙 R) = 𝟙 _ := by
  apply (cancel_epi (siteComparison R).hom).mp
  rw [← site_square, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Geometric pullbacks compose in ring direction. -/
theorem pullback_comp (f : R ⟶ S) (h : S ⟶ T) :
    pullback (f ≫ h) = pullback f ≫ pullback h := by
  apply (cancel_epi (siteComparison R).hom).mp
  rw [← site_square, CategoryTheory.Functor.map_comp, Category.assoc, site_square,
    ← Category.assoc, site_square, Category.assoc]
end

end Masullo.PartII.Chapter2.AffineCrystallineFunctoriality
