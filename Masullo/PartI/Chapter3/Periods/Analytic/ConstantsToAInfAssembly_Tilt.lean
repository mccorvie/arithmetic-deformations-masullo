module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow

/-!
# Perfection of the tilted structure sheaf
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped nonZeroDivisors
open Polynomial

/- The transition is exported as a natural endomorphism of reduction.
Evaluate on ℤ[X] to recover its polynomial. The formula on tilted base
scalars determines this polynomial in characteristic p. -/
section

private def value (P : ℤ[X]) {R : Type*} [CommRing R] (x : R) : R :=
  P.eval₂ (Int.castRingHom R) x

private theorem value_map (P : ℤ[X]) {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (x : R) : g (value P x) = value P (g x) := by
  unfold value
  rw [hom_eval₂, Subsingleton.elim (g.comp (Int.castRingHom R)) (Int.castRingHom S)]

private theorem operation (p : ℕ) [Fact p.Prime] :
    ∃ P : ℤ[X], ∀ (R : CommRingCat.{0}) (x : ModP R p),
      ((specialFrob p).app R).hom x = value P x := by
  let t : ModP ℤ[X] p := Ideal.Quotient.mk _ X
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective
    (((specialFrob p).app (CommRingCat.of ℤ[X])).hom t)
  refine ⟨P, ?_⟩
  intro R x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  let g := eval₂RingHom (Int.castRingHom R) y
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    ((specialFrob p).naturality (CommRingCat.ofHom g))) t
  change ((specialFrob p).app R).hom (ModP.map p g (Ideal.Quotient.mk _ X)) =
    ModP.map p g (((specialFrob p).app (CommRingCat.of ℤ[X])).hom t) at h
  rw [← hP, ModP.map_mk, ModP.map_mk, show g X = y from eval₂_X _ _] at h
  exact h.trans (value_map P (Ideal.Quotient.mk (Ideal.span {(p : R)})) y)

private theorem sheafOperation {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (M : Bᵒᵖ ⥤ CommRingCat.{1}) (F : M ⟶ M) (P : ℤ[X])
    (h : ∀ U (x : M.obj U), (F.app U).hom x = value P x)
    (U : Bᵒᵖ) (x : (sheafify J M).obj U) :
    ((sheafifyMap J F).app U).hom x = value P x := by
  let u := toSheafify J M
  let Q := sheafify J M
  let : Presheaf.IsLocallySurjective J u := Presheaf.isLocallySurjective_toSheafify' J M
  have hQ := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mp
    ((presheafToSheaf J _).obj M).property
  have sep := (isSheaf_iff_isSheaf_of_type _ _).mp hQ
  apply (sep.isSeparated _ (Presheaf.imageSieve_mem J u x)).ext
  rintro V f ⟨y, hy⟩
  change (u.app (op V)).hom y = (Q.map f.op).hom x at hy
  change (Q.map f.op).hom (((sheafifyMap J F).app U).hom x) = (Q.map f.op).hom (value P x)
  have hn : (Q.map f.op).hom (((sheafifyMap J F).app U).hom x) =
      ((sheafifyMap J F).app (op V)).hom ((Q.map f.op).hom x) :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((sheafifyMap J F).naturality f.op).symm) x
  have hu : ((sheafifyMap J F).app (op V)).hom ((u.app (op V)).hom y) =
      (u.app (op V)).hom ((F.app (op V)).hom y) :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (NatTrans.congr_app (toSheafify_naturality J F) (op V)).symm) y
  rw [hn, value_map, ← hy, hu, h, value_map]

private theorem determine {A R : Type*} [CommRing A] [IsDomain A] [Infinite A]
    [CommRing R] (p : ℕ) (P : ℤ[X]) (g : A →+* R) (hg : Function.Injective g)
    (h : ∀ a, value P (g a) = (g a) ^ p) (x : R) :
    value P x = x ^ p := by
  have e : P.map (Int.castRingHom A) = Polynomial.X ^ p := by
    apply Polynomial.funext
    intro a
    rw [eval_map, eval_pow, eval_X]
    apply hg
    rw [map_pow]
    exact (value_map P g a).trans (h a)
  have t := congrArg (Polynomial.eval₂ g x) e
  rw [eval₂_map, Subsingleton.elim (g.comp (Int.castRingHom A)) (Int.castRingHom R),
    eval₂_pow, eval₂_X] at t
  exact t

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

local notation "T" => PreTilt 𝒪[c.C] l.val

private theorem infiniteTilt : Infinite T := by
  refine ⟨fun h => ?_⟩
  have hf := Finite.isField_of_domain T
  have hz : c.ε - 1 ≠ 0 := by
    intro he
    exact c.roots.2 (by rw [sub_eq_zero.mp he, map_one, map_one])
  let r : T →+* ModP 𝒪[c.C] l.val := PreTilt.coeff 0
  have hu := (isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel hz)).map r
  have he : r c.ε = 1 := by
    rw [show r c.ε = _ from (PreTilt.mk_untilt_eq_coeff_zero c.ε).symm, c.roots.1, map_one]
  rw [map_sub, he, map_one, sub_self] at hu
  exact not_isUnit_zero hu

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  (U : (objects S).FullSubcategoryᵒᵖ)

local notation "I" => integralPresheaf S Γ
local notation "M" => ((I ⋙ reduction l.val) ⋙ liftRing)
local notation "L" => tiltTower S Γ l.val
private def coord (n : ℕ) : ((tiltedSheaf S Γ l.val).obj.obj U) →+* (sheafify (ProEtaleSite S) M).obj U :=
  ((limit.π L (op n)).hom.app U).hom

private theorem coord_ext {x y : ((tiltedSheaf S Γ l.val).obj.obj U)}
    (h : ∀ n, coord (l := l) S Γ U n x = coord (l := l) S Γ U n y) : x = y := by
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj U) (limit.isLimit L))
  rintro ⟨n⟩
  exact h n

private theorem transition :
    ∃ P : ℤ[X], ∀ (n : ℕ) (x : ((tiltedSheaf S Γ l.val).obj.obj U)),
      value P (coord (l := l) S Γ U (n+1) x) = coord (l := l) S Γ U n x := by
  obtain ⟨P, hP⟩ := operation l.val
  let F := Functor.whiskerRight (Functor.whiskerLeft I (specialFrob l.val)) liftRing
  have h (V) (x : (M).obj V) : (F.app V).hom x = value P x := by
    exact (congrArg ULift.up (hP ((I).obj V) x.down)).trans
      (value_map P ULift.ringEquiv.symm.toRingHom x.down)
  refine ⟨P, fun n x => ?_⟩
  rw [← sheafOperation (ProEtaleSite S) M F P h]
  have e := limit.w L (homOfLE n.le_succ).op
  rw [tiltTower, Functor.ofOpSequence_map_homOfLE_succ] at e
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun t => t.hom.app U) e)) x

private def shiftCone : Cone L where
  pt := limit L
  π := NatTrans.ofOpSequence (G := L) (fun n => limit.π L (op (n+1))) (by
    intro n
    have e := limit.w L (homOfLE (n+1).le_succ).op
    simp only [Functor.const_obj_map, tiltTower,
      Functor.ofOpSequence_map_homOfLE_succ] at e ⊢
    exact e.symm)

private def shiftTilt : ((tiltedSheaf S Γ l.val).obj.obj U) →+* ((tiltedSheaf S Γ l.val).obj.obj U) :=
  ((limit.lift L (shiftCone (l := l) S Γ)).hom.app U).hom

private theorem shift_coord (x : ((tiltedSheaf S Γ l.val).obj.obj U)) (n : ℕ) :
    coord (l := l) S Γ U n (shiftTilt (l := l) S Γ U x) = coord (l := l) S Γ U (n+1) x :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom (congrArg (fun t => t.hom.app U)
    (limit.lift_π (shiftCone (l := l) S Γ) (op n)))) x

local notation "σ" => shiftTilt (l := l) S Γ U
local notation "π" => coord (l := l) S Γ U

private theorem shift_inverse (P : ℤ[X]) (h : ∀ (n : ℕ) (x : ((tiltedSheaf S Γ l.val).obj.obj U)),
    value P (π (n+1) x) = π n x) (x : ((tiltedSheaf S Γ l.val).obj.obj U)) : σ (value P x) = x := by
  apply coord_ext S Γ U
  intro n
  rw [shift_coord, value_map, h]

private theorem shift_base (z : T) :
    let g := ((tiltBase S Γ c b).app U).hom.comp (ULift.ringEquiv (R := T)).symm.toRingHom
    σ (g (z ^ l.val)) = g z := by
  intro g
  apply coord_ext S Γ U
  intro n
  rw [shift_coord]
  refine (tiltBase_proj S Γ c b U _ _).trans (Eq.trans ?_ (tiltBase_proj S Γ c b U z n).symm)
  rw [map_pow, PreTilt.coeff_pow_p]

include c b in
/-- Paper: BMS Definition 5.4(v), p. 46. The Frobenius limit is perfect
on every pro-object, including objects with zero section ring. -/
theorem perfectTilt (h : ∀ i, (l.val : Γ.obj i) ∈ (Γ.obj i)⁰) :
    PerfectRing ((tiltedSheaf S Γ l.val).obj.obj U) l.val := by
  rcases subsingleton_or_nontrivial ((tiltedSheaf S Γ l.val).obj.obj U) with hs|hs
  · exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨x, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨P, hP⟩ := transition (l := l) S Γ U
  let g : T →+* ((tiltedSheaf S Γ l.val).obj.obj U) := ((tiltBase S Γ c b).app U).hom.comp ULift.ringEquiv.symm.toRingHom
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    by_contra hx'
    exact nonZeroDivisors.ne_zero (tilted_regular S c Γ b h x hx' U) hx
  have inv : Function.LeftInverse σ (value (R := ((tiltedSheaf S Γ l.val).obj.obj U)) P) := shift_inverse S Γ U P hP
  have rev : Function.RightInverse σ (value (R := ((tiltedSheaf S Γ l.val).obj.obj U)) P) :=
    fun x => (value_map P σ x).symm.trans (inv x)
  have hi := infiniteTilt c
  have eq : ∀ x : ((tiltedSheaf S Γ l.val).obj.obj U), value P x = x ^ l.val := by
    apply determine _ _ g hg
    intro z
    apply rev.injective
    rw [inv (g z), ← map_pow]
    exact (shift_base c S Γ b U z).symm
  refine ⟨?_⟩
  rw [← funext eq]
  exact ⟨inv.injective, rev.surjective⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
