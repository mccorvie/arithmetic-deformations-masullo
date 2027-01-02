module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Integral
import Mathlib.CategoryTheory.Category.ULift
import Masullo.Foundations.PrismaticSite.QCrystallinePeriod
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Frobenius

/-!
# The Frobenius on reductions is the `p`-th power map

Paper: BMS Definition 5.4(v), p. 46; Complete Theorem I.3.5.3.1, p. 102. The transformation
`specialFrob` on reductions modulo `p` is defined for all rings, including those in which `p` is a
unit. We record that it is the `p`-th power map. The value on a reduction is a universal polynomial.
This polynomial is determined on the valuation ring of a cyclotomic field, by the formula for the
transition maps of the tilted tower on a site with a single object.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti AOmega
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Site

attribute [local instance] uliftCategory

private def Pt : Type 1 := ULift.{1} (Discrete PUnit.{1})

private instance ptCategory : Category.{0} Pt :=
  inferInstanceAs (Category.{0} (ULift.{1} (Discrete PUnit.{1})))

private def ptEquivalence : Pt ≌ Discrete PUnit.{1} :=
  (ULift.equivalence (C := Discrete PUnit.{1})).symm

private instance ptLimits : HasFiniteLimits Pt :=
  ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence ptEquivalence.functor⟩

private theorem pt_hom (X Y : Pt) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton (X.down ⟶ Y.down))

private theorem pt_eq (X Y : Pt) : X = Y := ULift.down_injective (Subsingleton.elim _ _)

private def ptData : Data Pt where
  space := (Functor.const _).obj (TopCat.of PUnit.{1})
  etale := ⊤
  finiteEtale := ⊤
  covering := ⊤
  covering_iff _ := iff_of_true trivial Function.surjective_id
  finite_le := le_rfl

local notation "DP" => ObjectProperty.FullSubcategory (objects ptData)

private theorem object_iso (U : DP) (X : Pt) : Nonempty (U ≅ (ν ptData).obj X) := by
  obtain ⟨U, I, _, _, F, _, ⟨e⟩⟩ := U
  let G : I ⥤ Pt := (Functor.const I).obj X
  let i : F ≅ G := NatIso.ofComponents (fun j => eqToIso (pt_eq _ _))
    (fun _ => (pt_hom _ _).elim _ _)
  have : IsConnected I := IsCofiltered.isConnected I
  refine ⟨(objects ptData).isoMk ?_⟩
  exact e ≪≫ Pro.ofDiagramIso F ≪≫ HasLimit.isoOfNatIso (Functor.isoWhiskerRight i (constPro Pt)) ≪≫
    HasLimit.isoOfNatIso (Functor.constComp I X (constPro Pt)) ≪≫
      ((isLimitConstCone I ((constPro Pt).obj X)).conePointUniqueUpToIso (limit.isLimit _)).symm

private theorem object_hom (U V : DP) : Nonempty (Unique (U ⟶ V)) := by
  let X : Pt := ⟨⟨⟨⟩⟩⟩
  obtain ⟨u⟩ := object_iso U X
  obtain ⟨v⟩ := object_iso V X
  refine ⟨⟨⟨u.hom ≫ v.inv⟩, fun f => ?_⟩⟩
  obtain ⟨g, hg⟩ := (ν ptData).map_surjective (u.inv ≫ f ≫ v.hom)
  have h : u.inv ≫ f ≫ v.hom = 𝟙 _ := by
    rw [← hg, (pt_hom X X).elim g (𝟙 X), CategoryTheory.Functor.map_id]
  have e : f = u.hom ≫ (u.inv ≫ f ≫ v.hom) ≫ v.inv := by simp
  rw [e, h, Category.id_comp]
  rfl

private theorem object_point (U : DP) : Nonempty ((proPoints ptData).obj U) := by
  obtain ⟨u⟩ := object_iso U ⟨⟨⟨⟩⟩⟩
  exact ⟨(proPoints ptData).map u.inv ((νPoints ptData).inv.app _ (PUnit.unit : PUnit.{1}))⟩

private theorem covering_all (U : DP) (R : Sieve U) (hR : R ∈ ProEtaleSite ptData U) :
    ∀ (V : DP) (u : V ⟶ U), R u := by
  induction hR with
  | of U T hT =>
    intro V u
    obtain ⟨x⟩ := object_point U
    obtain ⟨W, f, hf, _⟩ := ((mem_families _ _).mp hT).2 x
    obtain ⟨g⟩ := object_hom V W
    obtain ⟨h⟩ := object_hom V U
    exact ⟨W, g.default, f, hf, (h.uniq _).trans (h.uniq _).symm⟩
  | top U => exact fun _ _ => trivial
  | pullback U R _ V f ih => exact fun W u => ih W (u ≫ f)
  | transitive U R T _ _ ih hi =>
    intro V u
    have h := hi (ih V u) V (𝟙 V)
    rwa [Sieve.pullback_apply, Category.id_comp] at h

private theorem sheafify_injective (F : DPᵒᵖ ⥤ CommRingCat.{1}) (U : DPᵒᵖ) :
    Function.Injective ((toSheafify (ProEtaleSite ptData) F).app U) := by
  intro x y h
  let J := ProEtaleSite ptData
  let u := toSheafify J F
  let : Presheaf.IsLocallyInjective J u := Presheaf.isLocallyInjective_toSheafify' J F
  have hs := covering_all _ _ (Presheaf.equalizerSieve_mem J u x y h) U.unop (𝟙 _)
  change F.map (𝟙 U.unop).op x = F.map (𝟙 U.unop).op y at hs
  rwa [op_id, F.map_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at hs

end Site

section Polynomial

open Polynomial

private def applyPoly {R : Type*} [CommRing R] (P : ℤ[X]) (x : R) : R :=
  eval₂ (Int.castRingHom R) x P

private theorem poly_map {R S : Type*} [CommRing R] [CommRing S] (P : ℤ[X]) (f : R →+* S) (x : R) :
    f (applyPoly P x) = applyPoly P (f x) := by
  rw [applyPoly, hom_eval₂, Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom S),
    applyPoly]

private theorem special_polynomial (p : ℕ) [Fact p.Prime] :
    ∃ P : ℤ[X], ∀ (R : CommRingCat.{0}) (x : ModP R p),
      ((specialFrob p).app R).hom x = applyPoly P x := by
  let A := CommRingCat.of ℤ[X]
  let u : ℤ[X] →+* ModP ℤ[X] p := Ideal.Quotient.mk _
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (((specialFrob p).app A).hom (u X))
  refine ⟨P, fun R x => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f : A ⟶ R := CommRingCat.ofHom (eval₂RingHom (Int.castRingHom R) r)
  have e := ConcreteCategory.congr_hom ((specialFrob p).naturality f) (u X)
  change ((specialFrob p).app R).hom (ModP.map p f.hom (u X)) =
    ModP.map p f.hom (((specialFrob p).app A).hom (u X)) at e
  have hX : f.hom X = r := eval₂_X _ _
  change u P = _ at hP
  rw [← hP, show u = Ideal.Quotient.mk _ from rfl, ModP.map_mk, ModP.map_mk, hX] at e
  exact e.trans (poly_map P (Ideal.Quotient.mk _) r)

private theorem determine_pow {O : Type*} [CommRing O] [IsLocalRing O]
    [Infinite (IsLocalRing.ResidueField O)] (p : ℕ) [hp : Fact p.Prime] [hn : Fact ¬IsUnit (p : O)]
    (P : ℤ[X]) (h : ∀ x : ModP O p, applyPoly P x = x ^ p) {R : Type*} [CommRing R]
    (hz : (p : R) = 0) (y : R) : applyPoly P y = y ^ p := by
  let K := IsLocalRing.ResidueField O
  let r : ModP O p →+* K := Ideal.Quotient.lift _ (IsLocalRing.residue O) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr hn.out), zero_mul])
  have hr : Function.Surjective r := fun z => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hK' : (p : K) = 0 := by
    exact (map_natCast r p).symm.trans ((congrArg r (CharP.cast_eq_zero (ModP O p) p)).trans
      (map_zero r))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hK'
  let Q := P - X ^ p
  have hK : Q.map (Int.castRingHom K) = 0 := by
    apply Polynomial.funext
    intro z
    obtain ⟨x, rfl⟩ := hr z
    rw [eval_zero, eval_map]
    change applyPoly Q (r x) = 0
    rw [← poly_map, applyPoly, show Q = P - X ^ p from rfl, eval₂_sub, eval₂_pow, eval₂_X]
    rw [show eval₂ (Int.castRingHom (ModP O p)) x P = x ^ p from h x, sub_self, map_zero]
  have hR : Q.map (Int.castRingHom R) = 0 := by
    ext n
    have he := congrArg (fun v : K[X] => v.coeff n) hK
    rw [coeff_map, coeff_zero, Int.coe_castRingHom] at he
    obtain ⟨m, hm⟩ := (CharP.intCast_eq_zero_iff K p _).mp he
    rw [coeff_map, coeff_zero, Int.coe_castRingHom, hm]
    exact (Int.cast_mul _ _).trans (by rw [Int.cast_natCast, hz, zero_mul])
  have e := congrArg (eval y) hR
  rw [eval_map, eval_zero, show Q = P - X ^ p from rfl, eval₂_sub, eval₂_pow, eval₂_X] at e
  exact sub_eq_zero.mp e

end Polynomial

section Value

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

private def groundPresheaf : Ptᵒᵖ ⥤ CommRingCat.{0} :=
  (Functor.const _).obj (CommRingCat.of 𝒪[c.C])

private theorem ground_pow (x : ModP 𝒪[c.C] p.val) :
    ((specialFrob p.val).app (CommRingCat.of 𝒪[c.C])).hom x = x ^ p.val := by
  let X : Pt := ⟨⟨⟨⟩⟩⟩
  let U := op ((ν ptData).obj X)
  let I := integralPresheaf ptData (groundPresheaf c)
  let e : I.obj U ≅ CommRingCat.of 𝒪[c.C] := integralOnConstant ptData (groundPresheaf c) X
  let F := (I ⋙ reduction p.val) ⋙ liftRing
  have key (y : ModP (I.obj U) p.val) : ((specialFrob p.val).app (I.obj U)).hom y = y ^ p.val := by
    apply ULift.up_injective
    apply sheafify_injective F U
    have h := AlmostCech.transition_pow ptData (groundPresheaf c) c (RingHom.id _) U
      (((toSheafify (ProEtaleSite ptData) F).app U).hom (ULift.up y))
    have n := NatTrans.congr_app (toSheafify_naturality (ProEtaleSite ptData)
      (Functor.whiskerRight (Functor.whiskerLeft I (specialFrob p.val)) liftRing)) U
    have n' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom n) (ULift.up y)
    refine n'.trans (h.trans ?_)
    exact (map_pow ((toSheafify (ProEtaleSite ptData) F).app U).hom _ _).symm
  have hn := ConcreteCategory.congr_hom ((specialFrob p.val).naturality e.hom)
    (((reduction p.val).map e.inv).hom x)
  have hx : ((reduction p.val).map e.hom).hom (((reduction p.val).map e.inv).hom x) = x :=
    ConcreteCategory.congr_hom ((reduction p.val).mapIso e).inv_hom_id x
  change ((specialFrob p.val).app _).hom (((reduction p.val).map e.hom).hom _) =
    ((reduction p.val).map e.hom).hom (((specialFrob p.val).app _).hom _) at hn
  rw [hx] at hn
  exact hn.trans ((congrArg ((reduction p.val).map e.hom).hom (key _)).trans
    ((map_pow ((reduction p.val).map e.hom).hom _ _).trans (congrArg (· ^ p.val) hx)))

end Value

/-- Paper: BMS Definition 5.4(v), p. 46. The Frobenius on reductions modulo `p` is the `p`-th power
map, for every ring. The ring may be zero modulo `p`. -/
theorem specialFrob_apply (p : ℕ) [hp : Fact p.Prime] (R : CommRingCat.{0}) (x : ModP R p) :
    ((specialFrob p).app R).hom x = x ^ p := by
  let l : Nat.Primes := ⟨p, hp.out⟩
  have : Fact l.val.Prime := hp
  obtain ⟨c⟩ := cyclo_nonempty l
  have : IsAbsolutelyIntegrallyClosed 𝒪[c.C] := .of_isIntegrallyClosed_of_isAlgClosed c.C
  have : Fact ¬IsUnit (p : 𝒪[c.C]) := c.nonunit
  obtain ⟨P, hP⟩ := special_polynomial p
  rw [hP]
  refine determine_pow (O := 𝒪[c.C]) p P (fun z => (hP (CommRingCat.of 𝒪[c.C]) z).symm.trans
    (ground_pow c z)) ?_ x
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

end Masullo.Foundations.PrismaticSite.LocalizedTower
