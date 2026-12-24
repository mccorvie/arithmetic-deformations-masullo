module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Tower
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Witt_Imports

/-!
# Derived sections of the finite Witt tower

Paper: BMS Lemma 5.5 and the ensuing remark. In degree zero we recover
Witt vectors by restriction. In higher degrees the Milnor sequence gives
Teichmüller annihilation and derived completeness. Applying the telescope
criterion to successive Witt tails gives annihilation by the full Witt ideal.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite TruncatedWittVector TauCeti

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}

local instance wittAbGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (J : GrothendieckTopology D) [HasSheafify J AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}

local instance wittTowerInjectives (J : GrothendieckTopology D) :
    EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1}) :=
  Masullo.ADIV.CoefficientReduction.enoughDiagrams

local instance wittAbCoproducts (J : GrothendieckTopology D) :
    AB4OfSize.{0} (Sheaf J AddCommGrpCat.{1}) :=
  by
    have : HasColimitsOfSize.{1,1} (Sheaf J AddCommGrpCat.{1}) :=
      IsGrothendieckAbelian.hasColimits _
    have : AB4OfSize.{1} (Sheaf J AddCommGrpCat.{1}) :=
      IsGrothendieckAbelian.ab4OfSize _
    exact AB4OfSize_shrink.{0,1} _

/-- Right derived functors of the inverse limit of sections on towers of
abelian sheaves. The resolution is taken in the category of towers. -/
@[expose] def objectTowerCohomology (J : GrothendieckTopology D) (U : D) (i : ℕ) :
    (ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1}) ⥤ AddCommGrpCat.{1} :=
  (towerSections (sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U))).rightDerived i

variable (p : ℕ) [hp : Fact p.Prime] (F : Sheaf J CommRingCat.{1})

/-- The additive tower with the Witt restriction maps, including length zero. -/
@[expose] def finiteWittTower : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1} where
  obj n := additiveSheaf (finiteWitt p n.unop F)
  map f :=
    { hom :=
        { app := fun X => AddCommGrpCat.ofHom
            (TruncatedWittVector.truncate (leOfHom f.unop)).toAddMonoidHom
          naturality := fun X Y g => ConcreteCategory.hom_ext _ _ fun x =>
            (TruncatedWittVector.map_truncate (p := p) (leOfHom f.unop)
              (F.obj.map g).hom x).symm } }
  map_id n := by
    ext X x
    exact DFunLike.congr_fun (TruncatedWittVector.truncate_refl (p := p)
      (A := F.obj.obj X) n.unop) x
  map_comp f g := by
    ext X x
    exact DFunLike.congr_fun (TruncatedWittVector.truncate_comp (p := p)
      (R := F.obj.obj X) (leOfHom g.unop) (leOfHom f.unop)).symm x

/-- The degree-zero comparison is the limit cone of Witt truncations. -/
def finiteWittTowerH0 (U : D) :
    ((objectTowerCohomology J U 0).obj (finiteWittTower p F)) ≃+
      WittVector p (F.obj.obj (op U)) := by
  let G := sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U)
  let L := towerSections G
  let e := L.rightDerivedZeroIsoSelf.app (finiteWittTower p F)
  let V := forget₂ CommRingCat.{1} RingCat ⋙ forget₂ RingCat AddCommGrpCat
  let h := isLimitOfPreserves V (CommRingCat.isLimitMapConeEvaluationWittVectorCone p
    (F.obj.obj (op U)))
  let u := (limit.isLimit _).conePointUniqueUpToIso h
  exact e.addCommGroupIsoToAddEquiv.trans u.addCommGroupIsoToAddEquiv

section Scalars

variable {F} {R : Type} [CommRing R]
  (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} R)) ⟶ F.obj)

private def coeffMapWitt (X : Dᵒᵖ) (n : ℕ) :
    WittVector p R →+* TruncatedWittVector p n (F.obj.obj X) :=
  (WittVector.truncate n).comp (WittVector.map
    ((a.app X).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom))

private theorem coeffMapWitt_natural {X Y : Dᵒᵖ} (f : X ⟶ Y) (n : ℕ) (x : WittVector p R) :
    TruncatedWittVector.map n (F.obj.map f).hom (coeffMapWitt p a X n x) =
      coeffMapWitt p a Y n x := by
  let b := fun Z => (a.app Z).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom
  have e : (F.obj.map f).hom.comp (b X) = b Y := by
    ext z
    have h := a.naturality f
    erw [Functor.const_obj_map, Category.id_comp] at h
    exact (ConcreteCategory.congr_hom h (ULift.up z)).symm
  change TruncatedWittVector.map n _ (WittVector.truncate n (WittVector.map (b X) x)) =
    WittVector.truncate n (WittVector.map (b Y) x)
  rw [map_wittVector_truncate, ← RingHom.comp_apply (WittVector.map (F.obj.map f).hom),
    ← WittVector.map_comp, e]

/-- Sectionwise action of the Witt ring of the base on the finite Witt tower. -/
def towerWittAction (x : WittVector p R) : finiteWittTower p F ⟶ finiteWittTower p F where
  app n :=
    { hom :=
        { app := fun X => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (coeffMapWitt p a X n.unop x))
          naturality := by
            intro X Y f
            apply ConcreteCategory.hom_ext
            intro y
            change TruncatedWittVector p n.unop (F.obj.obj X) at y
            change coeffMapWitt p a Y n.unop x * TruncatedWittVector.map _ (F.obj.map f).hom y =
              TruncatedWittVector.map _ (F.obj.map f).hom (coeffMapWitt p a X n.unop x * y)
            rw [map_mul, coeffMapWitt_natural] } }
  naturality := by
    intro m n f
    ext X y
    let h := leOfHom f.unop
    change TruncatedWittVector p m.unop (F.obj.obj X) at y
    change coeffMapWitt p a X n.unop x * TruncatedWittVector.truncate h y =
      TruncatedWittVector.truncate h (coeffMapWitt p a X m.unop x * y)
    rw [map_mul]
    exact congrArg (· * TruncatedWittVector.truncate h y)
      (truncate_wittVector_truncate h (WittVector.map
        ((a.app X).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom) x)).symm

/-- At length n this is multiplication by the truncated image of the scalar. -/
theorem towerWittAction_apply (x : WittVector p R) (n : ℕ) (X : Dᵒᵖ)
    (y : TruncatedWittVector p n (F.obj.obj X)) :
    ((towerWittAction p a x).app (op n)).hom.app X y =
      WittVector.truncate n (WittVector.map
        ((a.app X).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom) x) * y := by rfl

private theorem action_mul (x y : WittVector p R) : towerWittAction p a (x * y) =
    towerWittAction p a y ≫ towerWittAction p a x := by
  ext n X z
  change TruncatedWittVector p n.unop (F.obj.obj X) at z
  change coeffMapWitt p a X n.unop (x * y) * z =
    coeffMapWitt p a X n.unop x * (coeffMapWitt p a X n.unop y * z)
  rw [map_mul, mul_assoc]

private theorem action_add (x y : WittVector p R) : towerWittAction p a (x + y) =
    towerWittAction p a x + towerWittAction p a y := by
  ext n X z
  change TruncatedWittVector p n.unop (F.obj.obj X) at z
  change coeffMapWitt p a X n.unop (x + y) * z =
    coeffMapWitt p a X n.unop x * z + coeffMapWitt p a X n.unop y * z
  rw [map_add, add_mul]

private theorem action_zero : towerWittAction p a 0 = 0 := by
  ext n X z
  change coeffMapWitt p a X n.unop 0 * (show TruncatedWittVector p n.unop (F.obj.obj X) from z) = 0
  rw [map_zero, zero_mul]

private theorem action_teich (n : ℕ) (x : R) :
    (towerWittAction p a (WittVector.teichmuller p x)).app (op n) =
      finiteTeichAction a p n x := by
  ext X y
  let b := (a.app X).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom
  change TruncatedWittVector p n (F.obj.obj X) at y
  change WittVector.truncate n (WittVector.map b (WittVector.teichmuller p x)) * y =
    TruncatedWittVector.teichmuller p n (b x) * y
  rw [WittVector.map_teichmuller, wittVector_truncate_teichmuller]

private theorem transition_epi (U : D) (n : ℕ) :
    Epi ((sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U)).map
      ((finiteWittTower p F).map (homOfLE (Nat.le_succ n)).op)) :=
  (AddCommGrpCat.epi_iff_surjective _).mpr
    (TruncatedWittVector.truncate_surjective (p := p) (R := F.obj.obj (op U)) (Nat.le_succ n))

variable [CharP R p] [PerfectRing R p]

include a in
private theorem power_torsion (n : ℕ) : p ^ n • 𝟙 ((finiteWittTower p F).obj (op n)) = 0 := by
  apply (sheafToPresheaf J _).map_injective
  rw [Functor.map_nsmul, (sheafToPresheaf J AddCommGrpCat.{1}).map_id, Functor.map_zero]
  apply NatTrans.ext
  funext X
  rw [NatTrans.app_nsmul, NatTrans.id_app, NatTrans.app_zero]
  apply ConcreteCategory.hom_ext
  intro y
  have e := AddCommGrpCat.hom_nsmul (p ^ n) (𝟙 (AddCommGrpCat.of
    (TruncatedWittVector p n (F.obj.obj X))))
  change (p ^ n • 𝟙 (AddCommGrpCat.of (TruncatedWittVector p n (F.obj.obj X)))).hom y = 0
  rw [e]
  let b := (a.app X).hom.comp (ULift.ringEquiv (R := R)).symm.toRingHom
  have hc : ((p ^ n : ℕ) : TruncatedWittVector p n (F.obj.obj X)) = 0 := by
    rw [← map_natCast (TruncatedWittVector.map n b), CharP.cast_eq_zero, map_zero]
  change p ^ n • (show TruncatedWittVector p n (F.obj.obj X) from y) = 0
  rw [nsmul_eq_mul, hc, zero_mul]

/-- Paper: BMS Lemma 5.5. Positive-degree derived sections of the tower
are killed by Teichmüller lifts of the nonunits of the perfect local base. -/
theorem finiteWittTower_teich (U : D) (i : ℕ) (hi : 0 < i)
    (h : ∀ j : ℕ, 0 < j → ∀ x : R, ¬ IsUnit x →
      (objectCohomology J U j).map (scalarAction a x) = 0) (x : R) (hx : ¬ IsUnit x) :
    (objectTowerCohomology J U i).map (towerWittAction p a (WittVector.teichmuller p x)) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨y,z,rfl,hy,hz⟩ := tilted_nonunit_factors p x hx
  rw [map_mul, action_mul]
  let G := sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U)
  apply towerSections_annihilation G _ i _ _ _ _ (transition_epi p U)
  · intro n
    rw [action_teich]
    exact finiteWitt_annihilation a p U _ (h _ hi) n z hz
  · intro hj n
    rw [action_teich]
    exact finiteWitt_annihilation a p U _ (h _ hj) n y hy

private theorem complete_annihilation {M : Type*} [AddCommGroup M]
    (hc : IsDerivedComplete (Ideal.span {(p : ℤ)}) M) (g : WittVector p R →+ M)
    (h : ∀ x, ¬ IsUnit x → g (WittVector.teichmuller p x) = 0) (w : WittVector p R)
    (hw : ∀ n, ¬ IsUnit (w.coeff n)) : g w = 0 := by
  let t := fun x : WittVector p R => (WittVector.exists_eq_teichmuller_add_natCast_mul x).choose
  let u (i : ℕ) := t^[i] w
  have step (i : ℕ) : u i = WittVector.teichmuller p ((u i).teichmullerCoeff 0) +
      p * u (i+1) ∧ ∀ n, (u (i+1)).teichmullerCoeff n = (u i).teichmullerCoeff (n+1) := by
    rw [show u (i+1) = t (u i) from Function.iterate_succ_apply' _ _ _]
    exact (WittVector.exists_eq_teichmuller_add_natCast_mul (u i)).choose_spec
  have hn (i n : ℕ) : ¬ IsUnit ((u i).teichmullerCoeff n) := by
    induction i generalizing n with
    | zero =>
      intro e
      apply hw n
      rw [← WittVector.teichmullerCoeff_pow]
      exact e.pow _
    | succ i ih =>
      rw [(step i).2]
      exact ih _
  let v := fun i => g (u i)
  have he : telescope M (p : ℤ) v = 0 := by
    funext i
    rw [telescope_apply, Pi.zero_apply, natCast_zsmul, sub_eq_zero]
    change g (u i) = p • g (u (i+1))
    conv => lhs; rw [(step i).1]
    rw [map_add, h _ (hn i 0), zero_add, ← nsmul_eq_mul, map_nsmul]
  have hz := (isDerivedComplete_span_singleton_iff.mp hc).1
    (he.trans (map_zero (telescope M (p : ℤ))).symm)
  exact congrFun hz 0

/-- Paper: BMS remark after Lemma 5.5. Every Witt vector with all coordinates
in the maximal ideal kills higher derived sections of the Witt tower. -/
theorem finiteWittTower_annihilation (U : D) (i : ℕ) (hi : 0 < i)
    (h : ∀ j : ℕ, 0 < j → ∀ x : R, ¬ IsUnit x →
      (objectCohomology J U j).map (scalarAction a x) = 0) (w : WittVector p R)
    (hw : ∀ n, ¬ IsUnit (w.coeff n)) :
    (objectTowerCohomology J U i).map (towerWittAction p a w) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let G := sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op U)
  have hc := towerSections_complete G (finiteWittTower p F) p i (power_torsion p a)
  let H := objectTowerCohomology J U (i+1)
  have : H.Additive := Stacks.DerivedLinear.rightDerived_additive (towerSections G) _
  apply ConcreteCategory.hom_ext
  intro z
  let g : WittVector p R →+ H.obj (finiteWittTower p F) :=
    { toFun := fun x => H.map (towerWittAction p a x) z
      map_zero' := by rw [action_zero, Functor.map_zero]; rfl
      map_add' := fun x y => by rw [action_add, Functor.map_add]; rfl }
  exact complete_annihilation p hc g (fun x hx => ConcreteCategory.congr_hom
    (finiteWittTower_teich p a U _ hi h x hx) z) w hw

end Scalars

end Masullo.Foundations.PrismaticSite.AOmega
