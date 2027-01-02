module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Tilt
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affine
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Tilt_Cohomology_Imports

/-!
# Étale cohomology of the generic fibre of an integral perfectoid ring

Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1. We pass from derived étale
sections to étale cohomology groups. For an integral perfectoid ring `S` the groups
`H^q(Spec S[1/p], ℤ/p)` are the kernel and the cokernel of `1 - F` on `S♭[1/ϖ]` for `q = 0, 1`.
They vanish for `q ≥ 2`. In every degree they agree with the groups of `Spec S♭[1/ϖ]`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti
open TauCeti.Perfectoid CochainComplex HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.Complete.BettiLattices.IntegralEtale
open Masullo.ADIV.PrimeComparison.ArtinSchreier Masullo.ADIV.PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard
universe u

section Fibre
variable {A B : AddCommGrpCat.{u}} (f : A ⟶ B)

local notation "K" => mappingCocone (CategoryTheory.Functor.map (singleFunctor AddCommGrpCat 0) f)
local notation "s" => singleObjHomologySelfIso (ComplexShape.up ℤ) (0 : ℤ)

/-- An injective map of groups onto the kernel, after a change of the target square. -/
private theorem kernel_equiv {S : ShortComplex AddCommGrpCat.{u}} (h : S.Exact) [Mono S.f]
    (a : S.X₂ ≅ A) (b : S.X₃ ≅ B) (w : S.g ≫ b.hom = a.hom ≫ f) :
    Nonempty (S.X₁ ≃+ f.hom.ker) := by
  have hr : (S.f ≫ a.hom).hom.range = f.hom.ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : (S.f ≫ a.hom) ≫ f = 0 := by
        rw [Category.assoc, ← w, ← Category.assoc, S.zero, zero_comp]
      exact ConcreteCategory.congr_hom hx x
    · intro hy
      have hz : S.g (a.inv y) = 0 := by
        have hb : b.hom (S.g (a.inv y)) = f (a.hom (a.inv y)) :=
          ConcreteCategory.congr_hom w (a.inv y)
        rw [Iso.inv_hom_id_apply] at hb
        apply ((ConcreteCategory.bijective_of_isIso b.hom).1)
        exact (hb.trans hy).trans (map_zero _).symm
      obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff S).mp h _ hz
      exact ⟨x, (congrArg a.hom hx).trans (Iso.inv_hom_id_apply a y)⟩
  exact ⟨(AddMonoidHom.ofInjective ((AddCommGrpCat.mono_iff_injective (S.f ≫ a.hom)).mp
    inferInstance)).trans (AddEquiv.addSubgroupCongr hr)⟩

/-- A surjective map of groups out of the cokernel, after a change of the source square. -/
private theorem cokernel_equiv {S : ShortComplex AddCommGrpCat.{u}} (h : S.Exact) [Epi S.g]
    (a : S.X₁ ≅ A) (b : S.X₂ ≅ B) (w : S.f ≫ b.hom = a.hom ≫ f) :
    Nonempty (S.X₃ ≃+ B ⧸ f.hom.range) := by
  have hr : f.hom.range = (b.inv ≫ S.g).hom.ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : f ≫ b.inv ≫ S.g = 0 := by
        rw [← cancel_epi a.hom, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id_assoc,
          S.zero, comp_zero]
      exact ConcreteCategory.congr_hom hx x
    · intro hy
      obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff S).mp h (b.inv y) hy
      refine ⟨a.hom x, ?_⟩
      have hb : b.hom (S.f x) = f (a.hom x) := ConcreteCategory.congr_hom w x
      exact hb.symm.trans ((congrArg b.hom hx).trans (Iso.inv_hom_id_apply b y))
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hr).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (b.inv ≫ S.g).hom
      ((AddCommGrpCat.epi_iff_surjective (b.inv ≫ S.g)).mp inferInstance))).symm⟩

private theorem single_square :
    homologyMap ((singleFunctor _ 0).map f) 0 ≫ (s B).hom = (s A).hom ≫ f :=
  singleObjHomologySelfIso_hom_naturality _ 0 f

private theorem fibre_zero : Nonempty ((K).homology 0 ≃+ f.hom.ker) := by
  let T := mappingCocone.triangle ((singleFunctor AddCommGrpCat.{u} 0).map f)
  have hT := DerivedCategory.mappingCocone_triangle_distinguished
    ((singleFunctor AddCommGrpCat.{u} 0).map f)
  have : Mono (homologyMap T.mor₁ 0) :=
    (homologyMap_exact₁_of_distTriang T hT (-1) 0).mono_g
      ((isZero_single_obj_homology (.up ℤ) 0 B (-1) (by decide)).eq_of_src _ _)
  exact kernel_equiv f (homologyMap_exact₂_of_distTriang T hT 0) (s A) (s B) (single_square f)

private theorem fibre_one : Nonempty ((K).homology 1 ≃+ B ⧸ f.hom.range) := by
  let T := mappingCocone.triangle ((singleFunctor AddCommGrpCat.{u} 0).map f)
  have hT := DerivedCategory.mappingCocone_triangle_distinguished
    ((singleFunctor AddCommGrpCat.{u} 0).map f)
  have : Epi (homologyδOfTriangle T 0 1) := (homologyMap_exact₁_of_distTriang T hT 0 1).epi_f
    ((isZero_single_obj_homology (.up ℤ) 0 A 1 (by decide)).eq_of_tgt _ _)
  exact cokernel_equiv f (homologyMap_exact₃_of_distTriang T hT 0 1) (s A) (s B) (single_square f)

private theorem fibre_vanish (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) : IsZero ((K).homology n) := by
  let T := mappingCocone.triangle ((singleFunctor AddCommGrpCat.{u} 0).map f)
  have hT := DerivedCategory.mappingCocone_triangle_distinguished
    ((singleFunctor AddCommGrpCat.{u} 0).map f)
  exact (homologyMap_exact₁_of_distTriang T hT (n - 1) n).isZero_of_both_zeros
    ((isZero_single_obj_homology (.up ℤ) 0 B (n - 1) (by omega)).eq_of_src _ _)
    ((isZero_single_obj_homology (.up ℤ) 0 A n h₀).eq_of_tgt _ _)

end Fibre

section Groups
attribute [local instance] enoughInjectives

/-- Extension groups in two universes are isomorphic as groups. -/
private def extEquiv {C : Type*} [Category* C] [Abelian C] [HasExt.{1} C] [HasExt.{2} C] {X Y : C}
    (n : ℕ) : Ext.{1} X Y n ≃+ Ext.{2} X Y n :=
  { Ext.chgUniv.{2, 1} with
    map_add' := fun x y ↦ by
      let := HasDerivedCategory.standard C
      apply Ext.homEquiv.injective
      change Ext.homEquiv (Ext.chgUniv (x + y)) = Ext.homEquiv (Ext.chgUniv x + Ext.chgUniv y)
      simp [Ext.homEquiv_chgUniv] }

/-- Derived sections compute sheaf cohomology with extension groups in the coefficient universe. -/
private theorem derived_cohomology (X : Scheme.{u})
    [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})] (m n : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (n : ℤ)).obj (value X m) ≃+
      Sheaf.H.{u + 1} (coefficients X m) n) := by
  let t := identityTerminal X
  let G := sections X (Scheme.Etale.mk (𝟙 X))
  have : PreservesFiniteLimits G := by unfold G sections; infer_instance
  let P := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let α : extFunctorObj P 0 ≅ G :=
    NatIso.ofComponents (fun F ↦ (Sheaf.H.equiv₀.{u + 1} F t).toAddCommGrpIso) (fun f ↦ by
      ext x
      exact (Sheaf.H.equiv₀_naturality t f x).symm)
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived_of_extZeroIso G P α n
  exact ⟨((derivedValueCohomology G n).app (coefficients X m) ≪≫
    (e.app (coefficients X m)).symm).addCommGroupIsoToAddEquiv⟩

attribute [local instance] HasExt.standard

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the derived étale sections with
coefficients `ℤ/m` is the étale cohomology of the constant sheaf, in all degrees. -/
public theorem value_cohomology (X : Scheme.{0}) (m n : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor AddCommGrpCat.{1} (n : ℤ)).obj (value X m) ≃+
      (etaleFunctor X n).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))) := by
  have := enoughInjectives.{0} X
  have : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
    hasExt_of_enoughInjectives.{1} _
  obtain ⟨e⟩ := derived_cohomology X m n
  exact ⟨e.trans (extEquiv n)⟩

end Groups

section Characteristic
variable {p : ℕ} (R : Type) [CommRing R]

/-- The groups of an affine scheme of characteristic `p` through the fibre of `1 - F`. -/
private theorem characteristic (hp : p.Prime) (hR : (p : R) = 0) (n : ℕ) :
    Nonempty ((affineEtale p n).obj (CommRingCat.of R) ≃+
      (mappingCocone ((singleFunctor AddCommGrpCat.{1} 0).map
        (AddCommGrpCat.uliftFunctor.{1, 0}.map (oneSubFrobenius R hp hR)))).homology (n : ℤ)) := by
  obtain ⟨a⟩ := value_cohomology (Spec (CommRingCat.of R)) p n
  let I := coefficientResolution (Spec (CommRingCat.of R)) p
  let t := identityTerminal (Spec (CommRingCat.of R))
  let e := (modelIso I t).symm ≪≫ affineIso R hp hR I _ t
  exact ⟨a.symm.trans ((DerivedCategory.homologyFunctor _ (n : ℤ)).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ (n : ℤ)).app _).addCommGroupIsoToAddEquiv⟩

/-- The kernel is unchanged by a universe lift. -/
private theorem kernel_lift {A B : AddCommGrpCat.{0}} (f : A ⟶ B) :
    Nonempty ((AddCommGrpCat.uliftFunctor.{1, 0}.map f).hom.ker ≃+ f.hom.ker) :=
  ⟨{ toFun := fun x ↦ ⟨x.val.down, congrArg ULift.down x.property⟩
     invFun := fun x ↦ ⟨⟨x.val⟩, congrArg ULift.up x.property⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl }⟩

/-- The cokernel is unchanged by a universe lift. -/
private theorem cokernel_lift {A B : AddCommGrpCat.{0}} (f : A ⟶ B) :
    Nonempty ((AddCommGrpCat.uliftFunctor.{1, 0}.obj B ⧸
      (AddCommGrpCat.uliftFunctor.{1, 0}.map f).hom.range) ≃+ B ⧸ f.hom.range) := by
  refine ⟨QuotientAddGroup.congr _ _ AddEquiv.ulift ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x.down, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨⟨x⟩, rfl⟩, rfl⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Artin–Schreier theory for an affine scheme of
characteristic `p`: the group in degree zero is the kernel of `x ↦ x - xᵖ`. -/
public theorem affineEtale_characteristic_zero (hp : p.Prime) (hR : (p : R) = 0) :
    Nonempty ((affineEtale p 0).obj (CommRingCat.of R) ≃+ (oneSubFrobenius R hp hR).hom.ker) := by
  obtain ⟨a⟩ := characteristic R hp hR 0
  obtain ⟨b⟩ := fibre_zero (AddCommGrpCat.uliftFunctor.{1, 0}.map (oneSubFrobenius R hp hR))
  obtain ⟨c⟩ := kernel_lift (oneSubFrobenius R hp hR)
  exact ⟨(a.trans b).trans c⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Artin–Schreier theory for an affine scheme of
characteristic `p`: the group in degree one is the cokernel of `x ↦ x - xᵖ`. -/
public theorem affineEtale_characteristic_one (hp : p.Prime) (hR : (p : R) = 0) :
    Nonempty ((affineEtale p 1).obj (CommRingCat.of R) ≃+
      R ⧸ (oneSubFrobenius R hp hR).hom.range) := by
  obtain ⟨a⟩ := characteristic R hp hR 1
  obtain ⟨b⟩ := fibre_one (AddCommGrpCat.uliftFunctor.{1, 0}.map (oneSubFrobenius R hp hR))
  obtain ⟨c⟩ := cokernel_lift (oneSubFrobenius R hp hR)
  exact ⟨(a.trans b).trans c⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Artin–Schreier theory for an affine scheme of
characteristic `p`: the groups in degrees at least two vanish. -/
public theorem affineEtale_characteristic_isZero (hp : p.Prime) (hR : (p : R) = 0) (q : ℕ)
    (hq : 2 ≤ q) : IsZero ((affineEtale p q).obj (CommRingCat.of R)) := by
  obtain ⟨a⟩ := characteristic R hp hR q
  have h := AddCommGrpCat.subsingleton_of_isZero (fibre_vanish
    (AddCommGrpCat.uliftFunctor.{1, 0}.map (oneSubFrobenius R hp hR)) (q : ℤ)
    (by omega) (by omega))
  have := a.toEquiv.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end Characteristic

section Perfectoid
variable {p : Nat.Primes} [Fact p.val.Prime] {S : Type} [CommRing S]
  [IsIntegralPerfectoid p.val S] [Fact (¬ IsUnit (p.val : S))]
  (X : Type) [CommRing X] [Algebra S X] [IsLocalization.Away (p.val : S) X]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. Algebraic tilting
in all degrees: `H^q(Spec S[1/p], ℤ/p)` and `H^q(Spec S♭[1/ϖ], ℤ/p)` are isomorphic. Here `S` is
integral perfectoid and the sharp of `ϖ` is associated to `p`. -/
public theorem affineEtale_tilting (ϖ : PreTilt S p.val) (hϖ : Associated ϖ.untilt (p.val : S))
    (q : ℕ) : Nonempty ((affineEtale p.val q).obj (CommRingCat.of X) ≃+
      (affineEtale p.val q).obj (CommRingCat.of (Localization.Away ϖ))) := by
  obtain ⟨e⟩ := tilting X ϖ hϖ
  obtain ⟨a⟩ := value_cohomology (Spec (CommRingCat.of X)) p.val q
  obtain ⟨b⟩ := value_cohomology (Spec (CommRingCat.of (Localization.Away ϖ))) p.val q
  exact ⟨(a.symm.trans
    ((DerivedCategory.homologyFunctor _ (q : ℤ)).mapIso e).addCommGroupIsoToAddEquiv).trans b⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. For an integral
perfectoid ring `S` the group `H⁰(Spec S[1/p], ℤ/p)` is the kernel of `1 - F` on `S♭[1/ϖ]`. -/
public theorem affineEtale_perfectoid_zero (ϖ : PreTilt S p.val)
    (hϖ : Associated ϖ.untilt (p.val : S)) :
    Nonempty ((affineEtale p.val 0).obj (CommRingCat.of X) ≃+
      (oneSubFrobenius (Localization.Away ϖ) p.property (tilt_natCast ϖ)).hom.ker) := by
  obtain ⟨a⟩ := affineEtale_tilting X ϖ hϖ 0
  obtain ⟨b⟩ := affineEtale_characteristic_zero _ p.property (tilt_natCast ϖ)
  exact ⟨a.trans b⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. For an integral
perfectoid ring `S` the group `H¹(Spec S[1/p], ℤ/p)` is the cokernel of `1 - F` on `S♭[1/ϖ]`. -/
public theorem affineEtale_perfectoid_one (ϖ : PreTilt S p.val)
    (hϖ : Associated ϖ.untilt (p.val : S)) :
    Nonempty ((affineEtale p.val 1).obj (CommRingCat.of X) ≃+
      Localization.Away ϖ ⧸
        (oneSubFrobenius (Localization.Away ϖ) p.property (tilt_natCast ϖ)).hom.range) := by
  obtain ⟨a⟩ := affineEtale_tilting X ϖ hϖ 1
  obtain ⟨b⟩ := affineEtale_characteristic_one _ p.property (tilt_natCast ϖ)
  exact ⟨a.trans b⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. For an integral
perfectoid ring `S`, given only through a model `X` of `S[1/p]`, the groups
`H^q(Spec S[1/p], ℤ/p)` vanish for all `q ≥ 2`. -/
public theorem affineEtale_perfectoid_isZero (S : Type) [CommRing S]
    [IsIntegralPerfectoid p.val S] [Fact (¬ IsUnit (p.val : S))] (X : Type) [CommRing X]
    [Algebra S X] [IsLocalization.Away (p.val : S) X] (q : ℕ) (hq : 2 ≤ q) :
    IsZero ((affineEtale p.val q).obj (CommRingCat.of X)) := by
  obtain ⟨ϖ, hϖ⟩ := IsIntegralPerfectoid.exists_associated_untilt_natCast (p := p.val) (A := S)
  obtain ⟨a⟩ := affineEtale_tilting X ϖ hϖ q
  exact (affineEtale_characteristic_isZero _ p.property (tilt_natCast ϖ) q hq).of_iso
    a.toAddCommGrpIso

end Perfectoid
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
