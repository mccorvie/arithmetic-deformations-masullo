module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine_Imports

/-! Gaussian degree zero on the singleton cover. -/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite.AOmega.InvertMu
open StacksDraft.DerivedCategoryHomology
open AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

section

private def derivedLift {R S : Type} [CommRing R] [CommRing S]
    (F G : ModuleCat.{0} R ⥤ ModuleCat.{1} S) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{0} R) (.up ℤ))
    (Q ⋙ F.mapDerivedCategory) (Q ⋙ G.mapDerivedCategory) _ _
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) Q ≪≫
      G.mapDerivedCategoryFactors.symm)

end

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "T" => Localization.Away (PeriodData.μ d)
local notation "U(" R ")" => (ModuleCat.uliftFunctor R : (ModuleCat R : Type 1) ⥤ (ModuleCat R : Type 2))

section Single

open RingTheory.TorIndependence
open scoped ChangeOfRings

local notation "S(" C ")" => DerivedCategory.singleFunctor C 0
local notation "H(" C ")" => DerivedCategory.homologyFunctor C 0
local notation "s(" F ")" => Iso.hom (Functor.mapDerivedCategorySingleFunctor F 0)
local notation "v(" C ")" => Iso.hom (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0)

private theorem compatHomology {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    mapDerivedCategoryHomologyIso F 0 = F.mapDerivedCategoryHomologyIso 0 := by
  refine Iso.ext (Localization.natTrans_ext Q
    (HomologicalComplex.quasiIso C (.up ℤ)) fun P => ?_)
  rw [Functor.mapDerivedCategoryHomologyIso_hom_app_Q]
  simp only [mapDerivedCategoryHomologyIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

  rfl

private theorem liftDeriv {R S : Type} [CommRing R] [CommRing S]
    (F G : ModuleCat.{0} R ⥤ ModuleCat.{1} S) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    (derivedLift F G e).hom = e.hom.mapDerivedCategory := by
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso (ModuleCat.{0} R) (.up ℤ))
  intro P
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [derivedLift, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Iso.symm_hom,
    Functor.whiskerRight_app, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]

  rfl

private theorem square {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    (u : A ⥤ B) (g : B ⥤ D) (a : A ⥤ C) (b : C ⥤ D)
    [u.Additive] [g.Additive] [a.Additive] [b.Additive]
    [PreservesFiniteLimits u] [PreservesFiniteLimits g] [PreservesFiniteLimits a]
    [PreservesFiniteLimits b] [PreservesFiniteColimits u] [PreservesFiniteColimits g]
    [PreservesFiniteColimits a] [PreservesFiniteColimits b]
    (σ : u ⋙ g ≅ a ⋙ b) (M : A) :
    let X := (S(A)).obj M
    (Functor.mapDerivedCategoryCompIso u g).hom.app X ≫ σ.hom.mapDerivedCategory.app X ≫
      (Functor.mapDerivedCategoryCompIso a b).inv.app X ≫
      b.mapDerivedCategory.map ((s(a)).app M) ≫ (s(b)).app (a.obj M) =
    g.mapDerivedCategory.map ((s(u)).app M) ≫ (s(g)).app (u.obj M) ≫
      (S(D)).map (σ.hom.app M) := by
  dsimp only
  rw [← Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app,
    Iso.inv_hom_id_app_assoc, NatTrans.mapDerivedCategory_app_singleFunctor_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app,
    Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app_assoc]

  erw [Category.comp_id]

private theorem flatAfter {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    (a : A ⥤ B) (b : B ⥤ D) [a.Additive] [b.Additive]
    [PreservesFiniteLimits a] [PreservesFiniteLimits b]
    [PreservesFiniteColimits a] [PreservesFiniteColimits b]
    (M : A) {Y : DerivedCategory B} (f : Y ⟶ a.mapDerivedCategory.obj ((S(A)).obj M)) :
    (mapDerivedCategoryHomologyIso b 0).hom.app Y ≫
      b.map ((H(B)).map f ≫ (a.mapDerivedCategoryHomologyIso 0).hom.app ((S(A)).obj M)) ≫
      b.map (a.map ((v(A)).app M)) =
    (H(D)).map (b.mapDerivedCategory.map f ≫ b.mapDerivedCategory.map ((s(a)).app M) ≫
      (s(b)).app (a.obj M)) ≫ (v(D)).app (b.obj (a.obj M)) := by
  rw [compatHomology]
  have h₁ := (b.mapDerivedCategoryHomologyIso 0).hom.naturality f
  have h₂ := (b.mapDerivedCategoryHomologyIso 0).hom.naturality ((s(a)).app M)
  dsimp only [Functor.comp_map] at h₁ h₂
  simp only [Functor.map_comp, Category.assoc]
  rw [Stacks.MapDerivedHomologyCompat.homology_map_mapDerivedCategorySingleFunctor_hom_app,
    reassoc_of% h₂, ← b.map_comp ((H(B)).map ((s(a)).app M)), Stacks.MapDerivedHomologyCompat.homology_map_mapDerivedCategorySingleFunctor_hom_app,
    reassoc_of% h₁, b.map_comp]

private theorem squareH {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    (u : A ⥤ B) (g : B ⥤ D) (a : A ⥤ C) (b : C ⥤ D)
    [u.Additive] [g.Additive] [a.Additive] [b.Additive]
    [PreservesFiniteLimits u] [PreservesFiniteLimits g] [PreservesFiniteLimits a]
    [PreservesFiniteLimits b] [PreservesFiniteColimits u] [PreservesFiniteColimits g]
    [PreservesFiniteColimits a] [PreservesFiniteColimits b]
    (σ : u ⋙ g ≅ a ⋙ b) (M : A) {K : DerivedCategory D} {Y : DerivedCategory C}
    (e : K ⟶ g.mapDerivedCategory.obj (u.mapDerivedCategory.obj ((S(A)).obj M)))
    (f : Y ≅ a.mapDerivedCategory.obj ((S(A)).obj M)) :
    let X := (S(A)).obj M
    let l := e ≫ (Functor.mapDerivedCategoryCompIso u g).hom.app X ≫ σ.hom.mapDerivedCategory.app X ≫
      (Functor.mapDerivedCategoryCompIso a b).inv.app X ≫ b.mapDerivedCategory.map f.inv
    ((H(D)).map l ≫ (mapDerivedCategoryHomologyIso b 0).hom.app Y) ≫
      b.map ((H(C)).map f.hom ≫ (a.mapDerivedCategoryHomologyIso 0).hom.app X) ≫
      b.map (a.map ((v(A)).app M)) =
    (H(D)).map (e ≫ g.mapDerivedCategory.map ((s(u)).app M) ≫ (s(g)).app (u.obj M)) ≫
      (v(D)).app (g.obj (u.obj M)) ≫ σ.hom.app M := by
  dsimp only
  rw [Category.assoc, flatAfter, ← Category.assoc, ← Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, f.inv_hom_id_assoc, square]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
  erw [(v(D)).naturality (σ.hom.app M)]
  simp only [Functor.map_comp, Category.assoc]
  rfl

private theorem throughComplex {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    (u : A ⥤ B) (g : B ⥤ D) [u.Additive] [g.Additive]
    [PreservesFiniteLimits u] [PreservesFiniteLimits g]
    [PreservesFiniteColimits u] [PreservesFiniteColimits g]
    (J : DerivedCategory B ⥤ DerivedCategory D)
    (p : Q ⋙ J ≅ g.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (e : J ≅ g.mapDerivedCategory)
    (he : ∀ P, e.hom.app (Q.obj P) ≫ g.mapDerivedCategoryFactors.hom.app P = p.hom.app P)
    (M : A) {K : CochainComplex A ℤ} (j : K ⟶ (CochainComplex.singleFunctor A 0).obj M) :
    let r := (u.mapHomologicalComplex (.up ℤ)).map j ≫
      (HomologicalComplex.singleMapHomologicalComplex u (.up ℤ) 0).hom.app M
    let t := (g.mapHomologicalComplex (.up ℤ)).map r ≫
      (HomologicalComplex.singleMapHomologicalComplex g (.up ℤ) 0).hom.app (u.obj M)
    let X := (S(A)).obj M
    J.map (u.mapDerivedCategory.map (Q.map j ≫ (singleFunctorIsoCompQ A 0).inv.app M)) ≫
      e.hom.app (u.mapDerivedCategory.obj X) ≫
      g.mapDerivedCategory.map ((s(u)).app M) ≫ (s(g)).app (u.obj M) =
    (J.map (u.mapDerivedCategoryFactors.hom.app K) ≫
      p.hom.app ((u.mapHomologicalComplex (.up ℤ)).obj K)) ≫ Q.map t := by
  dsimp only
  have h (L : CochainComplex B ℤ) (l : L ⟶ (CochainComplex.singleFunctor B 0).obj (u.obj M)) :
      J.map (Q.map l) ≫ e.hom.app ((S(B)).obj (u.obj M)) ≫ (s(g)).app (u.obj M) =
      p.hom.app L ≫ Q.map ((g.mapHomologicalComplex (.up ℤ)).map l ≫
        (HomologicalComplex.singleMapHomologicalComplex g (.up ℤ) 0).hom.app (u.obj M)) := by
    have hp := p.hom.naturality l
    dsimp only [Functor.comp_map] at hp
    rw [Functor.mapDerivedCategorySingleFunctor_hom_app]
    simp only [singleFunctorIsoCompQ_hom_app, singleFunctorIsoCompQ_inv_app,
      Category.comp_id, Functor.map_comp]
    erw [g.mapDerivedCategory.map_id, Category.id_comp, reassoc_of% he, reassoc_of% hp]
  have hu := u.mapDerivedCategoryFactors.hom.naturality j
  dsimp only [Functor.comp_map] at hu
  have hju : u.mapDerivedCategory.map (Q.map j ≫ (singleFunctorIsoCompQ A 0).inv.app M) ≫
      (s(u)).app M = u.mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((u.mapHomologicalComplex (.up ℤ)).map j ≫
          (HomologicalComplex.singleMapHomologicalComplex u (.up ℤ) 0).hom.app M) := by
    rw [Functor.mapDerivedCategorySingleFunctor_hom_app]
    simp only [singleFunctorIsoCompQ_hom_app, singleFunctorIsoCompQ_inv_app, Category.comp_id]
    erw [Category.comp_id (Q.map j), u.mapDerivedCategory.map_id, Category.id_comp, reassoc_of% hu, ← Q.map_comp]
  rw [← e.hom.naturality_assoc, ← J.map_comp_assoc, hju, J.map_comp, Category.assoc]
  erw [h, Category.assoc]

private theorem localLiftFactor {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
    (g : B ⥤ D) [g.Additive] [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    (J : DerivedCategory B ⥤ DerivedCategory D)
    (p : Q ⋙ J ≅ g.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (P : CochainComplex B ℤ) :
    let e := Localization.liftNatIso Q (HomologicalComplex.quasiIso B (.up ℤ))
        (Q ⋙ J) (Q ⋙ g.mapDerivedCategory) J g.mapDerivedCategory
        (p ≪≫ g.mapDerivedCategoryFactors.symm)
    e.hom.app (Q.obj P) ≫ g.mapDerivedCategoryFactors.hom.app P = p.hom.app P := by
  simp only [Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
    Category.assoc, Iso.inv_hom_id_app]

/-- The comparison of small and large localization on an extended single complex,
evaluated on degree zero. -/
private theorem localizationH_single (M : ModuleCat.{0} d.W)
    {K : CochainComplex (ModuleCat.{0} d.W) ℤ}
    (j : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{0} d.W) 0).obj M) :
    let a := algebraMap d.W T
    have hf : a.Flat := RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat T (Submonoid.powers d.μ))
    let E := ModuleCat.extendScalars.{0,0,0} a
    let G := ModuleCat.extendScalars.{0,0,1} a
    let X := (S(ModuleCat.{0} d.W)).obj M
    let u := U(d.W)
    let v := U(T)
    let r := (u.mapHomologicalComplex (.up ℤ)).map j ≫
      (HomologicalComplex.singleMapHomologicalComplex u (.up ℤ) 0).hom.app M
    let t := (G.mapHomologicalComplex (.up ℤ)).map r ≫
      (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app (u.obj M)
    let p := (invertMuLarge d).map (u.mapDerivedCategoryFactors.hom.app K) ≫
      (invertMuLargeFactors d).hom.app ((u.mapHomologicalComplex (.up ℤ)).obj K)
    ∃ σ : G.obj (u.obj M) ⟶ v.obj (E.obj M),
      (∀ x : M, σ.hom ((1 : T) ⊗ₜ[d.W, a] (ULift.up x : u.obj M)) =
        ULift.up ((1 : T) ⊗ₜ[d.W, a] x)) ∧
      (localized d 0).map (u.mapDerivedCategory.map (Q.map j ≫
        (singleFunctorIsoCompQ (ModuleCat.{0} d.W) 0).inv.app M)) ≫
        (localizationH d 0).inv.app X ≫
          v.map ((flatDerivedHomologyIso a hf 0).hom.app X) ≫
          v.map (E.map ((v(ModuleCat.{0} d.W)).app M)) =
      (H(ModuleCat.{1} T)).map (p ≫ Q.map t) ≫ (v(ModuleCat.{1} T)).app (G.obj (u.obj M)) ≫ σ := by
  let a := algebraMap d.W T
  have hf : a.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T (Submonoid.powers d.μ))
  let E := ModuleCat.extendScalars.{0,0,0} a
  let G := ModuleCat.extendScalars.{0,0,1} a
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : PreservesFiniteLimits G := extendScalars_preservesFiniteLimits_of_flat' a hf
  have := (ModuleCat.extendRestrictScalarsAdj.{1,0,0} a).isLeftAdjoint
  let e : invertMuLarge d ≅ G.mapDerivedCategory :=
    Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{1} d.W) (.up ℤ))
      (Q ⋙ invertMuLarge d) (Q ⋙ G.mapDerivedCategory) _ _
      (invertMuLargeFactors d ≪≫ G.mapDerivedCategoryFactors.symm)
  obtain ⟨σ, hσ, hw⟩ := localizationH_eq d 0
  let X := (S(ModuleCat.{0} d.W)).obj M
  let Y := U(d.W).mapDerivedCategory.obj X
  refine ⟨σ.hom.app M, hσ M, ?_⟩
  rw [hw]
  have hs := squareH U(d.W) G E U(T) σ M (e.hom.app Y) ((flatDerivedExtensionScalarsIso a hf).app X)
  have he := throughComplex U(d.W) G (invertMuLarge d) (invertMuLargeFactors d) e
    (localLiftFactor G (invertMuLarge d) (invertMuLargeFactors d)) M j
  rw [← liftDeriv] at hs
  refine Eq.trans (congrArg (fun k => (localized d 0).map
    (U(d.W).mapDerivedCategory.map (Q.map j ≫
        (singleFunctorIsoCompQ (ModuleCat.{0} d.W) 0).inv.app M)) ≫ k) hs) ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (((H(ModuleCat.{1} T)).map_comp _ _).symm.trans (congrArg (H(ModuleCat.{1} T)).map he)))

end Single
end Masullo.Complete.BettiLattices.ProperBetaMaster


namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu CoherentChange
open ProperBetaMaster RingTheory.TorIndependence DerivedCategory
open scoped ChangeOfRings TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local instance affineEvalThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩
variable (d : PeriodData 2 three)
local instance affineEvalPair : PeriodPair (cyclo d) := instPeriodPairCyclo (cyclo d)
local instance affineEvalW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "H₀(" R ")" => DerivedCategory.homologyFunctor (ModuleCat R) 0

private def genIso :
        (H₀(T₃)).obj ((invertMuLarge d).obj (qSiteSource d)) ≅
          (ModuleCat.extendScalars.{0, 0, 1} (algebraMap d.W T₃)).obj
            ((ModuleCat.uliftFunctor.{1, 0} d.W).obj (ModuleCat.of d.W d.W)) := by
      let U := ModuleCat.uliftFunctor.{1, 0} d.W
      let E := ModuleCat.extendScalars.{0, 0, 1} (algebraMap d.W T₃)
      let K₀ := (CochainComplex.single₀ (ModuleCat.{0} d.W)).obj (ModuleCat.of d.W d.W)
      let iso1 : (invertMuLarge d).obj (qSiteSource d) ≅
          DerivedCategory.Q.obj
            ((E.mapHomologicalComplex (.up ℤ)).obj
              ((U.mapHomologicalComplex (.up ℤ)).obj (K₀.extend ComplexShape.embeddingUpNat))) :=
        (invertMuLarge d).mapIso (U.mapDerivedCategoryFactors.app (K₀.extend ComplexShape.embeddingUpNat))
          ≪≫ (invertMuLargeFactors d).app ((U.mapHomologicalComplex (.up ℤ)).obj
            (K₀.extend ComplexShape.embeddingUpNat))
      let iso2 : (E.mapHomologicalComplex (.up ℤ)).obj
            ((U.mapHomologicalComplex (.up ℤ)).obj (K₀.extend ComplexShape.embeddingUpNat)) ≅
          (CochainComplex.singleFunctor (ModuleCat.{1} T₃) 0).obj
            (E.obj (U.obj (ModuleCat.of d.W d.W))) :=
        (E.mapHomologicalComplex (.up ℤ)).mapIso
            ((U.mapHomologicalComplex (.up ℤ)).mapIso
              (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
                (ModuleCat.of d.W d.W) 0 0 rfl) ≪≫
              (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app
                (ModuleCat.of d.W d.W)) ≪≫
          (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).app
            (U.obj (ModuleCat.of d.W d.W))
      exact (H₀(T₃)).mapIso (iso1 ≪≫ DerivedCategory.Q.mapIso iso2) ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} T₃) 0).app _ ≪≫
        (HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{1} T₃) (.up ℤ) 0).app
          (E.obj (U.obj (ModuleCat.of d.W d.W)))

private theorem flatElem {A B : Type} [CommRing A] [CommRing B] (a : A →+* B) (hf : a.Flat)
    (M : ModuleCat.{0} A) (x : M) :
    let X := (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj M
    let v := (singleFunctorCompHomologyFunctorIso (ModuleCat.{0} A) 0).app M
    let E := ModuleCat.extendScalars.{0,0,0} a
    (E.map v.hom).hom (((flatDerivedHomologyIso a hf 0).hom.app X).hom
      (((extensionUnitClass a).app X).hom (v.inv.hom x))) = (1 : B) ⊗ₜ[A, a] x := by
  intro X v E
  let e := (flatDerivedHomologyIso a hf 0).app X
  have h : ((extensionUnitClass a).app X).hom (v.inv.hom x) =
      e.inv.hom ((1 : B) ⊗ₜ[A, a] (v.inv.hom x)) :=
    (flatDerivedHomologyIso_inv_app_one_tmul a hf 0 X (v.inv.hom x)).symm
  refine (congrArg (fun z => (E.map v.hom).hom (e.hom.hom z)) h).trans ?_
  refine (congrArg (E.map v.hom).hom (ModuleCat.hom_inv_apply e _)).trans ?_
  exact congrArg (fun z => (1 : B) ⊗ₜ[A, a] z) (ModuleCat.hom_inv_apply v x)

/-- The two localization comparisons agree on the free generator of W in degree zero. -/
theorem unitFromFormulas :
    localizedWClass d (unitSingle d.W) (singleUnitGenerator d.W) =
      degZeroUnitClass d (𝟙 ((liftW d).obj (unitSingle d.W))) := by
  let a := algebraMap d.W T₃
  have hf : a.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T₃ (Submonoid.powers d.μ))
  let E := ModuleCat.extendScalars.{0,0,0} a
  let V := ModuleCat.uliftFunctor.{1,0} T₃
  let M := ModuleCat.of d.W d.W
  let X := unitSingle d.W
  let j := HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl
  let v := (singleFunctorCompHomologyFunctorIso (ModuleCat.{0} d.W) 0).app M
  let l := (localizationH d 0).app X
  let f := (flatDerivedHomologyIso a hf 0).app X
  let β := l.symm ≪≫ V.mapIso f ≪≫ V.mapIso (E.mapIso v)
  apply β.toLinearEquiv.injective
  obtain ⟨σ, hσ, h⟩ := localizationH_single d M j.hom
  conv_rhs at h => rw [Stacks.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app]
  let y := ((extensionUnitClass a).app X).hom (singleUnitGenerator d.W)
  let z : V.obj ((H₀(T₃)).obj (d.invertMu.obj X)) := ULift.up y
  let x : M := (1 : d.W)
  refine Eq.trans (b := ULift.up ((1 : T₃) ⊗ₜ[d.W,a] x)) ?_ ?_
  · refine (congrArg (fun b => (V.map (E.map v.hom)).hom ((V.map f.hom).hom b))
      (ModuleCat.inv_hom_apply l z)).trans ?_
    exact congrArg ULift.up (flatElem a hf M x)
  · unfold degZeroUnitClass
    rw [Category.comp_id]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom h (qSiteUnitGen d)).symm
    refine (hσ x).symm.trans ?_
    have hgen : qSiteUnitGen d = (genIso d).inv.hom ((1 : T₃) ⊗ₜ[d.W, algebraMap d.W T₃]
      (ULift.up (1 : d.W) : (ModuleCat.uliftFunctor.{1, 0} d.W).obj (ModuleCat.of d.W d.W))) := qSiteUnitGen_eq d
    rw [hgen]
    exact congrArg σ.hom (ModuleCat.hom_inv_apply (genIso d) _).symm


open PeriodLabels
local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "G" => ProperBetaMaster.localized d 0
local notation "Kg" => completedDW d (siteD gaussian.hom gs)
local notation "A₀" => Gaussian.algebra
local notation "ζ₁" => (Subtype.mk (taylorZeroOne A₀) (taylorZeroOne_mem A₀) : taylorZeroCocycles A₀)
local instance affineEvalLaurent : Algebra (LaurentSeries B₂) T₃ := d.toTp.toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. It suffices to compute the two
affine values with a common integral coefficient. -/
theorem gaussian_left_eval_of_formulas
    (k : d.W)
    (hone : gaussianAffineClass d 1 =
      algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d ζ₁))
    (hz : gaussianAffineClass d gaussZ =
      algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d gaussianZeroZ)) :
    ∃ w₁ : d.W,
      ((G).map (gaussianSingletonChain d).hom).hom
        (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))) =
        algebraMap d.W T₃ w₁ • taylorDegZeroClass d ζ₁ ∧
      ((G).map (gaussianSingletonChain d).hom).hom
        (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ)))) =
        algebraMap d.W T₃ w₁ • taylorDegZeroClass d gaussianZeroZ := by
  exact gaussian_left_eval_singletonChain_of_affine d
    (qIso_eq_completedLocalizedHOfIso d gaussian.hom gs gp 0) (unitFromFormulas d) k hone hz


section AffineStep
attribute [local instance high] Ring.toIntAlgebra

open AffineFrame Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.Complete.CrystallineSite Hab.TaylorNatural Opposite
open Masullo.ADII.EtaleSection
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Res" => ModuleCat.restrictScalars taylor
local notation "res" => Functor.mapDerivedCategory (Res)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "Sm" => Affine.smoothRings.FullSubcategory
local notation "R₂" => (S ⊗[ℤ] Gaussian.algebra.obj)
local notation "Sp(" A ")" => Functor.obj smoothSpec (op A)

private theorem framed_value
    (e₀ : ∀ A : Sm, DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A)) ≅ qOmega.obj A)
    {n : ℕ} (P : FramedPresentation 0 n R₂) (x : GaussA) :
    let K := (Hh).obj P.L
    let e := e₀ A₀ ≪≫ (qOmegaSh_restrict_iso.app A₀).symm
    let j := (H₀(Sh)).mapIso (qOmegaShFramedIso P A₀ (Affine.fiberEquiv A₀)).symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
      K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
    let f := (H₀(Habiro)).mapIso e ≪≫ ((Res).mapDerivedCategoryHomologyIso 0).app _ ≪≫
      (Res).mapIso j
    (K.iCycles 0).hom ((asIso (K.homologyπ 0)).inv.hom
        (f.hom.hom (gaussianSections.symm (PowerSeries.C x)))) =
      AdicCompletion.of Ih (P.L.X 0) (fun _ => constIncl Gaussian.algebra.obj x) →
    coordinates A₀ P (value (gaussianConstantMap x ≫ (affineIso e₀ A₀).hom)) =
      PowerSeries.C (R := Gaussian.algebra.obj) x := by
  intro K e j f hx
  let g := qOmegaShIsoCochains.hom.app A₀
  let u := (Affine.framedEquiv P A₀ (Affine.fiberEquiv A₀)).inv
  let y := value (gaussianConstantMap x ≫ e.hom)
  have hval : value (gaussianConstantMap x ≫ (affineIso e₀ A₀).hom) =
      ((H₀(Sh)).map g).hom y := by
    exact (congrArg value (Category.assoc (gaussianConstantMap x) e.hom ((res).map g)).symm).trans
      (value_map (gaussianConstantMap x ≫ e.hom) g)
  rw [hval]
  apply coordinates_of_frame
  have hy : ((H₀(Sh)).map u).hom (((H₀(Sh)).map g).hom y) =
      ((H₀(Sh)).map (qOmegaShFramedIso P A₀ (Affine.fiberEquiv A₀)).inv).hom y := by
    erw [qOmegaShFramedIso_def P A₀ (Affine.fiberEquiv A₀), Iso.trans_inv, Functor.map_comp]
    rfl
  let j₀ := (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
    K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
  let a := (asIso (K.homologyπ 0)).inv ≫ K.iCycles 0
  change a.hom (j₀.hom.hom (((H₀(Sh)).map u).hom (((H₀(Sh)).map g).hom y))) = _
  rw [hy]
  unfold y
  erw [value_gaussian]
  exact hx

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. A natural affine comparison
reading the constant lifts in a single empty frame gives the same integral
period coefficient for both the unit and the Gaussian root. -/
theorem gaussian_affine_classes_of_natural_frame
    (hframe :
    ∃ (e₀ : ∀ B : Affine.smoothRings.FullSubcategory, DerivedCategory.Plus.ι.obj
        (completedSiteCohomology (smoothSpec.obj (op B))) ≅ qOmega.obj B)
      (k : ℕ) (P : FramedPresentation 0 k R₂),
      (∀ {B C : Affine.smoothRings.FullSubcategory} (f : B ⟶ C),
        DerivedCategory.Plus.ι.map (PairedSite.completedPullback (smoothSpec.map f.op)) ≫
          (e₀ C).hom = (e₀ B).hom ≫ qOmega.map f) ∧
      let K := (Hh).obj P.L
      let e := e₀ A₀ ≪≫ (qOmegaSh_restrict_iso.app A₀).symm
      let j := (H₀(Sh)).mapIso (qOmegaShFramedIso P A₀ (Affine.fiberEquiv A₀)).symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
        K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
      let f := (H₀(Habiro)).mapIso e ≪≫ ((Res).mapDerivedCategoryHomologyIso 0).app _ ≪≫
        (Res).mapIso j
      ∀ x : GaussA, (K.iCycles 0).hom ((asIso (K.homologyπ 0)).inv.hom
          (f.hom.hom (gaussianSections.symm (PowerSeries.C x)))) =
        AdicCompletion.of Ih ((P.L).X 0) (fun _ => constIncl Gaussian.algebra.obj x)) :
    ∃ k : d.W, gaussianAffineClass d 1 =
      algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d ζ₁) ∧
      gaussianAffineClass d gaussZ =
      algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d gaussianZeroZ) := by
  obtain ⟨e, n, P, he, hx⟩ := hframe
  let v (x : GaussA) := gaussianConstantMap x ≫ (affineIso e A₀).hom
  obtain ⟨m,hm⟩ := common_representative (AffineFrame.transition e he) P v
    (fun x => framed_value e P x (hx x))
  obtain ⟨k,hk⟩ := common_scalar d m
  have aux (x : GaussA) (h : x = 1 ∨ x = gaussZ) :
      gaussianConstantMap x ≫ AffineFrame.project A₀ =
        m ≫ (res).map (taylorCocycleClass A₀
          (etaleZeroCocycle A₀ gaussianAlgebra_etale gaussianUnitStage x)) := by
    refine Eq.trans ?_ (hm x h)
    change _ = (gaussianConstantMap x ≫ (affineIso e A₀).hom) ≫
      (affineIso e A₀).inv ≫ AffineFrame.project A₀
    erw [Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨k, hk 1 ζ₁ ?_, hk gaussZ gaussianZeroZ (aux gaussZ (.inr rfl))⟩
  have hone := aux 1 (.inl rfl)
  erw [etaleZeroCocycle_one A₀ gaussianAlgebra_etale gaussianUnitStage] at hone
  exact hone

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The singleton-cover
chain sends the Gaussian unit and root to the same integral multiple
of their horizontal Taylor classes. -/
theorem gaussian_left_eval_singletonChain :
    ∃ w₁ : d.W,
      ((G).map (gaussianSingletonChain d).hom).hom
        (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))) =
        algebraMap d.W T₃ w₁ • taylorDegZeroClass d ζ₁ ∧
      ((G).map (gaussianSingletonChain d).hom).hom
        (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ)))) =
        algebraMap d.W T₃ w₁ • taylorDegZeroClass d gaussianZeroZ := by
  obtain ⟨e,n,P,he,hP⟩ := gaussianSections_constant_frame_apply Gaussian.algebra.property
  obtain ⟨k,hone,hz⟩ := gaussian_affine_classes_of_natural_frame d
    ⟨e,n,P,fun f => he f (PairedSite.targetRestriction_isIso _),hP⟩
  exact gaussian_left_eval_of_formulas d k hone hz

end AffineStep
end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
