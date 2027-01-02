module

public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.ProEtale
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Derived décalage on unbounded complexes

The pair model computes décalage without replacing the input. A cocycle
maps to the pair (x,0). It becomes a boundary precisely when fx was a
boundary. This also proves invariance of the pair model under quasi-isomorphisms.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] (f : A)

section Classes

variable (K : (CochainComplex (ModuleCat.{u} A) ℤ)) (i : ℤ)

private def pairCycle : K.cycles i →ₗ[A] (etaObj f K).X i where
  toFun z := ⟨(K.iCycles i z, 0), (K.moduleCat_d_iCycles_apply i _ z).trans
    (smul_zero _).symm, map_zero _⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (add_zero _).symm)
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (smul_zero _).symm)

private theorem pairClosed (z : K.cycles i) :
    (etaObj f K).d i (i+1) (pairCycle f K i z) = 0 := by
  rw [etaObj_d]
  rfl

private def pairClass : K.cycles i →ₗ[A] (etaObj f K).homology i :=
  (etaObj f K).moduleCatHomologyClass (next ℤ i) (pairCycle f K i) (pairClosed f K i)

private theorem pairClass_zero (z : K.cycles i) :
    pairClass f K i z = 0 ↔ f • K.homologyπ i z = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  rw [pairClass, HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
    (show (ComplexShape.up ℤ).prev (n+1) = n by simp),
    ← map_smul,
    K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq (show (ComplexShape.up ℤ).prev (n+1) = n by simp), map_smul,
    etaObj_d]
  constructor
  · rintro ⟨(w : etaTerm f K n), e⟩
    have h : w.val.2 = K.iCycles (n+1) z :=
      congrArg (fun a : etaTerm f K (n+1) => a.val.1) e
    exact ⟨w.val.1, w.property.1.trans (congrArg (f • ·) h)⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨(w, K.iCycles (n+1) z), hw, K.moduleCat_d_iCycles_apply _ _ _⟩, rfl⟩

private def pairπ : K.homology i ⟶ (etaObj f K).homology i :=
  ModuleCat.ofHom (LinearMap.liftOfSurjective (f := (K.homologyπ i).hom)
    (K.moduleCat_homologyπ_surjective i) ⟨pairClass f K i, fun z hz =>
      (pairClass_zero f K i z).mpr (by rw [show K.homologyπ i z = 0 from hz, smul_zero])⟩)

private theorem pairπ_apply (z : K.cycles i) :
    pairπ f K i (K.homologyπ i z) = pairClass f K i z :=
  LinearMap.equivOfSurjective_apply (f := (K.homologyπ i).hom) (g := pairClass f K i)
    (K.moduleCat_homologyπ_surjective i) (fun w hw =>
      (pairClass_zero f K i w).mpr (by rw [show K.homologyπ i w = 0 from hw, smul_zero]))

private theorem pairπ_surjective : Function.Surjective (pairπ f K i) := by
  have hs : Function.Surjective (pairClass f K i) := by
    apply HomologicalComplex.moduleCatHomologyClass_surjective
    intro w hw
    rw [etaObj_d] at hw
    change etaTerm f K i at w
    have hz : w.val.2 = 0 := congrArg (fun a : etaTerm f K (i+1) => a.val.1) hw
    have hd : K.d i (i+1) w.val.1 = 0 := by rw [w.property.1, hz, smul_zero]
    exact ⟨K.moduleCatCyclesMk w.val.1 (i+1) (next ℤ i) hd,
      Subtype.ext (Prod.ext (K.iCycles_moduleCatCyclesMk _ _ _ _ _) hz.symm)⟩
  intro x
  obtain ⟨z,rfl⟩ := hs x
  exact ⟨_, pairπ_apply f K i z⟩

private theorem pairπ_zero (x : K.homology i) :
    pairπ f K i x = 0 ↔ f • x = 0 := by
  obtain ⟨z,rfl⟩ := K.moduleCat_homologyπ_surjective i x
  rw [pairπ_apply, pairClass_zero]

private theorem pairπ_natural {L : (CochainComplex (ModuleCat.{u} A) ℤ)} (g : K ⟶ L) :
    HomologicalComplex.homologyMap g i ≫ pairπ f L i =
      pairπ f K i ≫ HomologicalComplex.homologyMap ((etaComplex f).map g) i := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z,rfl⟩ := K.moduleCat_homologyπ_surjective i x
  change pairπ f L i (HomologicalComplex.homologyMap g i (K.homologyπ i z)) =
    HomologicalComplex.homologyMap ((etaComplex f).map g) i (pairπ f K i (K.homologyπ i z))
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ, pairπ_apply, pairπ_apply]
  symm
  apply HomologicalComplex.homologyMap_moduleCatHomologyClass (g :=
    (HomologicalComplex.cyclesMap g i).hom)
  intro z
  exact Subtype.ext (Prod.ext (K.moduleCat_iCycles_cyclesMap_apply i g z).symm (map_zero _))

end Classes

private theorem eta_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).IsInvertedBy (etaComplex f ⋙ Q) := by
  intro K L g hg
  apply (isIso_Q_map_iff_quasiIso _ _).mpr
  change QuasiIso g at hg
  rw [quasiIso_iff]
  intro i
  have hi := (ConcreteCategory.isIso_iff_bijective (HomologicalComplex.homologyMap g i)).mp
    inferInstance
  have h := fun x => ConcreteCategory.congr_hom (pairπ_natural f K i g) x
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (HomologicalComplex.homologyMap ((etaComplex f).map g) i).hom).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := pairπ_surjective f K i y
    apply (pairπ_zero f K i x).mpr
    apply hi.1
    rw [map_smul, map_zero]
    exact (pairπ_zero f L i _).mp ((h x).trans hy)
  · intro y
    obtain ⟨x,rfl⟩ := pairπ_surjective f L i y
    obtain ⟨w,rfl⟩ := hi.2 x
    exact ⟨_, (h w).symm⟩

/-- Paper: BhattBMS Proposition 5.4, p. 23. The unbounded derived décalage,
using the two entries of a cycle modulo f to record the divided differential. -/
public def moduleLEta : (DerivedCategory (ModuleCat.{u} A)) ⥤ (DerivedCategory (ModuleCat.{u} A)) :=
  Localization.lift _ (eta_inverts f) Q

/-- Evaluation of derived décalage on strict complexes, functorially. -/
public def moduleLEtaFactors : Q ⋙ moduleLEta f ≅ etaComplex f ⋙ Q :=
  Localization.fac _ (eta_inverts f) Q

/-- Compatibility with the functorial resolution used in the period sheaf comparison. -/
public def moduleLEtaResolve : leta f ⋙ Q ≅ Q ⋙ moduleLEta f :=
  let e : leta f ⋙ Q ⟶ etaComplex f ⋙ Q := Functor.whiskerRight freeCounit (etaComplex f ⋙ Q)
  have : ∀ K, IsIso (e.app K) := fun K => eta_inverts f _ (freeCounit_quasiIso K)
  have : IsIso e := NatIso.isIso_of_isIso_app e
  asIso e ≪≫ (moduleLEtaFactors f).symm

section Descent

private def pairTransformation (i : ℤ) :
    HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) i ⟶
      etaComplex f ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) i where
  app K := pairπ f K i
  naturality _ _ g := pairπ_natural f _ i g

private def etaHFactors (i : ℤ) :
    Q ⋙ moduleLEta f ⋙ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i) ≅
      etaComplex f ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) i :=
  Functor.isoWhiskerRight (moduleLEtaFactors f) ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)) ≪≫
    Functor.isoWhiskerLeft (etaComplex f) (homologyFunctorFactors _ i)

/-- Paper: BhattBMS Proposition 5.4, p. 23. The natural map on cohomology
under the trivialization by powers of the chosen generator. -/
public def moduleLEtaπ (i : ℤ) :
    DerivedCategory.homologyFunctor (ModuleCat.{u} A) i ⟶
      moduleLEta f ⋙ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ))
    (Q ⋙ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i))
    (Q ⋙ moduleLEta f ⋙ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i))
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)) _
    ((homologyFunctorFactors _ i).hom ≫ pairTransformation f i ≫ (etaHFactors f i).inv)

private theorem transportπ {U V X Y : (ModuleCat.{u} A)} (a : X ≅ U) (b : V ≅ Y) (g : U ⟶ V)
    (hs : Function.Surjective g) (hk : ∀ x, g x = 0 ↔ f • x = 0) :
    Function.Surjective (a.hom ≫ g ≫ b.hom) ∧ ∀ x, (a.hom ≫ g ≫ b.hom) x = 0 ↔ f • x = 0 := by
  have ha := (ConcreteCategory.isIso_iff_bijective a.hom).mp inferInstance
  have hb := (ConcreteCategory.isIso_iff_bijective b.hom).mp inferInstance
  refine ⟨hb.2.comp (hs.comp ha.2), fun x => ?_⟩
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ← map_zero b.hom.hom,
    hb.1.eq_iff, hk, ← map_smul, ← map_zero a.hom.hom, ha.1.eq_iff]

/-- Paper: BhattBMS Proposition 5.4, p. 23. The projection to the cohomology
of décalage is surjective and its kernel is precisely the f-torsion. -/
public theorem moduleLEtaπ_spec (i : ℤ) (X : (DerivedCategory (ModuleCat.{u} A))) :
    Function.Surjective ((moduleLEtaπ f i).app X) ∧
    ∀ x, (moduleLEtaπ f i).app X x = 0 ↔ f • x = 0 := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  have ht : Function.Surjective ((moduleLEtaπ f i).app (Q.obj K)) ∧
      ∀ x, (moduleLEtaπ f i).app (Q.obj K) x = 0 ↔ f • x = 0 := by
    rw [moduleLEtaπ, Localization.liftNatTrans_app]
    simp only [NatTrans.comp_app]
    exact transportπ f ((homologyFunctorFactors _ i).app K) ((etaHFactors f i).symm.app K)
      (pairπ f K i) (pairπ_surjective f K i) (pairπ_zero f K i)
  have eq := (moduleLEtaπ f i).naturality e.hom
  have e' := (Iso.inv_comp_eq (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)).mapIso e)).mpr eq.symm
  rw [← e']
  exact transportπ f (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)).mapIso e).symm
    ((moduleLEta f ⋙ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)).mapIso e)
    _ ht.1 ht.2

end Descent

/-- The formula defining `moduleLEtaResolve` on a strict complex. -/
public theorem moduleLEtaResolve_hom_app (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (moduleLEtaResolve f).hom.app K =
      Q.map ((etaComplex f).map (freeCounit.app K)) ≫ (moduleLEtaFactors f).inv.app K := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega
