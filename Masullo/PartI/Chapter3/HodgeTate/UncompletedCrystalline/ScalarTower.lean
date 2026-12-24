module

public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory HomologicalComplex DerivedCategory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

section Tower

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
local notation "E(" a ")" => ModuleCat.extendScalars a
local notation "U(" a ")" => ModuleCat.restrictScalars a
local notation "A(" a ")" => ModuleCat.extendRestrictScalarsAdj a
local notation "D(" a ")" => totalDerivedExtensionScalars a
local notation "EZ(" a ")" => Functor.mapHomologicalComplex (E(a)) (ComplexShape.up ℤ)
local notation "EN(" a ")" => Functor.mapHomologicalComplex (E(a)) (ComplexShape.up ℕ)
local notation "UN" => Functor.mapHomologicalComplex (U(f)) (ComplexShape.up ℕ)
local notation "eN" => ComplexShape.embeddingUpNat

/-- For a module over the middle ring, the map sending each class to itself
is the extension of the counit, via the scalar tower isomorphism. -/
private theorem module_counit (M : ModuleCat.{0} S)
    (v : (E(g.comp f)).obj ((U(f)).obj M) ⟶ (E(g)).obj M)
    (hv : v = ((A(g.comp f)).homEquiv _ _).symm ((U(f)).map ((A(g)).unit.app M))) :
    (E(g)).map ((A(f)).counit.app M) =
      (ModuleCat.extendScalarsComp f g).inv.app ((U(f)).obj M) ≫ v := by
  rw [← cancel_epi ((ModuleCat.extendScalarsComp f g).hom.app ((U(f)).obj M)),
    Iso.hom_inv_id_app_assoc]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have hc : (A(f)).counit.app M ((A(f)).unit.app _ x) = x :=
    ConcreteCategory.congr_hom ((A(f)).right_triangle_components M) x
  have ht : v ((A(g.comp f)).unit.app _ x) = (A(g)).unit.app M x := by
    rw [hv]
    exact ConcreteCategory.congr_hom (((A(g.comp f)).homEquiv _ _).apply_symm_apply
      ((U(f)).map ((A(g)).unit.app M))) x
  have gen : (ModuleCat.extendScalarsComp f g).hom.app ((U(f)).obj M)
      ((A(g.comp f)).unit.app _ x) = (A(g)).unit.app _ ((A(f)).unit.app _ x) :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f g _ x
  change (E(g)).map ((A(f)).counit.app M)
    ((ModuleCat.extendScalarsComp f g).hom.app _ ((A(g.comp f)).unit.app _ x)) = _
  rw [gen]
  exact (ConcreteCategory.congr_hom ((A(g)).unit.naturality ((A(f)).counit.app M))
    ((A(f)).unit.app _ x)).symm.trans ((congrArg ((A(g)).unit.app M) hc).trans ht.symm)

variable (K : CochainComplex (ModuleCat.{0} S) ℕ)
local notation "P" => extend (Functor.obj (UN) K) (eN)
local notation "L" => K.extend (eN)
local notation "r" => Iso.hom (mapHomologicalComplexExtendIso (U(f)) K (eN))
local notation "c" => NatTrans.app (Adjunction.counit (Adjunction.mapHomologicalComplex (A(f)) (ComplexShape.up ℤ))) (L)
local notation "s" => Iso.inv (mapHomologicalComplexExtendIso (E(g)) K (eN))
local notation "t" => Iso.inv (mapHomologicalComplexExtendIso (E(g.comp f)) (Functor.obj (UN) K) (eN))

/-- Check the square before localization, including the zero terms below degree zero. -/
private theorem complex_counit (v : (EN(g.comp f)).obj ((UN).obj K) ⟶ (EN(g)).obj K)
    (hv : ∀ n, v.f n = ((A(g.comp f)).homEquiv _ _).symm
      ((U(f)).map ((A(g)).unit.app (K.X n)))) :
    (EZ(g)).map ((EZ(f)).map r ≫ c) ≫ s =
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) (.up ℤ)).inv.app (P) ≫
        t ≫ extendMap v (eN) := by
  have aux (i : Option ℕ) :
      (E(g)).map ((E(f)).map (extendMapXIso (U(f)) K i).hom ≫
        (A(f)).counit.app (extend.X K i)) ≫ (extendMapXIso (E(g)) K i).inv =
      (ModuleCat.extendScalarsComp f g).inv.app (extend.X ((UN).obj K) i) ≫
        (extendMapXIso (E(g.comp f)) ((UN).obj K) i).inv ≫ extend.mapX v i := by
    cases i with
    | none => exact ((E(g)).map_isZero ((E(f)).map_isZero
        (extend.isZero_X ((UN).obj K) rfl))).eq_of_src _ _
    | some n =>
      change (E(g)).map ((E(f)).map (𝟙 _) ≫ (A(f)).counit.app (K.X n)) ≫ 𝟙 _ =
        _ ≫ 𝟙 _ ≫ v.f n
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.id_comp]
      exact module_counit f g (K.X n) _ (hv n)
  apply HomologicalComplex.hom_ext
  intro i
  exact aux ((eN).r i)

/-- The adjoint of the restriction identification is obtained by comparing with
ordinary scalar extension and then applying the degreewise counit. -/
private theorem transpose_counit :
    ((D(f)).adjunction.homEquiv _ _).symm
      (Q.map r ≫ (U(f)).mapDerivedCategoryFactors.inv.app (L)) =
    (D(f)).comparison.app (P) ≫ Q.map ((EZ(f)).map r ≫ c) := by
  let F := totalDerivedExtensionScalars.{0,0,0} f
  have he : F.functor.map ((U(f)).mapDerivedCategoryFactors.inv.app (L)) ≫
      F.adjunction.counit.app (Q.obj (L)) =
      F.comparison.app (((U(f)).mapHomologicalComplex (.up ℤ)).obj (L)) ≫ Q.map c :=
    @derivedExtensionScalarsAdjunction_counit_app.{0,0,0} _ _ _ _ _ _ _ F.functor
      F.comparison F.isLeftDerived (L)
  erw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, he,
    ← Category.assoc, ← Functor.comp_map, F.comparison.naturality, Category.assoc,
    Q.map_comp ((EZ(f)).map r) c]
  rfl

/-- For nonnegative complexes the two derived reductions agree with the given
termwise comparison, provided it is the identity on representatives. -/
public theorem derived_tower_counit (v : (EN(g.comp f)).obj ((UN).obj K) ⟶ (EN(g)).obj K)
    (hv : ∀ n, v.f n = ((A(g.comp f)).homEquiv _ _).symm
      ((U(f)).map ((A(g)).unit.app (K.X n)))) :
    ((D(g.comp f)).comparison.app (P) ≫ Q.map t) ≫ Q.map (extendMap v (eN)) =
      (totalDerivedExtensionScalarsComp f g).inv.app (Q.obj (P)) ≫
        (D(g)).functor.map (((D(f)).adjunction.homEquiv _ _).symm
          (Q.map r ≫ (U(f)).mapDerivedCategoryFactors.inv.app (L))) ≫
        (D(g)).comparison.app (L) ≫ Q.map s := by
  let u := (EZ(f)).map r ≫ c
  have hq : (extensionOfScalarsComplexGeneral.{0,0,0} g).map u ≫ Q.map s =
      (extensionOfScalarsComplexComp.{0,0} f g).inv.app (P) ≫ Q.map t ≫
        Q.map (extendMap v (eN)) := by
    change Q.map ((EZ(g)).map u) ≫ _ =
      Q.map ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) (.up ℤ)).inv.app
        (P)) ≫ _
    erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, complex_counit f g K v hv]
  have hn := (totalDerivedExtensionScalars.{0,0,0} g).comparison.naturality u
  change (D(g)).functor.map (Q.map u) ≫ _ =
    _ ≫ (extensionOfScalarsComplexGeneral.{0,0,0} g).map u at hn
  erw [transpose_counit, Functor.map_comp, ← cancel_epi
    ((totalDerivedExtensionScalarsComp f g).hom.app (Q.obj (P))), Iso.hom_inv_id_app_assoc,
    Category.assoc, Category.assoc, ← Category.assoc _ _ (Q.map s), hn,
    Category.assoc, hq, ← Category.assoc _ _ (Q.map t ≫ _),
    ← totalDerivedExtensionScalarsComp_comparison f g (P), Category.assoc, Category.assoc]
  rfl

end Tower
end Masullo.Complete.UncompletedCrystalline
