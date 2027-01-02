module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Indexed
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Marking

/-!
# Reading the scalar comparison in the derived category
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "ι" T:max => ObjectProperty.ι (flatCochains T)
local notation "V" T:max => oneToDerived (CommRingCat.of T)
local notation "U" T:max => TotalLoc.underlying T
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "Q" T:max => toSingleton T
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)
local notation "m" => AlgebraScalar.modules φ
local notation "FR" => flatReplacement R
local notation "FS" => (FR) ⋙ flat φ

local notation "st" T:max => CAlgEndpoint.singletonIso T (And.right (TotalLoc.endpoint T))
local notation "Qd" T:max => (DerivedCategory.Q : Ch T ⥤ DerivedCategory (ModuleCat T : Type 1))
local notation "P" => diagram (Q R)
local notation "Hφ" => mapHomotopyCategory (m)
local notation "FS₀" => (FS) ⋙ ι S

/-! ## The image of the coherent tensor map in the derived category -/

section Scalar

theorem see_mk {T : Type} [CommRing T] {C : Type 1} [Category.{0} C]
    (F : C ⥤ Ch T) (x : C) :
    Arrow.mk ((seeChains T F).hom.app x) = Arrow.mk ((st T).hom.app (F.obj x)) := by
  erw [seeChains_hom, readChange, eqToIso.hom, eqToHom_app,
    eqToHom_map, Arrow.arrow_mk_eqToHom_comp]
  rfl

theorem read_edge_iso {X : SSet.{1}} [X.Quasicategory] {C : Type 1} [Category.{0} C]
    {f g : nerve C ⟶ X} (e : Edge pt(f) pt(g)) (he : e.IsEquivalence) :
    readIso (edgeIsoOf e he) =
      @asIso _ _ _ _ (diagramMap e) (isIso_diagramMap _ he) := by
  apply Iso.ext
  exact NatTrans.ext (funext fun x => (read_edge e x).trans (diagramMap_app _ _).symm)

theorem resolved_read (K : Ch R) :
    (V S).map (readPoint (resolved φ).hom K) ≫ (seeChains S (FS₀)).hom.app K =
      (resolvedIso φ).hom.app K := by
  have := TotalLoc.quasicategory_singleton S
  let i := edgeIsoOf _ (liftSource_equiv φ)
  let j := edgeIsoOf _ (liftTarget_equiv φ)
  change (V S).map (readPoint (i.hom ≫ j.inv) K) ≫ _ = _
  erw [read_mul, seeChains_hom, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  unfold resolvedIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  erw [← read_edge_iso, ← read_edge_iso, Category.assoc (readPoint i.hom K)]
  rfl

end Scalar

/-! ## The canonical comparison to underived scalar extension -/

section Derived

local notation "L" => derived φ
local notation "ε" K:max => NatTrans.app (flatAugmentation R) K

theorem scalar_read (K : Ch R) :
    (V S).map (readPoint (onComplexes φ) K) ≫ (seeChains S (E)).hom.app K =
      (resolvedIso φ).hom.app K ≫ (Qd S).map ((E).map (ε K)) := by
  have := TotalLoc.quasicategory_singleton S
  have h := NatTrans.congr_app
    (see_natural S (Functor.whiskerRight (flatAugmentation R) (E))) K
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app] at h
  unfold onComplexes
  erw [read_mul, CategoryTheory.Functor.map_comp, Category.assoc ((V S).map _), h,
    ← Category.assoc ((V S).map _),
    resolved_read]
  rfl

theorem tensor_read (K : Ch R) :
    (moduleIso φ).hom.app ((P).obj K) ≫ (V S).map (readPoint (onComplexes φ) K) ≫
        (seeChains S (E)).hom.app K =
      (L).functor.map ((st R).hom.app K) ≫ (L).comparison.app K := by
  erw [scalar_read, moduleIso_on_complex]
  unfold complexIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  have h := (L).comparison.naturality (ε K)
  dsimp only [Functor.comp_map] at h
  have k : (replaceIso R).hom.app K = (Qd R).map (ε K) := rfl
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    flatTensor_hom, ← h, ← k, ← Category.assoc ((L).functor.map ((replaceIso R).inv.app K)),
    ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end Derived

/-! ## Components in the singleton categories -/

section Components

local notation "L" => derived φ

local notation "cc" T:max => (SimplexCategory ⥤ (CommAlgCat T : Type 1))
local notation "B" T:max Z:max => Functor.obj (diagram (t T)) Z
local notation "K" T:max Z:max => Functor.obj (AC T) Z
local notation "H₀" T:max => mapHomotopyCategory (U T)
local notation "Alg" T:max => algebraToDerived (CommRingCat.of T)
local notation "D" => mapHomotopyCategory (extend φ)

@[expose] def pinComponent (T : Type) [CommRing T] (Z : cc T) :
    (H₀ T).obj (B T Z) ⟶ (diagram (Q T)).obj (K T Z) :=
  readPoint (pinned T).hom Z ≫ (readChange (AC T) (Q T)).hom.app Z

theorem pin_mk (T : Type) [CommRing T] (Z : cc T) :
    Arrow.mk (pinComponent T Z) = Arrow.mk (readPoint (pinned T).hom Z) := by
  erw [pinComponent, readChange, eqToIso.hom, eqToHom_app, Arrow.arrow_mk_comp_eqToHom]
  rfl

theorem pin_output (T : Type) [CommRing T] (Z : cc T) :
    (output T).hom.app Z =
      (V T).map (pinComponent T Z) ≫ (st T).hom.app (K T Z) := by
  change (V T).map (readPoint (pinned T).hom Z) ≫ (seeChains T (AC T)).hom.app Z = _
  erw [seeChains_hom, pinComponent, CategoryTheory.Functor.map_comp, Category.assoc ((V T).map _)]
  rfl

@[expose] def complexComponent (X : Ch R) :
    (Hφ).obj ((P).obj X) ⟶ (diagram (Q S)).obj ((E).obj X) :=
  readPoint (onComplexes φ) X ≫ (readChange (E) (Q S)).hom.app X

theorem complex_mk (X : Ch R) :
    Arrow.mk (complexComponent φ X) = Arrow.mk (readPoint (onComplexes φ) X) := by
  erw [complexComponent, readChange, eqToIso.hom, eqToHom_app, Arrow.arrow_mk_comp_eqToHom]
  rfl

theorem complex_tensor (X : Ch R) :
    (moduleIso φ).hom.app ((P).obj X) ≫ (V S).map (complexComponent φ X) ≫
        (st S).hom.app ((E).obj X) =
      (L).functor.map ((st R).hom.app X) ≫ (L).comparison.app X := by
  refine Eq.trans ?_ (tensor_read φ X)
  erw [complexComponent, CategoryTheory.Functor.map_comp (V S),
    Category.assoc ((V S).map _), seeChains_hom S (E)]

theorem underlying_mk (Z : cc R) :
    Arrow.mk ((AlgebraScalar.underlyingIso φ).hom.app (B R Z)) =
      Arrow.mk ((moduleIso φ).hom.app ((H₀ R).obj (B R Z))) := by
  change Arrow.mk ((moduleIso φ).hom.app ((H₀ R).obj (B R Z)) ≫
    (V S).map ((eqToIso (forget_square φ)).hom.app (B R Z))) = _
  erw [eqToIso.hom, eqToHom_app, eqToHom_map, Arrow.arrow_mk_comp_eqToHom]

end Components

/-! ## Derived scalar compatibility from the singleton square -/

section Assembly

local notation "L" => derived φ

local notation "B" T:max Z:max => Functor.obj (diagram (t T)) Z
local notation "K" T:max Z:max => Functor.obj (AC T) Z
local notation "H₀" T:max => mapHomotopyCategory (U T)
local notation "Alg" T:max => algebraToDerived (CommRingCat.of T)
local notation "D" => mapHomotopyCategory (extend φ)

variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "z₀" => B R Z
local notation "w₀" => B S W
local notation "X" => K R Z
local notation "Y" => K S W
local notation "a₀" => NatTrans.app (Iso.hom (AlgebraScalar.underlyingIso φ)) (z₀)
local notation "m₀" => NatTrans.app (Iso.hom (moduleIso φ)) (Functor.obj (H₀ R) (z₀))
local notation "r" => pinComponent R Z
local notation "s₀" => pinComponent S W
local notation "z₁" => complexComponent φ (X)

local notation "cmp₀" g:max => CategoryTheory.Functor.map (Hφ) (r) ≫ (z₁) ≫ CategoryTheory.Functor.map (diagram (Q S)) g
local notation "out" => NatTrans.app (Iso.hom (st S)) (Y)

theorem from_complex (g : (E).obj (X) ⟶ Y) :
    (m₀) ≫ (V S).map (cmp₀ g) ≫ (out) =
      (L).functor.map ((output R).hom.app Z) ≫ (L).comparison.app (X) ≫ (Qd S).map g := by
  have h := (moduleIso φ).hom.naturality (r)
  have k := (st S).hom.naturality g
  dsimp only [Functor.comp_map] at h k
  erw [CategoryTheory.Functor.map_comp (V S), CategoryTheory.Functor.map_comp (V S),
    Category.assoc ((V S).map _), Category.assoc ((V S).map _), k,
    ← Category.assoc (m₀), ← h, Category.assoc ((L).functor.map _),
    ← Category.assoc ((V S).map (z₁)), ← Category.assoc ((moduleIso φ).hom.app _),
    complex_tensor, pin_output, CategoryTheory.Functor.map_comp (L).functor,
    Category.assoc ((L).functor.map _), Category.assoc ((L).functor.map _)]
  rfl

theorem assemble (w : (D).obj (z₀) ⟶ w₀) (g : (E).obj (X) ⟶ Y)
    (h : Arrow.mk ((H₀ S).map w ≫ s₀) = Arrow.mk (cmp₀ g)) :
    (a₀) ≫ (Alg S).map w ≫ (output S).hom.app W =
      (L).functor.map ((output R).hom.app Z) ≫ (L).comparison.app (X) ≫ (Qd S).map g := by
  refine Eq.trans ?_ (from_complex φ Z W g)
  rw [pin_output]
  change (a₀) ≫ (V S).map ((H₀ S).map w) ≫ (V S).map (s₀) ≫ (out) = _
  erw [← Category.assoc ((V S).map ((H₀ S).map w)), ← CategoryTheory.Functor.map_comp (V S)]
  exact Arrow.mk_injective _ _ (comp_mk (underlying_mk φ Z) (comp_mk (map_mk _ h) rfl))

end Assembly

end Masullo.Complete.EInfinity.CoherentNormalization
