module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralNaturality_Forms
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralFormsPullback_Charts
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralFormsPullback_Imports

/-! # Pullback on the Hodge–Tate second page

Complete, Proposition I.3.1.4.2, p. 81. The coefficient sheaf on each scheme is
the inverse image from the base. The resulting morphism of ringed spaces has
invertible stalk maps even when the map of schemes is not flat. Thus direct
image preserves injectives, and we can lift the map on forms under the
augmentations of the two fixed resolutions.

We compare these resolutions to the right Kan extension from affine charts.
On each scheme the comparison uses all affine opens. For a morphism we use
all pairs of affine opens with one contained in the preimage of the other.
Equality on the generators of forms gives a commuting square on augmentations,
and the derived limit over the pairs recovers the square on global sections.
This gives functoriality in cohomology without requiring the chosen lifts to
compose strictly.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADIV.Interpolation
open RingedSpaceModuleAdjunction
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : SmSch => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "upN" => ComplexShape.embeddingUpNat
local notation "L[" p "," n "," j "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ))
local notation "baseZ[" O "]" => Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
local notation "strZ[" X "]" => specZIsTerminal.from X
local notation "strO[" X "," O "]" => pullback.snd strZ[X] baseZ[O]
local notation "res[" s "," j "]" => Exists.choose (formResolution s (hodgeTateFormsInDegreeZero s j))
local notation "aug[" s "," j "]" =>
  Exists.choose (And.right (Exists.choose_spec (formResolution s (hodgeTateFormsInDegreeZero s j))))

namespace FormsPullback

section Coefficients

local notation "Adj[" f "]" => TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f
variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

private abbrev baseMap {U V : Scheme.{0}} (g : U ⟶ V) := g.base
private abbrev ringsMap {U V : Scheme.{0}} (g : U ⟶ V) := g.c
private abbrev asRinged (U : Scheme.{0}) := U.toRingedSpace

local notation "S" => Spec (CommRingCat.of O)
local notation "A[" g "]" => Functor.obj (TopCat.Sheaf.pullback CommRingCat (baseMap g)) (SheafedSpace.sheaf (asRinged S))
local notation "η[" g "]" => NatTrans.app (Adjunction.unit Adj[baseMap g]) (SheafedSpace.sheaf (asRinged S))
local notation "φ[" g "]" => Equiv.symm (Adjunction.homEquiv Adj[baseMap g] (SheafedSpace.sheaf (asRinged S)) _)
  (ObjectProperty.homMk (ringsMap g))

private def coeffMap (h : f ≫ s = t) :
    A[s] ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj A[t] := by
  subst t
  exact ((Adj[s.base]).homEquiv _ _).symm η[f ≫ s]

private lemma coeff_unit :
    (Adj[s.base]).homEquiv _ _ (coeffMap f s (f ≫ s) rfl) = η[f ≫ s] :=
  Equiv.apply_symm_apply ((Adj[s.base]).homEquiv _ _) _

private lemma coeff_structure (h : f ≫ s = t) :
    (φ[s] : A[s] ⟶ X.sheaf) ≫
        (ObjectProperty.homMk f.c : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj Y.sheaf) =
      coeffMap f s t h ≫ (TopCat.Sheaf.pushforward CommRingCat f.base).map (φ[t] : A[t] ⟶ Y.sheaf) := by
  subst t
  apply ((Adj[s.base]).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right]
  rw [coeff_unit]
  exact (Equiv.apply_symm_apply ((Adj[(f ≫ s).base]).homEquiv (SheafedSpace.sheaf (asRinged S)) Y.sheaf)
    (ObjectProperty.homMk (f ≫ s).c)).symm

local notation "Space[" g "]" => RingedSpace.inverseImage (asRinged S) (baseMap g)

private def coeffHom (h : f ≫ s = t) : Space[t] ⟶ Space[s] :=
  InducedCategory.homMk ⟨f.base, (coeffMap f s t h).hom⟩

/-- Both projections to the base induce isomorphisms on stalks. Their
factorization through the coefficient map identifies its stalk map as well. -/
private lemma coeff_stalk (h : f ≫ s = t) (y : (Space[t]).carrier) :
    IsIso ((coeffHom f s t h).hom.stalkMap y) := by
  subst t
  let π := RingedSpace.inverseImageProjection (asRinged S) s.base
  let π' := RingedSpace.inverseImageProjection (asRinged S) (f ≫ s).base
  let m := coeffHom f s (f ≫ s) rfl
  have he : m ≫ π = π' := by
    have hu := coeff_unit f s
    rw [Adjunction.homEquiv_unit] at hu
    have hc := congrArg (fun q => q.hom) hu
    exact congrArg (fun c => (InducedCategory.homMk
      ⟨(f ≫ s).base, c⟩ : Space[f ≫ s] ⟶ asRinged S)) hc
  have hi : IsIso ((m.hom ≫ π.hom).stalkMap y) := by
    change IsIso ((m ≫ π).hom.stalkMap y)
    rw [he]
    exact RingedSpace.isIso_stalkMap_inverseImageProjection _ _ _
  rw [PresheafedSpace.stalkMap.comp] at hi
  have : IsIso (π.hom.stalkMap (m.hom.base y) ≫ m.hom.stalkMap y) := hi
  have : IsIso (π.hom.stalkMap (m.hom.base y)) :=
    RingedSpace.isIso_stalkMap_inverseImageProjection (asRinged S) s.base (m.hom.base y)
  exact IsIso.of_isIso_comp_left (π.hom.stalkMap (m.hom.base y)) (m.hom.stalkMap y)

private def push (h : f ≫ s = t) :
    _root_.SheafOfModules.{0} (formBaseRing t) ⥤ _root_.SheafOfModules.{0} (formBaseRing s) :=
  modulePushforward (coeffHom f s t h)

private instance push_additive (h : f ≫ s = t) : (push f s t h).Additive := ⟨by intros; rfl⟩

private instance push_injective (h : f ≫ s = t) : (push f s t h).PreservesInjectiveObjects := by
  let m := coeffHom f s t h
  have hm : (modulePullback m).PreservesMonomorphisms :=
    preservesMonomorphisms_modulePullback_of_isIso_stalkRingMap m fun y =>
      Stacks.RingedSpace.isIso_stalkRingMap_of_isIso_stalkMap m y (coeff_stalk f s t h y)
  exact @Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    _ _ _ _ _ _ (modulePullbackPushforwardAdjunction m) hm

private lemma coeff_top (h : f ≫ s = t) (r : O) :
    ((coeffMap f s t h).hom.app (op ⊤)) (HodgeTateSpectral.globalAction s r) =
      HodgeTateSpectral.globalAction t r := by
  subst t
  have hu := coeff_unit f s
  rw [Adjunction.homEquiv_unit] at hu
  have q := congrArg (fun u => u.hom.app (op ⊤)) hu
  have e := ConcreteCategory.congr_hom q ((Scheme.ΓSpecIso (CommRingCat.of O)).inv r)
  have action {W : Scheme.{0}} (g : W ⟶ S) :
      HodgeTateSpectral.globalAction g r =
        ((η[g]).hom.app (op ⊤)) ((Scheme.ΓSpecIso (CommRingCat.of O)).inv r) := by
    let a := ((η[g]).hom.app (op ⊤)) ((Scheme.ΓSpecIso (CommRingCat.of O)).inv r)
    exact ConcreteCategory.congr_hom ((A[g]).obj.map_id (op ⊤)) a
  exact (congrArg ((coeffMap f s (f ≫ s) rfl).hom.app (op ⊤)) (action s)).trans
    (e.trans (action (f ≫ s)).symm)

private def glob (s : X ⟶ Spec (CommRingCat.of O)) :=
  _root_.SheafOfModules.evaluation.{0} (formBaseRing s) (op ⊤) ⋙
    ModuleCat.restrictScalars (HodgeTateSpectral.globalAction s)

private instance glob_additive : (glob s).Additive := ⟨by intros; rfl⟩

private def mkLinear {R : Type} [Ring R] {M N : ModuleCat.{0} R} (l : M →ₗ[R] N) : M ⟶ N :=
  ModuleCat.ofHom l

private lemma smul_eq {R M : Type} [SMul R M] {a b : R} (e : a = b) (x : M) : a • x = b • x :=
  congrArg (· • x) e

private def pushSections (h : f ≫ s = t) : push f s t h ⋙ glob s ⟶ glob t where
  app M := mkLinear
    { toFun := fun x => x
      map_add' := by intros; rfl
      map_smul' := fun r x =>
        smul_eq (R := (formBaseRing t).obj.obj (op ⊤)) (M := M.val.obj (op ⊤))
          (coeff_top f s t h r) x }
  naturality := by intros; rfl

private def forms (s : X ⟶ S) (j : ℕ) : _root_.SheafOfModules.{0} (formBaseRing s) :=
  (_root_.Masullo.ADIV.relativeDeRhamComplex s).X j

private def formsMap (h : f ≫ s = t) (j : ℕ) : forms s j ⟶ (push f s t h).obj (forms t j) := by
  let w := h.trans (Category.comp_id t).symm
  let u := ((f.deRhamFormsPushforwardHom s t (𝟙 _) w).app (j : ℤ)).val
  refine ⟨⟨fun U => mkLinear
    { toFun := fun x => u.app U x
      map_add' := fun x y => map_add (u.app U).hom x y
      map_smul' := ?_ }, ?_⟩⟩
  · intro r x
    let b : (A[s]).obj.obj U := r
    have q := congrArg (fun a => a.hom.app U) (coeff_structure f s t h)
    refine (f.deRhamFormsPushforwardHom_smul s t (𝟙 _) w j U
      ((φ[s] : A[s] ⟶ X.sheaf).hom.app U b) x).trans ?_
    exact smul_eq (R := Y.sheaf.obj.obj (op (f ⁻¹ᵁ U.unop)))
      (M := ((Scheme.Hom.deRhamAlgebras t).exterior.piece j).val.obj (op (f ⁻¹ᵁ U.unop)))
      (ConcreteCategory.congr_hom q b) (u.app U x)
  · intro U V i
    exact ModuleCat.hom_ext (LinearMap.ext fun x => ConcreteCategory.congr_hom (u.naturality i) x)

end Coefficients

section Lifts

open HomologicalComplex

/-- Extend the degree-zero map over the source augmentation. The target
is a complex of injectives even if direct image does not preserve its augmentation
as a quasi-isomorphism. -/
private lemma descend {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (P : D ⥤ C) [P.Additive] [P.PreservesInjectiveObjects] {A : C} {B : D}
    {K : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (a : (CochainComplex.single₀ _).obj A ⟶ K) [QuasiIso a]
    (b : (CochainComplex.single₀ _).obj B ⟶ J) (hJ : ∀ i, Injective (J.X i)) (u : A ⟶ P.obj B) :
    ∃ v : K ⟶ (P.mapHomologicalComplex _).obj J, a.f 0 ≫ v.f 0 = u ≫ P.map (b.f 0) := by
  let L := (P.mapHomologicalComplex (.up ℕ)).obj J
  have : ∀ i, Injective (L.X i) := fun i => P.injective_obj_of_injective (hJ i)
  have h : (u ≫ P.map (b.f 0)) ≫ L.d 0 1 = 0 := by
    change (u ≫ P.map (b.f 0)) ≫ P.map (J.d 0 1) = 0
    rw [Category.assoc, ← P.map_comp, b.comm, single_obj_d, zero_comp, P.map_zero, comp_zero]
  obtain ⟨v, hv⟩ := CochainComplex.exists_desc_of_quasiIso a
    ((CochainComplex.fromSingle₀Equiv L A).symm ⟨_, h⟩)
  exact ⟨v, (congrArg (fun k => k.f 0) hv).trans
    (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ h)⟩

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

local notation "toRes[" h "," j "]" =>
  Functor.obj (Functor.mapHomologicalComplex (push f s t h) (ComplexShape.up ℕ)) res[t,j]

private lemma lift_exists (h : f ≫ s = t) (j : ℕ) :
    ∃ v : res[s,j] ⟶ toRes[h,j],
      aug[s,j].f 0 ≫ v.f 0 = formsMap f s t h j ≫ (push f s t h).map (aug[t,j].f 0) := by
  have ha := (formResolution s (hodgeTateFormsInDegreeZero s j)).choose_spec.2.choose_spec
  exact @descend _ _ _ _ _ _ (push f s t h) _ _ (forms s j) (forms t j) _ _ aug[s,j] ha aug[t,j]
    (formResolution t (hodgeTateFormsInDegreeZero t j)).choose_spec.1 (formsMap f s t h j)

private def onSections (h : f ≫ s = t) (j : ℕ) (b : res[s,j] ⟶ toRes[h,j]) :
    hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j :=
  ((glob s).mapHomologicalComplex _).map (extendMap b upN ≫
    (mapHomologicalComplexExtendIso (push f s t h) res[t,j] upN).hom) ≫
      ((pushSections f s t h).mapHomologicalComplex _).app (res[t,j].extend upN)

private lemma onSections_apply (h : f ≫ s = t) (j : ℕ) (b : res[s,j] ⟶ toRes[h,j])
    (k : ℕ) (x : (res[s,j].X k).val.obj (op ⊤)) :
    let a := res[s,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
    let a' := res[t,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
    a'.hom.val.app (op ⊤) ((onSections f s t h j b).f (k : ℤ) (a.inv.val.app (op ⊤) x)) =
      ((b.f k).val.app (op ⊤)) x := by
  intro a a'
  let v := extendMap b upN ≫ (mapHomologicalComplexExtendIso (push f s t h) res[t,j] upN).hom
  have he : a.inv ≫ v.f (k : ℤ) ≫ (push f s t h).map a'.hom = b.f k := by
    dsimp only [v, a, a']
    rw [extendMap_mapHomologicalComplexExtendIso_f (push f s t h) res[t,j] b upN
      (i := k) (i' := (k : ℤ)) rfl,
      Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (push f s t h).map_id]
    erw [Category.comp_id, Iso.inv_hom_id_assoc]
  exact congrArg (fun u => u.val.app (op ⊤) x) he

private lemma lift_spec (h : f ≫ s = t) (j : ℕ) :
    IsFormsResolutionPullback f s t (h.trans (Category.comp_id t).symm) j
      (onSections f s t h j (lift_exists f s t h j).choose) := by
  let b := (lift_exists f s t h j).choose
  let F := _root_.SheafOfModules.forget.{0} (formBaseRing s) ⋙
    PresheafOfModules.toPresheaf (formBaseRing s).obj
  refine ⟨(F.mapHomologicalComplex _).map b, ?_, ?_⟩
  · intro U x
    exact congrArg (fun u => u.val.app U x) (lift_exists f s t h j).choose_spec
  · intro k x a a'
    have he := onSections_apply f s t h j b k x
    have hid := ConcreteCategory.congr_hom
      ((res[t,j].X k).val.map_id (op ⊤)) (((b.f k).val.app (op ⊤)) x)
    exact (hid.symm.trans (congrArg ((res[t,j].X k).val.map (𝟙 (op ⊤))) he.symm))

end Lifts

open HomologicalComplex DerivedCategory HodgeTateSpectral SpectralConstruction
open Masullo.ADII.Affine Masullo.Complete.Globalisation Descent.SmallCharts
open scoped AlgebraicGeometry

attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Mod" R:arg => (ModuleCat R : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" R:arg => CochainComplex (Mod R) ℤ
local notation "Ix" X:arg => (Subtype (· ∈ Scheme.affineOpens X))ᵒᵈ

/- The objectwise affine comparison in `Spectral_Models` is private.
We retain the formula on generators here to prove compatibility with every
map between two charts over a morphism of schemes. -/
section FormsDescent

variable (R : Type) [CommRing R] (Y : Scheme.{0})

local notation "bR" => Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
local notation "fZ" => specZIsTerminal.from Y
local notation "Ybase" => pullback fZ bR
local notation "gR" => pullback.snd fZ bR
local notation "qR" => pullback.fst fZ bR

/-- Preimages of affine opens of the original scheme under base change. -/
private def pulledBackOpens : (↥Y.affineOpens)ᵒᵈ ⥤ (Ybase).Opensᵒᵖ where
  obj U := op (qR ⁻¹ᵁ (OrderDual.ofDual U).val)
  map f := ((TopologicalSpace.Opens.map (qR).base).map
    (homOfLE (show _ ≤ _ from leOfHom f))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem pulledBack_affine (U : (↥Y.affineOpens)ᵒᵈ) :
    IsAffineOpen ((pulledBackOpens R Y).obj U).unop := by
  exact IsAffineOpen.inf_preimage_of_isPullback (IsPullback.of_hasPullback fZ bR)
    (isAffineOpen_top _) (OrderDual.ofDual U).property (fun _ _ => trivial) (isAffineOpen_top _)
    (fun _ _ => trivial) (by simp [pulledBackOpens])

private theorem pulledBack_neighborhood (x : (Ybase).carrier) (U : Y.Opens) (hx : qR x ∈ U) :
    ∃ V : Y.affineOpens, qR x ∈ V.val ∧ V.val ≤ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (a := qR x) hx U.isOpen
  exact ⟨⟨V, hV⟩, hy, hVU⟩

private theorem pulledBack_filtered (x : (Ybase).carrier) :
    IsFiltered {i : (↥Y.affineOpens)ᵒᵈ // x ∈ ((pulledBackOpens R Y).obj i).unop} where
  nonempty := by
    obtain ⟨V, hV, _⟩ := pulledBack_neighborhood R Y x ⊤ trivial
    exact ⟨⟨OrderDual.toDual V, hV⟩⟩
  cocone_objs A B := by
    obtain ⟨V, hV, hle⟩ := pulledBack_neighborhood R Y x
      ((OrderDual.ofDual A.val).val ⊓ (OrderDual.ofDual B.val).val) ⟨A.property, B.property⟩
    exact ⟨⟨OrderDual.toDual V, hV⟩, homOfLE (hle.trans inf_le_left),
      homOfLE (hle.trans inf_le_right), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

open Stacks.Cohomology.ModuleComparison in
private theorem local_forms_acyclic {T : Type} [CommRing T] {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of T)) (U : X.Opens) (hU : IsAffineOpen U) (j : ℕ) :
    letI : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
      IsGrothendieckAbelian.enoughInjectives
    let F := _root_.SheafOfModules.evaluation.{0} (formBaseRing g) (op U)
    letI : F.Additive := ⟨by intros; rfl⟩
    F.rightAcyclic ((Masullo.ADIV.relativeDeRhamComplex g).X j) := by
  let : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  intro F
  let : F.Additive := ⟨by intros; rfl⟩
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap g)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived F _).mpr
  intro n hn
  let M := g.relativeDifferentialForms (j : ℤ)
  have : M.IsQuasicoherent := g.isQuasicoherent_relativeDifferentialForms j
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup (formBaseRing g) U n _).mpr
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen X M U hU n hn).of_iso
    (hgroupRestrictScalarsIso ψ U n M)

/-- The diagram of untwisted forms on the preimages of affine opens. -/
private def affineOpenForms (j : ℕ) : (↥Y.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} R :=
  (coverEvaluation (pulledBackOpens R Y) (formBaseRing gR) (globalAction gR)).obj
    ((Masullo.ADIV.relativeDeRhamComplex gR).X j)

end FormsDescent

section FormsOnOpens
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open scoped ChangeOfRings

section Pushout
variable {k C R : Type} [CommRing k] [CommRing C] [CommRing R]
    [Algebra k C] [Algebra k R] {S T : CommRingCat.{0}}

private theorem left_change (e : CommRingCat.of C ≅ S)
    (M : Type) [AddCommGroup M] [Module k M] :
    letI := e.hom.hom.toAlgebra
    letI := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
    ∃ E : (C ⊗[k] M) ≃ₗ[C] (S ⊗[k] M), ∀ x, E (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x := by
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : C ≃ₐ[k] S := AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv (fun _ => rfl)
  let b := TensorProduct.congr a.toLinearEquiv (LinearEquiv.refl k M)
  have hb (c : C) (x : C ⊗[k] M) : b (c • x) = c • b x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul t x =>
      dsimp only [b]
      rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
      exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_mul a c t)
  refine ⟨{ b.toAddEquiv with map_smul' := hb }, fun x => ?_⟩
  change b (1 ⊗ₜ[k] x) = _
  dsimp only [b]
  rw [TensorProduct.congr_tmul]
  exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_one a)

private theorem pushout_forms (e : CommRingCat.of C ≅ S) (η : CommRingCat.of R ⟶ T)
    (g : S ⟶ T)
    (h : IsPushout (CommRingCat.ofHom (algebraMap k R))
      (CommRingCat.ofHom (algebraMap k C) ≫ e.hom) η g) (j : ℕ) :
    letI := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
    ∃ E : (C ⊗[k] (⋀[R]^j (KaehlerDifferential k R))) ≃ₗ[C]
      (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)),
    ∀ (t : R) (v : Fin j → R),
      E (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i)))) =
        η t • exteriorPower.ιMulti T j (fun i => CommRingCat.KaehlerDifferential.d (η (v i))) := by
  let := (e.hom ≫ g).hom.toAlgebra
  let := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  let := g.hom.toAlgebra
  let := η.hom.toAlgebra
  let := ((CommRingCat.ofHom (algebraMap k C) ≫ e.hom) ≫ g).hom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w.symm) x
  have : Algebra.IsPushout k S R T := CommRingCat.isPushout_iff_isPushout.mp h.flip
  let ψ := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k S R T)
  have hh := KaehlerDifferential.isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := k) (A' := S) (B := R) (B' := T) ψ
    (IsLocalization.exteriorPowerMap_ιMulti T (KaehlerDifferential.map k S R T))
  obtain ⟨a, ha⟩ := left_change (k := k) e (⋀[R]^j (KaehlerDifferential k R))
  have : IsScalarTower C T (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower C S (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun c x =>
      (IsScalarTower.algebraMap_smul T (algebraMap C S c) x).symm
  refine ⟨a ≪≫ₗ (hh.1 j).equiv.restrictScalars C, fun t v => ?_⟩
  change (hh.1 j).equiv
      (a (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))))) =
    algebraMap R T t • exteriorPower.ιMulti T j
      (fun i => KaehlerDifferential.D S T (algebraMap R T (v i)))
  rw [ha, IsBaseChange.equiv_tmul, one_smul]
  dsimp only [LinearMap.restrictScalars_apply, ψ]
  rw [map_smul, IsLocalization.exteriorPowerMap_ιMulti]
  simp only [KaehlerDifferential.map_D, IsScalarTower.algebraMap_smul]

end Pushout

section Presheaf
variable {C : Type} [CommRing C] {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of C))

private theorem scalar_sections (U : Y.Opens) (j : ℕ) (r : C)
    (x : ((sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U)) :
    r • x = ((Scheme.ΓSpecIso _).inv ≫ g.appLE ⊤ U (fun _ _ => trivial)) r •
      (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x) := by
  let S := Spec (CommRingCat.of C)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{0} g.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{0} g.base).obj S.sheaf
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  let q := (Scheme.ΓSpecIso (CommRingCat.of C)).inv
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let a := (inverseImageStructureMap g).hom
  have h : t ≫ a.app (op ⊤) = g.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf Y.sheaf (inverseImageStructureMap g)).symm.trans
        ((adj.homEquiv S.sheaf Y.sheaf).apply_symm_apply ⟨g.c⟩))
  have h' : q ≫ t ≫ B.presheaf.map (𝟙 (op ⊤)) ≫ B.presheaf.map i ≫ a.app (op U) =
      q ≫ g.appTop ≫ Y.presheaf.map i := by
    erw [B.presheaf.map_id, Category.id_comp, ← h, Category.assoc]
    exact congrArg (fun k => q ≫ t ≫ k) (a.naturality i)
  exact congrArg (fun b : Γ(Y,U) => b •
    (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x))
    (ConcreteCategory.congr_hom h' r)

private def openSymbol {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ)
    (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)) :
    ((sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U) :=
  (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).inv
    (t • exteriorPower.ιMulti Γ(Y,U) j (fun i => CommRingCat.KaehlerDifferential.d (v i)))

private theorem sections_equiv {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ) :
    let φ := g.appLE ⊤ U (fun _ _ => trivial)
    letI := Module.compHom (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ))
      ((Scheme.ΓSpecIso _).inv ≫ φ).hom
    ∃ E : (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ)) ≃ₗ[C]
      ((sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U),
    ∀ (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)), E (t • exteriorPower.ιMulti Γ(Y,U) j
      (fun i => CommRingCat.KaehlerDifferential.d (v i))) = openSymbol g hU j t v := by
  intro φ
  let := Module.compHom (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ))
    ((Scheme.ΓSpecIso _).inv ≫ φ).hom
  let e := (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).symm.toLinearEquiv
  refine ⟨{ e.toAddEquiv with map_smul' := ?_ }, fun _ _ => rfl⟩
  intro c x
  exact (map_smul e (((Scheme.ΓSpecIso _).inv ≫ φ) c) x).trans
    (scalar_sections g U j c (e x)).symm

private theorem section_restriction {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (j : ℕ) (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)) :
    let F := (sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)
    let m := Y.presheaf.map (homOfLE h).op
    F.map (homOfLE h).op (openSymbol g hU j t v) =
      openSymbol g hV j (m t) (fun i => m (v i)) := by
  intro F m
  unfold openSymbol
  refine (formsSectionsIso_inv_restrict (f := g) hU hV
    (isAffineOpen_top _) (fun _ _ => trivial) (fun _ _ => trivial) h j
    (t • exteriorPower.ιMulti Γ(Y,U) j
      (fun a => CommRingCat.KaehlerDifferential.d (v a)))).trans ?_
  unfold formsRestriction
  erw [formsMap_smul, formsMap_ιMulti_d]

end Presheaf

variable (R : Type) [CommRing R] (Y : SmSch)
local notation "X" => Y.obj
local notation "fZ" => specZIsTerminal.from X
local notation "bR" => Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
local notation "P" => pullback fZ bR
local notation "qR" => pullback.fst fZ bR
local notation "gR" => pullback.snd fZ bR
local notation "V" i:arg => Subtype.val (OrderDual.ofDual i)
local notation "W" i:arg => Opposite.unop (Functor.obj (pulledBackOpens R X) i)

private theorem open_ring_pushout (i : (↥Y.obj.affineOpens)ᵒᵈ) :
    IsPushout (CommRingCat.ofHom (algebraMap ℤ Γ(X,V i)))
      (CommRingCat.ofHom (algebraMap ℤ R) ≫ (Scheme.ΓSpecIso _).inv)
      ((qR).appLE (V i) (W i) le_rfl) ((gR).appLE ⊤ (W i) (fun _ _ => trivial)) := by
  have h : (W i) = (qR ⁻¹ᵁ V i) ⊓ gR ⁻¹ᵁ ⊤ := by
    change (qR ⁻¹ᵁ V i) = _
    simp
  refine (isPushout_appLE_of_isPullback (IsPullback.of_hasPullback fZ bR)
    (isAffineOpen_top _) (show IsAffineOpen (V i) from (OrderDual.ofDual i).property)
    (fun _ _ => trivial) (isAffineOpen_top _) (fun _ _ => trivial) h).of_iso
    (Scheme.ΓSpecIso _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  · rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]
    rfl
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]
    rfl

private def chartOpenSymbol (i : (↥Y.obj.affineOpens)ᵒᵈ) (j : ℕ)
    (t : Γ(X,V i)) (v : Fin j → Γ(X,V i)) : (affineOpenForms R X j).obj i :=
  openSymbol gR (pulledBack_affine R X i) j
    (((qR).appLE (V i) (W i) le_rfl) t) (fun a => ((qR).appLE (V i) (W i) le_rfl) (v a))

private theorem open_form_iso (i : (↥Y.obj.affineOpens)ᵒᵈ) (j : ℕ) :
    ∃ e : ((openRings Y ⋙ deRham ⋙
        (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
        HomologicalComplex.eval _ _ j).obj i) ≅ (affineOpenForms R X j).obj i,
      ∀ (t : Γ(X,V i)) (v : Fin j → Γ(X,V i)),
        e.hom ((1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] (t • exteriorPower.ιMulti Γ(X,V i) j
          (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a)))) = chartOpenSymbol R Y i j t v := by
  obtain ⟨e, he⟩ := pushout_forms (k := ℤ) (C := R) (R := Γ(X,V i))
    (Scheme.ΓSpecIso _).symm ((qR).appLE (V i) (W i) le_rfl)
    ((gR).appLE ⊤ (W i) (fun _ _ => trivial)) (open_ring_pushout R Y i) j
  obtain ⟨d, hd⟩ := sections_equiv gR (pulledBack_affine R X i) j
  let := Module.compHom
    (⋀[Γ(P,W i)]^j ↥(CommRingCat.KaehlerDifferential ((gR).appLE ⊤ (W i) (fun _ _ => trivial))))
    ((Scheme.ΓSpecIso _).inv ≫ (gR).appLE ⊤ (W i) (fun _ _ => trivial)).hom
  let M := (deRham.obj ((openRings Y).obj i)).X j
  let z := PseudoCoherence.extendScalarsAlgebraMapObjIso (S := R) M
  refine ⟨z ≪≫ (e ≪≫ₗ d).toModuleIso, fun t v => ?_⟩
  exact (congrArg d (he t v)).trans (hd _ _)

private theorem open_symbol_restriction {i k : (↥Y.obj.affineOpens)ᵒᵈ} (u : i ⟶ k) (j : ℕ)
    (t : Γ(X,V i)) (v : Fin j → Γ(X,V i)) :
    (affineOpenForms R X j).map u (chartOpenSymbol R Y i j t v) =
      chartOpenSymbol R Y k j (((openRings Y).map u).hom t)
        (fun a => ((openRings Y).map u).hom (v a)) := by
  let h : W k ≤ W i := leOfHom ((pulledBackOpens R X).map u).unop
  let m := (P).presheaf.map (homOfLE h).op
  have e : (qR).appLE (V i) (W i) le_rfl ≫ m =
      (X).presheaf.map (homOfLE (show V k ≤ V i from leOfHom u)).op ≫
        (qR).appLE (V k) (W k) le_rfl := by
    dsimp only [m]
    erw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have eq (x : Γ(X,V i)) : m (((qR).appLE (V i) (W i) le_rfl) x) =
      ((qR).appLE (V k) (W k) le_rfl) (((openRings Y).map u).hom x) :=
    ConcreteCategory.congr_hom e x
  exact (section_restriction gR (pulledBack_affine R X i) (pulledBack_affine R X k)
    h j _ _).trans (congrArg₂ (openSymbol gR (pulledBack_affine R X k) j)
      (eq t) (funext fun a => eq (v a)))

/-- The algebraic form diagram restricted to the affine opens identifies with
the geometric sections of the de Rham sheaf after base change. -/
private theorem open_forms_identification (j : ℕ) :
    ∃ e : (openRings Y ⋙ deRham ⋙
      (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
      HomologicalComplex.eval _ _ j) ≅ affineOpenForms R X j,
      ∀ i (t : Γ(X,V i)) (v : Fin j → Γ(X,V i)),
        e.hom.app i ((1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] (t • exteriorPower.ιMulti Γ(X,V i) j
          (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a)))) = chartOpenSymbol R Y i j t v := by
  choose e he using fun i => open_form_iso R Y i j
  refine ⟨NatIso.ofComponents e ?_, he⟩
  intro i k u
  let E := ModuleCat.extendScalars (algebraMap ℤ R)
  let a := (openRings Y).map u
  let M := (deRham.obj ((openRings Y).obj i)).X j
  let N := (affineOpenForms R X j).obj k
  change E.map ((deRham.map a).f j) ≫ (e k).hom = (e i).hom ≫ (affineOpenForms R X j).map u
  apply ((ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ R)).homEquiv M N).injective
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (KaehlerDifferential.D ℤ Γ(X,V i)) (KaehlerDifferential.span_range_derivation ℤ Γ(X,V i)) j) ?_
  rintro _ ⟨t, rfl⟩
  let v (a : Fin j) := t a.succ
  change (e k).hom (E.map ((deRham.map a).f j)
      ((1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] (t 0 • exteriorPower.ιMulti Γ(X,V i) j
        (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a))))) =
    (affineOpenForms R X j).map u ((e i).hom
      ((1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] (t 0 • exteriorPower.ιMulti Γ(X,V i) j
        (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a)))))
  let x : M := t 0 • exteriorPower.ιMulti Γ(X,V i) j
    (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a))
  have hx := deRhamMap_smul_ιMulti_D a j (t 0) v
  have hmap := ModuleCat.ExtendScalars.map_tmul (algebraMap ℤ R) ((deRham.map a).f j) 1 x
  refine (congrArg (e k).hom (hmap.trans
    (congrArg (fun z => (1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] z) hx))).trans ?_
  exact (he k (a.hom (t 0)) (fun l => a.hom (v l))).trans
    ((open_symbol_restriction R Y u j (t 0) v).symm.trans
      (congrArg ((affineOpenForms R X j).map u) (he i (t 0) v).symm))

end FormsOnOpens

section Restrict
variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

private def sec (s : X ⟶ Spec (CommRingCat.of O)) (U : X.Opens) :=
  sectionsPresheaf s ⋙ (evaluation _ _).obj (op U)

private lemma act (h : f ≫ s = t) (U : X.Opens) (r : O) :
    ((coeffMap f s t h).hom.app (op U))
      ((formBaseRing s).obj.map (homOfLE (le_top : U ≤ ⊤)).op (globalAction s r)) =
    (formBaseRing t).obj.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op (globalAction t r) := by
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  exact (ConcreteCategory.congr_hom ((coeffMap f s t h).hom.naturality i)
    (globalAction s r)).trans (congrArg ((formBaseRing t).obj.map
      (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op) (coeff_top f s t h r))

variable {s t f} {M : _root_.SheafOfModules.{0} (formBaseRing s)}
  {N : _root_.SheafOfModules.{0} (formBaseRing t)}

private def overMap (h : f ≫ s = t) (b : M ⟶ (push f s t h).obj N)
    {U : X.Opens} {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) :
    (sec s U).obj M ⟶ (sec t V).obj N :=
  (mkLinear (M := (sec s U).obj M) (N := (sec t (f ⁻¹ᵁ U)).obj N)
    { toFun := fun x => b.val.app (op U) x
      map_add' := fun x y => map_add (b.val.app (op U)).hom x y
      map_smul' := fun r x =>
        ((b.val.app (op U)).hom.map_smul
          ((formBaseRing s).obj.map (homOfLE (le_top : U ≤ ⊤)).op (globalAction s r)) x).trans
          (smul_eq (R := (formBaseRing t).obj.obj (op (f ⁻¹ᵁ U)))
            (M := N.val.obj (op (f ⁻¹ᵁ U))) (act f s t h U r) _) }) ≫
    ((sectionsPresheaf t).obj N).map (homOfLE i).op

open Stacks.AlgebraicGeometry.AffineOpenDeRham

/-- Pull back a function times a wedge of exact one-forms, then restrict
to any affine open in the inverse image. Only the two chosen opens need be affine. -/
private lemma symbol_over (h : f ≫ s = t)
    {U : X.Opens} {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (j : ℕ) (r : Γ(X,U)) (v : Fin j → Γ(X,U)) :
    overMap h (formsMap f s t h j) i (openSymbol s hu j r v) =
      openSymbol t hv j (f.appLE U V i r) (fun k => f.appLE U V i (v k)) := by
  let w := h.trans (Category.comp_id t).symm
  let D := Scheme.Hom.deRhamAlgebras t
  let E := Scheme.Hom.deRhamAlgebras s
  let R := (t.relativeDifferentialForms (j : ℤ)).presheaf.map (homOfLE i).op
  let P := ((f.deRhamFormsPushforwardHom s t (𝟙 _) w).app (j : ℤ)).val.app (op U)
  let a := E.exterior.toPresheafGradedAlgebra.homogeneousProdLeft (op U) j
    (fun k => AlgebraicGeometry.SheafOfModules.exactOne E (op U) (v k))
  have gen {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of O)) {W : Z.Opens}
      (hw : IsAffineOpen W) (b : Γ(Z,W)) (z : Fin j → Γ(Z,W)) :
      (openSymbol g hw j b z : Γ(g.relativeDifferentialForms (j : ℤ), W)) =
        b • (Scheme.Hom.deRhamAlgebras g).exterior.toPresheafGradedAlgebra.homogeneousProdLeft
          (op W) j (fun k => AlgebraicGeometry.SheafOfModules.exactOne
            (Scheme.Hom.deRhamAlgebras g) (op W) (z k)) := by
    unfold openSymbol
    erw [map_smul, formsSectionsIso_inv_ιMulti_d]
    rfl
  refine (congrArg (fun x => R (P x)) (gen s hu r v)).trans ?_
  refine Eq.trans ?_ (gen t hv _ _).symm
  refine (congrArg R (f.deRhamFormsPushforwardHom_smul s t (𝟙 _) w j (op U) r a)).trans ?_
  refine ((t.relativeDifferentialForms (j : ℤ)).map_smul (homOfLE i) _ _).trans ?_
  refine congrArg (fun z : Γ(t.relativeDifferentialForms (j : ℤ), V) => f.appLE U V i r • z) ?_
  refine (congrArg R (f.deRhamFormsPushforwardHom_homogeneousProdLeft s t (𝟙 _) w (op U) j v)).trans ?_
  refine (D.exterior.toPresheafGradedAlgebra.homogeneousProdLeft_naturality (homOfLE i).op j _).trans ?_
  congr 1
  funext k
  exact AlgebraicGeometry.SheafOfModules.exactOne_map D (homOfLE i).op _

end Restrict

section BaseChange
open scoped ChangeOfRings
variable (R : Type) [CommRing R] {X Y : SmSch} (f : Y ⟶ X)
local notation "q[" Z "]" => pullback.fst strZ[Z] baseZ[R]
local notation "W[" Z "," i "]" => unop (Functor.obj (pulledBackOpens R Z) i)
local notation "V" i:arg => Subtype.val (OrderDual.ofDual i)

private def bc : pullback strZ[Y.obj] baseZ[R] ⟶ pullback strZ[X.obj] baseZ[R] :=
  pullback.map strZ[Y.obj] baseZ[R] strZ[X.obj] baseZ[R] f.hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]; exact specZIsTerminal.hom_ext _ _)
    (by rw [Category.comp_id, Category.id_comp])

private lemma bc_base : bc R f ≫ strO[X.obj,R] = strO[Y.obj,R] := by
  simp only [bc, pullback.map, pullback.lift_snd, Category.comp_id]

private lemma bc_fst : bc R f ≫ q[X.obj] = q[Y.obj] ≫ f.hom := by
  simp only [bc, pullback.map, pullback.lift_fst]

variable {i : Ix X.obj} {k : Ix Y.obj}

private lemma bc_le (a : V k ≤ f.hom ⁻¹ᵁ V i) :
    W[Y.obj,k] ≤ bc R f ⁻¹ᵁ W[X.obj,i] := by
  change (q[Y.obj] ⁻¹ᵁ V k) ≤ (bc R f ≫ q[X.obj]) ⁻¹ᵁ V i
  rw [bc_fst]
  exact fun x hx => a hx

private def sub (a : V k ≤ f.hom ⁻¹ᵁ V i) :
    (openRings X).obj i ⟶ (openRings Y).obj k :=
  ObjectProperty.homMk (f.hom.appLE (V i) (V k) a)

private lemma bc_symbol (a : V k ≤ f.hom ⁻¹ᵁ V i) (j : ℕ) (r : Γ(X.obj,V i))
    (v : Fin j → Γ(X.obj,V i)) :
    overMap (bc_base R f) (formsMap _ _ _ (bc_base R f) j) (bc_le R f a)
        (chartOpenSymbol R X i j r v) =
      chartOpenSymbol R Y k j ((sub f a).hom r) (fun l => (sub f a).hom (v l)) := by
  have e : (q[X.obj]).appLE (V i) (W[X.obj,i]) le_rfl ≫
      (bc R f).appLE _ _ (bc_le R f a) =
      (sub f a).hom ≫ (q[Y.obj]).appLE (V k) (W[Y.obj,k]) le_rfl := by
    change _ = f.hom.appLE _ _ a ≫ _
    erw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact bc_fst R f
  exact (symbol_over (bc_base R f) (bc_le R f a) (pulledBack_affine R X.obj i)
    (pulledBack_affine R Y.obj k) j _ _).trans
      (congrArg₂ (openSymbol _ (pulledBack_affine R Y.obj k) j)
        (ConcreteCategory.congr_hom e r) (funext fun l => ConcreteCategory.congr_hom e (v l)))

private def row (j : ℕ) :=
  deRham ⋙ (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
    HomologicalComplex.eval _ _ j

private def ringIso (X : SmSch) (j : ℕ) :
    (openRings X ⋙ row R j) ≅ affineOpenForms R X.obj j :=
  (open_forms_identification R X j).choose

private lemma ringIso_nat (a : V k ≤ f.hom ⁻¹ᵁ V i) (j : ℕ) :
    (row R j).map (sub f a) ≫ (ringIso R Y j).hom.app k =
      (ringIso R X j).hom.app i ≫
        overMap (bc_base R f) (formsMap _ _ _ (bc_base R f) j) (bc_le R f a) := by
  let u := sub f a
  let M := (deRham.obj ((openRings X).obj i)).X j
  let N := (affineOpenForms R Y.obj j).obj k
  apply ((ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ R)).homEquiv M N).injective
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (KaehlerDifferential.D ℤ Γ(X.obj,V i))
    (KaehlerDifferential.span_range_derivation ℤ Γ(X.obj,V i)) j) ?_
  rintro _ ⟨t, rfl⟩
  let v (l : Fin j) := t l.succ
  let x : M := t 0 • exteriorPower.ιMulti Γ(X.obj,V i) j
    (fun l => KaehlerDifferential.D ℤ Γ(X.obj,V i) (v l))
  have hx := deRhamMap_smul_ιMulti_D u j (t 0) v
  have hmap := ModuleCat.ExtendScalars.map_tmul (algebraMap ℤ R) ((deRham.map u).f j) 1 x
  refine (congrArg ((ringIso R Y j).hom.app k) (hmap.trans
    (congrArg (fun z => (1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] z) hx))).trans ?_
  exact ((open_forms_identification R Y j).choose_spec k (u.hom (t 0))
    (fun l => u.hom (v l))).trans ((bc_symbol R f a j (t 0) v).symm.trans
      (congrArg (overMap (bc_base R f) (formsMap _ _ _ (bc_base R f) j) (bc_le R f a))
        ((open_forms_identification R X j).choose_spec i (t 0) v).symm))

end BaseChange

section Comparison

variable {A : Type 1} [Category.{0} A] [Abelian A]

private lemma kinj {J : CochainComplex A ℤ} (hb : CochainComplex.plus _ J)
    (hi : ∀ n, Injective (J.X n)) : J.IsKInjective := by
  obtain ⟨d, hd⟩ := hb
  exact CochainComplex.isKInjective_of_injective J d

private lemma represent {K L : CochainComplex A ℤ} [L.IsKInjective]
    (e : Q.obj K ≅ Q.obj L) : ∃ a : K ⟶ L, QuasiIso a := by
  let F := HomotopyCategory.quotient A upZ
  let i := quotientCompQhIso A
  obtain ⟨u, hu⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (F.obj K) L).surjective
    (i.hom.app K ≫ e.hom ≫ i.inv.app L)
  refine ⟨F.preimage u, (isIso_Q_map_iff_quasiIso _ _).mp ?_⟩
  have h : Qh.map (F.map (F.preimage u)) ≫ i.hom.app L =
      i.hom.app K ≫ Q.map (F.preimage u) := i.hom.naturality _
  rw [F.map_preimage, hu] at h
  have hh : IsIso (i.hom.app K ≫ Q.map (F.preimage u)) := by rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_left (i.hom.app K) _

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R]
local notation "D" => (I ⥤ Mod R)
local notation "L" => (lim (J := I) (C := Mod R))
local notation "tc" => Functor.mapHomologicalComplex (Functor.const I (C := Mod R)) upZ
local notation "lc" => Functor.mapHomologicalComplex (lim (J := I) (C := Mod R)) upZ

variable {K M : Cx R} {E H : CochainComplex (I ⥤ Mod R) ℤ}

private def lift (a : (tc).obj K ⟶ E) : K ⟶ (lc).obj E where
  f n := limit.lift _ ⟨_, a.f n⟩
  comm' := by
    intro i j _
    apply limit.hom_ext
    intro t
    erw [Category.assoc, limMap_π (E.d i j), limit.lift_π_assoc, Category.assoc, limit.lift_π]
    exact congrArg (fun u => u.app t) (a.comm i j)

private lemma lift_iso (a : (tc).obj K ⟶ E)
    (ha : ∀ n, Nonempty (IsLimit (⟨K.X n, a.f n⟩ : Cone (E.X n)))) :
    IsIso (lift a) := by
  have h (n) : IsIso ((lift a).f n) :=
    ((ha n).some.conePointUniqueUpToIso (limit.isLimit _)).isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

private lemma lift_fac (a : (tc).obj K ⟶ E) (b : (tc).obj M ⟶ H)
    (w : K ⟶ M) (u : E ⟶ H) (h : a ≫ u = (tc).map w ≫ b) :
    lift a ≫ (lc).map u = w ≫ lift b := by
  apply hom_ext
  intro n
  apply limit.hom_ext
  intro t
  change (limit.lift _ ⟨_, a.f n⟩ ≫ (L).map (u.f n)) ≫ limit.π _ t =
    (w.f n ≫ limit.lift _ ⟨_, b.f n⟩) ≫ limit.π _ t
  erw [Category.assoc, limMap_π (u.f n), limit.lift_π_assoc, Category.assoc, limit.lift_π]
  exact congrArg (fun v => (v.f n).app t) h

private lemma lift_spec' (a : (tc).obj K ⟶ E) (b : (tc).obj M ⟶ H) (w : K ⟶ M) (u : E ⟶ H)
    (h : lift a ≫ (lc).map u = w ≫ lift b) : a ≫ u = (tc).map w ≫ b := by
  apply hom_ext
  intro n
  apply NatTrans.ext
  funext t
  have he : (limit.lift _ ⟨_, a.f n⟩ ≫ (L).map (u.f n)) ≫ limit.π _ t =
      (w.f n ≫ limit.lift _ ⟨_, b.f n⟩) ≫ limit.π _ t :=
    congrArg (fun v => v.f n ≫ limit.π _ t) h
  erw [Category.assoc, limMap_π (u.f n), limit.lift_π_assoc, Category.assoc, limit.lift_π] at he
  exact he

/-- Detect equality of maps into M on the diagram E. The cone a computes
the ordinary limit of H, and its terms are acyclic for the limit functor.
After replacing E by an injective complex, the induced map from M to the
limit is a quasi-isomorphism and the equality of cones gives a homotopy. -/
private lemma detect {N : Cx R} (a : (tc).obj N ⟶ H)
    (b : (tc).obj M ⟶ E) (c : N ⟶ M) [QuasiIso c] (z : H ⟶ E) (hz : QuasiIso z)
    (hc : a ≫ z = (tc).map c ≫ b) [IsIso (lift a)] (hb : CochainComplex.plus _ E) (hg : CochainComplex.plus _ H)
    (ha : ∀ n, (L).rightAcyclic (H.X n)) (u v : K ⟶ M)
    (he : Q.map ((tc).map u ≫ b) = Q.map ((tc).map v ≫ b)) :
    Q.map u = Q.map v := by
  obtain ⟨d, hd⟩ := hb
  obtain ⟨J, r, hr, hi, hj⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective E d
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J d
  have : QuasiIso ((lc).map (z ≫ r)) :=
    (L).quasiIso_mapHomologicalComplex_of_rightAcyclic (z ≫ r) hg ⟨d,hj⟩ ha
      (fun n => (L).rightAcyclic_of_injective _)
  have : QuasiIso (lift b ≫ (lc).map r) := by
    apply (quasiIso_iff_comp_left c _).mp
    rw [← Category.assoc, ← lift_fac a b c z hc, Category.assoc, ← (lc).map_comp]
    infer_instance
  let hh : Homotopy (((tc).map u ≫ b) ≫ r) (((tc).map v ≫ b) ≫ r) := by
    apply HomotopyCategory.homotopyOfEq
    apply (CochainComplex.IsKInjective.Qh_map_bijective _ J).injective
    apply (cancel_mono ((quotientCompQhIso D).hom.app J)).mp
    rw [quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality,
      Q.map_comp _ r, Q.map_comp _ r, he]
  let η : K ⟶ (lc).obj ((tc).obj K) := lift (𝟙 _)
  have e (w : K ⟶ M) :
      η ≫ (lc).map (((tc).map w ≫ b) ≫ r) = w ≫ lift b ≫ (lc).map r := by
    rw [(lc).map_comp, ← Category.assoc, lift_fac (𝟙 _) b w _ (Category.id_comp _), Category.assoc]
  apply (cancel_mono (Q.map (lift b ≫ (lc).map r))).mp
  rw [← Q.map_comp, ← Q.map_comp, ← e, ← e, Q.map_comp, Q.map_comp,
    Q_map_eq_of_homotopy _ ((L).mapHomotopy hh)]

end Comparison

open TopologicalSpace
universe u

section Glue
variable {Y : TopCat.{u}} {I : Type u} [Preorder I] (r : I ⥤ (Opens Y)ᵒᵖ)

private theorem glue (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (M : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (s : ∀ i, M.obj.obj (r.obj i))
    (hs : ∀ {i j : I} (a : i ⟶ j), M.obj.map (r.map a) (s i) = s j) :
    ∃! x : M.obj.obj (op ⊤), ∀ i, M.obj.map (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op x =
      s i := by
  let U := fun i => (r.obj i).unop
  have hc : ⊤ ≤ iSup U := by
    intro x _
    obtain ⟨i, hi⟩ := (hf x).nonempty.some
    exact (le_iSup U i) hi
  apply M.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc s
  intro i j
  let V := U i ⊓ U j
  let B := {k : I // i ≤ k ∧ j ≤ k}
  let L : B → Opens Y := fun k => U k.val
  have hl (k : B) : L k ≤ V := le_inf (leOfHom (r.map (homOfLE k.property.1)).unop)
    (leOfHom (r.map (homOfLE k.property.2)).unop)
  have hcov : V ≤ iSup L := by
    intro x hx
    obtain ⟨k, a, b, _⟩ := (hf x).cocone_objs ⟨i, hx.1⟩ ⟨j, hx.2⟩
    exact (le_iSup L ⟨k.val, leOfHom a, leOfHom b⟩) k.property
  apply M.eq_of_locally_eq' L V (fun k => homOfLE (hl k)) hcov
  intro k
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← M.obj.map_comp]
  exact (hs (homOfLE k.property.1)).trans (hs (homOfLE k.property.2)).symm

end Glue

section Cover

variable {Y : TopCat.{u}} {I : Type u} [Preorder I] (r : I ⥤ (Opens Y)ᵒᵖ)
    {R : Type u} [CommRing R] (O : TopCat.Sheaf RingCat.{u} Y)
    (φ : R →+* O.obj.obj (op ⊤))

local notation "V" => coverEvaluation r O φ

private instance cover_additive : (V).Additive := ⟨by intros; rfl⟩
private instance top_additive : (_root_.SheafOfModules.evaluation.{u} O (op ⊤) ⋙ ModuleCat.restrictScalars φ).Additive :=
  ⟨by intros; rfl⟩
private instance sheaf_inj : EnoughInjectives (_root_.SheafOfModules.{u} O) := IsGrothendieckAbelian.enoughInjectives
private instance eval_additive (W : (Opens Y)ᵒᵖ) :
    (_root_.SheafOfModules.evaluation.{u} O W).Additive := ⟨by intros; rfl⟩

variable (M : _root_.SheafOfModules.{u} O) (J : CochainComplex (_root_.SheafOfModules.{u} O) ℕ)

private theorem cover_quasi
    (ha : ∀ i, (_root_.SheafOfModules.evaluation.{u} O (r.obj i)).rightAcyclic M)
    (hJ : ∀ n, Injective (J.X n)) (t : (CochainComplex.single₀ _).obj M ⟶ J) [QuasiIso t] :
    QuasiIso (((V).mapHomologicalComplex _).map t) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro i
  let F := _root_.SheafOfModules.evaluation.{u} O (r.obj i)
  have h (p : ℕ) : F.rightAcyclic (((CochainComplex.single₀ _).obj M).X p) := by
    by_cases hp : p = 0
    · subst p
      exact F.rightAcyclic.prop_of_iso (singleObjXSelf (.up ℕ) 0 M).symm (ha i)
    exact Stacks.Cohomology.Leray.rightAcyclic_of_injective F _
      (isZero_single_obj_X (.up ℕ) 0 M p hp).injective
  have hq : QuasiIso ((F.mapHomologicalComplex _).map t) := by
    refine (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
    exact @Stacks.AcyclicQuasiIso.isIso_homologyMap_map _ _ _ _ _ _ _ _ _ F _ _ _ _ t
      inferInstance h (fun p => Stacks.Cohomology.Leray.rightAcyclic_of_injective F _ (hJ p)) n
  apply (quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat _) AddCommGrpCat)).mp
  exact quasiIso_map_of_preservesHomology ((F.mapHomologicalComplex _).map t)
    (forget₂ (ModuleCat _) AddCommGrpCat)

end Cover

local notation "Z[" F "]" => Functor.mapHomologicalComplex F upZ
local notation "Cst[" I "," R "]" => Functor.mapHomologicalComplex
  (Functor.const I (C := Mod R)) upZ
local notation "pre[" d "," R "]" => Functor.obj (Functor.whiskeringLeft _ _ (Mod R)) d

section Augmentation
variable {A B : Type 1} [Category.{0} A] [Category.{0} B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] {M : A} {J : CochainComplex A ℕ}
  (a : (CochainComplex.single₀ _).obj M ⟶ J)

private def augZ :
    (single _ upZ 0).obj (F.obj M) ⟶ (Z[F]).obj (J.extend upN) :=
  (extendSingleIso upN _ 0 0 rfl).inv ≫
    extendMap ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫
      (F.mapHomologicalComplex _).map a) upN ≫ (mapHomologicalComplexExtendIso F J upN).hom

private lemma augZ_zero :
    (augZ F a).f 0 = F.map (a.f 0 ≫ (J.extendXIso upN (i := 0) (i' := 0) rfl).inv) := by
  unfold augZ
  erw [comp_f, extendSingleIso_inv_f, extendMap_mapHomologicalComplexExtendIso_f F J _ upN
    (i := 0) (i' := 0) rfl, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]
  change (𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ F.map (a.f 0)) ≫ _) = _
  simp only [Category.id_comp]

private lemma augZ_quasi (ha : QuasiIso ((F.mapHomologicalComplex _).map a)) :
    QuasiIso (augZ F a) := by
  have : QuasiIso (extendMap ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫
      (F.mapHomologicalComplex _).map a) upN) := (quasiIso_extendMap_iff _ upN).mpr (by infer_instance)
  unfold augZ
  infer_instance

private lemma augZ_mono (ha : QuasiIso ((F.mapHomologicalComplex _).map a)) (i : ℤ) :
    Mono ((augZ F a).f i) := by
  let u := (singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫
    (F.mapHomologicalComplex _).map a
  have : QuasiIso u := by dsimp only [u]; infer_instance
  have hm (k : ℕ) := CochainComplex.mono_f_of_quasiIso_single₀ u k
  change Mono (((extendSingleIso upN _ 0 0 rfl).inv ≫ extendMap u upN ≫
    (mapHomologicalComplexExtendIso F J upN).hom).f i)
  rw [comp_f, comp_f]
  have : Mono ((extendMap u upN).f i) := by
    cases i with
    | ofNat k =>
      rw [extendMap_f u upN (i := k) (i' := Int.ofNat k) rfl]
      infer_instance
    | negSucc k => exact (CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by omega)).mono _
  infer_instance

private lemma single_zero {W : B} (u : W ⟶ F.obj M) {K : CochainComplex A ℤ}
    (v : (single _ upZ 0).obj M ⟶ K) :
    ((single _ upZ 0).map u ≫ (singleMapHomologicalComplex F upZ 0).inv.app M ≫
      (Z[F]).map v).f 0 = u ≫ F.map (v.f 0) := by
  rw [comp_f, comp_f, single_map_f_self, singleMapHomologicalComplex_inv_app_self]
  change (𝟙 _ ≫ u ≫ 𝟙 _) ≫ (𝟙 _ ≫ F.map (𝟙 _)) ≫ F.map (v.f 0) = _
  simp only [F.map_id, Category.comp_id, Category.id_comp]

end Augmentation

section Geometry
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))
    {I : Type} [Preorder I] (r : I ⥤ X.Opensᵒᵖ)
local notation "ev" => coverEvaluation r (formBaseRing s) (globalAction s)
local notation "J" j:arg => HomologicalComplex.extend res[s,j] upN

private def restr (M : _root_.SheafOfModules.{0} (formBaseRing s)) (U : X.Opens) :
    (glob s).obj M ⟶ (sec s U).obj M :=
  (ModuleCat.restrictScalars (globalAction s)).map
    (ModuleCat.restrictScalarsId'App ((formBaseRing s).obj.map (𝟙 (op ⊤))).hom
      (by rw [(formBaseRing s).obj.map_id]; rfl) (M.val.obj (op ⊤))).inv ≫
    ((sectionsPresheaf s).obj M).map (homOfLE (le_top : U ≤ ⊤)).op

private def geoLegs (M : _root_.SheafOfModules.{0} (formBaseRing s)) :
    (Functor.const I).obj ((glob s).obj M) ⟶ (ev).obj M where
  app i := restr s M (r.obj i).unop
  naturality := by
    intro i j u
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact M.val.map_comp_apply (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op (r.map u) x

private lemma geoLim (hf : ∀ x : X, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (M : _root_.SheafOfModules.{0} (formBaseRing s)) :
    Nonempty (IsLimit (⟨_, geoLegs s r M⟩ : Cone ((ev).obj M))) := by
  apply Nonempty.intro
  apply isLimitOfReflects (forget (Mod R))
  apply Nonempty.some
  apply (Types.isLimit_iff _).mpr
  intro z hz
  obtain ⟨x,hx,hu⟩ := glue r hf ((_root_.SheafOfModules.toSheaf _).obj M) z (fun a => hz a)
  exact ⟨x, fun i => hx i, fun y hy => hu y (fun i => hy i)⟩

private def geoDiagram (j : ℕ) := (Z[ev]).obj (J j)

private def geoCone (j : ℕ) :
    (Cst[I,R]).obj (hodgeTateFormsResolutionSections s j) ⟶ geoDiagram s r j where
  f n := geoLegs s r ((J j).X n)
  comm' := by
    intro m n _
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => ConcreteCategory.congr_hom
      (((sectionsPresheaf s).map ((J j).d m n)).naturality
        (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op) x

private lemma geoBound (j : ℕ) : CochainComplex.plus _ (geoDiagram s r j) :=
  CochainComplex.plus_mapHomologicalComplex_obj (ev) ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (J j) 0)⟩

private lemma geoAcyclic (hf : ∀ x : X, IsFiltered {i : I // x ∈ (r.obj i).unop}) (j : ℕ)
    (n : ℤ) : lim.rightAcyclic ((geoDiagram s r j).X n) := by
  apply cover_injective_acyclic r (formBaseRing s) (globalAction s) hf
  by_cases h : 0 ≤ n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact Injective.of_iso (res[s,j].extendXIso upN (i := k) rfl).symm
      ((formResolution s (hodgeTateFormsInDegreeZero s j)).choose_spec.1 k)
  exact (CochainComplex.isZero_of_isStrictlyGE (J j) 0 n (lt_of_not_ge h)).injective

private lemma geoQuasi (hf : ∀ i, IsAffineOpen (r.obj i).unop) (j : ℕ) :
    QuasiIso (((ev).mapHomologicalComplex _).map aug[s,j]) := by
  have ha := (formResolution s (hodgeTateFormsInDegreeZero s j)).choose_spec
  exact @cover_quasi _ _ _ r _ _ (formBaseRing s) (globalAction s) (forms s j) _
    (fun i => local_forms_acyclic s _ (hf i) j) ha.1 aug[s,j] ha.2.choose_spec

end Geometry

section Charts

private def chartOpenMap (Y : SchFT) (i : (↥Y.obj.obj.affineOpens)ᵒᵈ) :
    formsInclusion.obj ((openCharts Y.obj).obj i).unop ⟶ Y :=
  ObjectProperty.homMk (ObjectProperty.homMk
    ((specIso ((openRings Y.obj).obj i)).hom ≫
      ((openChart Y.obj).obj ((openIndex Y.obj).obj i).unop).hom))

private theorem chartOpenMap_naturality (Y : SchFT) {i k : (↥Y.obj.obj.affineOpens)ᵒᵈ} (f : i ⟶ k) :
    formsInclusion.map ((openCharts Y.obj).map f).unop ≫ chartOpenMap Y i = chartOpenMap Y k := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  let V := (openChart Y.obj).obj ((openIndex Y.obj).obj i).unop
  let W := (openChart Y.obj).obj ((openIndex Y.obj).obj k).unop
  let g := (openRings Y.obj).map f
  change U.map (equiv.inverse.map g.op) ≫ (specIso ((openRings Y.obj).obj i)).hom ≫ V.hom =
    (specIso ((openRings Y.obj).obj k)).hom ≫ W.hom
  have h := specIso_hom_naturality g
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg ((specIso ((openRings Y.obj).obj k)).hom ≫ ·)
    ((openChart Y.obj).map ((openIndex Y.obj).map f).unop).w)

/-- Restrict any chart diagram to the actual affine opens of a fixed scheme. -/
private def chartRestriction (R : Type) [CommRing R] (Y : SchFT) :
    (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ((↥Y.obj.obj.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} R) :=
  (Functor.whiskeringLeft _ _ _).obj (openCharts Y.obj)

private def chartOpenCone (R : Type) [CommRing R] (Y : SchFT) (F : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    Cone ((chartRestriction R Y).obj F) :=
  { pt := ((chartRan R).obj F).obj (op Y)
    π :=
      { app := fun i => ((chartRan R).obj F).map (chartOpenMap Y i).op ≫
          (formsInclusion.op.ranCounit.app F).app ((openCharts Y.obj).obj i)
        naturality := by
          intro i k f
          let G := formsInclusion.op.ran.obj F
          let c := formsInclusion.op.ranCounit.app F
          let u := (openCharts Y.obj).map f
          change 𝟙 _ ≫ G.map (chartOpenMap Y k).op ≫ c.app _ =
            (G.map (chartOpenMap Y i).op ≫ c.app _) ≫ F.map u
          have h : G.map (formsInclusion.op.map u) ≫ c.app ((openCharts Y.obj).obj k) =
              c.app ((openCharts Y.obj).obj i) ≫ F.map u := c.naturality u
          rw [Category.id_comp, Category.assoc, ← h, ← Category.assoc, ← G.map_comp]
          have he : (chartOpenMap Y i).op ≫ formsInclusion.op.map u = (chartOpenMap Y k).op :=
            congrArg Quiver.Hom.op (chartOpenMap_naturality Y f)
          rw [he] } }

section OpenCone
variable (Y : SchFT)
local notation "A" => StructuredArrow (op Y) formsInclusion.op

private def testArrow (T : C) (f : U.obj T ⟶ Y.obj.obj) : A :=
  StructuredArrow.mk (Y := op T) (ObjectProperty.homMk (ObjectProperty.homMk f)).op

private theorem testArrow_w {T D : C} {f : U.obj T ⟶ Y.obj.obj} {g : U.obj D ⟶ Y.obj.obj}
    (a : D ⟶ T) (h : U.map a ≫ f = g) :
    (testArrow Y T f).hom ≫ formsInclusion.op.map a.op = (testArrow Y D g).hom := by
  apply Quiver.Hom.unop_inj
  exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h)

private theorem affine_iso_image {W X : Scheme.{0}} {L : X.Opens} (h : IsAffineOpen L)
    (e : W ≅ Spec Γ(X,L)) :
    IsOpenImmersion (e.hom ≫ h.fromSpec) ∧ Set.range (e.hom ≫ h.fromSpec) = L := by
  have := h.isOpenImmersion_fromSpec
  refine ⟨inferInstance, ?_⟩
  change Set.range (h.fromSpec ∘ e.hom) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, h.range_fromSpec]

private theorem openMap_immersion (i : (↥Y.obj.obj.affineOpens)ᵒᵈ) :
    IsOpenImmersion (chartOpenMap Y i).hom.hom := by
  let L := (OrderDual.ofDual i).val
  have hi : IsAffineOpen L := (OrderDual.ofDual i).property
  exact (affine_iso_image hi (specIso ((openRings Y.obj).obj i))).1

private theorem openMap_range (i : (↥Y.obj.obj.affineOpens)ᵒᵈ) :
    Set.range (chartOpenMap Y i).hom.hom = ((OrderDual.ofDual i).val : Set Y.obj.obj) := by
  have hi : IsAffineOpen (OrderDual.ofDual i).val := (OrderDual.ofDual i).property
  exact (affine_iso_image hi (specIso ((openRings Y.obj).obj i))).2

private theorem openMap_comm {i j : (↥Y.obj.obj.affineOpens)ᵒᵈ} (a : i ⟶ j) :
    U.map ((openCharts Y.obj).map a).unop ≫ (chartOpenMap Y i).hom.hom =
      (chartOpenMap Y j).hom.hom :=
  congrArg (fun f => f.hom.hom) (chartOpenMap_naturality Y a)

variable {R : Type} [CommRing R] (I : Sheaf etaleTopology (ModuleCat.{0} R))

private theorem openCone_limit : Nonempty (IsLimit (chartOpenCone R Y I.obj)) := by
  let c := (Functor.RightExtension.mk _ (formsInclusion.op.ranCounit.app I.obj)).coneAt (op Y)
  let hc : IsLimit c := formsInclusion.op.isPointwiseRightKanExtensionRanCounit I.obj (op Y)
  refine ⟨IsLimit.ofExistsUnique fun s => ?_⟩
  obtain ⟨t, ⟨ht, he⟩, hu⟩ := OpenCharts.extend_cone (Y := Y.obj.obj) (openCharts Y.obj)
    (fun i => (chartOpenMap Y i).hom.hom) (openMap_immersion Y) (openMap_range Y)
    (fun a => openMap_comm Y a) I s
  let d : Cone (StructuredArrow.proj (op Y) formsInclusion.op ⋙ I.obj) :=
    { pt := s.pt
      π :=
        { app := fun a => t a.right.unop a.hom.unop.hom.hom
          naturality := by
            intro a b u
            erw [Functor.const_obj_map, Category.id_comp]
            exact (ht _ _ _ _ u.right.unop
              (congrArg (fun f => f.unop.hom.hom) (StructuredArrow.w u))).symm } }
  refine ⟨hc.lift d, fun i => (hc.fac d (testArrow Y _ (chartOpenMap Y i).hom.hom)).trans (he i), ?_⟩
  intro l hl
  have e := hu (fun T f => l ≫ c.π.app (testArrow Y T f)) ⟨?_, hl⟩
  · apply hc.hom_ext
    intro a
    rw [hc.fac]
    exact congrFun (congrFun e a.right.unop) a.hom.unop.hom.hom
  · intro T D f g a h
    erw [Category.assoc]
    let u : testArrow Y T f ⟶ testArrow Y D g := StructuredArrow.homMk a.op (testArrow_w Y a h)

    exact congrArg (l ≫ ·) (c.w u)

end OpenCone

variable (R : Type) [CommRing R] (j : ℕ)

private def sheafRes := (FormResolution.exists_resolution R j).choose

private def chartRes : CochainComplex (Cᵒᵖ ⥤ Mod R) ℤ :=
  (Z[sheafToPresheaf etaleTopology (Mod R)]).obj (sheafRes R j).obj

private lemma chartBound : CochainComplex.plus _ (chartRes R j) :=
  CochainComplex.plus_mapHomologicalComplex_obj (sheafToPresheaf etaleTopology (Mod R))
    (sheafRes R j).property

private lemma chartInj (n : ℤ) : Injective ((chartRes R j).X n) := by
  let G := sheafToPresheaf etaleTopology (Mod R)
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction etaleTopology (Mod R))
  exact G.injective_obj_of_injective ((FormResolution.exists_resolution R j).choose_spec.1 n)

private lemma chartAug_exists :
    ∃ a : (single _ upZ 0).obj (chartForms R j) ⟶ chartRes R j, QuasiIso a := by
  have := kinj (chartBound R j) (chartInj R j)
  obtain ⟨e⟩ := (FormResolution.exists_resolution R j).choose_spec.2
  apply represent
  exact (singleFunctorIsoCompQ _ 0).symm.app _ ≪≫
    (Plus.singleFunctorιIso _ 0).symm.app _ ≪≫ Plus.ι.mapIso e.symm

private def chartAll : CochainComplex (SchFTᵒᵖ ⥤ Mod R) ℤ :=
  (Z[chartRan R]).obj (chartRes R j)

private def chartAt (X : SchFT) : Cx R :=
  (Z[(evaluation _ _).obj (op X)]).obj (chartAll R j)

private def chartArrow {X Y : SchFT} (f : Y ⟶ X) : chartAt R j X ⟶ chartAt R j Y where
  f n := ((chartAll R j).X n).map f.op
  comm' i k _ := ((chartAll R j).d i k).naturality f.op

variable (X : SchFT)
local notation "r" => Functor.obj (Functor.whiskeringLeft _ _ (Mod R)) (openCharts (ObjectProperty.FullSubcategory.obj X))

private def chartDiagram : CochainComplex (Ix X.obj.obj ⥤ Mod R) ℤ :=
  (Z[r]).obj (chartRes R j)

private lemma opens_inj (n : ℤ) : Injective ((chartDiagram R j X).X n) :=
  openCharts_injective X _ (chartInj R j n)

private def chartCone :
    (Cst[Ix X.obj.obj,R]).obj (chartAt R j X) ⟶ chartDiagram R j X where
  f n := (chartOpenCone R X ((chartRes R j).X n)).π
  comm' := by
    intro n m _
    apply NatTrans.ext
    funext i
    let u := (chartRes R j).d n m
    let a := (chartOpenMap X i).op
    let b := (openCharts X.obj).obj i
    have h := congrArg (fun z => z.app b) (formsInclusion.op.ranCounit.naturality u)
    change (((chartRan R).obj ((chartRes R j).X n)).map a ≫
        (formsInclusion.op.ranCounit.app _).app b) ≫ u.app b =
      ((chartRan R).map u).app (op X) ≫ ((chartRan R).obj ((chartRes R j).X m)).map a ≫
        (formsInclusion.op.ranCounit.app _).app b
    dsimp only [NatTrans.comp_app] at h
    erw [Category.assoc, ← h, ← Category.assoc, ((chartRan R).map u).naturality a,
      Category.assoc]

private lemma chartLim : IsIso (lift (chartCone R j X)) :=
  lift_iso _ (fun n => openCone_limit X ((sheafRes R j).obj.X n))

end Charts

section Compare

variable (R : Type) [CommRing R] (j : ℕ) (X : SchFT)
local notation "g" => pullback.snd (specZIsTerminal.from
  (ObjectProperty.FullSubcategory.obj (ObjectProperty.FullSubcategory.obj X))) baseZ[R]
local notation "o" => pulledBackOpens R
  (ObjectProperty.FullSubcategory.obj (ObjectProperty.FullSubcategory.obj X))
local notation "ev" => coverEvaluation o (formBaseRing g) (globalAction g)

private def chartIso : (openCharts X.obj ⋙ chartForms R j) ≅ affineOpenForms R X.obj.obj j :=
  Functor.isoWhiskerLeft (openRings X.obj)
    (Functor.isoWhiskerRight equiv.leftOp.counitIso (row R j)) ≪≫ ringIso R X.obj j

private def toChart :
    (single _ upZ 0).obj (affineOpenForms R X.obj.obj j) ⟶ chartDiagram R j X :=
  (single _ upZ 0).map (chartIso R j X).inv ≫
    (singleMapHomologicalComplex (pre[openCharts X.obj,R]) upZ 0).inv.app (chartForms R j) ≫
      (Z[pre[openCharts X.obj,R]]).map (chartAug_exists R j).choose

private lemma toChart_quasi : QuasiIso (toChart R j X) := by
  have := (chartAug_exists R j).choose_spec
  have := quasiIso_map_of_preservesHomology (chartAug_exists R j).choose
    (pre[openCharts X.obj,R])
  unfold toChart
  apply (quasiIso_iff_comp_left _ _).mpr
  apply (quasiIso_iff_comp_left _ _).mpr
  exact this

private def toGeo :
    (single _ upZ 0).obj (affineOpenForms R X.obj.obj j) ⟶ geoDiagram g o j :=
  augZ (ev) aug[g,j]

private lemma toGeo_quasi : QuasiIso (toGeo R j X) :=
  augZ_quasi (ev) aug[g,j] (geoQuasi g o (pulledBack_affine R X.obj.obj) j)

private lemma chartBelow : CochainComplex.plus _ (chartDiagram R j X) :=
  CochainComplex.plus_mapHomologicalComplex_obj (pre[openCharts X.obj,R]) (chartBound R j)

/-- Compare the two resolutions on the affine opens of a single scheme,
keeping the triangle with their common augmentation strictly commutative. -/
private lemma compare_exists : ∃ a : geoDiagram g o j ⟶ chartDiagram R j X,
    toGeo R j X ≫ a = toChart R j X := by
  have := opens_inj R j X
  have := kinj (chartBelow R j X) this
  have := toGeo_quasi R j X
  have hm (i : ℤ) : Mono ((toGeo R j X).f i) :=
    augZ_mono (ev) aug[g,j] (geoQuasi g o (pulledBack_affine R X.obj.obj) j) i
  exact (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (toGeo R j X) (toChart R j X)).2

private def cmp := (compare_exists R j X).choose

private lemma cmp_quasi : QuasiIso (cmp R j X) := by
  have := toGeo_quasi R j X
  apply (quasiIso_iff_comp_left (toGeo R j X) _).mp
  rw [show toGeo R j X ≫ cmp R j X = _ from (compare_exists R j X).choose_spec]
  exact toChart_quasi R j X

private def compareSections : hodgeTateFormsResolutionSections g j ⟶ chartAt R j X :=
  have := chartLim R j X
  lift (geoCone g o j) ≫ (Z[lim]).map (cmp R j X) ≫ inv (lift (chartCone R j X))

private lemma compareCone :
    geoCone g o j ≫ cmp R j X =
      (Cst[Ix X.obj.obj,R]).map (compareSections R j X) ≫ chartCone R j X := by
  have := chartLim R j X
  apply lift_spec'
  unfold compareSections
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private lemma compareQuasi : QuasiIso (compareSections R j X) := by
  have := cmp_quasi R j X
  have := chartLim R j X
  have := lift_iso (geoCone g o j) (fun n => geoLim g o (pulledBack_filtered R X.obj.obj) _)
  have := lim.quasiIso_mapHomologicalComplex_of_rightAcyclic (cmp R j X)
    (geoBound g o j) (chartBelow R j X) (geoAcyclic g o (pulledBack_filtered R X.obj.obj) j)
    (fun n => by have := opens_inj R j X n; exact lim.rightAcyclic_of_injective _)
  unfold compareSections
  infer_instance

end Compare

section PairMaps

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  {f : Y ⟶ X} {s : X ⟶ Spec (CommRingCat.of O)} {t : Y ⟶ Spec (CommRingCat.of O)}
  {M M' : _root_.SheafOfModules.{0} (formBaseRing s)}
  {N N' : _root_.SheafOfModules.{0} (formBaseRing t)}

private lemma over_naturality (h : f ≫ s = t) (b : M ⟶ (push f s t h).obj N)
    {U U' : X.Opens} {V V' : Y.Opens} (a : V ≤ f ⁻¹ᵁ U) (a' : V' ≤ f ⁻¹ᵁ U')
    (i : op U ⟶ op U') (k : op V ⟶ op V') :
    ((sectionsPresheaf s).obj M).map i ≫ overMap h b a' =
      overMap h b a ≫ ((sectionsPresheaf t).obj N).map k := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let u := (opensMap f.toLRSHom.toShHom).op.map i
  refine (congrArg (N.val.map (homOfLE a').op)
    (PresheafOfModules.naturality_apply b.val i x)).trans ?_
  exact (N.val.map_comp_apply u (homOfLE a').op _).symm.trans
    (N.val.map_comp_apply (homOfLE a).op k _)

private lemma over_comm (h : f ≫ s = t) (b : M ⟶ (push f s t h).obj N)
    (b' : M' ⟶ (push f s t h).obj N') (d : M ⟶ M') (e : N ⟶ N')
    (w : b ≫ (push f s t h).map e = d ≫ b') {U : X.Opens} {V : Y.Opens}
    (a : V ≤ f ⁻¹ᵁ U) :
    overMap h b a ≫ (sec t V).map e = (sec s U).map d ≫ overMap h b' a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (PresheafOfModules.naturality_apply e.val (homOfLE a).op (b.val.app (op U) x)).trans
    (congrArg (N'.val.map (homOfLE a).op) (congrArg (fun z => z.val.app (op U) x) w))

private lemma over_top (h : f ≫ s = t) (b : M ⟶ (push f s t h).obj N) {U : X.Opens} {V : Y.Opens}
    (a : V ≤ f ⁻¹ᵁ U) :
    restr s M U ≫ overMap h b a =
      (glob s).map b ≫ (pushSections f s t h).app N ≫ restr t N V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  exact (congrArg (N.val.map (homOfLE a).op)
    (PresheafOfModules.naturality_apply b.val i x)).trans
    (N.val.map_comp_apply ((opensMap f.toLRSHom.toShHom).op.map i) (homOfLE a).op _).symm

private def extLift (h : f ≫ s = t) (j : ℕ) :
    res[s,j].extend upN ⟶ (Z[push f s t h]).obj (res[t,j].extend upN) :=
  extendMap (lift_exists f s t h j).choose upN ≫
    (mapHomologicalComplexExtendIso (push f s t h) res[t,j] upN).hom

private lemma extLift_zero (h : f ≫ s = t) (j : ℕ) :
    (aug[s,j].f 0 ≫ (res[s,j].extendXIso upN (i := 0) (i' := 0) rfl).inv) ≫
        (extLift h j).f 0 =
      formsMap f s t h j ≫ (push f s t h).map
        (aug[t,j].f 0 ≫ (res[t,j].extendXIso upN (i := 0) (i' := 0) rfl).inv) := by
  unfold extLift
  erw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ upN (i := 0) (i' := 0) rfl,
    Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    (lift_exists f s t h j).choose_spec, Category.assoc]

end PairMaps

section Pairs

variable {X Y : SchFT} (f : Y ⟶ X)
local notation "V" i:arg => Subtype.val (OrderDual.ofDual i)

/-- A common index for restriction on X and Y. The second projection
gives a cover of Y with filtered indices through each point. -/
private def pairs (f : Y ⟶ X) := {q : Ix X.obj.obj × Ix Y.obj.obj //
  V q.2 ≤ f.hom.hom ⁻¹ᵁ V q.1}

private instance pairOrder : Preorder (pairs f) := inferInstanceAs (Preorder
  {q : Ix X.obj.obj × Ix Y.obj.obj // V q.2 ≤ f.hom.hom ⁻¹ᵁ V q.1})

private def fst : pairs f ⥤ Ix X.obj.obj where
  obj i := i.val.1
  map u := homOfLE (leOfHom u).1
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def snd : pairs f ⥤ Ix Y.obj.obj where
  obj i := i.val.2
  map u := homOfLE (leOfHom u).2
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private lemma sub_nat {a b : pairs f} (i : a ⟶ b) :
    (openRings X.obj).map ((fst f).map i) ≫ sub f.hom b.property =
      sub f.hom a.property ≫ (openRings Y.obj).map ((snd f).map i) := by
  apply ObjectProperty.hom_ext
  change X.obj.obj.presheaf.map (homOfLE (leOfHom ((fst f).map i))).op ≫
      f.hom.hom.appLE _ _ b.property =
    f.hom.hom.appLE _ _ a.property ≫ Y.obj.obj.presheaf.map (homOfLE (leOfHom ((snd f).map i))).op
  erw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  rfl

private def link : (fst f ⋙ openCharts X.obj) ⟶ (snd f ⋙ openCharts Y.obj) where
  app i := equiv.leftOp.inverse.map (sub f.hom i.property)
  naturality _ _ i := (equiv.leftOp.inverse.map_comp _ _).symm.trans
    ((congrArg equiv.leftOp.inverse.map (sub_nat f i)).trans (equiv.leftOp.inverse.map_comp _ _))

private lemma square (a : pairs f) :
    formsInclusion.map ((link f).app a).unop ≫ chartOpenMap X a.val.1 =
      chartOpenMap Y a.val.2 ≫ f := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  let i := (openRings X.obj).obj a.val.1
  let k := (openRings Y.obj).obj a.val.2
  let u := sub f.hom a.property
  have hi : IsAffineOpen (V a.val.1) := (OrderDual.ofDual a.val.1).property
  have hk : IsAffineOpen (V a.val.2) := (OrderDual.ofDual a.val.2).property
  change U.map (equiv.inverse.map u.op) ≫ (specIso i).hom ≫ hi.fromSpec =
    ((specIso k).hom ≫ hk.fromSpec) ≫ f.hom.hom
  erw [← Category.assoc, specIso_hom_naturality, Category.assoc, Category.assoc]
  exact congrArg ((specIso k).hom ≫ ·) (IsAffineOpen.SpecMap_appLE_fromSpec
    f.hom.hom hi hk a.property)

variable (R : Type) [CommRing R]

private lemma pairs_filtered (x : (pullback strZ[Y.obj.obj] baseZ[R]).carrier) :
    IsFiltered {i : pairs f // x ∈ ((snd f ⋙ pulledBackOpens R Y.obj.obj).obj i).unop} := by
  let y := pullback.fst strZ[Y.obj.obj] baseZ[R] x
  have aux (U : X.obj.obj.Opens) (W : Y.obj.obj.Opens) (hu : f.hom.hom y ∈ U) (hw : y ∈ W) :
      ∃ i : pairs f, y ∈ V i.val.2 ∧ V i.val.1 ≤ U ∧ V i.val.2 ≤ W := by
    obtain ⟨_, ⟨A,hA,rfl⟩, hy, hle⟩ :=
      X.obj.obj.isBasis_affineOpens.exists_subset_of_mem_open (a := f.hom.hom y) hu U.isOpen
    obtain ⟨B,hB,hsub⟩ := pulledBack_neighborhood R Y.obj.obj x (W ⊓ f.hom.hom ⁻¹ᵁ A) ⟨hw,hy⟩
    exact ⟨⟨(OrderDual.toDual ⟨A,hA⟩,OrderDual.toDual B), hsub.trans inf_le_right⟩,
      hB, hle, hsub.trans inf_le_left⟩
  refine { nonempty := ?_, cocone_objs := ?_, cocone_maps := fun _ _ _ _ =>
    ⟨_, 𝟙 _, Subsingleton.elim _ _⟩ }
  · intro i k
    obtain ⟨l,hl,h₁,h₂⟩ := aux (V i.val.val.1 ⊓ V k.val.val.1)
      (V i.val.val.2 ⊓ V k.val.val.2)
      ⟨i.val.property i.property, k.val.property k.property⟩ ⟨i.property,k.property⟩
    exact ⟨⟨l,hl⟩, homOfLE ⟨h₁.trans inf_le_left,h₂.trans inf_le_left⟩,
      homOfLE ⟨h₁.trans inf_le_right,h₂.trans inf_le_right⟩, trivial⟩

  · obtain ⟨i,hi,-⟩ := aux ⊤ ⊤ trivial trivial
    exact ⟨⟨i,hi⟩⟩

variable (j : ℕ)

private def across (F : Cᵒᵖ ⥤ Mod R) :
    (pre[fst f,R]).obj (openCharts X.obj ⋙ F) ⟶ (pre[snd f,R]).obj (openCharts Y.obj ⋙ F) :=
  Functor.whiskerRight (link f) F

private def chartStep :
    (Z[pre[fst f,R]]).obj (chartDiagram R j X) ⟶
      (Z[pre[snd f,R]]).obj (chartDiagram R j Y) where
  f n := across f R ((chartRes R j).X n)
  comm' n m _ := NatTrans.ext (funext fun i =>
    ((chartRes R j).d n m).naturality ((link f).app i))

private lemma chartStep_cone :
    (Z[pre[fst f,R]]).map (chartCone R j X) ≫ chartStep f R j =
      (Cst[pairs f,R]).map (chartArrow R j f) ≫ (Z[pre[snd f,R]]).map (chartCone R j Y) := by
  apply hom_ext
  intro n
  apply NatTrans.ext
  funext i
  let F := (chartRes R j).X n
  let G := formsInclusion.op.ran.obj F
  let c := formsInclusion.op.ranCounit.app F
  let u := (link f).app i
  have h : G.map (formsInclusion.op.map u) ≫ c.app ((openCharts Y.obj).obj i.val.2) =
      c.app ((openCharts X.obj).obj i.val.1) ≫ F.map u := c.naturality u
  change (G.map (chartOpenMap X i.val.1).op ≫ c.app _) ≫ F.map u =
    G.map f.op ≫ G.map (chartOpenMap Y i.val.2).op ≫ c.app _
  erw [Category.assoc, ← h, ← Category.assoc, ← G.map_comp, ← Category.assoc, ← G.map_comp]
  exact congrArg (fun q => G.map q ≫ c.app _) (congrArg Quiver.Hom.op (square f i))

local notation "g[" B "]" => pullback.snd
  (specZIsTerminal.from (ObjectProperty.FullSubcategory.obj (ObjectProperty.FullSubcategory.obj B)))
  baseZ[R]
local notation "o[" B "]" => pulledBackOpens R
  (ObjectProperty.FullSubcategory.obj (ObjectProperty.FullSubcategory.obj B))

private def geoStep :
    (Z[pre[fst f,R]]).obj (geoDiagram g[X] o[X] j) ⟶
      (Z[pre[snd f,R]]).obj (geoDiagram g[Y] o[Y] j) where
  f n := {
    app := fun i => overMap (bc_base R f.hom) ((extLift (bc_base R f.hom) j).f n)
      (bc_le R f.hom i.property)
    naturality := fun _ _ u => over_naturality _ _ _ _
      ((o[X]).map ((fst f).map u)) ((o[Y]).map ((snd f).map u)) }
  comm' n m _ := NatTrans.ext (funext fun i => over_comm (bc_base R f.hom) _ _
    (res[g[X],j].extend upN |>.d n m) (res[g[Y],j].extend upN |>.d n m)
    ((extLift (bc_base R f.hom) j).comm n m) (bc_le R f.hom i.property))

private def sectionMap :
    hodgeTateFormsResolutionSections g[X] j ⟶ hodgeTateFormsResolutionSections g[Y] j :=
  onSections _ _ _ (bc_base R f.hom) j (lift_exists _ _ _ (bc_base R f.hom) j).choose

private lemma geoStep_cone :
    (Z[pre[fst f,R]]).map (geoCone g[X] o[X] j) ≫ geoStep f R j =
      (Cst[pairs f,R]).map (sectionMap f R j) ≫ (Z[pre[snd f,R]]).map (geoCone g[Y] o[Y] j) := by
  apply hom_ext
  intro n
  exact NatTrans.ext (funext fun i => over_top (bc_base R f.hom)
    ((extLift (bc_base R f.hom) j).f n) (bc_le R f.hom i.property))

private def formStep :
    (pre[fst f,R]).obj (affineOpenForms R X.obj.obj j) ⟶
      (pre[snd f,R]).obj (affineOpenForms R Y.obj.obj j) where
  app i := overMap (bc_base R f.hom) (formsMap _ _ _ (bc_base R f.hom) j)
    (bc_le R f.hom i.property)
  naturality _ _ u := over_naturality _ _ _ _ ((o[X]).map ((fst f).map u))
    ((o[Y]).map ((snd f).map u))

private lemma formStep_iso :
    formStep f R j ≫ (pre[snd f,R]).map (chartIso R j Y).inv =
      (pre[fst f,R]).map (chartIso R j X).inv ≫ across f R (chartForms R j) := by
  apply NatTrans.ext
  funext i
  let a := i.val.1
  let b := i.val.2
  let u := sub f.hom i.property
  let c := equiv.leftOp.counitIso
  let B := (openRings X.obj).obj a
  let D := (openRings Y.obj).obj b
  let F := row R j
  have h : F.map (equiv.functor.leftOp.map (equiv.leftOp.inverse.map u)) ≫ F.map (c.hom.app D) =
      F.map (c.hom.app B) ≫ F.map u :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (c.hom.naturality u)).trans (F.map_comp _ _))
  let e := (chartIso R j X).app a
  let d := (chartIso R j Y).app b
  change (formStep f R j).app i ≫ d.inv = e.inv ≫ (chartForms R j).map ((link f).app i)
  erw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  erw [← Category.assoc]
  change (F.map (c.hom.app B) ≫ (ringIso R X.obj j).hom.app a) ≫ (formStep f R j).app i =
    F.map (equiv.functor.leftOp.map (equiv.leftOp.inverse.map u)) ≫ F.map (c.hom.app D) ≫
      (ringIso R Y.obj j).hom.app b
  erw [← Category.assoc _ (F.map (c.hom.app D)), h, Category.assoc, Category.assoc,
    ringIso_nat R f.hom i.property j]
  rfl

private lemma geoStep_zero :
    (pre[fst f,R]).map ((toGeo R j X).f 0) ≫ (geoStep f R j).f 0 =
      formStep f R j ≫ (pre[snd f,R]).map ((toGeo R j Y).f 0) := by
  unfold toGeo
  erw [augZ_zero, augZ_zero]
  apply NatTrans.ext
  funext i
  exact (over_comm (bc_base R f.hom) (formsMap _ _ _ (bc_base R f.hom) j)
    ((extLift (bc_base R f.hom) j).f 0) _ _ (extLift_zero (bc_base R f.hom) j).symm
    (bc_le R f.hom i.property)).symm

private lemma toChart_zero (W : SchFT) :
    (toChart R j W).f 0 = (chartIso R j W).inv ≫
      (pre[openCharts W.obj,R]).map ((chartAug_exists R j).choose.f 0) :=
  single_zero (pre[openCharts W.obj,R]) (chartIso R j W).inv (chartAug_exists R j).choose

private lemma pasteTwo {D : Type*} [Category* D] {U₁ U₂ U₃ W₁ W₂ W₃ : D}
    {a : U₁ ⟶ U₂} {b : U₂ ⟶ U₃} {c : W₁ ⟶ W₂} {d : W₂ ⟶ W₃}
    {i : U₁ ⟶ W₁} {m : U₂ ⟶ W₂} {k : U₃ ⟶ W₃}
    (h : i ≫ c = a ≫ m) (w : m ≫ d = b ≫ k) :
    (a ≫ b) ≫ k = i ≫ c ≫ d := by
  rw [Category.assoc, ← w, ← Category.assoc, ← h, Category.assoc]

private lemma chartStep_zero :
    (pre[fst f,R]).map ((toChart R j X).f 0) ≫ (chartStep f R j).f 0 =
      formStep f R j ≫ (pre[snd f,R]).map ((toChart R j Y).f 0) := by
  let u : chartForms R j ⟶ (chartRes R j).X 0 := (chartAug_exists R j).choose.f 0
  have h :
      across f R (chartForms R j) ≫ (pre[snd f ⋙ openCharts Y.obj,R]).map u =
        (pre[fst f ⋙ openCharts X.obj,R]).map u ≫ across f R ((chartRes R j).X 0) :=
    NatTrans.ext (funext fun i => (u.naturality ((link f).app i)))
  have hx := (congrArg (pre[fst f,R]).map (toChart_zero R j X)).trans
    ((pre[fst f,R]).map_comp _ _)
  have hy := (congrArg (pre[snd f,R]).map (toChart_zero R j Y)).trans
    ((pre[snd f,R]).map_comp _ _)
  exact (congrArg (· ≫ (chartStep f R j).f 0) hx).trans
    ((pasteTwo (formStep_iso f R j) h).trans (congrArg (formStep f R j ≫ ·) hy.symm))

local notation "A" => Functor.mapHomologicalComplex (pre[fst f,R]) upZ
local notation "B" => Functor.mapHomologicalComplex (pre[snd f,R]) upZ

private lemma cmp_zero (W : SchFT) :
    (toGeo R j W).f 0 ≫ (cmp R j W).f 0 = (toChart R j W).f 0 :=
  congrArg (fun z => z.f 0) (compare_exists R j W).choose_spec

private lemma paste {D : Type*} [Category* D] {U U₂ W A₁ A₂ A₃ : D}
    {a : U ⟶ U₂} {b : U₂ ⟶ W} {c : U ⟶ W}
    {d : A₁ ⟶ A₂} {e : A₂ ⟶ A₃} {k : A₁ ⟶ A₃}
    {i : U ⟶ A₁} {m : U₂ ⟶ A₂} {n : W ⟶ A₃}
    (h : a ≫ b = c) (h' : d ≫ e = k) (w : a ≫ m = i ≫ d) (w' : c ≫ n = i ≫ k) :
    a ≫ b ≫ n = a ≫ m ≫ e := by
  rw [← Category.assoc, h, w', ← h', ← Category.assoc, ← w, Category.assoc]

/-- The comparisons between resolutions are choices. After precomposition
with the source augmentation both composites agree by the symbol computation.
The augmentation becomes invertible in the derived category. -/
private lemma step_comm :
    Q.map ((A).map (cmp R j X) ≫ chartStep f R j) =
      Q.map (geoStep f R j ≫ (B).map (cmp R j Y)) := by
  have := toGeo_quasi R j X
  have := quasiIso_map_of_preservesHomology (toGeo R j X) (pre[fst f,R])
  apply (cancel_epi (Q.map ((A).map (toGeo R j X)))).mp
  rw [← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  apply hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    let F := pre[fst f,R]
    let G := pre[snd f,R]
    change F.map ((toGeo R j X).f 0) ≫ F.map ((cmp R j X).f 0) ≫ (chartStep f R j).f 0 =
      F.map ((toGeo R j X).f 0) ≫ (geoStep f R j).f 0 ≫ G.map ((cmp R j Y).f 0)
    exact paste ((F.map_comp _ _).symm.trans (congrArg F.map (cmp_zero R j X)))
      ((G.map_comp _ _).symm.trans (congrArg G.map (cmp_zero R j Y)))
      (geoStep_zero f R j) (chartStep_zero f R j)
  · exact ((pre[fst f,R]).map_isZero (isZero_single_obj_X upZ 0
      (affineOpenForms R X.obj.obj j) n hn)).eq_of_src _ _

/-- Descend the square on pairs to global sections. The geometric cone
on Y witnesses the acyclicity required to apply `detect` to the chart cone. -/
private lemma compare_nat :
    Q.map (sectionMap f R j) ≫ Q.map (compareSections R j Y) =
      Q.map (compareSections R j X) ≫ Q.map (chartArrow R j f) := by
  let a := geoCone g[Y] (snd f ⋙ o[Y]) j
  let b : (Cst[pairs f,R]).obj (chartAt R j Y) ⟶ (B).obj (chartDiagram R j Y) := (B).map (chartCone R j Y)
  let z := (B).map (cmp R j Y)
  let T := Cst[pairs f,R]
  have hz : QuasiIso z := by
    have := cmp_quasi R j Y
    exact quasiIso_map_of_preservesHomology _ (pre[snd f,R])
  have := compareQuasi R j Y
  have ha : IsIso (lift a) :=
    lift_iso (geoCone g[Y] (snd f ⋙ o[Y]) j)
      (fun n => geoLim _ _ (pairs_filtered f R) _)
  have hy : a ≫ z = T.map (compareSections R j Y) ≫ b :=
    ((B).map_comp _ _).symm.trans ((congrArg (B).map (compareCone R j Y)).trans ((B).map_comp _ _))
  have hx : (A).map (geoCone g[X] o[X] j) ≫ (A).map (cmp R j X) =
      T.map (compareSections R j X) ≫ (A).map (chartCone R j X) :=
    ((A).map_comp _ _).symm.trans ((congrArg (A).map (compareCone R j X)).trans ((A).map_comp _ _))
  rw [← Q.map_comp, ← Q.map_comp]
  refine detect a b (compareSections R j Y) z hz hy
    (CochainComplex.plus_mapHomologicalComplex_obj (pre[snd f,R]) (chartBelow R j Y))
    (geoBound g[Y] (snd f ⋙ o[Y]) j)
    (geoAcyclic g[Y] (snd f ⋙ o[Y]) (pairs_filtered f R) j) _ _ ?_
  have hg : (A).map (geoCone g[X] o[X] j) ≫ geoStep f R j = T.map (sectionMap f R j) ≫ a :=
    geoStep_cone f R j
  have ht : (A).map (chartCone R j X) ≫ chartStep f R j = T.map (chartArrow R j f) ≫ b :=
    chartStep_cone f R j
  let ax := (A).map (geoCone g[X] o[X] j)
  have h₁ : T.map (sectionMap f R j ≫ compareSections R j Y) ≫ b =
      ax ≫ geoStep f R j ≫ z := by
    exact (congrArg (· ≫ b) (T.map_comp _ _)).trans (pasteTwo hg hy)
  have h₂ : T.map (compareSections R j X ≫ chartArrow R j f) ≫ b =
      ax ≫ (A).map (cmp R j X) ≫ chartStep f R j := by
    exact (congrArg (· ≫ b) (T.map_comp _ _)).trans (pasteTwo hx ht)
  exact (congrArg Q.map h₁).trans ((Q.map_comp ax _).trans
    ((congrArg (Q.map ax ≫ ·) (step_comm f R j).symm).trans
      ((Q.map_comp ax _).symm.trans (congrArg Q.map h₂.symm))))

end Pairs

section ChartRow
variable (p : Nat.Primes) (n : ℕ) [NeZero n] (i j : ℕ)
local notation "O" => localCycl p n
local notation "H" => DerivedCategory.homologyFunctor (Mod (localCycl p n)) (i : ℤ)

private def rowComparison (hn : n = p.val) :
    rows p n i j ≅ (chartAll O j).homology (i : ℤ) := by
  let J : CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor _ 0).obj (chartForms O j)) :=
    ⟨chartRes O j, chartBound O j, chartInj O j, (chartAug_exists O j).choose,
      (chartAug_exists O j).choose_spec⟩
  let e := (Plus.singleFunctor _ 0).mapIso (affineFormsIso p n hn j).some
  let u := Plus.ι.mapIso ((chartRan O).rightDerivedFunctorPlus.mapIso e) ≪≫
    (chartRan O).rightDerivedFunctorPlusInjectiveResolutionIso _ J
  exact (DerivedCategory.homologyFunctor _ (i : ℤ)).mapIso u ≪≫
    (homologyFunctorFactors _ _).app (chartAll O j)

private def chartEval (X : SchFT) :
    (H).obj (Q.obj (chartAt O j X)) ≅ ((chartAll O j).homology (i : ℤ)).obj (op X) :=
  (homologyFunctorFactors _ _).app (chartAt O j X) ≪≫
    ((chartAll O j).sc (i : ℤ)).mapHomologyIso ((evaluation _ _).obj (op X))

private lemma chartEval_nat {X Y : SchFT} (f : Y ⟶ X) :
    (H).map (Q.map (chartArrow O j f)) ≫ (chartEval p n i j Y).hom =
      (chartEval p n i j X).hom ≫ ((chartAll O j).homology (i : ℤ)).map f.op := by
  let D := (chartAll O j).sc (i : ℤ)
  let ev := evaluation SchFTᵒᵖ (Mod O)
  have hw : ShortComplex.homologyMap (D.mapNatTrans (ev.map f.op)) ≫
      (D.mapHomologyIso (ev.obj (op Y))).hom =
    (D.mapHomologyIso (ev.obj (op X))).hom ≫ (ev.map f.op).app D.homology := by
    rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  unfold chartEval
  erw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, homologyFunctorFactors_hom_naturality,
    Category.assoc, Category.assoc]
  exact congrArg ((homologyFunctorFactors _ _).hom.app (chartAt O j X) ≫ ·) hw

private def plainIso (hn : n = p.val) (X : SchFT) :
    (rows p n i j).obj (op X) ≅
      (H).obj (Q.obj (hodgeTateFormsResolutionSections strO[X.obj.obj,O] j)) :=
  have := compareQuasi O j X
  (rowComparison p n i j hn).app (op X) ≪≫ (chartEval p n i j X).symm ≪≫
    (H).mapIso (asIso (Q.map (compareSections O j X))).symm

private lemma flipSquare {D : Type*} [Category* D] {A B C₁ C₂ : D}
    {e : A ≅ C₁} {d : B ≅ C₂} {u : A ⟶ B} {v : C₁ ⟶ C₂}
    (h : u ≫ d.hom = e.hom ≫ v) : v ≫ d.inv = e.inv ≫ u := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma plain_nat (hn : n = p.val) {X Y : SchFT} (f : Y ⟶ X) :
    (rows p n i j).map f.op ≫ (plainIso p n i j hn Y).hom =
      (plainIso p n i j hn X).hom ≫ (H).map (Q.map (sectionMap f O j)) := by
  have := compareQuasi O j X
  have := compareQuasi O j Y
  have h := chartEval_nat p n i j f
  have e := (rowComparison p n i j hn).hom.naturality f.op
  let x := (H).mapIso (asIso (Q.map (compareSections O j X)))
  let y := (H).mapIso (asIso (Q.map (compareSections O j Y)))
  have hr : (H).map (Q.map (sectionMap f O j)) ≫ y.hom =
      x.hom ≫ (H).map (Q.map (chartArrow O j f)) :=
    ((H).map_comp _ _).symm.trans ((congrArg (H).map (compare_nat f O j)).trans
      ((H).map_comp _ _))
  unfold plainIso
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, e, Category.assoc]
  exact congrArg ((rowComparison p n i j hn).hom.app (op X) ≫ ·)
    ((pasteTwo (flipSquare h) (flipSquare hr)).symm.trans (Category.assoc _ _ _))

end ChartRow

section Functoriality

variable (R : Type) [CommRing R] (j : ℕ)

private lemma section_id (X : SchFT) :
    Q.map (sectionMap (𝟙 X) R j) = 𝟙 _ := by
  have := compareQuasi R j X
  have h : chartArrow R j (𝟙 X) = 𝟙 _ :=
    hom_ext _ _ fun n => ((chartAll R j).X n).map_id _
  apply (cancel_mono (Q.map (compareSections R j X))).mp
  rw [compare_nat, h, Q.map_id, Category.comp_id, Category.id_comp]

private lemma section_comp {X Y W : SchFT} (f : Y ⟶ X) (k : W ⟶ Y) :
    Q.map (sectionMap (k ≫ f) R j) =
      Q.map (sectionMap f R j) ≫ Q.map (sectionMap k R j) := by
  have := compareQuasi R j W
  have h : chartArrow R j (k ≫ f) = chartArrow R j f ≫ chartArrow R j k :=
    hom_ext _ _ fun n => ((chartAll R j).X n).map_comp f.op k.op
  apply (cancel_mono (Q.map (compareSections R j W))).mp
  rw [compare_nat, h, Q.map_comp, Category.assoc, compare_nat, ← Category.assoc
    (Q.map (sectionMap f R j)), compare_nat, Category.assoc]

private def tensor (D : Mod R) : Mod R ⥤ Mod R where
  obj M := ModuleCat.of R (M ⊗[R] D)
  map u := ModuleCat.ofHom (TensorProduct.map u.hom (LinearMap.id : D →ₗ[R] D))
  map_id _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rfl

private def trivialize {D : Mod R} (e : D ≃ₗ[R] R) (M : Mod R) : M ≅ (tensor R D).obj M :=
  ((TensorProduct.congr (LinearEquiv.refl R M) e).trans (TensorProduct.rid R M)).toModuleIso.symm

private lemma trivialize_nat {D : Mod R} (e : D ≃ₗ[R] R) {M N : Mod R} (u : M ⟶ N) :
    u ≫ (trivialize R e N).hom = (trivialize R e M).hom ≫ (tensor R D).map u := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => rfl

end Functoriality

private theorem twist_basis (p : Nat.Primes) (n : ℕ) [NeZero n] (j : ℕ) :
    Nonempty ((L[p,n,j] : Type) ≃ₗ[localCycl p n] localCycl p n) := by
  let O := localCycl p n
  cases j with
  | zero => exact ⟨LinearEquiv.refl O O⟩
  | succ j =>
    let b := (conormalLine_basis p n).choose.dualBasis
    let e := b.equivFun.trans (LinearEquiv.funUnique Unit O O)
    exact ⟨(PiTensorProduct.congr (fun _ : Fin (j+1) => e)).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin (j+1)) O).toLinearEquiv⟩

end FormsPullback

open FormsPullback DerivedCategory SpectralConstruction
local notation "Mod" R:arg => (ModuleCat R : Type 1)

section SecondPage

variable (p : Nat.Primes) (n : ℕ) [NeZero n]
local notation "O" => localCycl p n

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Geometric pullback of the
second page along a morphism of smooth finite-type schemes. The negative
conormal power is unchanged. -/
public def formsPull {X Y : SchFT} (f : Y ⟶ X) (i j : ℕ) :
    hodgeTateTerm p n X.obj.obj i j ⟶ hodgeTateTerm p n Y.obj.obj i j :=
  (tensor O L[p,n,j]).map ((DerivedCategory.homologyFunctor (Mod O) (i : ℤ)).map
    (Q.map (sectionMap f O j)))

/-- The map in every cohomological degree comes from a single lift of the
geometric map on differential forms to the fixed resolutions. -/
public theorem formsPull_spec {X Y : SchFT} (f : Y ⟶ X) (j : ℕ) :
    let s := strO[X.obj.obj,O]
    let t := strO[Y.obj.obj,O]
    let fO := pullback.map strZ[Y.obj.obj] baseZ[O] strZ[X.obj.obj] baseZ[O]
      f.hom.hom (𝟙 _) (𝟙 _) (by simp only [Category.comp_id]; exact specZIsTerminal.hom_ext _ _)
      (by simp only [Category.comp_id, Category.id_comp])
    ∃ (w : fO ≫ s = t ≫ 𝟙 _)
      (v : hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j),
      IsFormsResolutionPullback fO s t w j v ∧
      ∀ i : ℕ,
        let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)
        formsPull p n f i j = ModuleCat.ofHom (TensorProduct.map
            (H.map (DerivedCategory.Q.map v)).hom
            (LinearMap.id : L[p,n,j] →ₗ[O] L[p,n,j])) := by
  intro s t fO
  exact ⟨(bc_base O f.hom).trans (Category.comp_id t).symm, sectionMap f O j,
    lift_spec _ _ _ (bc_base O f.hom) j, fun _ => rfl⟩

/-- The identity acts trivially on the twisted cohomology of forms. -/
public theorem formsPull_id (X : SchFT) (i j : ℕ) :
    formsPull p n (𝟙 X) i j = 𝟙 _ := by
  unfold formsPull
  erw [section_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Pullback of twisted forms reverses composition. -/
public theorem formsPull_comp {X Y W : SchFT} (f : Y ⟶ X) (k : W ⟶ Y) (i j : ℕ) :
    formsPull p n (k ≫ f) i j = formsPull p n f i j ≫ formsPull p n k i j := by
  unfold formsPull
  erw [section_comp, Functor.map_comp, Functor.map_comp]
  rfl

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Twisted geometric second
page as a contravariant diagram. -/
@[expose] public def formsDiagram (i j : ℕ) : SchFTᵒᵖ ⥤ Mod O where
  obj X := hodgeTateTerm p n X.unop.obj.obj i j
  map f := formsPull p n f.unop i j
  map_id X := formsPull_id p n X.unop i j
  map_comp f k := formsPull_comp p n f.unop k.unop i j

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Chart-row comparison with
one trivialization of the conormal power for all schemes. -/
public def rowIso (hn : n = p.val) (i j : ℕ) (X : SchFT) :
    (rows p n i j).obj (op X) ≅ hodgeTateTerm p n X.obj.obj i j :=
  plainIso p n i j hn X ≪≫ trivialize O (D := L[p,n,j]) (twist_basis p n j).some _

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The comparison on the actual
chart rows intertwines their maps with geometric pullback. -/
public theorem chartRows_nat (hn : n = p.val) {X Y : SchFT} (f : Y ⟶ X) (i j : ℕ) :
    (rows p n i j).map f.op ≫ (rowIso p n hn i j Y).hom =
      (rowIso p n hn i j X).hom ≫ formsPull p n f i j := by
  exact (pasteTwo (plain_nat p n i j hn f)
    (trivialize_nat O (D := L[p,n,j]) (twist_basis p n j).some _)).symm

/-- The chart-row comparison as an isomorphism of diagrams. -/
public def formsDiagramIso (hn : n = p.val) (i j : ℕ) :
    rows p n i j ≅ formsDiagram p n i j :=
  NatIso.ofComponents (fun X => rowIso p n hn i j X.unop)
    (fun f => chartRows_nat p n hn f.unop i j)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The chart rows and their
isomorphisms satisfy the forms clause of `hodgeTate_spectralSequence_site_natural`
with one and the same lift in every cohomological degree. -/
public theorem formsPull_clause (hn : n = p.val) :
    let P := rows p n
    let a := rowIso p n hn
    (∀ (X Y : SchFT) (f : Y ⟶ X) (j : ℕ),
        let s := strO[X.obj.obj,O]
        let t := strO[Y.obj.obj,O]
        let fO := pullback.map strZ[Y.obj.obj] baseZ[O] strZ[X.obj.obj] baseZ[O]
          f.hom.hom (𝟙 _) (𝟙 _) (by simp only [Category.comp_id]; exact specZIsTerminal.hom_ext _ _)
          (by simp only [Category.comp_id, Category.id_comp])
        ∃ (w : fO ≫ s = t ≫ 𝟙 _)
          (v : hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j),
          IsFormsResolutionPullback fO s t w j v ∧
          ∀ i : ℕ,
            let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)
            (P i j).map f.op ≫ (a i j Y).hom =
              (a i j X).hom ≫ ModuleCat.ofHom (TensorProduct.map
                (H.map (DerivedCategory.Q.map v)).hom
                (LinearMap.id : L[p,n,j] →ₗ[O] L[p,n,j]))) := by
  intro P a X Y f j s t fO
  obtain ⟨w, v, hv, e⟩ := formsPull_spec p n f j
  exact ⟨w, v, hv, fun i => (chartRows_nat p n hn f i j).trans
    (congrArg ((rowIso p n hn i j X).hom ≫ ·) (e i))⟩

end SecondPage

end Masullo.ADII.Hab.PrimePower
