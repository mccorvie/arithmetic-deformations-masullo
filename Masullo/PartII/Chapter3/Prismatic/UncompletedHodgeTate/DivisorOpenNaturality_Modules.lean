module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralNaturality_Forms
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Pullback
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction
import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPullbackLeftExact
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.AlgebraicGeometry.DeRham.DerivedDirectImage
import StacksFrontier.AlgebraicGeometry.DeRham.FormsPushforwardComp
import StacksFrontier.AlgebraicGeometry.DeRham.PullbackComplexDegreewise
import StacksFrontier.AlgebraicGeometry.DeRham.FormsDirectImageComparisonSections
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Pullback of relative differential forms over a fixed affine base

Complete, Part II, §II.3.1.3, p. 176. For a morphism `f` of schemes over `Spec O`, the map from the
inverse image of the structure sheaf of the base to its direct image along `f` is an isomorphism on
stalks. So direct image of modules over these sheaves preserves injectives, and the geometric
pullback of relative forms lifts to the chosen injective resolutions.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADIV.Interpolation
open Masullo.ADII.Hab.PrimePower
open RingedSpaceModuleAdjunction
open scoped TensorProduct AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.embeddingUpNat
local notation "res[" s "," j "]" => Exists.choose (formResolution s (hodgeTateFormsInDegreeZero s j))
local notation "aug[" s "," j "]" =>
  Exists.choose (And.right (Exists.choose_spec (formResolution s (hodgeTateFormsInDegreeZero s j))))

section FormsIso

open AlgebraicGeometry.Scheme.Hom

-- Degreewise argument from StacksFrontier's DeRham.PullbackIsomorphism.
private theorem isIso_formsPushforward_app {Y X S : Scheme.{0}} (f : Y ⟶ X) [IsIso f]
    (p : X ⟶ S) (q : Y ⟶ S) (w : f ≫ p = q ≫ 𝟙 S) (j : ℕ) :
    IsIso ((f.deRhamFormsPushforwardHom p q (𝟙 S) w).app (j : ℤ)) := by
  have hm := isIso_relativeDifferentialFormsMap_of_etale f p q (𝟙 S) w (j : ℤ)
  have hu : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (relativeDifferentialForms p (j : ℤ))) := inferInstance
  have he := ((modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).homEquiv_unit _ _ _).symm.trans
    (homEquiv_relativeDifferentialFormsMap f p q (𝟙 S) w (j : ℤ))
  rw [← he]
  exact IsIso.comp_isIso' hu (Functor.map_isIso (Scheme.Modules.pushforward f)
    (relativeDifferentialFormsMap f p q (𝟙 S) w (j : ℤ)))

end FormsIso

section Coefficients

local notation "Adj[" f "]" => TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f
variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

@[reducible] private def baseMap {U V : Scheme.{0}} (g : U ⟶ V) := g.base
@[reducible] private def ringsMap {U V : Scheme.{0}} (g : U ⟶ V) := g.c
@[reducible] private def asRinged (U : Scheme.{0}) := U.toRingedSpace

local notation "S" => Spec (CommRingCat.of O)
local notation "A[" g "]" => Functor.obj (TopCat.Sheaf.pullback CommRingCat (baseMap g)) (SheafedSpace.sheaf (asRinged S))
local notation "η[" g "]" => NatTrans.app (Adjunction.unit Adj[baseMap g]) (SheafedSpace.sheaf (asRinged S))
local notation "φ[" g "]" => Equiv.symm (Adjunction.homEquiv Adj[baseMap g] (SheafedSpace.sheaf (asRinged S)) _)
  (ObjectProperty.homMk (ringsMap g))

private def coeffMap (h : f ≫ s = t) :
    A[s] ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj A[t] := by
  subst t
  exact ((Adj[s.base]).homEquiv _ _).symm η[f ≫ s]

private theorem coeff_unit :
    (Adj[s.base]).homEquiv _ _ (coeffMap f s (f ≫ s) rfl) = η[f ≫ s] :=
  Equiv.apply_symm_apply ((Adj[s.base]).homEquiv _ _) _

private theorem coeff_structure (h : f ≫ s = t) :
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

private theorem coeff_stalk (h : f ≫ s = t) (y : (Space[t]).carrier) :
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

/-- Paper: Complete §II.3.1.3, p. 176. Direct image of modules over the coefficient sheaves inverse image of the base, along a
morphism of schemes over the base. -/
def basePush (h : f ≫ s = t) :
    _root_.SheafOfModules.{0} (formBaseRing t) ⥤ _root_.SheafOfModules.{0} (formBaseRing s) :=
  modulePushforward (coeffHom f s t h)

/-- Paper: Complete §II.3.1.3, p. 176. Direct image is additive. -/
instance instBasePushAdditive (h : f ≫ s = t) : (basePush f s t h).Additive := ⟨by intros; rfl⟩

/-- Paper: Complete §II.3.1.3, p. 176. Direct image preserves injectives: on stalks the map of coefficient sheaves is an
isomorphism. -/
instance instBasePushInjectives (h : f ≫ s = t) : (basePush f s t h).PreservesInjectiveObjects := by
  let m := coeffHom f s t h
  have hm : (modulePullback m).PreservesMonomorphisms :=
    preservesMonomorphisms_modulePullback_of_isIso_stalkRingMap m fun y =>
      Stacks.RingedSpace.isIso_stalkRingMap_of_isIso_stalkMap m y (coeff_stalk f s t h y)
  exact @Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    _ _ _ _ _ _ (modulePullbackPushforwardAdjunction m) hm

private theorem coeff_top (h : f ≫ s = t) (r : O) :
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

/-- Paper: Complete §II.3.1.3, p. 176. Global sections, with the action of the base ring. -/
@[expose] def baseSections (s : X ⟶ Spec (CommRingCat.of O)) :=
  _root_.SheafOfModules.evaluation.{0} (formBaseRing s) (op ⊤) ⋙
    ModuleCat.restrictScalars (HodgeTateSpectral.globalAction s)

/-- Paper: Complete §II.3.1.3, p. 176. Global sections are additive. -/
instance instBaseSectionsAdditive : (baseSections s).Additive := ⟨by intros; rfl⟩

private def mkLinear {R : Type} [Ring R] {M N : ModuleCat.{0} R} (l : M →ₗ[R] N) : M ⟶ N :=
  ModuleCat.ofHom l

private theorem smul_eq {R M : Type} [SMul R M] {a b : R} (e : a = b) (x : M) : a • x = b • x :=
  congrArg (· • x) e

/-- Paper: Complete §II.3.1.3, p. 176. Global sections of a direct image. -/
def basePushSections (h : f ≫ s = t) : basePush f s t h ⋙ baseSections s ⟶ baseSections t where
  app M := mkLinear
    { toFun := fun x => x
      map_add' := by intros; rfl
      map_smul' := fun r x =>
        smul_eq (R := (formBaseRing t).obj.obj (op ⊤)) (M := M.val.obj (op ⊤))
          (coeff_top f s t h r) x }
  naturality := by intros; rfl

/-- Paper: Complete §II.3.1.3, p. 176. Sections of the direct image are sections on the
inverse image open. -/
theorem basePush_obj_sections (h : f ≫ s = t) (M : _root_.SheafOfModules.{0} (formBaseRing t))
    (U : X.Opens) :
    ↥(((basePush f s t h).obj M).val.obj (op U)) = ↥(M.val.obj (op (f ⁻¹ᵁ U))) := by rfl

/-- Paper: Complete §II.3.1.3, p. 176. On global sections the comparison is the identity
under the identification with sections over the inverse image. -/
theorem basePushSections_apply (h : f ≫ s = t) (M : _root_.SheafOfModules.{0} (formBaseRing t))
    (x : (baseSections s).obj ((basePush f s t h).obj M)) :
    (basePushSections f s t h).app M x = cast (basePush_obj_sections f s t h M ⊤) x := by rfl

/-- Paper: Complete §II.3.1.3, p. 176. The sheaf of relative differential forms of degree `j`. -/
@[expose] def relForms (s : X ⟶ S) (j : ℕ) : _root_.SheafOfModules.{0} (formBaseRing s) :=
  (_root_.Masullo.ADIV.relativeDeRhamComplex s).X j

/-- Paper: Complete §II.3.1.3, p. 176. The geometric pullback of relative differential forms. -/
def relFormsMap (h : f ≫ s = t) (j : ℕ) : relForms s j ⟶ (basePush f s t h).obj (relForms t j) := by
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

private theorem descend {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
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
  Functor.obj (Functor.mapHomologicalComplex (basePush f s t h) (ComplexShape.up ℕ)) res[t,j]

/-- Paper: Complete §II.3.1.3, p. 176. The pullback of forms lifts to the chosen injective resolutions. -/
theorem relForms_lift (h : f ≫ s = t) (j : ℕ) :
    ∃ v : res[s,j] ⟶ toRes[h,j],
      aug[s,j].f 0 ≫ v.f 0 = relFormsMap f s t h j ≫ (basePush f s t h).map (aug[t,j].f 0) := by
  have ha := (formResolution s (hodgeTateFormsInDegreeZero s j)).choose_spec.2.choose_spec
  exact @descend _ _ _ _ _ _ (basePush f s t h) _ _ (relForms s j) (relForms t j) _ _ aug[s,j] ha aug[t,j]
    (formResolution t (hodgeTateFormsInDegreeZero t j)).choose_spec.1 (relFormsMap f s t h j)

/-- Paper: Complete §II.3.1.3, p. 176. The effect of a lift on global sections of the chosen resolutions. -/
def liftSections (h : f ≫ s = t) (j : ℕ) (b : res[s,j] ⟶ toRes[h,j]) :
    hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j :=
  ((baseSections s).mapHomologicalComplex _).map (extendMap b upN ≫
    (mapHomologicalComplexExtendIso (basePush f s t h) res[t,j] upN).hom) ≫
      ((basePushSections f s t h).mapHomologicalComplex _).app (res[t,j].extend upN)

private theorem onSections_apply (h : f ≫ s = t) (j : ℕ) (b : res[s,j] ⟶ toRes[h,j])
    (k : ℕ) (x : (res[s,j].X k).val.obj (op ⊤)) :
    let a := res[s,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
    let a' := res[t,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
    a'.hom.val.app (op ⊤) ((liftSections f s t h j b).f (k : ℤ) (a.inv.val.app (op ⊤) x)) =
      ((b.f k).val.app (op ⊤)) x := by
  intro a a'
  let v := extendMap b upN ≫ (mapHomologicalComplexExtendIso (basePush f s t h) res[t,j] upN).hom
  have he : a.inv ≫ v.f (k : ℤ) ≫ (basePush f s t h).map a'.hom = b.f k := by
    dsimp only [v, a, a']
    rw [extendMap_mapHomologicalComplexExtendIso_f (basePush f s t h) res[t,j] b upN
      (i := k) (i' := (k : ℤ)) rfl,
      Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (basePush f s t h).map_id]
    erw [Category.comp_id, Iso.inv_hom_id_assoc]
  exact congrArg (fun u => u.val.app (op ⊤) x) he

/-- Paper: Complete §II.3.1.3, p. 176. The chosen lift satisfies the geometric condition `IsFormsResolutionPullback`. -/
theorem liftSections_spec (h : f ≫ s = t) (j : ℕ) :
    IsFormsResolutionPullback f s t (h.trans (Category.comp_id t).symm) j
      (liftSections f s t h j (relForms_lift f s t h j).choose) := by
  let b := (relForms_lift f s t h j).choose
  let F := _root_.SheafOfModules.forget.{0} (formBaseRing s) ⋙
    PresheafOfModules.toPresheaf (formBaseRing s).obj
  refine ⟨(F.mapHomologicalComplex _).map b, ?_, ?_⟩
  · intro U x
    exact congrArg (fun u => u.val.app U x) (relForms_lift f s t h j).choose_spec
  · intro k x a a'
    have he := onSections_apply f s t h j b k x
    have hid := ConcreteCategory.congr_hom
      ((res[t,j].X k).val.map_id (op ⊤)) (((b.f k).val.app (op ⊤)) x)
    exact (hid.symm.trans (congrArg ((res[t,j].X k).val.map (𝟙 (op ⊤))) he.symm))

end Lifts

open HodgeTateSpectral Stacks.AlgebraicGeometry.AffineOpenDeRham

section Presheaf
variable {C : Type} [CommRing C] {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of C))

private theorem scalar_sections (U : Y.Opens) (j : ℕ) (r : C)
    (x : ((HodgeTateSpectral.sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U)) :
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

/-- Paper: Complete §II.3.1.3, p. 176. The form `t dv₁ ∧ ⋯ ∧ dvⱼ` on an affine open. -/
def openSymbol {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ)
    (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)) :
    ((HodgeTateSpectral.sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U) :=
  (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).inv
    (t • exteriorPower.ιMulti Γ(Y,U) j (fun i => CommRingCat.KaehlerDifferential.d (v i)))

/-- Paper: Complete §II.3.1.3, p. 176. Forms on an affine open are the exterior power of the Kähler differentials. -/
theorem openSymbol_equiv {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ) :
    let φ := g.appLE ⊤ U (fun _ _ => trivial)
    letI := Module.compHom (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ))
      ((Scheme.ΓSpecIso _).inv ≫ φ).hom
    ∃ E : (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ)) ≃ₗ[C]
      ((HodgeTateSpectral.sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U),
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

end Presheaf

section Restrict
variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete §II.3.1.3, p. 176. Sections over an open subset, with the action of the base ring. -/
@[expose] def openSections (s : X ⟶ Spec (CommRingCat.of O)) (U : X.Opens) :=
  HodgeTateSpectral.sectionsPresheaf s ⋙ (evaluation _ _).obj (op U)

private theorem act (h : f ≫ s = t) (U : X.Opens) (r : O) :
    ((coeffMap f s t h).hom.app (op U))
      ((formBaseRing s).obj.map (homOfLE (le_top : U ≤ ⊤)).op (globalAction s r)) =
    (formBaseRing t).obj.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op (globalAction t r) := by
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  exact (ConcreteCategory.congr_hom ((coeffMap f s t h).hom.naturality i)
    (globalAction s r)).trans (congrArg ((formBaseRing t).obj.map
      (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op) (coeff_top f s t h r))

variable {s t f} {M : _root_.SheafOfModules.{0} (formBaseRing s)}
  {N : _root_.SheafOfModules.{0} (formBaseRing t)}

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of sections over `U` followed by restriction to an open `V ⊆ f⁻¹U`. -/
def overMap (h : f ≫ s = t) (b : M ⟶ (basePush f s t h).obj N)
    {U : X.Opens} {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) :
    (openSections s U).obj M ⟶ (openSections t V).obj N :=
  (mkLinear (M := (openSections s U).obj M) (N := (openSections t (f ⁻¹ᵁ U)).obj N)
    { toFun := fun x => b.val.app (op U) x
      map_add' := fun x y => map_add (b.val.app (op U)).hom x y
      map_smul' := fun r x =>
        ((b.val.app (op U)).hom.map_smul
          ((formBaseRing s).obj.map (homOfLE (le_top : U ≤ ⊤)).op (globalAction s r)) x).trans
          (smul_eq (R := (formBaseRing t).obj.obj (op (f ⁻¹ᵁ U)))
            (M := N.val.obj (op (f ⁻¹ᵁ U))) (act f s t h U r) _) }) ≫
    ((HodgeTateSpectral.sectionsPresheaf t).obj N).map (homOfLE i).op

open Stacks.AlgebraicGeometry.AffineOpenDeRham

/-- Paper: Complete §II.3.1.3, p. 176. Geometric pullback of the form `t dv₁ ∧ ⋯ ∧ dvⱼ`. -/
theorem overMap_symbol (h : f ≫ s = t)
    {U : X.Opens} {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (j : ℕ) (r : Γ(X,U)) (v : Fin j → Γ(X,U)) :
    overMap h (relFormsMap f s t h j) i (openSymbol s hu j r v) =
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

section PairMaps

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  {f : Y ⟶ X} {s : X ⟶ Spec (CommRingCat.of O)} {t : Y ⟶ Spec (CommRingCat.of O)}
  {M M' : _root_.SheafOfModules.{0} (formBaseRing s)}
  {N N' : _root_.SheafOfModules.{0} (formBaseRing t)}

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of sections commutes with restriction to smaller open subsets. -/
theorem overMap_naturality (h : f ≫ s = t) (b : M ⟶ (basePush f s t h).obj N)
    {U U' : X.Opens} {V V' : Y.Opens} (a : V ≤ f ⁻¹ᵁ U) (a' : V' ≤ f ⁻¹ᵁ U')
    (i : op U ⟶ op U') (k : op V ⟶ op V') :
    ((HodgeTateSpectral.sectionsPresheaf s).obj M).map i ≫ overMap h b a' =
      overMap h b a ≫ ((HodgeTateSpectral.sectionsPresheaf t).obj N).map k := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let u := (opensMap f.toLRSHom.toShHom).op.map i
  refine (congrArg (N.val.map (homOfLE a').op)
    (PresheafOfModules.naturality_apply b.val i x)).trans ?_
  exact (N.val.map_comp_apply u (homOfLE a').op _).symm.trans
    (N.val.map_comp_apply (homOfLE a).op k _)

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of sections commutes with a compatible pair of maps of modules. -/
theorem overMap_comm (h : f ≫ s = t) (b : M ⟶ (basePush f s t h).obj N)
    (b' : M' ⟶ (basePush f s t h).obj N') (d : M ⟶ M') (e : N ⟶ N')
    (w : b ≫ (basePush f s t h).map e = d ≫ b') {U : X.Opens} {V : Y.Opens}
    (a : V ≤ f ⁻¹ᵁ U) :
    overMap h b a ≫ (openSections t V).map e = (openSections s U).map d ≫ overMap h b' a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (PresheafOfModules.naturality_apply e.val (homOfLE a).op (b.val.app (op U) x)).trans
    (congrArg (N'.val.map (homOfLE a).op) (congrArg (fun z => z.val.app (op U) x) w))

end PairMaps

section Functorial

variable {O : Type} [CommRing O] {W Y X : Scheme.{0}}
  (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))
  (r : W ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete §II.3.1.3, p. 176. Equal morphisms have equal pullbacks. -/
theorem overMap_relForms_congr {f f' : Y ⟶ X} (e : f = f') (h : f ≫ s = t) (h' : f' ≫ s = t)
    {U : X.Opens} {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) (i' : V ≤ f' ⁻¹ᵁ U) (j : ℕ) :
    overMap h (relFormsMap f s t h j) i = overMap h' (relFormsMap f' s t h' j) i' := by
  subst e
  rfl

/-- Paper: Complete §II.3.1.3, p. 176. Geometric pullback of forms is compatible with composition. -/
theorem overMap_relForms_comp (a : W ⟶ Y) (f : Y ⟶ X) (h : f ≫ s = t) (h' : a ≫ t = r)
    (h'' : (a ≫ f) ≫ s = r) {U : X.Opens} {V : Y.Opens} {T : W.Opens} (i : V ≤ f ⁻¹ᵁ U)
    (i' : T ≤ a ⁻¹ᵁ V) (i'' : T ≤ (a ≫ f) ⁻¹ᵁ U) (j : ℕ) :
    overMap h (relFormsMap f s t h j) i ≫ overMap h' (relFormsMap a t r h' j) i' =
      overMap h'' (relFormsMap (a ≫ f) s r h'' j) i'' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let wf := h.trans (Category.comp_id t).symm
  let wa := h'.trans (Category.comp_id r).symm
  let w := h''.trans (Category.comp_id r).symm
  have w' : (a ≫ f) ≫ s = r ≫ 𝟙 _ ≫ 𝟙 _ := h''.trans (by rw [Category.comp_id, Category.comp_id])
  let Pa := ((a.deRhamFormsPushforwardHom t r (𝟙 _) wa).app (j : ℤ)).val
  let y := ((f.deRhamFormsPushforwardHom s t (𝟙 _) wf).app (j : ℤ)).val.app (op U) x
  let N := (relForms r j).val
  have hc : Pa.app (op (f ⁻¹ᵁ U)) y =
      ((a ≫ f).deRhamFormsPushforwardHom s r (𝟙 _) w |>.app (j : ℤ)).val.app (op U) x := by
    refine (Scheme.Hom.deRhamFormsPushforwardHom_comp_apply a f s t r (𝟙 _) (𝟙 _) wf wa w' j
      (op U) x).trans (eq_of_heq ?_)
    exact Scheme.Hom.deRhamFormsPushforwardHom_apply_heq s rfl rfl (Category.comp_id _) w' w (j : ℤ)
      (op U) x
  let u := (opensMap a.toLRSHom.toShHom).op.map (homOfLE i).op
  refine (congrArg (N.map (homOfLE i').op)
    (PresheafOfModules.naturality_apply Pa (homOfLE i).op y)).trans ?_
  refine (N.map_comp_apply u (homOfLE i').op _).symm.trans ?_
  exact congrArg (N.map (homOfLE i'').op) hc

/-- Paper: Complete §II.3.1.3, p. 176. Pullback along the identity is restriction. -/
theorem overMap_relForms_id (h : 𝟙 X ≫ s = s) {U V : X.Opens} (i : V ≤ U) (j : ℕ) :
    overMap h (relFormsMap (𝟙 X) s s h j) (show V ≤ 𝟙 X ⁻¹ᵁ U from i) =
      ((HodgeTateSpectral.sectionsPresheaf s).obj (relForms s j)).map (homOfLE i).op := by
  let w := h.trans (Category.comp_id s).symm
  have h₂ : (𝟙 X ≫ 𝟙 X) ≫ s = s := by rw [Category.comp_id, h]
  let P := ((Scheme.Hom.deRhamFormsPushforwardHom (𝟙 X) s s (𝟙 _) w).app (j : ℤ)).val
  have hi (x : (relForms s j).val.obj (op U)) : P.app (op U) (P.app (op U) x) = P.app (op U) x := by
    have w' : (𝟙 X ≫ 𝟙 X) ≫ s = s ≫ 𝟙 _ ≫ 𝟙 _ :=
      h₂.trans (by rw [Category.comp_id, Category.comp_id])
    refine (Scheme.Hom.deRhamFormsPushforwardHom_comp_apply (𝟙 X) (𝟙 X) s s s (𝟙 _) (𝟙 _) w w w' j
      (op U) x).trans (eq_of_heq ?_)
    exact Scheme.Hom.deRhamFormsPushforwardHom_apply_heq s (Category.comp_id _) rfl
      (Category.comp_id _) w' w (j : ℤ) (op U) x
  have hb : Function.Injective (P.app (op U)) := by
    have := isIso_formsPushforward_app (𝟙 X) s s w j
    exact (ConcreteCategory.bijective_of_isIso (((_root_.SheafOfModules.toSheaf _).map
      ((Scheme.Hom.deRhamFormsPushforwardHom (𝟙 X) s s (𝟙 _) w).app (j : ℤ))).hom.app (op U))).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg ((relForms s j).val.map (homOfLE i).op) (hb (hi x))

/-- Paper: Complete §II.3.1.3, p. 176. Forms on an open subset in the image of an open immersion are
the forms on its inverse image. -/
theorem overMap_relForms_isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : f ≫ s = t) {U : X.Opens}
    {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) (hU : U ≤ f.opensRange) (hV : f ⁻¹ᵁ U ≤ V) (j : ℕ) :
    IsIso (overMap h (relFormsMap f s t h j) i) := by
  obtain rfl : V = f ⁻¹ᵁ U := le_antisymm i hV
  let w := h.trans (Category.comp_id t).symm
  have hb : Function.Bijective
      (((f.deRhamFormsPushforwardHom s t (𝟙 _) w).app (j : ℤ)).val.app (op U)) := by
    have h₁ := Scheme.Hom.bijective_relativeDifferentialFormsPullback_of_isOpenImmersion' f s t w
      (j : ℤ) U hU
    rw [← Scheme.Hom.homEquiv_relativeDifferentialFormsMap]
    exact h₁
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have he : (overMap h (relFormsMap f s t h j) i : _ → _) = fun x =>
      ((f.deRhamFormsPushforwardHom s t (𝟙 _) w).app (j : ℤ)).val.app (op U) x :=
    funext fun x => ConcreteCategory.congr_hom ((relForms t j).val.map_id (op (f ⁻¹ᵁ U))) _
  rw [he]
  exact hb

end Functorial

section Resolution

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete §II.3.1.3, p. 176. The injective resolution of the sheaf of forms used to
define the second page. -/
@[expose] def formsResolution (j : ℕ) :
    CochainComplex (_root_.SheafOfModules.{0} (formBaseRing s)) ℕ := res[s,j]

/-- Paper: Complete §II.3.1.3, p. 176. The terms of the resolution are injective. -/
theorem formsResolution_injective (j a : ℕ) : Injective ((formsResolution s j).X a) :=
  (formResolution s (hodgeTateFormsInDegreeZero s j)).choose_spec.1 a

/-- Paper: Complete §II.3.1.3, p. 176. The augmentation of the resolution of the sheaf of forms. -/
@[expose] def formsAugmentation (j : ℕ) :
    (CochainComplex.single₀ _).obj (relForms s j) ⟶ formsResolution s j := aug[s,j]

/-- Paper: Complete §II.3.1.3, p. 176. The augmentation is a resolution. -/
instance instFormsAugmentationQuasiIso (j : ℕ) : QuasiIso (formsAugmentation s j) :=
  (formResolution s (hodgeTateFormsInDegreeZero s j)).choose_spec.2.choose_spec

/-- Paper: Complete §II.3.1.3, p. 176. A lift of the pullback of forms to the resolutions. -/
def formsLift (h : f ≫ s = t) (j : ℕ) : formsResolution s j ⟶
    ((basePush f s t h).mapHomologicalComplex (.up ℕ)).obj (formsResolution t j) :=
  (relForms_lift f s t h j).choose

/-- Paper: Complete §II.3.1.3, p. 176. The lift extends the geometric pullback of forms. -/
theorem formsLift_zero (h : f ≫ s = t) (j : ℕ) :
    (formsAugmentation s j).f 0 ≫ (formsLift f s t h j).f 0 =
      relFormsMap f s t h j ≫ (basePush f s t h).map ((formsAugmentation t j).f 0) :=
  (relForms_lift f s t h j).choose_spec

/-- Paper: Complete §II.3.1.3, p. 176. Sections over an open subset are additive. -/
instance instOpenSectionsAdditive (U : X.Opens) : (openSections s U).Additive :=
  ⟨by intros; rfl⟩

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of sections of the resolutions over open subsets. -/
@[expose] def resolutionMap (h : f ≫ s = t) (j : ℕ) {U : X.Opens} {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) :
    ((openSections s U).mapHomologicalComplex (.up ℕ)).obj (formsResolution s j) ⟶
      ((openSections t V).mapHomologicalComplex (.up ℕ)).obj (formsResolution t j) where
  f a := overMap h ((formsLift f s t h j).f a) i
  comm' a b _ := overMap_comm h _ _ _ _ ((formsLift f s t h j).comm a b) i

private def topSections : baseSections s ≅ openSections s ⊤ :=
  NatIso.ofComponents (fun M => (ModuleCat.restrictScalars (globalAction s)).mapIso
    (ModuleCat.restrictScalarsId'App ((formBaseRing s).obj.map (𝟙 (op ⊤))).hom
      (by rw [(formBaseRing s).obj.map_id]; rfl) (M.val.obj (op ⊤))).symm)
    (fun _ => rfl)

private theorem topSections_lift (h : f ≫ s = t) {M : _root_.SheafOfModules.{0} (formBaseRing s)}
    {N : _root_.SheafOfModules.{0} (formBaseRing t)} (b : M ⟶ (basePush f s t h).obj N) :
    (baseSections s).map b ≫ (basePushSections f s t h).app N ≫ (topSections t).hom.app N =
      (topSections s).hom.app M ≫ overMap h b (show (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (ConcreteCategory.congr_hom (N.val.map_id (op ⊤)) (b.val.app (op ⊤) x)).symm

open HomologicalComplex

private def sectionsExtend (j : ℕ) : hodgeTateFormsResolutionSections s j ≅
    (((openSections s ⊤).mapHomologicalComplex (.up ℕ)).obj (formsResolution s j)).extend upN :=
  (mapHomologicalComplexExtendIso (baseSections s) (formsResolution s j) upN).symm ≪≫
    ((upN).extendFunctor _).mapIso
      ((NatIso.mapHomologicalComplex (topSections s) (.up ℕ)).app (formsResolution s j))

/-- Paper: Complete §II.3.1.3, p. 176. The geometric pullback on the complexes of global sections
which define the second page. -/
def formsSections (h : f ≫ s = t) (j : ℕ) :
    hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j :=
  liftSections f s t h j (relForms_lift f s t h j).choose

/-- Paper: Complete §II.3.1.3, p. 176. The map on global sections comes from a lift of the geometric
pullback of forms. -/
theorem formsSections_spec (h : f ≫ s = t) (j : ℕ) : IsFormsResolutionPullback f s t
    (h.trans (Category.comp_id t).symm) j (formsSections f s t h j) :=
  liftSections_spec f s t h j

private theorem liftSections_f (h : f ≫ s = t) (j a : ℕ) :
    (formsSections f s t h j).f (a : ℤ) ≫ (baseSections t).map
        ((formsResolution t j).extendXIso upN (i := a) (i' := (a : ℤ)) rfl).hom =
      (baseSections s).map ((formsResolution s j).extendXIso upN (i := a) (i' := (a : ℤ)) rfl).hom ≫
        (baseSections s).map ((formsLift f s t h j).f a) ≫
          (basePushSections f s t h).app ((formsResolution t j).X a) := by
  let b := formsLift f s t h j
  let P := basePush f s t h
  let v := extendMap b upN ≫ (mapHomologicalComplexExtendIso P (formsResolution t j) upN).hom
  let x := (formsResolution s j).extendXIso upN (i := a) (i' := (a : ℤ)) rfl
  let y := (formsResolution t j).extendXIso upN (i := a) (i' := (a : ℤ)) rfl
  have he : v.f (a : ℤ) ≫ P.map y.hom = x.hom ≫ b.f a := by
    dsimp only [v, x, y]
    rw [extendMap_mapHomologicalComplexExtendIso_f P (formsResolution t j) b upN
      (i := a) (i' := (a : ℤ)) rfl,
      Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, P.map_id]
    exact congrArg (fun z => x.hom ≫ z) (Category.comp_id _)
  have hn := (basePushSections f s t h).naturality y.hom
  change ((baseSections s).map (v.f (a : ℤ)) ≫ (basePushSections f s t h).app _) ≫
    (baseSections t).map y.hom = _
  refine (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z) hn.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ (basePushSections f s t h).app _)
    (((baseSections s).map_comp _ _).symm.trans ((congrArg (baseSections s).map he).trans
      ((baseSections s).map_comp _ _)))).trans ?_
  exact Category.assoc _ _ _

private theorem sectionsExtend_f (j a : ℕ) : (sectionsExtend s j).hom.f (a : ℤ) =
    (baseSections s).map ((formsResolution s j).extendXIso upN (i := a) (i' := (a : ℤ)) rfl).hom ≫
      (topSections s).hom.app ((formsResolution s j).X a) ≫
        ((((openSections s ⊤).mapHomologicalComplex (.up ℕ)).obj (formsResolution s j)).extendXIso
          upN (i := a) (i' := (a : ℤ)) rfl).inv := by
  let E := mapHomologicalComplexExtendIso (baseSections s) (formsResolution s j) upN
  have h₁ : E.inv.f (a : ℤ) = (baseSections s).map
      ((formsResolution s j).extendXIso upN (i := a) (i' := (a : ℤ)) rfl).hom ≫
      ((((baseSections s).mapHomologicalComplex (.up ℕ)).obj (formsResolution s j)).extendXIso
        upN (i := a) (i' := (a : ℤ)) rfl).inv := by
    have hE := mapHomologicalComplexExtendIso_hom_f (baseSections s) (formsResolution s j) upN
      (i := a) (i' := (a : ℤ)) rfl
    have hi : E.inv.f (a : ℤ) ≫ E.hom.f (a : ℤ) = 𝟙 _ := by
      rw [← comp_f, Iso.inv_hom_id, id_f]
    let x := (formsResolution s j).extendXIso upN (i := a) (i' := (a : ℤ)) rfl
    have : IsIso (E.hom.f (a : ℤ)) :=
      ((HomologicalComplex.eval _ _ (a : ℤ)).mapIso E).isIso_hom
    rw [← cancel_mono (E.hom.f (a : ℤ)), hi, hE, Category.assoc, Iso.inv_hom_id_assoc]
    exact ((baseSections s).mapIso x).hom_inv_id.symm
  change E.inv.f (a : ℤ) ≫ (extendMap _ upN).f (a : ℤ) = _
  rw [h₁, extendMap_f _ upN (i := a) (i' := (a : ℤ)) rfl, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

private theorem paste_degree {D : Type*} [Category* D] {A A' B B' C C' T K S : D}
    {u : A ⟶ A'} {p : A' ⟶ B'} {q : A ⟶ B} {b : B ⟶ S} {c : S ⟶ B'} {t' : B' ⟶ C'}
    {t : B ⟶ C} {m : C ⟶ C'} (h : u ≫ p = q ≫ b ≫ c) (w : b ≫ c ≫ t' = t ≫ m) (y : C' ⟶ T)
    {x : C ⟶ K} {x' : K ⟶ C} (hx : x ≫ x' = 𝟙 _) :
    u ≫ p ≫ t' ≫ y = (q ≫ t ≫ x) ≫ x' ≫ m ≫ y := by
  have e : (q ≫ t ≫ x) ≫ x' ≫ m ≫ y = q ≫ (t ≫ m) ≫ y := by
    simp only [Category.assoc, reassoc_of% hx]
  rw [e, ← w, ← Category.assoc u, h]
  simp only [Category.assoc]

private theorem sectionsExtend_naturality (h : f ≫ s = t) (j : ℕ) :
    formsSections f s t h j ≫ (sectionsExtend t j).hom =
      (sectionsExtend s j).hom ≫ extendMap (resolutionMap f s t h j
        (show (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top)) upN := by
  apply hom_ext
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [comp_f, comp_f, sectionsExtend_f, sectionsExtend_f,
      extendMap_f _ upN (i := a) (i' := (a : ℤ)) rfl]
    let x := ((((openSections s ⊤).mapHomologicalComplex (.up ℕ)).obj
      (formsResolution s j)).extendXIso upN (i := a) (i' := (a : ℤ)) rfl)
    let y := ((((openSections t ⊤).mapHomologicalComplex (.up ℕ)).obj
      (formsResolution t j)).extendXIso upN (i := a) (i' := (a : ℤ)) rfl)
    exact paste_degree (liftSections_f f s t h j a)
      (topSections_lift f s t h ((formsLift f s t h j).f a)) y.inv x.inv_hom_id
  · exact (CochainComplex.isZero_of_isStrictlyGE
      ((((openSections t ⊤).mapHomologicalComplex (.up ℕ)).obj (formsResolution t j)).extend upN)
      0 n (lt_of_not_ge hn)).eq_of_tgt _ _

private theorem paste_three {D : Type*} [Category* D] {A B C E A' B' C' E' : D}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ E} {a' : A' ⟶ B'} {b' : B' ⟶ C'} {c' : C' ⟶ E'}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : C ⟶ C'} {z : E ⟶ E'} (h : u ≫ a' = a ≫ v)
    (h' : v ≫ b' = b ≫ w) (h'' : w ≫ c' = c ≫ z) : u ≫ a' ≫ b' ≫ c' = (a ≫ b ≫ c) ≫ z := by
  rw [← Category.assoc u, h, Category.assoc, ← Category.assoc v, h', Category.assoc, h'']
  simp only [Category.assoc]

/-- Paper: Complete §II.3.1.3, p. 176. The cohomology of the chosen resolution on its global
sections. -/
def resolutionHomology (j i : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
      (DerivedCategory.Q.obj (hodgeTateFormsResolutionSections s j)) ≅
    (((openSections s ⊤).mapHomologicalComplex (.up ℕ)).obj (formsResolution s j)).homology i :=
  (DerivedCategory.homologyFunctorFactors _ (i : ℤ)).app _ ≪≫
    (homologyFunctor _ _ (i : ℤ)).mapIso (sectionsExtend s j) ≪≫
      HomologicalComplex.extendHomologyIso _ upN rfl

/-- Paper: Complete §II.3.1.3, p. 176. This identification is compatible with pullback. -/
theorem resolutionHomology_naturality (h : f ≫ s = t) (j i : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).map
        (DerivedCategory.Q.map (formsSections f s t h j)) ≫ (resolutionHomology t j i).hom =
      (resolutionHomology s j i).hom ≫ homologyMap (resolutionMap f s t h j
        (show (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top)) i := by
  have h₁ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) (i : ℤ)).hom.naturality
    (formsSections f s t h j)
  have h₂ := (homologyMap_comp _ _ (i : ℤ)).symm.trans ((congrArg (fun z => homologyMap z (i : ℤ))
    (sectionsExtend_naturality f s t h j)).trans (homologyMap_comp _ _ (i : ℤ)))
  have h₃ := extendHomologyIso_hom_naturality (resolutionMap f s t h j
    (show (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top)) upN (j := i) (j' := (i : ℤ)) rfl
  exact paste_three h₁ h₂ h₃

end Resolution

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
