module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Systems
import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Cover_Imports

/-! # Lifting a principal open covering to the full two-order nerve -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}} {R : Type} [CommRing R]

/-- A diagram of thickenings with a common reduction. -/
structure Thickening (A : Kᵒᵖ ⥤ CommRingCat.{0}) (R : Type) [CommRing R] where
  aug (i : Kᵒᵖ) : A.obj i →+* R
  onto (i) : Function.Surjective (aug i)
  nil (i x) : aug i x = 0 → IsNilpotent x
  nat {i j : Kᵒᵖ} (g : i ⟶ j) (x) : aug j (A.map g x) = aug i x

namespace Thickening
variable (d : Thickening A R)

/-- Any lift of a function cutting out the given principal open. -/
def rep (i : Kᵒᵖ) (r : R) : A.obj i := (d.onto i r).choose

theorem aug_rep (i : Kᵒᵖ) (r : R) : d.aug i (d.rep i r) = r := (d.onto i r).choose_spec

/-- A cover remains a cover at each finite order. -/
theorem span (s : Finset R) (h : Ideal.span (s : Set R) = ⊤) (i : Kᵒᵖ) :
    Ideal.span (Set.range fun r : s => d.rep i r) = ⊤ := by
  let I := Ideal.span (Set.range fun r : s => d.rep i r)
  have hm : I.map (d.aug i) = ⊤ := by
    rw [Ideal.map_span, ← Set.range_comp]
    have he : d.aug i ∘ (fun r : s => d.rep i r) = (fun r : s => r.val) :=
      funext fun _ => d.aug_rep i _
    rw [he, show Set.range (fun r : s => r.val) = (s : Set R) from
      Subtype.range_val (s := (s : Set R))]
    exact h
  obtain ⟨x, hx, he⟩ := (Ideal.mem_map_iff_of_surjective (d.aug i) (d.onto i)).mp
    (show (1 : R) ∈ I.map (d.aug i) by rw [hm]; exact Submodule.mem_top)
  have hn := d.nil i (x - 1) (by rw [map_sub, he, map_one, sub_self])
  apply I.eq_top_of_isUnit_mem hx
  simpa only [sub_add_cancel] using hn.isUnit_add_one

private theorem inverted {i j : Kᵒᵖ} (g : i ⟶ j) (r : R) :
    IsUnit (((algebraMap (A.obj j) (Localization.Away (d.rep j r))).comp
      (A.map g).hom) (d.rep i r)) := by
  let z := d.rep j r
  let p := algebraMap (A.obj j) (Localization.Away z)
  have hn := d.nil j ((A.map g) (d.rep i r) - z)
    (by rw [map_sub, d.nat, d.aug_rep, d.aug_rep, sub_self])
  have hu : IsUnit (p z) := IsLocalization.Away.algebraMap_isUnit z
  have ha := (hn.map p).isUnit_add_right_of_commute hu (Commute.all _ _)
  rw [map_sub, sub_add_cancel] at ha
  exact ha

/-- Restriction on a principal open. The two lifts of the denominator
differ by a nilpotent, so all simplicial operators act. -/
def awayMap {i j : Kᵒᵖ} (g : i ⟶ j) (r : R) :
    Localization.Away (d.rep i r) →+* Localization.Away (d.rep j r) :=
  IsLocalization.Away.lift (d.rep i r) (d.inverted g r)

theorem awayMap_mk {i j : Kᵒᵖ} (g : i ⟶ j) (r : R) (x : A.obj i) :
    d.awayMap g r (algebraMap (A.obj i) (Localization.Away (d.rep i r)) x) =
    algebraMap (A.obj j) (Localization.Away (d.rep j r)) (A.map g x) :=
  IsLocalization.Away.lift_eq _ _ _

theorem away_id (i : Kᵒᵖ) (r : R) :
    d.awayMap (𝟙 i) r = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (d.rep i r))
  refine RingHom.ext fun x => (d.awayMap_mk _ r x).trans ?_
  rw [A.map_id]
  rfl

theorem away_comp {i j k : Kᵒᵖ} (g : i ⟶ j) (l : j ⟶ k) (r : R) :
    d.awayMap (g ≫ l) r = (d.awayMap l r).comp (d.awayMap g r) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (d.rep i r))
  refine RingHom.ext fun x => (d.awayMap_mk _ r x).trans ?_
  rw [A.map_comp]
  exact (d.awayMap_mk l r _).symm.trans (congrArg (d.awayMap l r) (d.awayMap_mk g r x).symm)

variable (s : Finset R)

/-- The finite product of the rings of the principal opens, with the
same indexing diagram as the original system. -/
def cover : Kᵒᵖ ⥤ CommRingCat.{0} where
  obj i := CommRingCat.of (∀ r : s, Localization.Away (d.rep i r))
  map g := CommRingCat.ofHom (RingHom.pi fun r =>
    (d.awayMap g r.val).comp (Pi.evalRingHom _ r))
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro x
    funext r
    change d.awayMap (𝟙 i) r.val (x r) = x r
    rw [d.away_id]
    rfl
  map_comp g l := by
    apply ConcreteCategory.hom_ext
    intro x
    funext r
    change d.awayMap (g ≫ l) r.val (x r) = d.awayMap l r.val (d.awayMap g r.val (x r))
    rw [d.away_comp]
    rfl

/-- The map to the covering diagram, applied in each degree. -/
def projection : A ⟶ d.cover s where
  app i := CommRingCat.ofHom (algebraMap (A.obj i) (∀ r : s, Localization.Away (d.rep i r)))
  naturality i j g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext r
    exact (d.awayMap_mk g r.val x).symm

theorem projection_ff (h : Ideal.span (s : Set R) = ⊤) (i) :
    ((d.projection s).app i).hom.FaithfullyFlat := by
  let T (r : s) := Localization.Away (d.rep i r)
  have : ∀ r : s, Module.Flat (A.obj i) (T r) := fun r =>
    IsLocalization.flat (T r) (Submonoid.powers (d.rep i r))
  have := Module.Flat.pi T (R := A.obj i)
  refine (RingHom.faithfullyFlat_algebraMap_iff (R := A.obj i) (S := ∀ r : s, T r)).mpr ?_
  refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
  have hc := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (d.span s h i)
  have hp : p ∈ ⨆ r : s, PrimeSpectrum.basicOpen (d.rep i r) := by rw [hc]; trivial
  obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  have hr' : p ∈ (PrimeSpectrum.basicOpen (d.rep i r) : Set _) := hr
  rw [← PrimeSpectrum.localization_away_comap_range (T r) (d.rep i r)] at hr'
  obtain ⟨q, hq⟩ := hr'
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom T r) q, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact hq

/-- The diagram over one principal open. -/
@[expose] def openRings (r : R) : Kᵒᵖ ⥤ CommRingCat.{0} where
  obj i := CommRingCat.of (Localization.Away (d.rep i r))
  map g := CommRingCat.ofHom (d.awayMap g r)
  map_id i := CommRingCat.hom_ext (d.away_id i r)
  map_comp g l := CommRingCat.hom_ext (d.away_comp g l r)

/-- Restriction to a single open at every order. -/
@[expose] def localize (r : R) : A ⟶ d.openRings r where
  app i := CommRingCat.ofHom (algebraMap (A.obj i) (Localization.Away (d.rep i r)))
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x => (d.awayMap_mk g r x).symm

/-- Projection to the selected factor of the covering algebra. -/
def component (r : s) : d.cover s ⟶ d.openRings r where
  app i := CommRingCat.ofHom (Pi.evalRingHom (fun t : s => Localization.Away (d.rep i t)) r)
  naturality _ _ _ := rfl

theorem projection_component (r : s) :
    d.projection s ≫ d.component s r = d.localize r := by rfl

/-- Reidentify the diagram while keeping the common augmentation. -/
@[expose] def reindex {D : Kᵒᵖ ⥤ CommRingCat.{0}} (e : D = A) : Thickening D R :=
  e.symm ▸ d

theorem reindex_aug {D : Kᵒᵖ ⥤ CommRingCat.{0}} (e : D = A) (i) (x : D.obj i) :
    (d.reindex e).aug i x = d.aug i ((eqToHom e).app i x) := by
  subst D
  rfl

end Thickening
end

section
variable (U : Sm) (V : generatingSets U.obj)

/-- Augment all simplices and both orders to the affine ring. -/
@[expose] def levelThickening :
    Thickening ((opOpEquivalence Shape).functor ⋙ (chartLevels _).obj (listLabel U V)) U.obj :=
  ⟨fun i => chartAug (listLabel U V) i.unop.unop,
    fun i => chartAug_surjective (listLabel U V) i.unop.unop,
    fun i => chartAug_nil (listLabel U V) i.unop.unop,
    fun g => chartAug_map (listLabel U V) g.unop.unop⟩

/-- The common augmentation on the two-precision list systems. -/
@[expose] def listThickening : Thickening (listRings U V) U.obj :=
  (levelThickening U V).reindex (listRings_eq U V)

variable (s : Finset U.obj)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96–97. Evaluate on
a list and restrict at every order to the lifted principal covering. -/
@[expose] def restrictPrincipal (h : Ideal.span (s : Set U.obj) = ⊤) :
    HatCrys (smoothSpec.obj (op U)) ⥤ EtaleData ((listThickening U V).projection s) :=
  evalList U V ⋙ (listLimit U V).inverse ⋙
    EtaleData.compare (exists_extension _).some ((listThickening U V).projection_ff s h)

private theorem through {C D E F : Type*} [Category* C] [Category* D]
    [Category* E] [Category* F] (P : C ⥤ D) (Q : E ≌ D) (T : E ⥤ F)
    (hp : P.IsEquivalence) (ht : T.IsEquivalence) :
    (P ⋙ Q.inverse ⋙ T).IsEquivalence := inferInstance

/-- Effective Zariski descent on the fixed-list nerve of a smooth affine,
including the compatible maps in both precision variables. -/
theorem restrictPrincipal_isEquivalence (h : Ideal.span (s : Set U.obj) = ⊤) :
    (restrictPrincipal U V s h).IsEquivalence := by
  exact through (evalList U V) (listLimit U V) _ (evalList_isEquivalence U V)
    (EtaleData.compare_isEquivalence (exists_extension _).some
      ((listThickening U V).projection_ff s h))

end
end Masullo.Complete.Crystals.EtaleDescent
