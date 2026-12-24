module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Full
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Profile
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_TripleOpen

/-! # Refining a labelled étale chart into the preimage of a target open -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

local notation "Labels" Y:arg => Label (etaleRings Y)
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y
local notation "objAt" M:arg L:arg => Functor.obj (atRow (labelLevels _) L) M
variable {M : Cart (overLabels Y)} {L N J' : Labels Y}

private theorem iso_loc {R S T : CommRingCat.{0}} (p : R ⟶ S) (q : S ⟶ T) (r : R)
    (hp : letI := p.hom.toAlgebra; IsLocalization.Away r S)
    (hq : Function.Bijective q.hom) :
    letI := (p ≫ q).hom.toAlgebra
    IsLocalization.Away r T := by
  let := p.hom.toAlgebra
  let := (p ≫ q).hom.toAlgebra
  have : IsLocalization.Away r S := hp
  let e := RingEquiv.ofBijective q.hom hq
  let u : S ≃ₐ[R] T := { e with
    map_smul' := fun a b => by
      rw [Algebra.smul_def,Algebra.smul_def]
      exact map_mul e _ _ }
  exact IsLocalization.isLocalization_of_algEquiv _ u

theorem principal_iso {r : U.pres.ring.obj} {p : U ⟶ V}
    (hp : IsPrincipal r p) (e : V ≅ W) : IsPrincipal r (p ≫ e.hom) := by
  refine iso_loc p.val.base.hom e.hom.val.base.hom r hp ?_
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨e.inv.val.base.hom.hom,fun x => ?_,fun x => ?_⟩
  · exact ConcreteCategory.congr_hom (congrArg (fun t => t.val.base.hom) e.hom_inv_id) x
  · exact ConcreteCategory.congr_hom (congrArg (fun t => t.val.base.hom) e.inv_hom_id) x

/-- A principal neighborhood inside the starting étale chart. -/
private theorem neighborhood (f : chartTest L ⟶ U) (o : OpenAt N U)
    (x : PrimeSpectrum U.pres.ring.obj) :
    ∃ (r : (chartTest L).pres.ring.obj), x ∈ PrimeSpectrum.basicOpen (f.val.base.hom r) ∧
      ∃ (T : Labels Y) (a : L ⟶ T) (_ : N ⟶ T), IsPrincipal r (asTest a) := by
  let A := chartTest L
  let B := chartTest N
  have hB := o.open_
  let W := A.into ⁻¹ᵁ B.into.opensRange
  let z := Spec.map f.val.base.hom x
  have hz : z ∈ W := by
    refine ⟨Spec.map o.arrow.val.base.hom x,?_⟩
    exact congrArg (fun t : Spec U.pres.ring.obj ⟶ Y.obj => t x) (o.arrow.over.trans f.over.symm)
  obtain ⟨_,⟨r,rfl⟩,hr,he⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz W.isOpen
  let g := Spec.map (loc A r).hom
  have hg : Set.range g = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A.pres.ring.obj)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  have hs : Set.range (g ≫ A.into) ⊆ Set.range B.into := by
    rintro _ ⟨y,rfl⟩
    apply he
    exact (Set.ext_iff.mp hg (g y)).mp ⟨y,rfl⟩
  let w := IsOpenImmersion.lift B.into (g ≫ A.into) hs
  let v : B.pres.ring ⟶ away A r := ObjectProperty.homMk (Spec.preimage w)
  obtain ⟨G,hk,hv⟩ := receive A.pres B.pres _ (loc A r) v
  let C : Test Y := ⟨⟨away A r,G⟩,g ≫ A.into⟩
  let p : A ⟶ C := ⟨⟨loc A r,hk⟩,rfl⟩
  let q : B ⟶ C := ⟨⟨v,hv⟩,(congrArg (· ≫ B.into) (Spec.map_preimage w)).trans
    (IsOpenImmersion.lift_fac _ _ _)⟩
  have hp : IsPrincipal r p := Patch.loc r
  obtain ⟨T,⟨e⟩⟩ := etale_test C (etale_on_open (L := L) hp)
  obtain ⟨a,ha⟩ := asTest_full (L := L) (p ≫ e.hom)
  obtain ⟨b,_⟩ := asTest_full (L := N) (q ≫ e.hom)
  exact ⟨r,hr,T,a,b,ha.symm ▸ principal_iso hp e⟩

/-- A common target through which the test map from an étale chart
factors, with an arrow from the selected target open. -/
structure Link (f : chartTest L ⟶ U) (N : Labels Y) where
  T : Labels Y
  a : L ⟶ T
  b : N ⟶ T
  p : chartTest T ⟶ U
  eq : asTest a ≫ p = f

namespace Link
variable {f : chartTest L ⟶ U}

@[expose] def Principal (D : Link f N) : Prop :=
  ∃ r, IsPrincipal r (asTest D.a)

theorem cover (f : chartTest L ⟶ U) (o : OpenAt N U) :
    ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
      ∀ y : s, ∃ (V : Test Y) (p : U ⟶ V) (D : Link (f ≫ p) N),
        IsPrincipal y.val p ∧ D.Principal := by
  let t := {y | ∃ (V : Test Y) (p : U ⟶ V) (D : Link (f ≫ p) N),
    IsPrincipal y p ∧ D.Principal}
  have ht : Ideal.span t = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff']
    refine top_unique fun x _ => ?_
    obtain ⟨r,hr,T,a,b,h⟩ := neighborhood f o x
    obtain ⟨V,q,p,w,hp⟩ := inverse_image h f
    have hy : f.val.base.hom r ∈ t := ⟨V,p,⟨T,a,b,q,w⟩,hp,r,h⟩
    exact (le_iSup₂ (f := fun y (_ : y ∈ t) => PrimeSpectrum.basicOpen y) _ hy) hr
  obtain ⟨s,hs,he⟩ := (Ideal.span_eq_top_iff_finite t).mp ht
  exact ⟨s,he,fun y => hs y.property⟩

end Link
end Rows
end Masullo.Complete.Crystals.EtaleDescent
