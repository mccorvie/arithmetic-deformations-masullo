module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Frames
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Cover_Imports

/-! # Finite affine refinements on tests -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

/-- A presentation whose list contains a system of étale coordinates. -/
@[expose] def Framed (U : Test Y) : Prop :=
  ∃ (F : Frame) (L : generatingSets F.R.obj) (_ : HasCoords F L) (v : Spec F.R.obj ⟶ Y.obj),
    U = ⟨⟨F.R,L⟩,v⟩

theorem principal_frames (U : Test Y) :
    ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
      ∀ i : s, ∃ (V : Test Y) (f : U ⟶ V), IsPrincipal i.val f ∧ Framed V := by
  have : Algebra.Smooth ℤ U.pres.ring.obj := U.pres.ring.property
  obtain ⟨z,hz,ht⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth ℤ U.pres.ring.obj
  obtain ⟨s,hs,he⟩ := (Ideal.span_eq_top_iff_finite z).mp hz
  refine ⟨s,he,fun i => ?_⟩
  obtain ⟨n,g,_,hg⟩ :=
    (RingHom.isStandardSmooth_algebraMap.mpr (ht i (hs i.property))).exists_etale_mvPolynomial
  let F : Frame := ⟨away U i,n,g,hg⟩
  let P : Presented := ⟨F.R,(framedGenerators F).val⟩
  obtain ⟨L,h,k⟩ := receive U.pres P F.R (loc U i) (𝟙 _)
  let v := Spec.map (loc U i).hom ≫ U.into
  refine ⟨⟨⟨F.R,L⟩,v⟩,⟨⟨loc U i,h⟩,rfl⟩,?_,F,L,fun j =>
    k _ ((framedGenerators F).property j),v,rfl⟩
  exact EtaleDescent.Patch.loc i.val

/-- The family may have arbitrary size. A covering subfamily consists of
étale maps, and its images cover the underlying spectrum. -/
@[expose] def Covers {I : Type*} {T : I → Test Y} (f : ∀ i, U ⟶ T i) : Prop :=
  ∀ x : Spec U.pres.ring.obj, ∃ i, (f i).val.base.hom.hom.Etale ∧
    x ∈ Set.range (Spec.map (f i).val.base.hom)

theorem principal_covers {s : Finset U.pres.ring.obj} (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    {T : s → Test Y} (f : ∀ i, U ⟶ T i) (h : ∀ i, IsPrincipal i.val (f i)) : Covers f := by
  intro x
  obtain ⟨r,hr,hx⟩ : ∃ r ∈ s, r ∉ (show PrimeSpectrum U.pres.ring.obj from x).asIdeal := by
    by_contra! hn
    exact x.isPrime.ne_top (top_unique (hs.ge.trans (Ideal.span_le.mpr hn)))
  let i : s := ⟨r,hr⟩
  let := (f i).val.base.hom.hom.toAlgebra
  have : IsLocalization.Away r (T i).pres.ring.obj := h i
  have ho : IsOpenImmersion (Spec.map (f i).val.base.hom) :=
    IsOpenImmersion.of_isLocalization (S := (T i).pres.ring.obj) r
  exact ⟨i,HasRingHomProperty.Spec_iff.mp (show Etale (Spec.map (f i).val.base.hom) from inferInstance),
    (PrimeSpectrum.localization_away_comap_range (T i).pres.ring.obj r).ge hx⟩

/-- Pass to a finite subcover using openness of étale maps. -/
theorem Covers.finite {I : Type*} {T : I → Test Y} {f : ∀ i, U ⟶ T i} (h : Covers f) :
    ∃ (s : Finset (Spec U.pres.ring.obj)) (a : s → I),
      (∀ i, (f (a i)).val.base.hom.hom.Etale) ∧ Covers (fun i => f (a i)) := by
  choose b hb hw using h
  let v (x) := Spec.map (f (b x)).val.base.hom
  have hopen (x) : IsOpen (Set.range (v x)) := by
    have : Etale (v x) := HasRingHomProperty.Spec_iff.mpr (hb x)
    exact (v x).isOpenMap.isOpen_range
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (v x)) hopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hw x⟩)
  refine ⟨s,fun i => b i,fun i => hb i,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨i,hi⟩,hb i,hx⟩

/-- A point of the base change lies on an affine étale refinement
whose list receives the lists from both sides. -/
theorem Covers.lift {I : Type*} {T : I → Test Y} {f : ∀ i, U ⟶ T i} (h : Covers f)
    (g : U ⟶ V) (x : Spec V.pres.ring.obj) :
    ∃ (i : I) (W : Test Y) (p : T i ⟶ W) (q : V ⟶ W), f i ≫ p = g ≫ q ∧
      q.val.base.hom.hom.Etale ∧ x ∈ Set.range (Spec.map q.val.base.hom) := by
  obtain ⟨i,hi,y,hy⟩ := h (Spec.map g.val.base.hom x)
  let a := Spec.map g.val.base.hom
  let b := Spec.map (f i).val.base.hom
  have : Etale b := HasRingHomProperty.Spec_iff.mpr hi
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x y (show a x = b y from hy.symm)
  let u := (pullback a b).affineOpenCover
  let k := u.idx z
  let v := u.f k ≫ pullback.fst a b
  let w := u.f k ≫ pullback.snd a b
  let r := Spec.preimage v
  have er : Spec.map r = v := Spec.map_preimage _
  have et : r.hom.Etale :=
    HasRingHomProperty.Spec_iff.mp (show Etale (Spec.map r) by rw [er]; infer_instance)
  let R : Sm := ⟨_,FramedEtale.Patch.smooth r V.pres.ring.property et⟩
  let p : (T i).pres.ring ⟶ R := ObjectProperty.homMk (Spec.preimage w)
  let q : V.pres.ring ⟶ R := ObjectProperty.homMk r
  have he : (f i).val.base ≫ p = g.val.base ≫ q := by
    apply ObjectProperty.hom_ext
    apply Spec.map_injective
    change Spec.map ((f i).val.base.hom ≫ Spec.preimage w) = Spec.map (g.val.base.hom ≫ r)
    rw [Spec.map_comp,Spec.map_comp,er,Spec.map_preimage]
    exact (Category.assoc _ _ _).trans ((congrArg (u.f k ≫ ·) pullback.condition.symm).trans
      (Category.assoc _ _ _).symm)
  obtain ⟨L,hp,hq⟩ := receive (T i).pres V.pres R p q
  let W : Test Y := ⟨⟨R,L⟩,Spec.map q.hom ≫ V.into⟩
  refine ⟨i,W,⟨⟨p,hp⟩,(lift_over _ he).trans (lift_over (f := g) _ (q := q) rfl).symm⟩,
    ⟨⟨q,hq⟩,rfl⟩,Test.Hom.ext (Presented.Hom.ext he),et,?_⟩
  obtain ⟨t,ht⟩ := u.covers z
  refine ⟨t,?_⟩
  change Spec.map r t = x
  rw [er]
  exact (congrArg (pullback.fst a b) ht).trans hz

theorem square {T : Test Y} {f : U ⟶ V} {g : U ⟶ W} {p : V ⟶ T} {q : W ⟶ T}
    (h : f ≫ p = g ≫ q) : applyTest f ≫ applyTest p = applyTest g ≫ applyTest q :=
  (applyTest_comp f p).symm.trans ((congrArg applyTest h).trans (applyTest_comp g q))

end Masullo.Complete.Crystals.GlobalBasis
