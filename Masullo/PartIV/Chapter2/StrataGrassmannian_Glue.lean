module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Masullo.PartIV.Chapter2.StrataGrassmannian_Glue_Imports

/-! Complete IV.2.4.1, pp. 418–419. Representability by gluing affine open charts. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.SmithAux

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- A functor on affine tests, written contravariantly in morphisms of spectra. -/
structure Tests where
  obj (R : CommRingCat.{u}) : Type u
  map {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) : obj R → obj S
  ident {R : CommRingCat.{u}} (x : obj R) : map (𝟙 _) x = x
  comp {R S T : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (g : Spec T ⟶ Spec S) (x : obj R) :
    map (g ≫ f) x = map g (map f x)

/-- A finite family of affine charts. The chart domains are open on every test. -/
structure Charts (F : Tests.{u}) (k : CommRingCat.{u}) (J : Type u) where
  B : J → CommRingCat.{u}
  q (i : J) (R : CommRingCat.{u}) : (Spec R ⟶ Spec (B i)) → F.obj R
  inj (i : J) (R : CommRingCat.{u}) : Function.Injective (q i R)
  natural (i : J) {R S : CommRingCat.{u}} (a : Spec R ⟶ Spec (B i)) (f : Spec S ⟶ Spec R) :
    q i S (f ≫ a) = F.map f (q i R a)
  domain (i : J) (R : CommRingCat.{u}) (x : F.obj R) :
    ∃ U : (Spec R).Opens, ∀ (S : CommRingCat.{u}) (f : Spec S ⟶ Spec R),
      Set.range f ⊆ U ↔ ∃ a, q i S a = F.map f x
  cover (K : Type u) [Field K] (x : F.obj (.of K)) :
    ∃ i a, q i (.of K) a = x
  base (R : CommRingCat.{u}) : F.obj R → (Spec R ⟶ Spec k)
  base_map {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (x : F.obj R) :
    base S (F.map f x) = f ≫ base R x
  ft (i : J) : LocallyOfFiniteType (base _ (q i _ (𝟙 _)))

/-- The map from a principal open, using its localization as coordinate ring. -/
@[expose] def basicMap {R : CommRingCat.{u}} (x : R) :
    Spec (.of (Localization.Away x)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R _))

instance basicMap_open {R : CommRingCat.{u}} (x : R) : IsOpenImmersion (basicMap x) :=
  inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away x)))))

/-- Descent along finite covers by basic opens, with compatibility on affine tests. -/
structure Tests.Descent (F : Tests.{u}) : Prop where
  sep {R : CommRingCat.{u}} (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (x y : F.obj R) (h : ∀ i : s, F.map (basicMap i.val) x = F.map (basicMap i.val) y) : x = y
  glue {R : CommRingCat.{u}} (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (x : ∀ i : s, F.obj (.of (Localization.Away i.val)))
    (h : ∀ (i j : s) (S : CommRingCat.{u})
      (f : Spec S ⟶ Spec (.of (Localization.Away i.val)))
      (g : Spec S ⟶ Spec (.of (Localization.Away j.val))),
      f ≫ basicMap i.val = g ≫ basicMap j.val → F.map f (x i) = F.map g (x j)) :
    ∃ y : F.obj R, ∀ i : s, F.map (basicMap i.val) y = x i

namespace Charts

variable {F : Tests.{u}} {k : CommRingCat.{u}} {J : Type u} (C : Charts F k J)

variable {X Y : Scheme.{u}}

-- It suffices to test equality on the members of the affine open cover.
private theorem affine_ext {f g : X ⟶ Y}
    (h : ∀ (A : CommRingCat.{u}) (a : Spec A ⟶ X), a ≫ f = a ≫ g) : f = g :=
  X.affineOpenCover.openCover.hom_ext _ _ fun _ => h _ _

-- Pull back the affine cover to verify the formula on an arbitrary test affine.
private theorem affine_glue (F : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ X) → (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{u}} (u : Spec B ⟶ Spec A) (a : Spec A ⟶ X),
      F (u ≫ a) = u ≫ F a) :
    ∃ φ : X ⟶ Y, ∀ (A : CommRingCat.{u}) (a : Spec A ⟶ X), a ≫ φ = F a := by
  let U := X.affineOpenCover
  have compat (i j : U.I₀) :
      pullback.fst (U.f i) (U.f j) ≫ F (U.f i) =
      pullback.snd (U.f i) (U.f j) ≫ F (U.f j) := by
    apply affine_ext
    intro A a
    rw [← Category.assoc, ← Category.assoc, ← h, ← h, Category.assoc, Category.assoc,
      pullback.condition]
  let φ := U.openCover.glueMorphisms (fun i => F (U.f i)) compat
  have hv (i : U.I₀) : U.f i ≫ φ = F (U.f i) :=
    U.openCover.ι_glueMorphisms _ compat i
  refine ⟨φ, fun A a => ?_⟩
  have key (i : U.I₀) (B : CommRingCat.{u}) (b : Spec B ⟶ pullback a (U.f i)) :
      b ≫ pullback.fst a (U.f i) ≫ a ≫ φ = b ≫ pullback.fst a (U.f i) ≫ F a := by
    rw [pullback.condition_assoc, hv, ← Category.assoc, ← Category.assoc, ← h, ← h,
      Category.assoc, Category.assoc, pullback.condition]
  exact Scheme.Cover.hom_ext (U.openCover.pullback₁ a) _ _ fun i => affine_ext (key i)

private theorem basic_span {R : CommRingCat.{u}} (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤) :
    Ideal.span (Set.range fun i : s => i.val) = ⊤ := by
  have h : Set.range (fun i : s => i.val) = (s : Set R) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [h,hs]

/-- Test equality on a finite family of principal opens covering an affine scheme. -/
theorem basic_ext {R : CommRingCat.{u}} (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    {a b : Spec R ⟶ X} (h : ∀ t : s, basicMap t.val ≫ a = basicMap t.val ≫ b) : a = b :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := R) _ (basic_span s hs)).openCover.hom_ext a b h

/-- Glue morphisms from principal opens by testing compatibility on affines. -/
theorem basic_glue {R : CommRingCat.{u}} (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (a : ∀ t : s, Spec (.of (Localization.Away t.val)) ⟶ X)
    (h : ∀ (i j : s) (S : CommRingCat.{u})
      (f : Spec S ⟶ Spec (.of (Localization.Away i.val)))
      (g : Spec S ⟶ Spec (.of (Localization.Away j.val))),
      f ≫ basicMap i.val = g ≫ basicMap j.val → f ≫ a i = g ≫ a j) :
    ∃ b : Spec R ⟶ X, ∀ t : s, basicMap t.val ≫ b = a t := by
  let V := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := R) _ (basic_span s hs)).openCover
  have compat (i j : s) :
      pullback.fst (basicMap i.val) (basicMap j.val) ≫ a i =
      pullback.snd (basicMap i.val) (basicMap j.val) ≫ a j := by
    apply affine_ext
    intro S f
    rw [← Category.assoc, ← Category.assoc]
    apply h
    rw [Category.assoc, Category.assoc,pullback.condition]
  exact ⟨V.glueMorphisms a compat,V.ι_glueMorphisms a compat⟩

private def overlap (i j : J) : (Spec (C.B i)).Opens :=
  (C.domain j _ (C.q i _ (𝟙 _))).choose

private theorem overlap_iff {i j : J} {R : CommRingCat.{u}} (a : Spec R ⟶ Spec (C.B i)) :
    Set.range a ⊆ C.overlap i j ↔ ∃ b, C.q j R b = C.q i R a := by
  have h := (C.domain j _ (C.q i _ (𝟙 _))).choose_spec R a
  rwa [← C.natural, Category.comp_id] at h

private theorem overlap_self (i : J) : IsIso (C.overlap i i).ι := by
  have ht : C.overlap i i = ⊤ := by
    have h := (C.overlap_iff (j := i) (i := i) (𝟙 _)).mpr ⟨_,rfl⟩
    exact top_unique fun x _ => h ⟨x,rfl⟩
  rw [ht]
  exact ⟨⟨_, Scheme.ι_toIso_inv _, Scheme.toIso_inv_ι _⟩⟩

private def coord (i j : J) {R : CommRingCat.{u}} (a : Spec R ⟶ (C.overlap i j).toScheme) :=
  C.q i R (a ≫ (C.overlap i j).ι)

private theorem coord_inj (i j : J) {R : CommRingCat.{u}} :
    Function.Injective (C.coord i j (R := R)) :=
  fun _ _ h => (cancel_mono _).mp (C.inj i R h)

private theorem coord_pre (i j : J) {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R)
    (a : Spec R ⟶ (C.overlap i j).toScheme) :
    C.coord i j (f ≫ a) = F.map f (C.coord i j a) := by
  rw [coord, Category.assoc, C.natural, coord]

private theorem shift_coord {R : CommRingCat.{u}} (i j : J)
    (a : Spec R ⟶ (C.overlap i j).toScheme) :
    ∃ b, C.coord j i b = C.coord i j a := by
  obtain ⟨b,hb⟩ := (C.overlap_iff (j := j) (i := i) (a ≫ (C.overlap i j).ι)).mp (by
    rintro _ ⟨x,rfl⟩; exact (a x).property)
  have h : Set.range b ⊆ Set.range (C.overlap j i).ι := by
    rw [Scheme.Opens.range_ι]
    exact (C.overlap_iff b).mpr ⟨_,hb.symm⟩
  exact ⟨IsOpenImmersion.lift _ b h, by rw [coord, IsOpenImmersion.lift_fac]; exact hb⟩

private theorem transition (i j : J) :
    ∃ t : (C.overlap i j).toScheme ⟶ (C.overlap j i).toScheme,
      ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ (C.overlap i j).toScheme),
        C.coord j i (a ≫ t) = C.coord i j a := by
  choose g hg using fun {R : CommRingCat.{u}} (a : Spec R ⟶ (C.overlap i j).toScheme) =>
    C.shift_coord i j a
  obtain ⟨t,ht⟩ := affine_glue (fun {R} => g (R := R)) (by
    intro R S f a
    apply C.coord_inj
    rw [hg, C.coord_pre, C.coord_pre, hg])
  exact ⟨t,fun R a => by rw [ht, hg]⟩

private def turn (i j : J) := (C.transition i j).choose

private theorem turn_coord (i j : J) {R : CommRingCat.{u}}
    (a : Spec R ⟶ (C.overlap i j).toScheme) :
    C.coord j i (a ≫ C.turn i j) = C.coord i j a := (C.transition i j).choose_spec R a

private def tripleCoord (i j l : J) {R : CommRingCat.{u}} (a : Spec R ⟶ pullback (C.overlap i j).ι (C.overlap i l).ι) :=
  C.coord i j (a ≫ pullback.fst (C.overlap i j).ι (C.overlap i l).ι)

private theorem triple_inj (i j l : J) {R : CommRingCat.{u}} :
    Function.Injective (C.tripleCoord i j l (R := R)) :=
  fun _ _ h => (cancel_mono (pullback.fst (C.overlap i j).ι (C.overlap i l).ι)).mp
    (C.coord_inj i j h)

private theorem triple_pre (i j l : J) {R S : CommRingCat.{u}}
    (f : Spec S ⟶ Spec R) (a : Spec R ⟶ pullback (C.overlap i j).ι (C.overlap i l).ι) :
    C.tripleCoord i j l (f ≫ a) = F.map f (C.tripleCoord i j l a) := by
  rw [tripleCoord, Category.assoc, C.coord_pre, tripleCoord]

private theorem triple_snd (i j l : J) {R : CommRingCat.{u}} (a : Spec R ⟶ pullback (C.overlap i j).ι (C.overlap i l).ι) :
    C.coord i l (a ≫ pullback.snd (C.overlap i j).ι (C.overlap i l).ι) =
      C.tripleCoord i j l a := by
  rw [tripleCoord, coord, coord, Category.assoc, Category.assoc, pullback.condition]

private theorem triple_lift {R : CommRingCat.{u}} (i j l : J) (a : Spec R ⟶ pullback (C.overlap i j).ι (C.overlap i l).ι) :
    ∃ b, C.tripleCoord j l i b = C.tripleCoord i j l a := by
  let b := (a ≫ pullback.fst (C.overlap i j).ι (C.overlap i l).ι) ≫ C.turn i j
  let c := (a ≫ pullback.snd (C.overlap i j).ι (C.overlap i l).ι) ≫ C.turn i l
  have hb : C.coord j i b = C.tripleCoord i j l a := C.turn_coord i j _
  have hc : C.coord l i c = C.coord j i b :=
    (C.turn_coord i l _).trans ((C.triple_snd i j l a).trans hb.symm)
  have h : Set.range (b ≫ (C.overlap j i).ι) ⊆ Set.range (C.overlap j l).ι := by
    rw [Scheme.Opens.range_ι]
    exact (C.overlap_iff _).mpr ⟨_,hc⟩
  refine ⟨pullback.lift (IsOpenImmersion.lift _ _ h) b (IsOpenImmersion.lift_fac _ _ _), ?_⟩
  rw [← C.triple_snd j l i, pullback.lift_snd, hb]

private theorem rotate (i j l : J) :
    ∃ t : pullback (C.overlap i j).ι (C.overlap i l).ι ⟶ pullback (C.overlap j l).ι (C.overlap j i).ι,
      ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ pullback (C.overlap i j).ι (C.overlap i l).ι),
        C.tripleCoord j l i (a ≫ t) = C.tripleCoord i j l a := by
  choose g hg using fun {R : CommRingCat.{u}} (a : Spec R ⟶ pullback (C.overlap i j).ι (C.overlap i l).ι) =>
    C.triple_lift i j l a
  obtain ⟨t,ht⟩ := affine_glue (fun {R} => g (R := R)) (by
    intro R S f a
    apply C.triple_inj
    rw [hg, C.triple_pre, C.triple_pre, hg])
  exact ⟨t,fun R a => by rw [ht,hg]⟩

private def data : Scheme.GlueData where
  J := J
  U i := Spec (C.B i)
  V p := (C.overlap p.1 p.2).toScheme
  f i j := (C.overlap i j).ι
  f_id := C.overlap_self
  f_open _ _ := inferInstance
  t := C.turn
  t_id i := by
    apply affine_ext
    intro R a
    apply C.coord_inj i i
    rw [C.turn_coord, Category.comp_id]
  t' i j l := (C.rotate i j l).choose
  t_fac i j l := by
    apply affine_ext
    intro R a
    apply C.coord_inj j i
    rw [← Category.assoc, ← Category.assoc, C.turn_coord, C.triple_snd,
      (C.rotate i j l).choose_spec]
    rfl
  cocycle i j l := by
    apply affine_ext
    intro R a
    apply C.triple_inj i j l
    rw [← Category.assoc, ← Category.assoc, (C.rotate l i j).choose_spec,
      (C.rotate j l i).choose_spec, (C.rotate i j l).choose_spec, Category.comp_id]

private def inc (i : J) : Spec (C.B i) ⟶ C.data.glued := C.data.ι i

private instance inc_open (i : J) : IsOpenImmersion (C.inc i) :=
  C.data.ι_isOpenImmersion i

private theorem inc_eq_iff {i j : J} {R : CommRingCat.{u}}
    (a : Spec R ⟶ Spec (C.B i)) (b : Spec R ⟶ Spec (C.B j)) :
    a ≫ C.inc i = b ≫ C.inc j ↔ C.q i R a = C.q j R b := by
  constructor
  · intro h
    obtain ⟨l,h₁,h₂⟩ := PullbackCone.IsLimit.lift' (C.data.vPullbackConeIsLimit i j) a b h
    change Spec R ⟶ (C.overlap i j).toScheme at l
    change l ≫ (C.overlap i j).ι = a at h₁
    change l ≫ C.turn i j ≫ (C.overlap j i).ι = b at h₂
    subst a b
    rw [← Category.assoc]
    exact (C.turn_coord i j l).symm
  · intro h
    have ha : Set.range a ⊆ Set.range (C.overlap i j).ι := by
      rw [Scheme.Opens.range_ι]
      exact (C.overlap_iff _).mpr ⟨_,h.symm⟩
    let l := IsOpenImmersion.lift _ _ ha
    have hl : l ≫ (C.overlap i j).ι = a := IsOpenImmersion.lift_fac _ _ _
    have hb : (l ≫ C.turn i j) ≫ (C.overlap j i).ι = b := by
      apply C.inj
      exact (C.turn_coord i j l).trans (by rw [coord, hl, h])
    have hg : C.turn i j ≫ (C.overlap j i).ι ≫ C.inc j = (C.overlap i j).ι ≫ C.inc i :=
      C.data.glue_condition i j
    rw [← hl, ← hb, Category.assoc, Category.assoc, Category.assoc, hg]

private theorem structure_map [Finite J] :
    ∃ π : C.data.glued ⟶ Spec k, LocallyOfFiniteType π ∧ QuasiCompact π ∧
      ∀ (i : J) (R : CommRingCat.{u}) (a : Spec R ⟶ Spec (C.B i)),
        a ≫ C.inc i ≫ π = C.base R (C.q i R a) := by
  let b (i : J) := C.base _ (C.q i _ (𝟙 _))
  have hb (i : J) (R : CommRingCat.{u}) (a : Spec R ⟶ Spec (C.B i)) :
      a ≫ b i = C.base R (C.q i R a) := by
    dsimp only [b]
    rw [← C.base_map, ← C.natural, Category.comp_id]
  have compat (i j : J) :
      pullback.fst (C.inc i) (C.inc j) ≫ b i = pullback.snd (C.inc i) (C.inc j) ≫ b j := by
    apply affine_ext
    intro R a
    rw [← Category.assoc, ← Category.assoc, hb, hb]
    congr 1
    apply (C.inc_eq_iff _ _).mp
    rw [Category.assoc, Category.assoc, pullback.condition]
  let V := C.data.openCover
  let π := V.glueMorphisms b compat
  have hπ (i : J) : C.inc i ≫ π = b i := V.ι_glueMorphisms b compat i
  refine ⟨π,?_,?_,fun i R a => by rw [hπ,hb]⟩
  · have : ∀ i, IsAffine (V.X i) := fun i => inferInstanceAs (IsAffine (Spec (C.B i)))
    apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) V
    intro i
    apply (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    change LocallyOfFiniteType (C.inc i ≫ π)
    change J at i
    rw [hπ]
    exact C.ft i
  · let : Finite V.I₀ := inferInstanceAs (Finite J)
    have : ∀ i, CompactSpace (V.X i) := fun i => inferInstanceAs (CompactSpace (Spec (C.B i)))
    have := V.compactSpace
    exact quasiCompact_of_compactSpace π

private theorem refine_cover {R : CommRingCat.{u}} {I : Type u}
    (U : I → Set (Spec R)) (ho : ∀ i, IsOpen (U i)) (hc : ∀ p, ∃ i, p ∈ U i) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ t : s, ∃ i, Set.range (basicMap t.val) ⊆ U i := by
  have h (p : PrimeSpectrum R) : ∃ x : R, p ∈ PrimeSpectrum.basicOpen x ∧
      ∃ i, (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) ⊆ U i := by
    obtain ⟨i,hi⟩ := hc p
    obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,hp,hx⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hi (ho i)
    exact ⟨x,hp,i,hx⟩
  choose r hr ht using h
  have hs : Ideal.span (Set.range r) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp (top_unique fun p _ =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨p,hr p⟩)
  obtain ⟨s,hsub,hsp⟩ := (Ideal.span_eq_top_iff_finite _).mp hs
  refine ⟨s,hsp,fun t => ?_⟩
  have he : Set.range (basicMap t.val) =
      (PrimeSpectrum.basicOpen t.val : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range _ t.val
  rw [he]
  obtain ⟨p,hp⟩ := hsub t.property
  rw [← hp]
  exact ht p
private theorem exists_charts {R : CommRingCat.{u}} (x : F.obj R) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ t : s, ∃ i a,
      C.q i _ a = F.map (basicMap t.val) x := by
  choose U hU using fun i => C.domain i R x
  have hc (p : Spec R) : ∃ i, p ∈ (U i : Set (Spec R)) := by
    let f := (Spec R).fromSpecResidueField p
    obtain ⟨i,a,h⟩ := C.cover _ (F.map f x)
    refine ⟨i,(hU i _ f).mpr ⟨a,h⟩ ?_⟩
    exact ⟨Classical.arbitrary _,Scheme.fromSpecResidueField_apply p _⟩
  obtain ⟨s,hs,ht⟩ := refine_cover _ (fun i => (U i).isOpen) hc
  refine ⟨s,hs,fun t => ?_⟩
  obtain ⟨i,hi⟩ := ht t
  exact ⟨i,(hU i _ _).mp hi⟩

private theorem exists_lifts {R : CommRingCat.{u}} (a : Spec R ⟶ C.data.glued) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ t : s, ∃ i b,
      b ≫ C.inc i = basicMap t.val ≫ a := by
  obtain ⟨s,hs,ht⟩ := refine_cover (fun i => a ⁻¹' Set.range (C.inc i))
    (fun i => a.continuous.isOpen_preimage _ (IsOpenImmersion.isOpen_range _))
    (fun p => C.data.ι_jointly_surjective (a p))
  refine ⟨s,hs,fun t => ?_⟩
  obtain ⟨i,hi⟩ := ht t
  have h : Set.range (basicMap t.val ≫ a) ⊆ Set.range (C.inc i) := by
    rintro _ ⟨z,rfl⟩
    exact hi ⟨z,rfl⟩
  exact ⟨i,_,IsOpenImmersion.lift_fac _ _ h⟩

private def Matches {R : CommRingCat.{u}} (x : F.obj R) (a : Spec R ⟶ C.data.glued) : Prop :=
  ∀ (S : CommRingCat.{u}) (f : Spec S ⟶ Spec R) (i : J) (b : Spec S ⟶ Spec (C.B i)),
    b ≫ C.inc i = f ≫ a → C.q i S b = F.map f x

private theorem matches_pre {R S : CommRingCat.{u}} {x : F.obj R} {a : Spec R ⟶ C.data.glued}
    (h : C.Matches x a) (f : Spec S ⟶ Spec R) : C.Matches (F.map f x) (f ≫ a) := by
  intro T g i b hb
  rw [← F.comp]
  exact h _ _ _ _ (by rw [Category.assoc,hb])

private theorem matches_of_cover (D : F.Descent)
    {R : CommRingCat.{u}} {x : F.obj R} {a : Spec R ⟶ C.data.glued}
    (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (h : ∀ t : s, ∃ i b, b ≫ C.inc i = basicMap t.val ≫ a ∧
      C.q i _ b = F.map (basicMap t.val) x) : C.Matches x a := by
  intro S f i b hb
  let V := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := R) (fun t : s => t.val)
    (basic_span s hs)).openCover
  obtain ⟨w,hw,ht⟩ := refine_cover (fun t : s => f ⁻¹' Set.range (basicMap t.val))
    (fun t => f.continuous.isOpen_preimage _ (IsOpenImmersion.isOpen_range _))
    (fun p => ⟨V.idx (f p),V.covers (f p)⟩)
  apply D.sep w hw
  intro t
  obtain ⟨v,hv⟩ := ht t
  obtain ⟨j,c,hc,hq⟩ := h v
  have hg : Set.range (basicMap t.val ≫ f) ⊆ Set.range (basicMap v.val) := by
    rintro _ ⟨z,rfl⟩
    exact hv ⟨z,rfl⟩
  let g := IsOpenImmersion.lift _ _ hg
  have he : g ≫ basicMap v.val = basicMap t.val ≫ f := IsOpenImmersion.lift_fac _ _ _
  rw [← C.natural, ← F.comp, ← he, F.comp, ← hq, ← C.natural]
  apply (C.inc_eq_iff _ _).mp
  rw [Category.assoc, Category.assoc,hb,hc,← Category.assoc g,he,Category.assoc]

private theorem exists_map (D : F.Descent) {R : CommRingCat.{u}} (x : F.obj R) :
    ∃ a, C.Matches x a := by
  obtain ⟨s,hs,h⟩ := C.exists_charts x
  choose i b hb using h
  obtain ⟨a,ha⟩ := basic_glue s hs (fun t => b t ≫ C.inc (i t)) (by
    intro v w S f g e
    rw [← Category.assoc, ← Category.assoc, C.inc_eq_iff, C.natural, C.natural,
      hb,hb,← F.comp,← F.comp,e])
  exact ⟨a,C.matches_of_cover D s hs fun t => ⟨i t,b t,(ha t).symm,hb t⟩⟩

private theorem exists_obj (D : F.Descent) {R : CommRingCat.{u}} (a : Spec R ⟶ C.data.glued) :
    ∃ x, C.Matches x a := by
  obtain ⟨s,hs,h⟩ := C.exists_lifts a
  choose i b hb using h
  obtain ⟨x,hx⟩ := D.glue s hs (fun t => C.q (i t) _ (b t)) (by
    intro v w S f g e
    rw [← C.natural, ← C.natural, ← C.inc_eq_iff, Category.assoc, Category.assoc,
      hb,hb,← Category.assoc,← Category.assoc,e])
  exact ⟨x,C.matches_of_cover D s hs fun t => ⟨i t,b t,hb t,(hx t).symm⟩⟩

private theorem unique_obj (D : F.Descent) {R : CommRingCat.{u}} {x y : F.obj R}
    {a : Spec R ⟶ C.data.glued} (hx : C.Matches x a) (hy : C.Matches y a) : x = y := by
  obtain ⟨s,hs,h⟩ := C.exists_lifts a
  apply D.sep s hs
  intro t
  obtain ⟨i,b,hb⟩ := h t
  exact (hx _ _ i b hb).symm.trans (hy _ _ i b hb)

private theorem unique_map {R : CommRingCat.{u}} {x : F.obj R} {a b : Spec R ⟶ C.data.glued}
    (ha : C.Matches x a) (hb : C.Matches x b) : a = b := by
  obtain ⟨s,hs,h⟩ := C.exists_lifts a
  apply basic_ext s hs
  intro t
  obtain ⟨i,c,hc⟩ := h t
  obtain ⟨w,hw,h'⟩ := C.exists_lifts (basicMap t.val ≫ b)
  apply basic_ext w hw
  intro v
  obtain ⟨j,d,hd⟩ := h' v
  rw [← hc, ← hd, ← Category.assoc, C.inc_eq_iff, C.natural, ha _ _ _ _ hc]
  exact (C.matches_pre hb _ _ _ _ _ hd).symm

/-- A finite atlas of affine open subfunctors represents a functor with basic-open descent. -/
theorem represent [Finite J] (D : F.Descent) :
    ∃ (X : Scheme.{u}) (π : X ⟶ Spec k) (pt : ∀ R, F.obj R ≃ (Spec R ⟶ X)),
      LocallyOfFiniteType π ∧ QuasiCompact π ∧
      (∀ R x, pt R x ≫ π = C.base R x) ∧
      ∀ (R S : CommRingCat.{u}) (f : Spec S ⟶ Spec R) x, pt S (F.map f x) = f ≫ pt R x := by
  choose a ha using fun R (x : F.obj R) => C.exists_map D x
  choose x hx using fun R (b : Spec R ⟶ C.data.glued) => C.exists_obj D b
  let pt (R : CommRingCat.{u}) : F.obj R ≃ (Spec R ⟶ C.data.glued) :=
    ⟨a R,x R,fun y => C.unique_obj D (hx _ _) (ha _ y),
      fun b => C.unique_map (ha _ _) (hx _ b)⟩
  obtain ⟨π,hft,hqc,hπ⟩ := C.structure_map
  refine ⟨_,π,pt,hft,hqc,?_,fun _ _ f y => C.unique_map (ha _ _) (C.matches_pre (ha _ y) f)⟩
  intro R y
  obtain ⟨s,hs,h⟩ := C.exists_lifts (a R y)
  apply basic_ext s hs
  intro t
  obtain ⟨i,b,hb⟩ := h t
  change basicMap t.val ≫ a R y ≫ π = _
  rw [← Category.assoc, ← hb, Category.assoc, hπ, ha _ y _ _ _ _ hb,C.base_map]

end Charts

end Masullo.PartIV.Shtukas.SmithAux
