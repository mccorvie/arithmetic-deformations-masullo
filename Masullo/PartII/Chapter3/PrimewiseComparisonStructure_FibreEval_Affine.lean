module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Covers
import Masullo.Foundations.PrismaticSite.EtaleDescent_Completion

/-!
# Affine refinements of prism tests

The residue point of a test factors locally through affine étale schemes. The corresponding
localizations lift to completely flat prisms, and their finite product gives one flat cover whose
label is affine.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open PrimeComparison CompletedSupplements Masullo.Foundations.PrismaticSite
open EtaleDescent

universe u

section Gluing

variable {ι : Type u} [Finite ι] {R : Type u} [CommRing R] {S : ι → Type u}
  [∀ i, CommRing (S i)] (φ : ∀ i, R →+* S i)

private theorem parts_isIso (h : Function.Bijective fun x i => φ i x) :
    IsIso (Sigma.desc fun i => Spec.map (CommRingCat.ofHom (φ i))) := by
  let e : R ≃+* (∀ i, S i) := RingEquiv.ofBijective (RingHom.pi φ) h
  have he : (Sigma.desc fun i => Spec.map (CommRingCat.ofHom (φ i))) =
      sigmaSpec (fun i => CommRingCat.of (S i)) ≫ Spec.map e.toCommRingCatIso.hom := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_comp_desc, ← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
    rfl
  rw [he]
  infer_instance

private theorem parts_glue (h : Function.Bijective fun x i => φ i x) {V : ι → Scheme.{u}}
    (z : ∀ i, Spec (CommRingCat.of (S i)) ⟶ V i) :
    ∃ w : Spec (CommRingCat.of R) ⟶ ∐ V,
      ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ w = z i ≫ Sigma.ι V i := by
  have := parts_isIso φ h
  refine ⟨inv (Sigma.desc fun i => Spec.map (CommRingCat.ofHom (φ i))) ≫ Limits.Sigma.map z, fun i => ?_⟩
  have e : Spec.map (CommRingCat.ofHom (φ i)) =
      Sigma.ι (fun i => Spec (CommRingCat.of (S i))) i ≫
        Sigma.desc fun i => Spec.map (CommRingCat.ofHom (φ i)) := by rw [Sigma.ι_comp_desc]
  rw [e, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_map]

private theorem parts_ext (h : Function.Bijective fun x i => φ i x) {Z : Scheme.{u}}
    {a b : Spec (CommRingCat.of R) ⟶ Z}
    (e : ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ a = Spec.map (CommRingCat.ofHom (φ i)) ≫ b) :
    a = b := by
  have := parts_isIso φ h
  rw [← cancel_epi (Sigma.desc fun i => Spec.map (CommRingCat.ofHom (φ i)))]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, e]

/-- A finite decomposition of a ring descends to the quotients by an extended ideal. -/
private theorem parts_quotient (h : Function.Bijective fun x i => φ i x) (I : Ideal R)
    (K : ∀ i, Ideal (S i)) (hK : ∀ i, I.map (φ i) = K i) :
    Function.Bijective fun (x : R ⧸ I) i =>
      Ideal.quotientMap (K i) (φ i) (Ideal.map_le_iff_le_comap.mp (hK i).le) x := by
  classical
  have := Fintype.ofFinite ι
  have hs (i) : Function.Surjective (φ i) := fun y => by
    obtain ⟨x, hx⟩ := h.2 (Pi.single i y)
    exact ⟨x, (congrFun hx i).trans (Pi.single_eq_same _ _)⟩
  constructor
  · refine (injective_iff_map_eq_zero (RingHom.pi fun i =>
      Ideal.quotientMap (K i) (φ i) (Ideal.map_le_iff_le_comap.mp (hK i).le))).mpr fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' (i) : ∃ y ∈ I, φ i y = φ i x := by
      have : φ i x ∈ I.map (φ i) := by
        rw [hK]
        exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i)
      exact (Ideal.mem_map_iff_of_surjective _ (hs i)).mp this
    choose y hy hxy using hx'
    choose e he using fun i => h.2 (Pi.single i (1 : S i))
    have hsum : x = ∑ i, e i * y i := by
      apply h.1
      funext j
      dsimp only
      rw [map_sum, Finset.sum_eq_single j]
      · rw [map_mul, show φ j (e j) = 1 from (congrFun (he j) j).trans (Pi.single_eq_same _ _),
          one_mul, hxy]
      · intro i _ hij
        rw [map_mul, show φ j (e i) = 0 from (congrFun (he i) j).trans
          (Pi.single_eq_of_ne hij.symm _), zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    rw [hsum]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.sum_mem fun i _ => I.mul_mem_left _ (hy i))
  · intro y
    choose z hz using fun i => Ideal.Quotient.mk_surjective (y i)
    obtain ⟨x, hx⟩ := h.2 z
    refine ⟨Ideal.Quotient.mk _ x, funext fun i => ?_⟩
    exact (congrArg (Ideal.Quotient.mk (K i)) (congrFun hx i)).trans (hz i)

end Gluing

section Stages

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

local notation "𝐁" => CompletedBase G p

private theorem residue_le (R : CommAlgCat.{u} 𝐁) (n : ℕ) :
    residueIdeal p R n ≤ residueIdeal p R 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (residueIdeal_succ_le p R n).trans ih

/-- The closed immersion of the first stage in a later one. -/
private def stageTo (R : CommAlgCat.{u} 𝐁) (n : ℕ) :
    Spec (CommRingCat.of (R ⧸ residueIdeal p R 0)) ⟶
      Spec (CommRingCat.of (R ⧸ residueIdeal p R n)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (residue_le R n)))

private theorem stageTo_succ (R : CommAlgCat.{u} 𝐁) (n : ℕ) :
    stageTo R (n+1) = stageTo R n ≫ stageMap R n := by
  refine Eq.trans ?_ (Spec.map_comp _ _)
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

private theorem stageTo_point (S : PrismTest f N p) (n : ℕ) :
    stageTo S.ring n ≫ S.point n = S.point 0 := by
  induction n with
  | zero =>
    have h : stageTo S.ring 0 = 𝟙 _ := by
      refine Eq.trans ?_ (Spec.map_id _)
      exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
        (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))
    rw [h, Category.id_comp]
  | succ n ih =>
    rw [stageTo_succ, Category.assoc]
    exact (congrArg (stageTo S.ring n ≫ ·) (S.point_compatible n)).trans ih

private theorem stageTo_natural {R R' : CommAlgCat.{u} 𝐁} (g : R ⟶ R') (n : ℕ) :
    stageTo R' n ≫ stageSpec g n = stageSpec g 0 ≫ stageTo R n := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

private theorem stageTo_surjective (R : CommAlgCat.{u} 𝐁) (n : ℕ) :
    Function.Surjective (stageTo R n) := by
  intro z
  let g := Ideal.Quotient.factor (residue_le R n)
  have hz : (z : PrimeSpectrum (R ⧸ residueIdeal p R n)) ∈ Set.range (PrimeSpectrum.comap g) := by
    rw [range_comap_of_surjective _ _ (Ideal.Quotient.factor_surjective _)]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : x ∈ residueIdeal p R 0 := Ideal.Quotient.eq_zero_iff_mem.mp hx
    let q := (PrimeSpectrum.asIdeal z).comap (Ideal.Quotient.mk (residueIdeal p R n))
    have hq : residueIdeal p R n ≤ q := fun y hy => by
      change Ideal.Quotient.mk _ y ∈ PrimeSpectrum.asIdeal z
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy]
      exact zero_mem _
    have hle : residueIdeal p R 0 ≤ q := by
      refine sup_le (le_sup_left.trans hq) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      rw [zero_add, pow_one]
      have := PrimeSpectrum.isPrime z
      have : q.IsPrime := Ideal.comap_isPrime _ _
      exact this.mem_of_pow_mem (n+1) (hq (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    exact hle hx'
  exact hz

end Stages

section Refinement

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

/-- The prime of the refinements. -/
local instance instPrimeFibreAffine : Fact p.val.Prime := ⟨p.property⟩

private theorem local_functions (S : PrismTest f N p) :
    ∃ (m : ℕ) (g : Fin m → S.ring) (V : Fin m → S.space.left.Opens),
      (∀ i, IsAffineOpen (V i)) ∧
      (∀ x : PrimeSpectrum (S.ring ⧸ residueIdeal p S.ring 0),
        ∃ i, Ideal.Quotient.mk _ (g i) ∉ x.asIdeal) ∧
      ∀ i (x : PrimeSpectrum (S.ring ⧸ residueIdeal p S.ring 0)),
        Ideal.Quotient.mk _ (g i) ∉ x.asIdeal → S.point 0 x ∈ V i := by
  let Q := S.ring ⧸ residueIdeal p S.ring 0
  have h (x : PrimeSpectrum Q) : ∃ (g : S.ring) (V : S.space.left.Opens), IsAffineOpen V ∧
      Ideal.Quotient.mk _ g ∉ x.asIdeal ∧
      ∀ y : PrimeSpectrum Q, Ideal.Quotient.mk _ g ∉ y.asIdeal → S.point 0 y ∈ V := by
    obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := S.point 0 x) (U := ⊤) trivial
    have ho : IsOpen {y : PrimeSpectrum Q | S.point 0 y ∈ V} :=
      V.isOpen.preimage (S.point 0).continuous
    obtain ⟨_, ⟨r, rfl⟩, hr, hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ {y : PrimeSpectrum Q | S.point 0 y ∈ V} from hx) ho
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨g, V, hV, hr, fun y hy => hs hy⟩
  choose g V hV hx hy using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => {y : PrimeSpectrum Q | Ideal.Quotient.mk _ (g x) ∉ y.asIdeal})
    (fun x => (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (g x))).isOpen)
    fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  let e := t.equivFin.symm
  refine ⟨t.card, fun i => g (e i), fun i => V (e i), fun i => hV _, fun x => ?_, fun i => hy _⟩
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨e.symm ⟨y, hy⟩, by simpa only [e, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Set.mem_ofPred_eq] using h⟩

/-- The étale lift of a distinguished open meets exactly the primes of that open. -/
private theorem exists_open_lift (P : BP.{u} p.val) (g : P.obj.carrier) :
    ∃ (E : BP.{u} p.val) (a : P ⟶ E), EtaleDescent.TestFlat a ∧
      IsUnit (Ideal.Quotient.mk (testIdeal E 0) (a.hom.toRingHom g)) ∧
      ∀ x : PrimeSpectrum (P.obj.carrier ⧸ testIdeal P 0),
        Ideal.Quotient.mk _ g ∉ x.asIdeal → x ∈ Set.range (testMap a 0) := by
  let R := Localization.Away g
  have he : (algebraMap P.obj.carrier R).Etale :=
    (RingHom.etale_algebraMap).mpr (Algebra.Etale.of_isLocalizationAway g)
  obtain ⟨E, a, r, ha, hr, hs, hk⟩ := EtaleDescent.lift_etale P (algebraMap P.obj.carrier R) he
  have hr' (y) : r (algebraMap P.obj.carrier R y) = Ideal.Quotient.mk _ (a.hom.toRingHom y) :=
    RingHom.congr_fun hr y
  refine ⟨E, a, ha, ?_, fun x hx => ?_⟩
  · rw [← hr']
    exact (IsLocalization.Away.algebraMap_isUnit g).map r
  · let q := PrimeSpectrum.comap (Ideal.Quotient.mk (testIdeal P 0)) x
    have hq : q ∈ Set.range (PrimeSpectrum.comap (algebraMap P.obj.carrier R)) := by
      rw [PrimeSpectrum.localization_away_comap_range R g]
      exact hx
    obtain ⟨q', hq'⟩ := hq
    have hq'' : q' ∈ Set.range (PrimeSpectrum.comap r) := by
      rw [range_comap_of_surjective _ _ hs]
      change RingHom.ker r ≤ q'.asIdeal
      rw [hk, Ideal.map_le_iff_le_comap]
      intro y hy
      have : y ∈ q.asIdeal := by
        change Ideal.Quotient.mk _ y ∈ x.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy]
        exact zero_mem _
      rw [← hq'] at this
      exact this
    obtain ⟨y, hy⟩ := hq''
    refine ⟨y, PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_⟩
    refine Eq.trans ?_ hq'
    rw [← hy]
    refine PrimeSpectrum.ext (Ideal.ext fun z => ?_)
    change Ideal.Quotient.mk _ (a.hom.toRingHom z) ∈ y.asIdeal ↔
      r (algebraMap P.obj.carrier R z) ∈ y.asIdeal
    rw [hr']

private theorem residue_eq (S : PrismTest f N p) : residueIdeal p S.ring 0 = testIdeal (bare S) 0 := by
  refine congrArg₂ (· ⊔ ·) S.ideal_eq.symm ?_
  exact (Ideal.span_singleton_pow _ _).symm

section Labels

variable (S : PrismTest f N p) {C E : BP.{u} p.val} (a : bare S ⟶ C) (b : bare S ⟶ E)

/-- A map of extensions of a test, on algebras. -/
private def extStep (q : C ⟶ E) (hq : a ≫ q = b) : extRing S a ⟶ extRing S b :=
  linearHom (show RingHom C.obj.carrier E.obj.carrier from q.hom.toRingHom) fun x =>
    (toRing_comp a q (algebraMap _ S.ring x)).symm.trans
      (congrArg (fun h : bare S ⟶ E => h.hom.toRingHom (algebraMap _ S.ring x)) hq)

private theorem extStep_spec (q : C ⟶ E) (hq : a ≫ q = b) (n : ℕ) :
    stageSpec (extStep S a b q hq) n ≫ extSpec S a n = extSpec S b n := by
  refine (stageSpec_comp (extMap S a) (extStep S a b q hq) n).trans ?_
  refine congrArg (fun h => stageSpec h n) (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  exact (toRing_comp a q x).symm.trans (congrArg (fun h : bare S ⟶ E => h.hom.toRingHom x) hq)

private theorem exists_openPoint (V : S.space.left.Opens)
    (hV : ∀ x, S.point 0 (extSpec S b 0 x) ∈ V) :
    ∃ z : ∀ n, Spec (CommRingCat.of (extRing S b ⧸ residueIdeal p (extRing S b) n)) ⟶
        (V : Scheme.{u}),
      (∀ n, z n ≫ V.ι = extSpec S b n ≫ S.point n) ∧
      ∀ n, stageMap (extRing S b) n ≫ z (n+1) = z n := by
  have h (n : ℕ) : Set.range (extSpec S b n ≫ S.point n) ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := stageTo_surjective (extRing S b) n x
    rw [Scheme.Opens.range_ι]
    have e : stageTo (extRing S b) n ≫ extSpec S b n ≫ S.point n =
        extSpec S b 0 ≫ S.point 0 := by
      rw [← stageTo_point S n, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ S.point n) (stageTo_natural (extMap S b) n)
    have := hV y
    rw [← Scheme.Hom.comp_apply, ← e] at this
    rw [Scheme.Hom.comp_apply] at this
    exact this
  have hz (n) := IsOpenImmersion.lift_fac V.ι (extSpec S b n ≫ S.point n) (h n)
  refine ⟨fun n => IsOpenImmersion.lift V.ι _ (h n), hz, fun n => ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, hz, hz, ← Category.assoc,
    ← S.point_compatible n, ← Category.assoc]
  exact congrArg (· ≫ S.point (n+1)) (stageMap_naturality (extMap S b) n)

end Labels

private theorem residue_map {R R' : CommAlgCat.{u} (CompletedBase G p)} (g : R ⟶ R') (n : ℕ) :
    (residueIdeal p R n).map g.hom.toRingHom = residueIdeal p R' n := by
  rw [residueIdeal, residueIdeal, Ideal.map_sup, cartierIdeal, cartierIdeal, Ideal.map_map,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  exact congrArg (fun h => Ideal.map h _ ⊔ _) g.hom.comp_algebraMap

private theorem affine_label {Y : X.Etale} [IsAffine Y.left] :
    ∃ U : X.AffineEtale, Nonempty (Y ≅ (Scheme.AffineEtale.Spec X).obj U) := by
  have h : Etale Y.hom := Y.prop
  let e := Y.left.isoSpec
  refine ⟨Scheme.AffineEtale.mk (e.inv ≫ Y.hom), ⟨MorphismProperty.Over.isoMk e ?_⟩⟩
  exact e.hom_inv_id_assoc _

/-- Every test has a flat cover whose label is an affine étale scheme. -/
theorem exists_affine_cover (S : PrismTest f N p) :
    ∃ (S' : PrismTest f N p) (g : S ⟶ S') (U : X.AffineEtale),
      flatCover f N p g ∧ Nonempty (S'.space ≅ (Scheme.AffineEtale.Spec X).obj U) := by
  obtain ⟨m, g, V, hV, hc, hg⟩ := local_functions S
  choose E a ha hu hr using fun i => exists_open_lift (bare S) (g i)
  have hS := residue_eq S
  obtain ⟨C, b, q, hb, hq, hqa⟩ := EtaleDescent.flat_family_product a ha (by
    rw [hS] at hc
    intro x
    obtain ⟨i, hi⟩ := hc x
    exact ⟨i, hr i x hi⟩)
  have hz (i : Fin m) := exists_openPoint S (a i) (V i) fun x => hg i _ (by
    intro hx
    have hu' : IsUnit (Ideal.Quotient.mk (residueIdeal p (extRing S (a i)) 0)
        ((extMap S (a i)).hom (g i))) := by
      have e : residueIdeal p (extRing S (a i)) 0 = testIdeal (E i) 0 := by
        refine congrArg₂ (· ⊔ ·) ?_ (Ideal.span_singleton_pow _ _).symm
        refine Eq.trans ?_ (a i).hom.map_ideal_eq
        refine Eq.trans ?_ (congrArg (Ideal.map (a i).hom.toRingHom) S.ideal_eq).symm
        exact (Ideal.map_map _ _).symm
      rw [e]
      exact hu i
    exact (PrimeSpectrum.isPrime x).ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu'))
  choose z hz hz' using hz
  let ι := ULift.{u} (Fin m)
  let φ (i : ι) : extRing S b ⟶ extRing S (a i.down) := extStep S b (a i.down) (q i.down) (hqa _)
  have hφ : Function.Bijective fun x (i : ι) => (φ i).hom.toRingHom x := by
    exact ((Equiv.piCongrLeft (fun i => (E i).obj.carrier)
      (Equiv.ulift.{u} (α := Fin m))).symm.bijective.comp hq)
  have hn (n : ℕ) := parts_quotient (fun i => (φ i).hom.toRingHom) hφ _ _
    fun i => residue_map (φ i) n
  let W (i : ι) : Scheme.{u} := V i.down
  choose y hy using fun n => parts_glue _ (hn n) (V := W) fun i => z i.down n
  let d : (∐ W) ⟶ S.space.left := Sigma.desc fun i => (V i.down).ι
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u}) (Q := RingHom.Etale)
  have hd : Etale d := IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance
  have hs : Etale S.space.hom := S.space.prop
  have : ∀ i, IsAffine (W i) := fun i => hV i.down
  let Y : X.Etale := Scheme.Etale.mk (d ≫ S.space.hom)
  let e : Y ⟶ S.space := MorphismProperty.Over.homMk d rfl
  have hye (n) : y n ≫ e.left = extSpec S b n ≫ S.point n := by
    refine parts_ext _ (hn n) fun i => ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ d) (hy n i))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (z i.down n ≫ ·) (Sigma.ι_comp_desc _ i)).trans ?_
    refine (hz i.down n).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ S.point n) (extStep_spec S b (a i.down) (q i.down) (hqa _) n).symm
  have hyc (n) : stageMap (extRing S b) n ≫ y (n+1) = y n := by
    refine parts_ext _ (hn n) fun i => ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ y (n+1)) (stageMap_naturality (φ i) n).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (stageMap _ n ≫ ·) (hy (n+1) i)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ Sigma.ι W i) (hz' i.down n)).trans (hy n i).symm
  have : IsAffine Y.left := inferInstanceAs (IsAffine (∐ W))
  obtain ⟨U, hU⟩ := affine_label (Y := Y)
  refine ⟨extend S b Y e y hye hyc, toExtend S b e y hye hyc, U, ?_, hU⟩
  exact (congrArg (fun k : bare S ⟶ C => IsFaithfullyFlat k.hom)
    (bareMap_toExtend (hy := hye) (hc := hyc))).mpr hb

end Refinement

end Masullo.ADIV.FibreEval
