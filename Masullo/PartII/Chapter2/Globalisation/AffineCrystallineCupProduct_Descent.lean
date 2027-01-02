module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Site
import TauCeti.RingTheory.Localization.Away.MayerVietoris

/-! # Exactness on sections of flasque resolutions

Complete, Theorem II.2.3.2.1, pp. 166–167. A resolution of the structure sheaf of the crystalline
site by sheaves whose sections extend along monomorphisms is exact on the sections over every
object. Local lifts are glued over pairs of principal opens as in `GeneralBases.Sec6_Zariski`,
where the terms of the resolution are injective sheaves of modules over the constants. Here they
are injective sheaves of modules over the structure sheaf.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalCris

universe u

attribute [local instance] ModuleCat.hasLimitsOfShape

section Patching

variable {H : Situation.{u}} {A : Type u} [CommRing A]

private def localizationObject (X : Object H) (a : X.D.B) := (X.principal a).choose

private def localizationArrow (X : Object H) (a : X.D.B) : localizationObject X a ⟶ X :=
  (X.principal a).choose_spec.choose

private theorem localization_restriction (X : Object H) (a : X.D.B) :
    IsRestriction (localizationArrow X a) := (X.principal a).choose_spec.choose_spec.1

private theorem localization_ambient_range (X : Object H) (a : X.D.B) :
    Set.range (PrimeSpectrum.comap (localizationArrow X a).ring) = PrimeSpectrum.basicOpen a :=
  (X.principal a).choose_spec.choose_spec.2.1

private theorem locAway (X : Object H) (a : X.D.B) :
    letI := (localizationArrow X a).ring.toAlgebra
    IsLocalization.Away a (localizationObject X a).D.B :=
  (X.principal a).choose_spec.choose_spec.2.2.1

private theorem factor_localization {W X : Object H} (g : W ⟶ X) (a : X.D.B)
    (h : IsUnit (g.ring a)) : ∃ k, k ≫ localizationArrow X a = g :=
  (X.principal a).choose_spec.choose_spec.2.2.2 W g h

private theorem loc_unit (X : Object H) (a : X.D.B) : IsUnit ((localizationArrow X a).ring a) := by
  let := (localizationArrow X a).ring.toAlgebra
  have := locAway X a
  exact IsLocalization.Away.algebraMap_isUnit (S := (localizationObject X a).D.B) a

private theorem mono_of_restriction {Y X : Object H} (f : Y ⟶ X) (hf : IsRestriction f) : Mono f := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom f.ring)) := hf.1
  constructor
  intro Z a b e
  apply Hom.ext
  refine congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom a.ring = CommRingCat.ofHom b.ring from ?_)
  apply Spec.map_injective
  apply (cancel_mono (Spec.map (CommRingCat.ofHom f.ring))).mp
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun k : Z ⟶ X ↦ Spec.map (CommRingCat.ofHom k.ring)) e

private instance localization_mono (X : Object H) (a : X.D.B) : Mono (localizationArrow X a) :=
  mono_of_restriction _ (localization_restriction _ _)

private theorem cover_of_points {X : Object H} (s : Sieve X)
    (h : ∀ p : PrimeSpectrum X.D.B, ∃ (Y : Object H) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring)) : s ∈ zariski H X := by
  apply (GrothendieckTopology.mem_sInf _ s).2
  exact fun _ hJ ↦ hJ _ _ h

private theorem smaller_base_cover {X Y : Object H} (a : X.D.B) (f : Y ⟶ X) (hf : IsRestriction f)
    (hr : Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen a)
    (k : Y ⟶ localizationObject X a) (hk : k ≫ localizationArrow X a = f) :
    Sieve.generate (Presieve.singleton k) ∈ zariski H (localizationObject X a) := by
  let l := localizationArrow X a
  have hi : IsOpenImmersion (Spec.map (CommRingCat.ofHom l.ring)) := (localization_restriction X a).1
  have hk' : k.ring.comp l.ring = f.ring := congrArg Hom.ring hk
  have hu : Spec.map (CommRingCat.ofHom k.ring) ≫ Spec.map (CommRingCat.ofHom l.ring) =
      Spec.map (CommRingCat.ofHom f.ring) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hk']
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom k.ring) ≫ Spec.map (CommRingCat.ofHom l.ring)) :=
    hu.symm ▸ hf.1
  apply cover_of_points
  intro p
  refine ⟨Y, k, ⟨_, 𝟙 _, k, Presieve.singleton_self _, Category.id_comp _⟩, ⟨IsOpenImmersion.of_comp _ (Spec.map (CommRingCat.ofHom l.ring)), ?_⟩, ?_⟩
  · rw [← (localization_restriction X a).2, Ideal.map_map, hk', hf.2]
  · rw [← localization_ambient_range] at hr
    have hm : PrimeSpectrum.comap l.ring p ∈ Set.range (PrimeSpectrum.comap f.ring) := hr.ge (Set.mem_range_self p)
    obtain ⟨q, hq⟩ := hm
    refine ⟨q, (Spec.map (CommRingCat.ofHom l.ring)).isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun m : Spec (CommRingCat.of Y.D.B) ⟶ Spec (CommRingCat.of X.D.B) ↦ m q) hu).trans hq

/-- A covering sieve closed under gluing across two coprime principal opens, including
the empty covering, contains the identity. The elements whose basic opens belong to the
sieve form an ideal. A covering supplies an element outside every maximal ideal. -/
private theorem covering_sieve_induction {X : Object H} (s : Sieve X) (hs : s ∈ zariski H X)
    (single : ∀ (Y Z : Object H) (g : Y ⟶ X) (k : Z ⟶ Y), Mono k →
      Sieve.generate (Presieve.singleton k) ∈ zariski H Y → s (k ≫ g) → s g)
    (empty : ∀ (Y : Object H) (g : Y ⟶ X), IsEmpty (PrimeSpectrum Y.D.B) → s g)
    (pair : ∀ (Y : Object H) (g : Y ⟶ X) (a b : Y.D.B), IsCoprime a b →
      s (localizationArrow Y a ≫ g) → s (localizationArrow Y b ≫ g) → s g) : s (𝟙 X) := by
  let good (a : X.D.B) := ∀ (Y : Object H) (g : Y ⟶ X), IsUnit (g.ring a) → s g
  let K : Ideal X.D.B := {
    carrier := {a | good a}
    zero_mem' := by
      intro Y g h
      rw [map_zero, isUnit_zero_iff] at h
      exact empty _ _ (PrimeSpectrum.isEmpty_iff_subsingleton.mpr (subsingleton_of_zero_eq_one h))
    add_mem' := by
      intro a b ha hb Y g h
      rw [map_add] at h
      apply pair Y g (g.ring a) (g.ring b) (by
        obtain ⟨u, hu⟩ := h
        exact ⟨↑u⁻¹, ↑u⁻¹, by rw [← mul_add, ← hu, u.inv_mul]⟩)
      · exact ha _ _ (loc_unit Y (g.ring a))
      · exact hb _ _ (loc_unit Y (g.ring b))
    smul_mem' := by
      intro c a ha Y g h
      have hca : IsUnit (g.ring c * g.ring a) := by simpa only [smul_eq_mul, map_mul] using h
      exact ha Y g (IsUnit.mul_iff.mp hca).2 }
  have htop : K = ⊤ := by
    by_contra h

    obtain ⟨m, hm, hKm⟩ := Ideal.exists_le_maximal K h
    let p : PrimeSpectrum X.D.B := ⟨m, hm.isPrime⟩
    obtain ⟨Y, f, a, hsf, hf, hp, hr, hu⟩ := Object.covering_principal s hs p
    rw [hr] at hp
    apply hp
    apply hKm
    intro V g hg
    obtain ⟨l, hl⟩ := factor_localization g a hg
    obtain ⟨k, hk⟩ := factor_localization f a hu
    have : Mono (k ≫ localizationArrow X a) := hk.symm ▸ mono_of_restriction f hf
    have hsa := single _ _ _ k (mono_of_mono k (localizationArrow X a)) (smaller_base_cover a f hf hr k hk) (hk.symm ▸ hsf)
    exact hl ▸ s.downward_closed hsa l
  have hone : (1 : X.D.B) ∈ K := htop ▸ Submodule.mem_top
  exact hone X (𝟙 X) isUnit_one

private theorem unit_of_factor {W X : Object H} {a : X.D.B}
    (k : W ⟶ localizationObject X a) : IsUnit ((k ≫ localizationArrow X a).ring a) :=
  (loc_unit X a).map k.ring

private theorem localization_overlap_factor (X : Object H) {r a : X.D.B} (h : a ∣ r) :
    ∃ k, k ≫ localizationArrow X a = localizationArrow X r :=
  factor_localization _ a (isUnit_of_dvd_unit (map_dvd (localizationArrow X r).ring h) (loc_unit X r))

/-- The intersection of the principal opens at `a` and `b` is the principal open at `a * b`. -/
private def basicSquare (X : Object H) (a b : X.D.B) : Square (Object H) :=
  let p := localization_overlap_factor X (dvd_mul_right a b)
  let q := localization_overlap_factor X (dvd_mul_left b a)
  ⟨p.choose, q.choose, localizationArrow X a, localizationArrow X b, p.choose_spec.trans q.choose_spec.symm⟩

private theorem basicSquare_fac (X : Object H) (a b : X.D.B) :
    (basicSquare X a b).f₁₂ ≫ localizationArrow X a = localizationArrow X (a * b) :=
  (localization_overlap_factor X (dvd_mul_right a b)).choose_spec

private theorem basicSquare_pullback (X : Object H) (a b : X.D.B) :
    (basicSquare X a b).IsPullback := by
  let sq := basicSquare X a b
  have hp := basicSquare_fac X a b
  have hq : sq.f₁₃ ≫ localizationArrow X b = localizationArrow X (a * b) := sq.fac.symm.trans hp
  have lift (c : PullbackCone sq.f₂₄ sq.f₃₄) :
      ∃ k, k ≫ localizationArrow X (a * b) = c.fst ≫ sq.f₂₄ := by
    apply factor_localization
    rw [map_mul]
    exact (unit_of_factor c.fst).mul (by rw [c.condition]; exact unit_of_factor c.snd)
  refine Square.IsPullback.mk _ (PullbackCone.IsLimit.mk _ (fun c ↦ (lift c).choose) ?_ ?_ ?_)
  · intro c
    apply (cancel_mono (localizationArrow X a)).1
    exact (Category.assoc _ _ _).trans (((lift c).choose ≫= hp).trans (lift c).choose_spec)
  · intro c
    apply (cancel_mono (localizationArrow X b)).1
    exact (Category.assoc _ _ _).trans (((lift c).choose ≫= hq).trans ((lift c).choose_spec.trans c.condition))
  · intro c m h₁ _
    apply (cancel_mono (localizationArrow X (a * b))).1
    exact (m ≫= hp.symm).trans ((Category.assoc _ _ _).symm.trans
      ((h₁ =≫ sq.f₂₄).trans (lift c).choose_spec.symm))

private theorem basicSquare_cover (X : Object H) (a b : X.D.B) (h : IsCoprime a b) :
    Sieve.ofTwoArrows (localizationArrow X a) (localizationArrow X b) ∈ zariski H X := by
  apply cover_of_points
  intro p
  have mem (c : X.D.B) (hc : c ∉ p.asIdeal) :
      p ∈ Set.range (PrimeSpectrum.comap (localizationArrow X c).ring) :=
    (localization_ambient_range X c).symm ▸ hc
  by_cases ha : a ∈ p.asIdeal
  · have hb : b ∉ p.asIdeal := by
      obtain ⟨c, d, e⟩ := h
      intro hb
      apply p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr ?_)
      exact e ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left c ha) (p.asIdeal.mul_mem_left d hb)
    exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.right, localization_restriction X b, mem b hb⟩
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.left, localization_restriction X a, mem a ha⟩

private theorem glue_square (P : Sheaf (zariski H) (ModuleCat.{u + 1} A)) (sq : Square (Object H))
    [Mono sq.f₂₄] [Mono sq.f₃₄] (hp : sq.IsPullback)
    (hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ zariski H sq.X₄)
    (x : P.obj.obj (op sq.X₂)) (y : P.obj.obj (op sq.X₃))
    (hxy : P.obj.map sq.f₁₂.op x = P.obj.map sq.f₁₃.op y) :
    ∃! z : P.obj.obj (op sq.X₄), P.obj.map sq.f₂₄.op z = x ∧ P.obj.map sq.f₃₄.op z = y := by
  let T := P.obj ⋙ forget (ModuleCat.{u + 1} A)
  have ht : Presieve.IsSheaf (zariski H) T := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose _ (forget _)).obj P).property
  let f (i : WalkingPair) : pairFunction sq.X₂ sq.X₃ i ⟶ sq.X₄ :=
    i.casesOn sq.f₂₄ sq.f₃₄
  let t (i : WalkingPair) : T.obj (op (pairFunction sq.X₂ sq.X₃ i)) := i.casesOn x y
  have h := (Presieve.isSheafFor_arrows_iff T f).1 ((Presieve.isSheafFor_iff_generate _).2 (ht _ hc))
  have off {W : Object H} (l : W ⟶ sq.X₂) (r : W ⟶ sq.X₃)
      (w : l ≫ sq.f₂₄ = r ≫ sq.f₃₄) : T.map l.op x = T.map r.op y := by
    obtain ⟨k, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hp.isLimit _ _ w
    simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact congrArg (T.map k.op) hxy
  obtain ⟨z, hz, hu⟩ := h t (by
    rintro (_ | _) (_ | _) W l r w
    · exact congrArg (fun k ↦ T.map (Quiver.Hom.op k) x) ((cancel_mono sq.f₂₄).1 w)
    · exact off l r w
    · exact (off r l w.symm).symm
    · exact congrArg (fun k ↦ T.map (Quiver.Hom.op k) y) ((cancel_mono sq.f₃₄).1 w))
  exact ⟨z, ⟨hz .left, hz .right⟩, fun z' hz' ↦ hu z' (fun i ↦ i.casesOn hz'.1 hz'.2)⟩

variable {P Q N : Sheaf (zariski H) (ModuleCat.{u + 1} A)}

/-- Every section on the intersection is a difference of sections on the two principal opens. -/
private def SurjectiveDifference (P : Sheaf (zariski H) (ModuleCat.{u + 1} A)) : Prop :=
  ∀ (X : Object H) (a b : X.D.B), IsCoprime a b →
    let d := basicSquare X a b
    ∀ z : P.obj.obj (op d.X₁), ∃ x y, P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

/-- The difference map for a coprime pair is surjective on kernel sections. -/
private def SurjectiveKernelDifference (f : P ⟶ Q) : Prop :=
  ∀ (X : Object H) (a b : X.D.B), IsCoprime a b →
    let d := basicSquare X a b
    ∀ z : P.obj.obj (op d.X₁), f.hom.app _ z = 0 →
      ∃ x y, f.hom.app _ x = 0 ∧ f.hom.app _ y = 0 ∧ P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

private def LiftsKernelSections (i : N ⟶ P) (f : P ⟶ Q) : Prop :=
  ∀ (X : Object H) (x : P.obj.obj (op X)), f.hom.app _ x = 0 → ∃ y, i.hom.app _ y = x

private theorem surjectiveKernelDifference_of_exact (i : N ⟶ P) (f : P ⟶ Q) (w : i ≫ f = 0)
    (h : LiftsKernelSections i f) (hN : SurjectiveDifference N) : SurjectiveKernelDifference f := by
  have zero (X : Object H) (x : N.obj.obj (op X)) : f.hom.app _ (i.hom.app _ x) = 0 :=
    congrArg (fun k : N ⟶ Q ↦ k.hom.app (op X) x) w
  intro X a b hab d z hz
  obtain ⟨v, rfl⟩ := h _ z hz
  obtain ⟨x, y, hxy⟩ := hN X a b hab v
  refine ⟨i.hom.app _ x, i.hom.app _ y, zero _ _, zero _ _, ?_⟩
  simpa only [map_sub, NatTrans.naturality_apply] using congrArg (i.hom.app (op d.X₁)) hxy

/-- Correct two local lifts by kernel sections so that they glue over their intersection. -/
private theorem pair_lift (f : P ⟶ Q) (d : Square (Object H))
    [Mono d.f₂₄] [Mono d.f₃₄] (hp : d.IsPullback)
    (hc : Sieve.ofTwoArrows d.f₂₄ d.f₃₄ ∈ zariski H d.X₄)
    (hf : ∀ z : P.obj.obj (op d.X₁), f.hom.app _ z = 0 →
      ∃ x y, f.hom.app _ x = 0 ∧ f.hom.app _ y = 0 ∧ P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z)
    (z : Q.obj.obj (op d.X₄)) (x : P.obj.obj (op d.X₂)) (y : P.obj.obj (op d.X₃))
    (hx : f.hom.app _ x = Q.obj.map d.f₂₄.op z) (hy : f.hom.app _ y = Q.obj.map d.f₃₄.op z) :
    ∃ v, f.hom.app _ v = z := by
  have compat : Q.obj.map d.f₁₂.op (Q.obj.map d.f₂₄.op z) =
      Q.obj.map d.f₁₃.op (Q.obj.map d.f₃₄.op z) := by
    have e := congrArg (fun k : d.X₁ ⟶ d.X₄ ↦ Q.obj.map k.op z) d.fac
    simpa only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using e
  have hzero : f.hom.app _ (P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y) = 0 := by
    rw [map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply, hx, hy, sub_eq_zero]
    exact compat
  obtain ⟨r, s, hr, hs, hrs⟩ := hf _ hzero
  have he : P.obj.map d.f₁₂.op (x - r) = P.obj.map d.f₁₃.op (y - s) := by
    rw [map_sub, map_sub]
    rw [sub_eq_sub_iff_add_eq_add] at hrs ⊢
    simpa only [add_comm] using hrs.symm
  obtain ⟨v, ⟨hv₁, hv₂⟩, _⟩ := glue_square P d hp hc _ _ he
  refine ⟨v, ?_⟩
  apply (glue_square Q d hp hc _ _ compat).unique
  · constructor
    · rw [← NatTrans.naturality_apply, hv₁, map_sub, hr, sub_zero, hx]
    · rw [← NatTrans.naturality_apply, hv₂, map_sub, hs, sub_zero, hy]
  · exact ⟨rfl, rfl⟩

private theorem lifts_of_surjectiveKernelDifference (E : ShortComplex (Sheaf (zariski H) (ModuleCat.{u + 1} A)))
    (he : ∀ (X : Object H) (x : E.X₂.obj.obj (op X)), E.g.hom.app _ x = 0 →
      Presheaf.imageSieve E.f.hom x ∈ zariski H X) (h : SurjectiveKernelDifference E.f) : LiftsKernelSections E.f E.g := by
  intro X x hx
  let s := Presheaf.imageSieve E.f.hom x
  have hs : s (𝟙 X) := by
    apply covering_sieve_induction s (he X x hx)
    · intro Y Z g k hk hcov
      let P := E.X₁.obj ⋙ forget (ModuleCat.{u + 1} A)
      have ht : Presieve.IsSheaf (zariski H) P := (isSheaf_iff_isSheaf_of_type _ _).1
        ((sheafCompose _ (forget _)).obj E.X₁).property
      rintro ⟨v, hv⟩
      obtain ⟨y, hy, _⟩ := (Presieve.isSheafFor_singleton.mp
        ((Presieve.isSheafFor_iff_generate _).2 (ht _ hcov))) v
          (fun _ _ e ↦ by rw [(cancel_mono k).mp e])
      refine ⟨y, ?_⟩
      have hQ : Presieve.IsSheaf (zariski H) (E.X₂.obj ⋙ forget (ModuleCat.{u + 1} A)) :=
        (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget _)).obj E.X₂).property
      apply Presieve.isSeparatedFor_singleton.mp
        ((Presieve.isSheafFor_iff_generate _).2 (hQ _ hcov)).isSeparatedFor
      change E.X₁.obj.map k.op y = v at hy
      change E.X₂.obj.map k.op (E.f.hom.app _ y) = E.X₂.obj.map k.op (E.X₂.obj.map g.op x)
      rw [← NatTrans.naturality_apply, hy, hv, op_comp, CategoryTheory.Functor.map_comp]
      rfl
    · intro Y g hY
      refine ⟨0, ?_⟩
      apply E.X₂.isSeparated Y (⊥ : Sieve Y) (cover_of_points _ fun p ↦ (hY.false p).elim)
      exact fun _ _ hf ↦ hf.elim
    · intro Y g a b hab ⟨v, hv⟩ ⟨w, hw⟩
      let d := basicSquare Y a b
      have : Mono d.f₂₄ := localization_mono Y a
      have : Mono d.f₃₄ := localization_mono Y b
      apply pair_lift E.f d (basicSquare_pullback Y a b) (basicSquare_cover Y a b hab)
        (h Y a b hab) (E.X₂.obj.map g.op x) v w
      · simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at hv
        exact hv
      · simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at hw
        exact hw
  obtain ⟨y, hy⟩ := hs
  change E.f.hom.app _ y = E.X₂.obj.map (𝟙 (op X)) x at hy
  rw [E.X₂.obj.map_id] at hy
  exact ⟨y, hy⟩

private theorem basicSquare_ring_surjective (X : Object H) (a b : X.D.B) (hab : IsCoprime a b) :
    let d := basicSquare X a b
    ∀ r : d.X₁.D.B, ∃ (p : d.X₂.D.B) (q : d.X₃.D.B),
      d.f₁₂.ring p - d.f₁₃.ring q = r := by
  intro d
  let l := localizationArrow X (a * b)
  have h₁ := basicSquare_fac X a b
  have h₂ : d.f₁₃ ≫ d.f₃₄ = l := d.fac.symm.trans h₁
  let := (localizationArrow X a).ring.toAlgebra
  let := (localizationArrow X b).ring.toAlgebra
  let := (localizationArrow X (a * b)).ring.toAlgebra
  have := locAway X a
  have := locAway X b
  have := locAway X (a * b)
  have h := IsLocalization.Away.mayerVietoris_surjective (Bu := (localizationObject X a).D.B)
    (Bv := (localizationObject X b).D.B) (Buv := (localizationObject X (a * b)).D.B) hab
    (ρu := d.f₁₂.ring) (ρv := d.f₁₃.ring)
    (fun x ↦ congrArg (fun k : localizationObject X (a * b) ⟶ X ↦ k.ring x) h₁)
    (fun x ↦ congrArg (fun k : localizationObject X (a * b) ⟶ X ↦ k.ring x) h₂)
  intro r
  obtain ⟨⟨p, q⟩, he⟩ := h r
  exact ⟨p, q, he⟩


end Patching

section Resolution

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

private theorem structure_patch : SurjectiveDifference (crystallineModuleSheaf g) := by
  intro X a b hab d z
  obtain ⟨p, q, h⟩ := basicSquare_ring_surjective X a b hab z.down
  exact ⟨ULift.up p, ULift.up q, congrArg ULift.up h⟩

/-- Exactness on sections of a resolution of `𝒪_cris` by sheaves of modules whose sections extend
along monomorphisms. The exactness hypothesis `hloc` is local. -/
theorem sections_exact {K : ℕ → Sheaf (zariski (trivialSituation g)) (ModuleCat.{u + 1} B)}
    (a : crystallineModuleSheaf g ⟶ K 0) (d : ∀ n, K n ⟶ K (n + 1)) (ha : a ≫ d 0 = 0)
    (hd : ∀ n, d n ≫ d (n + 1) = 0)
    (h₀ : ∀ X (x : (K 0).obj.obj (op X)), (d 0).hom.app _ x = 0 → ∃ y, a.hom.app _ y = x)
    (hloc : ∀ n X (x : (K (n + 1)).obj.obj (op X)), (d (n + 1)).hom.app _ x = 0 →
      Presheaf.imageSieve (d n).hom x ∈ zariski (trivialSituation g) X)
    (hK : ∀ n {U V : Object (trivialSituation g)} (f : U ⟶ V) [Mono f],
      Function.Surjective ((K n).obj.map f.op)) (n : ℕ) :
    ∀ X (x : (K (n + 1)).obj.obj (op X)), (d (n + 1)).hom.app _ x = 0 →
      ∃ y, (d n).hom.app _ y = x := by
  have patch (n : ℕ) : SurjectiveDifference (K n) := by
    intro X a b _ c z
    have h : Mono (c.f₁₂ ≫ localizationArrow X a) :=
      (basicSquare_fac X a b).symm ▸ localization_mono _ _
    have : Mono c.f₁₂ := mono_of_mono c.f₁₂ (localizationArrow X a)
    obtain ⟨x, hx⟩ := hK n c.f₁₂ z
    exact ⟨x, 0, by rw [map_zero, sub_zero]; exact hx⟩
  let E (n : ℕ) := ShortComplex.mk (d n) (d (n + 1)) (hd n)
  apply lifts_of_surjectiveKernelDifference (E n) (hloc n)
  induction n with
  | zero => exact surjectiveKernelDifference_of_exact a (d 0) ha h₀ (structure_patch g)
  | succ n ih =>
    exact surjectiveKernelDifference_of_exact (d n) (d (n + 1)) (hd n)
      (lifts_of_surjectiveKernelDifference (E n) (hloc n) ih) (patch n)

end Resolution

end Masullo.PartII.Chapter2.AffineCup
