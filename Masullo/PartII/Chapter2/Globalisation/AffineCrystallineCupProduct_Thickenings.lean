module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Site

/-! # Thickenings under an algebra and objects of the crystalline site

Complete, Theorem II.2.3.2.1, pp. 166–167. For a `B`-algebra `R` we compare the category of affine
thickenings under `R`, used for `crystallineDiagram`, with the crystalline site of `Spec R` over
`(B, 0)`. An object of the site gives a thickening of its closed affine open. A thickening
`(S, R → S, D)` gives the object of the site with ring `D ×_S R`. The two functors are inverse to
each other up to natural transformations to the identity, so the chains of thickenings and the
chains of objects of the site have the same cohomology.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open scoped Pointwise AlgebraicGeometry

universe u

section PairThickening

/-- A PD base with zero ideal is compatible with every divided power ring over it. -/
theorem isCompatible_of_eq_bot {A B : DividedPowerRing.{u}} (f : A →+* B) (h : A.ideal = ⊥) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have he : B.ideal + A.ideal.map f = B.ideal := by rw [h, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  unfold Crystalline.DividedPowerRing.IsCompatible
  generalize hx : B.ideal + A.ideal.map f = I at he ⊢
  clear hx
  subst I
  exact ⟨B.dividedPowers, DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim),
    (DividedPowers.DPMorphism.id B.dividedPowers).isDPMorphism⟩

variable {P E C : Type u} [CommRing P] [CommRing E] [CommRing C]
  {I : Ideal E} (δ : DividedPowers I) (j : P →+* E) (π : P →+* C)

/-- A pair of ring maps jointly detecting equality transports the divided powers
when the first projection identifies the kernel of the second with the PD ideal. -/
private theorem pairPD
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hj : ∀ x, π x = 0 → j x ∈ I)
    (hs : ∀ b ∈ I, ∃ x, j x = b ∧ π x = 0) :
    ∃ ε : DividedPowers (RingHom.ker π), ε.IsDPMorphism δ j := by
  classical
  let κ := dividedPowersBot C
  have ex (n : ℕ) (x : P) (hx : x ∈ RingHom.ker π) :
      ∃ y, j y = δ.dpow n (j x) ∧ π y = κ.dpow n (π x) := by
    have h : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
    by_cases hn : n = 0
    · subst n
      exact ⟨1, (map_one _).trans (δ.dpow_zero (hj x hx)).symm,
        (map_one _).trans (κ.dpow_zero h).symm⟩
    rw [Ideal.mem_bot.mp (κ.dpow_mem hn h)]
    exact hs _ (δ.dpow_mem hn (hj x hx))
  let d (n : ℕ) (x : P) := if hx : x ∈ RingHom.ker π then (ex n x hx).choose else 0
  have dj (n) {x} (hx : x ∈ RingHom.ker π) : j (d n x) = δ.dpow n (j x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.1
  have dp (n) {x} (hx : x ∈ RingHom.ker π) : π (d n x) = κ.dpow n (π x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.2
  have hp (x) (hx : x ∈ RingHom.ker π) : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
  have hd {n x} (hn : n ≠ 0) (hx : x ∈ RingHom.ker π) : d n x ∈ RingHom.ker π :=
    RingHom.mem_ker.mpr ((dp _ hx).trans (Ideal.mem_bot.mp (κ.dpow_mem hn (hp x hx))))
  refine ⟨{ dpow := d
            dpow_null := fun h => dite_eq_right h
            dpow_zero := ?_
            dpow_one := ?_
            dpow_mem := hd
            dpow_add := ?_
            dpow_mul := ?_
            mul_dpow := ?_
            dpow_comp := ?_ }, ?_⟩
  · intro x hx
    apply he <;> rw [map_one]
    · rw [dj _ hx, δ.dpow_zero (hj x hx)]
    · rw [dp _ hx, κ.dpow_zero (hp x hx)]
  · intro x hx
    exact he _ _ ((dj _ hx).trans (δ.dpow_one (hj x hx)))
      ((dp _ hx).trans (κ.dpow_one (hp x hx)))
  · intro n x y hx hy
    apply he
    · simp only [dj _ (Ideal.add_mem _ hx hy), map_add, δ.dpow_add (hj x hx) (hj y hy),
        map_sum, map_mul, dj _ hx, dj _ hy]
    · simp only [dp _ (Ideal.add_mem _ hx hy), map_add, κ.dpow_add (hp x hx) (hp y hy),
        map_sum, map_mul, dp _ hx, dp _ hy]
  · intro n a x hx
    apply he
    · rw [dj _ (Ideal.mul_mem_left _ a hx), map_mul, δ.dpow_mul (hj x hx), map_mul, map_pow, dj _ hx]
    · rw [dp _ (Ideal.mul_mem_left _ a hx), map_mul, κ.dpow_mul (hp x hx), map_mul, map_pow, dp _ hx]
  · intro m n x hx
    apply he
    · rw [map_mul, dj _ hx, dj _ hx, δ.mul_dpow (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [map_mul, dp _ hx, dp _ hx, κ.mul_dpow (hp x hx), map_mul, map_natCast, dp _ hx]
  · intro m n x hn hx
    apply he
    · rw [dj _ (hd hn hx), dj _ hx, δ.dpow_comp hn (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [dp _ (hd hn hx), dp _ hx, κ.dpow_comp hn (hp x hx), map_mul, map_natCast, dp _ hx]
  · rw [DividedPowers.isDPMorphism_iff]
    exact ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => hj x hx), fun n _ x hx => (dj n hx).symm⟩

private theorem pairBound (ε : DividedPowers (RingHom.ker π))
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hd : ε.IsDPMorphism δ j) (m n : ℕ+) (hb : ((m : ℕ) : E) • δ.pdFiltration n = ⊥) :
    ((m : ℕ) : P) • ε.pdFiltration n = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  apply Ideal.mem_bot.mpr
  apply he
  · rw [smul_eq_mul, map_mul, map_natCast, map_zero]
    apply Ideal.mem_bot.mp
    rw [← hb]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨j y, hd.map_pdFiltration_le n (Ideal.mem_map_of_mem _ hy), rfl⟩
  · rw [smul_eq_mul, map_mul, RingHom.mem_ker.mp (ε.pdFiltration_le_self n.ne_zero hy),
      mul_zero, map_zero]

end PairThickening

section Pulled

variable {A : DividedPowerRing.{u}} (S : CrisBase A) {A' : DividedPowerRing.{u}} {S' : CrisBase A'}
  (T : Cris S') (u' : A →+* T.B) (v : S.R →+* S'.R)

/-- The pullback `D ×_{S'} S` of the ring of a thickening `D → S'` along a map `S → S'` of the
closed parts, with the divided powers of `D`. -/
private structure Pulled where
  D : Cris S
  fst : D.B →+* T.B
  pd : D.B.dividedPowers.IsDPMorphism T.B.dividedPowers fst
  base (a : A) : fst (algebraMap A D.B a) = u' a
  aug (x : D.B) : T.augmentation (fst x) = v (D.augmentation x)
  ext (x y : D.B) : fst x = fst y → D.augmentation x = D.augmentation y → x = y
  lift {C : Type u} [CommRing C] (f : C →+* T.B) (h : C →+* S.R) :
    (∀ c, T.augmentation (f c) = v (h c)) →
      ∃ l : C →+* D.B, (∀ c, fst (l c) = f c) ∧ ∀ c, D.augmentation (l c) = h c

private theorem exists_pulled (hA : A.ideal = ⊥)
    (hu : ∀ a, T.augmentation (u' a) = v (algebraMap A S.R a)) : Nonempty (Pulled S T u' v) := by
  let B := T.B
  let w := T.augmentation.toRingHom
  let P := (w.comp (RingHom.fst B S.R)).eqLocus (v.comp (RingHom.snd B S.R))
  let a := (u'.prod (algebraMap A S.R)).codRestrict P hu
  let : Algebra A P := a.toAlgebra
  let j := (RingHom.fst B S.R).comp P.subtype
  let π : P →ₐ[A] S.R := { __ := (RingHom.snd B S.R).comp P.subtype, commutes' := fun _ => rfl }
  have hπ : Function.Surjective π := fun x => by
    obtain ⟨b, hb⟩ := T.surjective (v x)
    exact ⟨⟨(b, x), hb⟩, rfl⟩
  have he (x y : P) (hj : j x = j y) (hp : π x = π y) : x = y := Subtype.ext (Prod.ext hj hp)
  have hj (x : P) (hx : π x = 0) : j x ∈ B.ideal := by
    rw [show B.ideal = RingHom.ker w from T.ker_eq.symm]
    exact RingHom.mem_ker.mpr (x.property.trans ((congrArg v hx).trans (map_zero v)))
  have hs (b : B) (hb : b ∈ B.ideal) : ∃ x : P, j x = b ∧ π x = 0 := by
    have hw : w b = 0 := RingHom.mem_ker.mp (T.ker_eq.symm ▸ hb)
    exact ⟨⟨(b, 0), hw.trans (map_zero v).symm⟩, rfl, rfl⟩
  obtain ⟨δ, hd⟩ := pairPD B.dividedPowers j π.toRingHom he hj hs
  obtain ⟨m, n, hb⟩ := T.bounded
  let D : Cris S := {
    B := .of P _ δ
    compatible := isCompatible_of_eq_bot _ hA
    augmentation := π
    surjective := hπ
    ker_eq := rfl
    bounded := ⟨m, n, pairBound B.dividedPowers j π.toRingHom δ he hd m n hb⟩ }
  exact ⟨{ D := D
           fst := j
           pd := hd
           base := fun _ => rfl
           aug := fun x => x.property
           ext := he
           lift := fun f g h => ⟨(f.prod g).codRestrict P h, fun _ => rfl, fun _ => rfl⟩ }⟩

variable {S T u' v}

private theorem Pulled.pd_lift (Q : Pulled S T u' v) {C : DividedPowerRing.{u}} (l : C →+* Q.D.B)
    (hl : ∀ x ∈ C.ideal, Q.D.augmentation (l x) = 0)
    (hd : C.dividedPowers.IsDPMorphism T.B.dividedPowers (Q.fst.comp l)) :
    C.dividedPowers.IsDPMorphism Q.D.B.dividedPowers l := by
  have h (x : C) (hx : x ∈ C.ideal) : l x ∈ Q.D.B.ideal :=
    Q.D.ker_eq ▸ RingHom.mem_ker.mpr (hl x hx)
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x => h x), fun n hn x hx => Q.ext _ _ ?_ ?_⟩
  · exact (Q.pd.dpow_comp _ (h x hx)).symm.trans (hd.dpow_comp _ hx)
  · exact (RingHom.mem_ker.mp (Q.D.ker_eq.symm ▸ Q.D.B.dividedPowers.dpow_mem hn (h x hx))).trans
      (hl _ (C.dividedPowers.dpow_mem hn hx)).symm

end Pulled

section Site

variable {B : Type u} [CommRing B] (R : CommAlgCat.{u} B)

/-- The structural map `Spec R → Spec B` of a `B`-algebra. -/
@[expose] def structureMap : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B R))

local notation "H" => trivialSituation (structureMap R)
local notation "Obj" => GlobalCris.Object H

/-- The map from `R` to functions on an open of `Spec R`. -/
@[expose] def toOpen (U : (Spec (CommRingCat.of R)).Opens) : R →+* Γ(Spec (CommRingCat.of R), U) :=
  (((Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

theorem toOpen_restrict {U U' : (Spec (CommRingCat.of R)).Opens} (h : U ≤ U') (x : R) :
    (Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op (toOpen R U' x) = toOpen R U x :=
  (ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_comp
    (homOfLE (le_top : U' ≤ ⊤)).op (homOfLE h).op) _).symm

/-- The two ways of restricting functions of the base to an open of `Spec R` agree. -/
theorem augmentation_scalars (T : Obj) (b : B) :
    T.D.augmentation (crystallineScalars (structureMap R) T b) =
      toOpen R T.chart.U.1 (algebraMap B R b) := by
  let f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B) :=
    structureMap R ≫ Spec.map (CommRingCat.ofHom (RingHom.id B))
  have hf : f = Spec.map (CommRingCat.ofHom (algebraMap B R)) :=
    (congrArg (structureMap R ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  let b' := (Scheme.ΓSpecIso (CommRingCat.of B)).inv b
  refine (T.D.augmentation.commutes _).trans ?_
  have h₁ := f.map_appLE T.chart.over (homOfLE (le_top : T.chart.V.1 ≤ ⊤)).op
  refine (ConcreteCategory.congr_hom h₁ b').trans ?_
  have h₂ : f.appLE ⊤ T.chart.U.1 le_top = f.appTop ≫
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : T.chart.U.1 ≤ ⊤)).op := rfl
  refine (ConcreteCategory.congr_hom h₂ b').trans ?_
  refine congrArg ((Spec (CommRingCat.of R)).presheaf.map (homOfLE _).op) ?_
  rw [hf]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap B R))) b).symm

/-- The ideals of the trivial situation vanish. -/
theorem trivialSituation_ideal {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))
    (c : GlobalCris.Chart (trivialSituation g)) : c.A.ideal = ⊥ := by
  have h := DividedPowerScheme.specDividedPowerIdeal_affine (botDPRing B) c.V
  exact h.symm.trans Ideal.map_bot

/-- Functions on the closed open of an object of the site, as a `B`-algebra. -/
@[expose] def openFunctions (T : Obj) : CommAlgCat.{u} B :=
  letI := ((toOpen R T.chart.U.1).comp (algebraMap B R)).toAlgebra
  CommAlgCat.of B Γ(Spec (CommRingCat.of R), T.chart.U.1)

/-- An object of the crystalline site as a thickening under `R`. -/
@[expose] def toThickening (T : Obj) : Thickening R where
  S := openFunctions R T
  point :=
    letI := ((toOpen R T.chart.U.1).comp (algebraMap B R)).toAlgebra
    CommAlgCat.ofHom { toOpen R T.chart.U.1 with commutes' := fun _ => rfl }
  D :=
    letI : Algebra (botDPRing B) T.D.B := (crystallineScalars (structureMap R) T).toAlgebra
    { B := T.D.B
      compatible := isCompatible_of_eq_bot _ rfl
      augmentation :=
        { __ := T.D.augmentation.toRingHom
          commutes' := augmentation_scalars R T }
      surjective := T.D.surjective
      ker_eq := T.D.ker_eq
      bounded := T.D.bounded }

/-- The functor from the site to thickenings under `R`. -/
@[expose] def siteToThickening : (Obj)ᵒᵖ ⥤ Thickening R where
  obj T := toThickening R T.unop
  map {T T'} q :=
    letI := ((toOpen R T.unop.chart.U.1).comp (algebraMap B R)).toAlgebra
    letI := ((toOpen R T'.unop.chart.U.1).comp (algebraMap B R)).toAlgebra
    { base := CommAlgCat.ofHom
        { ((Spec (CommRingCat.of R)).presheaf.map (homOfLE q.unop.openLE).op).hom with
          commutes' := fun b => toOpen_restrict R q.unop.openLE (algebraMap B R b) }
      under := CommAlgCat.hom_ext (AlgHom.ext fun x => toOpen_restrict R q.unop.openLE x)
      ring :=
        { q.unop.ring with
          commutes' := RingHom.congr_fun (crystallineScalars_comp (structureMap R) q.unop) }
      pd := q.unop.pd
      aug := q.unop.aug_comm }
  map_id T := by
    refine Thickening.Hom.ext ?_ rfl
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_id _) x
  map_comp p q := by
    refine Thickening.Hom.ext ?_ rfl
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_comp
      (homOfLE p.unop.openLE).op (homOfLE q.unop.openLE).op) x

/-- Functions on thickenings restrict to functions on the site. -/
theorem siteToThickening_sections :
    siteToThickening R ⋙ Thickening.sections R = siteFunctions (structureMap R) := by rfl

/-- The chart of `Spec R` given by all of `Spec R` and `Spec B`. -/
private def topChart : GlobalCris.Chart H :=
  ⟨⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩,
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩, le_top⟩

/-- The base part of a thickening read on global functions of `Spec B`. -/
private def topBase (T : Thickening R) : (topChart R).A →+* T.D.B :=
  (algebraMap (botDPRing B) T.D.B).comp (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom

/-- The map `R → S` of a thickening read on global functions of `Spec R`. -/
private def topPoint (T : Thickening R) : (topChart R).base.R →+* T.S :=
  T.point.hom.toRingHom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom

private theorem toOpen_top (x : Γ(Spec (CommRingCat.of R), ⊤)) :
    toOpen R ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom x) = x := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id x
  refine (congrArg ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op) h).trans ?_
  exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_id (op ⊤)) x

private theorem specIso_restrict (A : CommRingCat.{u}) (x : A) :
    (Scheme.ΓSpecIso A).hom ((Spec A).presheaf.map (homOfLE (le_refl ⊤)).op
      ((Scheme.ΓSpecIso A).inv x)) = x := by
  refine (congrArg (Scheme.ΓSpecIso A).hom
    (ConcreteCategory.congr_hom ((Spec A).presheaf.map_id (op ⊤)) _)).trans ?_
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).inv_hom_id x

private theorem hom_toOpen_top (x : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom (toOpen R ⊤ x) = x :=
  specIso_restrict (CommRingCat.of R) x

private theorem top_base (T : Thickening R) (a : (topChart R).A) :
    T.D.augmentation (topBase R T a) =
      topPoint R T (algebraMap (topChart R).A (topChart R).base.R a) := by
  let f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B) :=
    structureMap R ≫ Spec.map (CommRingCat.ofHom (RingHom.id B))
  have hf : f = Spec.map (CommRingCat.ofHom (algebraMap B R)) :=
    (congrArg (structureMap R ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).hom (f.appLE ⊤ ⊤ le_top a) =
      algebraMap B R ((Scheme.ΓSpecIso (CommRingCat.of B)).hom a) := by
    have h₁ : f.appLE ⊤ ⊤ le_top = f.appTop :=
      (congrArg (f.appTop ≫ ·) ((Spec (CommRingCat.of R)).presheaf.map_id (op ⊤))).trans
        (Category.comp_id _)
    rw [h₁, hf]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap B R))) a
  refine (T.D.augmentation.commutes _).trans ?_
  refine Eq.trans ?_ (congrArg T.point.hom h).symm
  exact (T.point.hom.commutes _).symm

private def pulled (T : Thickening R) :
    Pulled (topChart R).base T.D (topBase R T) (topPoint R T) :=
  (exists_pulled _ _ _ _ (trivialSituation_ideal _ _) (top_base R T)).some

/-- A thickening under `R` as an object of the site, with closed part all of `Spec R`. -/
private def toObject (T : Thickening R) : Obj := ⟨topChart R, (pulled R T).D⟩

private theorem exists_objectMap {T T' : Thickening R} (f : T ⟶ T') :
    ∃ l : toObject R T' ⟶ toObject R T,
      ∀ x, (pulled R T').fst (l.ring x) = f.ring ((pulled R T).fst x) := by
  have hc (x : (pulled R T).D.B) : T'.D.augmentation (f.ring ((pulled R T).fst x)) =
      topPoint R T' ((pulled R T).D.augmentation x) := by
    rw [f.aug, (pulled R T).aug]
    exact congrArg (fun t => CommAlgCat.Hom.hom t _) f.under
  obtain ⟨l, h₁, h₂⟩ := (pulled R T').lift (f.ring.toRingHom.comp (pulled R T).fst)
    (pulled R T).D.augmentation.toRingHom hc
  have hid {X : Scheme.{u}} (x : Γ(X, ⊤)) : X.presheaf.map (homOfLE (le_refl ⊤)).op x = x :=
    ConcreteCategory.congr_hom (X.presheaf.map_id _) x
  refine ⟨⟨le_rfl, le_rfl, l, ?_, ?_, ?_⟩, h₁⟩
  · refine (pulled R T').pd_lift l (fun x hx => (h₂ x).trans ?_) ?_
    · exact RingHom.mem_ker.mp ((pulled R T).D.ker_eq.symm ▸ hx)
    · rw [show (pulled R T').fst.comp l = f.ring.toRingHom.comp (pulled R T).fst from
        RingHom.ext h₁]
      exact f.pd.comp _ (pulled R T).pd
  · intro a
    refine (pulled R T').ext _ _ ?_ ?_
    · refine (h₁ _).trans ((congrArg f.ring ((pulled R T).base a)).trans ?_)
      refine (f.ring.commutes _).trans ?_
      refine Eq.trans ?_ ((pulled R T').base _).symm
      exact congrArg (topBase R T') (hid a).symm
    · refine (h₂ _).trans (((pulled R T).D.augmentation.commutes a).trans ?_)
      refine Eq.trans ?_ ((pulled R T').D.augmentation.commutes _).symm
      exact congrArg (algebraMap (topChart R).A (topChart R).base.R) (hid a).symm
  · intro x
    exact (h₂ x).trans (hid _).symm

private theorem objectMap_ext {T : Thickening R} {W : Obj} {p q : toObject R T ⟶ W}
    (h : ∀ x, (pulled R T).fst (p.ring x) = (pulled R T).fst (q.ring x)) : p = q :=
  GlobalCris.Hom.ext (RingHom.ext fun x => (pulled R T).ext _ _ (h x)
    ((p.aug_comm x).trans (q.aug_comm x).symm))

private theorem thickening_ext {T T' : Thickening R} {p q : T ⟶ T'}
    (h : ∀ x, p.ring x = q.ring x) : p = q := by
  refine Thickening.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)) (AlgHom.ext h)
  obtain ⟨x, rfl⟩ := T.D.surjective y
  exact (p.aug x).symm.trans ((congrArg T'.D.augmentation (h x)).trans (q.aug x))

/-- The functor from thickenings under `R` to the site. -/
private def thickeningToSite : Thickening R ⥤ (Obj)ᵒᵖ where
  obj T := op (toObject R T)
  map f := (exists_objectMap R f).choose.op
  map_id T := congrArg Quiver.Hom.op (objectMap_ext R (exists_objectMap R (𝟙 T)).choose_spec)
  map_comp f f' := congrArg Quiver.Hom.op (objectMap_ext R fun x =>
    ((exists_objectMap R (f ≫ f')).choose_spec x).trans
      (((exists_objectMap R f').choose_spec _).trans
        (congrArg f'.ring ((exists_objectMap R f).choose_spec x))).symm)

/-- The map `R → S` of a thickening on functions of the closed part of its object. -/
private def topPointHom (T : Thickening R) : openFunctions R (toObject R T) ⟶ T.S :=
  letI := ((toOpen R (toObject R T).chart.U.1).comp (algebraMap B R)).toAlgebra
  CommAlgCat.ofHom
    { topPoint R T with
      commutes' := fun b => (congrArg T.point.hom (hom_toOpen_top R _)).trans
        (T.point.hom.commutes b) }

/-- The projection from the thickening of the object attached to a thickening. -/
private def thickeningCounit : thickeningToSite R ⋙ siteToThickening R ⟶ 𝟭 (Thickening R) where
  app T :=
    { base := topPointHom R T
      under := CommAlgCat.hom_ext (AlgHom.ext fun x =>
        congrArg T.point.hom (hom_toOpen_top R x))
      ring :=
        { (pulled R T).fst with
          commutes' := fun b => ((pulled R T).base _).trans
            (congrArg (algebraMap (botDPRing B) T.D.B) (specIso_restrict (CommRingCat.of B) b)) }
      pd := (pulled R T).pd
      aug := (pulled R T).aug }
  naturality _ _ f := thickening_ext R (exists_objectMap R f).choose_spec

private theorem topPoint_toThickening (W : Obj) (x : Γ(Spec (CommRingCat.of R), ⊤)) :
    topPoint R (toThickening R W) x =
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : W.chart.U.1 ≤ ⊤)).op x :=
  (toOpen_restrict R le_top _).symm.trans (congrArg _ (toOpen_top R x))

/-- The projection from the object attached to the thickening of an object of the site. -/
private def siteCounitMap (W : Obj) : W ⟶ toObject R (toThickening R W) where
  baseLE := le_top
  openLE := le_top
  ring := (pulled R (toThickening R W)).fst
  pd := (pulled R (toThickening R W)).pd
  base_comm a := by
    refine ((pulled R (toThickening R W)).base a).trans ?_
    exact congrArg (fun t => algebraMap W.chart.A W.D.B
      ((Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : W.chart.V.1 ≤ ⊤)).op t))
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of B)).hom_inv_id a)
  aug_comm x := ((pulled R (toThickening R W)).aug x).trans (topPoint_toThickening R W _)

private def siteCounit : siteToThickening R ⋙ thickeningToSite R ⟶ 𝟭 (Obj)ᵒᵖ where
  app W := (siteCounitMap R W.unop).op
  naturality _ _ q := congrArg Quiver.Hom.op (GlobalCris.Hom.ext
    (RingHom.ext (exists_objectMap R ((siteToThickening R).map q)).choose_spec))

/-- The chains of thickenings under `R` restrict to the chains of objects of the site. -/
@[expose] def restrictChains :
    Thickening.chainAlgebras R ⟶ chains (siteFunctions (structureMap R)) :=
  pullChains (F' := Thickening.sections R) (siteToThickening R)
    (𝟙 (siteToThickening R ⋙ Thickening.sections R))

/-- Restriction of chains of thickenings to chains of objects of the crystalline site is a
quasi-isomorphism. -/
theorem restrictChains_quasiIso : QuasiIso (algebraCochains.map (restrictChains R)) :=
  pullChains_quasiIso (Thickening.sections R) (siteToThickening R) (thickeningToSite R)
    (thickeningCounit R) (siteCounit R) fun _ => thickening_ext R fun _ => rfl

end Site

end Masullo.PartII.Chapter2.AffineCup
