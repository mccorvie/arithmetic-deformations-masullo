module

public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Etale

/-!
# Comparing the two toric q-PD envelope problems

Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113, and Ch Proposition 1.1.2,
pp. 2–3. In either presenter, maps to pointed pairs over a given test
are classified by the same tuples of differences. On tests with bijective
point these are exactly the arrows from the named toric lift. Consequently
the universal property for either presenter is the same coproduct diagram.

This compares universal properties. Existence, relative complete flatness
of the envelope and its PD reduction are separate questions.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChToric

open CategoryTheory TauCeti DeltaRing ToricPresenter
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise

local instance instChEnvelopeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
  {F : ZFrame d R} {T U E : Test p R}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "π(" U ")" => Ideal.Quotient.mk (QPDTest.ideal (Test.pair U))
local notation "δmap(" U "," f ")" => @IsDeltaMap p.val _ _ B(U) _ _ (QPDTest.delta (Test.pair U)) f

/-- The common evaluation problem for the differences. -/
structure Presenter (b : Coordinates T F) where
  A : Type
  [ring : CommRing A]
  [deltaRing : DeltaRing p.val A]
  coeff : B(T) →+* A
  diff : Fin d → A
  toric : ∀ i, delta p.val (diff i + coeff (b.a i)) = 0
  eval : ∀ {Y : Test p R} (v : T ⟶ Y) (z : Fin d → B(Y)),
    (∀ i, z i ∈ Y.pair.ideal) → (∀ i, Y.pair.delta.delta (z i + ρ(v) (b.a i)) = 0) →
    ∃! f : A →+* B(Y), δmap(Y,f) ∧ f.comp coeff = ρ(v) ∧ ∀ i, f (diff i) = z i

attribute [instance] Presenter.ring Presenter.deltaRing

/-- The completed polynomial ring with differences Tᵢ − aᵢ. -/
@[expose] def polynomial (b : Coordinates T F) : Presenter b where
  A := ToricPresenter T F
  coeff := base T F
  diff := eps b
  toric i := by rw [eps_add, t_delta]
  eval := by
    intro Y v z _ ht
    let := Y.pair.delta
    obtain ⟨f,⟨fd,fc,ft⟩,fu⟩ := ToricPresenter.lift F v (fun i => z i + ρ(v) (b.a i)) ht
    refine ⟨f, ⟨fd,fc,fun i => ?_⟩, ?_⟩
    · apply add_right_cancel (b := f (base T F (b.a i)))
      rw [← map_add, eps_add, ft]
      exact congrArg (z i + ·) (RingHom.congr_fun fc _).symm
    rintro g ⟨gd,gc,gt⟩
    apply fu
    refine ⟨gd,gc,fun i => ?_⟩
    rw [← eps_add b i, map_add, gt]
    exact congrArg (z i + ·) (RingHom.congr_fun gc _)

/-- The full series presenter in Ch, with the δ-structure transported from
the completion in the joint ideal. -/
@[expose] def series (b : Coordinates T F) : Presenter b :=
  letI := T.pair.delta
  letI := precision_complete T
  letI := seriesDelta (precision_fg T) (precision_p T) b.a
  { A := MvPowerSeries (Fin d) B(T)
    coeff := MvPowerSeries.C
    diff := MvPowerSeries.X
    toric := series_toric (precision_fg T) (precision_p T) b.a
    eval := by
      intro Y v z hz ht
      let := Y.pair.delta
      have := precision_complete Y
      exact series_lift (precision_fg T) (precision_p T) b.a
        (show IsDeltaMap p.val ρ(v) from ⟨v.hom.map_delta⟩)
        (precision_map v).le z (fun i => ⟨p.val,pd_pow Y (hz i)⟩) ht }

namespace Presenter

variable {b : Coordinates T F}

/-- A δ-map under the coefficient arrow carrying all differences into the q-PD ideal. -/
@[expose] def Over (P : Presenter b) (v : T ⟶ U) (f : P.A →+* B(U)) : Prop :=
  δmap(U,f) ∧ f.comp P.coeff = ρ(v) ∧ ∀ i, f (P.diff i) ∈ U.pair.ideal

/-- A map over the base sends each translated toric coordinate to a rank-one element. -/
theorem rankOne {P : Presenter b} {v : T ⟶ U} {f : P.A →+* B(U)} (hf : P.Over v f)
    (i : Fin d) : U.pair.delta.delta (f (P.diff i) + ρ(v) (b.a i)) = 0 := by
  let := U.pair.delta
  have h := hf.1.map_delta (P.diff i + P.coeff (b.a i))
  rw [P.toric, map_zero, map_add, ← RingHom.comp_apply f P.coeff, hf.2.1] at h
  exact h.symm

/-- Coordinatewise density gives the unique matching map on the other presenter. -/
theorem transfer {P : Presenter b} (Q : Presenter b) {v : T ⟶ U} {f : P.A →+* B(U)}
    (hf : P.Over v f) :
    ∃! g : Q.A →+* B(U), Q.Over v g ∧ ∀ i, g (Q.diff i) = f (P.diff i) := by
  obtain ⟨g,⟨gd,gc,ge⟩,gu⟩ := Q.eval v _ hf.2.2 (rankOne hf)
  exact ⟨g,⟨⟨gd,gc,fun i => by rw [ge]; exact hf.2.2 i⟩,ge⟩,
    fun u hu => gu u ⟨hu.1.1,hu.1.2.1,hu.2⟩⟩

/-- The map of the toric lift associated to a presenter map, as an actual
arrow of the pointed site. -/
theorem arrow {P : Presenter b} (a : Lift p F) (hU : Function.Bijective U.point)
    {v : T ⟶ U} {f : P.A →+* B(U)} (hf : P.Over v f) :
    ∃! w : a.T ⟶ U, ∀ i, ρ(w) (parameter a i) = f (P.diff i) + ρ(v) (b.a i) := by
  apply toric_arrow a hU _ _ (rankOne hf)
  intro i
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hf.2.2 i), zero_add]
  exact (v.point _ _ (b.lift i).symm).symm

/-- Conversely the actual leg out of the framed lift prescribes the unique
map on the presenter, by the difference formula of Ch, p. 3. -/
theorem ofArrow (P : Presenter b) (a : Lift p F) (v : T ⟶ U) (w : a.T ⟶ U) :
    ∃! f : P.A →+* B(U), P.Over v f ∧
      ∀ i, ρ(w) (parameter a i) = f (P.diff i) + ρ(v) (b.a i) := by
  let z := fun i => ρ(w) (parameter a i) - ρ(v) (b.a i)
  have hz (i) : z i ∈ U.pair.ideal := by
    apply Ideal.Quotient.eq.mp
    exact (w.point _ _ (parameter_residue a i).symm).symm.trans (v.point _ _ (b.lift i).symm)
  have ht (i) : U.pair.delta.delta (z i + ρ(v) (b.a i)) = 0 := by
    rw [show z i + ρ(v) (b.a i) = ρ(w) (parameter a i) from sub_add_cancel _ _]
    exact (w.hom.map_delta _).symm.trans (by rw [parameter_delta, map_zero])
  obtain ⟨f,⟨fd,fc,fe⟩,fu⟩ := P.eval v z hz ht
  refine ⟨f, ⟨⟨fd,fc,fun i => by rw [fe]; exact hz i⟩,
    fun i => by rw [fe]; exact (sub_add_cancel _ _).symm⟩, ?_⟩
  rintro g ⟨hg,h⟩
  exact fu g ⟨hg.1,hg.2.1,fun i => (sub_eq_iff_eq_add.mpr (h i)).symm⟩

/-- The q-PD envelope mapping property for a specified class of receiving tests. -/
@[expose] def IsEnvelopeOn (P : Presenter b) (targets : Test p R → Prop)
    (j : T ⟶ E) (f : P.A →+* B(E)) : Prop :=
  P.Over j f ∧ ∀ (Y : Test p R), targets Y →
    ∀ (v : T ⟶ Y) (g : P.A →+* B(Y)), P.Over v g →
      ∃! u : E ⟶ Y, j ≫ u = v ∧ ρ(u).comp f = g

/-- The envelope property against the Ch tests with bijective point. -/
@[expose] def IsEnvelope (P : Presenter b) (j : T ⟶ E) (f : P.A →+* B(E)) : Prop :=
  P.IsEnvelopeOn (fun Y => Function.Bijective Y.point) j f

private theorem factors {P : Presenter b} {j : T ⟶ E} {v : T ⟶ U} {u : E ⟶ U}
    {f : P.A →+* B(E)} {g : P.A →+* B(U)} (hf : P.Over j f) (hg : P.Over v g)
    (hu : j ≫ u = v) (he : ∀ i, ρ(u) (f (P.diff i)) = g (P.diff i)) :
    ρ(u).comp f = g := by
  let := E.pair.delta
  let := U.pair.delta
  have hd : IsDeltaMap p.val ρ(u) := ⟨u.hom.map_delta⟩
  apply (P.eval v _ hg.2.2 (rankOne hg)).unique _ ⟨hg.1,hg.2.1,fun _ => rfl⟩
  refine ⟨hd.comp hf.1, ?_, he⟩
  rw [RingHom.comp_assoc, hf.2.1, ← hu]
  rfl

/-- Matching the differences identifies the entire envelope mapping property,
including uniqueness of the induced arrow over the coefficient test. -/
theorem envelope_iff (targets : Test p R → Prop) {P Q : Presenter b} {j : T ⟶ E}
    {f : P.A →+* B(E)} {g : Q.A →+* B(E)} (hf : P.Over j f) (hg : Q.Over j g)
    (he : ∀ i, f (P.diff i) = g (Q.diff i)) :
    P.IsEnvelopeOn targets j f ↔ Q.IsEnvelopeOn targets j g := by
  suffices h : ∀ {P Q : Presenter b} {f : P.A →+* B(E)} {g : Q.A →+* B(E)},
      Q.Over j g → (∀ i, f (P.diff i) = g (Q.diff i)) →
      P.IsEnvelopeOn targets j f → Q.IsEnvelopeOn targets j g from
    ⟨h hg he, h hf (fun i => (he i).symm)⟩
  intro P Q f g hq eq hp
  refine ⟨hq, ?_⟩
  intro Y hY v t ht
  obtain ⟨s,⟨hs,es⟩,_⟩ := transfer P ht
  obtain ⟨u,⟨hu,eu⟩,uniq⟩ := hp.2 Y hY v s hs
  refine ⟨u,⟨hu,factors hq ht hu (fun i => ?_)⟩,?_⟩
  · rw [← eq, ← RingHom.comp_apply, eu, es]
  rintro w ⟨hw,ew⟩
  refine uniq w ⟨hw,factors hp.1 hs hw (fun i => ?_)⟩
  rw [eq, ← RingHom.comp_apply, ew, es]

section Coproduct

variable {P : Presenter b} {j : T ⟶ E} {f : P.A →+* B(E)} {a : Lift p F} {w : a.T ⟶ E}

private theorem factors_iff (hf : P.Over j f)
    (hw : ∀ i, ρ(w) (parameter a i) = f (P.diff i) + ρ(j) (b.a i))
    {v : T ⟶ U} {g : P.A →+* B(U)} (hg : P.Over v g) {r : a.T ⟶ U}
    (hr : ∀ i, ρ(r) (parameter a i) = g (P.diff i) + ρ(v) (b.a i))
    {u : E ⟶ U} (hu : j ≫ u = v) : ρ(u).comp f = g ↔ w ≫ u = r := by
  have e (i) : ρ(w ≫ u) (parameter a i) = ρ(u) (f (P.diff i)) + ρ(v) (b.a i) := by
    change ρ(u) (ρ(w) (parameter a i)) = _
    rw [hw, map_add, ← hu]
    rfl
  constructor
  · intro h
    apply arrow_ext a
    intro i
    rw [e, hr, ← RingHom.comp_apply, h]
  intro h
  apply factors hf hg hu
  intro i
  have hi := e i
  rw [h, hr, add_left_inj] at hi
  exact hi.symm

/-- Paper: Ch Proposition 1.1.2, p. 3. For the specified framed leg the
envelope property is precisely the coproduct property against Ch tests.
Both triangles are equalities of arrows in the pointed site. -/
theorem envelope_iff_coproduct (hf : P.Over j f)
    (hw : ∀ i, ρ(w) (parameter a i) = f (P.diff i) + ρ(j) (b.a i)) :
    P.IsEnvelope j f ↔ ∀ (Y : Test p R), Function.Bijective Y.point →
      ∀ (v : T ⟶ Y) (r : a.T ⟶ Y), ∃! u : E ⟶ Y, j ≫ u = v ∧ w ≫ u = r := by
  constructor
  · intro h Y hY v r
    obtain ⟨g,⟨hg,hr⟩,_⟩ := P.ofArrow a v r
    obtain ⟨u,⟨hu,he⟩,uniq⟩ := h.2 Y hY v g hg
    exact ⟨u,⟨hu,(factors_iff hf hw hg hr hu).mp he⟩, fun t ht =>
      uniq t ⟨ht.1,(factors_iff hf hw hg hr ht.1).mpr ht.2⟩⟩
  intro h
  refine ⟨hf,?_⟩
  intro Y hY v g hg
  obtain ⟨r,hr,_⟩ := arrow a hY hg
  obtain ⟨u,⟨hu,he⟩,uniq⟩ := h Y hY v r
  exact ⟨u,⟨hu,(factors_iff hf hw hg hr hu).mpr he⟩, fun t ht =>
    uniq t ⟨ht.1,(factors_iff hf hw hg hr ht.1).mp ht.2⟩⟩

end Coproduct

end Presenter

/-- Restrict a map on the full series presenter along the canonical δ-map. -/
theorem restrict_series {b : Coordinates T F} {j : T ⟶ E}
    {g : MvPowerSeries (Fin d) B(T) →+* B(E)} (hg : (series b).Over j g) :
    (polynomial b).Over j (g.comp (toSeries b)) := by
  let := T.pair.delta
  let := E.pair.delta
  have := precision_complete T
  let := seriesDelta (precision_fg T) (precision_p T) b.a
  have hgd : IsDeltaMap p.val g := hg.1
  refine ⟨hgd.comp (toSeries_delta b), ?_, ?_⟩
  · change (g.comp (toSeries b)).comp (base T F) = _
    rw [RingHom.comp_assoc, toSeries_base]
    exact hg.2.1
  intro i
  change g (toSeries b (eps b i)) ∈ _
  rw [toSeries_eps]
  exact hg.2.2 i

/-- A q-PD test map on the polynomial presenter extends uniquely across
the canonical comparison map to the entire series ring. -/
theorem extend_series {b : Coordinates T F} {j : T ⟶ E}
    {f : ToricPresenter T F →+* B(E)} (hf : (polynomial b).Over j f) :
    ∃! g : MvPowerSeries (Fin d) B(T) →+* B(E), (series b).Over j g ∧
      g.comp (toSeries b) = f := by
  obtain ⟨g,⟨hg,he⟩,hu⟩ := Presenter.transfer (series b) hf
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · apply (Presenter.transfer (polynomial b) hf).unique _ ⟨hf, fun _ => rfl⟩
    refine ⟨restrict_series hg, fun i => ?_⟩
    change g (toSeries b (eps b i)) = _
    rw [toSeries_eps]
    exact he i
  rintro u ⟨h,hu'⟩
  apply hu
  refine ⟨h, fun i => ?_⟩
  change u (MvPowerSeries.X i) = f (eps b i)
  rw [← toSeries_eps b i, ← RingHom.comp_apply, hu']

/-- Paper: Ch Proposition 1.1.2, p. 3, in the toric setting of Complete
I.3.5.6.2. Every polynomial envelope has a unique full series map with the
same differences, and the latter has the identical universal property. -/
theorem envelope_comparison {b : Coordinates T F} {j : T ⟶ E}
    {f : ToricPresenter T F →+* B(E)} (hf : (polynomial b).Over j f) :
    ∃! g : MvPowerSeries (Fin d) B(T) →+* B(E), (series b).Over j g ∧
      (∀ i, g (MvPowerSeries.X i) = f (eps b i)) ∧
      (∀ targets, (polynomial b).IsEnvelopeOn targets j f ↔ (series b).IsEnvelopeOn targets j g) := by
  obtain ⟨g,⟨hg,he⟩,hu⟩ := Presenter.transfer (series b) hf
  exact ⟨g,⟨hg,he,fun targets => Presenter.envelope_iff targets hf hg (fun i => (he i).symm)⟩,
    fun w hw => hu w ⟨hw.1,hw.2.1⟩⟩

/-- The leg into the envelope sends the very coordinates used by
`Lift.toric` to the images of the polynomial generators. -/
theorem polynomial_arrow {b : Coordinates T F} (a : Lift p F) (hE : Function.Bijective E.point)
    {j : T ⟶ E} {f : ToricPresenter T F →+* B(E)} (hf : (polynomial b).Over j f) :
    ∃! w : a.T ⟶ E, ∀ i, ρ(w) (parameter a i) = f (t T F i) := by
  obtain ⟨w,hw,_⟩ := Presenter.arrow a hE hf
  have he (i) : ρ(w) (parameter a i) = f (t T F i) := by
    rw [hw, ← eps_add b i, map_add]
    exact congrArg (f (eps b i) + ·) (RingHom.congr_fun hf.2.1 _).symm
  exact ⟨w,he,fun u hu => arrow_ext a (fun i => (hu i).trans (he i).symm)⟩

end Masullo.ADII.Scholze.PComplete.ChToric
