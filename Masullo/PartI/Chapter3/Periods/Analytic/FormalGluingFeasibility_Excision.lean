module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Square
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportEtale
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCechBaseRings
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Étale excision for cochains supported on the special fibre

Paper: Complete Theorem I.3.5.3.2, p. 103. This is the étale-neighbourhood part of
the formal gluing square of Bhatt–Mathew, *The arc-topology*, Proposition 6.4. If
`R ⟶ S` is étale and induces an isomorphism modulo `p`, then the torsion étale
cochains supported on the special fibre are the same for `R` and `S`. We use no arc
descent. Passage to the `p`-adic completion is a different statement, see
`ArcSupport.etale_support`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
universe w v u u'


section Points
variable {X U V T : Scheme.{u}} (i : U ⟶ X) (q : V ⟶ X)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Each field-valued point of `X` whose image is
outside `U` lifts uniquely to `V`. -/
@[expose] public def PointsLiftOff : Prop :=
  ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ X),
    (∀ z, t z ∉ Set.range i) → ∃! l : Spec (CommRingCat.of K) ⟶ V, l ≫ q = t

private theorem two_cover [Etale i] [Etale q] (h : ∀ x : X, x ∈ Set.range i ∨ x ∈ Set.range q) :
    Sieve.ofTwoArrows i q ∈ Scheme.etaleTopology X := by
  apply Precoverage.generate_mem_toGrothendieck
  refine (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun x ↦ ?_, ?_⟩
  · rcases h x with h | h
    · exact ⟨WalkingPair.left, h⟩
    · exact ⟨WalkingPair.right, h⟩
  · rintro (_ | _) <;> assumption

variable {i q}

private theorem cover [Etale i] [Etale q] (h : PointsLiftOff i q) :
    Sieve.ofTwoArrows i q ∈ Scheme.etaleTopology X := by
  refine two_cover i q fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
  obtain ⟨l, hl, _⟩ := h (X.residueField x) (X.fromSpecResidueField x)
    (fun z ↦ by rwa [Scheme.fromSpecResidueField_apply])
  let z : Spec (X.residueField x) := IsLocalRing.closedPoint _
  refine ⟨l z, ?_⟩
  rw [← Scheme.Hom.comp_apply, hl, Scheme.fromSpecResidueField_apply]

private theorem equal [Etale i] [Etale q] (h : PointsLiftOff i q) :
    LocallyEqualOff Scheme.etaleTopology.{u} i q := by
  intro W a b hab
  let d : W ⟶ pullback q q := pullback.lift a b hab
  have : Etale (pullback.diagonal q) := inferInstanceAs <| Etale (pullback.diagonal q)
  let e := pullback.fst d (pullback.diagonal q)
  let j := pullback.fst (a ≫ q) i
  have h₁ : e ≫ a = pullback.snd d (pullback.diagonal q) := by
    have := pullback.condition (f := d) (g := pullback.diagonal q) =≫ pullback.fst q q
    simpa [d] using this
  have h₂ : e ≫ b = pullback.snd d (pullback.diagonal q) := by
    have := pullback.condition (f := d) (g := pullback.diagonal q) =≫ pullback.snd q q
    simpa [d] using this
  refine ⟨Sieve.ofTwoArrows j e, two_cover j e fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ ?_, ?_⟩
  · let r := W.fromSpecResidueField w
    have hr (z) : r z = w := Scheme.fromSpecResidueField_apply w z
    obtain ⟨l, _, hl⟩ := h (W.residueField w) (r ≫ a ≫ q) (fun z hz ↦ hw (by
      rw [Scheme.Hom.comp_apply, hr] at hz
      change w ∈ Set.range (pullback.fst (a ≫ q) i)
      rw [Scheme.Pullback.range_fst]
      exact hz))
    have hr' : r ≫ a = r ≫ b := (hl _ (Category.assoc _ _ _)).trans
      (hl _ (by simp only [Category.assoc, hab])).symm
    let m : Spec (W.residueField w) ⟶ pullback d (pullback.diagonal q) :=
      pullback.lift r (r ≫ a) (by
        apply pullback.hom_ext <;> simp [d, hr'])
    let z : Spec (W.residueField w) := IsLocalRing.closedPoint _
    refine ⟨m z, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, hr]
  · have left (Z : Scheme.{u}) (l : Z ⟶ pullback (a ≫ q) i) :
        (l ≫ pullback.snd (a ≫ q) i) ≫ i = (l ≫ j) ≫ a ≫ q := by
      simp only [j, Category.assoc, pullback.condition]
    have right (Z : Scheme.{u}) (l : Z ⟶ pullback d (pullback.diagonal q)) :
        (l ≫ e) ≫ a = (l ≫ e) ≫ b := by
      simp only [Category.assoc, h₁, h₂]
    rintro Z k ⟨_, l, _, ⟨_ | _⟩, rfl⟩
    · exact Or.inr ⟨_, left Z l⟩
    · exact Or.inl (right Z l)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An open immersion and an étale map satisfying the
pointwise condition give a pullback square of sections of any étale sheaf. -/
public theorem scheme_square {a : T ⟶ U} {b : T ⟶ V} [IsOpenImmersion i] [Etale q]
    (sq : IsPullback a b i q) (h : PointsLiftOff i q)
    {A : Type u'} [Category.{w} A] (F : Sheaf Scheme.etaleTopology.{u} A) :
    IsPullback (F.obj.map i.op) (F.obj.map q.op) (F.obj.map a.op) (F.obj.map b.op) :=
  site_square F.obj F.property sq (cover h) (equal h)

end Points

section Rings
variable (p : ℕ) {R S : CommRingCat.{u}} (f : R ⟶ S)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An étale ring map inducing an isomorphism modulo
`p`. -/
public structure SpecialNeighbourhood : Prop where
  etale : f.hom.Etale
  special : Function.Bijective ((Sharp.modFunctor p).map f).hom

variable {f}

/-- A test ring in which `p` vanishes sees no difference between the two rings. -/
private theorem tests (h : SpecialNeighbourhood p f) {K : CommRingCat.{u}}
    (hp : (p : K) = 0) (g : R ⟶ K) :
    ∃! l : S ⟶ K, f ≫ l = g := by
  have hv (A : CommRingCat.{u}) (r : A ⟶ K) : ∀ x ∈ Ideal.span {(p : A)}, r.hom x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, hp, zero_mul]
  let e : (R ⧸ Ideal.span {(p : R)}) ≃+* (S ⧸ Ideal.span {(p : S)}) :=
    RingEquiv.ofBijective _ h.special
  have he (x : R) : e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f.hom x) := rfl
  let g' := Ideal.Quotient.lift (Ideal.span {(p : R)}) g.hom (hv R g)
  have hg (x : R) : g' (Ideal.Quotient.mk _ x) = g.hom x := rfl
  refine ⟨CommRingCat.ofHom ((g'.comp e.symm.toRingHom).comp (Ideal.Quotient.mk _)), ?_, ?_⟩
  · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    change g' (e.symm (Ideal.Quotient.mk _ (f.hom x))) = g.hom x
    rw [← he, e.symm_apply_apply, hg]
  · intro l hl
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨y, hy⟩ := e.surjective (Ideal.Quotient.mk _ x)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change _ = g' (e.symm (Ideal.Quotient.mk _ x))
    rw [← hy, e.symm_apply_apply, hg, ← hl]
    have := hv S l _ ((Ideal.Quotient.eq (I := Ideal.span {(p : S)})).mp hy)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm

private theorem open_away (R : CommRingCat.{u}) :
    IsOpenImmersion (Spec.map ((toAway p).app R)) :=
  inferInstanceAs (IsOpenImmersion (Spec.map
    (CommRingCat.ofHom (algebraMap R (Localization.Away (p : R))))))

private theorem points (h : SpecialNeighbourhood p f) :
    PointsLiftOff (Spec.map ((toAway p).app R)) (Spec.map f) := by
  intro K _ t ht
  obtain ⟨g, rfl⟩ := Spec.map_surjective t
  have hp : (p : K) = 0 := by
    by_contra hp
    let l : Localization.Away (p : R) →+* K := IsLocalization.Away.lift (p : R) (g := g.hom)
      (by rw [map_natCast]; exact Ne.isUnit hp)
    have hl₀ (x : R) : l (algebraMap R _ x) = g.hom x := IsLocalization.Away.lift_eq (p : R) _ x
    let z : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
    let l' : (away p).obj R ⟶ CommRingCat.of K := CommRingCat.ofHom l
    have hl : (toAway p).app R ≫ l' = g :=
      CommRingCat.hom_ext (RingHom.ext hl₀)
    refine ht z ⟨Spec.map l' z, ?_⟩
    rw [← hl, Spec.map_comp]
    rfl
  obtain ⟨l, hl, hu⟩ := tests p h (K := CommRingCat.of K) hp g
  refine ⟨Spec.map l, by dsimp only; rw [← Spec.map_comp, hl], fun k hk ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Spec.map_surjective k
  rw [← Spec.map_comp] at hk
  rw [hu k (Spec.map_injective hk)]

private theorem away_loc (R : CommRingCat.{u}) :
    @IsLocalization.Away R _ (p : R) ((away p).obj R) _ ((toAway p).app R).hom.toAlgebra := by
  change @IsLocalization.Away R _ (p : R) (Localization.Away (p : R)) _
    (algebraMap R (Localization.Away (p : R))).toAlgebra
  rw [toAlgebra_algebraMap]
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Sections over `Spec R` are pairs of sections over
`Spec R[1/p]` and `Spec S` which agree over `Spec S[1/p]`. -/
public theorem ring_square (h : SpecialNeighbourhood p f) {A : Type u'} [Category.{w} A]
    (F : Sheaf Scheme.etaleTopology.{u} A) :
    IsPullback (F.obj.map (Spec.map ((toAway p).app R)).op) (F.obj.map (Spec.map f).op)
      (F.obj.map (Spec.map ((away p).map f)).op) (F.obj.map (Spec.map ((toAway p).app S)).op) := by
  have : IsOpenImmersion (Spec.map ((toAway p).app R)) := open_away p R
  have : Etale (Spec.map f) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h.etale
  have sq : IsPushout ((toAway p).app R) f ((away p).map f) ((toAway p).app S) :=
    ArcCechBase.away p _ _ _ _ ((toAway p).naturality f).symm (away_loc p R) (away_loc p S)
  have sq' : IsPullback (Spec.map ((away p).map f)) (Spec.map ((toAway p).app S))
      (Spec.map ((toAway p).app R)) (Spec.map f) := (sq.op.map Scheme.Spec).flip
  exact scheme_square sq' (points p h) F

end Rings

section Support
open HomologicalComplex Generic TorsionTotal

section Torsion
variable {A : Type*} [Category* A] [Abelian A] (m : ℕ)

private def inc (W : A) : (torsion m A).obj W ⟶ W := kernel.ι (m • 𝟙 W)

private instance incMono (W : A) : Mono (inc m W) :=
  inferInstanceAs (Mono (kernel.ι (m • 𝟙 W)))

private theorem inc_nat {X Y : A} (f : X ⟶ Y) : (torsion m A).map f ≫ inc m Y = inc m X ≫ f :=
  part_natural m f

private theorem inc_zero {E W : A} (x : E ⟶ (torsion m A).obj W) : m • (x ≫ inc m W) = 0 := by
  have h : m • inc m W = 0 := by
    have := kernel.condition (m • 𝟙 W)
    rwa [Preadditive.comp_nsmul, Category.comp_id] at this
  rw [← Preadditive.comp_nsmul, h, comp_zero]

private theorem inc_lift {E W : A} (x : E ⟶ W) (h : m • x = 0) : ∃ y, y ≫ inc m W = x :=
  ⟨kernel.lift _ x (by rw [Preadditive.comp_nsmul, Category.comp_id, h]), kernel.lift_ι _ _ _⟩

private theorem torsion_pullback {P X Y Z : A} {a : P ⟶ X} {b : P ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (h : IsPullback a b c d) :
    IsPullback ((torsion m A).map a) ((torsion m A).map b)
      ((torsion m A).map c) ((torsion m A).map d) := by
  have w : (torsion m A).map a ≫ (torsion m A).map c =
      (torsion m A).map b ≫ (torsion m A).map d := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h.w]
  have ex (s : PullbackCone ((torsion m A).map c) ((torsion m A).map d)) :
      ∃ l : s.pt ⟶ (torsion m A).obj P, l ≫ (torsion m A).map a = s.fst ∧
        l ≫ (torsion m A).map b = s.snd := by
    have e : (s.fst ≫ inc m X) ≫ c = (s.snd ≫ inc m Y) ≫ d := by
      rw [Category.assoc, Category.assoc, ← inc_nat, ← inc_nat, s.condition_assoc]
    obtain ⟨l, hl⟩ := inc_lift m (h.lift _ _ e) (by
      apply h.hom_ext
      · rw [Preadditive.nsmul_comp, h.lift_fst, inc_zero, zero_comp]
      · rw [Preadditive.nsmul_comp, h.lift_snd, inc_zero, zero_comp])
    refine ⟨l, (cancel_mono (inc m X)).mp ?_, (cancel_mono (inc m Y)).mp ?_⟩
    · rw [Category.assoc, inc_nat, reassoc_of% hl, h.lift_fst]
    · rw [Category.assoc, inc_nat, reassoc_of% hl, h.lift_snd]
  choose l h₁ h₂ using ex
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ l h₁ h₂ fun s t ha hb ↦ ?_⟩⟩
  apply (cancel_mono (inc m P)).mp
  apply h.hom_ext
  · rw [Category.assoc, Category.assoc, ← inc_nat, reassoc_of% ha, reassoc_of% h₁ s]
  · rw [Category.assoc, Category.assoc, ← inc_nat, reassoc_of% hb, reassoc_of% h₂ s]

end Torsion

variable (p m : ℕ) {R S : CommRingCat.{u}} {f : R ⟶ S}

private theorem etale_eval (m i : ℕ) :
    etale.{u} m ⋙ eval _ (.up ℕ) i =
      opOp _ ⋙ Scheme.Spec.op ⋙ (integers.cocomplex.X i).obj ⋙ torsion m _ := by
  rw [← Big.evaluate_eval]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The same square for the torsion étale cochains in
each degree. -/
public theorem etale_square (h : SpecialNeighbourhood p f) (n : ℕ) :
    IsPullback (((restriction p (etale.{u} m)).app R).f n) (((etale.{u} m).map f).f n)
      (((away p ⋙ etale.{u} m).map f).f n) (((restriction p (etale.{u} m)).app S).f n) := by
  have := torsion_pullback m (ring_square p h (integers.{u}.cocomplex.X n))
  have e := etale_eval.{u} m n
  change IsPullback ((etale m ⋙ eval _ (.up ℕ) n).map ((toAway p).app R))
    ((etale m ⋙ eval _ (.up ℕ) n).map f)
    ((etale m ⋙ eval _ (.up ℕ) n).map ((away p).map f))
    ((etale m ⋙ eval _ (.up ℕ) n).map ((toAway p).app S))
  rw [e]
  exact this

private theorem nat_apply {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (t : F ⟶ G) {A B : CommRingCat.{u}} (a : A ⟶ B) (n : ℕ) (x : (F.obj A).X n) :
    (t.app B).f n ((F.map a).f n x) = (G.map a).f n ((t.app A).f n x) :=
  DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom (t.f n)) (t.naturality a)) x

private theorem kernel_bijective {K F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (k : K ⟶ F) (s : F ⟶ G) (w : k ≫ s = 0) (hs : (ShortComplex.mk k s w).ShortExact) (n : ℕ)
    (h : IsPullback ((s.app R).f n) ((F.map f).f n) ((G.map f).f n) ((s.app S).f n)) :
    Function.Bijective ((K.map f).f n) := by
  have hshort (R : CommRingCat.{u}) := (hs.map_of_exact ((evaluation _ _).obj R)).map_of_exact
    (HomologicalComplex.eval _ (.up ℕ) n)
  have hi (R : CommRingCat.{u}) : Function.Injective ((k.app R).f n) :=
    (AddCommGrpCat.mono_iff_injective _).mp (hshort R).mono_f
  have hz (R : CommRingCat.{u}) (x : (K.obj R).X n) :
      (s.app R).f n ((k.app R).f n x) = 0 :=
    DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom ((t.app R).f n)) w) x
  have he (R : CommRingCat.{u}) (x : (F.obj R).X n) (hx : (s.app R).f n x = 0) :
      ∃ y, (k.app R).f n y = x :=
    (ShortComplex.ab_exact_iff _).mp (hshort R).exact _ hx
  have hp := (Types.isPullback_iff _ _ _ _).mp (h.map (forget AddCommGrpCat))
  constructor
  · intro x y hxy
    apply hi
    apply hp.2.1
    refine ⟨(hz R x).trans (hz R y).symm, ?_⟩
    exact (nat_apply k f n x).symm.trans
      ((congrArg ((k.app _).f n) hxy).trans (nat_apply k f n y))
  · intro x
    obtain ⟨u, hu, hv⟩ := hp.2.2 0 ((k.app S).f n x)
      ((map_zero ((G.map f).f n).hom).trans (hz S x).symm)
    obtain ⟨y, hy⟩ := he R u hu
    exact ⟨y, hi _ ((nat_apply k f n y).trans ((congrArg ((F.map f).f n) hy).trans hv))⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Torsion étale cochains supported on the special
fibre do not change under an étale neighbourhood. The map is an isomorphism of complexes. -/
public theorem excision (h : SpecialNeighbourhood p f) :
    IsIso ((supported p (etale.{u} m)).map f) := by
  have hc (n : ℕ) : IsIso (((supported p (etale.{u} m)).map f).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (kernel_bijective (kernel.ι (restriction p (etale.{u} m))) (restriction p (etale.{u} m))
        (kernel.condition _) (supported_exact p _ (etale_epi p m)) n (etale_square p m h n))
  exact HomologicalComplex.Hom.isIso_of_components _

end Support

end Masullo.Complete.BettiLattices.FormalGluing
