module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionBC_Source
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Tests

/-!
# Nerves of affine charts and their restriction

Complete, Theorem II.3.8.3.1, p. 209, with Theorem II.3.7.1.2, pp. 202–204. A relative
Čech–Alexander diagram of an affine scheme over `A/I` is a nerve on the prismatic site of its
Adams pullback. A map of affine schemes covered by a map of marked diagrams gives a map of these
nerves over the functor of sites, and on coefficients it is the given map of diagrams.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite ChaoticNerve Prismatic ProjectionBC FibreEval
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted

universe u

section Transport

universe v₁ v₂ v₃ v₄ v₅ w₁ w₂ w₃ w₄ w₅

variable {C : Type w₁} [Category.{v₁} C] {C' : Type w₂} [Category.{v₂} C']
  {E : Type w₃} [Category.{v₃} E] {E' : Type w₄} [Category.{v₄} E']
  {M : Type w₅} [Category.{v₅} M]
  (e : C ≌ E) (e' : C' ≌ E') {R : C ⥤ M} {D : E ⥤ M} (ρ : R ≅ e.functor ⋙ D)
  (Φ : C' ⥤ C) (Ψ : E' ⥤ E) (ρ' : Φ ⋙ R ≅ e'.functor ⋙ Ψ ⋙ D)

/-- Coefficients on a diagram carried through an equivalence of test categories. -/
@[expose] def carriedCoefficients (K : SimplexCategory ⥤ E) : (K ⋙ e.inverse) ⋙ R ≅ K ⋙ D :=
  NatIso.ofComponents
    (fun a => ρ.app (e.inverse.obj (K.obj a)) ≪≫ D.mapIso (e.counitIso.app (K.obj a)))
    (fun {a b} θ => by
      have h₁ := ρ.hom.naturality (e.inverse.map (K.map θ))
      have h₂ := congrArg D.map (e.counitIso.hom.naturality (K.map θ))
      rw [D.map_comp, D.map_comp] at h₂
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))

variable (θ : e'.functor ⋙ Ψ ⟶ Φ ⋙ e.functor)

/-- A map of diagrams of tests over `Ψ`, carried to the other test categories. -/
@[expose] def carriedMap {K : SimplexCategory ⥤ E} {K' : SimplexCategory ⥤ E'} (d : K ⟶ K' ⋙ Ψ) :
    K ⋙ e.inverse ⟶ (K' ⋙ e'.inverse) ⋙ Φ where
  app a := e.inverse.map (d.app a ≫ Ψ.map (e'.counitIso.inv.app (K'.obj a)) ≫
    θ.app (e'.inverse.obj (K'.obj a))) ≫ e.unitIso.inv.app _
  naturality a b s := by
    have h₁ := d.naturality s
    have h₂ := congrArg Ψ.map (e'.counitIso.inv.naturality (K'.map s))
    have h₃ := θ.naturality (e'.inverse.map (K'.map s))
    have h₄ := e.unitIso.inv.naturality (Φ.map (e'.inverse.map (K'.map s)))
    rw [Ψ.map_comp, Ψ.map_comp] at h₂
    have h₅ : K.map s ≫ d.app b ≫ Ψ.map (e'.counitIso.inv.app (K'.obj b)) ≫
        θ.app (e'.inverse.obj (K'.obj b)) = (d.app a ≫ Ψ.map (e'.counitIso.inv.app (K'.obj a)) ≫
        θ.app (e'.inverse.obj (K'.obj a))) ≫ e.functor.map (Φ.map (e'.inverse.map (K'.map s))) := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (d.app a ≫ ·) ?_)
        (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((e.inverse.map_comp _ _).symm.trans ((congrArg e.inverse.map h₅).trans
        (e.inverse.map_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans (Category.assoc _ _ _).symm)

/-- On coefficients the carried map is the original map of diagrams. -/
theorem carriedMap_coefficients [IsIso θ]
    (hθ : ∀ T, ρ'.hom.app T ≫ D.map (θ.app T) = ρ.hom.app (Φ.obj T))
    {K : SimplexCategory ⥤ E} {K' : SimplexCategory ⥤ E'} (d : K ⟶ K' ⋙ Ψ) (a : SimplexCategory) :
    R.map ((carriedMap e e' Φ Ψ θ d).app a) ≫
        (carriedCoefficients (R := Φ ⋙ R) (D := Ψ ⋙ D) e' ρ' K').hom.app a =
      (carriedCoefficients e ρ K).hom.app a ≫ D.map (d.app a) := by
  let T := e'.inverse.obj (K'.obj a)
  let i := e'.counitIso.app (K'.obj a)
  let g := d.app a ≫ Ψ.map i.inv ≫ θ.app T
  have h₀ : e.functor.map ((carriedMap e e' Φ Ψ θ d).app a) =
      e.counitIso.hom.app (K.obj a) ≫ g := by
    refine (e.functor.map_comp _ _).trans ?_
    refine (congrArg (_ ≫ ·) (e.counit_app_functor _).symm).trans ?_
    exact e.counitIso.hom.naturality g
  have h₁ : R.map ((carriedMap e e' Φ Ψ θ d).app a) ≫ ρ.hom.app (Φ.obj T) =
      ρ.hom.app (e.inverse.obj (K.obj a)) ≫ D.map (e.counitIso.hom.app (K.obj a) ≫ g) :=
    (ρ.hom.naturality _).trans (congrArg
      (fun k => ρ.hom.app (e.inverse.obj (K.obj a)) ≫ D.map k) h₀)
  have h₂ : (R.map ((carriedMap e e' Φ Ψ θ d).app a) ≫ ρ'.hom.app T) ≫ D.map (θ.app T) =
      ((carriedCoefficients e ρ K).hom.app a ≫ D.map (d.app a) ≫ D.map (Ψ.map i.inv)) ≫
        D.map (θ.app T) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hθ T)).trans (h₁.trans ?_))
    simp only [g, carriedCoefficients, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom,
      Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have h₃ := (cancel_mono (D.map (θ.app T))).mp h₂
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.map (Ψ.map i.hom)) h₃).trans ?_)
  have h₄ : D.map (Ψ.map i.inv) ≫ D.map (Ψ.map i.hom) = 𝟙 _ := by
    rw [← D.map_comp, ← Ψ.map_comp, Iso.inv_hom_id, Ψ.map_id, D.map_id]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans (Category.comp_id _))

end Transport

section Push

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X X' : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f' : X' ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalization G) (p : Nat.Primes) [Fact p.val.Prime] (a : X' ⟶ X)

/-- A test of `X'` regarded as a test of `X`. -/
@[expose] def pushTests (w : a ≫ f = f') : FixedSpaceTest f' N p ⥤ FixedSpaceTest f N p where
  obj S :=
    { ring := S.ring
      delta := S.delta
      prism := S.prism
      bounded := S.bounded
      ideal_eq := S.ideal_eq
      base_delta := S.base_delta
      point n := S.point n ≫ a
      overBase n := (Category.assoc _ _ _).trans ((congrArg (S.point n ≫ ·) w).trans (S.overBase n))
      point_compatible n := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ a) (S.point_compatible n)) }
  map g := ⟨g.ring, g.delta, fun n => (congrArg (· ≫ a) (g.point n)).trans (Category.assoc _ _ _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pushTests_rings (w : a ≫ f = f') :
    pushTests N p a w ⋙ FixedSpaceTest.rings f N p = FixedSpaceTest.rings f' N p := by rfl

/-- A map of Adams pullbacks covers the map `a` of schemes at every precision. -/
@[expose] def Covers (v : adamsOver p N f' ⟶ adamsOver p N f) : Prop :=
  ∀ n, v.app n ≫ pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p))))
      (baseMap (completedBP p N) n) ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (completedResidue G p))) =
    (pullback.fst (pullback.snd f' (Spec.map (CommRingCat.ofHom (completedResidue G p))))
      (baseMap (completedBP p N) n) ≫
        pullback.fst f' (Spec.map (CommRingCat.ofHom (completedResidue G p)))) ≫ a

variable {N p a}

private theorem quotient_square {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {I₁ : Ideal R₁} {I₂ : Ideal R₂} {I₃ : Ideal R₃}
    {m : R₁ →+* R₂} {k : R₂ →+* R₃} {n : R₁ →+* R₃}
    (hm : I₁ ≤ Ideal.comap m I₂) (hk : I₂ ≤ Ideal.comap k I₃)
    (hn : I₁ ≤ Ideal.comap n I₃) (h : ∀ z, k (m z) = n z) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ k hk)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ m hm)) =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ n hn)) := by
  have he : (Ideal.quotientMap _ k hk).comp (Ideal.quotientMap _ m hm) =
      Ideal.quotientMap _ n hn :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun x => congrArg (Ideal.Quotient.mk I₃) (h x))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

variable (s : TestIdentification f N p) (s' : TestIdentification f' N p)
  (v : adamsOver p N f' ⟶ adamsOver p N f)

/-- The comparison of coefficient rings of a test before and after restriction. -/
@[expose] def pushRing (T : (Site (completedBP p N) (adamsOver p N f'))ᵒᵖ) :
    (s'.equivalence.functor.obj T).ring ≅ (s.equivalence.functor.obj ((siteMap v).op.obj T)).ring :=
  (s'.ringIso.app T).symm ≪≫ s.ringIso.app ((siteMap v).op.obj T)

theorem pushRing_fac (T : (Site (completedBP p N) (adamsOver p N f'))ᵒᵖ) :
    s'.ringIso.hom.app T ≫ (pushRing s s' v T).hom = s.ringIso.hom.app ((siteMap v).op.obj T) :=
  Iso.hom_inv_id_app_assoc s'.ringIso _ _

theorem pushRing_delta (T : (Site (completedBP p N) (adamsOver p N f'))ᵒᵖ)
    (z : (s'.equivalence.functor.obj T).ring) :
    (pushRing s s' v T).hom.hom ((s'.equivalence.functor.obj T).delta.delta z) =
      (s.equivalence.functor.obj ((siteMap v).op.obj T)).delta.delta
        ((pushRing s s' v T).hom.hom z) := by
  let i := s'.ringIso.inv.app T
  have hi : (s'.ringIso.hom.app T).hom (i.hom z) = z :=
    congrArg (fun u => CommAlgCat.Hom.hom u z) (Iso.inv_hom_id_app s'.ringIso T)
  have h (x) : (pushRing s s' v T).hom.hom ((s'.ringIso.hom.app T).hom x) =
      (s.ringIso.hom.app ((siteMap v).op.obj T)).hom x :=
    congrArg (fun u => CommAlgCat.Hom.hom u x) (pushRing_fac s s' v T)
  rw [← hi]
  refine (congrArg (pushRing s s' v T).hom.hom (s'.delta T (i.hom z)).symm).trans ?_
  exact (h _).trans ((s.delta ((siteMap v).op.obj T) (i.hom z)).trans
    (congrArg (s.equivalence.functor.obj ((siteMap v).op.obj T)).delta.delta (h _).symm))

theorem pushRing_point (hv : Covers N p a v) (T : (Site (completedBP p N) (adamsOver p N f'))ᵒᵖ)
    (n : ℕ) :
    (s.equivalence.functor.obj ((siteMap v).op.obj T)).point n =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (pushRing s s' v T).hom.hom.toRingHom
        (residueIdeal_le_comap p (pushRing s s' v T).hom n))) ≫
          (s'.equivalence.functor.obj T).point n ≫ a := by
  obtain ⟨h₁, q₁⟩ := s.point ((siteMap v).op.obj T) n
  obtain ⟨h₂, q₂⟩ := s'.point T n
  have q := quotient_square h₂ (residueIdeal_le_comap p (pushRing s s' v T).hom n) h₁
    fun z => congrArg (fun u => CommAlgCat.Hom.hom u z) (pushRing_fac s s' v T)
  let x := (ULift.down T.unop.unop).2
  have hx : (testPointToResidue f N p _ (ULift.down ((siteMap v).op.obj T).unop.unop).2).app n =
      (testPointToResidue f' N p _ x).app n ≫ a := by
    refine (Category.assoc (x.app n) (v.app n) _).trans ?_
    exact (congrArg (x.app n ≫ ·) (hv n)).trans (Category.assoc _ _ _).symm
  refine q₁.symm.trans ((congrArg₂ (· ≫ ·) q.symm hx).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (Spec.map _ ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) q₂)

/-- The two ways to restrict a test agree up to the comparison of coefficient rings. -/
@[expose] def pushComparison (w : a ≫ f = f') (hv : Covers N p a v) :
    s'.equivalence.functor ⋙ pushTests N p a w ⟶ (siteMap v).op ⋙ s.equivalence.functor where
  app T :=
    { ring := (pushRing s s' v T).hom
      delta := pushRing_delta s s' v T
      point := pushRing_point s s' v hv T }
  naturality T T' g := by
    apply FixedSpaceTest.Hom.ext
    let i (T) := s'.ringIso.hom.app T
    have h₁ := s'.ringIso.hom.naturality g
    have h₂ := s.ringIso.hom.naturality ((siteMap v).op.map g)
    apply (cancel_epi (i T)).mp
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pushRing_fac s s' v T')).trans ?_)
    exact h₂.trans ((congrArg (· ≫ _) (pushRing_fac s s' v T).symm).trans (Category.assoc _ _ _))

/-- A map of tests with an invertible map of rings is invertible. -/
theorem fixedSpace_isIso {S T : FixedSpaceTest f N p} (g : S ⟶ T) (h : IsIso g.ring) : IsIso g := by
  let k := inv g.ring
  have hk (x) : g.ring.hom (k.hom x) = x :=
    congrArg (fun u => CommAlgCat.Hom.hom u x) (IsIso.inv_hom_id g.ring)
  have hk' (x) : k.hom (g.ring.hom x) = x :=
    congrArg (fun u => CommAlgCat.Hom.hom u x) (IsIso.hom_inv_id g.ring)
  let j : T ⟶ S :=
    { ring := k
      delta := fun x => by
        conv_lhs => rw [← hk x, ← g.delta]
        exact hk' _
      point := fun n => by
        have q := quotient_square (residueIdeal_le_comap p g.ring n) (residueIdeal_le_comap p k n)
          (n := RingHom.id S.ring) le_rfl hk'
        refine Eq.trans ?_ ((congrArg (_ ≫ ·) (g.point n)).trans rfl).symm
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (· ≫ S.point n) q).symm
        have hi : Ideal.quotientMap (residueIdeal p S.ring n) (RingHom.id S.ring) le_rfl =
            RingHom.id _ := Ideal.Quotient.ringHom_ext rfl
        exact ((congrArg (fun m => Spec.map (CommRingCat.ofHom m) ≫ S.point n) hi).trans
          ((congrArg (· ≫ S.point n) (Spec.map_id _)).trans (Category.id_comp _))).symm }
  exact ⟨j, FixedSpaceTest.Hom.ext (IsIso.hom_inv_id g.ring),
    FixedSpaceTest.Hom.ext (IsIso.inv_hom_id g.ring)⟩

theorem pushComparison_isIso (w : a ≫ f = f') (hv : Covers N p a v) :
    IsIso (pushComparison s s' v w hv) :=
  have (T : (Site (completedBP p N) (adamsOver p N f'))ᵒᵖ) :
      IsIso ((pushComparison s s' v w hv).app T) :=
    fixedSpace_isIso _ (pushRing s s' v T).isIso_hom
  NatIso.isIso_of_isIso_app _

private theorem carried_app {K : SimplexCategory ⥤ FixedSpaceTest f' N p} (w : a ≫ f = f')
    (b : SimplexCategory) :
    (carriedCoefficients (R := (siteMap v).op ⋙ deltaRings (completedBP p N) (adamsOver p N f))
      (D := pushTests N p a w ⋙ FixedSpaceTest.rings f N p) s'.equivalence s'.ringIso K).hom.app b =
      s'.ringIso.hom.app (s'.equivalence.inverse.obj (K.obj b)) ≫
        (s'.equivalence.counitIso.hom.app (K.obj b)).ring := by rfl

private theorem carried_same {K : SimplexCategory ⥤ FixedSpaceTest f' N p} (b : SimplexCategory) :
    (carriedCoefficients s'.equivalence s'.ringIso K).hom.app b =
      s'.ringIso.hom.app (s'.equivalence.inverse.obj (K.obj b)) ≫
        (s'.equivalence.counitIso.hom.app (K.obj b)).ring := by rfl

/-- The coefficients of a map of nerves, for any identifications of the test categories. -/
theorem carried_square (w : a ≫ f = f') (hv : Covers N p a v)
    {K : SimplexCategory ⥤ FixedSpaceTest f N p} {K' : SimplexCategory ⥤ FixedSpaceTest f' N p}
    (d : K ⟶ K' ⋙ pushTests N p a w) (b : SimplexCategory) :
    (deltaRings (completedBP p N) (adamsOver p N f)).map
        ((carriedMap s.equivalence s'.equivalence (siteMap v).op (pushTests N p a w)
          (pushComparison s s' v w hv) d).app b) ≫
        (carriedCoefficients s'.equivalence s'.ringIso K').hom.app b =
      (carriedCoefficients s.equivalence s.ringIso K).hom.app b ≫ (d.app b).ring := by
  have := pushComparison_isIso s s' v w hv
  have h := carriedMap_coefficients s.equivalence s'.equivalence s.ringIso
    (siteMap v).op (pushTests N p a w) s'.ringIso
    (pushComparison s s' v w hv) (fun T => pushRing_fac s s' v T) d b
  exact (congrArg (_ ≫ ·) ((carried_same s' b).trans (carried_app s' v w b).symm)).trans h

end Push

section Affine

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G} {p : Nat.Primes}
  [Fact p.val.Prime]
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
  {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {V' : Chart G R'}
  {g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {g' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

variable (R) in
/-- The whole of `Spec R` as an affine étale chart of itself. -/
@[expose] def wholeChart : (Spec (CommRingCat.of R)).AffineEtale := Scheme.AffineEtale.mk (𝟙 _)

/-- The algebra structure of `R` on the coordinate ring of the whole chart. -/
instance instAlgebraWholeChart : Algebra (A ⧸ G.I) (wholeChart R).left.unop :=
  inferInstanceAs (Algebra (A ⧸ G.I) R)

theorem wholeChart_hom : IsIso (wholeChart R).hom :=
  inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of R))))

/-- The marked diagram of an affine scheme as a diagram of tests of the scheme. -/
@[expose] def affineDiagram (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) : SimplexCategory ⥤ FixedSpaceTest g N p :=
  fixedDiagram (U := wholeChart R) (hg.trans (Category.id_comp g).symm) F

theorem affineDiagram_rings (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) : affineDiagram hg F ⋙ FixedSpaceTest.rings g N p = F.algebras := by
  rfl

theorem affineDiagram_point (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) (a : SimplexCategory) (n : ℕ) :
    ((affineDiagram hg F).obj a).point n = Spec.map (CommRingCat.ofHom
      ((residueStage (F.algebras.obj a) n).comp
        ((F.point a).mark.comp (pullbackCoordinate G R p)))) :=
  Category.comp_id _

/-- The nerve on the prismatic site of the Adams pullback given by a marked diagram. -/
@[expose] def chartNerve (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) :
    SimplexCategory ⥤ (Site (completedBP p N) (adamsOver p N g))ᵒᵖ :=
  affineDiagram hg F ⋙ (chosenTestIdentification g N p).equivalence.inverse

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A relative Čech–Alexander diagram is the nerve of a
weakly initial pointed test. -/
theorem chartNerve_isNerve (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) (hF : F.IsCechAlexander) : IsNerve (chartNerve hg F) := by
  have : IsIso (wholeChart R).hom := wholeChart_hom
  exact isNerve_of_equivalence _ (affineDiagram hg F)
    (fixedDiagram_weak (U := wholeChart R) (hg.trans (Category.id_comp g).symm) F hF)
    (fixedDiagram_glue (U := wholeChart R) (hg.trans (Category.id_comp g).symm) F hF)

/-- The coefficients of the nerve are the rings of the diagram. -/
@[expose] def chartCoefficients (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) :
    chartNerve hg F ⋙ deltaRings (completedBP p N) (adamsOver p N g) ≅ F.algebras :=
  carriedCoefficients (chosenTestIdentification g N p).equivalence
    (chosenTestIdentification g N p).ringIso (affineDiagram hg F)

/-- A map of marked diagrams over a map `ρ` of the coordinate rings: it commutes with the
`δ`-structures and with the residue points. -/
@[expose] def IsRestriction (ρ : R →ₐ[A ⧸ G.I] R') (F : MarkedDiagram N V p)
    (F' : MarkedDiagram N V' p) (d : F.algebras ⟶ F'.algebras) : Prop :=
  ∀ a : SimplexCategory,
    (∀ s, (d.app a).hom ((F.point a).delta.delta s) = (F'.point a).delta.delta ((d.app a).hom s)) ∧
    ∀ x : R, cartierMap (d.app a) ((F.point a).mark (pullbackCoordinate G R p x)) =
      (F'.point a).mark (pullbackCoordinate G R' p (ρ x))

/-- The restrictions of Theorem II.3.7.1.2 are maps of marked diagrams in this sense. -/
theorem isRestriction_of_restricts {ρ : R →ₐ[A ⧸ G.I] R'}
    {hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators}
    {r : adamsPullback G R p →ₐ[CompletedBase G p ⧸ (G.J p).map (algebraMap A (CompletedBase G p))]
      adamsPullback G R' p}
    (hr : ∀ x : R, r (pullbackCoordinate G R p x) = pullbackCoordinate G R' p (ρ x))
    {F : MarkedDiagram N V p} {F' : MarkedDiagram N V' p} {d : F.algebras ⟶ F'.algebras}
    (h : Restricts ρ hρ r F F' d) : IsRestriction ρ F F' d := by
  refine fun a => ⟨(h a).1, fun x => ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((F.point a).mark (pullbackCoordinate G R p x))
  refine (congrArg (cartierMap (d.app a)) hs.symm).trans ?_
  exact ((h a).2.1 _ s hs.symm).symm.trans (congrArg (F'.point a).mark (hr x))

private theorem stage_natural {S S' : CommAlgCat.{u} (CompletedBase G p)} (g : S ⟶ S') (n : ℕ) :
    (residueStage S' n).comp (cartierMap g) =
      (Ideal.quotientMap _ g.hom.toRingHom (residueIdeal_le_comap p g n)).comp
        (residueStage S n) := Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

/-- A map of marked diagrams as a map of diagrams of tests. -/
@[expose] def affineMap (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g')
    (ρ : R →ₐ[A ⧸ G.I] R') (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    {F : MarkedDiagram N V p} {F' : MarkedDiagram N V' p} (d : F.algebras ⟶ F'.algebras)
    (hd : IsRestriction ρ F F' d) : affineDiagram hg F ⟶
      affineDiagram hg' F' ⋙ pushTests N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) w where
  app a :=
    { ring := d.app a
      delta := (hd a).1
      point := fun n => by
        refine (congrArg (· ≫ _) (affineDiagram_point hg' F' a n)).trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (affineDiagram_point hg F a n)).symm
        refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
        refine congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (RingHom.ext fun x => ?_)
        exact (congrArg (residueStage (F'.algebras.obj a) n) ((hd a).2 x)).symm.trans
          (RingHom.congr_fun (stage_natural (d.app a) n) _) }
  naturality _ _ θ := FixedSpaceTest.Hom.ext (d.naturality θ)

variable {v : adamsOver p N g' ⟶ adamsOver p N g}

/-- The map of nerves over the functor of sites given by a map of marked diagrams. -/
@[expose] def chartNerveMap (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g')
    (ρ : R →ₐ[A ⧸ G.I] R') (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v)
    {F : MarkedDiagram N V p} {F' : MarkedDiagram N V' p} (d : F.algebras ⟶ F'.algebras)
    (hd : IsRestriction ρ F F' d) : chartNerve hg F ⟶ chartNerve hg' F' ⋙ (siteMap v).op :=
  carriedMap (chosenTestIdentification g N p).equivalence
    (chosenTestIdentification g' N p).equivalence (siteMap v).op (pushTests N p _ w)
    (pushComparison _ _ v w hv) (affineMap hg hg' ρ w d hd)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. On coefficients the map of nerves is the given
map of marked diagrams. -/
theorem chartNerveMap_coefficients
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g')
    (ρ : R →ₐ[A ⧸ G.I] R') (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v)
    {F : MarkedDiagram N V p} {F' : MarkedDiagram N V' p} (d : F.algebras ⟶ F'.algebras)
    (hd : IsRestriction ρ F F' d) (a : SimplexCategory) :
    (deltaRings (completedBP p N) (adamsOver p N g)).map
        ((chartNerveMap hg hg' ρ w hv d hd).app a) ≫ (chartCoefficients hg' F').hom.app a =
      (chartCoefficients hg F).hom.app a ≫ d.app a :=
  carried_square (chosenTestIdentification g N p) (chosenTestIdentification g' N p) v w hv
    (affineMap hg hg' ρ w d hd) a

end Affine

end Masullo.ADIV.PrimeComparison.HodgeTateChart
