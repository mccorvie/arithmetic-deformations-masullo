module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockEnvelopeExistence
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Wiring
public import Masullo.Foundations.ChartSite.NormalizedLimit

/-!
# The local period comparison on the period blocks themselves

Complete, Theorem I.3.5.3.1, p. 102 (1:thm:s2-period, lines 7923–7954), with
BS, Lemma 16.10(2), p. 110, and Remark 16.16, pp. 112–113.

The completed period blocks are the small envelopes of a labelled
presentation, by `periodEnvelopes`. Here the period nerve is compared with
the small nerve of this family. In each degree the comparison is the
identity ring map. An arrow of tests with prescribed values on the toric
variables is the period substitution, by uniqueness in the fraction
adjunction. The restriction to the small nerve is inverted by BS Remark
16.16. No family of envelopes is chosen, and BS Lemma 16.10(2) is not used
as an input.

This module is imported by neither the chosen family nor the comparison
built from it, so those modules may import it.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve PeriodEnvelope DeltaRing QCrys
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

section Restrictions

open DerivedCategory

variable {I J K : Type 1} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {D : Type 1} [CommRing D]

private def sectionsMap {M N : I ⥤ ModuleCat.{1} D} (g : M ⟶ N) :
    diagramSections M ⟶ diagramSections N :=
  lim.rightDerivedFunctorPlus.map (Plus.Q.map
    (ObjectProperty.homMk (X := inDegreeZero M) (Y := inDegreeZero N)
      ((CochainComplex.singleFunctor _ 0).map g)))

private theorem restriction_map (M : J ⥤ ModuleCat.{1} D) (F : I ⥤ J)
    {N : I ⥤ ModuleCat.{1} D} (g : F ⋙ M ⟶ N) :
    diagramRestriction M F ≫ sectionsMap g =
      transferZero lim lim ((Functor.whiskeringLeft _ _ _).obj F) (coneRestriction D F)
        (M := M) g := by
  let L := (Functor.whiskeringLeft I J (ModuleCat.{1} D)).obj F
  have h : singleMap L (M := M) (𝟙 _) ≫
      ObjectProperty.homMk (X := inDegreeZero (F ⋙ M)) (Y := inDegreeZero N)
        ((CochainComplex.singleFunctor _ 0).map g) = singleMap L (M := M) g := by
    apply ObjectProperty.hom_ext
    change (_ ≫ (CochainComplex.singleFunctor _ 0).map (𝟙 (L.obj M))) ≫
      (CochainComplex.singleFunctor _ 0).map g = _ ≫ (CochainComplex.singleFunctor _ 0).map g
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  unfold diagramRestriction transferZero sectionsMap
  erw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← Plus.Q.map_comp, h]
  rfl

/-- A transformation between indexing functors carries the restricted
sections cone to the other restriction, even for noninvertible components. -/
private theorem restriction_change (M : J ⥤ ModuleCat.{1} D) {F G : I ⥤ J} (a : F ⟶ G) :
    diagramRestriction M F ≫ sectionsMap (Functor.whiskerRight a M) =
      diagramRestriction M G := by
  let L := Functor.whiskeringLeft I J (ModuleCat.{1} D)
  have h : coneRestriction D F ≫ Functor.whiskerRight (L.map a) lim =
      coneRestriction D G :=
    NatTrans.ext (funext fun N => (limit.map_pre' N a).symm)
  have e := transferZero_change lim lim (L.obj F) (L.obj G) (coneRestriction D F)
    (L.map a) (coneRestriction D G) h (M := M) (𝟙 _)
  rw [Category.comp_id] at e
  exact (restriction_map M F _).trans e

private theorem restriction_square (M : J ⥤ ModuleCat.{1} D)
    (F : I ⥤ J) (G : I ⥤ K) (H : K ⥤ J) (a : F ⟶ G ⋙ H) :
    diagramRestriction M H ≫ diagramRestriction (H ⋙ M) G =
      diagramRestriction M F ≫ sectionsMap (Functor.whiskerRight a M) :=
  (diagramRestriction_comp M G H).symm.trans (restriction_change M a).symm

end Restrictions

section EnvelopeSubstitution

variable {p : Nat.Primes} [Fact p.val.Prime] {B : QBase p} {X Y : SmoothZ}
  {t : QPresentation B X} {s : QPresentation B Y}
  [a : SmallEnvelopes B X t] [d : SmallEnvelopes B Y s]
  (f : X ⟶ Y) (v : Fin t.n → Fin s.n)

local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints B) (Quiver.Hom.op f))

/-- Substitute labels in all blocks and restrict the point along f. -/
private def pullLifts
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B X j) = s.coord B Y (v j)) (m : SimplexCategory) :
    QLifts B X t m ((pull).obj (d.env m).test) where
  x i j := (d.env m).lift.x i (v j)
  delta i j := (d.env m).lift.delta i (v j)
  reduce i j := by
    let E := (d.env m).test
    exact ((d.env m).lift.reduce i (v j)).trans
      (congrArg (qPointHom B (R := Y) (E := E.obj) E.val) (hv j).symm)

/-- The unique substitution over f of the degree m small envelopes.
There is no injectivity assumption on the map of labels. -/
def envelopeSubstitution
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B X j) = s.coord B Y (v j)) (m : SimplexCategory) :
    (a.env m).test ⟶ (pull).obj (d.env m).test :=
  ((a.env m).universal _ (pullLifts (t := t) (s := s) f v hv m)).choose

/-- This substitution carries the lift at j to the lift at v j in each block. -/
theorem envelopeSubstitution_apply
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B X j) = s.coord B Y (v j))
    (m : SimplexCategory) (i j) :
    (envelopeSubstitution (t := t) (s := s) f v hv m).hom.map.right.hom.toRingHom
      ((a.env m).lift.x i j) = (d.env m).lift.x i (v j) :=
  ((a.env m).universal _ (pullLifts (t := t) (s := s) f v hv m)).choose_spec.1 i j

/-- The substitutions commute with all simplicial operators in the
pointed category after restricting the target point. -/
@[expose] def envelopeSubstitutionNat
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B X j) = s.coord B Y (v j)) :
    SmallEnvelopes.tests B X t ⟶ SmallEnvelopes.tests B Y s ⋙ pull where
  app := envelopeSubstitution (t := t) (s := s) f v hv
  naturality {m n} u := by
    let r := envelopeSubstitution (t := t) (s := s) f v hv
    let i₁ := SmallEnvelopes.operator B X t u
    let i₂ := SmallEnvelopes.operator B Y s u
    let y := pullLifts (t := t) (s := s) f v hv n
    let z : QLifts B X t m ((pull).obj (d.env n).test) :=
      ⟨fun i => y.x (u.toOrderHom i), fun i => y.delta (u.toOrderHom i),
        fun i => y.reduce (u.toOrderHom i)⟩
    refine ((a.env m).universal _ z).unique ?_ ?_
    · intro i j
      exact (Prism.Hom.comp_apply (r n).hom.map.right.hom i₁.hom.map.right.hom _).trans
        ((congrArg (r n).hom.map.right.hom.toRingHom
          (SmallEnvelopes.operator_apply B X t u i j)).trans
            (envelopeSubstitution_apply (t := t) (s := s) f v hv n (u.toOrderHom i) j))
    · intro i j
      exact (Prism.Hom.comp_apply i₂.hom.map.right.hom (r m).hom.map.right.hom _).trans
        ((congrArg i₂.hom.map.right.hom.toRingHom
          (envelopeSubstitution_apply (t := t) (s := s) f v hv m i j)).trans
            (SmallEnvelopes.operator_apply B Y s u i (v j)))

/-- On cosimplicial algebras this is the substitution obtained by
forgetting the restricted point in each degree. -/
@[expose] def envelopeNerveSubstitution
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B X j) = s.coord B Y (v j)) :
    smallNerve B X t ⟶ smallNerve B Y s :=
  Functor.whiskerRight (envelopeSubstitutionNat (t := t) (s := s) f v hv)
    (Functor.Elements.π ((qPoints B).obj (op X)) ⋙ QTest.forget B ⋙ underAlgebras B.P)

end EnvelopeSubstitution

section Small

variable {p : Nat.Primes} [Fact p.val.Prime] {B : QBase p} {A A' : SmoothZ}
  {t : QPresentation B A} {s : QPresentation B A'}
  [SmallEnvelopes B A t] [SmallEnvelopes B A' s]

private def smallIndex (B : QBase p) (A : SmoothZ) (t : QPresentation B A)
    [SmallEnvelopes B A t] : AsSmall.{1} SimplexCategory ⥤ (QSite B A)ᵒᵖ :=
  AsSmall.down ⋙ SmallEnvelopes.tests B A t ⋙ AsSmall.up ⋙
    (opOpEquivalence (AsSmall.{1} ((qPoints B).obj (op A)).Elements)).inverse

variable (f : A ⟶ A') (v : Fin t.n → Fin s.n)

private def smallIndexMap
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B A j) = s.coord B A' (v j)) :
    smallIndex B A t ⟶ smallIndex B A' s ⋙ (onPoints ((qPoints B).map f.op)).op :=
  Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight (envelopeSubstitutionNat (t := t) (s := s) f v hv)
      (AsSmall.up ⋙ (opOpEquivalence _).inverse))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Restriction to small
envelopes commutes with substitution. The upper map restricts the point
along the given ring map, and the lower map uses the universal lifts. -/
theorem smallRes_envelopeSubstitution
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B A j) = s.coord B A' (v j)) :
    (qSections B).map f ≫ smallRes B A' s =
      smallRes B A t ≫ nerveTotalMap (envelopeNerveSubstitution (t := t) (s := s) f v hv) := by
  have h := congrArg (lowerSections B.ring).map
    (restriction_square (qO B A).obj (smallIndex B A t) (smallIndex B A' s)
      (onPoints ((qPoints B).map f.op)).op (smallIndexMap (t := t) (s := s) f v hv))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

end Small

section Normalization

variable {D : Type} [CommRing D] {X Y : SimplexCategory ⥤ CommAlgCat.{0} D}

private theorem norm_square {X' Y' : SimplexCategory ⥤ CommAlgCat.{0} D}
    (i : X ≅ X') (j : Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (e : f ≫ j.hom = i.hom ≫ g) :
    liftNormalizedMap f ≫ ((liftNormalizedFunctor D).mapIso j ≪≫ normalizationLimit Y').hom =
      ((liftNormalizedFunctor D).mapIso i ≪≫ normalizationLimit X').hom ≫ nerveTotalMap g := by
  have w : liftNormalizedMap f ≫ liftNormalizedMap j.hom =
      liftNormalizedMap i.hom ≫ liftNormalizedMap g :=
    ((liftNormalizedFunctor D).map_commSq (CommSq.mk e)).w
  exact ((CommSq.mk w).vert_comp (CommSq.mk (normalizationLimit_natural g))).w

end Normalization

section Charts

variable {D : Type} [CommRing D] (F : Chart ⥤ CommAlgCat.{0} D)
  {Z Z' : CosimplicialObject Chart} {X Y : SimplexCategory ⥤ CommAlgCat.{0} D}

local notation "chains" => CategoryTheory.Functor.obj (Functor.whiskeringRight SimplexCategory Chart _)
  (F ⋙ modules D) ⋙ Hab.PeriodNormalization.moduleNormalization D

/-- Use the toric cochain functor on the source. The two joint kernels,
their differentials and the maps on them agree definitionally. Check this
here before specializing the coefficients to the period ring. -/
private def chartLimit (i : Z ⋙ F ≅ X) :
    (liftComplex D).obj ((chains).obj Z) ≅ nerveTotal X :=
  (liftNormalizedFunctor D).mapIso i ≪≫ normalizationLimit X

private theorem chartLimit_square (i : Z ⋙ F ≅ X) (j : Z' ⋙ F ≅ Y)
    (a : Z ⟶ Z') (g : X ⟶ Y)
    (e : Functor.whiskerRight a F ≫ j.hom = i.hom ≫ g) :
    (liftComplex D).map ((chains).map a) ≫ (chartLimit F j).hom =
      (chartLimit F i).hom ≫ nerveTotalMap g :=
  norm_square i j (Functor.whiskerRight a F) g e

end Charts

section ComparisonSquares

private theorem via_restriction {D : Type*} [Category* D]
    {T T' Q Q' L L' N N' : D}
    {a : T ⟶ T'} {d : Q ⟶ Q'} {g : L ⟶ L'} {u : N ⟶ N'}
    {i : T ⟶ Q} {j : T' ⟶ Q'} {r : Q ⟶ N} {r' : Q' ⟶ N'} [IsIso r']
    {x : T ⟶ L} {x' : T' ⟶ L'} {y : L ⟶ N} {y' : L' ⟶ N'}
    (hi : i ≫ r = x ≫ y) (hj : j ≫ r' = x' ≫ y')
    (hx : a ≫ x' = x ≫ g) (hy : g ≫ y' = y ≫ u) (hr : d ≫ r' = r ≫ u) :
    a ≫ j = i ≫ d := by
  apply (cancel_mono r').mp
  rw [Category.assoc, hj, Category.assoc, hr, ← Category.assoc i, hi]
  exact ((CommSq.mk hx).vert_comp (CommSq.mk hy)).w

end ComparisonSquares

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "P" => period p c.C c.ε c.roots
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "E(" D ")" => periodObj p c.C c.ε c.roots D
local notation "ι(" D ")" => algebraMap W E(D)

local instance envelopeLocalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance envelopeLocalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

section ChartArrows

variable {D D' : Chart} {A A' : SmoothZ}

local notation "q₀" => algebraMap S P[D] Polynomial.X

private theorem scalar_q (D : Chart) :
    periodPolynomial c D (algebraMap S P[D] Polynomial.X) = ι(D) (b).q := by
  have hh : periodPolynomial c D (algebraMap S P[D] (Polynomial.X - 1)) =
      ι(D) ((WittVector.teichmuller p.val c.ε : W) - 1) :=
    (period_scalars p c.C c.ε D.setup c.roots).2.2.2
  rw [map_sub, map_one, map_sub, map_one, map_sub, map_one] at hh
  exact sub_left_inj.mp hh

private theorem arrow_scalar {B : QBase p} {T U : QTest B} (f : T ⟶ U) :
    f.map.right.hom.toRingHom.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom :=
  (Prism.Hom.comp_toRingHom f.map.right.hom T.U.hom.hom).symm.trans
    (congrArg (fun g : B.P ⟶ U.U.right => g.hom.toRingHom) (Under.w f.map))

/-- An arrow between two period tests is the period substitution as soon
as it has the right values on the toric variables. The value on q is
forced over the base. -/
private theorem arrow_period (φ : red(D.R) ≃+* A.obj) (ψ : red(D'.R) ≃+* A'.obj)
    (u : D ⟶ D') (g : periodChartTest c D A φ ⟶ periodChartTest c D' A' ψ)
    (hg : ∀ j, g.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j)) =
      periodPolynomial c D' (u.toRingHom (MvPolynomial.X j))) :
    ((P).map u).hom.toRingHom = g.map.right.hom.toRingHom := by
  have hb : g.map.right.hom.toRingHom.comp ι(D) = ι(D') := arrow_scalar g
  have hq : g.map.right.hom.toRingHom (periodPolynomial c D q₀) =
      periodPolynomial c D' (u.toRingHom q₀) := by
    refine (congrArg g.map.right.hom.toRingHom (scalar_q c D)).trans
      ((RingHom.congr_fun hb _).trans ?_)
    exact (scalar_q c D').symm.trans (congrArg (periodPolynomial c D') (u.over _).symm)
  have hz : g.map.right.hom.toRingHom.comp (periodPolynomial c D) =
      (periodPolynomial c D').comp u.toRingHom :=
    MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _) hq) hg
  exact (exists_substitution p c.C c.ε D.setup D'.setup c.roots
    D.equations.finite D'.equations.finite u).unique
      (substitution_spec p c.C c.ε D.setup D'.setup c.roots
        D.equations.finite D'.equations.finite u)
      ⟨g.map.right.hom.isDeltaMap, hb, hz, g.ideal_le⟩

end ChartArrows

attribute [local instance] periodEnvelopes

section Blocks

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
  {R' : Type} [CommRing R'] [Algebra S R'] {k : ℕ} {V' : ToricPresentation k R'}
  (q' : Equations V') {A' : SmoothZ} (ψ : red(R') ≃+* A'.obj)

local notation "rings" => CategoryTheory.Functor.comp (QTest.forget b) (underAlgebras (QBase.P b))
local notation "t₁" => present c q A φ
local notation "t₂" => present c q' A' ψ

/-- The identity ring map between the two bundles of the period algebra. -/
private def bundleIso (D : Chart) (φ : red(D.R) ≃+* A.obj) :
    E(D) ≅ (rings).obj (periodChartTest c D A φ) where
  hom := QTest.overHom (A := E(D)) (B := (rings).obj (periodChartTest c D A φ))
    (RingHom.id E(D)) (fun _ => rfl)
  inv := QTest.overHom (A := (rings).obj (periodChartTest c D A φ)) (B := E(D))
    (RingHom.id E(D)) (fun _ => rfl)
  hom_inv_id := by apply CommAlgCat.hom_ext; apply AlgHom.toRingHom_injective; rfl
  inv_hom_id := by apply CommAlgCat.hom_ext; apply AlgHom.toRingHom_injective; rfl

private theorem algebra_ext {K : Type} [CommRing K] {X Y : CommAlgCat.{0} K}
    {f g : X ⟶ Y} (he : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)

private theorem bundleIso_natural {D D' : Chart}
    (φ : red(D.R) ≃+* A.obj) (ψ : red(D'.R) ≃+* A'.obj) (u : D ⟶ D')
    (g : periodChartTest c D A φ ⟶ periodChartTest c D' A' ψ)
    (hg : ∀ j, g.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j)) =
      periodPolynomial c D' (u.toRingHom (MvPolynomial.X j))) :
    (P).map u ≫ (bundleIso c A' D' ψ).hom = (bundleIso c A D φ).hom ≫ (rings).map g := by
  apply algebra_ext
  exact arrow_period c φ ψ u g hg

/-- The period algebra in degree m is the algebra of the degree m small
envelope. On underlying rings this is the identity. -/
def periodBlockAlgebraIso (m : SimplexCategory) :
    (P).obj ((cech q).obj m) ≅ (smallNerve b A t₁).obj m :=
  bundleIso c A ((cech q).obj m) φ

/-- The comparison in degree m is the identity on the period block. -/
theorem periodBlockAlgebraIso_hom_apply (m : SimplexCategory) (x : E((cech q).obj m)) :
    (periodBlockAlgebraIso c q A φ m).hom.hom x = x := by rfl

/-- The simplicial operator of the envelopes on the toric variables. -/
private theorem operator_values {m n : SimplexCategory} (u : m ⟶ n)
    (z : Fin ((m.len + 1) * l)) :
    (SmallEnvelopes.operator b A t₁ u).hom.map.right.hom.toRingHom
        (periodPolynomial c ((cech q).obj m) (MvPolynomial.X z)) =
      periodPolynomial c ((cech q).obj n) (((cech q).map u).toRingHom (MvPolynomial.X z)) := by
  obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective z
  refine (SmallEnvelopes.operator_apply b A t₁ u i j).trans
    (congrArg (periodPolynomial c ((cech q).obj n)) ?_)
  exact ((RingHom.congr_fun (Hab.blockPresentationMap_toRingHom V u.toOrderHom)
    (MvPolynomial.X (finProdFinEquiv (i,j)))).trans
    ((MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X (by
      simp only [ToricPresentation.blockIndex, Equiv.symm_apply_apply])))).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16, p. 113.
The period nerve is the small nerve of its own envelopes, as cosimplicial
algebras over the period base and before normalization. -/
def periodBlockNerveIso : cech q ⋙ P ≅ smallNerve b A t₁ :=
  NatIso.ofComponents (periodBlockAlgebraIso c q A φ) (by
    intro m n u
    exact bundleIso_natural c A (D := (cech q).obj m) (D' := (cech q).obj n)
      (A' := A) φ φ ((cech q).map u) (SmallEnvelopes.operator b A t₁ u).hom
      (operator_values c q A φ u))

/-- The component in degree m is the identity comparison of that block. -/
theorem periodBlockNerveIso_hom_app (m : SimplexCategory) :
    (periodBlockNerveIso c q A φ).hom.app m = (periodBlockAlgebraIso c q A φ m).hom := by rfl

variable (f : A ⟶ A') (v : Fin l → Fin k)
local notation "redMap" => ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom)

/-- A label condition on the ordinary fibres gives the same condition for
the coordinates of the p-completed targets. -/
theorem periodPresent_coord
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) (j : Fin l) :
    ((qTarget b).map f).hom ((t₁).coord b A j) = (t₂).coord b A' (v j) := by
  have hj : f.hom.hom (periodLabel q A φ j) = periodLabel q' A' ψ (v j) :=
    ψ.symm_apply_eq.mp (hv j)
  rw [present_coord, present_coord]
  exact (integralInput_map b f (periodLabel q A φ j)).trans
    (congrArg (integralInput b A') hj)

/-- The universal substitution of the envelopes on the toric variables. -/
private theorem substitution_values
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) (m : SimplexCategory)
    (z : Fin ((m.len + 1) * l)) :
    (envelopeSubstitution (t := t₁) (s := t₂) f v
        (periodPresent_coord c q A φ q' ψ f v hv) m).hom.map.right.hom.toRingHom
        (periodPolynomial c ((cech q).obj m) (MvPolynomial.X z)) =
      periodPolynomial c ((cech q').obj m)
        (((ToricNerve.substitution q q' redMap v hv).app m).toRingHom (MvPolynomial.X z)) := by
  obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective z
  refine (envelopeSubstitution_apply (t := t₁) (s := t₂) f v
    (periodPresent_coord c q A φ q' ψ f v hv) m i j).trans
    (congrArg (periodPolynomial c ((cech q').obj m)) ?_)
  exact ((RingHom.congr_fun (onBlock_map q q' redMap v hv m)
    (MvPolynomial.X (finProdFinEquiv (i,j)))).trans
    ((MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X (by
      simp only [relabel, Equiv.symm_apply_apply])))).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison of nerves
carries a period substitution to the universal substitution of the small
envelopes. Labels may repeat, and the target may have further labels. -/
theorem periodBlockNerveIso_substitution
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    Functor.whiskerRight (ToricNerve.substitution q q' redMap v hv) P ≫
        (periodBlockNerveIso c q' A' ψ).hom =
      (periodBlockNerveIso c q A φ).hom ≫ envelopeNerveSubstitution (t := t₁) (s := t₂) f v
        (periodPresent_coord c q A φ q' ψ f v hv) := by
  apply NatTrans.ext
  funext m
  exact bundleIso_natural c A (D := (cech q).obj m) (D' := (cech q').obj m)
    (A' := A') φ ψ ((ToricNerve.substitution q q' redMap v hv).app m)
    (envelopeSubstitution (t := t₁) (s := t₂) f v
      (periodPresent_coord c q A φ q' ψ f v hv) m).hom
    (substitution_values c q A φ q' ψ f v hv m)

end Blocks

section Labelled

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

local notation "t₁" => present c q A φ

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The normalized period
cochains compute the derived limit of the small nerve formed by the period
blocks themselves. -/
def periodLabelledN : labelledPeriod c q ≅ nerveTotal (smallNerve b A t₁) :=
  chartLimit P (periodBlockNerveIso c q A φ)

/-- The defining formula, through the normalization of the nerve. -/
theorem periodLabelledN_hom : (periodLabelledN c q A φ).hom =
    liftNormalizedMap (periodBlockNerveIso c q A φ).hom ≫
      (normalizationLimit (smallNerve b A t₁)).hom := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16, p. 113.
The local comparison at one presentation, by inverse restriction from the
small nerve of the period blocks. -/
@[expose] def periodLabelledIso (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (taylorOverPeriod c).obj A ≅ (qSections b).obj A :=
  labelledToSite_wired c q A φ (present c q A φ) (periodLabelledN c q A φ)

/-- The restriction equation which determines the local comparison. -/
theorem periodLabelledIso_restrict :
    (periodLabelledIso c q A φ).hom ≫ smallRes b A t₁ =
      (labelledComparison c q A φ).hom ≫ (periodLabelledN c q A φ).hom := by
  have := smallRes_isIso_period c A t₁
  exact labelledToSite_restrict c q A φ t₁ (periodLabelledN c q A φ)

variable {R' : Type} [CommRing R'] [Algebra S R'] {k : ℕ} {V' : ToricPresentation k R'}
  (q' : Equations V') {A' : SmoothZ} (ψ : red(R') ≃+* A'.obj)
  (f : A ⟶ A') (v : Fin l → Fin k)

local notation "t₂" => present c q' A' ψ
local notation "redMap" => ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The normalized cochain map
of a substitution is the derived map on the small envelopes. -/
theorem periodLabelledN_substitution
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    (liftComplex W).map ((periodCochains p c.C c.ε c.roots).map
      (ToricNerve.substitution q q' redMap v hv)) ≫ (periodLabelledN c q' A' ψ).hom =
    (periodLabelledN c q A φ).hom ≫ nerveTotalMap
      (envelopeNerveSubstitution (t := t₁) (s := t₂) f v
        (periodPresent_coord c q A φ q' ψ f v hv)) :=
  chartLimit_square P (periodBlockNerveIso c q A φ) (periodBlockNerveIso c q' A' ψ)
    (ToricNerve.substitution q q' redMap v hv)
    (envelopeNerveSubstitution (t := t₁) (s := t₂) f v (periodPresent_coord c q A φ q' ψ f v hv))
    (periodBlockNerveIso_substitution c q A φ q' ψ f v hv)

/-- The Taylor and pointed-site maps correspond for every substitution
compatible with the labels. -/
theorem periodLabelledIso_substitution
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    (taylorOverPeriod c).map f ≫ (periodLabelledIso c q' A' ψ).hom =
      (periodLabelledIso c q A φ).hom ≫ (qSections b).map f := by
  have := smallRes_isIso_period c A' t₂
  exact via_restriction (periodLabelledIso_restrict c q A φ)
    (periodLabelledIso_restrict c q' A' ψ)
    (labelledComparison_natural c q A φ q' f ψ v hv)
    (periodLabelledN_substitution c q A φ q' ψ f v hv)
    (smallRes_envelopeSubstitution (t := t₁) (s := t₂) f v
      (periodPresent_coord c q A φ q' ψ f v hv))

end Labelled

section Graph

open MvPolynomial

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) {k : ℕ}

include q in
/-- Adjoin a finite ordered family of labels with prescribed residues,
keeping the old ones. -/
private theorem graph_enlargement (x : Fin k → red(R)) :
    ∃ U : ToricPresentation (k + l) R, Nonempty (Equations U) ∧
      (∀ j, U.ε (X (Fin.natAdd k j)) = V.ε (X j)) ∧
      ∀ i, Ideal.Quotient.mk _ (U.ε (X (Fin.castAdd l i))) = x i := by
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  let u : MvPolynomial (Fin (k + l)) S →ₐ[S] R :=
    aeval (Fin.append y (fun j => V.ε (X j)))
  have hold (j : Fin l) : u (X (Fin.natAdd k j)) = V.ε (X j) := by
    simp only [u, aeval_X, Fin.append_right]
  have hcomp : u.comp (MvPolynomial.rename (Fin.natAdd k)) = V.ε := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, hold]
  have onto : Function.Surjective u := by
    intro z
    obtain ⟨w, hw⟩ := V.onto z
    exact ⟨MvPolynomial.rename (Fin.natAdd k) w, (DFunLike.congr_fun hcomp w).trans hw⟩
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval V.smooth u onto
  have he (j : Fin l) : U.ε (X (Fin.natAdd k j)) = V.ε (X j) := by rw [hU, hold]
  refine ⟨U, q.enlarge (Fin.natAdd k) (Fin.natAdd_injective l k) he, he, fun i => ?_⟩
  rw [hU]
  simp only [u, aeval_X, Fin.append_left, hy]

end Graph

section ArbitraryMaps

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
  {R' : Type} [CommRing R'] [Algebra S R'] {k : ℕ} {V' : ToricPresentation k R'}
  (q' : Equations V') {A' : SmoothZ} (ψ : red(R') ≃+* A'.obj)

private theorem relabel_component (ψ : red(R') ≃+* A.obj) (v : Fin l → Fin k)
    (hv : ∀ j, ψ.symm (φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j)))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    (periodLabelledIso c q' A ψ).hom = (periodLabelledIso c q A φ).hom := by
  have e := periodLabelledIso_substitution c q A φ q' ψ (𝟙 A) v hv
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at e
  exact e

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Naturality of the local
comparison for every map of smooth ℤ-algebras. The target presentation is
enlarged by one label for each label of the source. -/
theorem periodLabelledIso_natural (f : A ⟶ A') :
    (taylorOverPeriod c).map f ≫ (periodLabelledIso c q' A' ψ).hom =
      (periodLabelledIso c q A φ).hom ≫ (qSections b).map f := by
  let x (i : Fin l) := ψ.symm (f.hom.hom (φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i)))))
  obtain ⟨U, ⟨u⟩, old, new⟩ := graph_enlargement q' x
  have e := relabel_component c q' A' ψ u ψ (Fin.natAdd l)
    (fun j => by rw [old, RingEquiv.symm_apply_apply])
  rw [← e]
  exact periodLabelledIso_substitution c q A φ u ψ f (Fin.castAdd k) (fun j => (new j).symm)

/-- Over a fixed smooth ring the comparison does not depend on the lift
over ℤ[q], its presentation or its equations. -/
theorem periodLabelledIso_eq (ψ : red(R') ≃+* A.obj) :
    periodLabelledIso c q' A ψ = periodLabelledIso c q A φ := by
  apply Iso.ext
  have e := periodLabelledIso_natural c q A φ q' ψ (𝟙 A)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at e
  exact e

end ArbitraryMaps

end Masullo.Foundations.PrismaticSite
