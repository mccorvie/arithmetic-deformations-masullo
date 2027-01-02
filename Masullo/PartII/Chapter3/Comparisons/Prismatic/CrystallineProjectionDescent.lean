module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionDescent_Base
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionBC
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Adams
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence

/-!
# Base change along the crystalline projection for arbitrary smooth schemes

Complete, Theorem II.3.8.2.1 (clause 1), display (II.3.8.2.3), pp. 207–211; BS Construction 4.4,
p. 37, and Theorem 1.8(5), p. 4.

Let `B` be the completed base at `p` and `π` the projection from the prism on `B` to the crystalline
prism on `B / IB`. For a smooth affine scheme `projection_rawBC_isIso` states that the canonical map

  `rawBC π (adamsOver p N f) : (ext π).obj (RΓ_Δ(X^(p) / B)) ⟶ RΓ_Δ(π^* X^(p) / (B / IB))`

is an isomorphism. We prove this for every smooth scheme `X` over `A / I`
(`globalProjection_rawBC_isIso`), with no separation or finiteness condition. The arrow is the same
canonical map, for `X` itself. It is not completed, and the prism on `B` is not crystalline.

Composing with the comparison `adamsAlphaB` of Theorem II.3.7.1.2 and with the identification
`adamsTwistIso` of the target we get the first arrow of (II.3.8.2.3)

  `globalPrimewiseProjection : K_p(X) ⊗ᴸ_B B / IB ≅ RΓ_Δ(X_k^(1) / (B / IB))`.

It agrees with `primewiseProjection` if `X` is affine, and it commutes with restriction to the open
subschemes of `X`. The second arrow of (II.3.8.2.3), to crystalline cohomology, is not treated here,
nor are the Frobenius and the product.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open ProjectionBC ProjectionDescent
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard

universe u

section Transport

/-- The base-change map is an isomorphism on isomorphic targets at the same time. -/
theorem rawBC_isIso_congr {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (a : P ⟶ Q)
    [(Under.map a).op.IsCocontinuous (testTopology Q) (testTopology P)]
    {X Y : PadicFormalTarget P} (e : X ≅ Y) (h : IsIso (rawBC a Y)) : IsIso (rawBC a X) := by
  have h₁ : IsIso (deltaPullback P e.hom) :=
    inferInstanceAs (IsIso ((deltaFunctor P).map e.hom.op))
  have h₂ : IsIso (deltaPullback Q (bcMap a e.hom)) :=
    inferInstanceAs (IsIso ((deltaFunctor Q).map ((bcFunctor a).map e.hom).op))
  have h₃ : IsIso ((ext a).map (deltaPullback P e.hom)) := Functor.map_isIso _ _
  have h₄ : IsIso ((ext a).map (deltaPullback P e.hom) ≫ rawBC a X) := by
    rw [rawBC_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((ext a).map (deltaPullback P e.hom)) _

private theorem cancel_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {K L : C}
    (α : K ≅ L) {M : D} (r : F.obj K ⟶ M) : F.map α.hom ≫ F.map α.inv ≫ r = r := by
  rw [← Category.assoc, ← F.map_comp, α.hom_inv_id, F.map_id, Category.id_comp]

private theorem inverse_square {C : Type*} [Category* C] {E E' B B' : C} (i : E ≅ B) (i' : E' ≅ B')
    {m : E' ⟶ E} {m' : B' ⟶ B} (h : m ≫ i.hom = i'.hom ≫ m') : i'.inv ≫ m = m' ≫ i.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

/-- Pasting the restriction squares of the three factors of the comparison. -/
private theorem restrict_paste {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {K K' L L' : C} {M M' N N' : D} (α : L ≅ K) (β : L' ≅ K') {r : K ⟶ K'} {d : L ⟶ L'}
    {b : F.obj L ⟶ M} {b' : F.obj L' ⟶ M'} {e : M ⟶ M'} {t : M ⟶ N} {t' : M' ⟶ N'} {s : N ⟶ N'}
    (h₁ : α.hom ≫ r = d ≫ β.hom) (h₂ : F.map d ≫ b' = b ≫ e) (h₃ : e ≫ t' = t ≫ s) :
    F.map r ≫ F.map β.inv ≫ b' ≫ t' = (F.map α.inv ≫ b ≫ t) ≫ s := by
  have h : r ≫ β.inv = α.inv ≫ d := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h₁, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

end Transport

variable (p : Nat.Primes)
local instance descentFactPrime : Fact p.val.Prime := ⟨p.property⟩

section Projection

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)

local notation "𝐁" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π" => crystallineProjection p N

private theorem projection_surjective : Function.Surjective (π).hom.toRingHom :=
  Ideal.Quotient.mk_surjective (I := Ideal.map (toCompletedBase G p) G.I)

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The change of residue base of the Adams pullback. -/
local notation "ρ" => Spec.map (CommRingCat.ofHom (completedResidue G p))

/-- The affine open subsets of `X`, pulled back to the scheme underlying the Adams pullback. -/
@[expose] def adamsFamily : AffineOpenIndex X ⥤ (pullback f ρ).Opens :=
  pulledFamily (pullback.fst f ρ)

/-- The member of the Adams pullback over an open subset `U` is the Adams pullback of `U`. -/
def adamsOpenIso (U : X.Opens) :
    (schemeCompletion 𝐏).obj ((openOver (P := 𝐏) (pullback.snd f ρ)).obj
      (pullback.fst f ρ ⁻¹ᵁ U)) ≅ adamsOver p N (U.ι ≫ f) :=
  (schemeCompletion 𝐏).mapIso (openFibreIso (P := 𝐏) f ρ U)

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208; BS Construction 4.4, p. 37.
The canonical base-change map of the Adams pullback of an arbitrary smooth scheme along the
crystalline projection is an isomorphism, for any proof that the change of tests is
cocontinuous. -/
theorem globalProjection_rawBC_isIso_of_cocontinuous [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)] :
    IsIso (rawBC π (adamsOver p N f)) := by
  have hs : Smooth (pullback.snd f ρ) := inferInstance
  refine @rawBC_isIso_of_local p.val _ 𝐏 𝐐 π _ (pullback.snd f ρ) _ _ (adamsFamily p f) _ hs
    (pulledFamily_directed _) (crystallineBP_isCrystalline p N) (projection_surjective p N)
    (projection_principalKernel p N) fun d => ?_
  let U : X.affineOpens := AsSmall.down.obj d
  have : IsAffine (U.val : Scheme) := U.property
  exact rawBC_isIso_congr π (adamsOpenIso p N f U.val)
    (projection_rawBC_isIso_of_cocontinuous p N (U.val.ι ≫ f))

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208, and BS Theorem 1.8(5), p. 4.
For every smooth scheme `X` over `A / I`, the canonical base-change map of the prismatic cohomology
of the Adams pullback along the projection from `B` to `B / IB` is an isomorphism. Nothing is
completed, the prism on `B` is not assumed crystalline, and `X` need not be quasi-compact or
separated. -/
theorem globalProjection_rawBC_isIso [Smooth f] :
    letI := instCocontinuous_of_bs_3_12 (π)
    IsIso (rawBC π (adamsOver p N f)) :=
  letI := instCocontinuous_of_bs_3_12 (π)
  globalProjection_rawBC_isIso_of_cocontinuous p N f

local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p N) (pullback.snd f (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p G))))

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208. The comparison for any object
`K` with a chosen identification `α` with the prismatic cohomology of the Adams pullback: the
reduction of `K` modulo `IB` is the prismatic cohomology of the Frobenius twist. No completeness of
`K` is needed. -/
def globalProjectionComparison [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {K : DerivedCategory (ModuleCat.{u + 1} 𝐁)} (α : RGammaDelta 𝐏 (adamsOver p N f) ≅ K) :
    (ext π).obj K ≅ RGammaDelta 𝐐 𝐓 :=
  (ext π).mapIso α.symm ≪≫
    @asIso _ _ _ _ (rawBC π (adamsOver p N f))
      (globalProjection_rawBC_isIso_of_cocontinuous p N f) ≪≫
    (deltaFunctor 𝐐).mapIso (adamsTwistIso p N f).symm.op

/-- The map of the comparison: the inverse of `α`, the canonical base-change map, and the geometric
identification of the target. -/
theorem globalProjectionComparison_hom [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {K : DerivedCategory (ModuleCat.{u + 1} 𝐁)} (α : RGammaDelta 𝐏 (adamsOver p N f) ≅ K) :
    (globalProjectionComparison p N f α).hom = (ext π).map α.inv ≫ rawBC π (adamsOver p N f) ≫
      (deltaFunctor 𝐐).map (adamsTwistIso p N f).inv.op := by
  rfl

/-- The comparison is the base-change map after the comparison `α`. -/
theorem globalProjectionComparison_factor [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {K : DerivedCategory (ModuleCat.{u + 1} 𝐁)} (α : RGammaDelta 𝐏 (adamsOver p N f) ≅ K) :
    (ext π).map α.hom ≫ (globalProjectionComparison p N f α).hom = rawBC π (adamsOver p N f) ≫
      (deltaFunctor 𝐐).map (adamsTwistIso p N f).inv.op := by
  rw [globalProjectionComparison_hom]
  exact cancel_map (ext π) α _

/-- On affine schemes this is the comparison of the affine theorem. -/
theorem globalProjectionComparison_eq_affine [Smooth f] [IsAffine X]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {K : DerivedCategory (ModuleCat.{u + 1} 𝐁)} (α : RGammaDelta 𝐏 (adamsOver p N f) ≅ K) :
    globalProjectionComparison p N f α = projectionComparison p N f α :=
  Iso.ext ((globalProjectionComparison_hom p N f α).trans (projectionComparison_hom p N f α).symm)

variable {Y : Scheme.{u}} (j : Y ⟶ X)

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208. The comparison commutes with
pullback along a map of smooth schemes, for objects `K` and `K'` whose identifications with
prismatic cohomology are compatible under a given map `r`. -/
theorem globalProjectionComparison_restrict [Smooth f] [Smooth (j ≫ f)]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {K K' : DerivedCategory (ModuleCat.{u + 1} 𝐁)} (α : RGammaDelta 𝐏 (adamsOver p N f) ≅ K)
    (β : RGammaDelta 𝐏 (adamsOver p N (j ≫ f)) ≅ K') (r : K ⟶ K')
    (h : α.hom ≫ r = deltaPullback 𝐏 (adamsMap j p N f) ≫ β.hom) :
    (ext π).map r ≫ (globalProjectionComparison p N (j ≫ f) β).hom =
      (globalProjectionComparison p N f α).hom ≫ deltaPullback 𝐐 (specialTwistMap j p N f) := by
  have e : (adamsTwistIso p N (j ≫ f)).inv ≫ bcMap π (adamsMap j p N f) =
      specialTwistMap j p N f ≫ (adamsTwistIso p N f).inv :=
    inverse_square _ _ (adamsTwistIso_natural j p N f)
  have h₃ : deltaPullback 𝐐 (bcMap π (adamsMap j p N f)) ≫
      (deltaFunctor 𝐐).map (adamsTwistIso p N (j ≫ f)).inv.op =
      (deltaFunctor 𝐐).map (adamsTwistIso p N f).inv.op ≫
        deltaPullback 𝐐 (specialTwistMap j p N f) :=
    ((deltaPullback_comp 𝐐 _ _).symm.trans (congrArg (deltaPullback 𝐐) e)).trans
      (deltaPullback_comp 𝐐 _ _)
  rw [globalProjectionComparison_hom, globalProjectionComparison_hom]
  exact restrict_paste (ext π) α β h (rawBC_naturality π (adamsMap j p N f)) h₃

end Projection

section Primewise

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (J : JointCompletion N)

local notation "π" => crystallineProjection p J.normalization
local notation "f̂" => J.structureMap f

/-- Paper: Complete Theorem II.3.8.2.1 (clause 1), display (II.3.8.2.3), p. 208. The first arrow of
(II.3.8.2.3) for an arbitrary smooth scheme `X`: the primewise object over `B` of Theorem
II.3.7.1.2, reduced modulo `IB`, is the prismatic cohomology of the Frobenius twist of the special
fibre over the crystalline prism on `B / IB`. The map is the inverse of the comparison
`adamsAlphaB` of II.3.7.1.2, then the canonical base-change map, then the geometric identification
of the twist. The second arrow of (II.3.8.2.3), to crystalline cohomology, is not part of this
statement. -/
def globalPrimewiseProjection [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology (crystallineBP p J.normalization))
      (testTopology (completedBP p J.normalization))] :
    (ext π).obj (KpB f N k p J) ≅ RGammaDelta (crystallineBP p J.normalization)
      (twistedOver (crystallineBP p J.normalization).obj.prism
        (crystallineBP_isCrystalline p J.normalization)
        (pullback.snd f̂ (Spec.map (CommRingCat.ofHom (ordinaryResidue p J.prism))))) :=
  have : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance
  globalProjectionComparison p J.normalization f̂ (adamsAlphaB f N k p J)

/-- The formula for the first arrow of (II.3.8.2.3). -/
theorem globalPrimewiseProjection_hom [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology (crystallineBP p J.normalization))
      (testTopology (completedBP p J.normalization))] :
    (globalPrimewiseProjection p f N k J).hom = (ext π).map (adamsAlphaB f N k p J).inv ≫
      rawBC π (adamsOver p J.normalization f̂) ≫
        (deltaFunctor (crystallineBP p J.normalization)).map
          (adamsTwistIso p J.normalization f̂).inv.op := by
  rfl

/-- After the comparison of Theorem II.3.7.1.2, the first arrow is the base-change map. -/
theorem globalPrimewiseProjection_factor [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology (crystallineBP p J.normalization))
      (testTopology (completedBP p J.normalization))] :
    (ext π).map (adamsAlphaB f N k p J).hom ≫ (globalPrimewiseProjection p f N k J).hom =
      rawBC π (adamsOver p J.normalization f̂) ≫
        (deltaFunctor (crystallineBP p J.normalization)).map
          (adamsTwistIso p J.normalization f̂).inv.op :=
  have : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance
  globalProjectionComparison_factor p J.normalization f̂ (adamsAlphaB f N k p J)

/-- On affine schemes the first arrow is the one of the affine theorem. -/
theorem globalPrimewiseProjection_eq_affine [Smooth f] [IsAffine X]
    [(Under.map π).op.IsCocontinuous (testTopology (crystallineBP p J.normalization))
      (testTopology (completedBP p J.normalization))] :
    globalPrimewiseProjection p f N k J = primewiseProjection p f N k J :=
  Iso.ext ((globalPrimewiseProjection_hom p f N k J).trans
    (primewiseProjection_hom p f N k J).symm)

variable {Y : Scheme.{u}} (j : Y ⟶ X)

/-- The two constructions of the map of Adams pullbacks induced by a map of schemes agree. -/
theorem overMap_eq_adamsMap [Etale j] :
    AdamsPullback.overMap j f N p J = adamsMap j p J.normalization f̂ := by
  rfl

/-- Restriction of the primewise object over `B` along an étale morphism, computed on marked charts.
It is the map of Theorem II.3.7.1.2 which corresponds under `adamsAlphaB` to the geometric
pullback. -/
@[expose] def primewiseRestriction [Etale j] [Smooth f] :
    KpB f N k p J ⟶ KpB (j ≫ f) N k p J :=
  (total (CompletedBase J.prism p)).map
    (marked_pullback j f N k p J (markedCharts f N k p J) (markedCharts (j ≫ f) N k p J)
      (marked_restriction_iso j f N k p J (markedCharts f N k p J)
        (markedCharts (j ≫ f) N k p J)).choose).choose

/-- Paper: Complete Theorem II.3.8.2.1 (clause 1), display (II.3.8.2.3), p. 208. The first arrow of
(II.3.8.2.3) commutes with restriction along every étale morphism. -/
theorem globalPrimewiseProjection_restrict [Etale j] [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology (crystallineBP p J.normalization))
      (testTopology (completedBP p J.normalization))] :
    (ext π).map (primewiseRestriction p f N k J j) ≫
        (globalPrimewiseProjection p (j ≫ f) N k J).hom =
      (globalPrimewiseProjection p f N k J).hom ≫
        deltaPullback (crystallineBP p J.normalization)
          (specialTwistMap j p J.normalization f̂) := by
  have h₁ : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance
  have h₂ : Smooth (j ≫ f̂) := inferInstance
  exact globalProjectionComparison_restrict p J.normalization f̂ j (adamsAlphaB f N k p J)
    (adamsAlphaB (j ≫ f) N k p J) (primewiseRestriction p f N k J j)
    (adamsAlphaB_restrict j f N k p J)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 1), display (II.3.8.2.3), p. 208. On every affine
open subset `U` of `X` the first arrow restricts to the one of the affine theorem for `U`. -/
theorem globalPrimewiseProjection_affineOpen [Smooth f] (U : X.affineOpens)
    [(Under.map π).op.IsCocontinuous (testTopology (crystallineBP p J.normalization))
      (testTopology (completedBP p J.normalization))] :
    have : IsAffine (U.val : Scheme) := U.property
    (ext π).map (primewiseRestriction p f N k J U.val.ι) ≫
        (primewiseProjection p (U.val.ι ≫ f) N k J).hom =
      (globalPrimewiseProjection p f N k J).hom ≫
        deltaPullback (crystallineBP p J.normalization)
          (specialTwistMap U.val.ι p J.normalization f̂) := by
  intro _
  rw [← globalPrimewiseProjection_eq_affine]
  exact globalPrimewiseProjection_restrict p f N k J U.val.ι

end Primewise

end Masullo.ADIV.PrimeComparison.Prismatic
