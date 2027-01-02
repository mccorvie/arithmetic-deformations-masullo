module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDescent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Adams

/-!
# Descent of the Frobenius isomorphism for the Adams pullback (II.3.8.2.1 c8)

Complete, Theorem II.3.8.2.1, p. 208, equations (II.3.8.2.3) and (II.3.8.2.4) (TeX 17226–17261).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 1.8(5), p. 4.

For an arbitrary smooth `A₀`-scheme `X` the affine opens `U` of `X` give the family of
affine opens `U_k` of the special fibre `X_k`. `adamsFrobeniusDescent` identifies the derived limit
of `(RΓ_Δ(U_k / S) ⊗_{S, φ_S} S)^` with the prismatic cohomology of the base change to `S` of the
Adams pullback of `X`. This base change is `X_k^(1)` by `adamsTwistIso`.

* `adamsFrobeniusDescent_projection`: over an affine open `U` the isomorphism is `affinePhi` for the
  special fibre `U_k`, after `openFibreIso` and `adamsTwistIso` for `U`.
* `adamsFrobeniusDescent_affine`: for affine `X` it is `affinePhi` for `X_k`.
* `globalFrobeniusDescent` and its lemmas are the statements over the uncompleted base, with
  `affinePhiGlobal` in place of `affinePhi`.

`X` need not be quasi-compact or separated, and Frobenius need not be flat.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The special fibre of a smooth scheme is smooth. -/
theorem specialFibre_smooth [Smooth f] : Smooth (specialFibre p f) :=
  inferInstanceAs (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))))

/-- The special fibre of an affine scheme is affine. -/
theorem specialFibre_affine [IsAffine X] :
    IsAffine (pullback f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))) :=
  inferInstance

/-- The members of the family of special fibres are affine. -/
theorem fibreFamily_isAffine (d : AffineOpenIndex X) : IsAffine ((fibreFamily p f).obj d) :=
  fibreFamily_affine p f (AsSmall.down.obj d)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208. The source of (II.3.8.2.4) for the
special fibre `X_k`: the completed extension of `RΓ_Δ(X_k / S)` along `φ_S`. -/
@[expose] def fibreExtended :
    DerivedCategory (ModuleCat.{u + 1} (crystallineBP p N).obj.carrier) :=
  frobeniusExtended p (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
    (specialFibre p f)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208, equation (II.3.8.2.4). The isomorphism
`affinePhi` for the special fibre of a smooth affine scheme. -/
@[expose] def fibrePhi [Smooth f] [IsAffine X] :
    fibreExtended p N f ≅ RGammaDelta (crystallineBP p N)
      (twistedOver (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (specialFibre p f)) :=
  @affinePhi p _ _ _ _ (crystallineBP p N).obj.prism _ (specialFibre p f)
    (crystallineBP_isCrystalline p N) (specialFibre_smooth p f) (specialFibre_affine p f)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The derived limit, over the affine opens
`U` of `X`, of the completed Frobenius extensions of `RΓ_Δ(U_k / S)`. -/
@[expose] def fibreSourceLimit [Smooth f] :
    DerivedCategory (ModuleCat.{u + 1} (crystallineBP p N).obj.carrier) :=
  @frobeniusSourceLimit p _ _ _ _ (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
    _ (specialFibre p f) _ _ (fibreFamily p f) (specialFibre_smooth p f) (fibreFamily_isAffine p f)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4); BS Theorem 1.8(5),
p. 4. The descent isomorphism for the special fibre, with target `RΓ_Δ(X_k^(1) / S)`. -/
def fibreFrobeniusDescent [Smooth f] :
    fibreSourceLimit p N f ≅ RGammaDelta (crystallineBP p N)
      (twistedOver (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (specialFibre p f)) :=
  @frobeniusGlobalDescent p _ _ _ _ (crystallineBP p N).obj.prism
    (crystallineBP_isCrystalline p N) _ (specialFibre p f) _ _ (fibreFamily p f)
    (specialFibre_smooth p f) (pulledFamily_directed _) (fibreFamily_isAffine p f)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equations (II.3.8.2.3), (II.3.8.2.4).
For an arbitrary smooth `A₀`-scheme `X`, the derived limit of the completed Frobenius extensions of
`RΓ_Δ(U_k / S)` over the affine opens `U` of `X` is the prismatic cohomology over `S` of the base
change of the Adams pullback of `X`. -/
def adamsFrobeniusDescent [Smooth f] :
    fibreSourceLimit p N f ≅
      RGammaDelta (crystallineBP p N) (bc (crystallineProjection p N) (adamsOver p N f)) :=
  fibreFrobeniusDescent p N f ≪≫ (deltaFunctor (crystallineBP p N)).mapIso (adamsTwistIso p N f).op

/-- The isomorphism for the Adams pullback is the one for `X_k^(1)` followed by `adamsTwistIso`. -/
theorem adamsFrobeniusDescent_hom [Smooth f] :
    (adamsFrobeniusDescent p N f).hom = (fibreFrobeniusDescent p N f).hom ≫
      deltaPullback (crystallineBP p N) (adamsTwistIso p N f).hom := by rfl

/-- The source of (II.3.8.2.4) does not change under `openFibreIso`, which identifies the inverse
image of `U` in `X_k` with `U_k`. -/
@[expose] def openFibreSource (U : X.Opens) :
    frobeniusExtended p (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        ((pullback.fst f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) ⁻¹ᵁ U).ι ≫
          specialFibre p f) ⟶
      fibreExtended p N (U.ι ≫ f) :=
  frobeniusRestriction p (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
    (openFibreIso (P := crystallineBP p N) f
      (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U).inv

/-- The comparison of sources is an isomorphism. -/
theorem openFibreSource_isIso (U : X.Opens) : IsIso (openFibreSource p N f U) :=
  frobeniusRestriction_isIso p (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N) _
    (openFibreIso (P := crystallineBP p N) f
      (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U).isIso_inv

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The marked projection of the derived
limit onto the completed Frobenius extension of `RΓ_Δ(U_k / S)`, for `U` affine open in `X`. -/
@[expose] def fibreSourceProjection [Smooth f] (U : X.affineOpens) :
    fibreSourceLimit p N f ⟶ fibreExtended p N (U.val.ι ≫ f) :=
  @frobeniusSourceProjection p _ _ _ _ (crystallineBP p N).obj.prism
      (crystallineBP_isCrystalline p N) _ (specialFibre p f) _ _ (fibreFamily p f)
      (specialFibre_smooth p f) (fibreFamily_isAffine p f) (affineOpenIndex U) ≫
    openFibreSource p N f U.val

private theorem cancel_restriction {C : Type*} [Category* C] {E E' B B' : C} {r : E ⟶ E'}
    {r' : E' ⟶ E} {φ : E ⟶ B} {φ' : E' ⟶ B'} {t : B' ⟶ B} (h : r ≫ r' = 𝟙 E)
    (h' : r' ≫ φ = φ' ≫ t) : φ = r ≫ φ' ≫ t := by
  rw [← h', ← Category.assoc, h, Category.id_comp]

/-- `affinePhi` is compatible with the identification of the inverse image of `U` with `U_k`. -/
theorem openFibreSource_affinePhi [Smooth f] (U : X.affineOpens) :
    have := U.property
    (@affinePhiOpen p _ _ _ _ (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N) _
        (specialFibre p f) (specialFibre_smooth p f) ((fibreFamily p f).obj (affineOpenIndex U))
        (fibreFamily_affine p f U)).hom =
      openFibreSource p N f U.val ≫ (fibrePhi p N (U.val.ι ≫ f)).hom ≫
        deltaPullback (crystallineBP p N) (openFibreTwist p N f U.val) := by
  intro h₁
  let P := (crystallineBP p N).obj.prism
  let hc := crystallineBP_isCrystalline p N
  let e := openFibreIso (P := crystallineBP p N) f
    (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U.val
  have hi : IsAffine U.val := h₁
  have n := @affinePhi_natural p _ _ _ _ P hc _ _ _ _
    (@instSmoothOpenRestriction _ _ (specialFibre p f) (specialFibre_smooth p f)
      ((fibreFamily p f).obj (affineOpenIndex U)))
    (specialFibre_smooth p (U.val.ι ≫ f)) (fibreFamily_affine p f U)
    (specialFibre_affine p (U.val.ι ≫ f)) e.hom
  have c : frobeniusRestriction p P hc e.inv ≫ frobeniusRestriction p P hc e.hom = 𝟙 _ :=
    (frobeniusRestriction_comp p P hc e.hom e.inv).symm.trans
      ((congrArg (frobeniusRestriction p P hc) e.hom_inv_id).trans
        (frobeniusRestriction_id p P hc _))
  exact cancel_restriction c n

private theorem openFibreTwist_comp (U : X.Opens) :
    openFibreTwist p N f U ≫ specialTwistMap U.ι p N f =
      twistedRestriction (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (specialFibre p f)
        (pullback.fst f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) ⁻¹ᵁ U) :=
  ((targetFunctor (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))).map_comp
    _ _).symm.trans (congrArg (targetFunctor (crysEnd (crystallineBP p N)
      (crystallineBP_isCrystalline p N))).map (openFibreIso_inclusion (P := crystallineBP p N) f
        (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U))

private theorem project_square {C : Type*} [Category* C] {L L₁ L₂ T T₁ T₂ : C} {d : L ⟶ T}
    {s : T ⟶ T₂} {t : T₂ ⟶ T₁} [Mono t] {r : T ⟶ T₁} {π : L ⟶ L₁} {o : L₁ ⟶ L₂} {φ : L₁ ⟶ T₁}
    {φ' : L₂ ⟶ T₂} (h₁ : r = s ≫ t) (h₂ : d ≫ r = π ≫ φ) (h₃ : φ = o ≫ φ' ≫ t) :
    d ≫ s = (π ≫ o) ≫ φ' := by
  rw [← cancel_mono t]
  simp only [Category.assoc]
  rw [← h₁, h₂, h₃]

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). Over an
affine open `U` of `X`, the isomorphism for `X_k^(1)` is `affinePhi` for `U_k`. -/
theorem fibreFrobeniusDescent_projection [Smooth f] (U : X.affineOpens) :
    have := U.property
    (fibreFrobeniusDescent p N f).hom ≫
        deltaPullback (crystallineBP p N) (specialTwistMap U.val.ι p N f) =
      fibreSourceProjection p N f U ≫ (fibrePhi p N (U.val.ι ≫ f)).hom := by
  intro _
  have hi : IsIso (openFibreTwist p N f U.val).op :=
    @isIso_op _ _ _ _ _ (instIsIsoOpenFibreTwist p N f U.val)
  have ht : IsIso (deltaPullback (crystallineBP p N) (openFibreTwist p N f U.val)) :=
    @Functor.map_isIso _ _ _ _ _ _ (deltaFunctor (crystallineBP p N)) _ hi
  have e₁ := (congrArg (deltaPullback (crystallineBP p N)) (openFibreTwist_comp p N f U.val)).symm
    |>.trans (deltaPullback_comp (crystallineBP p N) _ _)
  have e₂ := @frobeniusGlobalDescent_projection p _ _ _ _ (crystallineBP p N).obj.prism
    (crystallineBP_isCrystalline p N) _ (specialFibre p f) _ _ (fibreFamily p f)
    (specialFibre_smooth p f) (pulledFamily_directed _) (fibreFamily_isAffine p f)
    (affineOpenIndex U)
  exact @project_square _ _ _ _ _ _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ ht) _ _ _ _ _
    e₁ e₂ (openFibreSource_affinePhi p N f U)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equations (II.3.8.2.3) and
(II.3.8.2.4). Over an affine open `U` of `X`, the isomorphism for the Adams pullback of `X` is
`affinePhi` for `U_k` followed by `adamsTwistIso` for `U`. -/
theorem adamsFrobeniusDescent_projection [Smooth f] (U : X.affineOpens) :
    have := U.property
    (adamsFrobeniusDescent p N f).hom ≫ deltaPullback (crystallineBP p N)
        (bcMap (crystallineProjection p N) (adamsMap U.val.ι p N f)) =
      fibreSourceProjection p N f U ≫ (fibrePhi p N (U.val.ι ≫ f)).hom ≫
        deltaPullback (crystallineBP p N) (adamsTwistIso p N (U.val.ι ≫ f)).hom := by
  intro _
  have e₁ := (deltaPullback_comp (crystallineBP p N) _ _).symm.trans
    ((congrArg (deltaPullback (crystallineBP p N)) (adamsTwistIso_natural U.val.ι p N f)).trans
      (deltaPullback_comp (crystallineBP p N) _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (fibreFrobeniusDescent_projection p N f U)).trans (Category.assoc _ _ _))))

/-- Restriction to an open subscheme on the source of (II.3.8.2.4) for special fibres. -/
@[expose] def fibreRestriction (U : X.Opens) : fibreExtended p N f ⟶ fibreExtended p N (U.ι ≫ f) :=
  frobeniusRestriction p (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
    (fibreMap (P := crystallineBP p N) f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U.ι)

private theorem frobeniusOpen_openFibreSource (U : X.Opens) :
    frobeniusOpen p (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (specialFibre p f) (pullback.fst f
          (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) ⁻¹ᵁ U) ≫ openFibreSource p N f U =
      fibreRestriction p N f U := by
  let P := (crystallineBP p N).obj.prism
  let hc := crystallineBP_isCrystalline p N
  let e := openFibreIso (P := crystallineBP p N) f
    (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U
  have h := (Iso.inv_comp_eq e).mpr (openFibreIso_inclusion (P := crystallineBP p N) f
    (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U).symm
  exact (frobeniusRestriction_comp p P hc e.inv _).symm.trans
    (congrArg (frobeniusRestriction p P hc) h)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. For affine `X`, the derived limit over
the affine opens of `X` is the completed Frobenius extension of `RΓ_Δ(X_k / S)`. -/
def fibreSourceIso [Smooth f] [IsAffine X] : fibreExtended p N f ≅ fibreSourceLimit p N f :=
  @affineSourceIso p _ _ _ _ (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N) _
    (specialFibre p f) _ _ (fibreFamily p f) (specialFibre_smooth p f) (pulledFamily_directed _)
    (fibreFamily_isAffine p f) (affineOpenIndex ⟨⊤, isAffineOpen_top X⟩) rfl

/-- The components of the identification for affine `X` are the restriction maps to the `U_k`. -/
theorem fibreSourceIso_projection [Smooth f] [IsAffine X] (U : X.affineOpens) :
    (fibreSourceIso p N f).hom ≫ fibreSourceProjection p N f U = fibreRestriction p N f U.val := by
  have e := @affineSourceIso_projection p _ _ _ _ (crystallineBP p N).obj.prism
    (crystallineBP_isCrystalline p N) _ (specialFibre p f) _ _ (fibreFamily p f)
    (specialFibre_smooth p f) (specialFibre_affine p f) (pulledFamily_directed _)
    (fibreFamily_isAffine p f) (affineOpenIndex ⟨⊤, isAffineOpen_top X⟩) rfl (affineOpenIndex U)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    (frobeniusOpen_openFibreSource p N f U.val))

/-- For affine `X`, the projection of the derived limit at the affine open `⊤` is invertible. -/
theorem fibreSourceProjection_top_isIso [Smooth f] [IsAffine X] :
    IsIso (fibreSourceProjection p N f ⟨⊤, isAffineOpen_top X⟩) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (@frobeniusSourceProjection_top_isIso p _ _ _ _ (crystallineBP p N).obj.prism
      (crystallineBP_isCrystalline p N) _ (specialFibre p f) _ _ (fibreFamily p f)
      (specialFibre_smooth p f) (pulledFamily_directed _) (fibreFamily_isAffine p f)
      (affineOpenIndex ⟨⊤, isAffineOpen_top X⟩) rfl)
    (openFibreSource_isIso p N f ⊤)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). For affine
`X`, descent for `X_k^(1)` gives back `affinePhi` for `X_k`. -/
theorem fibreFrobeniusDescent_affine [Smooth f] [IsAffine X] :
    (fibreSourceIso p N f).hom ≫ (fibreFrobeniusDescent p N f).hom = (fibrePhi p N f).hom :=
  @frobeniusGlobalDescent_affine p _ _ _ _ (crystallineBP p N).obj.prism
    (crystallineBP_isCrystalline p N) _ (specialFibre p f) _ _ (fibreFamily p f)
    (specialFibre_smooth p f) (specialFibre_affine p f) (pulledFamily_directed _)
    (fibreFamily_isAffine p f) (affineOpenIndex ⟨⊤, isAffineOpen_top X⟩) rfl

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equations (II.3.8.2.3) and
(II.3.8.2.4). For affine `X`, descent for the Adams pullback gives back `affinePhi` for `X_k`
followed by `adamsTwistIso`. -/
theorem adamsFrobeniusDescent_affine [Smooth f] [IsAffine X] :
    (fibreSourceIso p N f).hom ≫ (adamsFrobeniusDescent p N f).hom =
      (fibrePhi p N f).hom ≫ deltaPullback (crystallineBP p N) (adamsTwistIso p N f).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (fibreFrobeniusDescent_affine p N f))

end Adams

section Global

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208. The source of (II.3.8.2.4) over the
uncompleted base, for the reduction `X_k`. This is the source of `affinePhiGlobal`. -/
@[expose] def globalExtended : DerivedCategory (ModuleCat.{u + 1}
    (crystallineBP p (jointOfBridge N).normalization).obj.carrier) :=
  fibreExtended p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- Paper: Complete Equation (II.3.8.2.1), p. 207. The twist `X_k^(1)` over the uncompleted base.
This is the target of `affinePhiGlobal`. -/
@[expose] def globalTwist :
    PadicFormalTarget (crystallineBP p (jointOfBridge N).normalization) :=
  twistedOver (crystallineBP p (jointOfBridge N).normalization).obj.prism
    (crystallineBP_isCrystalline p (jointOfBridge N).normalization)
    (specialFibre p ((jointOfBridge N).structureMap f))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The base change to `S` of the Adams pullback, over
the uncompleted base. -/
@[expose] def globalAdams :
    PadicFormalTarget (crystallineBP p (jointOfBridge N).normalization) :=
  bc (crystallineProjection p (jointOfBridge N).normalization)
    (adamsOver p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The identification of the base change of the Adams
pullback with `X_k^(1)`. -/
@[expose] def globalAdamsTwist : globalAdams N p f ≅ globalTwist N p f :=
  adamsTwistIso p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- `affinePhiGlobal` is the isomorphism `fibrePhi` for the completed base. -/
theorem affinePhiGlobal_eq_fibrePhi [Smooth f] [IsAffine X] :
    have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
    (affinePhiGlobal N p f).hom =
      (fibrePhi p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)).hom := by
  intro _
  exact affinePhiGlobal_eq_affinePhi N p f
    (specialFibre_smooth p ((jointOfBridge N).structureMap f))
    (specialFibre_affine p ((jointOfBridge N).structureMap f))

/-- Restriction to an open subscheme commutes with the change of residue base. -/
theorem structureMap_open (U : X.Opens) :
    (jointOfBridge N).structureMap (U.ι ≫ f) = U.ι ≫ (jointOfBridge N).structureMap f :=
  Category.assoc _ _ _

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The derived limit, over the affine opens
`U` of `X`, of the completed Frobenius extensions of `RΓ_Δ(U_k / S)`, over the uncompleted base. -/
@[expose] def globalSourceLimit [Smooth f] : DerivedCategory (ModuleCat.{u + 1}
    (crystallineBP p (jointOfBridge N).normalization).obj.carrier) :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  fibreSourceLimit p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- The marked projection of the derived limit at an affine open `U` of `X`, onto the source of
`affinePhiGlobal` for `U`. -/
@[expose] def globalSourceProjection [Smooth f] (U : X.affineOpens) :
    globalSourceLimit N p f ⟶ globalExtended N p (U.val.ι ≫ f) :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  fibreSourceProjection p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f) U

/-- The map of twists `U_k^(1) ⟶ X_k^(1)` for an open subscheme of `X`. -/
@[expose] def globalTwistMap (U : X.Opens) : globalTwist N p (U.ι ≫ f) ⟶ globalTwist N p f :=
  specialTwistMap U.ι p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- The map of base-changed Adams pullbacks for an open subscheme of `X`. -/
@[expose] def globalAdamsMap (U : X.Opens) : globalAdams N p (U.ι ≫ f) ⟶ globalAdams N p f :=
  bcMap (crystallineProjection p (jointOfBridge N).normalization)
    (adamsMap U.ι p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4). For an arbitrary
smooth scheme `X` over the special fibre of the uncompleted base, the derived limit of the completed
Frobenius extensions of `RΓ_Δ(U_k / S)` is `RΓ_Δ(X_k^(1) / S)`. -/
def globalFrobeniusDescent [Smooth f] :
    globalSourceLimit N p f ≅ RGammaDelta _ (globalTwist N p f) :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  fibreFrobeniusDescent p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equations (II.3.8.2.3), (II.3.8.2.4). The
same isomorphism with the base change of the Adams pullback of `X` as its target. -/
def globalAdamsDescent [Smooth f] :
    globalSourceLimit N p f ≅ RGammaDelta _ (globalAdams N p f) :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  adamsFrobeniusDescent p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- The two global isomorphisms differ by the identification of the Adams pullback. -/
theorem globalAdamsDescent_hom [Smooth f] :
    (globalAdamsDescent N p f).hom = (globalFrobeniusDescent N p f).hom ≫
      deltaPullback _ (globalAdamsTwist N p f).hom := by rfl

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). Over every
affine open `U` of `X`, the global isomorphism is the isomorphism `affinePhiGlobal` of clause 7. -/
theorem globalFrobeniusDescent_projection [Smooth f] (U : X.affineOpens) :
    have := U.property
    (globalFrobeniusDescent N p f).hom ≫ deltaPullback _ (globalTwistMap N p f U.val) =
      globalSourceProjection N p f U ≫ (affinePhiGlobal N p (U.val.ι ≫ f)).hom := by
  intro h
  have hs := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  exact (fibreFrobeniusDescent_projection p (jointOfBridge N).normalization
    ((jointOfBridge N).structureMap f) U).trans
      (congrArg (_ ≫ ·) (@affinePhiGlobal_eq_fibrePhi _ _ _ N p _ _ (U.val.ι ≫ f) _ h).symm)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equations (II.3.8.2.3) and
(II.3.8.2.4). Over every affine open `U` of `X`, the isomorphism for the Adams pullback is
`affinePhiGlobal` for `U` followed by the identification of the Adams pullback of `U`. -/
theorem globalAdamsDescent_projection [Smooth f] (U : X.affineOpens) :
    have := U.property
    (globalAdamsDescent N p f).hom ≫ deltaPullback _ (globalAdamsMap N p f U.val) =
      globalSourceProjection N p f U ≫ (affinePhiGlobal N p (U.val.ι ≫ f)).hom ≫
        deltaPullback _ (globalAdamsTwist N p (U.val.ι ≫ f)).hom := by
  intro h
  have hs := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  exact (adamsFrobeniusDescent_projection p (jointOfBridge N).normalization
    ((jointOfBridge N).structureMap f) U).trans (congrArg (fun t => _ ≫ t ≫ _)
      (@affinePhiGlobal_eq_fibrePhi _ _ _ N p _ _ (U.val.ι ≫ f) _ h).symm)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. For affine `X` the derived limit over the
affine opens is the source of `affinePhiGlobal` for `X`. -/
def globalSourceIso [Smooth f] [IsAffine X] : globalExtended N p f ≅ globalSourceLimit N p f :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  fibreSourceIso p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- Restriction to an open subscheme on the source of `affinePhiGlobal`. -/
@[expose] def globalRestriction (U : X.Opens) :
    globalExtended N p f ⟶ globalExtended N p (U.ι ≫ f) :=
  fibreRestriction p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f) U

/-- The components of the identification for affine `X` are the restriction maps. -/
theorem globalSourceIso_projection [Smooth f] [IsAffine X] (U : X.affineOpens) :
    (globalSourceIso N p f).hom ≫ globalSourceProjection N p f U =
      globalRestriction N p f U.val :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  fibreSourceIso_projection p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f) U

/-- For affine `X`, the projection of the derived limit at the affine open `⊤` is invertible. -/
theorem globalSourceProjection_top_isIso [Smooth f] [IsAffine X] :
    IsIso (globalSourceProjection N p f ⟨⊤, isAffineOpen_top X⟩) :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  fibreSourceProjection_top_isIso p (jointOfBridge N).normalization
    ((jointOfBridge N).structureMap f)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). For affine
`X`, descent gives back the isomorphism `affinePhiGlobal` of clause 7. -/
theorem globalFrobeniusDescent_affine [Smooth f] [IsAffine X] :
    (globalSourceIso N p f).hom ≫ (globalFrobeniusDescent N p f).hom =
      (affinePhiGlobal N p f).hom :=
  have := ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  (fibreFrobeniusDescent_affine p (jointOfBridge N).normalization
    ((jointOfBridge N).structureMap f)).trans (affinePhiGlobal_eq_fibrePhi N p f).symm

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equations (II.3.8.2.3) and
(II.3.8.2.4). For affine `X`, descent for the Adams pullback gives back `affinePhiGlobal` followed
by the identification of the Adams pullback. -/
theorem globalAdamsDescent_affine [Smooth f] [IsAffine X] :
    (globalSourceIso N p f).hom ≫ (globalAdamsDescent N p f).hom =
      (affinePhiGlobal N p f).hom ≫ deltaPullback _ (globalAdamsTwist N p f).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (globalFrobeniusDescent_affine N p f))

end Global

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
