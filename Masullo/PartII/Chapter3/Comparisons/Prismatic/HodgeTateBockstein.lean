module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Thickened

/-!
# The Bockstein of the Hodge–Tate complex

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17346–17423).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Section 6.

Let `X` be a smooth scheme over `A/I`, let `B` be the completed base at `p` and `J = (d_p)`. The
conormal triangle `K̄ ⊗ J/J² ⟶ K₂ ⟶ K̄ ⟶` of complexes of étale sheaves on the Adams pullback gives
a Bockstein `Hʲ(K̄) ⟶ Hʲ⁺¹(K̄) ⊗ J/J²` on cohomology sheaves. On the derived sections over a chart
`U_p^(1)` induced from an affine étale chart `U` of `X` it is the cochain Bockstein
`fibreBockstein` of the Adams diagonal of any presentation of `U`, tensored with the class of `d_p`.
All identifications respect restriction and there is no sign.

The statements on cochains concern the charts induced from `X`. It is not claimed that these charts
generate the étale topology of the Adams pullback, or that presheaves on them are sheaves.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite Simplicial
open Pretriangulated Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateChart
open SiteSquare CechCochains
open Masullo.Foundations.PrismaticSite.SectionModels
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

section Classes

variable {N : Normalization G} {p : Nat.Primes} [Fact p.val.Prime] {R : CommAlgCat.{u} (A ⧸ G.I)}

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J

/-- The cochain Bockstein on the classes of a presentation, in the orientation given by `d_p`. -/
@[expose] def classBockstein (M : Presentation N p R) (j : ℕ) :
    M.classes j →ₗ[C] M.classes (j + 1) :=
  fibreBockstein J M.D.algebras (toCompletedBase G p (N.d p)) (completedBP_ideal p N)
    (markedGenerator_regular M.D) j

end Classes

section Affine

variable (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

/-- The ideal of the completed prism is invertible. -/
theorem completedBP_invertible : Module.Invertible (completedBP p N).obj.carrier
    (completedBP p N).obj.prism.ideal := (completedBP p N).obj.prism.invertible

attribute [local instance] completedBP_invertible

/-- The conormal data `B → B/J² → B/J` of the completed prism. -/
@[expose] def adamsConormal : ConormalData (completedBP p N).obj.carrier
    ((completedBP p N).obj.carrier ⧸ (completedBP p N).obj.prism.ideal ^ 2)
    ((completedBP p N).obj.carrier ⧸ (completedBP p N).obj.prism.ideal) :=
  prismConormal (completedBP p N)

/-- The class of `d_p` in `J/J²`. -/
@[expose] def adamsGenerator : (adamsConormal p N).L :=
  (completedBP p N).obj.prism.ideal.toCotangent ⟨toCompletedBase G p (N.d p),
    (completedBP_ideal p N).symm ▸ Ideal.mem_span_singleton_self _⟩

theorem adamsConormal_generated :
    (adamsConormal p N).Generated (toCompletedBase G p (N.d p)) (adamsGenerator p N) :=
  prismConormal_generated (completedBP_ideal p N) _

theorem adamsConormal_principal : (adamsConormal p N).Principal :=
  ⟨_, _, adamsConormal_generated p N⟩

variable {p N}
variable {R R' : CommAlgCat.{u} (A ⧸ G.I)} (M : Presentation N p R) (M' : Presentation N p R')
  {g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {g' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- The classes of the presentation through the Adams diagonal. -/
private theorem affineClasses_diagonal
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) (j : ℕ) :
    (affineClasses M hg j).hom =
      reducedCohomologyMap (adamsConormal p N) (diagonalSections M hg).hom j ≫
        cochainClasses (B := (completedBP p N).obj.carrier) (completedBP p N).obj.prism.ideal
          M.D.algebras j :=
  (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein of the prismatic cohomology of the Adams
pullback of an affine scheme is the cochain Bockstein of the Adams diagonal of a presentation,
tensored with the class of `d_p`. There is no sign. -/
theorem affineClasses_bockstein
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) (j : ℕ)
    (γ : reducedCohomology (adamsConormal p N)
      (RGammaDelta (completedBP p N) (adamsOver p N g)) j) :
    (adamsConormal p N).twist.map (affineClasses M hg (j + 1)).hom
        (moduleBockstein (adamsConormal p N) (adamsConormal_principal p N) _ j γ) =
      (adamsConormal p N).twistTerm (adamsGenerator p N) _
        (ULift.up (classBockstein M j ((affineClasses M hg j).hom γ).down)) := by
  let c := adamsConormal p N
  let hc := adamsConormal_principal p N
  let q := (diagonalSections M hg).hom
  let κ (n : ℕ) := cochainClasses (B := (completedBP p N).obj.carrier)
    (completedBP p N).obj.prism.ideal M.D.algebras n
  have n := ConcreteCategory.congr_hom (moduleBockstein_natural c hc q j) γ
  have h := moduleBockstein_fibreBockstein (completedBP p N).obj.prism.ideal M.D.algebras hc
    (toCompletedBase G p (N.d p)) (completedBP_ideal p N) (completedBP_regular p N)
    ((completedBP_ideal p N).symm ▸ Ideal.mem_span_singleton_self _) (markedGenerator_regular M.D) j
    (reducedCohomologyMap c q j γ)
  have e (n : ℕ) : (affineClasses M hg n).hom = reducedCohomologyMap c q n ≫ κ n :=
    affineClasses_diagonal M hg n
  rw [e, e]
  refine (ConcreteCategory.congr_hom (c.twist.map_comp _ (κ (j + 1))) _).trans ?_
  exact (congrArg (c.twist.map (κ (j + 1))) n.symm).trans h

theorem affineClasses_bijective
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) (j : ℕ) :
    Function.Bijective (affineClasses M hg j).hom :=
  (ConcreteCategory.isIso_iff_bijective _).mp (affineClasses M hg j).isIso_hom

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The cochain Bockstein commutes with the maps of classes
given by maps of smooth algebras, for presentations chosen independently. -/
theorem classBockstein_restrict {v : adamsOver p N g' ⟶ adamsOver p N g}
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g') (ρ : R →ₐ[A ⧸ G.I] R')
    (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v) (j : ℕ) (x : M.classes j) :
    classBockstein M' j (M.map M' ρ j x) = M.map M' ρ (j + 1) (classBockstein M j x) := by
  let c := adamsConormal p N
  let hc := adamsConormal_principal p N
  let q := deltaPullback (completedBP p N) v
  obtain ⟨γ, hγ⟩ := (affineClasses_bijective M hg j).2 (ULift.up x)
  have r (n : ℕ) := affineClasses_restrict M M' hg hg' ρ w hv n
  have hx : ((affineClasses M' hg' j).hom (reducedCohomologyMap c q j γ)).down =
      M.map M' ρ j x := by
    refine (congrArg ULift.down (ConcreteCategory.congr_hom (r j) γ)).trans ?_
    exact congrArg (fun t => M.map M' ρ j (ULift.down t)) hγ
  have n := ConcreteCategory.congr_hom (moduleBockstein_natural c hc q j) γ
  have h₁ := affineClasses_bockstein M' hg' j (reducedCohomologyMap c q j γ)
  have h₂ := affineClasses_bockstein M hg j γ
  rw [hx] at h₁
  rw [hγ] at h₂
  refine ULift.up_injective (((adamsConormal_generated p N).twistTerm_bijective
    ((ModuleCat.uliftFunctor.{u + 1, u} _).obj (M'.classes (j + 1)))).1 ?_)
  refine h₁.symm.trans ((congrArg (c.twist.map (affineClasses M' hg' (j + 1)).hom) n).trans ?_)
  refine (ConcreteCategory.congr_hom ((c.twist.map_comp _ _).symm.trans ((congrArg c.twist.map
    (r (j + 1))).trans (c.twist.map_comp _ _))) (moduleBockstein c hc _ j γ)).trans ?_
  exact congrArg (c.twist.map ((ModuleCat.uliftFunctor.{u + 1, u} _).map (M.map M' ρ (j + 1)))) h₂

end Affine

section Marked

variable {N : Normalization G} {p : Nat.Primes} [Fact p.val.Prime] {R : CommAlgCat.{u} (A ⧸ G.I)}
  (M : Presentation N p R)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "K" => Functor.obj (affineCochains C) (M.D.algebras ⋙ cartierFibre J)
local notation "red" a:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (M.D.algebras.obj a)) J)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. In degree zero, the Bockstein of a marked function is
the class of `markedBockstein_exists`. Here `s` is the structure map of
`markedStructure_existsUnique`, and `β` is any map with the property stated in
`markedBockstein_exists`. -/
theorem classBockstein_marked (s : Y →ₗ[C] M.classes 0)
    (hs : ∀ y : Y, (K).homologyι 0 (s y) = (K).pOpcycles 0 ((M.D.point ⦋0⦌).mark y))
    (β : Y →ₗ[C] M.classes 1)
    (hβ : ∀ (y : Y) (w : M.D.algebras.obj ⦋0⦌), (red ⦋0⦌) w = (M.D.point ⦋0⦌).mark y →
      ∃! b : M.D.algebras.obj ⦋1⦌, diagonalDifferential M.D.algebras 0 w =
          algebraMap B (M.D.algebras.obj ⦋1⦌) (toCompletedBase G p (N.d p)) * b ∧
        (K).homologyι 1 (β y) = (K).pOpcycles 1 ((red ⦋1⦌) b)) :
    β = (classBockstein M 0).comp s := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((M.D.point ⦋0⦌).mark y)
  obtain ⟨b, ⟨hb, hι⟩, -⟩ := hβ y w hw
  refine (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance (hι.trans ?_)
  refine (fibreProjection_apply J M.D.algebras 1 b).symm.trans (Eq.symm ?_)
  refine fibreBockstein_apply J M.D.algebras (toCompletedBase G p (N.d p)) (completedBP_ideal p N)
    (markedGenerator_regular M.D) 0 (s y) w b ?_ (hb.trans (Algebra.smul_def _ _).symm)
  exact (hs y).trans ((congrArg ((K).pOpcycles 0) hw.symm).trans
    (fibreProjection_apply J M.D.algebras 0 w).symm)

end Marked

section Charts

variable (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The conormal triangle `K̄ ⊗ J/J² ⟶ K₂ ⟶ K̄ ⟶` of the
Hodge–Tate complex on the Adams pullback. -/
@[expose] def adamsTriangle : Triangle (DerivedCategory (Sheaf (JEt (adamsOver p N f))
    (ModuleCat.{u+1} ((completedBP p N).obj.carrier ⧸ (completedBP p N).obj.prism.ideal ^ 2)))) :=
  hodgeTateTriangle (adamsOver p N f) (completedBP_principal p N)

theorem adamsTriangle_distinguished : adamsTriangle p N f ∈ distTriang _ :=
  hodgeTateTriangle_distinguished (adamsOver p N f) (completedBP_principal p N)

/-- Restriction of scalars along `B/J² → B/J` commutes with the derived sections of the Hodge–Tate
complex of the Adams pullback, on every formal étale chart. -/
theorem adamsScalars_isIso [Smooth f] (V : FormalEt (adamsOver p N f)) :
    IsIso ((chartScalars (adamsOver p N f) (adamsConormal p N).τ V).app
      (adamsHodgeTateSheaf p N f)) :=
  thickenedScalars_isIso (adamsOver p N f) (completedBP_principal p N) (adamsOver_smooth p N f)
    two_ne_zero V

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The maps from cohomology of derived sections to the
cohomology sheaves of the Hodge–Tate complex commute with restriction of scalars along
`B/J² → B/J`. The first two maps are isomorphisms, the second one by `adamsScalars_isIso`. -/
theorem adamsCohomologySheaf_restrictScalars (j : ℕ) (V : FormalEt (adamsOver p N f)) :
    ((ModuleCat.restrictScalars.{u+1} (adamsConormal p N).τ).mapDerivedCategoryHomologyIso
          (j : ℤ)).inv.app ((chartSections (adamsOver p N f) _ V).obj (adamsHodgeTateSheaf p N f)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} _) (j : ℤ)).map
          ((chartScalars (adamsOver p N f) (adamsConormal p N).τ V).app
            (adamsHodgeTateSheaf p N f)) ≫
        (toCohomologySheaf (adamsOver p N f) _ ((sheafRestrict (JEt (adamsOver p N f))
          (adamsConormal p N).τ).mapDerivedCategory.obj (adamsHodgeTateSheaf p N f)) j).app
            (op V) ≫
          (cohomologyRestrict (adamsOver p N f) (adamsConormal p N).τ
            (adamsHodgeTateSheaf p N f) j).hom.hom.app (op V) =
      (ModuleCat.restrictScalars.{u+1} (adamsConormal p N).τ).map
        ((toCohomologySheaf (adamsOver p N f) _ (adamsHodgeTateSheaf p N f) j).app (op V)) :=
  toCohomologySheaf_restrictScalars (adamsOver p N f) (adamsConormal p N).τ
    (adamsHodgeTateSheaf p N f) j V

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein `Hʲ(K̄) ⟶ Hʲ⁺¹(K̄) ⊗ J/J²` on the
cohomology sheaves of the Hodge–Tate complex, as a map of sheaves of `B/J`-modules on the full
formal étale site of the Adams pullback. -/
@[expose] def adamsSheafBockstein (j : ℕ) :
    (DerivedCategory.homologyFunctor (Sheaf (JEt (adamsOver p N f)) (ModuleCat.{u+1}
        ((completedBP p N).obj.carrier ⧸ (completedBP p N).obj.prism.ideal))) (j : ℤ)).obj
        (adamsHodgeTateSheaf p N f) ⟶
      (sheafCompose (JEt (adamsOver p N f)) (tensorFunctor (adamsConormal p N).L)).obj
        ((DerivedCategory.homologyFunctor (Sheaf (JEt (adamsOver p N f)) (ModuleCat.{u+1}
          ((completedBP p N).obj.carrier ⧸ (completedBP p N).obj.prism.ideal)))
            ((j + 1 : ℕ) : ℤ)).obj (adamsHodgeTateSheaf p N f)) :=
  sheafBocksteinLinear (adamsOver p N f) (adamsConormal p N) (adamsConormal_principal p N) j

/-- After restriction to `B/J²` the Bockstein is the connecting map of the conormal triangle. -/
theorem adamsSheafBockstein_restrict (j : ℕ) :
    (sheafRestrict (JEt (adamsOver p N f)) (adamsConormal p N).τ).map
        (adamsSheafBockstein p N f j) =
      (cohomologyChange (adamsOver p N f) (ModuleCat.restrictScalars.{u+1} (adamsConormal p N).τ)
          (adamsHodgeTateSheaf p N f) j).inv ≫
        DerivedCategory.HomologySequence.δ (adamsTriangle p N f) (j : ℤ) ((j + 1 : ℕ) : ℤ)
          (by lia) ≫
        (cohomologyChange (adamsOver p N f) (adamsConormal p N).twist
          (adamsHodgeTateSheaf p N f) (j + 1)).hom := by rfl

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein on derived sections of the Hodge–Tate
complex, as a map of presheaves on all formal étale charts of the Adams pullback. -/
@[expose] def adamsSectionBockstein [Smooth f] (j : ℕ) :
    (diagCoef (ModuleCat.restrictScalars.{u+1} (adamsConormal p N).τ)
        (FormalEt (adamsOver p N f))ᵒᵖ).obj (chartCohomology p N f j) ⟶
      (diagCoef (adamsConormal p N).twist (FormalEt (adamsOver p N f))ᵒᵖ).obj
        (chartCohomology p N f (j + 1)) :=
  sectionBockstein (adamsOver p N f) (adamsConormal p N) (adamsConormal_principal p N)
    (adamsOver_smooth p N f) j

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The maps to the cohomology sheaves carry the Bockstein
on derived sections to the Bockstein on cohomology sheaves, on every formal étale chart. -/
theorem adamsSectionBockstein_sheaf [Smooth f] (j : ℕ) (V : FormalEt (adamsOver p N f))
    (x : (chartCohomology p N f j).obj (op V)) :
    (tensorFunctor (adamsConormal p N).L).map ((toCohomologySheaf (adamsOver p N f) _
        (adamsHodgeTateSheaf p N f) (j + 1)).app (op V))
          ((adamsSectionBockstein p N f j).app (op V) x) =
      (adamsSheafBockstein p N f j).hom.app (op V)
        ((toCohomologySheaf (adamsOver p N f) _ (adamsHodgeTateSheaf p N f) j).app (op V) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (sectionBockstein_toCohomologySheaf
    (adamsOver p N f) (adamsConormal p N) (adamsConormal_principal p N) (adamsOver_smooth p N f) j)
      (op V)) x

variable {U : X.AffineEtale} (M : Presentation N p (chartRing f U))

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. On the derived sections of the Hodge–Tate complex over
the induced chart `U_p^(1)`, the connecting map of the conormal triangle is the cochain Bockstein of
the Adams diagonal of a presentation of `U`, tensored with the class of `d_p`. There is no sign. -/
theorem chartClasses_bockstein [Smooth f] (j : ℕ)
    (x : (chartCohomology p N f j).obj (op ((adamsCharts p N f).obj U))) :
    (adamsConormal p N).twist.map (chartClasses p N f M (j + 1)).hom
        ((adamsSectionBockstein p N f j).app (op ((adamsCharts p N f).obj U)) x) =
      (adamsConormal p N).twistTerm (adamsGenerator p N) _
        (ULift.up (classBockstein M j ((chartClasses p N f M j).hom x).down)) := by
  let c := adamsConormal p N
  let hc := adamsConormal_principal p N
  let V := (adamsCharts p N f).obj U
  let E (n : ℕ) := (DerivedCategory.homologyFunctor (ModuleCat.{u+1}
    ((completedBP p N).obj.carrier ⧸ (completedBP p N).obj.prism.ideal)) (n : ℤ)).mapIso
      (adamsHodgeTateEval p N f V)
  have e (n : ℕ) (y) : (chartClasses p N f M n).hom ((E n).hom y) =
      (affineClasses M (chartRing_spec f U) n).hom y :=
    congrArg (affineClasses M (chartRing_spec f U) n).hom
      (ConcreteCategory.congr_hom (E n).hom_inv_id y)
  have e' : (E (j + 1)).hom ≫ (chartClasses p N f M (j + 1)).hom =
      (affineClasses M (chartRing_spec f U) (j + 1)).hom :=
    ModuleCat.hom_ext (LinearMap.ext (e (j + 1)))
  obtain ⟨γ, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (E j).isIso_hom).2 x
  have h := ConcreteCategory.congr_hom (sectionBockstein_app (adamsOver p N f) c hc
    (adamsOver_smooth p N f) V j) γ
  have h' := affineClasses_bockstein M (chartRing_spec f U) j γ
  rw [e j γ]
  refine (congrArg (c.twist.map (chartClasses p N f M (j + 1)).hom) h).trans (Eq.trans ?_ h')
  exact ConcreteCategory.congr_hom ((c.twist.map_comp _ _).symm.trans
    (congrArg c.twist.map e')) (moduleBockstein c hc _ j γ)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The cochain Bockstein commutes with restriction between
the charts induced from `X`, for presentations chosen independently on the two charts. -/
theorem chartBockstein_restrict {V : X.AffineEtale} (r : U ⟶ V)
    (M' : Presentation N p (chartRing f V)) (j : ℕ) (x : M'.classes j) :
    classBockstein M j (M'.map M (chartRingMap f r) j x) =
      M'.map M (chartRingMap f r) (j + 1) (classBockstein M' j x) :=
  classBockstein_restrict M' M (chartRing_spec f V) (chartRing_spec f U) (chartRingMap f r)
    (chartRingMap_over f r) (adamsCharts_covers p N f r) j x

end Charts

section Presheaf

variable {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (M : (U : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj U)) (j : ℕ)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The cochain Bockstein as a map of presheaves on the
affine étale charts of `X`, for any choice of presentations. -/
@[expose] def classPresheafBockstein :
    classPresheaf (chartRings f) M j ⟶ classPresheaf (chartRings f) M (j + 1) where
  app U := ModuleCat.ofHom (classBockstein (M U) j)
  naturality {U V} r := ModuleCat.hom_ext (LinearMap.ext fun x =>
    chartBockstein_restrict p N f (U := V.unop) (M V) (V := U.unop) r.unop (M U) j x)

theorem classPresheafBockstein_app (U : X.AffineEtaleᵒᵖ) (x : (M U).classes j) :
    (classPresheafBockstein f M j).app U x = classBockstein (M U) j x := by rfl

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. On the presheaves of induced charts, the identification
with classes carries the Bockstein on derived sections to the map of presheaves
`classPresheafBockstein`, tensored with the class of `d_p`. -/
theorem chartClassesIso_bockstein [Smooth f] (U : X.AffineEtaleᵒᵖ)
    (x : (chartCohomology p N f j).obj (op ((adamsCharts p N f).obj U.unop))) :
    (adamsConormal p N).twist.map ((chartClassesIso p N f M (j + 1)).hom.app U)
        ((adamsSectionBockstein p N f j).app (op ((adamsCharts p N f).obj U.unop)) x) =
      (adamsConormal p N).twistTerm (adamsGenerator p N) _
        (((ModuleCat.uliftFunctor.{u + 1, u} _).map ((classPresheafBockstein f M j).app U))
          ((chartClassesIso p N f M j).hom.app U x)) :=
  chartClasses_bockstein p N f (U := U.unop) (M U) j x

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein on derived sections commutes with the
restriction maps between the induced charts. -/
theorem adamsSectionBockstein_restrict [Smooth f] {U V : X.AffineEtale} (r : U ⟶ V)
    (x : (chartCohomology p N f j).obj (op ((adamsCharts p N f).obj V))) :
    (adamsSectionBockstein p N f j).app (op ((adamsCharts p N f).obj U))
        ((chartCohomology p N f j).map ((adamsCharts p N f).map r).op x) =
      (adamsConormal p N).twist.map
        ((chartCohomology p N f (j + 1)).map ((adamsCharts p N f).map r).op)
          ((adamsSectionBockstein p N f j).app (op ((adamsCharts p N f).obj V)) x) :=
  ConcreteCategory.congr_hom ((adamsSectionBockstein p N f j).naturality
    ((adamsCharts p N f).map r).op) x

end Presheaf

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
