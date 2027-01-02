module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Restrict
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_EtalePullback
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_DegreeOne
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology

/-!
# The comparison map over a finite étale space

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `D` be a strongly noetherian
affinoid, `S` a finite étale algebra over its ring and `V` the étale space of `S`. We construct
the comparison map from the étale cohomology of the spectrum of `S` to the cohomology of the slice
over `V` of the analytic étale site of `D`. Both are restrictions of the cohomology of the slice
over `S` of the joined site. The map is natural in `S`, it is compatible with the comparison map of
`D`, it is bijective in degree zero if `S` is a domain, and injective in degree one for finite
coefficients.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open Stacks.EtaleCohomology
open scoped TensorProduct
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Squares
variable {C D D' E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} D'] [Category.{0} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (K' : GrothendieckTopology D')
  (L : GrothendieckTopology E) (G : C ⥤ D) (H : D ⥤ E) (G' : C ⥤ D') (H' : D' ⥤ E)
  [G.IsContinuous J K] [G.IsCocontinuous J K] [H.IsContinuous K L] [H.IsCocontinuous K L]
  [G'.IsContinuous J K'] [G'.IsCocontinuous J K'] [H'.IsContinuous K' L]
  [H'.IsCocontinuous K' L]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction along the two sides of a square of
functors of sites which commutes up to a natural transformation. -/
public theorem restrictH_square (e : G ⋙ H ⟶ G' ⋙ H') (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf L Ab₁).obj A) n) :
    restrictH.{2} J K G n A (restrictH.{2} K L H n A x) =
      restrictH.{2} J K' G' n A (restrictH.{2} K' L H' n A x) := by
  have : (G ⋙ H).IsContinuous J L := Functor.isContinuous_comp _ _ _ K _
  have : (G ⋙ H).IsCocontinuous J L := isCocontinuous_comp _ _ _ K
  have : (G' ⋙ H').IsContinuous J L := Functor.isContinuous_comp _ _ _ K' _
  have : (G' ⋙ H').IsCocontinuous J L := isCocontinuous_comp _ _ _ K'
  rw [restrictH_comp J K L G H, restrictH_comp J K' L G' H']
  exact restrictH_natTrans J L e n A x

end Squares

section Transfer
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  (F : C ⥤ E) (G : D ⥤ E) [F.IsContinuous J L] [F.IsCocontinuous J L] [G.IsContinuous K L]
  [G.IsCocontinuous K L] (n : ℕ) (A : Ab₁)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If restriction from a joined site to one of its parts
is bijective, it gives a map from the cohomology of this part to that of the other part. -/
public def transfer (h : Function.Bijective (restrictH.{2} K L G n A)) :
    Sheaf.H.{2} ((constantSheaf K Ab₁).obj A) n →+
    Sheaf.H.{2} ((constantSheaf J Ab₁).obj A) n :=
  (restrictH.{2} J L F n A).comp (AddEquiv.ofBijective _ h).symm.toAddMonoidHom

/-- The transfer map on the restriction of a class of the joined site. -/
public theorem transfer_restrict (h : Function.Bijective (restrictH.{2} K L G n A))
    (x : Sheaf.H.{2} ((constantSheaf L Ab₁).obj A) n) :
    transfer J K L F G n A h (restrictH.{2} K L G n A x) = restrictH.{2} J L F n A x :=
  congrArg (restrictH.{2} J L F n A) ((AddEquiv.ofBijective _ h).symm_apply_apply x)

end Transfer

section Functors
variable (D : Test) (S : Type) [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]

local notation "𝓑" => Bridge (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
local notation "In₁" => Bridge.inFirst (functionSpace D)
  (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
local notation "In₂" => Bridge.inSecond (functionSpace D)
  (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The spectrum of an étale algebra as an object of the
joined site. -/
@[expose] public def algebraObject : 𝓑 := (In₂).obj (algebraEtale D S)

local instance : Etale (sp (algebraMap D.R S)) := algebra_etale D S

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An étale scheme over the spectrum of `S`, as an
object over the spectrum of `S` in the joined site. -/
@[expose] public def specSlice : (Spec (CommRingCat.of S)).Etale ⥤ Over (algebraObject D S) where
  obj U := Over.mk ((In₂).map (MorphismProperty.Over.homMk U.hom rfl trivial :
    (@compEtale _ _ (sp (algebraMap D.R S)) (algebra_etale D S)).obj U ⟶ algebraEtale D S))
  map f := Over.homMk ((In₂).map
      ((@compEtale _ _ (sp (algebraMap D.R S)) (algebra_etale D S)).map f))
    (((In₂).map_comp _ _).symm.trans (congrArg (In₂).map
      (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f))))
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

variable {S} in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism from the étale space of `S` to the
spectrum of `S` in the joined site. -/
@[expose] public def modelMap [IsTateRing D.R] [IsStronglyNoetherian D.R] (M : FiniteModel D S) :
    (In₁).obj M.etaleSpace ⟶ algebraObject D S := M.model.map

variable {S} in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An étale space over the étale space of `S`, as an
object over the spectrum of `S` in the joined site. -/
@[expose] public def adicSlice [IsTateRing D.R] [IsStronglyNoetherian D.R] (M : FiniteModel D S) :
    Over M.etaleSpace ⥤ Over (algebraObject D S) :=
  Over.post (In₁) ⋙ Over.map (modelMap D M)

section Continuity
variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

local notation "Ét" => Scheme.smallEtaleTopology (Spec (CommRingCat.of S))
local notation "Jt" => affinoidSite D

private theorem forget_reflects {X : Scheme.{0}} {P U V W : X.Etale} {q : P ⟶ U} {r : P ⟶ V}
    {f : U ⟶ W} {g : V ⟶ W} (w : q ≫ f = r ≫ g)
    (h : IsPullback q.left r.left f.left g.left) : IsPullback q r f g := by
  have h' : IsPullback ((Scheme.Etale.forget X).map q) ((Scheme.Etale.forget X).map r)
      ((Scheme.Etale.forget X).map f) ((Scheme.Etale.forget X).map g) :=
    IsPullback.of_map (Over.forget X) (((Scheme.Etale.forget X).map_comp _ _).symm.trans
      ((congrArg _ w).trans ((Scheme.Etale.forget X).map_comp _ _))) h
  exact IsPullback.of_map (Scheme.Etale.forget X) w h'

private theorem specSlice_pullback {P U V W : (Spec (CommRingCat.of S)).Etale} {q : P ⟶ U}
    {r : P ⟶ V} {f : U ⟶ W} {g : V ⟶ W} (h : IsPullback q r f g) :
    IsPullback ((specSlice D S).map q) ((specSlice D S).map r) ((specSlice D S).map f)
      ((specSlice D S).map g) := by
  have h₁ : IsPullback q.left r.left f.left g.left :=
    h.map (Scheme.Etale.forget _ ⋙ Over.forget _)
  have h₂ : IsPullback ((compEtale (sp (algebraMap D.R S))).map q)
      ((compEtale (sp (algebraMap D.R S))).map r) ((compEtale (sp (algebraMap D.R S))).map f)
      ((compEtale (sp (algebraMap D.R S))).map g) :=
    forget_reflects ((((compEtale _).map_comp _ _).symm.trans (congrArg _ h.w)).trans
      ((compEtale _).map_comp _ _)) h₁
  have h₃ := h₂.map (In₂)
  exact IsPullback.of_map (Over.forget (algebraObject D S))
    ((((specSlice D S).map_comp _ _).symm.trans (congrArg _ h.w)).trans
      ((specSlice D S).map_comp _ _)) h₃

private instance specSlice_pullbacks :
    PreservesLimitsOfShape WalkingCospan (specSlice D S) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro U V W f g _
  have h := IsPullback.of_hasPullback f g
  exact ⟨_, _, _, h, specSlice_pullback D S h⟩

/-- The spectrum of the algebra goes to the terminal object of the slice. -/
private def specSlice_terminal :
    IsTerminal ((specSlice D S).obj (etaleSiteTerminal (Spec (CommRingCat.of S)))) := by
  refine IsTerminal.ofIso Over.mkIdTerminal (Over.isoMk (Iso.refl _) ?_)
  refine (Category.id_comp _).trans ?_
  exact ((congrArg (In₂).map (MorphismProperty.Over.Hom.ext rfl)).trans ((In₂).map_id _)).symm

private instance specSlice_finite : PreservesFiniteLimits (specSlice D S) := by
  have : PreservesLimit (Functor.empty.{0} _) (specSlice D S) :=
    preservesLimit_of_preserves_limit_cone (etaleSiteTerminalIsTerminal _)
      ((isLimitMapConeEmptyConeEquiv _ _).symm (specSlice_terminal D S))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (specSlice D S)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

private theorem specSlice_cover (hp : IsPseudoUniformizer (p : D.R))
    {U : (Spec (CommRingCat.of S)).Etale} (R : Sieve U)
    (hR : R ∈ Ét U) : R.functorPushforward (specSlice D S) ∈
      (Jt hp).over (algebraObject D S) ((specSlice D S).obj U) := by
  let F := compEtale (sp (algebraMap D.R S)) ⋙ In₂
  have : F.IsContinuous Ét (Jt hp) := Functor.isContinuous_comp _ _ _
    (Spec (CommRingCat.of D.R)).smallEtaleTopology _
  have h := (CoverPreserving.of_isContinuous F Ét (Jt hp)).cover_preserve hR
  refine (GrothendieckTopology.mem_over_iff _ _).mpr ((Jt hp).superset_covering ?_ h)
  rintro z _ ⟨V, g, k, hg, rfl⟩
  refine ⟨(specSlice D S).obj V, (specSlice D S).map g, k, ⟨V, g, 𝟙 _, hg, ?_⟩, rfl⟩
  exact (Category.id_comp _).symm

/-- The functor from étale schemes to the slice of the joined site is continuous. -/
public theorem specSlice_continuous (hp : IsPseudoUniformizer (p : D.R)) :
    (specSlice D S).IsContinuous Ét ((Jt hp).over (algebraObject D S)) :=
  have := flat_of_preservesFiniteLimits (specSlice D S)
  Functor.isContinuous_iff_coverPreserving.mpr ⟨fun hR ↦ specSlice_cover D S hp _ hR⟩

/-- The functor from étale schemes to the slice of the joined site is cocontinuous. -/
public theorem specSlice_cocontinuous (hp : IsPseudoUniformizer (p : D.R)) :
    (specSlice D S).IsCocontinuous Ét ((Jt hp).over (algebraObject D S)) := by
  refine ⟨fun {U} R hR ↦ ?_⟩
  let F := compEtale (sp (algebraMap D.R S)) ⋙ In₂
  have : F.IsCocontinuous Ét (Jt hp) := isCocontinuous_comp _ _ _
    (Spec (CommRingCat.of D.R)).smallEtaleTopology
  have h := F.cover_lift Ét (Jt hp) ((GrothendieckTopology.mem_over_iff _ _).mp hR)
  refine (Ét).superset_covering (fun V g hg ↦ ?_) h
  have h' := (Sieve.overEquiv_iff _ _).mp hg
  let k : (specSlice D S).obj V ⟶ Over.mk (F.map g ≫ ((specSlice D S).obj U).hom) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w ((specSlice D S).map g)))
  have e : k ≫ Over.homMk (V := (specSlice D S).obj U) (F.map g) rfl = (specSlice D S).map g :=
    Over.OverMorphism.ext (Category.id_comp _)
  exact (congrArg (fun a ↦ R a) e).mp (R.downward_closed h' k)

end Continuity

section Adic
variable {S} [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
  (M : FiniteModel D S)

local notation "Jt" => affinoidSite D
local notation "An" => AnalyticEtale.topology D.space

private theorem first_down {V : AnalyticEtale D.space} (U : Over V) :
    ∀ (z : 𝓑) (a : z ⟶ (In₁).obj V) (f : z ⟶ (In₁).obj U.left) (_ : f ≫ (In₁).map U.hom = a),
      Nonempty (Σ W : Over V, (Over.post (In₁)).obj W ≅ Over.mk a)
  | .first W, a, _, _ => ⟨⟨Over.mk (show W ⟶ V from a), Over.isoMk (Iso.refl _)⟩⟩
  | .second _, a, _, _ => a.elim

private instance post_continuous (hp : IsPseudoUniformizer (p : D.R)) (V : AnalyticEtale D.space) :
    (Over.post (X := V) (In₁)).IsContinuous ((An).over V) ((Jt hp).over ((In₁).obj V)) := by
  refine Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed (K := (Jt hp).over ((In₁).obj V))
      (Over.post (X := V) (In₁)) fun {U z} f ↦
        (first_down D U z.left z.hom f.left (Over.w f)).some) ?_
  exact CoverPreserving.overPost V (CoverPreserving.of_isContinuous (In₁) An (Jt hp))

/-- The functor from étale spaces to the slice of the joined site is continuous. -/
public theorem adicSlice_continuous (hp : IsPseudoUniformizer (p : D.R)) :
    (adicSlice D M).IsContinuous ((An).over M.etaleSpace) ((Jt hp).over (algebraObject D S)) :=
  Functor.isContinuous_comp _ _ _ ((Jt hp).over ((In₁).obj M.etaleSpace)) _

/-- The functor from étale spaces to the slice of the joined site is cocontinuous. -/
public theorem adicSlice_cocontinuous (hp : IsPseudoUniformizer (p : D.R)) :
    (adicSlice D M).IsCocontinuous ((An).over M.etaleSpace) ((Jt hp).over (algebraObject D S)) :=
  isCocontinuous_comp _ _ _ ((Jt hp).over ((In₁).obj M.etaleSpace))

end Adic

section Triple
variable {X Y Y' : Scheme.{0}} (f : Y ⟶ X) (f' : Y' ⟶ X) (g : Y' ⟶ Y) [Etale f]
  [Etale f'] [Etale g]

/-- An étale scheme over `Y'` viewed over `X` in two ways. -/
private def tripleBase (h : g ≫ f = f') (U : Y'.Etale) :
    (compEtale f).obj ((compEtale g).obj U) ⟶ (compEtale f').obj U :=
  have e : 𝟙 U.left ≫ (U.hom ≫ f') = (U.hom ≫ g) ≫ f := by
    rw [Category.id_comp, Category.assoc, h]
  MorphismProperty.Over.homMk (𝟙 U.left) e trivial

/-- A morphism of étale schemes. -/
private def baseMap (h : g ≫ f = f') : Scheme.Etale.mk f' ⟶ Scheme.Etale.mk f :=
  MorphismProperty.Over.homMk g h trivial

/-- The structure morphism of an étale scheme over `Y`, viewed over `X`. -/
private def structureMap (U : Y.Etale) :
    (compEtale f).obj U ⟶ Scheme.Etale.mk f :=
  MorphismProperty.Over.homMk U.hom rfl trivial

private theorem tripleBase_structure (h : g ≫ f = f') (U : Y'.Etale) :
    tripleBase f f' g h U ≫ structureMap f' U ≫
        baseMap f f' g h =
      structureMap f ((compEtale g).obj U) :=
  MorphismProperty.Over.Hom.ext (Category.id_comp (U.hom ≫ g))

/-- A morphism over `Y` from `Y'` to an étale scheme over `Y`, viewed over `X`. -/
private def pointBase (h : g ≫ f = f') (V : Y.Etale) (j : Y' ⟶ V.left) (hj : j ≫ V.hom = g) :
    Scheme.Etale.mk f' ⟶ (compEtale f).obj V :=
  have e : j ≫ V.hom ≫ f = f' := by rw [← Category.assoc, hj, h]
  MorphismProperty.Over.homMk j e trivial

private theorem pointBase_structure (h : g ≫ f = f') (V : Y.Etale)
    (j : Y' ⟶ V.left) (hj : j ≫ V.hom = g) :
    pointBase f f' g h V j hj ≫ structureMap f V = baseMap f f' g h :=
  MorphismProperty.Over.Hom.ext hj

private theorem tripleBase_natural (h : g ≫ f = f') {U V : Y'.Etale} (a : U ⟶ V) :
    (compEtale f).map ((compEtale g).map a) ≫ tripleBase f f' g h V =
      tripleBase f f' g h U ≫ (compEtale f').map a :=
  MorphismProperty.Over.Hom.ext ((Category.comp_id a.left).trans (Category.id_comp a.left).symm)

end Triple

section Comparison
variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
attribute [local instance] specSlice_continuous specSlice_cocontinuous adicSlice_continuous
  adicSlice_cocontinuous

local notation "Ét" => Scheme.smallEtaleTopology (Spec (CommRingCat.of S))
local notation "Jt" => affinoidSite D
local notation "An" => AnalyticEtale.topology D.space

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the slice of the joined site over
the spectrum of `S` is the étale cohomology of this spectrum. -/
public theorem specSlice_bijective (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁) :
    Function.Bijective
      (restrictH.{2} Ét ((Jt hp).over (algebraObject D S)) (specSlice D S) n A) := by
  have hi : (siteRestrict Ét ((Jt hp).over (algebraObject D S))
      (specSlice D S)).PreservesInjectiveObjects :=
    @Stacks.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous.{1}
      _ _ _ _ Ét ((Jt hp).over (algebraObject D S)) (specSlice D S) inferInstance
      (inferInstanceAs (HasSheafify Ét AddCommGrpCat.{1}))
      (inferInstanceAs (HasSheafify ((Jt hp).over (algebraObject D S)) AddCommGrpCat.{1}))
      inferInstance inferInstance inferInstance inferInstance
      (fun P => inferInstanceAs ((specSlice D S).op.HasPointwiseLeftKanExtension P))
  exact restrictH_bijective.{2} Ét ((Jt hp).over (algebraObject D S)) (specSlice D S)
    (etaleSiteTerminalIsTerminal _) (specSlice_terminal D S) hi n A

variable {S} (M : FiniteModel D S)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map from the étale
cohomology of the spectrum of `S` to the cohomology of the étale space of `S`. A class extends
uniquely to the slice of the joined site and is then restricted to étale spaces. -/
public def levelMap (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf Ét Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf ((An).over M.etaleSpace) Ab₁).obj A) n :=
  transfer ((An).over M.etaleSpace) Ét ((Jt hp).over (algebraObject D S)) (adicSlice D M)
    (specSlice D S) n A (specSlice_bijective D S hp n A)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map takes the restriction of a class
of the joined site to étale schemes to its restriction to étale spaces. -/
public theorem levelMap_restrict (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf ((Jt hp).over (algebraObject D S)) Ab₁).obj A) n) :
    levelMap D M hp n A
        (restrictH.{2} Ét ((Jt hp).over (algebraObject D S)) (specSlice D S) n A x) =
      restrictH.{2} ((An).over M.etaleSpace) ((Jt hp).over (algebraObject D S)) (adicSlice D M) n A
        x :=
  transfer_restrict ((An).over M.etaleSpace) Ét ((Jt hp).over (algebraObject D S)) (adicSlice D M)
    (specSlice D S) n A (specSlice_bijective D S hp n A) x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map fixes the classes of the
coefficient group. -/
public theorem levelMap_constantClass (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) (a : A) :
    levelMap D M hp 0 A (constantClass.{2} Ét A a) =
      constantClass.{2} ((An).over M.etaleSpace) A a := by
  rw [← restrictH_constantClass.{2} Ét ((Jt hp).over (algebraObject D S)) (specSlice D S) A a,
    levelMap_restrict, restrictH_constantClass]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map of the étale
space of `S` is compatible with the comparison map of `D`. -/
public theorem levelMap_base (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf
      (Spec (CommRingCat.of D.R)).smallEtaleTopology Ab₁).obj A) n) :
    levelMap D M hp n A (IntegralEtale.finiteEtaleMap (sp (algebraMap D.R S)) n |>.app A x) =
      restrictH.{2} ((An).over M.etaleSpace) An (Over.forget M.etaleSpace) n A
        (affinoidMap D hp n A x) := by
  obtain ⟨y, rfl⟩ := (affinoid_second_bijective D hp n A).2 x
  have h₁ := restrictH_square Ét (Spec (CommRingCat.of D.R)).smallEtaleTopology
    ((Jt hp).over (algebraObject D S)) (Jt hp) (compEtale (sp (algebraMap D.R S))) (In₂)
    (specSlice D S) (Over.forget (algebraObject D S)) { app _ := 𝟙 _ } n A y
  have h₂ := restrictH_square ((An).over M.etaleSpace) ((Jt hp).over (algebraObject D S)) An (Jt hp)
    (adicSlice D M) (Over.forget (algebraObject D S)) (Over.forget M.etaleSpace) (In₁)
    { app _ := 𝟙 _ } n A y
  rw [← restrictH_compEtale, h₁, levelMap_restrict, h₂, affinoidMap_restrict]

variable {S' : Type} [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S'] (M' : FiniteModel D S')
  (φ : S →ₐ[D.R] S') (r : M'.etaleSpace ⟶ M.etaleSpace)

private theorem sp_change : sp φ.toRingHom ≫ sp (algebraMap D.R S) = sp (algebraMap D.R S') :=
  (sp_comp _ _).symm.trans (congrArg sp φ.comp_algebraMap)

/-- An étale scheme over `S'` viewed over the ring of `D` in two ways. -/
private def changeBase [Etale (sp φ.toRingHom)] (U : (Spec (CommRingCat.of S')).Etale) :
    (compEtale (sp (algebraMap D.R S))).obj ((compEtale (sp φ.toRingHom)).obj U) ⟶
      (compEtale (sp (algebraMap D.R S'))).obj U :=
  tripleBase _ _ _ (sp_change D φ) U

private theorem changeBase_structure [Etale (sp φ.toRingHom)]
    (U : (Spec (CommRingCat.of S')).Etale) :
    changeBase D φ U ≫ structureMap (sp (algebraMap D.R S')) U ≫ algebraEtaleMap D φ =
      structureMap (sp (algebraMap D.R S)) ((compEtale (sp φ.toRingHom)).obj U) :=
  tripleBase_structure _ _ _ (sp_change D φ) U

private theorem changeBase_natural [Etale (sp φ.toRingHom)]
    {U V : (Spec (CommRingCat.of S')).Etale} (f : U ⟶ V) :
    (compEtale (sp (algebraMap D.R S))).map ((compEtale (sp φ.toRingHom)).map f) ≫
        changeBase D φ V = changeBase D φ U ≫ (compEtale (sp (algebraMap D.R S'))).map f :=
  tripleBase_natural _ _ _ (sp_change D φ) f

/-- The two ways to view an étale scheme over `S'` over the spectrum of `S` agree. -/
private def changeSlice [Etale (sp φ.toRingHom)] :
    compEtale (sp φ.toRingHom) ⋙ specSlice D S ⟶
      specSlice D S' ⋙ Over.map ((In₂).map (algebraEtaleMap D φ)) where
  app U := Over.homMk ((In₂).map (changeBase D φ U)) (by
    refine (congrArg (_ ≫ ·)
      ((In₂).map_comp (structureMap (sp (algebraMap D.R S')) U) _).symm).trans ?_
    exact ((In₂).map_comp _ _).symm.trans (congrArg (In₂).map (changeBase_structure D φ U)))
  naturality U V f := Over.OverMorphism.ext (((In₂).map_comp _ _).symm.trans
    ((congrArg (In₂).map (changeBase_natural D φ f)).trans ((In₂).map_comp _ _)))

private theorem modelMap_square (hr : (functionSpace D).map r ≫ M.functions =
      M'.functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ)) :
    modelMap D M' ≫ (In₂).map (algebraEtaleMap D φ) =
    (In₁).map r ≫ modelMap D M := hr.symm

/-- The two ways to view an étale space over that of `S'` over the spectrum of `S` agree. -/
private def changeModel (hr : (functionSpace D).map r ≫ M.functions =
      M'.functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ)) :
    adicSlice D M' ⋙ Over.map ((In₂).map (algebraEtaleMap D φ)) ⟶
    Over.map r ⋙ adicSlice D M where
  app U := Over.homMk (𝟙 _) (by
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (congrArg (· ≫ _) ((In₁).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (modelMap_square D M M' φ r hr).symm)
  naturality U V f := Over.OverMorphism.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map is natural for
maps of finite étale algebras. -/
public theorem levelMap_naturality (hp : IsPseudoUniformizer (p : D.R))
    (hφ : Etale (sp φ.toRingHom))
    (hr : (functionSpace D).map r ≫ M.functions =
      M'.functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf Ét Ab₁).obj A) n) :
    levelMap D M' hp n A (IntegralEtale.finiteEtaleMap (sp φ.toRingHom) n |>.app A x) =
      restrictOver.{2} An r n A (levelMap D M hp n A x) := by
  obtain ⟨y, rfl⟩ := (specSlice_bijective D S hp n A).2 x
  let Φ : algebraObject D S' ⟶ algebraObject D S := (In₂).map (algebraEtaleMap D φ)
  have h₁ := restrictH_square (Spec (CommRingCat.of S')).smallEtaleTopology Ét
    ((Jt hp).over (algebraObject D S')) ((Jt hp).over (algebraObject D S))
    (compEtale (sp φ.toRingHom)) (specSlice D S) (specSlice D S') (Over.map Φ)
    (changeSlice D φ) n A y
  have h₂ := restrictH_square ((An).over M'.etaleSpace) ((Jt hp).over (algebraObject D S'))
    ((An).over M.etaleSpace) ((Jt hp).over (algebraObject D S))
    (adicSlice D M') (Over.map Φ) (Over.map r) (adicSlice D M)
    (changeModel D M M' φ r hr) n A y
  rw [← restrictH_compEtale, h₁, levelMap_restrict, h₂, levelMap_restrict]
  rfl

end Comparison

section Degrees
variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
variable {S} (M : FiniteModel D S)
attribute [local instance] specSlice_continuous specSlice_cocontinuous adicSlice_continuous
  adicSlice_cocontinuous

local notation "Ét" => Scheme.smallEtaleTopology (Spec (CommRingCat.of S))
local notation "Jt" => affinoidSite D
local notation "An" => AnalyticEtale.topology D.space

/-- The points of a slice. -/
private theorem slice_pointSpace {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {P : C ⥤ Type} {t : C} [TopologicalSpace (P.obj t)] (h : ObjectPoints J P t) :
    letI : TopologicalSpace ((Over.forget t ⋙ P).obj (Over.mk (𝟙 t))) :=
      inferInstanceAs (TopologicalSpace (P.obj t))
    PointSpace (J.over t) (Over.forget t ⋙ P) (Over.mk (𝟙 t)) := by
  let : TopologicalSpace ((Over.forget t ⋙ P).obj (Over.mk (𝟙 t))) :=
    inferInstanceAs (TopologicalSpace (P.obj t))
  refine ⟨fun {U} R hR x ↦ ?_, fun R hR ↦ ?_, fun {U} f ↦ h.isOpen f.left, fun {U V} f g x y e ↦ ?_⟩
  · obtain ⟨V, f, hf, hx⟩ := h.covers _ ((GrothendieckTopology.mem_over_iff _ _).mp hR) x
    exact ⟨_, _, (Sieve.overEquiv_iff _ _).mp hf, hx⟩
  · refine (GrothendieckTopology.mem_over_iff _ _).mpr (h.covering _ fun x ↦ ?_)
    obtain ⟨V, f, hf, hx⟩ := hR x
    refine ⟨V.left, f.left, (Sieve.overEquiv_iff _ _).mpr ?_, hx⟩
    let b : Over.mk (f.left ≫ (Over.mk (𝟙 t)).hom) ⟶ V :=
      Over.homMk (𝟙 V.left) ((Category.id_comp _).trans (Over.w f).symm)
    have e : b ≫ f = (Over.homMk f.left rfl :
        Over.mk (f.left ≫ (Over.mk (𝟙 t)).hom) ⟶ Over.mk (𝟙 t)) :=
      Over.OverMorphism.ext (Category.id_comp f.left)
    exact (congrArg (fun a ↦ R a) e).mp (R.downward_closed hf b)
  · obtain ⟨W, a, b, hab, hW⟩ := h.common f.left g.left x y e
    have hf : f.left = U.hom := (Category.comp_id _).symm.trans (Over.w f)
    have hg : g.left = V.hom := (Category.comp_id _).symm.trans (Over.w g)
    refine ⟨Over.mk (a ≫ U.hom), Over.homMk a rfl, Over.homMk b ?_, Over.OverMorphism.ext hab, hW⟩
    exact ((congrArg (b ≫ ·) hg).symm.trans (hab.symm.trans (congrArg (a ≫ ·) hf)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3 in degree zero. If the finite étale
algebra is a domain, the comparison map of its étale space is bijective in degree zero. -/
public theorem levelMap_zero_bijective (hp : IsPseudoUniformizer (p : D.R)) [IsDomain S] (A : Ab₁) :
    Function.Bijective (levelMap D M hp 0 A) := by
  have h₁ : Function.Bijective (constantClass.{2} Ét A) := by
    have hP := etale_objectPoints (Spec (CommRingCat.of S)) (etaleSiteTerminal _)
    refine constantClass_bijective.{2} (etaleSiteTerminalIsTerminal _)
      ⟨hP.covers, fun R h ↦ hP.covering R h, hP.isOpen, hP.common⟩ ?_ A
    exact inferInstanceAs (ConnectedSpace (PrimeSpectrum S))
  have h₂ : Function.Bijective (constantClass.{2} ((An).over M.etaleSpace) A) := by
    let : TopologicalSpace ((Over.forget M.etaleSpace ⋙ AnalyticEtale.points D.space).obj
        (Over.mk (𝟙 M.etaleSpace))) :=
      inferInstanceAs (TopologicalSpace ((AnalyticEtale.points D.space).obj M.etaleSpace))
    refine constantClass_bijective.{2} Over.mkIdTerminal
      (slice_pointSpace (adic_objectPoints (test_noetherian D) M.etaleSpace)) ?_ A
    have := M.tate
    have := M.noetherian
    have : IsDomain M.W.R := M.iso.symm.toMulEquiv.isDomain S
    exact test_connected M.W fun e he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he
  have h : levelMap D M hp 0 A ∘ constantClass.{2} Ét A =
      constantClass.{2} ((An).over M.etaleSpace) A :=
    funext fun x ↦ levelMap_constantClass D M hp A x
  exact (Function.Bijective.of_comp_iff _ h₁).mp (h ▸ h₂)

end Degrees

section DegreeOne
variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
variable {S} (M : FiniteModel D S)
attribute [local instance] specSlice_continuous specSlice_cocontinuous adicSlice_continuous
  adicSlice_cocontinuous

local notation "Ét" => Scheme.smallEtaleTopology (Spec (CommRingCat.of S))
local notation "Jt" => affinoidSite D
local notation "An" => AnalyticEtale.topology D.space

/-- Restriction of sections of a constant sheaf along a morphism may be tested after a functor. -/
private theorem res_transfer {C E : Type 1} [Category.{0} C] [Category.{0} E]
    (J : GrothendieckTopology C) (K : GrothendieckTopology E) (G : C ⥤ E) [G.IsContinuous J K]
    [G.IsCocontinuous J K] (A : Ab₁) {z w : C} (m : z ⟶ w)
    (h : Function.Bijective (res ((constantSheaf K Ab₁).obj A) (G.map m))) :
    Function.Bijective (res ((constantSheaf J Ab₁).obj A) m) := by
  let e := (constantRestrict J K G).hom.app A
  have he (c : C) : Function.Bijective (e.hom.app (op c)) := by
    have : IsIso ((sheafToPresheaf J Ab₁).map e) := inferInstance
    have : IsIso (e.hom.app (op c)) := inferInstanceAs
      (IsIso (((sheafToPresheaf J Ab₁).map e).app (op c)))
    exact ConcreteCategory.bijective_of_isIso (e.hom.app (op c))
  have hc : e.hom.app (op z) ∘ res ((constantSheaf J Ab₁).obj A) m =
      res ((constantSheaf K Ab₁).obj A) (G.map m) ∘ e.hom.app (op w) :=
    funext fun x ↦ (res_app e m x).symm
  exact (Function.Bijective.of_comp_iff' (he z) _).mp (hc ▸ h.comp (he w))

section Slices
variable {S' : Type} [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S'] (M' : FiniteModel D S')
  (φ : S →ₐ[D.R] S') (r : M'.etaleSpace ⟶ M.etaleSpace)

/-- The spectrum of an algebra over `S`, over the spectrum of `S` in the joined site. -/
private def overObject : Over (algebraObject D S) := Over.mk ((In₂).map (algebraEtaleMap D φ))

/-- The étale space of an algebra over `S` is a model of its spectrum over the spectrum of `S`. -/
private def sliceModel (hr : (functionSpace D).map r ≫ M.functions =
      M'.functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ)) :
    Model (adicSlice D M) ((An).over M.etaleSpace) (overObject D φ) where
  obj := Over.mk r
  map := Over.homMk (modelMap D M') (modelMap_square D M M' φ r hr)
  lift {z} f := by
    obtain ⟨T, hT, hl⟩ := M'.model.lift (z := z.left) f.left
    refine ⟨(Sieve.overEquiv z).symm T, (GrothendieckTopology.mem_over_iff _ _).mpr
      (((Sieve.overEquiv z).apply_symm_apply T).symm ▸ hT), fun w g hg ↦ ?_⟩
    obtain ⟨h, hh⟩ := hl g.left ((Sieve.overEquiv_symm_iff _ _).mp hg)
    have e : h ≫ r = w.hom := by
      apply M.model.ext
      have e₁ : (In₁).map (h ≫ r) ≫ modelMap D M =
          ((In₁).map h ≫ modelMap D M') ≫ (In₂).map (algebraEtaleMap D φ) :=
        (congrArg (· ≫ _) ((In₁).map_comp _ _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (modelMap_square D M M' φ r hr).symm).trans
            (Category.assoc _ _ _).symm))
      have e₂ : f.left ≫ (In₂).map (algebraEtaleMap D φ) = (In₁).map z.hom ≫ modelMap D M :=
        Over.w f
      refine e₁.trans ((congrArg (· ≫ _) hh).trans ((Category.assoc _ _ _).trans ?_))
      refine (congrArg (_ ≫ ·) e₂).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (· ≫ _) (((In₁).map_comp _ _).symm.trans (congrArg (In₁).map (Over.w g)))
    exact ⟨Over.homMk h e, Over.OverMorphism.ext hh⟩
  ext {z g g'} h := Over.OverMorphism.ext (M'.model.ext (congrArg (fun k ↦ k.left) h))

private theorem sliceModel_bijective (hp : IsPseudoUniformizer (p : D.R))
    (hr : (functionSpace D).map r ≫ M.functions =
      M'.functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ)) (A : Ab₁) [Finite A] :
    Function.Bijective ((sliceModel D M M' φ r hr).sections ((Jt hp).over (algebraObject D S)) A) :=
  res_transfer ((Jt hp).over (algebraObject D S)) (Jt hp) (Over.forget _) A
    (sliceModel D M M' φ r hr).map (M'.sections_bijective A hp)

/-- An étale scheme over the algebra maps to the spectrum of the algebra. -/
private def toObject [Etale (sp φ.toRingHom)] (U : (Spec (CommRingCat.of S')).Etale) :
    (specSlice D S).obj ((compEtale (sp φ.toRingHom)).obj U) ⟶ overObject D φ :=
  Over.homMk ((In₂).map (changeBase D φ U ≫ structureMap (sp (algebraMap D.R S')) U))
    (((In₂).map_comp _ _).symm.trans (congrArg (In₂).map
      ((Category.assoc _ _ _).trans (changeBase_structure D φ U))))

private theorem object_covers (hp : IsPseudoUniformizer (p : D.R)) [Etale (sp φ.toRingHom)]
    (h : Function.Surjective (sp φ.toRingHom)) :
    CoversTerminal ((Jt hp).over (algebraObject D S))
      ((specSlice D S).obj (etaleSiteTerminal (Spec (CommRingCat.of S)))) (overObject D φ) := by
  let U := etaleSiteTerminal (Spec (CommRingCat.of S))
  let V := (compEtale (sp φ.toRingHom)).obj (etaleSiteTerminal (Spec (CommRingCat.of S')))
  let T : Sieve U := { arrows := fun z _ ↦ Nonempty (z ⟶ V)
                       downward_closed := fun ⟨k⟩ g ↦ ⟨g ≫ k⟩ }
  have hT : T ∈ Ét U := by
    refine (etale_objectPoints (Spec (CommRingCat.of S)) U).covering _ fun x ↦ ?_
    obtain ⟨y, hy⟩ := h x
    let f := (etaleSiteTerminalIsTerminal (Spec (CommRingCat.of S))).from V
    have hf : f.left = 𝟙 _ ≫ sp φ.toRingHom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
    exact ⟨V, f, ⟨𝟙 _⟩, y, (congrArg
      (fun k : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S) ↦ k y)
        (hf.trans (Category.id_comp _))).trans hy⟩
  refine ⟨T.functorPushforward (specSlice D S), specSlice_cover D S hp T hT, ?_⟩
  rintro z _ ⟨W, g, k, ⟨a⟩, _⟩
  exact ⟨k ≫ (specSlice D S).map a ≫ toObject D φ _⟩

end Slices

section Product
variable (S' : Type) [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S'] [Algebra S S']
  [IsScalarTower D.R S S'] [Algebra.Etale S S']

local instance product_etale : Algebra.Etale D.R (S' ⊗[S] S') :=
  have : Algebra.Etale S' (S' ⊗[S] S') := inferInstance
  Algebra.Etale.comp D.R S' (S' ⊗[S] S')

private def firstPart : S' →ₐ[D.R] S' ⊗[S] S' :=
  (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').restrictScalars D.R

private def secondPart : S' →ₐ[D.R] S' ⊗[S] S' :=
  (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').restrictScalars D.R

private theorem product_pullback : IsPullback (sp (firstPart D (S := S) S').toRingHom)
    (sp (secondPart D (S := S) S').toRingHom) (sp (algebraMap S S')) (sp (algebraMap S S')) :=
  AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct S S' S')

private theorem parts_eq : (firstPart D (S := S) S').comp (IsScalarTower.toAlgHom D.R S S') =
    (secondPart D (S := S) S').comp (IsScalarTower.toAlgHom D.R S S') :=
  AlgHom.ext fun s ↦ ((Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').commutes s).trans
    ((Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').commutes s).symm

local notation "Fo" => Scheme.Etale.forget (Spec (CommRingCat.of D.R))
local notation "φ₀" => IsScalarTower.toAlgHom D.R S S'

private theorem over_lift {X : Over (Spec (CommRingCat.of D.R))}
    (a b : X ⟶ (Fo).obj (algebraEtale D S'))
    (e : a ≫ (Fo).map (algebraEtaleMap D φ₀) = b ≫ (Fo).map (algebraEtaleMap D φ₀)) :
    ∃ h : X ⟶ (Fo).obj (algebraEtale D (S' ⊗[S] S')),
      h ≫ (Fo).map (algebraEtaleMap D (firstPart D (S := S) S')) = a ∧
        h ≫ (Fo).map (algebraEtaleMap D (secondPart D (S := S) S')) = b := by
  have hP := product_pullback D (S := S) S'
  have ha : a.left ≫ sp (algebraMap D.R S') = X.hom := Over.w a
  have e' : a.left ≫ sp (algebraMap S S') = b.left ≫ sp (algebraMap S S') :=
    congrArg (fun k ↦ k.left) e
  let l := hP.lift a.left b.left e'
  have h₁ : l ≫ _ = a.left := hP.lift_fst _ _ _
  have h₂ : l ≫ _ = b.left := hP.lift_snd _ _ _
  have hl : l ≫ sp (algebraMap D.R (S' ⊗[S] S')) = X.hom := by
    rw [← (firstPart D (S := S) S').comp_algebraMap, sp_comp, ← Category.assoc]
    exact (congrArg (· ≫ sp (algebraMap D.R S')) h₁).trans ha
  exact ⟨Over.homMk l hl, Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩

private theorem joined_lift : ∀ {z : 𝓑} (a b : z ⟶ (In₂).obj (algebraEtale D S'))
    (_ : a ≫ (In₂).map (algebraEtaleMap D φ₀) = b ≫ (In₂).map (algebraEtaleMap D φ₀)),
    ∃ h : z ⟶ (In₂).obj (algebraEtale D (S' ⊗[S] S')),
      h ≫ (In₂).map (algebraEtaleMap D (firstPart D (S := S) S')) = a ∧
        h ≫ (In₂).map (algebraEtaleMap D (secondPart D (S := S) S')) = b
  | .first _, a, b, e => over_lift D S' a b e
  | .second Z, a, b, e => by
    obtain ⟨h, h₁, h₂⟩ := over_lift D (S := S) S' ((Fo).map a) ((Fo).map b)
      (((Fo).map_comp _ _).symm.trans ((congrArg (Fo).map e).trans ((Fo).map_comp _ _)))
    obtain ⟨k, rfl⟩ := (Fo).map_surjective h
    exact ⟨k, (Fo).map_injective (((Fo).map_comp _ _).trans h₁),
      (Fo).map_injective (((Fo).map_comp _ _).trans h₂)⟩

private theorem etaleMap_comp {S₁ S₂ S₃ : Type} [CommRing S₁] [CommRing S₂] [CommRing S₃]
    [Algebra D.R S₁] [Algebra D.R S₂] [Algebra D.R S₃] [Algebra.Etale D.R S₁]
    [Algebra.Etale D.R S₂] [Algebra.Etale D.R S₃] (a : S₁ →ₐ[D.R] S₂) (b : S₂ →ₐ[D.R] S₃) :
    algebraEtaleMap D b ≫ algebraEtaleMap D a = algebraEtaleMap D (b.comp a) :=
  MorphismProperty.Over.Hom.ext (sp_comp b.toRingHom a.toRingHom).symm

/-- The projections of the product over the spectrum of `S`. -/
private def firstMap : overObject D ((firstPart D (S := S) S').comp φ₀) ⟶ overObject D φ₀ :=
  Over.homMk ((In₂).map (algebraEtaleMap D (firstPart D (S := S) S')))
    (((In₂).map_comp _ _).symm.trans (congrArg (In₂).map (etaleMap_comp D _ _)))

private def secondMap : overObject D ((firstPart D (S := S) S').comp φ₀) ⟶ overObject D φ₀ :=
  Over.homMk ((In₂).map (algebraEtaleMap D (secondPart D (S := S) S')))
    (((In₂).map_comp _ _).symm.trans (congrArg (In₂).map ((etaleMap_comp D _ _).trans
      (congrArg (algebraEtaleMap D) (parts_eq D S').symm))))

private theorem slice_lift {z : Over (algebraObject D S)} (a b : z ⟶ overObject D φ₀) :
    ∃ h : z ⟶ overObject D ((firstPart D (S := S) S').comp φ₀),
      h ≫ firstMap D S' = a ∧ h ≫ secondMap D S' = b := by
  have ha : a.left ≫ (In₂).map (algebraEtaleMap D φ₀) = z.hom := Over.w a
  have hb : b.left ≫ (In₂).map (algebraEtaleMap D φ₀) = z.hom := Over.w b
  obtain ⟨h, h₁, h₂⟩ := joined_lift D (S := S) S' a.left b.left (ha.trans hb.symm)
  have e : h ≫ (In₂).map (algebraEtaleMap D ((firstPart D (S := S) S').comp φ₀)) = z.hom := by
    refine (congrArg (h ≫ (In₂).map ·) (etaleMap_comp D _ _).symm).trans ?_
    refine (congrArg (h ≫ ·) ((In₂).map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) h₁).trans ha
  exact ⟨Over.homMk h e, Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩

end Product

private theorem tower_etale (S' : Type) [CommRing S'] [Algebra D.R S'] [Algebra S S']
    [IsScalarTower D.R S S'] [Algebra.Etale S S'] :
    Etale (sp (IsScalarTower.toAlgHom D.R S S').toRingHom) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale.{0})).mpr
    (RingHom.etale_algebraMap.mpr ‹Algebra.Etale S S'›)

open scoped AlgebraicGeometry in
/-- Every finite étale surjective scheme over the spectrum of a ring is the spectrum of an
algebra. -/
private theorem algebra_of_scheme (R : Type) [CommRing R]
    (V : (Spec (CommRingCat.of R)).Etale) (h : AlgebraicGeometry.IsFinite V.hom)
    (h' : AlgebraicGeometry.Surjective V.hom) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Module.Finite R S)
      (_ : Algebra.Etale R S), Function.Surjective (sp (algebraMap R S)) ∧
        ∃ j : Spec (CommRingCat.of S) ⟶ V.left, j ≫ V.hom = sp (algebraMap R S) := by
  let v : V.left ⟶ Spec (CommRingCat.of R) := V.hom
  have : AlgebraicGeometry.IsFinite v := h
  have : AlgebraicGeometry.Surjective v := h'
  have : AlgebraicGeometry.IsAffine V.left := AlgebraicGeometry.isAffine_of_isAffineHom v
  have : Etale v := V.prop
  let j : Spec Γ(V.left, ⊤) ⟶ V.left := V.left.isoSpec.inv
  obtain ⟨r, hr⟩ := AlgebraicGeometry.Spec.map_surjective (j ≫ v)
  let := r.hom.toAlgebra
  have hf : AlgebraicGeometry.IsFinite (Spec.map r) := by rw [hr]; infer_instance
  have he : Etale (Spec.map r) := by rw [hr]; infer_instance
  have hs : AlgebraicGeometry.Surjective (Spec.map r) := by rw [hr]; infer_instance
  refine ⟨Γ(V.left, ⊤), inferInstance, inferInstance, ?_, ?_, hs.surj, j, hr.symm⟩
  · exact RingHom.finite_algebraMap.mp ((AlgebraicGeometry.IsFinite.SpecMap_iff r).mp hf)
  · exact RingHom.etale_algebraMap.mp
      ((AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale.{0})).mp he)

/-- A class of degree one with finite coefficients is killed by a finite étale cover of `S`. -/
private theorem slice_kills (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (y : Sheaf.H.{2} ((constantSheaf ((Jt hp).over (algebraObject D S)) Ab₁).obj A) 1) :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S') (_ : Module.Finite S S')
      (_ : Algebra.Etale S S') (_ : Algebra D.R S') (_ : IsScalarTower D.R S S')
      (_ : Algebra.Etale D.R S'), Function.Surjective (sp (algebraMap S S')) ∧
        KilledAt y (overObject D (IsScalarTower.toAlgHom D.R S S')) := by
  obtain ⟨q, rfl⟩ := boundary_surjective (embedding_exact _) (embedding_injective _) y
  obtain ⟨w, hT⟩ := restricted_exact (J := Ét) (i := specSlice D S) (A := A)
    (embedding_exact ((constantSheaf ((Jt hp).over (algebraObject D S)) Ab₁).obj A))
  obtain ⟨V, hV, hV', s, hs⟩ := scheme_lift hT
    (restrictValue Ét ((Jt hp).over (algebraObject D S)) (specSlice D S) q)
  obtain ⟨S', _, _, _, _, h, j, hj⟩ := algebra_of_scheme S V hV hV'
  let : Algebra D.R S' := ((algebraMap S S').comp (algebraMap D.R S)).toAlgebra
  have : IsScalarTower D.R S S' := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale D.R S' := Algebra.Etale.comp D.R S S'
  refine ⟨S', _, _, ‹_›, ‹_›, _, ‹_›, ‹_›, h, ?_⟩
  have hk : KilledAt (boundary (embedding_exact _) q) ((specSlice D S).obj V) :=
    (killedAt_def _ _).mpr ⟨q, rfl, s,
      hs.trans (valueAt_restrict Ét ((Jt hp).over (algebraObject D S)) (specSlice D S) q V)⟩
  let φ := IsScalarTower.toAlgHom D.R S S'
  have : Etale (sp φ.toRingHom) := tower_etale D S'
  exact hk.map (Over.homMk ((In₂).map (pointBase _ _ _ (sp_change D φ) V j hj))
    (((In₂).map_comp _ _).symm.trans
      (congrArg (In₂).map (pointBase_structure _ _ _ (sp_change D φ) V j hj))))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3 in degree one. For finite
coefficients the comparison map of the étale space of a finite étale algebra is injective in
degree one. -/
public theorem levelMap_one_injective (hp : IsPseudoUniformizer (p : D.R)) [Module.Finite D.R S]
    (A : Ab₁) [Finite A] :
    Function.Injective (levelMap D M hp 1 A) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (specSlice_bijective D S hp 1 A).2 x
  rw [levelMap_restrict] at hx
  obtain ⟨S', _, _, _, _, _, _, _, hS, hy⟩ := slice_kills D hp A y
  have : Module.Finite D.R S' := .trans S S'
  have : Module.Finite D.R (S' ⊗[S] S') := .trans S' (S' ⊗[S] S')
  have : Etale (sp (IsScalarTower.toAlgHom D.R S S').toRingHom) := tower_etale D S'
  have := product_etale D (S := S) S'
  obtain ⟨M'⟩ := finiteModel_exists D S'
  obtain ⟨M₂⟩ := finiteModel_exists D (S' ⊗[S] S')
  obtain ⟨r, hr⟩ := M.map_exists M' (IsScalarTower.toAlgHom D.R S S')
  obtain ⟨r₂, hr₂⟩ := M.map_exists M₂
    ((firstPart D (S := S) S').comp (IsScalarTower.toAlgHom D.R S S'))
  have h := restrictH_one_eq_zero (specSlice_terminal D S) Over.mkIdTerminal
    (object_covers D (IsScalarTower.toAlgHom D.R S S') hp hS) (firstMap D S') (secondMap D S')
    (fun _ a b ↦ slice_lift D S' a b) (sliceModel D M M' _ r hr) (sliceModel D M M₂ _ r₂ hr₂)
    (sliceModel_bijective D M M' _ r hp hr A).2 (sliceModel_bijective D M M₂ _ r₂ hp hr₂ A).1
    y hy hx
  rw [h, map_zero]

end DegreeOne

end Functors
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
