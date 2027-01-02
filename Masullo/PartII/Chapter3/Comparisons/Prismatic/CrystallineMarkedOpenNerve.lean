module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedNerve
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCurried

/-!
# The two edges on the actual open tests
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂ Opposite Simplicial NerveRoos
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare AlgebraicTopology
open CrystallineTower.Finite SimplexEdges CobarRestriction
attribute [local instance] AffineCris.cochainSigns SimplexEdges.preserve_fibre

universe u
local notation "upN" => ComplexShape.up ℕ
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H upN

namespace Placement
variable {I : Type u} [SmallCategory I] {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
  {F : FrameFamily V D} {X : PadicFormalTarget P}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c) (w : J ⥤ I) (b : I × SimplexCategory ⥤ (Site P X)ᵒᵖ)
  (d : onTests P.obj.carrier (w ⋙ Functor.curry.obj b) ⟶ T.rooted)
  (M : (Site P X)ᵒᵖ ⥤ ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))

local notation "R" => P.obj.carrier
local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) w
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) b ⋙
  Functor.obj (Functor.whiskeringRight (I × SimplexCategory) _ _) (low R)
local notation "K" => Functor.obj (mc (pull)) (cobar M)
local notation "U" => low R ⋙ Functor.const J

local notation "eval₀" => CategoryTheory.Functor.map (mc (pull)) (evaluationCone M)

/-- The comparison reads the cone at the vertex of a rooted string. -/
@[expose] def Vertex (L₀ : J ⥤ SimplexCategory ⥤ (Site P X)ᵒᵖ)
    (u : onTests R L₀ ⟶ T.rooted) : Prop :=
  ∀ (q : ℕ) (i : J) (z : Cochains M q)
    (σ : Fin 1 ⥤ Rooted ((F.K i).obj ⦋0⦌)),
    (((u.app (cbObj M q)).f 0).app i).hom
        ((((evaluationCone M).f q).app ((L₀.obj i).obj ⦋0⦌)).hom z) σ =
      (CobarHomotopy.cone M q).hom z (σ ⋙ T.forget i)

theorem identify_vertex (L₀ : J ⥤ SimplexCategory ⥤ (Site P X)ᵒᵖ)
    (e : L₀ = T.posted) : T.Vertex M L₀ ((T.identify e).hom ≫ T.nerve) := by
  subst L₀
  intro q i z σ
  refine cbObj_ext M fun τ g => ?_
  let post := (siteMap (T.incl i)).op
  let x := (((evaluationCone M).f q).app ((T.posted.obj i).obj ⦋0⦌)).hom z
  refine (cbEv_map M (post.map (glue (F.nerve i) ⦋0⦌ σ)) x τ g).trans ?_
  refine (evaluationCone_apply M q _ z τ _).trans ?_
  rw [CobarHomotopy.cone_apply]
  exact (cbEv_limπₗ M q z τ g).symm

theorem compare_evaluations (h : T.Vertex M (w ⋙ Functor.curry.obj b) d) :
    (mc H).map (coneEdge (Z := (mc (low R)).obj (complexFunctor.obj M)) (eval₀)) ≫
      T.compare w b d M = T.horizontal M := by
  apply T.compare_horizontal
  intro q
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  exact funext (h q i z)

end Placement

open AlgebraicGeometry Prismatic HodgeTateChart CrystallineTower CrystallineTower.Marked
open TauCeti
open _root_.Masullo.ADIV.PrimeComparison.CechCochains

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

local notation "B" => PrismCat.carrier (ObjectProperty.FullSubcategory.obj (completedBP p N))
local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "M₀" => sourceReference p N f
local notation "δ" => deltaPre 𝐏 Y₀
local notation "D₀" => resolution M₀
local notation "b₀" => openTests f p N
local notation "T₀" => reference f p N
local notation "P₀" => DiagonalChart f × SimplexCategory
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) (b₀) ⋙
  Functor.obj (Functor.whiskeringRight (P₀) _ _) (low B)
local notation "V₀" => Functor.obj (mc (pull)) (cobar (δ))
local notation "W" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat B)) (charts f)
local notation "D₂" => Placement.double (T₀) (δ)
local notation "read₀" => Placement.compare (T₀) (charts f) (b₀) (openNerve f p N) (δ)
local notation "Z₀" => curried (charts f) (D₀)

theorem readPairs_quasiIso : QuasiIso (read₀) :=
  Placement.compare_quasiIso (T₀) (charts f) (b₀) (openNerve f p N) (δ)
    (openTotal_quasiIso f p N (cobar (δ)))

theorem open_vertex :
    (T₀).Vertex (δ) (charts f ⋙ Functor.curry.obj (b₀)) (openNerve f p N) :=
  Placement.identify_vertex (T₀) (δ) _ (openTests_posted p N f)

private theorem at_coefficient (n : ℕ) (i : (AsSmall.{u+1} (DiagonalChart f))ᵒᵖᵒᵖ) :
    ((openAugmentation f p N).f 0).app ((charts f).obj i, ⦋n⦌) =
      ((openCofaces f p N).hom.f n).app i ≫
      (((onTests B (charts f ⋙ Functor.curry.obj (b₀))).map (cbAug (δ))).f n).app i := by
  refine (NatTrans.congr_app (augmentation_zero (deltaRings 𝐏 Y₀ ⋙ forgetMod B)
    (b₀) (openCoefficients f p N)) ((charts f).obj i, ⦋n⦌)).trans ?_
  rw [openCofaces_inv]
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

private theorem coefficient (n : ℕ) :
    (W).map ((alt.map ((openAugmentation f p N).f 0)).f n) ≫
        (rowIso B (charts f) (b₀) (cbObj (δ) 0)).hom.f n =
      ((Z₀).hom ≫ (openCofaces f p N).hom).f n ≫
        ((onTests B (charts f ⋙ Functor.curry.obj (b₀))).map (cbAug (δ))).f n := by
  refine NatTrans.ext (funext fun i => ?_)
  refine (Category.comp_id _).trans ?_
  refine (at_coefficient f p N n i).trans ?_
  refine congrArg (· ≫ _) ?_
  change _ = ((Z₀).hom.f n).app i ≫ ((openCofaces f p N).hom.f n).app i
  exact ((congrArg (· ≫ ((openCofaces f p N).hom.f n).app i)
    (curried_app (charts f) (D₀) n i)).trans (Category.id_comp _)).symm

/-- The other edge applies the fixed coface identification before evaluating
the nerve and augmenting the coefficient on rooted strings. -/
theorem readPairs_vertical :
    (mc W).map (j (openAugmentation f p N)) ≫ (read₀) =
      ((Z₀).hom ≫ (openCofaces f p N).hom) ≫ (openNerve f p N).app (δ) ≫ (T₀).vertical (δ) :=
  Placement.compare_vertical (T₀) (charts f) (b₀) (openNerve f p N) (δ)
    (openAugmentation f p N) _ (coefficient f p N)

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
