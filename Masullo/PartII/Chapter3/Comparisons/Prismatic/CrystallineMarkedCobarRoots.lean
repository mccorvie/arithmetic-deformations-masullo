module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Edges
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Open
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Total
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsRealize

/-!
# The rooted comparison for the fixed family of open tests

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Restrict the ambient
coefficient on pairs, lower the scalars and take alternating cochains.
The comparison to rooted cochains is natural before totalization.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare AlgebraicTopology
open TauCeti

universe u

section

variable {J Y : Type (u + 1)} [SmallCategory J] [SmallCategory Y]
  (R : Type u) [CommRing R] (K : J ⥤ SimplexCategory ⥤ Y)

/-- Restrict along a family of tests, applying the scalar restriction
before the alternating differential. -/
@[expose] def onTests :
    (Y ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ⥤
      CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℕ :=
  (Functor.whiskeringRight _ _ _).obj (low R) ⋙
    Functor.whiskeringRight SimplexCategory Y (ModuleCat.{u + 1} R) ⋙
    (Functor.whiskeringLeft _ _ _).obj K ⋙
    (Functor.whiskeringRight _ _ _).obj (alternatingCofaceMapComplex _) ⋙ transpose R

instance onTestsZero : (onTests R K).PreservesZeroMorphisms where
  map_zero _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    exact NatTrans.ext (funext fun _ => rfl)

end

namespace Placement

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
  {F : FrameFamily V D} {X : PadicFormalTarget P}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c)
local notation "p₀" i:arg => Functor.op (siteMap (Placement.incl T i))
local notation "x₀" i:arg => Functor.obj (FrameFamily.K F i) ⦋0⦌
local notation "E" => (Site P X)ᵒᵖ
local notation "R" => P.obj.carrier

/-- Moving scalar restriction through the alternating differential is the
identity on every module and is natural for all changes of chart. -/
@[expose] def lowerIso : onTests R T.posted ≅ T.alternating :=
  NatIso.ofComponents (fun M => (transpose R).mapIso
    (NatIso.ofComponents (fun i => StringCobar.cofaceIso (low R) (T.posted.obj i ⋙ M))
      (fun _ => by apply HomologicalComplex.hom_ext; intro n; rfl)))
    (fun _ => by
      apply HomologicalComplex.hom_ext
      intro n
      exact NatTrans.ext (funext fun _ => rfl))

/-- Evaluation of a global Roos cochain on the ambient image of the whole string. -/
theorem restriction_apply (M : E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) (i : J)
    (n : ℕ) (x : Cochains M n) (σ : Fin (n + 1) ⥤ Rooted (x₀ i)) :
    (((T.restriction.app M).f n).app i).hom x σ = x (σ ⋙ T.forget i) := rfl

/-- Nerve evaluation uses the map obtained by gluing all the roots. -/
theorem nerve_apply (M : E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) (i : J)
    (n : ℕ) (x : M.obj ((T.posted.obj i).obj ⦋n⦌)) (σ : Fin (n + 1) ⥤ Rooted (x₀ i)) :
    (((T.nerve.app M).f n).app i).hom x σ =
      (M.map ((p₀ i).map (glue (F.nerve i) ⦋n⦌ σ))).hom x :=
  nerveMap_apply (F.nerve i) ((p₀ i) ⋙ M) ⦋n⦌ x σ

/-- Transport the restricted alternating diagram along an equality of test families. -/
@[expose] def identify {K : J ⥤ SimplexCategory ⥤ E} (e : K = T.posted) :
    onTests R K ≅ T.alternating :=
  eqToIso (congrArg (onTests R) e) ≪≫ T.lowerIso

section

private theorem lower_hom_at (K : J ⥤ SimplexCategory ⥤ E) (e : K = T.posted)
    (M : E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) (n : ℕ) (i : J) :
    ((((T.identify e).hom.app M).f n).app i) =
      eqToHom (congrArg (fun Z => (low R).obj (M.obj ((Z.obj i).obj ⦋n⦌))) e) := by
  subst K
  rfl

private theorem lower_inv_at (K : J ⥤ SimplexCategory ⥤ E) (e : K = T.posted)
    (M : E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) (n : ℕ) (i : J) :
    ((((T.identify e).inv.app M).f n).app i) =
      eqToHom (congrArg (fun Z => (low R).obj (M.obj ((Z.obj i).obj ⦋n⦌))) e.symm) := by
  subst K
  rfl

end

section
open HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

variable {K : J ⥤ SimplexCategory ⥤ (Site P X)ᵒᵖ}

/-- Apply the comparison on a test diagram to a complex of coefficients and totalize. -/
@[expose] def totalOnTests (a : onTests R K ⟶ T.rooted)
    (L : CochainComplex (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ℕ) :
    total (((onTests R K).mapHomologicalComplex upN).obj L) upN ⟶
      total ((T.rooted.mapHomologicalComplex upN).obj L) upN :=
  total.map ((a.mapHomologicalComplex upN).app L) upN

theorem totalOnTests_quasiIso (a : onTests R K ⟶ T.rooted)
    (L : CochainComplex (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ℕ)
    (h : ∀ M, QuasiIso (a.app M)) : QuasiIso (totalOnTests T a L) :=
  total_quasiIso ((a.mapHomologicalComplex upN).app L) (fun q => h (L.X q))

end

end Placement

open AlgebraicGeometry Prismatic HodgeTateChart CrystallineTower CrystallineTower.Marked
open _root_.Masullo.ADIV.PrimeComparison.CechCochains

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

local notation "C" i:arg => CategoryTheory.Functor.obj (charts f) i
local notation "𝐏" => completedBP p N
local notation "X₀" => adamsOver p N f
local notation "M₀" => sourceReference p N f
local notation "B" => CompletedBase G p
local notation "δ" => deltaPre 𝐏 X₀
local notation "D₀" => resolution M₀
local notation "b₀" => openTests f p N
local notation "T₀" => reference f p N

/-- Compare the curried diagram of open tests with the posted nerves,
including the order of scalar restriction and alternating cochains. -/
@[expose] def openIso :
    onTests B (charts f ⋙ Functor.curry.obj (b₀)) ≅ (T₀).alternating :=
  (T₀).identify (openTests_posted p N f)

/-- Natural comparison on the diagram obtained by currying the actual open tests. -/
@[expose] def openNerve :
    onTests B (charts f ⋙ Functor.curry.obj (b₀)) ⟶ (T₀).rooted :=
  (openIso f p N).hom ≫ (T₀).nerve

theorem openNerve_quasiIso (M : (Site 𝐏 X₀)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} B)) :
    QuasiIso ((openNerve f p N).app M) := by
  exact quasiIso_comp (((openIso f p N).app M).hom) ((T₀).nerve.app M)
    (hφ' := (T₀).nerve_quasiIso M)

/-- Total comparison on the curried open tests. This also applies to
the actual ambient resolution `cobar (deltaPre _ _)`. -/
theorem openTotal_quasiIso
    (K : CochainComplex ((Site 𝐏 X₀)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} B)) ℕ) :
    QuasiIso (Placement.totalOnTests T₀ (openNerve f p N) K) :=
  Placement.totalOnTests_quasiIso T₀ (openNerve f p N) K (openNerve_quasiIso f p N)

/-- The inverse cochain identification on the fixed presentation. -/
@[expose] def openCofaces :
    transposeLarge B (cofaceModels (charts f ⋙ D₀)) ≅
      (onTests B (charts f ⋙ Functor.curry.obj (b₀))).obj (δ) :=
  (T₀).cofaceIso.symm ≪≫ ((openIso f p N).app (δ)).symm

section
private theorem cancel_middle {L : Type*} [Category* L] {W X Y Z H : L}
    (a : W ⟶ X) (e : Y ≅ X) (b : X ⟶ Z) (d : Z ⟶ H) :
    (a ≫ e.inv) ≫ (e.hom ≫ b) ≫ d = a ≫ b ≫ d := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

end

/-- Both maps here are maps of complexes of diagrams, before localization. -/
theorem openNerve_fromCofaces :
    (openCofaces f p N).hom ≫ (openNerve f p N).app (δ) ≫ (T₀).rootedIso.hom =
      (transpose B).map (presentations M₀).fromCofaces := by
  refine Eq.trans ?_ (T₀).nerve_fromCofaces
  exact cancel_middle (T₀).cofaceIso.inv ((openIso f p N).app (δ))
    ((T₀).nerve.app (δ)) (T₀).rootedIso.hom

/-- On the spectrum of each chart, restriction is the actual family map followed
by restriction to rooted strings. -/
theorem openRestriction_fromSections :
    (T₀).restriction.app (δ) ≫ (T₀).rootedIso.hom =
      (transpose B).map (Placement.family 𝐏 X₀ (augmentation p f N) ≫
        (presentations M₀).fromSections) :=
  (T₀).restriction_fromSections

variable (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ)

/-- Moving the scalar restriction and currying past the change of tests
acts as the identity in every chart and every simplex degree. -/
theorem openIso_hom_app (M : (Site 𝐏 X₀)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} B)) (n : ℕ) :
    (((openIso f p N).hom.app M).f n).app i =
      𝟙 ((low (completedBP p N).obj.carrier).obj (M.obj ((b₀).obj (C i, ⦋n⦌)))) :=
  Placement.lower_hom_at (T₀) _ (openTests_posted p N f) M n i

theorem openIso_inv_app (M : (Site 𝐏 X₀)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} B)) (n : ℕ) :
    (((openIso f p N).inv.app M).f n).app i =
      𝟙 ((low (completedBP p N).obj.carrier).obj (M.obj ((b₀).obj (C i, ⦋n⦌)))) :=
  Placement.lower_inv_at (T₀) _ (openTests_posted p N f) M n i

theorem openTestsIso_inv (t : SimplexCategory) :
    (openTestsIso f p N).inv.app (C i, t) = (coefficients p N i).inv.app t := by
  have h : (openTestsIso f p N).app (C i, t) = (coefficients p N i).app t :=
    Iso.ext (openTestsIso_app f p N (C i, t))
  exact congrArg Iso.inv h

theorem openCofaces_app (n : ℕ) :
    ((openCofaces f p N).hom.f n).app i = ((T₀).cofaceIso.inv.f n).app i :=
  (congrArg (((T₀).cofaceIso.inv.f n).app i ≫ ·) (openIso_inv_app f p N i (δ) n)).trans
    (Category.comp_id _)

/-- The inverse cochain identification uses the inverse of the fixed
coefficient comparison on pairs. -/
theorem openCofaces_inv (n : ℕ) :
    ((openCofaces f p N).hom.f n).app i =
      (ModuleCat.uliftFunctor.{u + 1, u} B).map
        ((forgetMod B).map ((openTestsIso f p N).inv.app (C i, ⦋n⦌))) ≫
          (nerveModules (tests p N i)).inv.app ⦋n⦌ := by
  refine (openCofaces_app f p N i n).trans ?_
  exact congrArg (fun a => (ModuleCat.uliftFunctor.{u + 1, u} B).map
    ((forgetMod B).map a) ≫ (nerveModules (tests p N i)).inv.app ⦋n⦌)
    (openTestsIso_inv f p N i ⦋n⦌).symm

local notation "post" => Functor.op (siteMap
  (adamsMap (IsAffineOpen.fromSpec (DiagonalChart.affine (C i))) p N f))

/-- Direct evaluation of the comparison on the curried tests. -/
theorem openNerve_app (M : (Site 𝐏 X₀)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} B)) (n : ℕ) :
    (((openNerve f p N).app M).f n).app i = ((((T₀).nerve.app M).f n).app i) :=
  (congrArg (· ≫ ((((T₀).nerve.app M).f n).app i)) (openIso_hom_app f p N i M n)).trans
    (Category.id_comp _)

/-- In a cobar degree the comparison precomposes the incoming map
with the posted glue map, keeping the entire suffix. -/
theorem openNerve_cobar (M : (Site 𝐏 X₀)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} B))
    (q n : ℕ) (x : (cbObj M q).obj ((b₀).obj (C i, ⦋n⦌)))
    (σ : Fin (n + 1) ⥤ Rooted ((tests p N i).obj ⦋0⦌))
    (τ : Fin (q + 1) ⥤ (Site 𝐏 X₀)ᵒᵖ)
    (g : (post).obj (σ.obj (Fin.last n)).obj ⟶ τ.obj 0) :
    cbEv M τ g (((((openNerve f p N).app (cbObj M q)).f n).app i).hom x σ) =
      cbEv M τ ((post).map (glue (tests_nerve p N i) ⦋n⦌ σ) ≫ g) x := by
  refine (congrArg (fun a => cbEv M τ g (a.hom x σ))
    (openNerve_app f p N i (cbObj M q) n)).trans ?_
  exact cbEv_map M ((post).map (glue (tests_nerve p N i) ⦋n⦌ σ)) x τ g

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
