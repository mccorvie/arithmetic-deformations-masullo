module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedHomotopy
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRestriction_Charts

/-!
# Reindexing the two edges to the rooted chart diagram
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

section
variable {I : Type u} [SmallCategory I] {J E : Type (u + 1)} [SmallCategory J]
  [SmallCategory E] (R : Type u) [CommRing R] (w : J ⥤ I)
  (b : I × SimplexCategory ⥤ E)

local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) w
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) b ⋙
  Functor.obj (Functor.whiskeringRight (I × SimplexCategory) _ _) (low R)

/-- Currying the test functor before applying a coefficient and currying
the restricted coefficient give the same complex up to the pointwise
identification of the alternating differentials. -/
@[expose] def rowIso (M : E ⥤ ModuleCat.{u+1} (ULift.{u+1} R)) :
    (mc H).obj (alt.obj ((pull).obj M)) ≅
      (onTests R (w ⋙ Functor.curry.obj b)).obj M :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m _
    refine NatTrans.ext (funext fun i => ?_)
    let a := (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      ((CategoryTheory.evaluation I (ModuleCat.{u+1} R)).obj (w.obj i))).app
        (Functor.curry.obj ((pull).obj M)).flip
    exact a.hom.comm n m)

theorem rowIso_f (M : E ⥤ ModuleCat.{u+1} (ULift.{u+1} R)) (n : ℕ) :
    (rowIso R w b M).hom.f n = 𝟙 _ := rfl

/-- The same identification on the full bicomplex. -/
@[expose] def rowsIso (K : CochainComplex (E ⥤ ModuleCat.{u+1} (ULift.{u+1} R)) ℕ) :
    TotalMap.mapBicomplex (H) (bicomplex ((mc (pull)).obj K)) ≅
      (mc (onTests R (w ⋙ Functor.curry.obj b))).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun q => rowIso R w b (K.X q)) (by
    intro n m _
    ext k : 1
    rfl)

variable {S : (E ⥤ ModuleCat.{u+1} (ULift.{u+1} R)) ⥤ CochainComplex (J ⥤ ModuleCat.{u+1} R) ℕ}
  [hS : S.PreservesZeroMorphisms] (d : onTests R (w ⋙ Functor.curry.obj b) ⟶ S)
  (K : CochainComplex (E ⥤ ModuleCat.{u+1} (ULift.{u+1} R)) ℕ)

/-- Compare pair cochains to an arbitrary diagram of complexes through a natural
comparison on the curried tests. -/
@[expose] def viaTests :
    (mc H).obj (L.obj ((mc (pull)).obj K)) ⟶ total ((mc S).obj K) upN :=
  through (H) (K := bicomplex ((mc (pull)).obj K))
    ((rowsIso R w b K).hom ≫ (d.mapHomologicalComplex upN).app K)

private theorem via_isos {A : Type*} [Category* A] [Abelian A]
    {K L X Y : CochainComplex A ℕ} (a : L ≅ K) (b : L ≅ X) (d : X ⟶ Y) (h : QuasiIso d) :
    QuasiIso (a.inv ≫ b.hom ≫ d) := by
  infer_instance

theorem viaTests_quasiIso (hd : QuasiIso (total.map ((d.mapHomologicalComplex upN).app K) upN)) :
    QuasiIso (viaTests R w b d K) := by
  let F := totalFunctor (J ⥤ ModuleCat.{u+1} R) upN upN upN
  change QuasiIso (_ ≫ F.map (_ ≫ _))
  rw [F.map_comp]
  exact via_isos (TotalMap.totalIso (c₁₂ := upN) (H) (bicomplex ((mc (pull)).obj K)))
    (F.mapIso (rowsIso R w b K)) _ hd

theorem viaTests_ι (q n k : ℕ) (h : q + n = k) :
    (H).map ((bicomplex ((mc (pull)).obj K)).ιTotal upN q n k h) ≫ (viaTests R w b d K).f k =
      (rowIso R w b (K.X q)).hom.f n ≫ (d.app (K.X q)).f n ≫
        ιTotal ((mc S).obj K) upN q n k h := by
  refine (through_ι (H) (K := bicomplex ((mc (pull)).obj K))
    ((rowsIso R w b K).hom ≫ (d.mapHomologicalComplex upN).app K) q n k h).trans ?_
  exact Category.assoc _ _ _

end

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

/-- On a placement, compare the reindexed alternating and rooted totals. -/
@[expose] def compare :
    (mc H).obj (L.obj (K)) ⟶ (T.double M).total upN :=
  viaTests R w b d (cobar M)

theorem compare_quasiIso (h : QuasiIso (T.totalOnTests d (cobar M))) :
    QuasiIso (T.compare w b d M) :=
  viaTests_quasiIso R w b d (cobar M) h

theorem compare_ι (q n k : ℕ) (h : q + n = k) :
    (H).map ((bicomplex (K)).ιTotal upN q n k h) ≫ (T.compare w b d M).f k =
      (rowIso R w b (cbObj M q)).hom.f n ≫
        (d.app (cbObj M q)).f n ≫ (T.double M).ιTotal upN q n k h :=
  viaTests_ι R w b d (cobar M) q n k h

private theorem follow {A : Type*} [Category* A] {X Y Z W B B₁ : A}
    (a : X ⟶ Y) {i : Y ⟶ Z} {v : Z ⟶ W} {c : Y ⟶ B} {b : B ⟶ B₁} {k : B₁ ⟶ W}
    (hi : i ≫ v = c ≫ b ≫ k) {m : X ⟶ B₁} (h : a ≫ c ≫ b = m) :
    (a ≫ i) ≫ v = m ≫ k := by
  rw [Category.assoc, hi, ← h, Category.assoc, Category.assoc]

private theorem slide {A : Type*} [Category* A] {X Y B₁ B C : A}
    {a : X ⟶ Y} {c : Y ⟶ B} {z : X ⟶ C} {g : C ⟶ B} (h : a ≫ c = z ≫ g)
    {b : B ⟶ B₁} {m : X ⟶ B₁} (hd : z ≫ g ≫ b = m) : a ≫ c ≫ b = m := by
  rw [← Category.assoc, h, Category.assoc, hd]

theorem compare_horizontal
    (s : constant (I × SimplexCategory) ((mc (low R)).obj (complexFunctor.obj M)) ⟶ K)
    (h : ∀ q, (H).map ((alt.map (s.f q)).f 0) ≫
        (rowIso R w b (cbObj M q)).hom.f 0 ≫ (d.app (cbObj M q)).f 0 =
      (U).map (CobarHomotopy.cone M q) ≫ (T.restriction.app (cbObj M q)).f 0) :
    (mc H).map (coneEdge s) ≫ T.compare w b d M = T.horizontal M := by
  ext q : 1
  erw [comp_f, Functor.mapHomologicalComplex_map_f, coneEdge, a_f, Functor.map_comp]
  refine (follow _ (T.compare_ι w b d M q 0 q rfl) (h q)).trans ?_
  exact (Category.assoc _ _ _).trans (T.horizontal_f M q).symm

theorem compare_vertical {A : I × SimplexCategory ⥤ ModuleCat.{u+1} R}
    (a : (CochainComplex.single₀ _).obj A ⟶ K)
    (z : (mc H).obj (alt.obj A) ⟶ (onTests R (w ⋙ Functor.curry.obj b)).obj M)
    (h : ∀ n, (H).map ((alt.map (a.f 0)).f n) ≫
        (rowIso R w b (cbObj M 0)).hom.f n =
      z.f n ≫ ((onTests R (w ⋙ Functor.curry.obj b)).map (cbAug M)).f n) :
    (mc H).map (j a) ≫ T.compare w b d M = z ≫ d.app M ≫ T.vertical M := by
  ext n : 1
  have hd : ((onTests R (w ⋙ Functor.curry.obj b)).map (cbAug M)).f n ≫
      (d.app (cbObj M 0)).f n = (d.app M).f n ≫ (T.rooted.map (cbAug M)).f n :=
    congrArg (fun f => f.f n) (d.naturality (cbAug M))
  erw [comp_f, Functor.mapHomologicalComplex_map_f, j_f, Functor.map_comp]
  have hv := slide (h n) (congrArg (z.f n ≫ ·) hd)
  refine (follow _ (T.compare_ι w b d M 0 n n (Nat.zero_add _)) hv).trans ?_
  erw [Category.assoc, Category.assoc (d.app M |>.f n), comp_f z, comp_f (d.app M), vertical_f]

end Placement
end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
