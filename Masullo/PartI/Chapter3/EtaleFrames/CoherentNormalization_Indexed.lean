module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Test
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Realizes

/-!
# Recovering the comparison over the identity reindexing
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

/-! ## The square over the constant endofunctors -/

section Natural

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

section
variable {X Y A B D : SSet.{1}} {x y : X _⦋0⦌}

theorem map_edge (l : X ⟶ Y) (e : Edge x y) :
    Arrow.mk ((mapHomotopyCategory l).map (homMk e)) = Arrow.mk (homMk (e.map l)) := by
  rw [mapHomotopyCategory_map_homMk]
  rfl

theorem map_pre [Y.Quasicategory] {f g : A ⟶ Y} (l : X ⟶ (ihom B).obj Y) (e : Edge x y)
    (k : B ⟶ A) (r : Edge pt(f) pt(g))
    (h : l.app _ e.edge = ((pre k).app Y).app _ r.edge) :
    Arrow.mk ((mapHomotopyCategory l).map (homMk e)) =
      Arrow.mk (preArrow k (homMk r)) := by
  rw [pre_mk, map_edge, map_edge]
  exact arrow_of_edge _ _ h

theorem map_post_pre [Y.Quasicategory] {f g : A ⟶ Y} (l : X ⟶ (ihom B).obj D)
    (e : Edge x y) (k : B ⟶ A) (r : Edge pt(f) pt(g)) (w : Y ⟶ D)
    (h : l.app _ e.edge = ((ihom B).map w).app _ (((pre k).app Y).app _ r.edge)) :
    Arrow.mk ((mapHomotopyCategory l).map (homMk e)) =
      Arrow.mk (postArrow w (preArrow k (homMk r))) := by
  rw [post_mk, map_edge]
  refine Eq.trans ?_ (map_mk _ ((pre_mk k (homMk r)).trans (map_edge _ r))).symm
  rw [map_edge]
  exact arrow_of_edge _ _ h

theorem map_components {f g : A ⟶ X} {u v : Y _⦋0⦌} (l : X ⟶ Y)
    (e : Edge pt(f) pt(g)) (k : A _⦋0⦌) (b : Edge u v)
    (h : l.app _ ((evalAt k X).app _ e.edge) = b.edge) :
    Arrow.mk ((mapHomotopyCategory l).map (componentsOf (homMk e) k)) = Arrow.mk (homMk b) := by
  have hh : Arrow.mk (componentsOf (homMk e) k) = Arrow.mk (homMk (e.map (evalAt k X))) := by
    erw [componentsOf, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom, map_edge]
  refine (map_mk _ hh).trans ((map_edge _ _).trans ?_)
  exact arrow_of_edge _ _ h

end

open AlgebraScalar Holim Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open Masullo.ADII.Scholze.RelativeTotal
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "K" => nerve (J)
local notation "U" T:max => TotalLoc.underlying T
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "Q" T:max => toSingleton T
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)

local notation "Z₀" => deltaIndex ⋙ Z
local notation "W₀" => deltaIndex ⋙ W
local notation "p" => nerveMap (AlgebraScalar.reindex Z) ≫ t R ≫ extend φ ≫ U S
local notation "q" => nerveMap (AlgebraScalar.reindex W) ≫ nerveMap (AC S) ≫ Q S

local notation "d" T:max => toCAlg (CommRingCat.of T)
local notation "Zdg" => nerveMap (Z₀) ≫ d R ≫ extend φ
local notation "Wdg" => nerveMap (W₀) ≫ d S
local notation "X₀" => TotalLoc.derivedAlgebras S
local notation "i₀" => nerveEquiv.symm indexCone.pt
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

local notation "r" Z:max => nerveMap (AlgebraScalar.reindex Z)
local notation "tot" Z:max T:max => (r Z) ≫ t T
local notation "C" T:max => nerveMap (Functor.const Δ :
    (CommAlgCat T : Type 1) ⥤ Δ ⥤ (CommAlgCat T : Type 1))
local notation "ct" => nerveMap constants
local notation "L" => nerveMap (Z₀) ≫ C R ≫ t R
local notation "N" => nerveMap (W₀) ≫ C S ≫ t S
local notation "zleg" => preArrow (nerveMap (Z₀)) (homMk (projection R))
local notation "wleg" => preArrow (nerveMap (W₀)) (homMk (projection S))
local notation "Top" Z:max T:max => restrict (RelativeTower.universal T) (AlgebraScalar.reindex Z)
local notation "c" => TotalFamily.cone (Top Z R) ≫ CategoryTheory.Functor.map (ihom (nerve (I))) (extend φ)
local notation "d₁" => TotalFamily.cone (Top W S)
local notation "cc" T:max => TotalFamily.cone (RelativeTower.universal T)

local notation "mu" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "Ex" => (ModuleCat.extendScalars φ :
    (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "lin" => Z ⋙ mu R ⋙ Ex
local notation "j" => join.inr Δ[0] (K)
local notation "ap" => joinApex (K)
theorem leg_identity (b : Edge pt(Zdg) pt(Wdg))
    (u : H((tot Z R) ≫ extend φ) ⟶ H(tot W S))
    (v : H((L) ≫ extend φ) ⟶ H(N)) (hv : Arrow.mk (preArrow (ct) u) = Arrow.mk v)
    (a : Edge ((c).app _ (ap)) ((d₁).app _ (ap))) (ha : Arrow.mk (homMk a) = Arrow.mk u)
    (e : Edge pt(j ≫ c) pt(j ≫ d₁)) (he : e.edge = (indexedEdge φ Z W b).edge)
    (h : homMk a ≫ homMk ((joinLeg (k₀)).map (d₁)) =
      homMk ((joinLeg (k₀)).map (c)) ≫ componentsOf (homMk e) (k₀)) :
    v ≫ wleg = postArrow (extend φ) (zleg) ≫ homMk b := by
  have := (X₀).property
  let F := mapHomotopyCategory ((pre (ct)).app (X₀).obj)
  have ht : Arrow.mk (F.map (homMk a)) = Arrow.mk v :=
    (map_mk F ha).trans ((pre_mk (ct) u).symm.trans hv)
  have hw : Arrow.mk (F.map (homMk ((joinLeg (k₀)).map (d₁)))) = Arrow.mk (wleg) := by
    exact map_pre _ _ _ _ (constant_component W)
  have hz : Arrow.mk (F.map (homMk ((joinLeg (k₀)).map (c)))) =
      Arrow.mk (postArrow (extend φ) (zleg)) := by
    have := (TotalLoc.derivedAlgebras R).property
    exact map_post_pre _ _ _ _ _ (source_component φ Z)
  have hb : Arrow.mk (F.map (componentsOf (homMk e) (k₀))) = Arrow.mk (homMk b) := by
    apply map_components
    rw [he]
    exact index_at_constants φ Z W b
  apply Arrow.mk_injective
  refine (comp_mk ht hw).symm.trans (Eq.trans ?_ (comp_mk hz hb))
  rw [← F.map_comp, ← F.map_comp, h]

end Natural

/-! ## Coherent comparison over all reindexings -/

section Indexed

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Holim Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open Masullo.ADII.Scholze.RelativeTotal
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "K" => nerve (J)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)
local notation "U" T:max => TotalLoc.underlying T
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "Q" T:max => toSingleton T
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)

local notation "Z₀" => deltaIndex ⋙ Z
local notation "W₀" => deltaIndex ⋙ W
local notation "p" => nerveMap (AlgebraScalar.reindex Z) ≫ t R ≫ extend φ ≫ U S
local notation "q" => nerveMap (AlgebraScalar.reindex W) ≫ nerveMap (AC S) ≫ Q S

local notation "d" T:max => toCAlg (CommRingCat.of T)
local notation "Zdg" => nerveMap (Z₀) ≫ d R ≫ extend φ
local notation "Wdg" => nerveMap (W₀) ≫ d S
local notation "X₀" => TotalLoc.derivedAlgebras S
local notation "i₀" => nerveEquiv.symm indexCone.pt
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

local notation "r" Z:max => nerveMap (AlgebraScalar.reindex Z)
local notation "tot" Z:max T:max => (r Z) ≫ t T
local notation "C" T:max => nerveMap (Functor.const Δ :
    (CommAlgCat T : Type 1) ⥤ Δ ⥤ (CommAlgCat T : Type 1))
local notation "ct" => nerveMap constants
local notation "L" => nerveMap (Z₀) ≫ C R ≫ t R
local notation "N" => nerveMap (W₀) ≫ C S ≫ t S
local notation "zleg" => preArrow (nerveMap (Z₀)) (homMk (projection R))
local notation "wleg" => preArrow (nerveMap (W₀)) (homMk (projection S))
local notation "Top" Z:max T:max => restrict (RelativeTower.universal T) (AlgebraScalar.reindex Z)
local notation "c" => TotalFamily.cone (Top Z R) ≫ CategoryTheory.Functor.map (ihom (nerve (I))) (extend φ)
local notation "d₁" => TotalFamily.cone (Top W S)
local notation "cc" T:max => TotalFamily.cone (RelativeTower.universal T)

local notation "mu" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "Ex" => (ModuleCat.extendScalars φ :
    (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "lin" => Z ⋙ mu R ⋙ Ex
local notation "j" => join.inr Δ[0] (K)

local notation "real" b:max u:max => Realizes (c) (d₁)
  (Arrow.mk (homMk (indexedEdge φ Z W b))) (Arrow.mk u)
local notation "ut" => H((tot Z R) ≫ extend φ) ⟶ H(tot W S)
local notation "vt" => H((L) ≫ extend φ) ⟶ H(N)

/-- A single comparison on the entire category of reindexings, induced
by the given reduction of the levels. The square is an equality of
morphisms in the homotopy category of the functor quasicategory. -/
theorem indexed (e : (lin) ≅ W ⋙ mu S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((AlgebraScalar.reindex Z).obj i))))
    (b : Edge pt(Zdg) pt(Wdg)) (hb : b.IsEquivalence) :
    ∃ (u : ut) (v : vt), real b u ∧ Arrow.mk (preArrow (ct) u) = Arrow.mk v ∧
      v ≫ wleg = postArrow (extend φ) (zleg) ≫ homMk b := by
  have := (X₀).property
  let w := (indexedEdge φ Z W b).ofEq
    (congrArg (ihomObj₀Equiv _ _).symm (over_map (Top Z R).over (extend φ)).symm)
    (congrArg (ihomObj₀Equiv _ _).symm (Top W S).over.symm)
  have hw : w.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).mpr (indexed_equiv φ Z W b hb)
  obtain ⟨a, -, ha, k⟩ := compare_limits (preserved φ Z W e h) (Top W S).isLimit w hw
  let u := homMk (a.ofEq (extended_vertex φ Z) (top_vertex W))
  obtain ⟨v, hv⟩ := move_constants φ Z W u
  refine ⟨u, v, ?_, hv, leg_identity φ Z W b u v hv a (arrow_of_edge _ _ rfl) w rfl (k (k₀))⟩
  exact Realizes.of_induced _ _ ⟨w, a, rfl, rfl, ha⟩

theorem read_mk {B : Type 1} [Category.{0} B] {X : SSet.{1}} [X.Quasicategory]
    {f g : nerve B ⟶ X} (u : H(f) ⟶ H(g)) (x : B) :
    Arrow.mk (readPoint u x) =
      Arrow.mk ((mapHomotopyCategory (evalAt (nerveEquiv.symm x) X)).map u) :=
  move_mk _ _ _ _

theorem indexed_point (b : Edge pt(Zdg) pt(Wdg)) (u : ut)
    (h : real b u) :
    Realizes (((cc R) ≫ evalAt (nerveEquiv.symm Z) _) ≫ extend φ)
      ((cc S) ≫ evalAt (nerveEquiv.symm W) _) (Arrow.mk (homMk b))
      (Arrow.mk (readPoint u indexCone.pt)) := by
  have := (X₀).property
  have l := h.post (evalAt («K» := nerve (I)) (i₀) (X₀).obj)
  rw [extended_at, top_at] at l
  have h' : Arrow.mk (homMk b) =
      Arrow.mk ((mapHomotopyCategory ((ihom (K)).map (evalAt («K» := nerve (I)) (i₀) (X₀).obj))).map
        (homMk (indexedEdge φ Z W b))) := by
    rw [map_edge]
    exact arrow_of_edge _ _ (index_at_id φ Z W b).symm
  rw [h', read_mk]
  exact l

end Indexed

/-! ## Restriction of a level comparison to one parameter -/

section Parameter

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

open AlgebraScalar
variable {T J D : Type 1} [Category.{0} T] [Category.{0} J] [Category.{0} D]
variable (t : T)

/-- Restrict a product diagram by keeping the first coordinate fixed. -/
@[expose] def fixed : J ⥤ T × J := Functor.prod' ((Functor.const J).obj t) (𝟭 J)

local notation "ft" => fixed (J := J) t
local notation "tv" => nerveEquiv.symm t

theorem fixed_nerve :
    nerveMap (ft) = lift (SSet.const (tv)) (𝟙 (nerve J)) ≫ combine T J := by
  have h : nerveMap ((Functor.const J).obj t) = SSet.const (tv) := by
    simpa only [nerve.objEquiv_symm_eq] using TauCeti.nerveMap_const J T t
  rw [← h]
  rfl

theorem fixed_uncurry (F : T ⥤ J ⥤ D) :
    (ft) ⋙ Functor.uncurry.obj F = F.obj t := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  change (F.map (𝟙 t)).app i ≫ (F.obj t).map f = _
  erw [CategoryTheory.Functor.map_id, NatTrans.id_app, eqToHom_refl,
    Category.id_comp, Category.id_comp, Category.comp_id]

variable {X : SSet.{1}}
    {D' : Type 1} [Category.{0} D'] {F : T ⥤ J ⥤ D} {G : T ⥤ J ⥤ D'}
    {l : nerve D ⟶ X} {r : nerve D' ⟶ X}

theorem fixed_level [X.Quasicategory]
    (b : Edge pt(nerveMap (Functor.uncurry.obj F) ≫ l) pt(nerveMap (Functor.uncurry.obj G) ≫ r))
    (hb : b.IsEquivalence) :
    ∃ e : Edge pt(nerveMap (F.obj t) ≫ l) pt(nerveMap (G.obj t) ≫ r), e.IsEquivalence ∧
      Arrow.mk (homMk e) = Arrow.mk (preArrow (nerveMap (ft)) (homMk b)) := by
  let k := (b.map ((pre (nerveMap (ft))).app X)).ofEq
    ((pre_app_app_ihomObj₀Equiv_symm _ _).trans
      (congrArg (fun A => pt(nerveMap A ≫ l)) (fixed_uncurry t F)))
    ((pre_app_app_ihomObj₀Equiv_symm _ _).trans
      (congrArg (fun A => pt(nerveMap A ≫ r)) (fixed_uncurry t G)))
  refine ⟨k, (Edge.isEquivalence_ofEq_iff _ _).mpr (hb.map _), ?_⟩
  rw [pre_mk, map_edge]
  exact arrow_of_edge _ _ rfl

theorem family_at [X.Quasicategory]
    (b : Edge pt(nerveMap (Functor.uncurry.obj F) ≫ l) pt(nerveMap (Functor.uncurry.obj G) ≫ r)) :
    Arrow.mk ((mapHomotopyCategory ((ihom (nerve J)).map (evalAt (tv) X))).map
      (homMk (familyEdge b))) = Arrow.mk (preArrow (nerveMap (ft)) (homMk b)) := by
  rw [fixed_nerve]
  exact map_pre _ _ _ _ (family_first b (tv))

end Parameter

/-! ## Evaluation of coherent composites with changes of endpoints -/

section Reading

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

variable {X Y : SSet.{1}} {C D : Type 1} [Category.{0} C] [Category.{0} D]
  {p q r : nerve C ⟶ X} {f g : C ⥤ D}

theorem read_mul [X.Quasicategory] (a : H(p) ⟶ H(q)) (b : H(q) ⟶ H(r)) (x : C) :
    readPoint (a ≫ b) x = readPoint a x ≫ readPoint b x :=
  NatTrans.congr_app (read_comp a b) x

theorem read_pre [X.Quasicategory] (T : D ⥤ C) (a : H(p) ⟶ H(q)) (x : D) :
    Arrow.mk (readPoint (preArrow (nerveMap T) a) x) =
      Arrow.mk (readPoint a (T.obj x)) := by
  rw [read_mk, read_mk]
  refine (map_mk _ (pre_mk _ _)).trans ?_
  obtain ⟨e,rfl⟩ := homMk_surjective a
  have h : (pre (nerveMap T)).app X ≫ evalAt (nerveEquiv.symm x) _ =
      evalAt (nerveEquiv.symm (T.obj x)) X := by
    erw [pre_eval, nerveMap_app_nerveEquiv_symm]
  exact arrow_of_edge ((e.map ((pre (nerveMap T)).app X)).map (evalAt (nerveEquiv.symm x) _))
    (e.map (evalAt (nerveEquiv.symm (T.obj x)) _)) (congrArg (fun l => l.app _ e.edge) h)

theorem read_post [X.Quasicategory] [Y.Quasicategory] (l : X ⟶ Y) (a : H(p) ⟶ H(q)) (x : C) :
    Arrow.mk (readPoint (postArrow l a) x) =
      Arrow.mk ((mapHomotopyCategory l).map (readPoint a x)) := by
  rw [read_mk]
  refine (map_mk _ (post_mk _ _)).trans (Eq.trans ?_ (map_mk _ (read_mk _ _)).symm)
  obtain ⟨e,rfl⟩ := homMk_surjective a
  exact map_square_mk e (CAlgEndpoint.evalAt_natural _ _)

theorem read_stage [X.Quasicategory] (l : nerve D ⟶ X) (a : f ⟶ g) (x : C) :
    Arrow.mk (readPoint (M l a) x) = Arrow.mk ((diagram l).map (a.app x)) := by
  rw [read_edge]
  exact arrow_of_edge (component (mapTransformation l a) (nerveEquiv.symm x))
    ((nerve.edgeMk (a.app x)).map l)
    ((component_edge (mapTransformation l a) _).trans (mapTransformation_at l a x))

theorem read_eq [X.Quasicategory] {p' q' : nerve C ⟶ X} {a : H(p) ⟶ H(q)} {b : H(p') ⟶ H(q')}
    (h : Arrow.mk a = Arrow.mk b) (x : C) :
    Arrow.mk (readPoint a x) = Arrow.mk (readPoint b x) := by
  rw [read_mk, read_mk]
  exact map_mk _ h

end Reading

end Masullo.Complete.EInfinity.CoherentNormalization
