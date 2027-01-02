module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPost
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorProComposition

/-!
# Mates for squares of analytic open immersions

Paper: Complete, Theorem I.3.5.3.1, pp. 102–103. For functoriality on the
pro-étale site, extend an arrow over a map of opens to an arrow over the map
of ambient spaces. The unit of each adjunction gives a vertical arrow over
the open immersion. The defining square of these arrows can be checked over
any representative of its diagonal, so two squares can be pasted directly.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory Opposite TauCeti TauCeti.AdicSpace
open AnalyticSite ProEtale

local notation "LN" => AdicSpace.IsLocallyNoetherianAnalytic
local notation "P" => proChange
local notation "L" => analyticProPost
local notation "D" => analyticProPostAdj

variable {R S T X Y Z : AdicSpace.{0}}

section Over

/-- Compose arrows over two base maps using a specified composite. -/
def proOverComp {hR : LN R} {hS : LN S} {hT : LN T}
    {U : AnalyticProEtale R hR} {V : AnalyticProEtale S hS} {W : AnalyticProEtale T hT}
    (f : S ⟶ R) (g : T ⟶ S) (t : T ⟶ R) (ht : g ≫ f = t)
    (a : V ⟶ (P f hR hS).obj U) (b : W ⟶ (P g hS hT).obj V) :
    W ⟶ (P t hR hT).obj U :=
  b ≫ (P g hS hT).map a ≫ (proComposition f g t hR hS hT ht).hom.app U

theorem proOverComp_def {hR : LN R} {hS : LN S} {hT : LN T}
    {U : AnalyticProEtale R hR} {V : AnalyticProEtale S hS} {W : AnalyticProEtale T hT}
    (f : S ⟶ R) (g : T ⟶ S) (t : T ⟶ R) (ht : g ≫ f = t)
    (a : V ⟶ (P f hR hS).obj U) (b : W ⟶ (P g hS hT).obj V) :
    proOverComp f g t ht a b =
      b ≫ (P g hS hT).map a ≫ (proComposition f g t hR hS hT ht).hom.app U := by rfl

/-- The two composites agree even when the intermediate maps are chosen independently. -/
theorem proOverComp_assoc {hR : LN R} {hS : LN S} {hT : LN T}
    {U : AnalyticProEtale R hR} {V : AnalyticProEtale S hS} {W : AnalyticProEtale T hT}
    {hX : LN X} {A : AnalyticProEtale X hX}
    (f : S ⟶ R) (g : T ⟶ S) (l : X ⟶ T)
    (t : T ⟶ R) (r : X ⟶ S) (s : X ⟶ R)
    (ht : g ≫ f = t) (hr : l ≫ g = r) (hs : l ≫ t = s) (hu : r ≫ f = s)
    (a : V ⟶ (P f hR hS).obj U) (b : W ⟶ (P g hS hT).obj V)
    (c : A ⟶ (P l hT hX).obj W) :
    proOverComp t l s hs (proOverComp f g t ht a b) c =
      proOverComp f r s hu a (proOverComp g l r hr b c) := by
  have e := congrArg (fun i => i.hom.app U)
    (proComposition_assoc f g l t r s hR hS hT hX ht hr hs hu)
  change (P l hT hX).map ((proComposition f g t hR hS hT ht).hom.app U) ≫
      (proComposition t l s hR hT hX hs).hom.app U =
    𝟙 _ ≫ (proComposition g l r hS hT hX hr).hom.app ((P f hR hS).obj U) ≫
      (proComposition f r s hR hS hX hu).hom.app U at e
  rw [Category.id_comp] at e
  have n := (proComposition g l r hS hT hX hr).hom.naturality a
  dsimp only [Functor.comp_map] at n
  simp only [proOverComp_def, Functor.map_comp, Category.assoc, e]
  rw [← Category.assoc _ ((proComposition g l r hS hT hX hr).hom.app _), n, Category.assoc]

end Over

section Squares

variable (j : X ⟶ R) (k : Y ⟶ S)
  [PreAdicSpace.IsOpenImmersion j.hom] [PreAdicSpace.IsOpenImmersion k.hom]
  (f : S ⟶ R) (l : Y ⟶ X)

/-- Transpose along the lower open immersion after changing the unit along the upper map. -/
def proPostMate (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY}
    (w : l ≫ j = k ≫ f) (q : V ⟶ (P l hX hY).obj U) :
    (L k hS hY).obj V ⟶ (P f hR hS).obj ((L j hR hX).obj U) :=
  ((D k hS hY).homEquiv _ _).symm
    (proOverComp j l (k ≫ f) w ((D j hR hX).unit.app U) q ≫
      (proComposition f k (k ≫ f) hR hS hY rfl).inv.app _)

/-- The transpose uses the two comparisons with the same diagonal. -/
theorem proPostMate_transpose (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY}
    (w : l ≫ j = k ≫ f) (q : V ⟶ (P l hX hY).obj U) :
    (D k hS hY).homEquiv _ _ (proPostMate j k f l hR hS w q) =
      (q ≫ (P l hX hY).map ((D j hR hX).unit.app U) ≫
        (proComposition j l (k ≫ f) hR hX hY w).hom.app ((L j hR hX).obj U)) ≫
        (proComposition f k (k ≫ f) hR hS hY rfl).inv.app ((L j hR hX).obj U) :=
  Equiv.apply_symm_apply _ _

/-- Equivalently, postcompose the extended transpose with the counit. -/
theorem proPostMate_def (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY}
    (w : l ≫ j = k ≫ f) (q : V ⟶ (P l hX hY).obj U) :
    proPostMate j k f l hR hS w q =
      (L k hS hY).map (proOverComp j l (k ≫ f) w ((D j hR hX).unit.app U) q ≫
        (proComposition f k (k ≫ f) hR hS hY rfl).inv.app ((L j hR hX).obj U)) ≫
        (D k hS hY).counit.app _ :=
  Adjunction.homEquiv_counit _ _ _ _

section Square

private theorem mateComparison (hR : LN R) (hS : LN S)
    (d : Y ⟶ R) (w : l ≫ j = k ≫ f) (e : k ≫ f = d)
    (hX : LN X) (hY : LN Y)
    (A : AnalyticProEtale R hR) :
    (proComposition j l (k ≫ f) hR hX hY w).hom.app A ≫
        (proComposition f k (k ≫ f) hR hS hY rfl).inv.app A ≫
        (proComposition f k d hR hS hY e).hom.app A =
      (proComposition j l d hR hX hY (w.trans e)).hom.app A := by
  rw [proComposition_transport f k d, Iso.trans_hom, NatTrans.comp_app,
    Iso.inv_hom_id_app_assoc]
  subst d
  exact Category.comp_id _

/-- The mate is the unique arrow making the square of units commute over the
given diagonal. The two factorizations of the diagonal need only agree by equality. -/
theorem proPostMate_iff (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY}
    (w : l ≫ j = k ≫ f) (q : V ⟶ (P l hX hY).obj U)
    (a : (L k hS hY).obj V ⟶ (P f hR hS).obj ((L j hR hX).obj U))
    (d : Y ⟶ R) (e : k ≫ f = d) :
    a = proPostMate j k f l hR hS w q ↔
      proOverComp f k d e a ((D k hS hY).unit.app V) =
        proOverComp j l d (w.trans e) ((D j hR hX).unit.app U) q := by
  rw [← (D k hS hY).homEquiv V _ |>.injective.eq_iff, proPostMate_transpose,
    Adjunction.homEquiv_unit, ← cancel_mono ((proComposition f k d hR hS hY e).hom.app
      ((L j hR hX).obj U))]
  simp only [proOverComp_def, Category.assoc, mateComparison j k f l hR hS d w e hX hY]

/-- Naturality for a simultaneous change of source and target. -/
theorem proPostMate_natural (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U U₁ : AnalyticProEtale X hX} {V V₁ : AnalyticProEtale Y hY}
    (w : l ≫ j = k ≫ f)
    (q : V ⟶ (P l hX hY).obj U) (r : V₁ ⟶ (P l hX hY).obj U₁)
    (a : U ⟶ U₁) (b : V ⟶ V₁) (e : b ≫ r = q ≫ (P l hX hY).map a) :
    (L k hS hY).map b ≫ proPostMate j k f l hR hS w r =
      proPostMate j k f l hR hS w q ≫ (P f hR hS).map ((L j hR hX).map a) := by
  apply ((D k hS hY).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    proPostMate_transpose, proPostMate_transpose]
  have n := (proComposition j l (k ≫ f) hR hX hY w).hom.naturality ((L j hR hX).map a)
  have m := (proComposition f k (k ≫ f) hR hS hY rfl).inv.naturality ((L j hR hX).map a)
  dsimp only [Functor.comp_map] at n m
  simp only [Category.assoc]
  rw [← Category.assoc b r, e, Category.assoc, ← Category.assoc ((P l hX hY).map a),
    ← Functor.map_comp,
    ← (D j hR hX).unit_naturality a, Functor.map_comp, Category.assoc, ← m,
    ← Category.assoc _ ((proComposition j l _ hR hX hY w).hom.app _), n, Category.assoc]

end Square

section Pasting

variable (i : Z ⟶ T) [PreAdicSpace.IsOpenImmersion i.hom]
  (g : T ⟶ S) (m : Z ⟶ Y) (t : T ⟶ R) (u : Z ⟶ X)

/-- Pasting squares commutes with taking mates. Both the ambient and open
composites may be specified maps, with arbitrary witnesses of composition. -/
theorem proPostMate_comp (hR : LN R) (hS : LN S) (hT : LN T) {hX : LN X} {hY : LN Y} {hZ : LN Z}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} {W : AnalyticProEtale Z hZ}
    (w : l ≫ j = k ≫ f) (v : m ≫ k = i ≫ g)
    (ht : g ≫ f = t) (hu : m ≫ l = u) (s : u ≫ j = i ≫ t)
    (q : V ⟶ (P l hX hY).obj U) (r : W ⟶ (P m hY hZ).obj V) :
    proOverComp f g t ht (proPostMate j k f l hR hS w q) (proPostMate k i g m hS hT v r) =
      proPostMate j i t u hR hT s (proOverComp l m u hu q r) := by
  have e : (i ≫ g) ≫ f = i ≫ t := by rw [Category.assoc, ht]
  have d : m ≫ k ≫ f = i ≫ t := by rw [← Category.assoc, v, e]
  apply (proPostMate_iff j i t u hR hT s _ _ (i ≫ t) rfl).mpr
  rw [proOverComp_assoc f g i t (i ≫ g) (i ≫ t) ht rfl rfl e,
    (proPostMate_iff k i g m hS hT v r _ (i ≫ g) rfl).mp rfl,
    ← proOverComp_assoc f k m (k ≫ f) (i ≫ g) (i ≫ t) rfl v d e,
    (proPostMate_iff j k f l hR hS w q _ (k ≫ f) rfl).mp rfl,
    proOverComp_assoc j l m (k ≫ f) u (i ≫ t) w hu d s]

/-- With a specified arrow over the composite, the equality on the opens
induces the corresponding equality on the ambient spaces. -/
theorem proPostMate_comp_of_eq (hR : LN R) (hS : LN S) (hT : LN T)
    {hX : LN X} {hY : LN Y} {hZ : LN Z}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} {W : AnalyticProEtale Z hZ}
    (w : l ≫ j = k ≫ f) (v : m ≫ k = i ≫ g)
    (ht : g ≫ f = t) (hu : m ≫ l = u) (s : u ≫ j = i ≫ t)
    (q : V ⟶ (P l hX hY).obj U) (r : W ⟶ (P m hY hZ).obj V) (p : W ⟶ (P u hX hZ).obj U)
    (e : r ≫ (P m hY hZ).map q ≫ (proComposition l m u hX hY hZ hu).hom.app U = p) :
    proPostMate k i g m hS hT v r ≫ (P g hS hT).map (proPostMate j k f l hR hS w q) ≫
        (proComposition f g t hR hS hT ht).hom.app ((L j hR hX).obj U) =
      proPostMate j i t u hR hT s p := by
  rw [← e]
  exact proPostMate_comp j k f l i g m t u hR hS hT w v ht hu s q r

end Pasting

end Squares

section Simplicial

variable (j : X ⟶ R) (k : Y ⟶ S)
  [PreAdicSpace.IsOpenImmersion j.hom] [PreAdicSpace.IsOpenImmersion k.hom]
  (f : S ⟶ R) (l : Y ⟶ X)

/-- Take mates levelwise. Naturality for every simplex operator gives a simplicial map. -/
def proPostMateSimplicial (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale X hX}
    {V : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale Y hY}
    (w : l ≫ j = k ≫ f) (q : V ⟶ U ⋙ P l hX hY) :
    V ⋙ L k hS hY ⟶ U ⋙ L j hR hX ⋙ P f hR hS where
  app n := proPostMate j k f l hR hS w (q.app n)
  naturality m n d :=
    proPostMate_natural j k f l hR hS w (q.app m) (q.app n) (U.map d) (V.map d)
      (q.naturality d)

theorem proPostMateSimplicial_apply (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale X hX}
    {V : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale Y hY}
    (w : l ≫ j = k ≫ f) (q : V ⟶ U ⋙ P l hX hY) (n : SimplexCategoryᵒᵖ) :
    (proPostMateSimplicial j k f l hR hS w q).app n =
      proPostMate j k f l hR hS w (q.app n) := by rfl

/-- The same construction in the opposite-category convention of the Čech nerves. -/
def proPostMateNerve (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : SimplexCategory ⥤ (AnalyticProEtale X hX)ᵒᵖ}
    {V : SimplexCategory ⥤ (AnalyticProEtale Y hY)ᵒᵖ}
    (w : l ≫ j = k ≫ f) (q : U ⋙ (P l hX hY).op ⟶ V) :
    U ⋙ (L j hR hX).op ⋙ (P f hR hS).op ⟶ V ⋙ (L k hS hY).op where
  app n := (proPostMate j k f l hR hS w (q.app n).unop).op
  naturality m n d := by
    apply Quiver.Hom.unop_inj
    exact (proPostMate_natural j k f l hR hS w (q.app n).unop (q.app m).unop
      (U.map d).unop (V.map d).unop (congrArg Quiver.Hom.unop (q.naturality d).symm)).symm

theorem proPostMateNerve_apply (hR : LN R) (hS : LN S) {hX : LN X} {hY : LN Y}
    {U : SimplexCategory ⥤ (AnalyticProEtale X hX)ᵒᵖ}
    {V : SimplexCategory ⥤ (AnalyticProEtale Y hY)ᵒᵖ}
    (w : l ≫ j = k ≫ f) (q : U ⋙ (P l hX hY).op ⟶ V) (n : SimplexCategory) :
    ((proPostMateNerve j k f l hR hS w q).app n).unop =
      proPostMate j k f l hR hS w (q.app n).unop := by rfl

end Simplicial

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
