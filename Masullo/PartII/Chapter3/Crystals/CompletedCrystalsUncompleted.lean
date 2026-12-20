module

import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.RingTheory.TensorProduct.Quotient
import Masullo.Foundations.Completion.Cofinal
public import Masullo.PartII.Chapter2.UncompletedCrystals.SiteCrystals
public import Masullo.PartII.Chapter3.Crystals.EtaleTaylorBridge
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedComparison
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.CategoryTheory.Functor.Currying
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.EffectivityUncompleted
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! Complete, Theorem II.3.4.1.3, pp. 182–183, `2:thm:crystal-fibre`, clauses 1–3. -/

public section
noncomputable section

namespace Masullo.ADIV.CompletionBridge

open AlgebraicGeometry CategoryTheory Limits Opposite PartII.Chapter2
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "Site" => EtaleChart f N k
local notation "Orders" => ℕ+
local notation "Precisions" => Orders × Orders
local notation "Presentations" => Chart f × SimplexCategory
local notation "Iₑ" => (Presentations)ᵒᵖ
local notation "O" => EtaleChart.sections f N k
local notation "sc" => EtaleChart.scalars N k

section Quotient

variable {C : Type*} [Category C] (S : Cᵒᵖ ⥤ CommRingCat.{u})
  (α : Foundations.ChartSite.ScalarAction A (S ⋙ forget₂ CommRingCat RingCat)) (J : Ideal A)

private theorem sw330_04_quotient_le {i j : (C × Orders)ᵒᵖ} (g : i ⟶ j) :
    (J ^ (i.unop.2 : ℕ)).map (α.hom (op i.unop.1)) ≤
      ((J ^ (j.unop.2 : ℕ)).map (α.hom (op j.unop.1))).comap
        (S.map g.unop.1.op).hom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  rw [show (S.map g.unop.1.op).hom.comp (α.hom (op i.unop.1)) =
    α.hom (op j.unop.1) from α.map g.unop.1.op]
  exact Ideal.map_mono (Ideal.pow_le_pow_right (leOfHom g.unop.2))

/-- The quotient of a ring diagram by every positive power of a fixed scalar ideal. -/
@[expose] def scalarPowerQuotientRings : (C × Orders)ᵒᵖ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (S.obj (op i.unop.1) ⧸
    (J ^ (i.unop.2 : ℕ)).map (α.hom (op i.unop.1)))
  map g := CommRingCat.ofHom (Ideal.quotientMap _ (S.map g.unop.1.op).hom
    (by exact sw330_04_quotient_le S α J g))
  map_id i := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (Ideal.Quotient.mk _) (ConcreteCategory.congr_hom (S.map_id _) x)
  map_comp g h := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (Ideal.Quotient.mk _)
      (ConcreteCategory.congr_hom (S.map_comp g.unop.1.op h.unop.1.op) x)

end Quotient

/-- Paper: Complete Definition II.3.4.1.1, p. 182. The coefficient rings on the affine étale
objects of the factorial site at every positive power of the base ideal. -/
@[expose] def crystalCoefficientRings : (Site × Orders)ᵒᵖ ⥤ CommRingCat.{u} :=
  scalarPowerQuotientRings (O) (EtaleChart.scalarAction f N k) G.I

/-- Paper: Complete Definition II.3.4.1.1, p. 182. A finite locally free crystal with completed
coefficients is a compatible system of finite locally free crystals at all positive powers of
the base ideal. The cartesian condition includes both changes of coefficient and site maps. -/
structure CompletedCoefficientCrystal where
  system : PresheafOfModules.{u} (crystalCoefficientRings f N k ⋙ forget₂ _ RingCat)
  cartesian : FiniteCartesian (crystalCoefficientRings f N k) system
  sheafAt (m : Orders) : Presheaf.IsSheaf (EtaleChart.topology f N k)
    (((Prod.sectL Site m).op) ⋙ system.presheaf)

local notation "F" => CompletedCoefficientCrystal f N k
local notation "R" => crystalCoefficientRings f N k

/-- The whole-chart functor sending a presentation, simplex degree and pair of precisions
`(m,r)` to the whole chart at order `r` with coefficients modulo `I^m`. -/
@[expose] def coefficientChart : Iₑ × Precisions ⥤ Site × Orders where
  obj i := ((wholeDiagram f N k).obj (op (i.1.unop, OrderDual.toDual i.2.2)), i.2.1)
  map g := ((wholeDiagram f N k).map (Quiver.Hom.op (g.1.unop, homOfLE (leOfHom g.2.2))), g.2.1)
  map_id _ := by
    apply Prod.ext
    · exact (wholeDiagram f N k).map_id _
    · rfl
  map_comp g h := by
    apply Prod.ext
    · refine Eq.trans (congrArg (wholeDiagram f N k).map ?_)
        ((wholeDiagram f N k).map_comp _ _)
      exact congrArg Quiver.Hom.op (Prod.ext rfl (Subsingleton.elim _ _))
    · rfl

/-- Paper: Complete Definition II.3.4.1.1, p. 182. The diagram of the whole-chart rings
`B^{m,r}_{U,V,a}`. -/
@[expose] def chartCoefficients : Iₑᵒᵖ × Precisionsᵒᵖ ⥤ CommRingCat.{u} :=
  (prodOpEquiv Iₑ Precisions).inverse ⋙ (coefficientChart f N k).op ⋙ R

/-- On a whole chart the coefficient ring is the printed quotient by the extended
power of the base ideal. -/
theorem chartCoefficients_obj (c : Presentations) (p : Precisions) :
    (chartCoefficients f N k).obj (op (op c), op p) =
      CommRingCat.of (c.1.Level N k c.2.len p.2 ⧸
        (G.I ^ (p.1 : ℕ)).map (algebraMap A (c.1.Level N k c.2.len p.2))) := by
  let D := levelFunctor f N k
  let i : Index f := (c, OrderDual.toDual p.2)
  exact congrArg (fun g : A →+* D.obj i =>
    CommRingCat.of (D.obj i ⧸ (G.I ^ (p.1 : ℕ)).map g))
    (Foundations.ChartSite.EtaleChart.scalars_whole D i)

/-- Paper: Complete Definition II.3.4.1.1, p. 182. The completed chart ring `E^a_c` is
the inverse limit over the coefficient power and the factorial order. -/
@[expose] def completedCoefficientRings : Iₑᵒᵖ ⥤ CommRingCat.{u} :=
  Functor.curry.obj (chartCoefficients f N k) ⋙ lim

local notation "B" => chartCoefficients f N k
local notation "E" => completedCoefficientRings f N k
local notation "LevelDiagrams" => Functor.flip (Functor.curry.obj (B))

/-- Projection from the completed coefficient diagram to the diagram at the given precisions. -/
@[expose] def completedCoefficientProjection (p : Precisionsᵒᵖ) : E ⟶ (LevelDiagrams).obj p where
  app i := limit.π ((Functor.curry.obj (B)).obj i) p
  naturality {_ _} g := limMap_π ((Functor.curry.obj (B)).map g) p

/-- The restriction of the coefficient system to whole charts at all pairs of precisions. -/
@[expose] def chartCoefficientSystem (L : F) :
    PresheafOfModules.{u} ((coefficientChart f N k).op ⋙ R ⋙ forget₂ _ RingCat) :=
  (PresheafOfModules.pushforward₀OfCommRingCat (coefficientChart f N k) R).obj L.system

/-- Chart evaluations at a pair of precisions with scalars restricted to the completed rings. -/
@[expose] def restrictedCoefficientLevel (L : F) (p : Precisionsᵒᵖ) :
    PresheafOfModules.{u} (E ⋙ forget₂ _ RingCat) :=
  (PresheafOfModules.restrictScalars
    (Functor.whiskerRight (completedCoefficientProjection f N k p) (forget₂ CommRingCat RingCat))).obj
    ((PresheafOfModules.pushforward₀OfCommRingCat (Prod.sectL Iₑ p.unop) ((coefficientChart f N k).op ⋙ R)).obj
      (chartCoefficientSystem f N k L))

/-- The inverse system of chart evaluations, with coefficients restricted along the limit projections. -/
@[expose] def completedModuleTower (L : F) :
    Precisionsᵒᵖ ⥤ PresheafOfModules.{u} (E ⋙ forget₂ _ RingCat) where
  obj := restrictedCoefficientLevel f N k L
  map {p q} g :=
    { app := fun i =>
        let M := chartCoefficientSystem f N k L
        let t : op (i.unop, p.unop) ⟶ op (i.unop, q.unop) := .op (𝟙 i.unop, g.unop)
        ModuleCat.ofHom
          (X := (restrictedCoefficientLevel f N k L p).obj i)
          (Y := (restrictedCoefficientLevel f N k L q).obj i)
          { toFun := fun x => M.map t x
            map_add' := fun x y => (M.map t).hom.map_add x y
            map_smul' := fun b x =>
              (M.map_smul t (limit.π ((Functor.curry.obj (B)).obj i) p b) x).trans
                (congrArg (fun z => z • M.map t x)
                  (ConcreteCategory.congr_hom (limit.w ((Functor.curry.obj (B)).obj i) g) b)) }
      naturality := fun {i j} h => by
        let M := chartCoefficientSystem f N k L
        let s : op (i.unop, p.unop) ⟶ op (j.unop, p.unop) := .op (h.unop, 𝟙 p.unop)
        let t : op (j.unop, p.unop) ⟶ op (j.unop, q.unop) := .op (𝟙 j.unop, g.unop)
        let v : op (i.unop, p.unop) ⟶ op (i.unop, q.unop) := .op (𝟙 i.unop, g.unop)
        let w : op (i.unop, q.unop) ⟶ op (j.unop, q.unop) := .op (h.unop, 𝟙 q.unop)
        have eq : s ≫ t = v ≫ w := congrArg Quiver.Hom.op
          (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (ConcreteCategory.congr_hom (M.presheaf.map_comp s t) x).symm.trans
          ((ConcreteCategory.congr_hom (congrArg M.presheaf.map eq) x).trans
            (ConcreteCategory.congr_hom (M.presheaf.map_comp v w) x)) }
  map_id p := by
    apply PresheafOfModules.hom_ext
    intro i
    exact ModuleCat.hom_ext (LinearMap.ext (fun x =>
      ConcreteCategory.congr_hom ((chartCoefficientSystem f N k L).presheaf.map_id (op (i.unop, p.unop))) x))
  map_comp {p q r} g h := by
    apply PresheafOfModules.hom_ext
    intro i
    refine ModuleCat.hom_ext (LinearMap.ext (fun x => ?_))
    let M := chartCoefficientSystem f N k L
    let v : op (i.unop, p.unop) ⟶ op (i.unop, q.unop) := .op (𝟙 i.unop, g.unop)
    let w : op (i.unop, q.unop) ⟶ op (i.unop, r.unop) := .op (𝟙 i.unop, h.unop)
    let u : op (i.unop, p.unop) ⟶ op (i.unop, r.unop) := .op (𝟙 i.unop, (g ≫ h).unop)
    have eq : v ≫ w = u := congrArg Quiver.Hom.op (Prod.ext (Category.id_comp _) rfl)
    exact (ConcreteCategory.congr_hom (congrArg M.presheaf.map eq.symm) x).trans
      (ConcreteCategory.congr_hom (M.presheaf.map_comp v w) x)

/-- Paper: Complete Definition II.3.4.1.1, p. 182. The completed chart modules `N^a_c`
and their transition maps, obtained by the inverse limit over both indices. -/
@[expose] def completedModuleSystem (L : F) :
    PresheafOfModules.{u} (E ⋙ forget₂ _ RingCat) :=
  PresheafOfModules.limitPresheafOfModules (completedModuleTower f N k L)

section
open PartII.Chapter3.EffectivityUncompleted ChartDescent ModuleCat

private theorem ccu343_cast {S : Type u} [CommRing S] {I J : Ideal S} (h : I = J)
    (e : CommRingCat.of (S ⧸ I) = CommRingCat.of (S ⧸ J)) (x : S) :
    eqToHom e (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  subst J
  rfl

local notation "T[" i "]" => Functor.obj (Functor.curry.obj (B)) i

private theorem ccu343_tower (c : Presentations) :
    T[op (op c)] = chartTower N k c.1 c.2.len := by
  let D := levelFunctor f N k
  let a := fun p : Precisionsᵒᵖ => (c, OrderDual.toDual p.unop.2)
  let I := fun p : Precisionsᵒᵖ => (G.I ^ p.unop.1.val).map
    (Foundations.ChartSite.EtaleChart.scalars D (.whole D (a p)))
  let J := fun p : Precisionsᵒᵖ => (G.I ^ p.unop.1.val).map (algebraMap A (D.obj (a p)))
  have h (p) : I p = J p := congrArg (Ideal.map · (G.I ^ p.unop.1.val))
    (Foundations.ChartSite.EtaleChart.scalars_whole D (a p))
  let e := fun p : Precisionsᵒᵖ => chartCoefficients_obj f N k c p.unop
  refine CategoryTheory.Functor.ext e ?_
  intro p q g
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := I p) z
  let b := (chartTower N k c.1 c.2.len).map g
  exact ((congrArg (fun y => eqToHom (e q).symm (b y)) (ccu343_cast (h p) (e p) x)).trans
    (ccu343_cast (h q).symm (e q).symm
      ((Chart.levelMap N k (𝟙 c.1) (𝟙 (SimplexCategory.mk c.2.len)) (show q.unop.2 ≤ p.unop.2 from leOfHom g.unop.2)).hom x))).symm

private theorem ccu343_effective [Smooth f] (hc : G.IsICrystalline) (i : Iₑᵒᵖ) :
    ∀ M, FiniteCartesian T[i] M →
      finiteProjective (limit T[i] : CommRingCat.{u}) ((limitModules T[i]).obj M) ∧
      ∀ p, IsIso (reductionMap T[i] M p) := by
  have e : T[i] = _ := ccu343_tower f N k i.unop.unop
  rw [e]
  intro M h
  exact ⟨limit_finiteProjective N k hc _ _ M h,
    fun p => reductionMap_isIso N k hc _ _ M h p.unop.1 p.unop.2⟩

private theorem ccu343_detect (D : Precisionsᵒᵖ ⥤ CommRingCat.{u})
    {V W : ModuleCat.{u} (limit D : CommRingCat.{u})} (g : V ⟶ W)
    (hV : finiteProjective _ V) (hW : finiteProjective _ W)
    (h : ∀ i, IsIso ((extendScalars (limit.π D i).hom).map g)) : IsIso g := by
  let t := (limitAction D).presheaf.map ((extendSystem D).map g)
  have ht (i) : IsIso (t.app i) :=
    (restrictScalars (limit.π D i).hom).map_isIso ((extendScalars (limit.π D i).hom).map g)
  have htIso : IsIso t := (NatTrans.isIso_iff_isIso_app t).mpr ht
  have e : g ≫ limitUnit D W = limitUnit D V ≫ limMap t := by
    apply limit.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine (limitUnit_projection D W i (g x)).trans ?_
    refine Eq.trans ?_ (limMap_π_apply t i (limitUnit D V x)).symm
    exact (extend_map_unit (limit.π D i).hom g x).symm.trans
      (congrArg ((extendScalars (limit.π D i).hom).map g) (limitUnit_projection D V i x).symm)
  have hv := limitUnit_isIso D V hV
  have htlim := isIso_limMap t
  have hw := limitUnit_isIso D W hW
  have : IsIso (g ≫ limitUnit D W) := (congrArg IsIso e).mpr (IsIso.comp_isIso' hv htlim)
  exact IsIso.of_isIso_comp_right g (limitUnit D W)

private theorem ccu343_square {A B₁ C D : Type u} [CommRing A] [CommRing B₁] [CommRing C] [CommRing D]
    {P : ModuleCat.{u} A} {Q : ModuleCat.{u} B₁} {L : ModuleCat.{u} C} {N : ModuleCat.{u} D}
    {p : A →+* B₁} {q : A →+* C} {r : B₁ →+* D} {s : C →+* D}
    (w : s.comp q = r.comp p)
    (a : (extendScalars q).obj P ≅ L) (b : (extendScalars r).obj Q ≅ N)
    (d : (extendScalars s).obj L ≅ N)
    (u : (extendScalars p).obj P ⟶ Q)
    (h : ∀ x : P, d.hom (gen s (a.hom (gen q x))) = b.hom (gen r (u (gen p x)))) :
    IsIso ((extendScalars r).map u) := by
  obtain ⟨i, hi⟩ := comp_iso p r (r.comp p) rfl (M := P) (Iso.refl _)
  obtain ⟨j, hj⟩ := comp_iso q s (r.comp p) w a
  let e := i.symm ≪≫ j ≪≫ d
  let g := ((extendRestrictScalarsAdj r).homEquiv _ N) e.hom
  let g' := u ≫ ((extendRestrictScalarsAdj r).homEquiv _ N) b.hom
  have he : g = g' := by
    refine gen_ext_iso (f := p) (M := P) (Iso.refl _) ?_
    intro x
    change e.hom (gen r (gen p x)) = b.hom (gen r (u (gen p x)))
    refine (congrArg e.hom (hi x).symm).trans ?_
    change (i.hom ≫ i.inv ≫ j.hom ≫ d.hom) (gen (r.comp p) x) = _
    rw [i.hom_inv_id_assoc, ModuleCat.comp_apply, hj, h]
  have hcomp : (extendScalars r).map u ≫ b.hom = e.hom := by
    apply extend_hom_ext
    intro y
    exact (congrArg b.hom (extend_map_unit r u y)).trans (congrArg (fun f => f y) he.symm)
  have : IsIso ((extendScalars r).map u ≫ b.hom) := by rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right _ b.hom

private def ccu343_slice (L : F) (i : Iₑᵒᵖ) :
    PresheafOfModules.{u} (T[i] ⋙ forget₂ _ RingCat) :=
  (PresheafOfModules.pushforward₀OfCommRingCat (Prod.sectR i.unop Precisions)
    ((coefficientChart f N k).op ⋙ R)).obj (chartCoefficientSystem f N k L)

private theorem ccu343_slice_cartesian (L : F) (i : Iₑᵒᵖ) :
    FiniteCartesian T[i] (ccu343_slice f N k L i) := by
  refine ⟨fun p => L.cartesian.1 ((coefficientChart f N k).op.obj (op (i.unop, p.unop))), fun {p q} g => ?_⟩
  rw [chartPullback_eq]
  have h := L.cartesian.2 ((coefficientChart f N k).op.map
    (Quiver.Hom.op (𝟙 i.unop, g.unop) : op (i.unop, p.unop) ⟶ op (i.unop, q.unop)))
  rw [chartPullback_eq] at h
  exact h

private theorem ccu343_horizontal (L : F) {i j : Iₑᵒᵖ} (g : i ⟶ j) (p : Precisionsᵒᵖ)
    (hi : IsIso (reductionMap T[i] (ccu343_slice f N k L i) p))
    (hj : IsIso (reductionMap T[j] (ccu343_slice f N k L j) p)) :
    IsIso ((extendScalars (limit.π T[j] p).hom).map
      (chartPullback E (completedModuleSystem f N k L) g)) := by
  let v := (coefficientChart f N k).op.map
    (Quiver.Hom.op (g.unop, 𝟙 p.unop) : op (i.unop, p.unop) ⟶ op (j.unop, p.unop))
  have hv := L.cartesian.2 v
  let a := reductionMap T[i] (ccu343_slice f N k L i) p
  let b := reductionMap T[j] (ccu343_slice f N k L j) p
  refine ccu343_square (s := ((R).map v).hom)
    (congrArg CommRingCat.Hom.hom ((completedCoefficientProjection f N k p).naturality g).symm)
    (@asIso _ _ _ _ a hi) (@asIso _ _ _ _ b hj) (@asIso _ _ _ _ (chartPullback R L.system v) hv) _ ?_
  intro x
  refine (chartPullback_one_tmul R L.system v _).trans ?_
  refine (congrArg (L.system.map v) (reductionMap_unit T[i] (ccu343_slice f N k L i) p x)).trans ?_
  refine (PresheafOfModules.naturality_apply
    ((PresheafOfModules.limitCone (completedModuleTower f N k L)).π.app p) g x).symm.trans ?_
  exact ((reductionMap_unit T[j] (ccu343_slice f N k L j) p _).trans
    (congrArg (limitProjection T[j] (ccu343_slice f N k L j) p)
      (chartPullback_one_tmul E (completedModuleSystem f N k L) g x))).symm

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The completed chart modules form a finite
projective cartesian system under all changes of presentation and simplex position. -/
theorem completedModuleSystem_cartesian [Smooth f] (hc : G.IsICrystalline) (L : F) :
    FiniteCartesian E (completedModuleSystem f N k L) := by
  have h (i) := ccu343_effective f N k hc i _ (ccu343_slice_cartesian f N k L i)
  refine ⟨fun i => (h i).1, fun {i j} g => ?_⟩
  exact ccu343_detect T[j] (chartPullback E (completedModuleSystem f N k L) g)
    (extend_finite ((E).map g).hom (Iso.refl _) (h i).1) (h j).1
    (fun p => ccu343_horizontal f N k L g p ((h i).2 p) ((h j).2 p))

end

section Reduction

open Crystalline
open scoped TensorProduct ChangeOfRings Pointwise

local notation "A₀" => A ⧸ G.I
local notation "PD" => etaleCompletedPD f

/-- The smooth polynomial presentation associated to an affine étale chart and a simplex. -/
@[expose] def coefficientPresentation [Smooth f] (c : Presentations) :
    letI := (chartScalars f c.1.U).toAlgebra
    AllOrders.Presentation G c.1.U.left.unop (c.1.Variables c.2.len) := by
  letI := (chartScalars f c.1.U).toAlgebra
  refine ⟨inferInstanceAs (Finite (Fin (c.2.len + 1) × c.1.V)), fun v => v.2.val, ?_, ?_⟩
  · rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := c.1.generates y
    refine ⟨MvPolynomial.rename (fun v : c.1.V => ((0, v) : c.1.Variables c.2.len)) x, ?_⟩
    exact (MvPolynomial.eval₂Hom_rename (chartScalars f c.1.U)
      (fun v : c.1.V => ((0, v) : c.1.Variables c.2.len)) (fun v => v.2.val) x).trans hx
  · have : Etale c.1.U.hom := c.1.U.prop
    have hs : Smooth (Spec.map (CommRingCat.ofHom (chartScalars f c.1.U))) := by
      rw [chartScalars_map]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs

/-- The quotient of the Adams algebra on the whole chart at the specified two precisions. -/
@[expose] def chartCoefficientQuotient (c : Presentations) (p : Precisions) :
    AllOrders.adams N (c.1.Variables c.2.len) k (c.1.kernel c.2.len) →+*
      (B).obj (op (op c), op p) :=
  let Y := (coefficientChart f N k).obj (op c, p)
  (Ideal.Quotient.mk ((G.I ^ (p.1 : ℕ)).map (sc Y.1))).comp
    (Ideal.Quotient.mk (N.factorialLevel k (c.1.ideal_le_kernel c.2.len) p.2))

/-- The degreewise reduction of the Adams algebra to the ordinary PD envelope. -/
@[expose] def chartPDReduction [Smooth f] (c : Presentations) :
    AllOrders.adams N (c.1.Variables c.2.len) k (c.1.kernel c.2.len) →+*
      (diagonalPD (etaleKernel f c)).object :=
  letI := (chartScalars f c.1.U).toAlgebra
  (Classical.choice ((coefficientPresentation f c).exists_reduction N k)).hom

/-- The scalar map on a completed PD ring induced by the zero-PD-base structure map. -/
@[expose] def completedPDScalars (c : Presentations) : A₀ →+* etalePDRing f c :=
  (pdSystem (diagonalPD (etaleKernel f c)).object.dividedPowers).of.comp
    (diagonalPD (etaleKernel f c)).structureMap.toRingHom

local notation:max "Ad[" c "]" => AllOrders.adams N
  (Chart.Variables (Prod.fst c) (SimplexCategory.len (Prod.snd c))) k
  (Chart.kernel (Prod.fst c) (SimplexCategory.len (Prod.snd c)))
local notation:max "πc[" c "," p "]" => CommRingCat.Hom.hom
  (NatTrans.app (completedCoefficientProjection f N k (op p)) (op (op c)))
local notation:max "pc(" n ")" => ((1, Nat.succPNat n) : Precisions)
local notation:max "Q[" c "," p "]" => chartCoefficientQuotient f N k c p
local notation:max "Fil[" c "]" => pdSystem (DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (diagonalPD (etaleKernel f c))))

section

private theorem ccu343_surj (c : Presentations) (p : Precisions) : Function.Surjective Q[c,p] :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

private theorem ccu343_ker (c : Presentations) (p : Precisions) :
    RingHom.ker Q[c,p] = (G.I ^ p.1.val).map (algebraMap A Ad[c]) ⊔
      N.factorialLevel k (c.1.ideal_le_kernel c.2.len) p.2 := by
  let D := levelFunctor f N k
  let i : Index f := (c, OrderDual.toDual p.2)
  let q := Ideal.Quotient.mk (N.factorialLevel k (c.1.ideal_le_kernel c.2.len) p.2)
  exact (congrArg (fun b : A →+* D.obj i =>
    RingHom.ker ((Ideal.Quotient.mk ((G.I ^ p.1.val).map b)).comp q))
      (Foundations.ChartSite.EtaleChart.scalars_whole D i)).trans
    (PartII.Chapter3.EffectivityUncompleted.truncationMk_ker N k c.1 c.2.len p.1 p.2)

private theorem ccu343_lower (c : Presentations) (p q : Precisions) (h : q.1 ≤ p.1) (l : q.2 ≤ p.2)
    (y : (E).obj (op (op c))) (x : Ad[c]) (hx : πc[c,p] y = Q[c,p] x) :
    πc[c,q] y = Q[c,q] x := by
  let D := (Functor.curry.obj (B)).obj (op (op c))
  let g : op p ⟶ op q := Quiver.Hom.op (homOfLE h, homOfLE l)
  exact (ConcreteCategory.congr_hom (limit.w D g) y).symm.trans
    ((congrArg (D.map g) hx).trans (congrArg Q[c,q] (Subtype.ext
      (RingHom.congr_fun (N.renameLocalization_id (σ := c.1.Variables c.2.len)) x.val))))

variable [Smooth f]

private def ccu343_red (c : Presentations) :
    letI := (chartScalars f c.1.U).toAlgebra
    (coefficientPresentation f c).Reduction N k :=
  letI := (chartScalars f c.1.U).toAlgebra
  Classical.choice ((coefficientPresentation f c).exists_reduction N k)

private theorem ccu343_factor (c : Presentations) (n : ℕ) :
    ∃ q : (B).obj (op (op c), op pc(n)) →+* (diagonalPD (etaleKernel f c)).object ⧸ (Fil[c]).level n,
      q.comp Q[c,pc(n)] = (Ideal.Quotient.mk ((Fil[c]).level n)).comp (chartPDReduction f N k c) := by
  let := (chartScalars f c.1.U).toAlgebra
  let ρ := ccu343_red f N k c
  let t := (Ideal.Quotient.mk ((Fil[c]).level n)).comp (chartPDReduction f N k c)
  have h : RingHom.ker Q[c,pc(n)] ≤ RingHom.ker t := by
    rw [ccu343_ker]
    have e : G.I ^ (pc(n)).1.val = G.I := pow_one _
    rw [e, sup_comm]
    refine le_trans (b := (coefficientPresentation f c).weighted N k (n+1) ⊔ G.I.map (algebraMap A Ad[c])) ?_ ?_
    · exact (congrArg (fun J : Ideal Ad[c] => J ⊔ G.I.map (algebraMap A Ad[c]))
        ((coefficientPresentation f c).weighted_eq_factorialLevel N k n.succPNat)).ge
    · intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (ρ.reduced_le_pd n hx)
  exact ⟨_, RingHom.liftOfSurjective_comp Q[c,pc(n)] (ccu343_surj f N k c _) ⟨t,h⟩⟩

private theorem ccu343_component (c : Presentations) :
    ∃ r : (E).obj (op (op c)) →+* etalePDRing f c,
      ∀ (n : ℕ) (y : (E).obj (op (op c))) (x : Ad[c]), πc[c,pc(n)] y = Q[c,pc(n)] x →
        (r y).val n = Ideal.Quotient.mk ((Fil[c]).level n) (chartPDReduction f N k c x) := by
  choose q hq using ccu343_factor f N k c
  let a := fun n => (q n).comp πc[c,pc(n)]
  have ha (n : ℕ) (y : (E).obj (op (op c))) (x : Ad[c]) (hx : πc[c,pc(n)] y = Q[c,pc(n)] x) :
      a n y = Ideal.Quotient.mk ((Fil[c]).level n) (chartPDReduction f N k c x) :=
    (congrArg (q n) hx).trans (RingHom.congr_fun (hq n) x)
  refine ⟨{ toFun := fun y => ⟨fun n => a n y, TauCeti.mem_ringTowerLimit.mpr fun n => ?_⟩
            map_zero' := Subtype.ext (funext fun n => map_zero (a n))
            map_one' := Subtype.ext (funext fun n => map_one (a n))
            map_add' := fun x y => Subtype.ext (funext fun n => map_add (a n) x y)
            map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (a n) x y) }, ha⟩
  obtain ⟨x,hx⟩ := ccu343_surj f N k c pc(n+1) (πc[c,pc(n+1)] y)
  have h := ccu343_lower f N k c pc(n+1) pc(n) le_rfl (Nat.le_succ _) y x hx.symm
  exact (congrArg (Ideal.Quotient.factor ((Fil[c]).anti (Nat.le_succ n)))
    (ha _ y x hx.symm)).trans (ha n y x h).symm

end

section
variable [Smooth f] {i j : Chart f × SimplexCategory}
open MvPolynomial in
private theorem ccu343_natural (g : i ⟶ j)
    (n : ℕ) (x : AllOrders.adams N (i.1.Variables i.2.len) k (i.1.kernel i.2.len))
    (y : etalePDRing f i) :
    letI := (chartScalars f i.1.U).toAlgebra
    letI := (chartScalars f j.1.U).toAlgebra
    y.val n = Ideal.Quotient.mk ((coefficientPresentation f i).pdLevels.level n)
        ((ccu343_red f N k i).hom x) →
    ((etalePDMap_exists f g).choose y).val n =
      Ideal.Quotient.mk ((coefficientPresentation f j).pdLevels.level n)
        ((ccu343_red f N k j).hom (N.adamsMap k (Chart.substitute g.1 g.2)
          (Chart.kernel_substitute g.1 g.2) x)) := by
  let := (chartScalars f i.1.U).toAlgebra
  let := (chartScalars f j.1.U).toAlgebra
  intro h
  let b : i.1.U.left.unop →ₐ[A ⧸ G.I] j.1.U.left.unop :=
    { g.1.base.left.unop.hom with commutes' := RingHom.congr_fun (chartScalars_comp f g.1.base) }
  let s : AllOrders.Substitution (coefficientPresentation f i) (coefficientPresentation f j) :=
    AllOrders.Substitution.rename b (Chart.substitute g.1 g.2) (fun _ => rfl)
  have hm : (etalePDMap_exists f g).choose = pdMap s.pdMap_isDPMorphism := by
    apply (etalePDMap_exists f g).choose_spec.unique
    refine ⟨s.pdMap,s.pdMap_isDPMorphism,fun a => ?_, fun v => ?_,rfl⟩
    · exact (RingHom.congr_fun s.pdMap_comp_algebraMap (C a)).trans
        (congrArg (coefficientPresentation f j).pdEnvelope.algebraMap.toRingHom (s.reducedHom_C a))
    · have hx : s.reducedHom (MvPolynomial.X v) = MvPolynomial.X (Chart.substitute g.1 g.2 v) := by
        simp only [AllOrders.Substitution.reducedHom, eval₂Hom_X', s,
          AllOrders.Substitution.rename, rename_X, map_X]
      exact (RingHom.congr_fun s.pdMap_comp_algebraMap (MvPolynomial.X v)).trans
        (congrArg (coefficientPresentation f j).pdEnvelope.algebraMap.toRingHom hx)
  rw [hm]
  exact (congrArg (Ideal.quotientMap _ s.pdMap (pd_le s.pdMap_isDPMorphism n)) h).trans
    (congrArg (Ideal.Quotient.mk _) (s.pdMap_comp_reduction N k
      (ccu343_red f N k i) (ccu343_red f N k j) x).symm)

end

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Reduction on the completed rings is
characterized at each positive factorial order by reduction of the Adams algebra modulo
`I`. At PD order `n+1` one may use factorial order `n+2` on the source. -/
theorem exists_completedCoefficientReduction [Smooth f] :
    ∃! ρ : E ⟶ PD, ∀ (c : Presentations) (n : ℕ),
      let p : Precisions := (1, (n + 1).succPNat)
      ∃ q : (B).obj (op (op c), op p) →+* etaleFactorialRing f (c, OrderDual.toDual n),
        q.comp (chartCoefficientQuotient f N k c p) =
          (Ideal.Quotient.mk ((pdSystem (diagonalPD (etaleKernel f c)).object.dividedPowers).level
            (n + 1))).comp (chartPDReduction f N k c) ∧
        (etaleFactorialProj f (c, OrderDual.toDual n)).comp (ρ.app (op (op c))).hom =
          q.comp ((completedCoefficientProjection f N k (op p)).app (op (op c))).hom := by
  choose r hr using ccu343_component f N k
  have hn {i j : Iₑᵒᵖ} (g : i ⟶ j) : (E).map g ≫ CommRingCat.ofHom (r j.unop.unop) =
      CommRingCat.ofHom (r i.unop.unop) ≫ (PD).map g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    apply Subtype.ext
    funext n
    let a := i.unop.unop
    let b := j.unop.unop
    let l := g.unop.unop
    obtain ⟨x,hx⟩ := ccu343_surj f N k a pc(n) (πc[a,pc(n)] y)
    let z := N.adamsMap k (Chart.substitute l.1 l.2) (Chart.kernel_substitute l.1 l.2) x
    have hz : πc[b,pc(n)] ((E).map g y) = Q[b,pc(n)] z :=
      (ConcreteCategory.congr_hom ((completedCoefficientProjection f N k (op pc(n))).naturality g)
        y).trans (congrArg (((LevelDiagrams).obj (op pc(n))).map g) hx.symm)
    exact (hr b n _ z hz).trans (ccu343_natural f N k l n x _ (hr a n y x hx.symm)).symm
  refine ⟨⟨fun i => CommRingCat.ofHom (r i.unop.unop), fun _ _ g => hn g⟩, ?_, ?_⟩
  · intro c n p
    obtain ⟨q,hq⟩ := ccu343_factor f N k c (n+1)
    refine ⟨q,hq,RingHom.ext fun y => ?_⟩
    obtain ⟨x,hx⟩ := ccu343_surj f N k c p (πc[c,p] y)
    exact (hr c (n+1) y x hx.symm).trans
      ((RingHom.congr_fun hq x).symm.trans (congrArg q hx))
  · intro τ hτ
    apply NatTrans.ext
    funext i
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    let c := i.unop.unop
    have hs (n : ℕ) : (τ.app i y).val (n+1) = (r c y).val (n+1) := by
      obtain ⟨q,hq,h⟩ := hτ c n
      obtain ⟨x,hx⟩ := ccu343_surj f N k c pc(n+1) (πc[c,pc(n+1)] y)
      exact (RingHom.congr_fun h y).trans ((congrArg q hx.symm).trans
        ((RingHom.congr_fun hq x).trans (hr c (n+1) y x hx.symm).symm))
    apply Subtype.ext
    funext n
    exact ((Fil[c]).compat (τ.app i y) (Nat.le_succ n)).symm.trans
      ((congrArg (Ideal.Quotient.factor ((Fil[c]).anti (Nat.le_succ n))) (hs n)).trans
        ((Fil[c]).compat (r c y) (Nat.le_succ n)))

/-- The reduction `E^a_c → D̂^a_c`, natural in changes of presentation and simplex positions. -/
@[expose] def completedCoefficientReduction [Smooth f] : E ⟶ PD :=
  (exists_completedCoefficientReduction f N k).exists.choose

/-- Projection of the completed reduction to a positive factorial quotient. -/
theorem completedCoefficientReduction_projection [Smooth f] (c : Presentations) (n : ℕ) :
    let p : Precisions := (1, (n + 1).succPNat)
    ∃ q : (B).obj (op (op c), op p) →+* etaleFactorialRing f (c, OrderDual.toDual n),
      q.comp (chartCoefficientQuotient f N k c p) =
        (Ideal.Quotient.mk ((pdSystem (diagonalPD (etaleKernel f c)).object.dividedPowers).level
          (n + 1))).comp (chartPDReduction f N k c) ∧
      (etaleFactorialProj f (c, OrderDual.toDual n)).comp
          ((completedCoefficientReduction f N k).app (op (op c))).hom =
        q.comp ((completedCoefficientProjection f N k (op p)).app (op (op c))).hom := by
  exact (exists_completedCoefficientReduction f N k).exists.choose_spec c n

/-- The original scalar action followed by quotienting at a finite coefficient precision. -/
@[expose] def crystalCoefficientScalars (i : (Site × Orders)ᵒᵖ) : A →+* (R).obj i :=
  (Ideal.Quotient.mk _).comp ((EtaleChart.scalarAction f N k).hom (op i.unop.1))

private theorem sw330_04_coefficientScalars_natural {i j : (Site × Orders)ᵒᵖ} (g : i ⟶ j) :
    ((R).map g).hom.comp (crystalCoefficientScalars f N k i) =
      crystalCoefficientScalars f N k j := by
  apply RingHom.ext
  intro a
  exact congrArg (Ideal.Quotient.mk _)
    (RingHom.congr_fun ((EtaleChart.scalarAction f N k).map g.unop.1.op) a)

/-- The compatible maps from the original base to the finite coefficient rings. -/
@[expose] def crystalCoefficientScalarMap : (Functor.const ((Site × Orders)ᵒᵖ)).obj
    (CommRingCat.of A) ⟶ R where
  app i := CommRingCat.ofHom (crystalCoefficientScalars f N k i)
  naturality {_ _} g := (Category.id_comp _).trans
    (CommRingCat.hom_ext (by exact (sw330_04_coefficientScalars_natural f N k g).symm))

/-- The original base ring acts on the limit of the whole-chart coefficient rings. -/
@[expose] def completedCoefficientScalars (c : Presentations) : A →+* (E).obj (op (op c)) :=
  let levels := Prod.sectR (op (op c)) Precisionsᵒᵖ ⋙
    (prodOpEquiv Iₑ Precisions).inverse ⋙ (coefficientChart f N k).op
  (limit.lift (levels ⋙ R)
    { pt := CommRingCat.of A
      π := Functor.whiskerLeft levels (crystalCoefficientScalarMap f N k) }).hom

section

private theorem ccu343_scalar_level (c : Presentations) (p : Precisions) (a : A) :
    πc[c,p] (completedCoefficientScalars f N k c a) = Q[c,p] (algebraMap A Ad[c] a) := by
  let levels := Prod.sectR (op (op c)) Precisionsᵒᵖ ⋙
    (prodOpEquiv Iₑ Precisions).inverse ⋙ (coefficientChart f N k).op
  let s : Cone (levels ⋙ R) :=
    { pt := CommRingCat.of A
      π := Functor.whiskerLeft levels (crystalCoefficientScalarMap f N k) }
  let D := levelFunctor f N k
  let i : Index f := (c, OrderDual.toDual p.2)
  let b := Foundations.ChartSite.EtaleChart.scalars D (.whole D i)
  exact (ConcreteCategory.congr_hom (limit.lift_π s (op p)) a).trans
    (congrArg (Ideal.Quotient.mk ((G.I ^ p.1.val).map b))
      (RingHom.congr_fun (Foundations.ChartSite.EtaleChart.scalars_whole D i) a))

private theorem ccu343_coordinate [Smooth f] (c : Presentations) (n : ℕ)
    (y : (E).obj (op (op c))) (x : Ad[c]) (hx : πc[c,pc(n+1)] y = Q[c,pc(n+1)] x) :
    ((completedCoefficientReduction f N k).app (op (op c)) y).val (n+1) =
      Ideal.Quotient.mk ((Fil[c]).level (n+1)) (chartPDReduction f N k c x) := by
  obtain ⟨q,hq,h⟩ := completedCoefficientReduction_projection f N k c n
  exact (RingHom.congr_fun h y).trans ((congrArg q hx).trans (RingHom.congr_fun hq x))

private theorem ccu343_ext (c : Presentations) {x y : etalePDRing f c}
    (h : ∀ n : ℕ, x.val (n+1) = y.val (n+1)) : x = y := by
  apply Subtype.ext
  funext n
  exact ((Fil[c]).compat x (Nat.le_succ n)).symm.trans
    ((congrArg (Ideal.Quotient.factor ((Fil[c]).anti (Nat.le_succ n))) (h n)).trans
      ((Fil[c]).compat y (Nat.le_succ n)))

end

/-- The completed chart reduction restricts to the quotient map on base scalars. -/
theorem completedCoefficientReduction_scalars [Smooth f] (c : Presentations) :
    ((completedCoefficientReduction f N k).app (op (op c))).hom.comp
      (completedCoefficientScalars f N k c) =
    (completedPDScalars f c).comp (Ideal.Quotient.mk G.I) := by
  let := (chartScalars f c.1.U).toAlgebra
  apply RingHom.ext
  intro a
  refine ccu343_ext f c fun n => ?_
  exact (ccu343_coordinate f N k c n _ _ (ccu343_scalar_level f N k c pc(n+1) a)).trans
    (congrArg (Ideal.Quotient.mk ((Fil[c]).level (n+1)))
      ((ccu343_red f N k c).hom_algebraMap N k a))

local notation "q₀" => Ideal.Quotient.mk G.I
local notation "S₀" => DerivedCategory.singleFunctor (ModuleCat A) 0
local notation "S₁" => DerivedCategory.singleFunctor (ModuleCat A₀) 0
local notation "val[" M "," c "]" => PresheafOfModules.obj (completedModuleSystem f N k M) (op (op c))
local notation "fromA[" c "]" => ModuleCat.restrictScalars (completedCoefficientScalars f N k c)
local notation "fromA₀[" c "]" => ModuleCat.restrictScalars (completedPDScalars f c)
local notation "red[" c "]" => CommRingCat.Hom.hom
  (NatTrans.app (completedCoefficientReduction f N k) (op (op c)))

/-- The derived reduction of the completed chart module over the original base, in `D(A₀)`. -/
@[expose] def completedModuleDerivedFibre (M : F) (c : Presentations) : DerivedCategory (ModuleCat.{u} A₀) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q₀).functor.obj
    ((S₀).obj ((fromA[c]).obj (val[M,c])))

/-- The ordinary scalar extension of the completed chart module to the completed PD envelope. -/
@[expose] def completedModulePDFibre [Smooth f] (M : F) (c : Presentations) :
    ModuleCat.{u} (etalePDRing f c) :=
  (ModuleCat.extendScalars (red[c])).obj (val[M,c])

/-- The ordinary tensor comparison sends the generator `1 ⊗ x` to `1 ⊗ x` via the
commutative square of base and chart reductions. -/
@[expose] def completedModuleTensorMap [Smooth f] (M : F) (c : Presentations) :
    (ModuleCat.extendScalars q₀).obj ((fromA[c]).obj (val[M,c])) ⟶
      (fromA₀[c]).obj (completedModulePDFibre f N k M c) :=
  let V := val[M,c]
  let W := completedModulePDFibre f N k M c
  let eq := completedCoefficientReduction_scalars f N k c
  ((ModuleCat.extendRestrictScalarsAdj q₀).homEquiv _ _).symm
    ((fromA[c]).map ((ModuleCat.extendRestrictScalarsAdj (red[c])).unit.app V) ≫
      ((ModuleCat.restrictScalarsComp (completedCoefficientScalars f N k c) (red[c])).symm ≪≫
        ModuleCat.restrictScalarsComp' q₀ (completedPDScalars f c) _ eq).hom.app W)

/-- The comparison of (II.3.4.1.1), formed by the derived-to-ordinary comparison and
extension along the natural reduction of the chart ring. -/
@[expose] def completedModuleFibreMap [Smooth f] (M : F) (c : Presentations) :
    completedModuleDerivedFibre f N k M c ⟶ (S₁).obj
      ((fromA₀[c]).obj (completedModulePDFibre f N k M c)) :=
  let V := (fromA[c]).obj (val[M,c])
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj V) ≫
    DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
      (ModuleCat.extendScalars q₀) (.up ℤ) 0).hom.app V) ≫
    (S₁).map (completedModuleTensorMap f N k M c)

section
variable {B₁ : Type u} [CommRing B₁]
local notation "d(" n ")" => OrderDual.toDual (n : ℕ)

-- Compare a limiting cone with compatible residues by the first isomorphism
-- theorem at each stage. Record the effect on every representative.
private theorem ccu343_limit (T : Masullo.System B₁)
    (D : ℕᵒᵈ ⥤ CommRingCat.{u}) (c : Cone D) (hc : IsLimit c)
    (q : ∀ n : ℕ, B₁ →+* D.obj d(n))
    (hs : ∀ n, Function.Surjective (q n))
    (hk : ∀ n, T.level n = RingHom.ker (q n))
    (hw : ∀ {n m : ℕ} (g : d(n) ⟶ d(m)) (x : B₁), D.map g (q n x) = q m x) :
    ∃ e : c.pt ≃+* T.limit, ∀ (n : ℕ) (y : c.pt) (x : B₁),
      c.π.app d(n) y = q n x → (e y).val n = Ideal.Quotient.mk (T.level n) x := by
  let a (n : ℕ) : (B₁ ⧸ T.level n) ≃+* D.obj d(n) :=
    (Ideal.quotEquivOfEq (hk n)).trans (RingHom.quotientKerEquivOfSurjective (hs n))
  have w {n m : ℕ} (g : d(n) ⟶ d(m)) (z : B₁ ⧸ T.level n) :
      D.map g (a n z) = a m (Ideal.Quotient.factor (T.anti (leOfHom g)) z) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hw g x
  let p (n : ℕ) := (a n).symm.toRingHom.comp (c.π.app d(n)).hom
  have hp (n : ℕ) (x : c.pt) : a n (p n x) = c.π.app d(n) x := (a n).apply_symm_apply _
  let r : c.pt →+* T.limit := {
    toFun := fun x => ⟨fun n => p n x, TauCeti.mem_ringTowerLimit.mpr fun n => by
      apply (a n).injective
      let g : d(n+1) ⟶ d(n) := homOfLE (Nat.le_succ n)
      exact (w g _).symm.trans ((congrArg (D.map g) (hp _ x)).trans
        ((ConcreteCategory.congr_hom (c.w g) x).trans (hp _ x).symm))⟩
    map_zero' := Subtype.ext (funext fun n => map_zero (p n))
    map_one' := Subtype.ext (funext fun n => map_one (p n))
    map_add' := fun x y => Subtype.ext (funext fun n => map_add (p n) x y)
    map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (p n) x y)
    }
  let l (n : ℕ) : T.limit →+* D.obj d(n) :=
    (a n).toRingHom.comp ((Pi.evalRingHom _ n).comp T.limit.subtype)
  let s : Cone D := {
    pt := CommRingCat.of T.limit
    π := { app := fun n => CommRingCat.ofHom (l (OrderDual.ofDual n))
           naturality := fun {i j} g => by
             apply CommRingCat.hom_ext
             apply RingHom.ext
             intro x
             exact ((w g (x.val _)).trans (congrArg (a _) (T.compat x (leOfHom g)))).symm } }
  have hl (n : ℕ) (x : T.limit) : p n (hc.lift s x) = x.val n :=
    (a n).injective ((hp n _).trans (ConcreteCategory.congr_hom (hc.fac s d(n)) x))
  have hi : CommRingCat.ofHom r ≫ hc.lift s = 𝟙 c.pt := by
    apply hc.hom_ext
    intro n
    rw [Category.assoc, hc.fac]
    exact CommRingCat.hom_ext (RingHom.ext (hp (OrderDual.ofDual n)))
  refine ⟨RingEquiv.ofBijective r ⟨Function.LeftInverse.injective
    (g := fun x => hc.lift s x) (fun x => ConcreteCategory.congr_hom hi x),
    fun x => ⟨hc.lift s x, Subtype.ext (funext fun n => hl n x)⟩⟩, ?_⟩
  intro n y x h
  exact (a n).injective ((hp n y).trans h)

end

section
variable {B₁ : Type u} [CommRing B₁] [Algebra A B₁]

-- For fixed k, take the cofinal path (n+1,k+n) through the two precisions.
private def ccu343_diag (T : Masullo.System B₁) (I : Ideal A) (k : ℕ+) : Masullo.System B₁ where
  level n := T.level n ⊔ (I ^ (k.val + n)).map (algebraMap A B₁)
  anti := fun _ _ h => sup_le_sup (T.anti h)
    (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_left h _)))

-- A colon estimate for T survives the addition of the coefficient powers.
-- Subtract the I^(k+n) part before dividing by the generator of I^k.
private theorem ccu343_diagHyp (T : Masullo.System B₁) (I : Ideal A) (k : ℕ+)
    (h : FactorialLimit.ReductionHypotheses T (I ^ k.val)) :
    FactorialLimit.ReductionHypotheses (ccu343_diag T I k) (I ^ k.val) := by
  rcases h with h | ⟨x,hx,hI,hc⟩
  · exact Or.inl h
  refine Or.inr ⟨x,hx,hI,fun n => ?_⟩
  obtain ⟨m,hm,hdiv⟩ := hc n
  refine ⟨k.val + m, by omega, fun y hy => ?_⟩
  obtain ⟨z,hz,t,ht,he⟩ := Submodule.mem_sup.mp hy
  have ht' : t ∈ Ideal.span {algebraMap A B₁ x} *
      (I ^ (k.val + n)).map (algebraMap A B₁) := by
    have H : t ∈ (I ^ (k.val + (k.val + n))).map (algebraMap A B₁) :=
      Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_left (Nat.add_le_add_left hm _) _)) ht
    rwa [pow_add I k.val, hI, Ideal.map_mul, Ideal.map_span, Set.image_singleton] at H
  obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp ht'
  apply Submodule.mem_sup.mpr
  refine ⟨y - v, hdiv _ ?_, v, hv, sub_add_cancel _ _⟩
  rw [mul_sub, ← he, add_sub_cancel_right]
  exact T.anti (by omega : m ≤ k.val + m) hz


end

section

local notation "diag(" n ")" => ((Subtype.mk (1 + n) (Nat.add_pos_left Nat.one_pos n), Nat.succPNat n) : Precisions)
private def ccu343_path : ℕᵒᵈ ⥤ Precisionsᵒᵖ where
  obj n := op diag(OrderDual.ofDual n)
  map g := Quiver.Hom.op (homOfLE (Nat.add_le_add_left (leOfHom g) 1),
    homOfLE (Nat.succ_le_succ (leOfHom g)))

private theorem ccu343_initial : ccu343_path.Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro a
    let x := a.unop.1.val
    let y := a.unop.2.val
    exact ⟨OrderDual.toDual (x+y), ⟨Quiver.Hom.op (homOfLE (show x ≤ 1+(x+y) by omega),
      homOfLE (show y ≤ x+y+1 by omega))⟩⟩
  · exact fun {_ c} _ _ => ⟨c, 𝟙 _, Quiver.Hom.unop_inj (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩

private theorem ccu343_equiv [Smooth f] (c : Presentations) :
    letI := (chartScalars f c.1.U).toAlgebra
    let T : Masullo.System Ad[c] := ccu343_diag ((coefficientPresentation f c).system N k) G.I 1
    letI := FactorialLimit.limitAlgebra T A
    letI := (completedCoefficientScalars f N k c).toAlgebra
    ∃ e : (E).obj (op (op c)) ≃ₐ[A] T.limit, ∀ n (y : (E).obj (op (op c))) (x : Ad[c]),
      πc[c,diag(n)] y = Q[c,diag(n)] x → (e y).val n = Ideal.Quotient.mk (T.level n) x := by
  let := (chartScalars f c.1.U).toAlgebra
  let T : Masullo.System Ad[c] := ccu343_diag ((coefficientPresentation f c).system N k) G.I 1
  let := FactorialLimit.limitAlgebra T A
  let := (completedCoefficientScalars f N k c).toAlgebra
  let D := (Functor.curry.obj (B)).obj (op (op c))
  have := ccu343_initial
  let h := (Functor.Initial.isLimitWhiskerEquiv ccu343_path (limit.cone D)).symm (limit.isLimit D)
  let q := fun n => Q[c,diag(n)]
  have hk (n) : T.level n = RingHom.ker (q n) :=
    (congrArg (fun J : Ideal Ad[c] => J ⊔ (G.I ^ (1+n)).map (algebraMap A Ad[c]))
      ((coefficientPresentation f c).weighted_eq_factorialLevel N k n.succPNat)).trans
        ((sup_comm _ _).trans (ccu343_ker f N k c diag(n)).symm)
  have hw {n m : ℕ} (g : OrderDual.toDual n ⟶ OrderDual.toDual m) (x : Ad[c]) :
      (ccu343_path ⋙ D).map g (q n x) = q m x :=
    congrArg (q m) (Subtype.ext
      (RingHom.congr_fun (N.renameLocalization_id (σ := c.1.Variables c.2.len)) x.val))
  obtain ⟨e,he⟩ := ccu343_limit T (ccu343_path ⋙ D) _ h q
    (fun n => ccu343_surj f N k c diag(n)) hk hw
  let a : (E).obj (op (op c)) →ₐ[A] T.limit :=
    { e.toRingHom with commutes' := fun z => Subtype.ext (funext fun n =>
        he n _ _ (ccu343_scalar_level f N k c diag(n) z)) }
  exact ⟨AlgEquiv.ofBijective a e.bijective, he⟩

private theorem ccu343_hyp {S : Type u} [CommRing S] [Algebra A S] (T : Masullo.System S)
    (I : Ideal A) (h : FactorialLimit.ReductionHypotheses T I) :
    FactorialLimit.ReductionHypotheses (ccu343_diag T I 1) I := by
  have e : I ^ (1 : ℕ+).val = I := pow_one _
  have hh := ccu343_diagHyp T I 1
  rw [e] at hh
  exact hh h

end

section
universe v w
private theorem ccu343_iso_app_of_sum_of_retractions {K : Type v} [Category.{w} K] [Preadditive K]
    {L : Type*} [Category L] [Preadditive L]
    {F₁ F₁' : K ⥤ L} [F₁.Additive] [F₁'.Additive] (τ : F₁ ⟶ F₁')
    {ι : Type*} [Fintype ι] {P : K} (D : ι → K)
    (p : ∀ l, P ⟶ D l) (i : ∀ l, D l ⟶ P)
    (h : ∑ l, p l ≫ i l = 𝟙 P) [∀ l, IsIso (τ.app (D l))] : IsIso (τ.app P) := by
  let g (l : ι) := F₁'.map (p l) ≫ inv (τ.app (D l)) ≫ F₁.map (i l)
  refine ⟨⟨∑ l, g l, ?_, ?_⟩⟩
  · calc
      τ.app P ≫ ∑ l, g l = ∑ l, F₁.map (p l ≫ i l) := by
        rw [Preadditive.comp_sum]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [g]
        rw [← Category.assoc, ← τ.naturality (p l), Category.assoc,
          IsIso.hom_inv_id_assoc, ← F₁.map_comp]
      _ = 𝟙 _ := by rw [← F₁.map_sum, h, F₁.map_id]
  · calc
      (∑ l, g l) ≫ τ.app P = ∑ l, F₁'.map (p l ≫ i l) := by
        rw [Preadditive.sum_comp]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [g]
        rw [Category.assoc, Category.assoc, τ.naturality (i l),
          IsIso.inv_hom_id_assoc, ← F₁'.map_comp]
      _ = 𝟙 _ := by rw [← F₁'.map_sum, h, F₁'.map_id]

private theorem ccu343_iso_app_projective_of_iso_regular
    {B₁ : Type u} [CommRing B₁] {L : Type*} [Category L] [Preadditive L]
    {F₁ F₁' : ModuleCat.{u} B₁ ⥤ L} [F₁.Additive] [F₁'.Additive] (τ : F₁ ⟶ F₁')
    (P : ModuleCat.{u} B₁) [Module.Finite B₁ P] [Module.Projective B₁ P]
    [IsIso (τ.app (ModuleCat.of B₁ B₁))] : IsIso (τ.app P) := by
  classical
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective B₁ P
  let U := ModuleCat.of B₁ (Fin n → B₁)
  let proj (j : Fin n) : U ⟶ ModuleCat.of B₁ B₁ := ModuleCat.ofHom (LinearMap.proj j)
  let incl (j : Fin n) : ModuleCat.of B₁ B₁ ⟶ U :=
    ModuleCat.ofHom (LinearMap.single B₁ (fun _ : Fin n => B₁) j)
  have hu : ∑ j, proj j ≫ incl j = 𝟙 U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id,
      LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply, proj, incl]
    exact LinearMap.sum_single_apply (fun _ : Fin n => B₁) x
  let _ : IsIso (τ.app U) := ccu343_iso_app_of_sum_of_retractions τ (fun _ => ModuleCat.of B₁ B₁) proj incl hu
  have hh : (∑ _ : Unit, ModuleCat.ofHom i ≫ ModuleCat.ofHom p) = 𝟙 P := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact ModuleCat.hom_ext hi
  exact ccu343_iso_app_of_sum_of_retractions τ (fun _ : Unit => U) (fun _ => ModuleCat.ofHom i)
    (fun _ => ModuleCat.ofHom p) hh

private def ccu343_restrict_regular_iso (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] :
    (ModuleCat.restrictScalars (algebraMap S T)).obj (ModuleCat.of T T) ≅ ModuleCat.of S T :=
  (AddEquiv.toLinearEquiv
    (M := ↑((ModuleCat.restrictScalars (algebraMap S T)).obj (ModuleCat.of T T))) (M₂ := T)
    (by rfl) (fun s x => (Algebra.smul_def s (show T from x)).symm)).toModuleIso

private theorem ccu343_extend_scalars_additive {S T : Type u} [CommRing S] [CommRing T] (p : S →+* T) :
    (ModuleCat.extendScalars.{u,u,u} p).Additive := by
  constructor
  intro U V f g
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  show (ModuleCat.extendScalars p).map (f + g) ((1 : T) ⊗ₜ[S,p] x) =
    (ModuleCat.extendScalars p).map f ((1 : T) ⊗ₜ[S,p] x) +
      (ModuleCat.extendScalars p).map g ((1 : T) ⊗ₜ[S,p] x)
  rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul,
    ModuleCat.ExtendScalars.map_tmul]
  let _ : Module S T := Module.compHom T p
  exact TensorProduct.tmul_add (1 : T) (f x) (g x)

open CochainComplex.DerivedExtensionScalars

private theorem ccu343_discrete {S : Type u} [CommRing S] (T : Masullo.System S)
    [Algebra A S] (I : Ideal A) (h : FactorialLimit.ReductionHypotheses T I)
    {L : Type u} [CommRing L] (i : A →+* L)
    (e : letI := FactorialLimit.limitAlgebra T A
         letI := i.toAlgebra
         L ≃ₐ[A] T.limit)
    (P : ModuleCat.{u} L) (hp : finiteProjective L P) :
    let q := Ideal.Quotient.mk I
    let V := (ModuleCat.restrictScalars i).obj P
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj V) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars q) (.up ℤ) 0).hom.app V)) := by
  let := FactorialLimit.limitAlgebra T A
  let := i.toAlgebra
  let q := Ideal.Quotient.mk I
  let W := totalDerivedExtensionScalars.{u,u,0} q
  let U := ModuleCat.restrictScalars.{u} i
  let C := CochainComplex.singleFunctor (ModuleCat.{u} A) 0
  let D := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let D' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ I)) 0
  let V := ModuleCat.extendScalars.{u,u,u} q
  let τ : D ⋙ W.functor ⟶ V ⋙ D' :=
    Functor.whiskerLeft C W.comparison ≫ Functor.whiskerRight
      (HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).hom DerivedCategory.Q
  let a : U.obj (ModuleCat.of L L) ≅ ModuleCat.of A T.limit :=
    ccu343_restrict_regular_iso A L ≪≫ e.toLinearEquiv.toModuleIso
  have ht : IsIso (τ.app (ModuleCat.of A T.limit)) :=
    IsIso.comp_isIso' (FactorialLimit.derived_discrete T I h)
      (DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).app
        (ModuleCat.of A T.limit))).isIso_hom
  have h₀ : IsIso (τ.app (U.obj (ModuleCat.of L L))) := IsIso.of_isIso_fac_right
    (τ.naturality a.hom).symm
  let := W.additive
  let := ccu343_extend_scalars_additive q
  let t := Functor.whiskerLeft U τ
  have : IsIso (t.app (ModuleCat.of L L)) := h₀
  obtain ⟨_,_⟩ := hp
  exact ccu343_iso_app_projective_of_iso_regular t P

end

section
private theorem ccu343_first [Smooth f] (hc : G.IsICrystalline) (M : F) (c : Presentations) :
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj ((fromA[c]).obj (val[M,c]))) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars q₀) (.up ℤ) 0).hom.app ((fromA[c]).obj (val[M,c])))) := by
  let := (chartScalars f c.1.U).toAlgebra
  obtain ⟨e,_⟩ := ccu343_equiv f N k c
  exact ccu343_discrete _ G.I (ccu343_hyp _ G.I (ccu343_red f N k c).completedHypotheses)
    (completedCoefficientScalars f N k c) e (val[M,c])
    ((completedModuleSystem_cartesian f N k hc M).1 (op (op c)))

end

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Clause 1. At every completed affine étale
presentation and in every simplex degree, the derived special fibre has cohomology
concentrated in degree zero. -/
theorem completedCrystal_derivedFibre_concentrated [Smooth f] (hc : G.IsICrystalline)
    (M : F) (c : Presentations) (j : ℤ) (hj : j ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A₀) j).obj
      (completedModuleDerivedFibre f N k M c)) := by
  let V := (fromA[c]).obj (val[M,c])
  let W := (ModuleCat.extendScalars q₀).obj V
  let i := (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars q₀)
    (.up ℤ) 0).app V
  let t := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    q₀).comparison.app ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj V)
  let e : completedModuleDerivedFibre f N k M c ≅ (S₁).obj W :=
    @asIso _ _ _ _ (t ≫ DerivedCategory.Q.map i.hom) (ccu343_first f N k hc M c)
  refine IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ)
    0 W j hj) ?_
  exact ((DerivedCategory.homologyFunctor _ j).mapIso e).trans
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A₀) j).app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A₀) 0).obj W))

section
variable {B₁ : Type u} [CommRing B₁] [Algebra A B₁]
private theorem ccu343_reduce (T : Masullo.System B₁) (I : Ideal A)
    (h : FactorialLimit.ReductionHypotheses T I)
    {E₁ : Type u} [CommRing E₁] [Algebra A E₁]
    (e : letI := FactorialLimit.limitAlgebra (ccu343_diag T I 1) A
         E₁ ≃ₐ[A] (ccu343_diag T I 1).limit) :
    ∃ a : (E₁ ⧸ I.map (algebraMap A E₁)) ≃+*
        (T.addIdeal (I.map (algebraMap A B₁))).limit,
      ∀ (n : ℕ) (y : E₁) (x : B₁), (e y).val n = Ideal.Quotient.mk _ x →
        (a (Ideal.Quotient.mk _ y)).val n = Ideal.Quotient.mk _ x := by
  let S := ccu343_diag T I 1
  let L := I.map (algebraMap A B₁)
  let := FactorialLimit.limitAlgebra S A
  let := FactorialLimit.reducedAlgebra S I
  have he : I.map (algebraMap A S.limit) =
      (I.map (algebraMap A E₁)).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_map, RingHom.ext (f := e.toRingEquiv.toRingHom.comp (algebraMap A E₁))
      (g := algebraMap A S.limit) e.commutes]
  let b := (Ideal.quotientEquiv _ _ e.toRingEquiv he).trans
    (FactorialLimit.quotientEquiv S I (ccu343_hyp T I h)).toRingEquiv
  have eq (n : ℕ) : (S.addIdeal L).level n = (T.addIdeal L).level n := by
    change T.level n ⊔ (I ^ (1 + n)).map (algebraMap A B₁) ⊔ L = T.level n ⊔ L
    have hl : (I ^ (1 + n)).map (algebraMap A B₁) ≤ L :=
      Ideal.map_mono (Ideal.pow_le_self (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos n)))
    rw [sup_assoc, sup_eq_right.mpr hl]
  let d := (S.addIdeal L).cofinal (T.addIdeal L) id id monotone_id monotone_id
    (fun n => (eq n).le) (fun n => (eq n).ge) (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨b.trans d, fun n y x hx => ?_⟩
  have hb : (b (Ideal.Quotient.mk _ y)).val n = Ideal.Quotient.mk _ x := by
    exact (FactorialLimit.quotientEquiv_apply S I (ccu343_hyp T I h) (e y) n).trans
      ((congrArg (Ideal.Quotient.factor (show S.level n ≤ S.level n ⊔ L from le_sup_left)) hx).trans
        (Ideal.Quotient.factor_mk _ _))
  exact congrArg (Ideal.quotientMap _ (RingHom.id B₁) (show (S.addIdeal L).level n ≤
    ((T.addIdeal L).level n).comap (RingHom.id B₁) from (eq n).le)) hb

end

section

local notation "diag(" n ")" => ((Subtype.mk (1 + n) (Nat.add_pos_left Nat.one_pos n), Nat.succPNat n) : Precisions)

private theorem ccu343_quotient [Smooth f] (hc : G.IsICrystalline) (c : Presentations) :
    let i := completedCoefficientScalars f N k c
    ∃ a : ((E).obj (op (op c)) ⧸ G.I.map i) ≃+* etalePDRing f c,
      ∀ y, a (Ideal.Quotient.mk _ y) = red[c] y := by
  let := (chartScalars f c.1.U).toAlgebra
  let := (completedCoefficientScalars f N k c).toAlgebra
  let ρ := ccu343_red f N k c
  let T := (coefficientPresentation f c).system N k
  let := FactorialLimit.reducedAlgebra T G.I
  let := (coefficientPresentation f c).pdLimitAlgebra
  obtain ⟨e,he⟩ := ccu343_equiv f N k c
  obtain ⟨a,ha⟩ := ccu343_reduce T G.I ρ.completedHypotheses e
  refine ⟨a.trans (ρ.reducedEquiv hc).toRingEquiv, fun y => ccu343_ext f c fun n => ?_⟩
  obtain ⟨x,hx⟩ := ccu343_surj f N k c diag(n+1) (πc[c,diag(n+1)] y)
  have h := ccu343_lower f N k c diag(n+1) pc(n+1) (show (1 : ℕ+) ≤ _ from one_le) le_rfl y x hx.symm
  exact (ρ.reducedEquiv_val hc (a (Ideal.Quotient.mk _ y)) (n+1)).trans
    ((congrArg (Ideal.quotientMap _ ρ.hom (ρ.reduced_le_pd (n+1)))
      (ha (n+1) y x (he _ y x hx.symm))).trans (ccu343_coordinate f N k c n y x h).symm)

private theorem ccu343_square_map {A₁ A₂ B₁ B₂ : Type u}
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    (i : A₁ →+* B₁) (q : A₁ →+* A₂) (p : B₁ →+* B₂) (j : A₂ →+* B₂)
    (h : p.comp i = j.comp q) :
    ∃ κ : ModuleCat.restrictScalars.{u} i ⋙ ModuleCat.extendScalars q ⟶
        ModuleCat.extendScalars p ⋙ ModuleCat.restrictScalars j,
      ∀ (M : ModuleCat.{u} B₁) (x : M),
        κ.app M ((1 : A₂) ⊗ₜ[A₁,q] (x : (ModuleCat.restrictScalars i).obj M)) =
          ((1 : B₂) ⊗ₜ[B₁,p] x : (ModuleCat.extendScalars p).obj M) := by
  let V := ModuleCat.restrictScalars.{u} i
  let W := ModuleCat.extendScalars.{u,u,u} p ⋙ ModuleCat.restrictScalars j
  let s : ModuleCat.restrictScalars.{u} p ⋙ V ≅
      ModuleCat.restrictScalars j ⋙ ModuleCat.restrictScalars q :=
    (ModuleCat.restrictScalarsComp i p).symm ≪≫ ModuleCat.restrictScalarsComp' q j _ h
  let adj := (ModuleCat.extendRestrictScalarsAdj q).whiskerRight (ModuleCat.{u} B₁)
  let η : V ⟶ W ⋙ ModuleCat.restrictScalars q :=
    Functor.whiskerRight (ModuleCat.extendRestrictScalarsAdj p).unit V ≫
      Functor.whiskerLeft (ModuleCat.extendScalars p) s.hom
  let κ := (adj.homEquiv V W).symm η
  refine ⟨κ, fun M x => ?_⟩
  have hh := (adj.homEquiv V W).apply_symm_apply η
  rw [Adjunction.homEquiv_unit] at hh
  have hm := NatTrans.congr_app hh M
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) x

private theorem ccu343_tensor {L D : Type u} [CommRing L] [CommRing D]
    (I : Ideal A) (i : A →+* L) (p : L →+* D) (j : (A ⧸ I) →+* D)
    (h : p.comp i = j.comp (Ideal.Quotient.mk I))
    (a : (L ⧸ I.map i) ≃+* D) (ha : ∀ y, a (Ideal.Quotient.mk _ y) = p y)
    (M : ModuleCat.{u} L) (hf : finiteProjective L M) :
    let q := Ideal.Quotient.mk I
    let V := ModuleCat.restrictScalars.{u} i
    let W := (ModuleCat.extendScalars p).obj M
    IsIso (((ModuleCat.extendRestrictScalarsAdj q).homEquiv (V.obj M)
      ((ModuleCat.restrictScalars j).obj W)).symm
      (V.map ((ModuleCat.extendRestrictScalarsAdj p).unit.app M) ≫
        ((ModuleCat.restrictScalarsComp i p).symm ≪≫
          ModuleCat.restrictScalarsComp' q j _ h).hom.app W)) := by
  let q := Ideal.Quotient.mk I
  let := i.toAlgebra
  let := j.toAlgebra
  let b : (L ⧸ I.map (algebraMap A L)) ≃ₐ[A ⧸ I] D :=
    AlgEquiv.ofCommutes a fun z => by
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (ha (i x)).trans (RingHom.congr_fun h x)
  let d := Algebra.TensorProduct.quotIdealMapEquivQuotTensor L I
  let e := d.symm.trans b
  obtain ⟨κ,hκ⟩ := ccu343_square_map i q p j h
  let U := ModuleCat.of L L
  let eP : (ModuleCat.extendScalars p).obj U ≅ ModuleCat.of D D :=
    let _ := p.toAlgebra
    (TensorProduct.AlgebraTensorModule.rid L D D).toModuleIso
  let eD := (ModuleCat.restrictScalars j).mapIso eP ≪≫ ccu343_restrict_regular_iso (A ⧸ I) D
  let eA := ccu343_restrict_regular_iso A L
  let k : (ModuleCat.extendScalars q).obj (ModuleCat.of A L) ≅ ModuleCat.of (A ⧸ I) D :=
    e.toLinearEquiv.toModuleIso
  have hk : κ.app U ≫ eD.hom = (ModuleCat.extendScalars q).map eA.hom ≫ k.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have he : e (1 ⊗ₜ[A] (x : L)) = p x :=
      (congrArg b (d.symm_apply_apply (Ideal.Quotient.mk _ x))).trans (ha x)
    exact (congrArg eD.hom (hκ U x)).trans ((mul_one (p x)).trans he.symm)
  have hU : IsIso (κ.app U) := IsIso.of_isIso_fac_right hk
  let := ccu343_extend_scalars_additive q
  let := ccu343_extend_scalars_additive p
  obtain ⟨_,_⟩ := hf
  have hm := ccu343_iso_app_projective_of_iso_regular κ M
  let V := ModuleCat.restrictScalars.{u} i
  let W := (ModuleCat.extendScalars p).obj M
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} q
  have eq : adj.homEquiv (V.obj M) ((ModuleCat.restrictScalars j).obj W) (κ.app M) =
      V.map ((ModuleCat.extendRestrictScalarsAdj p).unit.app M) ≫
        ((ModuleCat.restrictScalarsComp i p).symm ≪≫
          ModuleCat.restrictScalarsComp' q j _ h).hom.app W :=
    ModuleCat.hom_ext (LinearMap.ext (fun x => hκ M x))
  exact (congrArg IsIso ((adj.homEquiv _ _).symm_apply_eq.mpr eq.symm)).mpr hm

end

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Clause 2. The comparison to ordinary scalar
extension to the factorially completed PD envelope, placed in degree zero, is an isomorphism. -/
theorem completedCrystal_derivedFibre_isIso [Smooth f] (hc : G.IsICrystalline)
    (M : F) (c : Presentations) :
    IsIso (completedModuleFibreMap f N k M c) := by
  obtain ⟨a,ha⟩ := ccu343_quotient f N k hc c
  have ht : IsIso (completedModuleTensorMap f N k M c) :=
    ccu343_tensor G.I (completedCoefficientScalars f N k c) (red[c]) (completedPDScalars f c)
      (completedCoefficientReduction_scalars f N k c) a ha (val[M,c])
      ((completedModuleSystem_cartesian f N k hc M).1 (op (op c)))
  exact (congrArg IsIso (Category.assoc _ _ _)).mp
    (IsIso.comp_isIso' (ccu343_first f N k hc M c)
      ((S₁).map_isIso (completedModuleTensorMap f N k M c)))

/-- The reduced modules with the stratification induced by base change of the completed crystal. -/
@[expose] def completedCrystal_reducedStratification [Smooth f] (hc : G.IsICrystalline) (M : F) :
    EtaleStratified N f :=
  (AdicComparison.changeSystem (𝟭 Iₑᵒᵖ) (completedCoefficientReduction f N k)).obj
    ⟨completedModuleSystem f N k M, completedModuleSystem_cartesian f N k hc M⟩

/-- The reduced stratification has the ordinary PD special fibre of clause 2 at every chart. -/
theorem completedCrystal_reducedStratification_obj [Smooth f] (hc : G.IsICrystalline)
    (M : F) (c : Presentations) :
    (completedCrystal_reducedStratification f N k hc M).obj.obj (op (op c)) =
      completedModulePDFibre f N k M c := by rfl

local notation "Envelope" c:arg => diagonalPD (etaleKernel f c)
local notation "chartEval" c:arg => MvPolynomial.eval₂Hom (chartScalars f (Chart.U (Prod.fst c)))
  (fun v : Chart.Variables (Prod.fst c) (SimplexCategory.len (Prod.snd c)) =>
    Subtype.val (Prod.snd v))

/-- Evaluation on the trivial thickening kills the first divided power ideal. -/
theorem exists_etalePDAugmentation (c : Presentations) :
    ∃ e : (Envelope c).object →+* c.1.U.left.unop,
      e.comp (Envelope c).algebraMap.toRingHom = chartEval c ∧
        (pdSystem (Envelope c).object.dividedPowers).level 1 ≤ RingHom.ker e := by
  let T := botDPRing c.1.U.left.unop
  obtain ⟨e, he, hd⟩ := AllOrders.envelopeHom_exists (Envelope c) T (chartEval c)
    (Ideal.map_le_iff_le_comap.mpr le_rfl) (AllOrders.isDPMorphism_botDPRing T _)
  refine ⟨e, he, ?_⟩
  have h : (Envelope c).object.ideal ≤ RingHom.ker e := by
    intro x hx
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp (hd.1 (Ideal.mem_map_of_mem e hx)))
  have hlevel : (pdSystem (Envelope c).object.dividedPowers).level 1 = (Envelope c).object.ideal := by
    change ((1 : ℕ).factorial : (Envelope c).object) •
      (Envelope c).object.dividedPowers.pdFiltration 1 = _
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
  exact hlevel.le.trans h

/-- The map from the completed PD envelope to the trivial thickening of the chart. -/
@[expose] def completedPDAugmentation (c : Presentations) :
    etalePDRing f c →+* c.1.U.left.unop :=
  let h := exists_etalePDAugmentation f c
  let Fpd := pdSystem (Envelope c).object.dividedPowers
  (Ideal.Quotient.lift (Fpd.level 1) h.choose h.choose_spec.2).comp
    (etaleFactorialProj f (c, 0))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Clause 3. Evaluation on the trivial
thickenings and differentiation of the reduced stratification give the finite locally free
module with its integrable, PD quasi-nilpotent connection over the original residue ring. -/
theorem completedCrystal_specialFibre_connection [Smooth f] (hc : G.IsICrystalline) (M : F) :
    let D := adicCharts _ (completedCrystalSpace_isICrystalline N f hc)
    let T := completedCrystal_reducedStratification f N k hc M
    let L := (etaleEvaluation f N D hc).obj T
    Nonempty (TaylorIdentification D L.sheaf ((toCompleted N f).obj L).conn
      ((etaleToOpen N f D).obj T).obj) ∧
    ∀ c : Presentations,
      Nonempty (((ModuleCat.extendScalars (completedPDAugmentation f c)).obj
        (T.obj.obj (op (op c)))) ≅
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso c.1.U.left.unop).inv.hom).obj
          (((Scheme.Modules.pullback c.1.U.hom).obj L.sheaf).val.obj (op ⊤))) := by sorry

end Reduction

section Witness

-- Adapt the affine quotient sheaf argument of CoefficientComparisonUncompleted
-- to the site scalar maps used by crystalCoefficientRings.
section

private theorem ccu343_pushout {R₁ S T : CommRingCat.{u}} (f : R₁ ⟶ S) (I : Ideal R₁)
    (q : S ⟶ T) (hs : Function.Surjective q.hom) (hk : RingHom.ker q.hom = I.map f.hom) :
    ∃ p : CommRingCat.of (R₁ ⧸ I) ⟶ T, IsPushout f (CommRingCat.ofHom (Ideal.Quotient.mk I)) q p := by
  let a := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have h : I ≤ RingHom.ker (q.hom.comp f.hom) := by
    rw [← RingHom.comap_ker, hk]
    exact Ideal.le_comap_map
  let p := CommRingCat.ofHom (Ideal.Quotient.lift I (q.hom.comp f.hom) (fun _ hx => h hx))
  have hw : f ≫ q = a ≫ p := rfl
  refine ⟨p, IsPushout.mk' hw (fun _ _ _ e _ => CommRingCat.hom_ext (RingHom.ext fun x => ?_)) ?_⟩
  · obtain ⟨y,rfl⟩ := hs x
    exact ConcreteCategory.congr_hom e y
  intro E₁ b c w
  have hl : RingHom.ker q.hom ≤ RingHom.ker b.hom := by
    rw [hk, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (ConcreteCategory.congr_hom w x).trans
      ((congrArg c.hom (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero c.hom))
  obtain ⟨s,hs'⟩ := hs.hasRightInverse
  let d := CommRingCat.ofHom (q.hom.liftOfRightInverse s hs' ⟨b.hom,hl⟩)
  have hd : q ≫ d = b := CommRingCat.hom_ext (RingHom.liftOfRightInverse_comp _ _ _ _)
  refine ⟨d, hd, CommRingCat.hom_ext (RingHom.ext fun x => ?_)⟩
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  have he : a ≫ p ≫ d = a ≫ c := by rw [← Category.assoc, ← hw, Category.assoc, hd, w]
  exact ConcreteCategory.congr_hom he y

private theorem ccu343_smallEtale_forget_continuous (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) := by
  have : RepresentablyFlat (Scheme.Etale.forget S) := flat_of_preservesFiniteLimits _
  apply Functor.isContinuous_iff_coverPreserving.mpr
  let : Category.{u} (MorphismProperty.Over @Etale ⊤ S) :=
    inferInstanceAs (Category S.Etale)
  have : MorphismProperty.IsStableUnderComposition (C := Scheme.{u}) @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have := Scheme.locallyCoverDense_of_le (P := @Etale) S le_rfl
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Full :=
    inferInstanceAs (Scheme.Etale.forget S).Full
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Faithful :=
    inferInstanceAs (Scheme.Etale.forget S).Faithful
  exact Functor.coverPreserving_restrictedTopology
    (MorphismProperty.Over.forget @Etale ⊤ S) (S.overGrothendieckTopology @Etale)

private theorem ccu343_ulift_int_ringHom_ext {B₁ : Type u} [CommRing B₁] (φ ψ : ULift.{u} ℤ →+* B₁) :
    φ = ψ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := ULift.ringEquiv.symm.surjective x
  exact RingHom.congr_fun (Subsingleton.elim (φ.comp ULift.ringEquiv.symm.toRingHom)
    (ψ.comp ULift.ringEquiv.symm.toRingHom)) x

private def ccu343_affineLinePoints (B₁ : CommRingCat.{u}) :
    (Spec B₁ ⟶ Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) ≃ B₁ :=
  Spec.homEquiv.trans
    { toFun := fun f => f.hom Polynomial.X
      invFun := fun a => CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((Int.castRingHom B₁).comp ULift.ringEquiv.toRingHom) a)
      left_inv := fun _ => CommRingCat.hom_ext
        (Polynomial.ringHom_ext' (ccu343_ulift_int_ringHom_ext _ _) (Polynomial.eval₂_X _ _))
      right_inv := fun _ => Polynomial.eval₂_X _ _ }

private theorem ccu343_affineLinePoints_natural {B₁ C : CommRingCat.{u}} (f : B₁ ⟶ C)
    (g : Spec B₁ ⟶ Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) :
    ccu343_affineLinePoints C (Spec.map f ≫ g) = f (ccu343_affineLinePoints B₁ g) := by
  change (Spec.preimage (Spec.map f ≫ g)).hom Polynomial.X =
    f.hom ((Spec.preimage g).hom Polynomial.X)
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

variable {R₁ : CommRingCat.{u}} (I : Ideal R₁)
  (Q : (Spec R₁).AffineEtaleᵒᵖ ⥤ CommRingCat.{u}) (q : affineEtaleRings (Spec R₁) ⟶ Q)

-- Spec of a quotient on the affine étale site is a base change of
-- the closed immersion on the whole chart.
private theorem ccu343_pullback (W : (Spec R₁).AffineEtaleᵒᵖ)
    (hs : Function.Surjective (q.app W).hom)
    (hk : RingHom.ker (q.app W).hom = I.map (Spec.preimage W.unop.hom).hom) :
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∃ e : Spec (Q.obj W) ≅ pullback W.unop.hom j,
      e.hom ≫ pullback.fst _ _ = Spec.map (q.app W) := by
  obtain ⟨p,hp⟩ := ccu343_pushout (Spec.preimage W.unop.hom) I (q.app W) hs hk
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ hp
  rw [Spec.map_preimage] at h
  exact ⟨h.isoPullback, h.isoPullback_hom_fst⟩

-- Pull back the representable sheaf of affine-line points along the
-- closed immersion, then restrict it to the affine étale basis.
private theorem ccu343_affineSheaf (hs : ∀ W, Function.Surjective (q.app W).hom)
    (hk : ∀ W, RingHom.ker (q.app W).hom = I.map (Spec.preimage W.unop.hom).hom) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology (Spec R₁)) (Q ⋙ forget CommRingCat) := by
  have h : Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology := by
    apply Precoverage.toGrothendieck_mono
    exact Scheme.precoverage_mono (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
      fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  have : Scheme.etaleTopology.{u}.Subcanonical := .of_le h
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have := ccu343_smallEtale_forget_continuous (Spec R₁)
  let L := Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))
  have hL : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj L) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have h₁ := (Over.forget (Spec (CommRingCat.of (R₁ ⧸ I)))).op_comp_isSheaf_of_isSheaf_type
    (Scheme.etaleTopology.over _) hL
  have h₂ := (Over.pullback j).op_comp_isSheaf_of_isSheaf_type
    (Scheme.etaleTopology.over (Spec R₁)) h₁
  have h₃ := (Scheme.Etale.forget (Spec R₁)).op_comp_isSheaf_of_isSheaf_type
    (Spec R₁).smallEtaleTopology h₂
  have h₄ := (Scheme.AffineEtale.Spec (Spec R₁)).op_comp_isSheaf_of_isSheaf_type
    (Scheme.AffineEtale.topology (Spec R₁)) h₃
  choose e he using fun W => ccu343_pullback I Q q W (hs W) (hk W)
  refine Presieve.isSheaf_iso _ (NatIso.ofComponents (fun W =>
    ((Iso.homCongr (e W).symm (Iso.refl L)).trans (ccu343_affineLinePoints (Q.obj W))).toIso) ?_) h₄
  intro U V g
  let t : pullback V.unop.hom j ⟶ pullback U.unop.hom j :=
    ((Over.pullback j).map ((Scheme.Etale.forget _).map
      ((Scheme.AffineEtale.Spec _).map g.unop))).left
  have ht : t ≫ pullback.fst U.unop.hom j =
      pullback.fst V.unop.hom j ≫ Spec.map g.unop.left.unop := pullback.lift_fst _ _ _
  have hn : (e V).hom ≫ t = Spec.map (Q.map g) ≫ (e U).hom := by
    apply (cancel_mono (pullback.fst U.unop.hom j)).mp
    have hn' := (Spec.map_comp ((affineEtaleRings (Spec R₁)).map g) (q.app V)).symm.trans
      ((congrArg Spec.map (q.naturality g)).trans (Spec.map_comp (q.app U) (Q.map g)))
    refine (Category.assoc (e V).hom t (pullback.fst U.unop.hom j)).trans ?_
    refine (congrArg ((e V).hom ≫ ·) ht).trans ?_
    refine (Category.assoc (e V).hom (pullback.fst V.unop.hom j)
      (Spec.map g.unop.left.unop)).symm.trans ?_
    refine (congrArg (· ≫ Spec.map g.unop.left.unop) (he V)).trans ?_
    exact hn'.trans ((congrArg (Spec.map (Q.map g) ≫ ·) (he U).symm).trans
      (Category.assoc _ _ _).symm)
  ext (x : pullback U.unop.hom j ⟶ L)
  change ccu343_affineLinePoints _ ((e V).hom ≫ (t ≫ x) ≫ 𝟙 L) =
    Q.map g (ccu343_affineLinePoints _ ((e U).hom ≫ x ≫ 𝟙 L))
  rw [Category.comp_id, Category.comp_id]
  exact (congrArg (ccu343_affineLinePoints (Q.obj V))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) hn).trans (Category.assoc _ _ _)))).trans
      (ccu343_affineLinePoints_natural _ _)

end


/-- The pointwise quotient structure rings are a sheaf at each coefficient power. -/
theorem coefficientUnit_isSheaf (m : Orders) :
    Presheaf.IsSheaf (EtaleChart.topology f N k)
      ((Prod.sectL Site m).op ⋙ (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).presheaf) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  apply EtaleChart.isSheaf_of_atIndex
  intro i
  let V := EtaleChart.atIndex N k i
  let S := (levelFunctor f N k).obj i
  let D := CommRingCat.of S
  let Q := V.op ⋙ (Prod.sectL Site m).op ⋙ R
  let J := (G.I ^ m.val).map (algebraMap A S)
  let K (W : (Spec D).AffineEtaleᵒᵖ) := (G.I ^ m.val).map (sc (V.obj W.unop))
  let q : affineEtaleRings (Spec D) ⟶ Q :=
    { app := fun W => CommRingCat.ofHom (Ideal.Quotient.mk (K W))
      naturality := fun _ _ _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl) }
  refine ccu343_affineSheaf (R₁ := D) J Q q (fun W => Ideal.Quotient.mk_surjective (I := K W)) ?_
  intro W
  have h : RingHom.ker (Ideal.Quotient.mk (K W)) = K W := Ideal.mk_ker
  exact h.trans (Ideal.map_map _ _).symm

/-- The structure sheaves modulo the powers of the base ideal give the rank-one completed crystal. -/
@[expose] def completedCoefficientUnit : F :=
  ⟨PresheafOfModules.unit _, finiteCartesian_unit R, coefficientUnit_isSheaf f N k⟩

section
open PartII.Chapter3.EffectivityUncompleted AdicComparison
attribute [local instance] finiteCartesian_isMonoidal

private theorem ccu343_unit_limit (T : Precisionsᵒᵖ ⥤ CommRingCat.{u}) :
    let M := PresheafOfModules.unit (T ⋙ forget₂ _ RingCat)
    ∃ e : ModuleCat.of (limit T : CommRingCat.{u}) (limit T : CommRingCat.{u}) ≅
        (limitModules T).obj M,
      ∀ (i : Precisionsᵒᵖ) (x : (limit T : CommRingCat.{u})),
        limitProjection T M i (e.hom x) = limit.π T i x := by
  intro M
  let D := (limitAction T).presheaf.obj M
  let a := Types.isLimitEquivSections (isLimitOfPreserves (forget CommRingCat) (limit.isLimit T))
  let b := Types.isLimitEquivSections (isLimitOfPreserves
    (forget (ModuleCat (limit T : CommRingCat.{u}))) (limit.isLimit D))
  let e : (limit T : CommRingCat.{u}) ≃ (limitModules T).obj M := a.trans b.symm
  have h (i) (x : (limit T : CommRingCat.{u})) :
      limitProjection T M i (e x) = limit.π T i x :=
    congrArg (fun z : (T ⋙ forget CommRingCat).sections => z.val i) (b.apply_symm_apply (a x))
  let l : (limit T : CommRingCat.{u}) ≃ₗ[(limit T : CommRingCat.{u})] (limitModules T).obj M :=
    { e with
      map_add' := fun x y => b.injective (Subtype.ext (funext fun i =>
        (h i (x+y)).trans ((map_add (limit.π T i).hom x y).trans
          ((congrArg₂ (· + ·) (h i x).symm (h i y).symm).trans
            (map_add (limitProjection T M i).hom (e x) (e y)).symm))))
      map_smul' := fun r x => b.injective (Subtype.ext (funext fun i =>
        (h i (r*x)).trans ((map_mul (limit.π T i).hom r x).trans
          ((congrArg (limit.π T i r * ·) (h i x).symm).trans
            ((limitProjection T M i).hom.map_smul r (e x)).symm)))) }
  exact ⟨l.toModuleIso,h⟩

local notation "UnitC" => completedCoefficientUnit f N k
local notation "UnitM" => completedModuleSystem f N k (UnitC)
local notation "T[" i "]" => Functor.obj (Functor.curry.obj (B)) i

private theorem ccu343_unit_system :
    Nonempty (PresheafOfModules.unit (E ⋙ forget₂ _ RingCat) ≅ UnitM) := by
  choose e he using fun i : Iₑᵒᵖ => ccu343_unit_limit T[i]
  refine ⟨PresheafOfModules.isoMk (M₁ := PresheafOfModules.unit (E ⋙ forget₂ _ RingCat))
    (M₂ := UnitM) e ?_⟩
  intro i j g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let D := completedModuleTower f N k (UnitC)
  let V := D ⋙ PresheafOfModules.evaluation (E ⋙ forget₂ _ RingCat) j
  apply (Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat ((E).obj j)))
    (limit.isLimit V))).injective
  apply Subtype.ext
  funext p
  refine (he j p ((E).map g x)).trans ?_
  refine (ConcreteCategory.congr_hom ((completedCoefficientProjection f N k p).naturality g) x).trans ?_
  exact (congrArg (((LevelDiagrams).obj p).map g) (he i p x).symm).trans
    (PresheafOfModules.naturality_apply ((PresheafOfModules.limitCone D).π.app p) g
      ((e i).hom x)).symm

private def ccu343_unit {C : Type*} [Category* C] (S : Cᵒᵖ ⥤ CommRingCat.{u}) :
    ObjectProperty.FullSubcategory (FiniteCartesian S) :=
  ⟨PresheafOfModules.unit _, finiteCartesian_unit _⟩

variable [Smooth f]
private theorem ccu343_unit_reduced (hc : G.IsICrystalline) :
    Nonempty ((ccu343_unit (etaleCompletedPD f) : EtaleStratified N f) ≅
      completedCrystal_reducedStratification f N k hc (UnitC)) := by
  let H := changeSystem (𝟭 Iₑᵒᵖ) («R» := E) (W := etaleCompletedPD f) (completedCoefficientReduction f N k)
  let e : ccu343_unit (E) ≅
      ⟨UnitM, completedModuleSystem_cartesian f N k hc (UnitC)⟩ :=
    ObjectProperty.isoMk _ (ccu343_unit_system f N k).some
  exact ⟨changeSystemUnit (𝟭 Iₑᵒᵖ) («R» := E) (W := etaleCompletedPD f) (completedCoefficientReduction f N k) ≪≫ H.mapIso e⟩

private theorem ccu343_unitEvaluation (D : AdicCharts (completedCrystalSpace N f))
    (hc : G.IsICrystalline) :
    Nonempty ((etaleEvaluation f N D hc).obj (ccu343_unit (etaleCompletedPD f)) ≅
      (fromCompleted N f).obj (TaylorModel.unit D)) := by
  let F₁ := uncompletedTaylorModel N f hc D
  let R₁ := (adicFirst (completedCrystalSpace N f)).op.op ⋙ D.rings
  let e : ccu343_unit R₁ ≅ (etaleToOpen N f D).obj (ccu343_unit (etaleCompletedPD f)) :=
    changeSystemUnit (openSimplex f N).op.op («R» := etaleCompletedPD f) (W := R₁)
      (openPDComparison f N D).inv
  let b : ccu343_unit R₁ ≅ F₁.equivalence.functor.obj (TaylorModel.unit D) :=
    ObjectProperty.isoMk _ F₁.unitIso
  exact ⟨(fromCompleted N f).mapIso (F₁.equivalence.inverse.mapIso (e.symm ≪≫ b) ≪≫
    (F₁.equivalence.unitIso.app (TaylorModel.unit D)).symm)⟩

private theorem ccu343_transport {P Q : UncompletedTaylorBundle N f} (e : P ≅ Q)
    (a : GlobalCris.Chart (uncompletedSituation f)) (x : a.sections Q.sheaf)
    (h : Q.conn.nabla a x ≠ 0) : ∃ y : a.sections P.sheaf, P.conn.nabla a y ≠ 0 := by
  let y := e.inv.val.val.app (op a.U.1) x
  have hy : e.hom.val.val.app (op a.U.1) y = x :=
    ConcreteCategory.congr_hom (congrArg (fun t : Q ⟶ Q => t.val.val.app (op a.U.1))
      e.inv_hom_id) x
  refine ⟨y, fun he => h ?_⟩
  have hh := e.hom.property a y
  dsimp only at hh
  rw [he, map_zero] at hh
  exact (congrArg (Q.conn.nabla a) hy.symm).trans hh.symm

private theorem ccu343_nonzero (hc : G.IsICrystalline)
    (D : AdicCharts (completedCrystalSpace N f))
    (a : GlobalCris.Chart (uncompletedSituation f)) (r : a.base.R)
    (h : ((fromCompleted N f).obj (TaylorModel.unit D)).conn.nabla a r ≠ 0) :
    let D' := adicCharts _ (completedCrystalSpace_isICrystalline N f hc)
    let L := (etaleEvaluation f N D' hc).obj (completedCrystal_reducedStratification f N k hc (UnitC))
    ∃ x : a.sections L.sheaf, L.conn.nabla a x ≠ 0 := by
  intro D' L
  let V := etaleEvaluation f N D' hc
  let e := V.mapIso (ccu343_unit_reduced f N k hc).some.symm ≪≫ (ccu343_unitEvaluation f N D' hc).some
  refine ccu343_transport f N e a r ?_
  rw [uncompletedUnit_nabla] at h ⊢
  exact h

private theorem ccu343_values (hc : G.IsICrystalline) (c : Presentations)
    [Nontrivial c.1.U.left.unop] :
    Nontrivial ((E).obj (op (op c))) ∧
    (∃ x : (UnitM).obj (op (op c)), x ≠ 0) ∧
    (∃ x : completedModulePDFibre f N k (UnitC) c, x ≠ 0) := by
  let i := op (op c)
  have hd : Nontrivial (etalePDRing f c) := (completedPDAugmentation f c).domain_nontrivial
  have : Nontrivial ((etaleCompletedPD f).obj i) := hd
  have hl : Nontrivial ((E).obj i) :=
    ((completedCoefficientReduction f N k).app i).hom.domain_nontrivial
  let e := (ccu343_unit_system f N k).some
  let t := (ccu343_unit_reduced f N k hc).some
  refine ⟨hl, ⟨e.hom.app i (1 : (E).obj i), fun h => ?_⟩,
    ⟨t.hom.hom.app i (1 : etalePDRing f c), fun h => ?_⟩⟩
  · exact (one_ne_zero : (1 : (E).obj i) ≠ 0) ((ConcreteCategory.congr_hom
      (congrArg (fun g => PresheafOfModules.Hom.app g i) e.hom_inv_id) (1 : (E).obj i)).symm.trans
        ((congrArg (e.inv.app i) h).trans (map_zero (e.inv.app i).hom)))
  · exact (one_ne_zero : (1 : etalePDRing f c) ≠ 0) ((ConcreteCategory.congr_hom
      (congrArg (fun g => PresheafOfModules.Hom.app g.hom i) t.hom_inv_id)
        (1 : etalePDRing f c)).symm.trans
        ((congrArg (t.inv.hom.app i) h).trans (map_zero (t.inv.hom.app i).hom)))

end

open Polynomial in
/-- Joint witness on the affine line over the residue of the cyclotomic prism. The base ideal is
nonzero, the base is genuinely uncompleted, and the chart and its reduced rank-one module
have nonzero values. -/
theorem completedCrystal_cyclotomicWitness (choice : AllOrders.Choice) :
    ∃ G : AllOrders.Prism (Polynomial ℤ),
      (∀ n, G.J n = Ideal.span {cyclotomic n ℤ}) ∧ G.I = Ideal.span {Polynomial.X - 1} ∧
      G.I ≠ ⊥ ∧ ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      ∃ (N : AllOrders.Normalized G) (hc : G.IsICrystalline)
        (e : (Polynomial ℤ ⧸ G.I) ≃+* ℤ),
      let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
        Spec.map e.toCommRingCatIso.hom
      ∃ hg : Smooth g,
        letI := hg
        ∃ c : Chart g, c.U = Foundations.ChartSite.AffineEtale.whole (CommRingCat.of (Polynomial ℤ)) ∧
          let M := completedCoefficientUnit g N choice
          let i := (c, SimplexCategory.mk 1)
          Nontrivial ((completedCoefficientRings g N choice).obj (op (op i))) ∧
          (∃ x : (completedModuleSystem g N choice M).obj (op (op i)), x ≠ 0) ∧
          (∃ x : completedModulePDFibre g N choice M i, x ≠ 0) ∧
          IsIso (completedModuleFibreMap g N choice M i) ∧
          let D := adicCharts _ (completedCrystalSpace_isICrystalline N g hc)
          let L := (etaleEvaluation g N D hc).obj (completedCrystal_reducedStratification g N choice hc M)
          ∃ (a : GlobalCris.Chart (uncompletedSituation g)) (r : a.sections L.sheaf), L.conn.nabla a r ≠ 0 := by
  obtain ⟨G,hJ,_,hI,hi,N,hc,e,_,hg,_,D,_,_,_,a,_,_,r,hr⟩ := uncompleted_taylorBridge_witness
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
    Spec.map e.toCommRingCatIso.hom
  have hne : G.I ≠ ⊥ := by
    intro h
    rw [hI, Ideal.span_singleton_eq_bot] at h
    exact Polynomial.X_sub_C_ne_zero (1 : ℤ) (by rw [map_one]; exact h)
  obtain ⟨c,hc'⟩ := exists_chart (f := g) (Foundations.ChartSite.AffineEtale.whole
    (CommRingCat.of (Polynomial ℤ)))
  have : Nontrivial c.U.left.unop := by rw [hc']; exact inferInstanceAs (Nontrivial (Polynomial ℤ))
  let i := (c, SimplexCategory.mk 1)
  obtain ⟨hb,hm,hp⟩ := ccu343_values g N choice hc i
  exact ⟨G,hJ,hI,hne,hi,N,hc,e,hg,c,hc',hb,hm,hp,
    completedCrystal_derivedFibre_isIso g N choice hc _ i,
    a,ccu343_nonzero g N choice hc D a r hr⟩

end Witness

end Masullo.ADIV.CompletionBridge
