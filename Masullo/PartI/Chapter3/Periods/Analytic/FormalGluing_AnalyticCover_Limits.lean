module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Levels
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Fibre products of towers on the pro-étale site

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.10. Let `T` be a tower of finite étale
surjections on the analytic étale site.

* `proLimit`: the object `proTower T` is the limit of the levels of `T` on the pro-étale site, also
  after a shift of the tower (`shiftLimit`).
* `isPullback_of_levels`: a limit of fibre products along a fixed morphism is a fibre product.
* `pullback_covers`: the base change of a finite étale surjection to an object of the pro-étale site
  is a covering in `ProEtale.analyticTopology`, one of the maps generating the topology, and it is
  surjective on points.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AnalyticSite
open KummerCircle

section Levels
universe v u v' u'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J] {F G : J ⥤ C}
  {c : Cone F} {d : Cone G} {X Y : C} {b : Y ⟶ X}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If every level of a tower is a fibre product along a
fixed morphism `b`, the limit of the tower is a fibre product along `b`. -/
theorem isPullback_of_levels (hc : IsLimit c) (hd : IsLimit d) (α : ∀ j, G.obj j ⟶ F.obj j)
    (u : ∀ j, F.obj j ⟶ X) (v : ∀ j, G.obj j ⟶ Y)
    (hα : ∀ {i j : J} (f : i ⟶ j), G.map f ≫ α j = α i ≫ F.map f)
    (hv : ∀ {i j : J} (f : i ⟶ j), G.map f ≫ v j = v i)
    (hsq : ∀ j, IsPullback (α j) (v j) (u j) b) {q : d.pt ⟶ c.pt} {u₀ : c.pt ⟶ X} {v₀ : d.pt ⟶ Y}
    (hq : ∀ j, q ≫ c.π.app j = d.π.app j ≫ α j) (hu₀ : ∀ j, c.π.app j ≫ u j = u₀)
    (hv₀ : ∀ j, d.π.app j ≫ v j = v₀) [Nonempty J] : IsPullback q v₀ u₀ b := by
  let j₀ : J := Classical.arbitrary J
  have w : q ≫ u₀ = v₀ ≫ b := by
    rw [← hu₀ j₀, ← hv₀ j₀, ← Category.assoc, hq, Category.assoc, Category.assoc, (hsq j₀).w]
  refine ⟨⟨w⟩, ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  have e (j : J) : (s.fst ≫ c.π.app j) ≫ u j = s.snd ≫ b := by
    rw [Category.assoc, hu₀, s.condition]
  let l (j : J) : s.pt ⟶ G.obj j := (hsq j).lift _ _ (e j)
  have l₁ (j : J) : l j ≫ α j = s.fst ≫ c.π.app j := (hsq j).lift_fst _ _ _
  have l₂ (j : J) : l j ≫ v j = s.snd := (hsq j).lift_snd _ _ _
  let t : Cone G :=
    { pt := s.pt
      π :=
        { app := l
          naturality i j f := by
            refine (Category.id_comp _).trans ((hsq j).hom_ext ?_ ?_)
            · rw [l₁, Category.assoc, hα, ← Category.assoc, l₁, Category.assoc, c.w]
            · rw [l₂, Category.assoc, hv, l₂] } }
  have ht (j : J) : hd.lift t ≫ d.π.app j = l j := hd.fac t j
  have f₁ : hd.lift t ≫ q = s.fst := hc.hom_ext fun j ↦ by
    rw [Category.assoc, hq, ← Category.assoc, ht, l₁]
  have f₂ : hd.lift t ≫ v₀ = s.snd := by rw [← hv₀ j₀, ← Category.assoc, ht, l₂]
  refine ⟨hd.lift t, f₁, f₂, fun {m} hm hn ↦ hd.hom_ext fun j ↦ (hsq j).hom_ext ?_ ?_⟩
  · change m ≫ q = _ at hm
    rw [ht, l₁, Category.assoc, ← hq, ← Category.assoc, hm]
  · change m ≫ v₀ = _ at hn
    rw [ht, l₂, Category.assoc, hv₀, hn]

end Levels

section Towers
variable {X : AdicSpace.{0}}

/-- The projections from the limit of a tower to its levels. -/
@[expose] def proCone (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f)) :
    Cone (T ⋙ ν_X X hX) where
  pt := proTower hX T hT
  π :=
    { app n := proLeg hX T hT n.unop
      naturality _ _ f := (Category.id_comp _).trans
        (proLeg_step hX T hT (leOfHom f.unop)).symm }

/-- A cone in the pro-étale site, as a cone of pro-objects. -/
private def proStage (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (s : Cone (T ⋙ ν_X X hX)) : Cone (T ⋙ constPro (AnalyticEtale X)) where
  pt := s.pt.obj
  π :=
    { app j := (s.π.app j).hom
      naturality _ _ f := congrArg (fun k ↦ (objects (analyticData X hX)).ι.map k)
        (s.π.naturality f) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The object of the pro-étale site defined by a tower
is the limit of the levels. -/
def proLimit (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f)) :
    IsLimit (proCone hX T hT) where
  lift s := ObjectProperty.homMk ((towerStages T).lim.lift (proStage hX T s))
  fac s j := (objects (analyticData X hX)).ι.map_injective
    ((towerStages T).lim.fac (proStage hX T s) j)
  uniq s f h := (objects (analyticData X hX)).ι.map_injective
    ((towerStages T).lim.uniq (proStage hX T s) f.hom fun j ↦
      congrArg (fun k ↦ (objects (analyticData X hX)).ι.map k) (h j))

/-- The shift of the index of a tower. -/
@[expose] def shift (m : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (Monotone.functor (f := fun n : ℕ ↦ m + n) fun _ _ h ↦ Nat.add_le_add_left h m).op

instance shift_initial (m : ℕ) : (shift m).Initial := by
  have : (Monotone.functor (f := fun n : ℕ ↦ m + n) fun _ _ h ↦ Nat.add_le_add_left h m).Final :=
    (Monotone.final_functor_iff _).mpr fun n ↦ ⟨n, Nat.le_add_left n m⟩
  exact Functor.initial_op_of_final _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The object defined by a tower is the limit of the
levels from `m` on. -/
def shiftLimit (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f)) (m : ℕ) :
    IsLimit ((proCone hX T hT).whisker (shift m)) :=
  (Functor.Initial.isLimitWhiskerEquiv (shift m) _).symm (proLimit hX T hT)

theorem proTower_ext (hX : X.IsLocallyNoetherianAnalytic) {T : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    {U : AnalyticProEtale X hX} {f g : U ⟶ proTower hX T hT}
    (h : ∀ n : ℕ, f ≫ proLeg hX T hT n = g ≫ proLeg hX T hT n) : f = g :=
  (proLimit hX T hT).hom_ext fun n ↦ h n.unop

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism of the limits of two towers given by
compatible morphisms of the levels. -/
def proMap (hX : X.IsLocallyNoetherianAnalytic) {T : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    {T' : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT' : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T'.map f))
    (α : T ⟶ T') : proTower hX T hT ⟶ proTower hX T' hT' :=
  (proLimit hX T' hT').lift
    ((Cone.postcompose (Functor.whiskerRight α (ν_X X hX))).obj (proCone hX T hT))

@[reassoc]
theorem proMap_leg (hX : X.IsLocallyNoetherianAnalytic) {T : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    {T' : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT' : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T'.map f))
    (α : T ⟶ T') (n : ℕ) : proMap hX hT hT' α ≫ proLeg hX T' hT' n =
      proLeg hX T hT n ≫ (ν_X X hX).map (α.app (op n)) :=
  (proLimit hX T' hT').fac _ (op n)

theorem proMap_id (hX : X.IsLocallyNoetherianAnalytic) {T : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f)) :
    proMap hX hT hT (𝟙 T) = 𝟙 (proTower hX T hT) :=
  proTower_ext hX hT fun n ↦ (proMap_leg hX hT hT (𝟙 T) n).trans
    ((congrArg (proLeg hX T hT n ≫ ·) ((ν_X X hX).map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

theorem proMap_comp (hX : X.IsLocallyNoetherianAnalytic) {T : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    {T' : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT' : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T'.map f))
    {T'' : ℕᵒᵖ ⥤ AnalyticEtale X}
    (hT'' : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T''.map f)) (α : T ⟶ T')
    (β : T' ⟶ T'') :
    proMap hX hT hT' α ≫ proMap hX hT' hT'' β = proMap hX hT hT'' (α ≫ β) :=
  proTower_ext hX hT'' fun n ↦ by
    rw [Category.assoc, proMap_leg, proMap_leg_assoc, proMap_leg, ← Functor.map_comp]
    rfl

end Towers

section Family
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C) {V W : C} {b : W ⟶ V}
  {P U : (objects S).FullSubcategory} {q : P ⟶ U} {v : P ⟶ (ν S).obj W} {u : U ⟶ (ν S).obj V}

private theorem family_of_isPullback (G : FibreProducts S) (hb : S.transition b)
    (h : IsPullback q v u ((ν S).map b)) :
    arrows S q ∧ Function.Surjective ((proPoints S).map q) := by
  let f : (ν S).obj W ⟶ (ν S).obj V := (ν S).map b
  have hf : arrows S f :=
    (arrows_iff S G.closure f).mpr (const_isProEtale S (S.finite_le _ hb.1))
  obtain ⟨hP, hs⟩ := arrows_pullback S G.closure f u hf
  let P' : (objects S).FullSubcategory := ⟨_, hP⟩
  let q' : P' ⟶ U := ObjectProperty.homMk (pullback.snd f.hom u.hom)
  let v' : P' ⟶ (ν S).obj W := ObjectProperty.homMk (pullback.fst f.hom u.hom)
  have h' : IsPullback q' v' u f :=
    IsPullback.of_map (objects S).ι ((objects S).ι.map_injective pullback.condition.symm)
      (IsPullback.of_hasPullback f.hom u.hom).flip
  let e : P ≅ P' := IsPullback.isoIsPullback _ _ h h'
  have he : e.hom ≫ q' = q := IsPullback.isoIsPullback_hom_fst _ _ h h'
  have he' : e.inv ≫ q = q' := by rw [← he, Iso.inv_hom_id_assoc]
  constructor
  · rw [← he]
    refine arrows_comp S G.closure ((arrows_iff S G.closure _).mpr ?_) hs
    have : IsIso e.hom.hom := ((objects S).ι.mapIso e).isIso_hom
    exact iso_isProEtale S _
  · intro x
    let y : (points S).obj V := (νPoints S).hom.app V ((proPoints S).map u x)
    obtain ⟨w, hw⟩ := ((S.covering_iff b).mp hb.2) y
    let w' : (proPoints S).obj ((ν S).obj W) := (νPoints S).inv.app W w
    have hc : (proPoints S).map f w' = (proPoints S).map u x := by
      refine (ConcreteCategory.congr_hom ((νPoints S).inv.naturality b) w).symm.trans ?_
      refine (congrArg ((νPoints S).inv.app V) hw).trans ?_
      exact ConcreteCategory.congr_hom ((νPoints S).hom_inv_id_app V) _
    obtain ⟨z, -, hz⟩ := G.lift f u (arrows_isProEtale S hf) w' x hc
    refine ⟨(proPoints S).map e.inv z, ?_⟩
    refine (ConcreteCategory.congr_hom ((proPoints S).map_comp e.inv q) z).symm.trans ?_
    rw [he']
    exact hz

end Family

section Covers
variable {X : AdicSpace.{0}} {V W : AnalyticEtale X} {b : W ⟶ V}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.10. The base change of a finite étale
surjection to an object of the pro-étale site is a covering in the pro-étale topology. -/
theorem pullback_covers (hX : X.IsLocallyNoetherianAnalytic)
    {P U : AnalyticProEtale X hX} {q : P ⟶ U} {v : P ⟶ (ν_X X hX).obj W}
    {u : U ⟶ (ν_X X hX).obj V} (hb : (analyticData X hX).transition b)
    (h : IsPullback q v u ((ν_X X hX).map b)) :
    Sieve.generate (Presieve.singleton q) ∈ analyticTopology X hX U := by
  let S := analyticData X hX
  have hf : Presieve.singleton b ∈ families S.etale (points S) V := by
    refine (mem_families _ _).mpr ⟨?_, fun x ↦ ?_⟩
    · rintro Y f ⟨⟩
      exact S.finite_le _ hb.1
    · exact ⟨W, b, ⟨⟩, ((S.covering_iff b).mp hb.2) x⟩
  have hc := (analyticTopology X hX).pullback_stable u (covers S (ν_families S hf))
  refine (analyticTopology X hX).superset_covering ?_ hc
  rintro Y f ⟨Z, g, k, hk, e⟩
  obtain ⟨hk⟩ := hk
  obtain ⟨⟩ := hk
  exact ⟨P, h.lift f g e.symm, q, ⟨⟩, h.lift_fst _ _ _⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.10. The base change of a finite étale
surjection is a single map which generates a covering: it is pro-étale, and it is surjective on the
points of the limits. -/
theorem pullback_family (hX : X.IsLocallyNoetherianAnalytic)
    {P U : AnalyticProEtale X hX} {q : P ⟶ U} {v : P ⟶ (ν_X X hX).obj W}
    {u : U ⟶ (ν_X X hX).obj V} (hb : (analyticData X hX).transition b)
    (h : IsPullback q v u ((ν_X X hX).map b)) :
    arrows (analyticData X hX) q ∧
      Function.Surjective ((proPoints (analyticData X hX)).map q) :=
  letI := AnalyticEtale.finiteLimits hX
  family_of_isPullback (analyticData X hX) (analyticFibreProducts X hX) hb h

end Covers
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
