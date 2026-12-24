module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.CoverPreserving
import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Imports

/-!
# The small analytic étale site

Paper: Complete, I.3.5.3.1–2, pp. 102–104. The analytic étale side of the comparison
uses all étale spaces over the base and all morphisms over it. The precoverage is
tested on adic points. A pair of compatible points need not have a unique lift.
-/

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AdicSpace

namespace Masullo.Foundations.PrismaticSite.AnalyticSite

universe u

noncomputable section

/-- The étale object predicate on the slice of adic spaces. -/
@[expose] public def etaleObjects (X : AdicSpace.{u}) : ObjectProperty (Over X) :=
  fun U ↦ IsEtaleLocalDescription U.hom

/-- Paper: Complete, I.3.5.3.2, p. 103. The category underlying the small analytic
étale site of an adic space, with all arrows of the slice between étale objects. -/
@[expose] public def AnalyticEtale (X : AdicSpace.{u}) := (etaleObjects X).FullSubcategory

namespace AnalyticEtale

variable {X Y : AdicSpace.{u}}

public instance category (X : AdicSpace.{u}) : Category (AnalyticEtale X) :=
  inferInstanceAs (Category (etaleObjects X).FullSubcategory)

/-- The inclusion in the slice. -/
@[expose] public def inclusion (X : AdicSpace.{u}) : AnalyticEtale X ⥤ Over X :=
  (etaleObjects X).ι

public instance inclusionFull (X : AdicSpace.{u}) : (inclusion X).Full :=
  inferInstanceAs (etaleObjects X).ι.Full

public instance inclusionFaithful (X : AdicSpace.{u}) : (inclusion X).Faithful :=
  inferInstanceAs (etaleObjects X).ι.Faithful

/-- Forget the étale structure map. -/
@[expose] public def toAdic (X : AdicSpace.{u}) : AnalyticEtale X ⥤ AdicSpace.{u} :=
  inclusion X ⋙ Over.forget X

public instance toAdicFaithful (X : AdicSpace.{u}) : (toAdic X).Faithful :=
  inferInstanceAs (inclusion X ⋙ Over.forget X).Faithful

/-- The structure morphism of an object. -/
@[expose] public def π (U : AnalyticEtale X) : (toAdic X).obj U ⟶ X :=
  ((inclusion X).obj U).hom

public theorem etale (U : AnalyticEtale X) : IsEtaleLocalDescription U.π :=
  (show (etaleObjects X).FullSubcategory from U).property

/-- View an étale morphism as a site object. -/
@[expose] public def mk (f : Y ⟶ X) (hf : IsEtaleLocalDescription f) : AnalyticEtale X :=
  (⟨Over.mk f, hf⟩ : (etaleObjects X).FullSubcategory)

variable {U V W T : AnalyticEtale X}

/-- Make a site morphism from any commuting triangle. -/
@[expose] public def homMk (f : (toAdic X).obj U ⟶ (toAdic X).obj V) (h : f ≫ V.π = U.π) :
    U ⟶ V :=
  ObjectProperty.homMk (Over.homMk (U := (inclusion X).obj U) (V := (inclusion X).obj V) f h)

@[simp] public theorem map_homMk (f : (toAdic X).obj U ⟶ (toAdic X).obj V)
    (h : f ≫ V.π = U.π) : (toAdic X).map (homMk f h) = f := rfl

@[reassoc (attr := simp)] public theorem w (f : U ⟶ V) :
    (toAdic X).map f ≫ V.π = U.π := Over.w ((inclusion X).map f)

public theorem etale_map (hX : X.IsLocallyNoetherianAnalytic) (f : U ⟶ V) :
    IsEtaleLocalDescription ((toAdic X).map f) :=
  etale_cancel hX (by rw [w]; exact U.etale) V.etale

/-- Every arrow in the small site is open on adic points. -/
public theorem isOpenMap (hX : X.IsLocallyNoetherianAnalytic) (f : U ⟶ V) :
    IsOpenMap ((toAdic X).map f).hom.base :=
  (etale_map hX f).isOpenMap

/-- Composites of arrows between objects of the small site are étale on
underlying spaces. Here the structure map of the source is already étale. -/
public theorem etale_comp_map (hX : X.IsLocallyNoetherianAnalytic) (f : U ⟶ V) (g : V ⟶ W) :
    IsEtaleLocalDescription ((toAdic X).map f ≫ (toAdic X).map g) := by
  rw [← Functor.map_comp]
  exact etale_map hX (f ≫ g)

/-- The identity of the base as an object of its small site. -/
@[expose] public def base (hX : X.IsLocallyNoetherianAnalytic) : AnalyticEtale X :=
  mk (𝟙 X) (.id hX.isAnalytic)

/-- The base is terminal. -/
public def baseIsTerminal (hX : X.IsLocallyNoetherianAnalytic) : IsTerminal (base hX) :=
  IsTerminal.ofUniqueHom (fun U ↦ homMk U.π (Category.comp_id _)) fun U f ↦ by
    apply (toAdic X).map_injective
    exact (Category.comp_id ((toAdic X).map f)).symm.trans (w f)

private theorem of_ambient {p : T ⟶ U} {q : T ⟶ V} {f : U ⟶ W} {g : V ⟶ W}
    (h : IsPullback ((toAdic X).map p) ((toAdic X).map q) ((toAdic X).map f) ((toAdic X).map g)) :
    IsPullback p q f g := by
  have comm : p ≫ f = q ≫ g := (toAdic X).map_injective (by rw [Functor.map_comp,
    Functor.map_comp, h.w])
  refine IsPullback.of_isLimit (c := PullbackCone.mk p q comm) ?_
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  have e : (toAdic X).map s.fst ≫ (toAdic X).map f =
      (toAdic X).map s.snd ≫ (toAdic X).map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, s.condition]
  let l := h.lift _ _ e
  have hl : l ≫ T.π = s.pt.π := by
    rw [← w p, ← Category.assoc, h.lift_fst, w]
  refine ⟨homMk l hl, ?_, ?_, fun {m} hm hn ↦ ?_⟩
  · apply (toAdic X).map_injective
    rw [Functor.map_comp, map_homMk]
    exact h.lift_fst _ _ _
  · apply (toAdic X).map_injective
    rw [Functor.map_comp, map_homMk]
    exact h.lift_snd _ _ _
  · apply (toAdic X).map_injective
    rw [map_homMk]
    rw [PullbackCone.mk_fst] at hm
    rw [PullbackCone.mk_snd] at hn
    apply h.hom_ext
    · rw [h.lift_fst, ← Functor.map_comp, hm]
    · rw [h.lift_snd, ← Functor.map_comp, hn]

private theorem ambient (hX : X.IsLocallyNoetherianAnalytic) (f : U ⟶ W) (g : V ⟶ W) :
    ∃ (P : AnalyticEtale X) (p : P ⟶ U) (q : P ⟶ V),
      IsPullback ((toAdic X).map p) ((toAdic X).map q) ((toAdic X).map f) ((toAdic X).map g) := by
  have := hasPullback_etale ((toAdic X).map f) (U.etale.isLocallyNoetherianAnalytic_source hX)
    (etale_map hX g)
  have h := IsPullback.of_hasPullback ((toAdic X).map f) ((toAdic X).map g)
  have he := etale_pullback h hX (by rw [w]; exact U.etale) (by rw [w]; exact V.etale) W.etale
  rw [w] at he
  let P := mk _ he
  have hq : pullback.snd ((toAdic X).map f) ((toAdic X).map g) ≫ V.π = P.π := by
    rw [← w g, ← Category.assoc, ← h.w, Category.assoc, w]
    rfl
  exact ⟨P, homMk (pullback.fst _ _) rfl, homMk (pullback.snd _ _) hq, h⟩

public theorem hasPullbacks (hX : X.IsLocallyNoetherianAnalytic) : HasPullbacks (AnalyticEtale X) := by
  have H : ∀ {A B C : AnalyticEtale X} {f : A ⟶ C} {g : B ⟶ C}, HasLimit (cospan f g) := by
    intro A B C f g
    obtain ⟨P, p, q, h⟩ := ambient hX f g
    exact (of_ambient h).hasPullback
  exact hasPullbacks_of_hasLimit_cospan _

/-- Paper: Complete, I.3.5.3.2, p. 103. The analytic small étale category has finite limits. -/
public theorem finiteLimits (hX : X.IsLocallyNoetherianAnalytic) :
    HasFiniteLimits (AnalyticEtale X) := by
  have := (baseIsTerminal hX).hasTerminal
  have := hasPullbacks hX
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

public theorem toAdic_preservesPullbacks (hX : X.IsLocallyNoetherianAnalytic) :
    PreservesLimitsOfShape WalkingCospan (toAdic X) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro U V W f g _
  obtain ⟨P, p, q, h⟩ := ambient hX f g
  exact ⟨P, p, q, of_ambient h, h⟩

/-- The functor taking an analytic étale space to its adic points. -/
@[expose] public def points (X : AdicSpace.{u}) : AnalyticEtale X ⥤ Type u where
  obj U := ((toAdic X).obj U).obj
  map f := ↾((toAdic X).map f).hom.base
  map_id U := by
    ext x
    simp
  map_comp f g := by
    ext x
    rw [Functor.map_comp]
    exact comp_hom_base_apply _ _ x

/-- Paper: Complete, I.3.5.3.2, p. 103. A covering family is jointly surjective on
the underlying adic points. -/
@[expose] public def precoverage (X : AdicSpace.{u}) : Precoverage (AnalyticEtale X) :=
  Types.jointlySurjectivePrecoverage.comap (points X)

public theorem mem_precoverage {R : Presieve U} :
    R ∈ precoverage X U ↔ ∀ x : ((toAdic X).obj U).obj,
      ∃ (V : AnalyticEtale X) (f : V ⟶ U), R f ∧ x ∈ Set.range ((toAdic X).map f).hom.base :=
  Presieve.mem_comap_jointlySurjectivePrecoverage_iff (points X)

public theorem family_covers {ι : Type*} {A : ι → AnalyticEtale X} {f : ∀ i, A i ⟶ U} :
    Presieve.ofArrows A f ∈ precoverage X U ↔ ∀ x : ((toAdic X).obj U).obj,
      ∃ i, x ∈ Set.range ((toAdic X).map (f i)).hom.base :=
  Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff (points X)

public instance precoverageHasIsos (X : AdicSpace.{u}) : (precoverage X).HasIsos :=
  inferInstanceAs (Types.jointlySurjectivePrecoverage.comap (points X)).HasIsos

public instance precoverageComposition (X : AdicSpace.{u}) :
    (precoverage X).IsStableUnderComposition :=
  inferInstanceAs (Types.jointlySurjectivePrecoverage.comap (points X)).IsStableUnderComposition

/-- Stability uses existence of lifts of pairs of points, without assuming that
the functor to sets preserves pullbacks. -/
public theorem precoverageBaseChange (hX : X.IsLocallyNoetherianAnalytic) :
    (precoverage X).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} S A f hf B g P p q h := by
    have := toAdic_preservesPullbacks hX
    rw [family_covers] at hf ⊢
    intro x
    obtain ⟨i, y, hy⟩ := hf (((toAdic X).map g).hom.base x)
    obtain ⟨z, hz, _⟩ := exists_pullback_point ((h i).map (toAdic X))
      (B.etale.isLocallyNoetherianAnalytic_source hX) (etale_map hX (f i)) x y hy.symm
    exact ⟨i, z, hz⟩

/-- Paper: Complete, I.3.5.3.2, p. 103. The small analytic étale topology. -/
@[expose] public def topology (X : AdicSpace.{u}) : GrothendieckTopology (AnalyticEtale X) :=
  (precoverage X).toGrothendieck

/-- A sieve covers precisely if its arrows hit every adic point. -/
public theorem mem_topology (hX : X.IsLocallyNoetherianAnalytic) {R : Sieve U} :
    R ∈ topology X U ↔ ∀ x : ((toAdic X).obj U).obj,
      ∃ (V : AnalyticEtale X) (f : V ⟶ U), R f ∧ x ∈ Set.range ((toAdic X).map f).hom.base := by
  have := hasPullbacks hX
  have := precoverageBaseChange hX
  rw [topology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  constructor
  · rintro ⟨P, hP, le⟩ x
    obtain ⟨V, f, hf, hx⟩ := mem_precoverage.mp hP x
    exact ⟨V, f, le _ _ hf, hx⟩
  · exact fun h ↦ ⟨R.arrows, mem_precoverage.mpr h, le_rfl⟩

section ChangeBase

variable (f : Y ⟶ X)

/-- The change of base of a site object. -/
@[expose] public def changeObj (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale X) :
    AnalyticEtale Y :=
  have := hasPullback_etale f hY U.etale
  mk _ (etale_baseChange (IsPullback.of_hasPullback f U.π) hY U.etale)

/-- The projection from the changed object to the original one. -/
@[expose] public def proj (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale X) :
    (toAdic Y).obj (changeObj f hY U) ⟶ (toAdic X).obj U :=
  have := hasPullback_etale f hY U.etale
  pullback.snd f U.π

public theorem changeSquare (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale X) :
    IsPullback (changeObj f hY U).π (proj f hY U) f U.π :=
  have := hasPullback_etale f hY U.etale
  .of_hasPullback f U.π

/-- The unique map between the pulled-back objects over the new base. -/
@[expose] public def changeMap (hY : Y.IsLocallyNoetherianAnalytic) (a : U ⟶ V) :
    changeObj f hY U ⟶ changeObj f hY V :=
  have h : (changeObj f hY U).π ≫ f = (proj f hY U ≫ (toAdic X).map a) ≫ V.π := by
    rw [Category.assoc, w, (changeSquare f hY U).w]
  homMk _ ((changeSquare f hY V).lift_fst _ _ h)

private theorem changeMap_proj (hY : Y.IsLocallyNoetherianAnalytic) (a : U ⟶ V) :
    (toAdic Y).map (changeMap f hY a) ≫ proj f hY V = proj f hY U ≫ (toAdic X).map a := by
  unfold changeMap
  rw [map_homMk, IsPullback.lift_snd]

/-- Paper: Complete, I.3.5.3.2, p. 104. Pullback of analytic étale objects along
any morphism from a locally noetherian analytic space. -/
@[expose] public def baseChange (hY : Y.IsLocallyNoetherianAnalytic) :
    AnalyticEtale X ⥤ AnalyticEtale Y where
  obj := changeObj f hY
  map := changeMap f hY
  map_id U := by
    apply (toAdic Y).map_injective
    apply (changeSquare f hY U).hom_ext
    · rw [w, w]
    · rw [changeMap_proj, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.comp_id, Category.id_comp]
  map_comp a b := by
    apply (toAdic Y).map_injective
    apply (changeSquare f hY _).hom_ext
    · rw [w, w]
    · rw [changeMap_proj, Functor.map_comp, Functor.map_comp, Category.assoc,
        changeMap_proj, reassoc_of% changeMap_proj]

@[reassoc] public theorem baseChange_proj (hY : Y.IsLocallyNoetherianAnalytic) (a : U ⟶ V) :
    (toAdic Y).map ((baseChange f hY).map a) ≫ proj f hY V =
      proj f hY U ≫ (toAdic X).map a :=
  changeMap_proj f hY a

/-- Pullback of each site morphism is cartesian on underlying spaces. -/
public theorem mapSquare (hY : Y.IsLocallyNoetherianAnalytic) (a : U ⟶ V) :
    IsPullback ((toAdic Y).map ((baseChange f hY).map a)) (proj f hY U)
      (proj f hY V) ((toAdic X).map a) := by
  refine IsPullback.of_right ?_ (baseChange_proj f hY a) (changeSquare f hY V)
  erw [w, w]
  exact changeSquare f hY U

/-- The base change functor preserves pullbacks. -/
public theorem baseChange_preservesPullbacks (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    PreservesLimitsOfShape WalkingCospan (baseChange f hY) := by
  have := toAdic_preservesPullbacks hX
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro U V W a b _
  have h := IsPullback.of_hasPullback a b
  refine ⟨_, _, _, h, of_ambient ?_⟩
  have hp := (mapSquare f hY (pullback.fst a b)).paste_vert (h.map (toAdic X))
  have hq := mapSquare f hY b
  have hw := mapSquare f hY (pullback.snd a b)
  rw [← hw.w, ← (mapSquare f hY a).w] at hp
  apply IsPullback.of_bot hp _ hq
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h.w]

/-- Pullback on the small site is left exact. -/
public theorem baseChange_preservesFiniteLimits (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : PreservesFiniteLimits (baseChange f hY) := by
  have := finiteLimits hX
  have := baseChange_preservesPullbacks f hX hY
  have : PreservesLimit (Functor.empty.{0} (AnalyticEtale X)) (baseChange f hY) := by
    apply preservesLimit_of_preserves_limit_cone (baseIsTerminal hX)
    refine (isLimitMapConeEmptyConeEquiv _ _).symm ?_
    let V := changeObj f hY (base hX)
    have : IsIso V.π := (changeSquare f hY (base hX)).isIso_fst_of_isIso
      (show IsIso (𝟙 X) from inferInstance)
    change IsTerminal V
    refine IsTerminal.ofUniqueHom
      (fun U ↦ homMk (U.π ≫ inv V.π) (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]))
      fun U a ↦ ?_
    apply (toAdic Y).map_injective
    rw [map_homMk, ← w a, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (baseChange f hY)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

public theorem baseChange_covers (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    precoverage X ≤ (precoverage Y).comap (baseChange f hY) := by
  intro U R hR
  rw [Precoverage.mem_comap_iff, mem_precoverage]
  intro y
  obtain ⟨V, a, ha, x, hx⟩ := mem_precoverage.mp hR ((proj f hY U).hom.base y)
  obtain ⟨z, hz, _⟩ := exists_pullback_point (mapSquare f hY a)
    ((changeObj f hY U).etale.isLocallyNoetherianAnalytic_source hY) (etale_map hX a) y x hx.symm
  exact ⟨_, _, ⟨ha⟩, z, hz⟩

/-- Paper: Complete, I.3.5.3.2, p. 104. Continuity for the analytic étale topologies. -/
public theorem baseChange_continuous (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    (baseChange f hY).IsContinuous (topology X) (topology Y) := by
  have := hasPullbacks hX
  have := hasPullbacks hY
  have := precoverageBaseChange hX
  have := precoverageBaseChange hY
  have := baseChange_preservesPullbacks f hX hY
  exact Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _
    (baseChange_covers f hX hY)

/-- Cover preservation, including for changes of base locally of finite type. -/
public theorem baseChange_coverPreserving (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    CoverPreserving (topology X) (topology Y) (baseChange f hY) := by
  have := baseChange_continuous f hX hY
  exact CoverPreserving.of_isContinuous _ _ _

/-- The site morphism for a locally finite type map needs no separate assumption
on its source. -/
public theorem locallyOfFiniteType_site (hX : X.IsLocallyNoetherianAnalytic)
    (hf : LocallyOfFiniteType f) :
    (baseChange f (analytic_source hX hf)).IsContinuous (topology X) (topology Y) ∧
      CoverPreserving (topology X) (topology Y) (baseChange f (analytic_source hX hf)) :=
  ⟨baseChange_continuous f hX _, baseChange_coverPreserving f hX _⟩

end ChangeBase

end AnalyticEtale

end

end Masullo.Foundations.PrismaticSite.AnalyticSite
