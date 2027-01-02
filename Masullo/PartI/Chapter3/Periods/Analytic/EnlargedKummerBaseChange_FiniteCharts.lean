module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts

/-!
# Maps of finite analytic charts over a change of base

Paper: Complete I.3.5.3.1–2, pp. 102–104. A finite étale chart on the
second space maps canonically to the pullback of the first one when
the homomorphism on its functions respects the map of the bases.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale.FiniteModel

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite

universe u

variable {A A' : TateChart.{u}} {K L : Type u} [CommRing K] [CommRing L]
  {i : A.R →+* K} {j : A'.R →+* L}
  (B : FiniteModel A i) (C : FiniteModel A' j)
  (φ : Pair.Hom A.pair A'.pair) (r : K →+* L)
local notation "a" => comapOfPair A.sheaf A'.sheaf φ


section
private theorem existsAcross (h : r.comp i = j.comp φ.toRingHom) :
    ∃ ψ : Pair.Hom B.chart.pair C.chart.pair,
      ψ.toRingHom = C.coord.symm.toRingHom.comp (r.comp B.coord.toRingHom) := by
  apply B.finite.exists_hom (C.map.comp φ)
  ext x
  apply C.coord.injective
  simp only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, B.over, C.over]
  exact DFunLike.congr_fun h x

/-- Map on Huber pairs over the given base morphism. -/
def acrossPair (h : r.comp i = j.comp φ.toRingHom) : Pair.Hom B.chart.pair C.chart.pair :=
  (existsAcross B C φ r h).choose

theorem acrossPair_apply (h : r.comp i = j.comp φ.toRingHom) (x : B.chart.R) :
    C.coord ((acrossPair B C φ r h).toRingHom x) = r (B.coord x) := by
  rw [acrossPair, (existsAcross B C φ r h).choose_spec]
  exact C.coord.apply_symm_apply _

/-- The corresponding contravariant morphism of adic spaces. -/
@[expose] def across (h : r.comp i = j.comp φ.toRingHom) : C.chart.space ⟶ B.chart.space :=
  comapOfPair B.chart.sheaf C.chart.sheaf (acrossPair B C φ r h)

theorem across_π (h : r.comp i = j.comp φ.toRingHom) : C.π ≫ a = across B C φ r h ≫ B.π := by
  erw [π, π, across, ← comapOfPair_comp A.sheaf A'.sheaf C.chart.sheaf,
    ← comapOfPair_comp A.sheaf B.chart.sheaf C.chart.sheaf]
  congr 1
  apply Pair.Hom.ext
  ext x
  apply C.coord.injective
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, C.over,
    Pair.Hom.toRingHom_comp, RingHom.comp_apply, acrossPair_apply, B.over]
  exact (DFunLike.congr_fun h x).symm

/-- The resulting morphism in the analytic étale category of the target base ring. -/
def acrossArrow (h' : A'.space.IsLocallyNoetherianAnalytic) (h : r.comp i = j.comp φ.toRingHom) :
    C.obj ⟶ (AnalyticEtale.baseChange a h').obj B.obj :=
  AnalyticEtale.homMk _ ((AnalyticEtale.changeSquare a h' B.obj).lift_fst C.π
    (across B C φ r h) (across_π B C φ r h))

theorem acrossArrow_proj (h' : A'.space.IsLocallyNoetherianAnalytic)
    (h : r.comp i = j.comp φ.toRingHom) :
    (AnalyticEtale.toAdic _).map (acrossArrow B C φ r h' h) ≫
        AnalyticEtale.proj a h' B.obj = across B C φ r h :=
  (AnalyticEtale.changeSquare a h' B.obj).lift_snd C.π
    (across B C φ r h) (across_π B C φ r h)

theorem across_square {M N : Type u} [CommRing M] [CommRing N]
    {i' : A.R →+* M} {j' : A'.R →+* N}
    (B' : FiniteModel A i') (C' : FiniteModel A' j')
    (s : M →+* N) (u₀ : K →+* M) (v₀ : L →+* N)
    (h : r.comp i = j.comp φ.toRingHom)
    (hs : s.comp i' = j'.comp φ.toRingHom)
    (hu : u₀.comp i = i') (hv : v₀.comp j = j')
    (e : v₀.comp r = s.comp u₀) :
    (AnalyticEtale.toAdic _).map (C.arrow C' v₀ hv) ≫ across B C φ r h =
      across B' C' φ s hs ≫ (AnalyticEtale.toAdic _).map (B.arrow B' u₀ hu) := by
  erw [arrow_map, arrow_map, across, across,
    ← comapOfPair_comp B.chart.sheaf C.chart.sheaf C'.chart.sheaf,
    ← comapOfPair_comp B.chart.sheaf B'.chart.sheaf C'.chart.sheaf]
  congr 1
  apply Pair.Hom.ext
  ext x
  apply C'.coord.injective
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, pairMap_apply, acrossPair_apply,
    Pair.Hom.toRingHom_comp, RingHom.comp_apply, acrossPair_apply, pairMap_apply]
  exact DFunLike.congr_fun e (B.coord x)

theorem acrossArrow_square (h' : A'.space.IsLocallyNoetherianAnalytic)
    {M N : Type u} [CommRing M] [CommRing N]
    {i' : A.R →+* M} {j' : A'.R →+* N}
    (B' : FiniteModel A i') (C' : FiniteModel A' j')
    (s : M →+* N) (u₀ : K →+* M) (v₀ : L →+* N)
    (h : r.comp i = j.comp φ.toRingHom)
    (hs : s.comp i' = j'.comp φ.toRingHom)
    (hu : u₀.comp i = i') (hv : v₀.comp j = j')
    (e : v₀.comp r = s.comp u₀) :
    C.arrow C' v₀ hv ≫ acrossArrow B C φ r h' h =
      acrossArrow B' C' φ s h' hs ≫ (AnalyticEtale.baseChange a h').map (B.arrow B' u₀ hu) := by
  apply (AnalyticEtale.toAdic _).map_injective
  apply (AnalyticEtale.changeSquare a h' B.obj).hom_ext
  · exact (AnalyticEtale.w _).trans (AnalyticEtale.w _).symm
  · erw [Functor.map_comp, Functor.map_comp, Category.assoc, acrossArrow_proj,
      Category.assoc, AnalyticEtale.baseChange_proj, ← Category.assoc, acrossArrow_proj]
    exact across_square B C φ r B' C' s u₀ v₀ h hs hu hv e

end

end Masullo.Foundations.PrismaticSite.ProEtale.FiniteModel
