module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Integral
public import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Transport of maps from integral sections to completed Witt coefficients
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory TauCeti KummerTorus Ideal

variable (p : ℕ) [Fact p.Prime] {A B C D : CommRingCat.{0}}

local notation "Δ" X:max => (Functor.obj (completeRing p) X : CommRingCat)
local notation "W" X:max => WittVector p (PreTilt (Δ X) p)

theorem completion_nonunit (e : A ≅ B) (h : Fact ¬IsUnit (p : (completeRing p).obj B)) :
    Fact ¬IsUnit (p : (completeRing p).obj A) := by
  let f := ((completeRing p).map e.hom).hom
  exact ⟨fun hu => h.out ((map_natCast f p) ▸ hu.map f)⟩

variable [Fact ¬IsUnit (p : (completeRing p).obj A)] [Fact ¬IsUnit (p : (completeRing p).obj B)]
    [Fact ¬IsUnit (p : (completeRing p).obj C)] [Fact ¬IsUnit (p : (completeRing p).obj D)]

/-- Apply completion, tilt and Witt vectors to a ring isomorphism. -/
def transportWitt (e : A ≅ B) : W A ≃+* W B :=
  WittVector.mapEquiv (PreTilt.mapEquiv p ((completeRing p).mapIso e).commRingCatIsoToRingEquiv)

/-- The pullback on Witt vectors of the completed presheaf. -/
@[expose] def pullWitt (r : A ⟶ B) : W A →+* W B :=
  WittVector.map (PreTilt.map p ((completeRing p).map r).hom)

theorem transportWitt_naturality (e : A ≅ B) (d : C ≅ D) (r : A ⟶ C) (s : B ⟶ D)
    (h : e.hom ≫ s = r ≫ d.hom) (x : W A) :
    transportWitt p d (pullWitt p r x) = pullWitt p s (transportWitt p e x) := by
  let F := completeRing p
  have hc : (F.map d.hom).hom.comp (F.map r).hom =
      (F.map s).hom.comp (F.map e.hom).hom := by
    have he := congrArg F.map h
    rw [F.map_comp, F.map_comp] at he
    exact congrArg CommRingCat.Hom.hom he.symm
  have ht := congrArg (PreTilt.map p) hc
  rw [PreTilt.map_comp, PreTilt.map_comp] at ht
  apply WittVector.ext
  intro i
  delta transportWitt pullWitt
  rw [WittVector.coeff_mapEquiv, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.coeff_mapEquiv, PreTilt.mapEquiv_apply, PreTilt.mapEquiv_apply]
  exact DFunLike.congr_fun ht _

/-- Transport on completed Witt vectors in terms of the induced ring equivalence. -/
theorem transportWitt_def (e : A ≅ B) :
    transportWitt p e =
      WittVector.mapEquiv (PreTilt.mapEquiv p ((completeRing p).mapIso e).commRingCatIsoToRingEquiv) := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega
