module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Test

/-!
# An augmented index test for descent

The arrow is restriction from the initial vertex to the nonempty
intersections. Its invertibility depends only on the full augmented
object in the derived category of diagrams.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits DerivedCategory Opposite Masullo.Complete.EInfinity
open CechLimit Labelled Restriction
attribute [local instance] HasDerivedCategory.standard

variable {C I : Type} [SmallCategory C] [SmallCategory I] {R : Type} [CommRing R]
local notation "T" => (collectQ ⋙ Q ⋙ coverDerivedLimit C R)

variable {P : Cᵒᵖ ⥤ Type} {z : I} (w : P.Elementsᵒᵖ ⥤ I)
variable (K : I ⥤ CochainComplex (ModuleCat.{1} R) ℤ)
variable {Y : C ⥤ CochainComplex (ModuleCat.{1} R) ℤ}
local notation "u" => Functor.obj (Functor.const C) z
local notation "π" => projection P
local notation "A" => Functor.obj (Functor.const C) (Functor.obj K z)

section

private theorem individual_from (hz : IsInitial z)
    (a : Labelled.Presentation P (w ⋙ K) Y) (f : A ⟶ Y)
    (h : ∀ i x, f.app i ≫ a.π i x = K.map (hz.to _))
    (v : (π) ⋙ (u) ⟶ w) :
    a.individual ((Functor.constComp C z K).hom ≫ f) =
      (change R v).app (collectQ.obj K) := by
  ext n : 1
  apply NatTrans.ext
  funext i
  let y := i.unop.1.unop
  let x := i.unop.2
  have e := a.individual_app ((Functor.constComp C z K).hom ≫ f) n y x
  refine e.trans ?_
  have hv : v.app (node P y x) = hz.to _ := hz.hom_ext _ _
  erw [NatTrans.comp_app, Functor.constComp_hom_app, Category.id_comp,
    ← HomologicalComplex.comp_f, h, ← hv]
  rfl

end

theorem augmented_test {c : C} (hc : IsTerminal c) (hz : IsInitial z)
    (hp : ∀ i, Finite (P.obj (op i)))
    (a : Labelled.Presentation P (w ⋙ K) Y) (f : A ⟶ Y)
    (h : ∀ i x, f.app i ≫ a.π i x = K.map (hz.to _)) :
    IsIso ((T).map f) ↔ IsIso ((coverDerivedLimitPull R w).app (Q.obj (collectQ.obj K))) := by
  let v : (π) ⋙ (u) ⟶ w :=
    { app i := hz.to _
      naturality _ _ _ := hz.hom_ext _ _ }
  have hu := pull_constant R hz hc (collectQ.obj K)
  let ht := (T).mapIso (Functor.constComp C z K)
  rw [← isIso_comp_left_iff ht.hom, show ht.hom = (T).map (Functor.constComp C z K).hom from rfl,
    ← Functor.map_comp]
  erw [a.individual_iff hp, individual_from w K hz a f h v, ← pull_iff]
  erw [← isIso_comp_left_iff (pull R (u) (collectQ.obj K)), ← Category.assoc,
    pull_comp, pull_change]
  rfl

theorem augmented_congr {K₁ K₂ : I ⥤ CochainComplex (ModuleCat.{1} R) ℤ}
    (e : Q.obj (collectQ.obj K₁) ≅ Q.obj (collectQ.obj K₂)) :
    IsIso ((coverDerivedLimitPull R w).app (Q.obj (collectQ.obj K₁))) ↔
      IsIso ((coverDerivedLimitPull R w).app (Q.obj (collectQ.obj K₂))) :=
  Holim.Detection.move_test (𝟭 _) ((coverDerivedLimitPull R w).naturality e.hom).symm
    (by infer_instance) (by infer_instance)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
