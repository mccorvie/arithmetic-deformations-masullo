module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Family
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_ReadMap

/-! # Independence of local morphisms from the choice of an affine open -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
open scoped CategoryTheory.Prod
variable {Y : SmSch} {X Z : Cart (rings Y)} {U V W : Test Y}
local notation "HomAt" U:arg => (Functor.obj (row U) X ⟶ Functor.obj (row U) Z)

namespace ChartMap
variable (m : ChartMap X Z)

private theorem contained (f : U ⟶ V) : Set.range V.into ⊆ Set.range U.into := by
  rw [← f.over]
  exact fun _ ⟨x,hx⟩ => ⟨Spec.map f.val.base.hom x,hx⟩

private theorem refine {L K : Label (etaleRings Y)} (h : IsOpenImmersion (chartTest L).into)
    (f : chartTest L ⟶ U) (u : U ⟶ V) (k : chartTest K ⟶ V) (a : L ⟶ K) :
    send u (send f (m.app L)) = send k (m.app K) := by
  rw [← send_comp,unique_from_open h (f ≫ u) (asTest a ≫ k),send_comp,m.nat]

theorem independence {L K : Label (etaleRings Y)}
    (hL : IsOpenImmersion (chartTest L).into) (hK : IsOpenImmersion (chartTest K).into)
    (f : chartTest L ⟶ U) (g : chartTest K ⟶ U) :
    send f (m.app L) = send g (m.app K) := by
  let pair : Bool → Label (etaleRings Y) := fun b => cond b L K
  have h : ∀ i, IsOpenImmersion (chartTest (pair i)).into := by
    intro b
    cases b
    · exact hK
    · exact hL
  have w : ∀ i, Set.range U.into ⊆ Set.range (chartTest (pair i)).into := by
    intro b
    cases b
    · exact contained g
    · exact contained f
  obtain ⟨s,hs,hc⟩ := common_cover pair U h w
  refine detect_send _ _ s hs fun r hr => ?_
  obtain ⟨V,u,N,k,hu,_,a⟩ := hc r hr
  exact ⟨V,u,hu,(m.refine hL f u k (a true).some).trans
    (m.refine hK g u k (a false).some).symm⟩

/-- A test admits the given local map if it can be read on a label of
an affine open in the target. No choice of that open is fixed. -/
@[expose] def accepts (U : Test Y) (l : HomAt U) : Prop :=
  ∃ (L : Label (etaleRings Y)) (_ : IsOpenImmersion (chartTest L).into)
    (f : chartTest L ⟶ U), send f (m.app L) = l

theorem covers (U : Test Y) :
    ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
      ∀ r : s, ∃ (V : Test Y) (f : U ⟶ V) (l : HomAt V), IsPrincipal r.val f ∧ m.accepts V l := by
  obtain ⟨s,hs,hc⟩ := common_cover (Y := Y) (fun i : Empty => i.elim) U
    (fun i => i.elim) (fun i => i.elim)
  refine ⟨s,hs,fun r => ?_⟩
  obtain ⟨V,f,K,k,hf,hK,_⟩ := hc r r.property
  exact ⟨V,f,send k (m.app K),hf,K,hK,k,rfl⟩

@[expose] def localFamily : Family X Z where
  accepts := m.accepts
  unique := by
    rintro U _ _ ⟨L,hL,f,rfl⟩ ⟨K,hK,g,rfl⟩
    exact m.independence hL hK f g
  post := by
    rintro U V u _ ⟨L,hL,f,rfl⟩
    exact ⟨L,hL,f ≫ u,send_comp _ _ _⟩
  cover := m.covers

end ChartMap
end Rows
end Masullo.Complete.Crystals.EtaleDescent
