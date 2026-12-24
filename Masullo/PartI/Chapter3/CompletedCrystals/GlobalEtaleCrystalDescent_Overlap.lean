module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Pairs

/-! # Independence of evaluations after descending a finite cover -/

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
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

local notation "Labels" Y:arg => Label (etaleRings Y)
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y
local notation "objAt" M:arg L:arg => Functor.obj (atRow (labelLevels _) L) M
variable {M : Cart (overLabels Y)} {L N J' : Labels Y}

variable {r t v : U.pres.ring.obj}

namespace Profile
variable (P : Profile M U) (Q : Profile M V) (f : U ⟶ V)

theorem transport_read {C : Cart (levelsAt W)} (g : V ⟶ W) (b : Move (applyTest g) Q.X C)
    (h : U ⟶ W) (a : Move (applyTest h) P.X C) (o : OpenAt L W) (w : f ≫ g = h)
    (ha : ∀ i x, b.app i ((P.transport Q f).app i x) = a.app i x) (i x) :
    (P.read h a o).app i x = (Q.read g b o).app i x := by
  subst h
  let d := (P.transport Q f).comp b (applyTest_comp f g).symm
  exact (P.read_ext _ d a o ha i x).symm.trans (P.transport_respects Q f g b o i x)

end Profile

namespace PieceSystem
variable {X : Cart (levelsAt U)} (D : PieceSystem M U r) (E : PieceSystem M U t)
  (F : PieceSystem M U (r*t)) (p : D.V ⟶ F.V) (q : E.V ⟶ F.V)
  (a : Move (applyTest D.f) X D.P.X) (b : Move (applyTest E.f) X E.P.X)

/-- Local maps into two pieces agree at any further test as soon as
their generators agree in the descended object on the double open. -/
private theorem through_pair (h : ∀ i x, (D.P.transport F.P p).app i (a.app i x) =
      (E.P.transport F.P q).app i (b.app i x))
    {C : Cart (levelsAt V)} (g : D.V ⟶ V) (j : E.V ⟶ V) (u : F.V ⟶ V)
    (e₁ : p ≫ u = g) (e₂ : q ≫ u = j)
    (c : Move (applyTest g) D.P.X C) (d : Move (applyTest j) E.P.X C)
    (w : ∀ i x, c.app i (a.app i x) = d.app i (b.app i x))
    (o : OpenAt L V) (i x) :
    (D.P.read g c o).app i x = (E.P.read j d o).app i x := by
  obtain ⟨z,hz⟩ := (D.P.transport F.P p).factor c
    ((applyTest_comp p u).symm.trans (congrArg applyTest e₁))
  have hv (k y) : z.app k ((E.P.transport F.P q).app k y) = d.app k y := by
    let z' := (E.P.transport F.P q).comp z
      ((applyTest_comp q u).symm.trans (congrArg applyTest e₂))
    refine (b.base k).unique (z'.base k) (d.base k) (fun t => ?_) y
    exact (congrArg (z.app k) (h k t).symm).trans ((hz k _).trans (w k t))
  exact (D.P.transport_read F.P p u z g c o e₁ hz i x).trans
    (E.P.transport_read F.P q u z j d o e₂ hv i x).symm

private theorem unit_post (g : D.V ⟶ V) : IsUnit ((D.f ≫ g).val.base.hom r) :=
  (principal_unit D.hl (dvd_refl _)).map g.val.base.hom.hom

theorem overlap (hp : D.f ≫ p = F.f) (hq : E.f ≫ q = F.f)
    (h : ∀ i x, (D.P.transport F.P p).app i (a.app i x) =
      (E.P.transport F.P q).app i (b.app i x))
    {C : Cart (levelsAt V)} (g : D.V ⟶ V) (j : E.V ⟶ V) (e : D.f ≫ g = E.f ≫ j)
    (c : Move (applyTest g) D.P.X C) (d : Move (applyTest j) E.P.X C)
    (w : ∀ i x, c.app i (a.app i x) = d.app i (b.app i x))
    (o : OpenAt L V) (i x) :
    (D.P.read g c o).app i x = (E.P.read j d o).app i x := by
  have hu : IsUnit ((D.f ≫ g).val.base.hom (r*t)) := by
    rw [map_mul]
    exact (D.unit_post g).mul (by rw [e]; exact E.unit_post j)
  obtain ⟨W,u,v,huv,hv,_⟩ := receive_more F.hl _ hu
  have e₁ : p ≫ u = g ≫ v := principal_ext D.hl _ _
    (by rw [← Category.assoc,hp,huv,Category.assoc])
  have e₂ : q ≫ u = j ≫ v := principal_ext E.hl _ _
    (by rw [← Category.assoc,hq,huv,e,Category.assoc])
  classical
  refine detect_move (D.P.read g c o) (E.P.read j d o) {1}
    (by rw [Finset.coe_singleton,Ideal.span_singleton_one]) ?_ i x
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  let z := Move.unit (exists_extension (applyTest v)).some C
  let c' := c.comp z (applyTest_comp g v).symm
  let d' := d.comp z (applyTest_comp j v).symm
  refine ⟨W,v,hv,_,z,fun k y => ?_⟩
  have hc := D.P.same_chart g c o (g ≫ v) c' (o.post v) v rfl z (fun _ _ => rfl)
  have hd := E.P.same_chart j d o (j ≫ v) d' (o.post v) v rfl z (fun _ _ => rfl)
  exact (hc k y).trans ((D.through_pair E F p q a b h (g ≫ v) (j ≫ v) u e₁ e₂ c' d'
    (fun m n => congrArg (z.app m) (w m n)) (o.post v) k y).trans (hd k y).symm)

end PieceSystem
end Rows
end Masullo.Complete.Crystals.EtaleDescent
