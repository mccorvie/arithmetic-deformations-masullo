module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_ReadOpen
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Equipped

/-! # Existence of evaluations over arbitrary tests -/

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

namespace Link
variable {f : chartTest L ⟶ U} {g : chartTest L ⟶ V} {C : Cart (levelsAt V)}
  (o : OpenAt N U) (l : Move (leg f) (objAt M L) A)

theorem read_law (v : U ⟶ V) (z : Move (applyTest v) A C)
    (t : OpenAt J' V) (m : Move (leg g) (objAt M L) C)
    (a : N ⟶ J') (h : f ≫ v = g) (hz : ∀ j y, z.app j (l.app j y) = m.app j y)
    (i x) : z.app i ((read o l).app i x) = (read t m).app i ((step M a).app i x) := by
  have eq : (rows (labelLevels Y)).map a ≫ leg t.arrow = leg o.arrow ≫ applyTest v :=
    (leg_comp a t.arrow).trans ((congrArg leg (unique_from_open o.open_ _ _)).trans
      (leg_post o.arrow v).symm)
  obtain ⟨s,hs,hc⟩ := cover g t
  refine detect_move ((read o l).comp z rfl) ((step M a).comp (read t m) eq) s hs ?_ i x
  intro r hr
  obtain ⟨W,w,D,hw,_⟩ := hc ⟨r,hr⟩
  let u := Move.unit (exists_extension (applyTest w)).some C
  let m' := m.comp u (leg_post g w)
  let z' := z.comp u (applyTest_comp v w).symm
  refine ⟨W,w,hw,_,u,fun j y => ?_⟩
  have hd := read_on o l (v ≫ w) z' (o.post (v ≫ w)) (D.smaller a) m'
    (by rw [← Category.assoc,h]) (fun k b => congrArg (u.app k) (hz k b)) j y
  exact hd.trans ((D.smaller_apply (t.post w) m' a _ j y).trans (D.read_apply t m w u j _).symm)

theorem read_pre {T : Labels Y} {p : chartTest T ⟶ U} (a : T ⟶ L)
    (m : Move (leg p) (objAt M T) A) (e : asTest a ≫ f = p)
    (hm : ∀ j y, l.app j ((step M a).app j y) = m.app j y) (i x) :
    (read o m).app i x = (read o l).app i x := by
  obtain ⟨s,hs,hc⟩ := cover f o
  refine detect_move (read o m) (read o l) s hs ?_ i x
  intro r hr
  obtain ⟨W,w,D,hw,_⟩ := hc ⟨r,hr⟩
  let u := Move.unit (exists_extension (applyTest w)).some A
  let m' := m.comp u (leg_post p w)
  let l' := l.comp u (leg_post f w)
  have eq : asTest a ≫ f ≫ w = p ≫ w := by rw [← Category.assoc,e]
  refine ⟨W,w,hw,_,u,fun j y => ?_⟩
  exact ((D.pre a eq).read_apply o m w u j y).trans
    ((D.pre_apply (o.post w) l' a eq m' (fun k b => congrArg (u.app k) (hm k b)) j y).trans
      (D.read_apply o l w u j y).symm)

/-- An evaluation on any one affine étale chart canonically supplies
all the identifications on affine open charts over its receiving test. -/
@[expose] def profile (l : Move (leg f) (objAt M L) A) : Profile M U where
  X := A
  read g b t := read t (l.comp b (leg_post f g))
  law g b o h c t u a w z hz := read_law o (l.comp b (leg_post f g)) u z t
    (l.comp c (leg_post f h)) a (by rw [Category.assoc,w]) (fun i x => hz i (l.app i x))

end Link

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Existence of an
evaluation of an étale crystal on every smooth affine test, with its
changes to all charts lying over affine opens. -/
theorem profile_exists (M : Cart (overLabels Y)) (U : Test Y) : Nonempty (Profile M U) := by
  obtain ⟨s,hs,h⟩ := open_cover U
  have get (i : s) : Nonempty (PieceSystem M U i.val) := by
    obtain ⟨V,f,L,hf,⟨o⟩⟩ := h i
    let a := Move.unit (exists_extension (leg o.arrow)).some (objAt M L)
    exact ⟨⟨V,f,hf,Link.profile a⟩⟩
  let P := fun i => (get i).some
  obtain ⟨X,⟨H⟩⟩ := equipped P hs
  exact ⟨H.profile hs⟩

end Rows
end Masullo.Complete.Crystals.EtaleDescent
