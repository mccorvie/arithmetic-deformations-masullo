module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Aligned

/-! # Functoriality of the comparisons read on target opens -/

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

namespace Profile
variable (P : Profile M U) (Q : Profile M V) (T : Profile M W)
  {f : U ⟶ V} {g : V ⟶ W}

theorem read_ext {C : Cart (levelsAt V)} (f : U ⟶ V) (b c : Move (applyTest f) P.X C)
    (o : OpenAt L V) (h : ∀ j y, b.app j y = c.app j y) (i x) :
    (P.read f b o).app i x = (P.read f c o).app i x :=
  (idle_app C i _).symm.trans
    (P.same_chart f b o f c o (𝟙 V) (Category.comp_id _) (idle C)
      (fun k y => (idle_app C k _).trans (h k y)) i x)

theorem unique {a b : Move (applyTest f) P.X Q.X}
    (ha : P.Respects Q f a) (hb : P.Respects Q f b) (i x) : a.app i x = b.app i x := by
  obtain ⟨s,hs,h⟩ := open_cover V
  refine detect_move a b s hs ?_ i x
  intro r hr
  obtain ⟨W,g,L,hg,⟨o⟩⟩ := h ⟨r,hr⟩
  let c := Move.unit (exists_extension (applyTest g)).some Q.X
  exact ⟨W,g,hg,_,c,P.aligned_unique Q f
    (a := a.comp c (applyTest_comp f g).symm)
    (a' := b.comp c (applyTest_comp f g).symm) (b := c) (o := o) (t := o)
    (ha g c o) (hb g c o)⟩

theorem respects_comp {a : Move (applyTest f) P.X Q.X} {b : Move (applyTest g) Q.X T.X}
    (ha : P.Respects Q f a) (hb : Q.Respects T g b)
    {h : U ⟶ W} (w : f ≫ g = h) :
    P.Respects T h (a.comp b ((applyTest_comp f g).symm.trans (congrArg applyTest w))) := by
  subst h
  intro R L C k c o
  let d := b.comp c (applyTest_comp g k).symm
  let z := a.comp b (applyTest_comp f g).symm
  intro i x
  have e := P.same_chart (f ≫ g ≫ k) (a.comp d (applyTest_comp f (g ≫ k)).symm) o
    ((f ≫ g) ≫ k) (z.comp c (applyTest_comp (f ≫ g) k).symm) o (𝟙 R)
    (by rw [Category.comp_id,Category.assoc]) (idle C) (fun _ _ => idle_app _ _ _) i x
  refine (P.read_ext _ _ (z.comp c (applyTest_comp (f ≫ g) k).symm) o
    (fun _ _ => rfl) i x).trans ?_
  exact e.symm.trans ((idle_app _ _ _).trans ((ha _ d o i x).trans (hb _ c o i x)))

theorem respects_id : P.Respects P (𝟙 U) (idle P.X) := by
  intro V L C g b o i x
  have h := P.same_chart (𝟙 U ≫ g) ((idle P.X).comp b (applyTest_comp (𝟙 U) g).symm) o
    g b o (𝟙 V) (by rw [Category.comp_id,Category.id_comp]) (idle C)
    (fun j y => (idle_app C j _).trans (congrArg (b.app j) (idle_app _ j _))) i x
  exact (idle_app C i _).symm.trans h

/-- The unique comparison compatible with evaluation on open charts. -/
def transport (f : U ⟶ V) : Move (applyTest f) P.X Q.X := (P.transfer Q f).choose

theorem transport_respects (f : U ⟶ V) : P.Respects Q f (P.transport Q f) :=
  (P.transfer Q f).choose_spec

theorem transport_id (i x) : (P.transport P (𝟙 U)).app i x = x :=
  (P.unique P (P.transport_respects P (𝟙 U)) P.respects_id i x).trans (idle_app _ _ _)

theorem transport_comp (f : U ⟶ V) (g : V ⟶ W) {h : U ⟶ W} (w : f ≫ g = h) (i x) :
    (Q.transport T g).app i ((P.transport Q f).app i x) = (P.transport T h).app i x :=
  P.unique T (P.respects_comp Q T (P.transport_respects Q f) (Q.transport_respects T g) w)
    (P.transport_respects T h) i x

/-- Any extension of scalars inherits the evaluation maps. -/
@[expose] def extend {C : Cart (levelsAt V)} (f : U ⟶ V) (a : Move (applyTest f) P.X C) :
    Profile M V where
  X := C
  read g b o := P.read (f ≫ g) (a.comp b (applyTest_comp f g).symm) o
  law g b o h c t u e w z hz i x :=
    P.law (f ≫ g) (a.comp b (applyTest_comp f g).symm) o
      (f ≫ h) (a.comp c (applyTest_comp f h).symm) t u e (by rw [Category.assoc,w]) z (fun j y => hz j (a.app j y)) i x

theorem transport_extend {C : Cart (levelsAt V)} (f : U ⟶ V)
    (a : Move (applyTest f) P.X C) (i x) :
    (P.transport (P.extend f a) f).app i x = a.app i x :=
  P.unique (P.extend f a) (P.transport_respects _ f)
    (show P.Respects (P.extend f a) f a from fun _ _ _ _ _ => rfl) i x

end Profile
end Rows
end Masullo.Complete.Crystals.EtaleDescent
