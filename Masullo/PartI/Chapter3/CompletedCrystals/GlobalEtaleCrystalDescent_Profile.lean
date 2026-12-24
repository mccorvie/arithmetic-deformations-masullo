module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_View
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Independence

/-! # A system with compatible evaluations in target affine opens -/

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

/-- An open chart through which a test factors, including the list map. -/
structure OpenAt (L : Labels Y) (V : Test Y) where
  open_ : IsOpenImmersion (chartTest L).into
  arrow : chartTest L ⟶ V

@[expose] def OpenAt.post (o : OpenAt L V) (u : V ⟶ W) : OpenAt L W :=
  ⟨o.open_,o.arrow ≫ u⟩

theorem open_cover (U : Test Y) :
    ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
      ∀ r : s, ∃ (V : Test Y) (f : U ⟶ V) (L : Labels Y),
        IsPrincipal r.val f ∧ Nonempty (OpenAt L V) := by
  obtain ⟨s,hs,h⟩ := common_cover (Y := Y) (fun i : Empty => i.elim) U
    (fun i => i.elim) (fun i => i.elim)
  refine ⟨s,hs,fun r => ?_⟩
  obtain ⟨V,f,L,k,hf,hL,_⟩ := h r r.property
  exact ⟨V,f,L,hf,⟨⟨hL,k⟩⟩⟩

theorem pair_cover (o : OpenAt L U) (t : OpenAt N U) :
    ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
      ∀ r ∈ s, ∃ (V : Test Y) (f : U ⟶ V) (T : Labels Y),
        IsPrincipal r f ∧ Nonempty (OpenAt T V) ∧ Nonempty (L ⟶ T) ∧ Nonempty (N ⟶ T) := by
  let pair : Bool → Labels Y := fun b => cond b L N
  have h : ∀ i, IsOpenImmersion (chartTest (pair i)).into :=
    fun b => by cases b; exact t.open_; exact o.open_
  have w : ∀ i, Set.range U.into ⊆ Set.range (chartTest (pair i)).into := by
    intro i
    have e : Nonempty (chartTest (pair i) ⟶ U) := by
      cases i
      · exact ⟨t.arrow⟩
      · exact ⟨o.arrow⟩
    obtain ⟨f⟩ := e
    rw [← f.over]
    exact fun _ ⟨x,hx⟩ => ⟨Spec.map f.val.base.hom x,hx⟩
  obtain ⟨s,hs,hc⟩ := common_cover pair U h w
  refine ⟨s,hs,fun r hr => ?_⟩
  obtain ⟨V,f,T,k,hf,hT,a⟩ := hc r hr
  exact ⟨V,f,T,hf,⟨⟨hT,k⟩⟩,a true,a false⟩

/-- A local object equipped with its evaluations after every change
of test into an affine open. The compatibility includes both changing
the test and refining the target chart. -/
structure Profile (M : Cart (overLabels Y)) (U : Test Y) where
  X : Cart (levelsAt U)
  read {V : Test Y} {L : Labels Y} {C : Cart (levelsAt V)} (f : U ⟶ V)
    (b : Move (applyTest f) X C) (o : OpenAt L V) :
    Move (leg o.arrow) (objAt M L) C
  law {V W : Test Y} {L N : Labels Y} {C : Cart (levelsAt V)} {D : Cart (levelsAt W)}
    (f : U ⟶ V) (b : Move (applyTest f) X C) (o : OpenAt L V)
    (g : U ⟶ W) (c : Move (applyTest g) X D) (t : OpenAt N W)
    (u : V ⟶ W) (a : L ⟶ N) (h : f ≫ u = g) (z : Move (applyTest u) C D)
    (hz : ∀ i x, z.app i (b.app i x) = c.app i x) (i x) :
    z.app i ((read f b o).app i x) = (read g c t).app i ((step M a).app i x)

theorem step_id (M : Cart (overLabels Y)) (L : Labels Y) (i x) :
    (step M (𝟙 L)).app i x = x := by
  change M.obj.map (𝟙 (op (op (L,i.unop.unop)))) x = _
  simp only [PresheafOfModules.map_id]
  rfl

theorem applyTest_id (V : Test Y) : applyTest (𝟙 V) = 𝟙 (levelsAt V) :=
  congrArg (Functor.whiskerLeft (opOpEquivalence Shape).functor) (substMod_id V.pres)

theorem idle_exists (B : Cart (levelsAt U)) :
    ∃ b : Move (applyTest (𝟙 U)) B B, ∀ i x, b.app i x = x := by
  rw [applyTest_id]
  refine ⟨⟨fun _ x => x,?_,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  intro i
  have h := (base_iff _ _).mpr (B.property.1 (𝟙 i))
  have e : (fun x => B.obj.map (𝟙 i) x : B.obj.obj i → B.obj.obj i) = fun x => x := by
    funext x
    simp only [PresheafOfModules.map_id]
    rfl
  rw [e,CategoryTheory.Functor.map_id] at h
  exact h

def idle (B : Cart (levelsAt U)) : Move (applyTest (𝟙 U)) B B := (idle_exists B).choose

theorem idle_app (B : Cart (levelsAt U)) (i x) : (idle B).app i x = x :=
  (idle_exists B).choose_spec i x

namespace Profile
variable (P : Profile M U) {C : Cart (levelsAt V)} {D : Cart (levelsAt W)}

theorem same_chart (f : U ⟶ V) (b : Move (applyTest f) P.X C) (o : OpenAt L V)
    (g : U ⟶ W) (c : Move (applyTest g) P.X D) (t : OpenAt L W)
    (u : V ⟶ W) (h : f ≫ u = g) (z : Move (applyTest u) C D)
    (hz : ∀ i x, z.app i (b.app i x) = c.app i x) (i x) :
    z.app i ((P.read f b o).app i x) = (P.read g c t).app i x :=
  (P.law f b o g c t u (𝟙 L) h z hz i x).trans (congrArg _ (step_id M L i x))

theorem distinguish (f : U ⟶ V) (b c : Move (applyTest f) P.X C)
    (o : OpenAt L V) (h : ∀ i x, (P.read f b o).app i x = (P.read f c o).app i x) (i x) :
    b.app i x = c.app i x := by
  obtain ⟨e,he⟩ := b.compare c
  let z := (idle C).post e
  have hz (j y) : z.app j (b.app j y) = c.app j y :=
    (congrArg (e.hom.hom.app j) (idle_app C _ _)).trans (he j y)
  have eq : e.hom = 𝟙 C := (P.read f b o).ext _ _ fun j y =>
    (congrArg (e.hom.hom.app j) (idle_app C _ _).symm).trans
      ((P.same_chart f b o f c o (𝟙 V) (Category.comp_id _) z hz j y).trans (h j y).symm)
  exact (congrArg (fun l => l.hom.app i (b.app i x)) eq.symm).trans (he i x)

end Profile
end Rows
end Masullo.Complete.Crystals.EtaleDescent
