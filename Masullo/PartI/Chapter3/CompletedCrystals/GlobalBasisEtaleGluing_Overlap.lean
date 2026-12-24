module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Edges
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Category

/-! # Commutativity on the scheme-theoretic double overlaps -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {F : Geometric.Family Y} {U V W : Test Y}
attribute [local instance] chartsEquiv testsEquiv

section
variable {A B Z : SmSch} (p : Z ⟶ A) (q : Z ⟶ B)
  {L L' : HatCrys A} {N N' : HatCrys B}

private theorem switch {C : Type*} [Category* C] {T T' R R' T₁ T₂ R₁ R₂ : C}
    (a : T ≅ T₁) (b : R ≅ R₁) (c : T' ≅ T₂) (d : R' ≅ R₂)
    (e : T ⟶ R) (e' : T' ⟶ R') (x : T ⟶ T') (y : R ⟶ R')
    (u : T₁ ⟶ T₂) (v : R₁ ⟶ R₂) (h : x ≫ c.hom = a.hom ≫ u) (k : y ≫ d.hom = b.hom ≫ v) :
    e ≫ y = x ≫ e' ↔
      (a.inv ≫ e ≫ b.hom) ≫ v = u ≫ (c.inv ≫ e' ≫ d.hom) := by
  rw [← cancel_epi a.hom,← Category.assoc,a.hom_inv_id_assoc,Category.assoc,
    ← k,← Category.assoc a.hom,← h,Category.assoc,c.hom_inv_id_assoc,
    ← Category.assoc,← Category.assoc,cancel_mono]

theorem unpack_comm (e : (GlobalPull.pullHat p).obj L ≅ (GlobalPull.pullHat q).obj N)
    (e' : (GlobalPull.pullHat p).obj L' ≅ (GlobalPull.pullHat q).obj N')
    (m : L ⟶ L') (n : N ⟶ N') :
    e.hom ≫ (GlobalPull.pullHat q).map n = (GlobalPull.pullHat p).map m ≫ e'.hom ↔
      (unpack p q e).hom ≫ (TestPull.pull q).map ((allTests _).map n) =
        (TestPull.pull p).map ((allTests _).map m) ≫ (unpack p q e').hom := by
  rw [← (allTests Z).map_injective.eq_iff,Functor.map_comp,Functor.map_comp]
  exact switch (onMember p L) (onMember q N) (onMember p L') (onMember q N')
    ((allTests Z).map e.hom) ((allTests Z).map e'.hom) _ _ _ _
    (member_natural p m) (member_natural q n)

variable {X X' : Cart (rings A)} {B₁ B₂ : Cart (rings B)}

private theorem onPair
    (e : (TestPull.pull p).obj X ≅ (TestPull.pull q).obj B₁)
    (e' : (TestPull.pull p).obj X' ≅ (TestPull.pull q).obj B₂)
    (m : X ⟶ X') (n : B₁ ⟶ B₂)
    (w : e.hom ≫ (TestPull.pull q).map n = (TestPull.pull p).map m ≫ e'.hom)
    (T : Test Z) {v : Spec T.pres.ring.obj ⟶ A.obj} {u : Spec T.pres.ring.obj ⟶ B.obj}
    (h : T.into ≫ p.hom = v) (k : T.into ≫ q.hom = u) :
    (readAt p q e T h k).hom ≫ (row (Y := B) ⟨T.pres,u⟩).map n =
      (row (Y := A) ⟨T.pres,v⟩).map m ≫ (readAt p q e' T h k).hom := by
  subst v u
  have a := congrArg ((row T).map) w
  rw [Functor.map_comp,Functor.map_comp] at a
  exact a

end

namespace Edges
variable {M N : ∀ i, HatCrys (F.U i)} (e : Edges F M) (e' : Edges F N)
  (m : ∀ i, M i ⟶ N i)

open Overlap

private theorem onDouble (i j : F.I) (T : Test (double F i j)) :
    readPair (first F i j) (second F i j)
      (unpack (first F i j) (second F i j) (e.app i j)) T = e.eval (left T) (right T) := by
  have w : ((left T).pair (right T)).into = T.into :=
    pullback.hom_ext ((left T).fst (right T)) ((left T).snd (right T))
  let h := unpack (first F i j) (second F i j) (e.app i j)
  have aux (u : Spec T.pres.ring.obj ⟶ (double F i j).obj)
      (a : u ≫ (first F i j).hom = (left T).v)
      (b : u ≫ (second F i j).hom = (right T).v) (k : u = T.into) :
      readPair (first F i j) (second F i j) h T =
        readAt (first F i j) (second F i j) h ⟨T.pres,u⟩ a b := by
    subst u
    rfl
  exact aux _ ((left T).fst (right T)) ((left T).snd (right T)) w

/-- The ordinary commutativity constraint on the double fibre products. -/
@[expose] def Commutes : Prop :=
  ∀ i j, (e.app i j).hom ≫ (GlobalPull.pullHat (second F i j)).map (m j) =
    (GlobalPull.pullHat (first F i j)).map (m i) ≫ (e'.app i j).hom

theorem commutes_iff : e.Commutes e' m ↔ ∀ {U : Test Y} (a b : Leg F U),
    (e.eval a b).hom ≫ legMap m b = legMap m a ≫ (e'.eval a b).hom := by
  constructor
  · intro h U a b
    have w := (unpack_comm (first F a.i b.i) (second F a.i b.i)
      (L := M a.i) (L' := N a.i) (N := M b.i) (N' := N b.i)
      (e.app a.i b.i) (e'.app a.i b.i) (m a.i) (m b.i)).mp
      (h a.i b.i)
    exact onPair (first F a.i b.i) (second F a.i b.i) _ _ _ _ w (a.pair b) (a.fst b) (a.snd b)
  · intro h i j
    apply (unpack_comm (first F i j) (second F i j)
      (L := M i) (L' := N i) (N := M j) (N' := N j)
      (e.app i j) (e'.app i j) (m i) (m j)).mpr
    apply rows_ext
    intro T
    rw [Functor.map_comp,Functor.map_comp]
    have k := h (left T) (right T)
    rw [← e.onDouble,← e'.onDouble] at k
    exact k

end Edges

end Masullo.Complete.Crystals.GlobalBasis
