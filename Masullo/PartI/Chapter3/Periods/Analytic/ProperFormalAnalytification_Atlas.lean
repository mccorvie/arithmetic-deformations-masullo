module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Descent
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Gluing

/-!
# Gluing charts over a scheme

The overlap is the largest open where the same algebraic morphism
is locally represented in both charts. We verify the cocycle on actual
pullbacks, by uniqueness in each receiving chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open AlgebraicGeometry (Scheme)

namespace Patch

variable {Y : Scheme.{0}} (P Q : Patch Y)

/-- The locus in P where the map to the scheme is locally represented in Q. -/
def shared : Opens P.X where
  carrier := {x | ∃ (T : PreAdicSpace.{0}) (a : T ⟶ P.X) (b : T ⟶ Q.X),
    IsOpenImmersion a ∧ x ∈ Set.range a.base ∧ P.Along Q (𝟙 Y) a b}
  is_open' := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨T, a, b, ha, hx, h⟩
    exact ⟨_, fun _ hy => ⟨T, a, b, ha, hy, h⟩, a.isOpenEmbedding.isOpen_range, hx⟩

/-- A matching test point lies on the overlap, even for a test morphism
which is not an open immersion. -/
@[expose] def Recognizes : Prop :=
  ∀ {B : Test} (a : B.space.obj ⟶ P.X) (b : B.space.obj ⟶ Q.X),
    P.alg a = Q.alg b → Set.range a.base ⊆ (P.shared Q : Set P.X)

theorem mem_shared {T : PreAdicSpace.{0}} (a : T ⟶ P.X) (b : T ⟶ Q.X)
    [IsOpenImmersion a] (h : P.Along Q (𝟙 Y) a b) :
    Set.range a.base ⊆ (P.shared Q : Set P.X) :=
  fun _ hx => ⟨T, a, b, inferInstance, hx, h⟩

theorem range_shared (h : P.Recognizes Q) {T : PreAdicSpace.{0}} {a : T ⟶ P.X}
    {b : T ⟶ Q.X} (e : P.Along Q (𝟙 Y) a b) :
    Set.range a.base ⊆ (P.shared Q : Set P.X) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨B, u, _, ⟨y, rfl⟩, he⟩ := e x
  rw [Category.comp_id] at he
  exact h _ _ he ⟨y, rfl⟩

/-- The intersection viewed from the first chart. -/
@[expose] def V := P.X.restrict (P.shared Q).isOpenEmbedding

/-- Inclusion of the intersection. -/
def fst : P.V Q ⟶ P.X := P.X.ofRestrict (P.shared Q).isOpenEmbedding

instance fst_open : IsOpenImmersion (P.fst Q) := IsOpenImmersion.ofRestrict P.X (P.shared Q).isOpenEmbedding

theorem adic_V : isAdic (P.V Q) := isAdic_restrict _ P.adic

theorem range_fst : Set.range (P.fst Q).base = (P.shared Q : Set P.X) := by
  have h := AdicSpace.range_ofRestrict ⟨P.X, P.adic⟩ (P.shared Q)
  rw [AdicSpace.ofRestrict_hom] at h
  exact h

private theorem second_exists : ∃ b : P.V Q ⟶ Q.X, P.Along Q (𝟙 Y) (P.fst Q) b := by
  have loc (x : P.V Q) : ∃ (B : Test) (u : B.space.obj ⟶ P.V Q) (v : B.space.obj ⟶ Q.X),
      IsOpenImmersion u ∧ x ∈ Set.range u.base ∧ P.Along Q (𝟙 Y) (u ≫ P.fst Q) v := by
    have hx : (P.fst Q).base x ∈ (P.shared Q : Set P.X) := by
      rw [← range_fst]; exact ⟨x, rfl⟩
    obtain ⟨T, a, b, ha, hx, h⟩ := hx
    obtain ⟨B, u, w, hu, hx, hw⟩ := Local.refineAt (P.adic_V Q) (P.fst Q) a hx
    exact ⟨B, u, w ≫ b, hu, hx, by rw [hw]; exact h.pull B.space.property w⟩
  choose B u v hu hx hv using loc
  have compat (i j : P.V Q) (T : PreAdicSpace.{0}) (ht : isAdic T)
      (a : T ⟶ (B i).space.obj) (b : T ⟶ (B j).space.obj) (h : a ≫ u i = b ≫ u j) :
      a ≫ v i = b ≫ v j := by
    have h₁ := (hv i).pull ht a
    rw [← Category.assoc, h, Category.assoc] at h₁
    exact (h₁.compare ((hv j).pull ht b)).eq ht
  obtain ⟨f, hf⟩ := Local.glue (P.adic_V Q) u v (fun i => ⟨i, hx i⟩) compat
  refine ⟨f, Along.localize fun x => ⟨_, u x, hu x, hx x, ?_⟩⟩
  rw [hf]
  exact hv x

/-- The second projection of the intersection. -/
def snd := (P.second_exists Q).choose

theorem agreement : P.Along Q (𝟙 Y) (P.fst Q) (P.snd Q) := (P.second_exists Q).choose_spec

/-- Universal property of the constructed overlap. -/
theorem factor (h : P.Recognizes Q) {T : PreAdicSpace.{0}} (ht : isAdic T)
    {a : T ⟶ P.X} {b : T ⟶ Q.X} (e : P.Along Q (𝟙 Y) a b) :
    ∃ u : T ⟶ P.V Q, u ≫ P.fst Q = a ∧ u ≫ P.snd Q = b := by
  have hs := P.range_shared Q h e
  rw [← range_fst] at hs
  let u := IsOpenImmersion.lift (P.fst Q) a hs
  have hu : u ≫ P.fst Q = a := IsOpenImmersion.lift_fac _ _ _
  have hh := (P.agreement Q).pull ht u
  rw [hu] at hh
  exact ⟨u, hu, (hh.compare e).eq ht⟩

end Patch

/-- An atlas of open analytic charts, with overlaps detected by affinoid maps. -/
structure Atlas (Y : Scheme.{0}) where
  I : Type
  U : I → Patch Y
  recognize : ∀ i j, (U i).Recognizes (U j)

namespace Atlas

variable {Y : Scheme.{0}} (D : Atlas Y)

local notation "piece" i:max => Patch.X (U D i)
local notation "meetAt" i:max j:max => Patch.V (U D i) (U D j)
local notation "a" i:max j:max => Patch.fst (U D i) (U D j)
local notation "b" i:max j:max => Patch.snd (U D i) (U D j)

section Overlaps

private theorem flip_exists (i j : D.I) : ∃ t : meetAt i j ⟶ meetAt j i,
    t ≫ a j i = b i j ∧ t ≫ b j i = a i j :=
  (D.U j).factor (D.U i) (D.recognize j i) ((D.U i).adic_V (D.U j))
    ((D.U i).agreement _).symm

private def flip (i j : D.I) := (D.flip_exists i j).choose

private theorem flip_fst (i j : D.I) : D.flip i j ≫ a j i = b i j :=
  (D.flip_exists i j).choose_spec.1

private theorem flip_snd (i j : D.I) : D.flip i j ≫ b j i = a i j :=
  (D.flip_exists i j).choose_spec.2

private theorem flip_id (i : D.I) : D.flip i i = 𝟙 _ := by
  rw [← cancel_mono (a i i), flip_fst, Category.id_comp]
  exact ((D.U i).agreement _).symm.eq ((D.U i).adic_V _)

private theorem diagonal (i : D.I) : IsIso (a i i) := by
  obtain ⟨u, hu, _⟩ := (D.U i).factor _ (D.recognize i i) (D.U i).adic
    (Patch.Along.refl (D.U i).adic (𝟙 _))
  exact ⟨u, by rw [← cancel_mono (a i i), Category.assoc, hu, Category.id_comp, Category.comp_id],
    hu⟩

local notation "pb" i:max j:max k:max => pullback (a i j) (a i k)
local notation "p₁" i:max j:max k:max => pullback.fst (a i j) (a i k)
local notation "p₂" i:max j:max k:max => pullback.snd (a i j) (a i k)

private theorem third (i j k : D.I) :
    ∃ t : pb i j k ⟶ meetAt j k, t ≫ a j k = p₁ i j k ≫ b i j ∧ t ≫ b j k = p₂ i j k ≫ b i k := by
  have ht := isAdic_of_isOpenImmersion (D.U i).adic (p₁ i j k ≫ a i j)
  have h := ((D.U i).agreement (D.U j)).pull ht (p₁ i j k)
  rw [pullback.condition] at h
  exact (D.U j).factor _ (D.recognize j k) ht
    (h.compare (((D.U i).agreement _).pull ht (p₂ i j k)))

private def rot (i j k : D.I) : pb i j k ⟶ pb j k i :=
  pullback.lift (D.third i j k).choose (p₁ i j k ≫ D.flip i j)
    (by rw [Category.assoc, flip_fst]; exact (D.third i j k).choose_spec.1)

private theorem rot_snd (i j k : D.I) :
    D.rot i j k ≫ p₂ j k i = p₁ i j k ≫ D.flip i j := pullback.lift_snd _ _ _

private theorem rot_first (i j k : D.I) :
    D.rot i j k ≫ p₁ j k i ≫ a j k = p₁ i j k ≫ b i j := by
  rw [← Category.assoc, rot, pullback.lift_fst]
  exact (D.third i j k).choose_spec.1

private theorem rot_second (i j k : D.I) :
    D.rot i j k ≫ p₁ j k i ≫ b j k = p₂ i j k ≫ b i k := by
  rw [← Category.assoc, rot, pullback.lift_fst]
  exact (D.third i j k).choose_spec.2

private theorem cycle (i j k : D.I) :
    D.rot i j k ≫ D.rot j k i ≫ D.rot k i j = 𝟙 _ := by
  rw [← cancel_mono (p₁ i j k ≫ a i j), Category.id_comp, Category.assoc, Category.assoc,
    rot_first, rot_second, ← Category.assoc, rot_snd, Category.assoc, flip_snd]

end Overlaps

/-- The overlap diagram for TauCeti's gluing construction. -/
def glue : PreAdicSpace.GlueData.{0} where
  J := D.I
  U i := piece i
  V ij := meetAt ij.1 ij.2
  f i j := a i j
  f_id := D.diagonal
  t := D.flip
  t_id := D.flip_id
  t' := D.rot
  t_fac := D.rot_snd
  cocycle := D.cycle
  f_open _ _ := inferInstance

/-- The glued adic space. -/
def space : AdicSpace.{0} :=
  ⟨D.glue.toGlueData.glued, D.glue.isAdic_glued_iff.mpr (fun i => (D.U i).adic)⟩

/-- The chart maps into the glued adic space. -/
def incl (i : D.I) : piece i ⟶ D.space.obj := D.glue.toGlueData.ι i

instance incl_open (i : D.I) : IsOpenImmersion (D.incl i) := D.glue.ι_isOpenImmersion i

theorem cover (x : D.space.obj) : ∃ i, x ∈ Set.range (D.incl i).base :=
  D.glue.ι_jointly_surjective x

theorem gluing (i j : D.I) : b i j ≫ D.incl j = a i j ≫ D.incl i := by
  rw [← D.flip_fst, Category.assoc]
  exact D.glue.toGlueData.glue_condition i j

theorem eq_of_match {T : PreAdicSpace.{0}} (ht : isAdic T) {i j : D.I}
    {u : T ⟶ piece i} {v : T ⟶ piece j} (h : (D.U i).Along (D.U j) (𝟙 Y) u v) :
    u ≫ D.incl i = v ≫ D.incl j := by
  obtain ⟨w, hu, hv⟩ := (D.U i).factor _ (D.recognize i j) ht h
  rw [← hu, ← hv, Category.assoc, Category.assoc, gluing]

theorem match_of_eq {T : PreAdicSpace.{0}} (ht : isAdic T) {i j : D.I}
    {u : T ⟶ piece i} {v : T ⟶ piece j} (h : u ≫ D.incl i = v ≫ D.incl j) :
    (D.U i).Along (D.U j) (𝟙 Y) u v := by
  let c := PullbackCone.mk u v h
  let w : T ⟶ meetAt i j := (D.glue.vPullbackConeIsLimit i j).lift c
  have h₁ : w ≫ a i j = u := (D.glue.vPullbackConeIsLimit i j).fac c .left
  have h₂ : w ≫ D.flip i j ≫ a j i = v := (D.glue.vPullbackConeIsLimit i j).fac c .right
  rw [flip_fst] at h₂
  have hh := ((D.U i).agreement (D.U j)).pull ht w
  rw [h₁, h₂] at hh
  exact hh

end Atlas

end Masullo.Foundations.PrismaticSite.Analytification
