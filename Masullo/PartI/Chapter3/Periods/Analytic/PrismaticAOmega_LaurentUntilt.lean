module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentUntilt_Chart
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SharpResidue

/-!
# The mixed Laurent square from the completed square on the tilt

Paper: Complete I.3.5.3.1, pp. 102–103.
Both restrictions commute with the maps from the mixed base and induce
the actual completion restrictions under the integral tilt identifications.
The comparison with residues of ordinary stages remains a separate input.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber Perfectoid SharpResidue UniformSpace
open scoped Classical

section Square

variable {p : ℕ} [Fact p.Prime]
  {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D] [PerfectRing D p]
  {F : Type*} [CommRing F] [UniformSpace F] [IsUniformAddGroup F] [IsTopologicalRing F]
  [IsTateRing F] [CompleteSpace F] [T2Space F] [PerfectRing F p]
  {G : Type*} [CommRing G] [UniformSpace G] [IsUniformAddGroup G] [IsTopologicalRing G]
  [IsTateRing G] [CompleteSpace G] [T2Space G] [PerfectRing G p]

/-- A mixed restriction over the base which tilts to a specified map. -/
structure Leg {B : MixedPair p} {Q : Pair D} {R : Pair F}
    (X : Datum p Q) (Y : Datum p R)
    (i : Pair.Hom B.pair X.mixed.pair) (j : Pair.Hom B.pair Y.mixed.pair)
    (u : D →+* F) where
  map : Pair.Hom X.mixed.pair Y.mixed.pair
  commutes : map.toRingHom.comp i.toRingHom = j.toRingHom
  tiltSquare : ∀ a : Q.plus,
    (Y.identify (tiltMap map (X.identify.symm a)) : F) = u a

/-- The mixed square indexed by the two specified ambient maps. -/
structure Square (B : MixedPair p) (Q : Pair D) (R : Pair F) (O : Pair G)
    (l : D →+* G) (r : F →+* G) where
  X : Datum p Q
  Y : Datum p R
  U : Datum p O
  toLeft : Pair.Hom B.pair X.mixed.pair
  toRight : Pair.Hom B.pair Y.mixed.pair
  toOverlap : Pair.Hom B.pair U.mixed.pair
  left : Leg X U toLeft toOverlap l
  right : Leg Y U toRight toOverlap r

variable {B : MixedPair p} {Q : Pair D} {R : Pair F}

/-- The restriction on residues is induced by the constructed mixed map. -/
@[expose] def Leg.modMap {X : Datum p Q} {Y : Datum p R}
    {i : Pair.Hom B.pair X.mixed.pair} {j : Pair.Hom B.pair Y.mixed.pair}
    {u : D →+* F} (g : Leg X Y i j u) :
    ModP X.mixed.pair.plus p →+* ModP Y.mixed.pair.plus p :=
  ModP.map p (g.map.toRingHom.restrict _ _ g.map.map_mem_plus)

/-- Make one leg using the equality of the two images of the base generator. -/
@[expose] def Base.leg [IsTateRing (uniformTilt p B.carrier)] (b : Base B)
    (f : Pair.Hom (B.pair.tilt (p := p)) Q) (k : Pair.Hom (B.pair.tilt (p := p)) R)
    (g : Pair.Hom Q R) (h : g.toRingHom.comp f.toRingHom = k.toRingHom) :
    Leg (b.chart f) (b.chart k) (b.structureMap f) (b.structureMap k) g.toRingHom where
  map := (b.chart f).map (b.chart k) g (b.image_eq f k g h)
  commutes := b.map_commutes f k g h
  tiltSquare := (b.chart f).tiltSquare (b.chart k) g (b.image_eq f k g h)

end Square

section Laurent

variable {p : ℕ} [Fact p.Prime] {B : MixedPair p} [IsTateRing (uniformTilt p B.carrier)]
  (b : Base B) (P : PairOfDefinition (uniformTilt p B.carrier)) (f : uniformTilt p B.carrier)
  (L R H : Type*) [CommRing L] [Algebra (uniformTilt p B.carrier) L]
  [IsLocalization.Away (1 : uniformTilt p B.carrier) L]
  [CommRing R] [Algebra (uniformTilt p B.carrier) R] [IsLocalization.Away f R]
  [CommRing H] [Algebra (uniformTilt p B.carrier) H] [IsLocalization.Away f H]

local notation "A" => uniformTilt p B.carrier
local notation "Q" => B.pair.tilt (p := p)
local notation "T" => ({1, f * f} : Finset (A))
local notation "Tl" => (Singleton.singleton f : Finset (A))
local notation "Tr" => ({1} : Finset (A))

/-- The three primitive untilts of the Laurent completions, with their actual
mixed restrictions and both integral tilt squares. -/
@[expose] def square
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr f R)
    (w : P.HasDenominatorPower T f H) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L d
    letI := P.perfectRing_completion_locTopology Tl 1 L d (tiltZero B)
    letI := P.locUniformSpace Tr f R e
    letI := P.isUniformAddGroup_locUniformSpace Tr f R e
    letI := P.isTopologicalRing_locUniformSpace Tr f R e
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tr f R e
    letI := P.perfectRing_completion_locTopology Tr f R e (tiltZero B)
    letI := P.locUniformSpace T f H w
    letI := P.isUniformAddGroup_locUniformSpace T f H w
    letI := P.isTopologicalRing_locUniformSpace T f H w
    letI := P.isTateRing_completion_locTopology_of_isTateRing T f H w
    letI := P.perfectRing_completion_locTopology T f H w (tiltZero B)
    Square B (localPair P Q Tl 1 L hI d) (localPair P Q Tr f R hI e)
      (localPair P Q T f H hI w)
      (P.restrictionRingHom Tl 1 L d T f H w f (one_mul f).symm (by simp))
      (P.restrictionRingHom Tr f R e T f H w 1 (mul_one f).symm (by simp)) :=
  letI := P.locUniformSpace Tl 1 L d
  letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
  letI := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L d
  letI := P.perfectRing_completion_locTopology Tl 1 L d (tiltZero B)
  letI := P.locUniformSpace Tr f R e
  letI := P.isUniformAddGroup_locUniformSpace Tr f R e
  letI := P.isTopologicalRing_locUniformSpace Tr f R e
  letI := P.isTateRing_completion_locTopology_of_isTateRing Tr f R e
  letI := P.perfectRing_completion_locTopology Tr f R e (tiltZero B)
  letI := P.locUniformSpace T f H w
  letI := P.isUniformAddGroup_locUniformSpace T f H w
  letI := P.isTopologicalRing_locUniformSpace T f H w
  letI := P.isTateRing_completion_locTopology_of_isTateRing T f H w
  letI := P.perfectRing_completion_locTopology T f H w (tiltZero B)
  let x := toLocal P Q Tl 1 L hI d
  let y := toLocal P Q Tr f R hI e
  let z := toLocal P Q T f H hI w
  let l := refineMap P Q Tl 1 L T f H hI d w f (one_mul f).symm (by simp)
  let r := refineMap P Q Tr f R T f H hI e w 1 (mul_one f).symm (by simp)
  ⟨b.chart x, b.chart y, b.chart z, b.structureMap x, b.structureMap y, b.structureMap z,
    b.leg x z l (P.restrictionRingHom_comp_toCompletionLoc Tl 1 L d T f H w f
      (one_mul f).symm (by simp)),
    b.leg y z r (P.restrictionRingHom_comp_toCompletionLoc Tr f R e T f H w 1
      (mul_one f).symm (by simp))⟩

end Laurent

section Difference

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (a : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  {V W Z : (objects S).FullSubcategory}

local notation "M" => modPresheaf S Γ p.val

/-- Ordinary-stage data still needed after constructing the mixed square.
The maps in the residue squares are fixed by the primitive construction. -/
structure Residues (l : Z ⟶ V) (r : Z ⟶ W)
    {I : Type} [SmallCategory I] [IsCofiltered I] (J : Stages Z.obj I)
    {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D] [PerfectRing D p.val]
    {F : Type*} [CommRing F] [UniformSpace F] [IsUniformAddGroup F] [IsTopologicalRing F]
    [IsTateRing F] [CompleteSpace F] [T2Space F] [PerfectRing F p.val]
    {G : Type*} [CommRing G] [UniformSpace G] [IsUniformAddGroup G] [IsTopologicalRing G]
    [IsTateRing G] [CompleteSpace G] [T2Space G] [PerfectRing G p.val]
    {B : MixedPair p.val} {Q : Pair D} {R : Pair F} {O : Pair G}
    {u : D →+* G} {v : F →+* G} (N : Square B Q R O u v) where
  σ : ModP N.X.mixed.pair.plus p.val →+* (M).obj (op V)
  τ : ModP N.Y.mixed.pair.plus p.val →+* (M).obj (op W)
  ρ : ModP N.U.mixed.pair.plus p.val →+* (M).obj (op Z)
  left : ∀ x, ρ (N.left.modMap x) = (M).map l.op (σ x)
  right : ∀ y, ρ (N.right.modMap y) = (M).map r.op (τ y)
  scalar : 𝒪[c.C] →+* N.U.mixed.pair.plus
  continuous : Continuous scalar
  scalar_eq : ∀ x, ρ (Ideal.Quotient.mk _ (scalar x)) =
    (residueScalars S Γ c a).app (op Z) (ULift.up x)
  stages : StageSquare S Γ J (N.U.comparison ρ)

variable {B : MixedPair p.val} [IsTateRing (uniformTilt p.val B.carrier)]
  (b : Base B) (P : PairOfDefinition (uniformTilt p.val B.carrier))
  (f : uniformTilt p.val B.carrier)
  (L R H : Type*) [CommRing L] [Algebra (uniformTilt p.val B.carrier) L]
  [IsLocalization.Away (1 : uniformTilt p.val B.carrier) L]
  [CommRing R] [Algebra (uniformTilt p.val B.carrier) R] [IsLocalization.Away f R]
  [CommRing H] [Algebra (uniformTilt p.val B.carrier) H] [IsLocalization.Away f H]

local notation "A" => uniformTilt p.val B.carrier
local notation "Q" => B.pair.tilt (p := p.val)
local notation "T" => ({1, f * f} : Finset (A))
local notation "Tl" => (Singleton.singleton f : Finset (A))
local notation "Tr" => ({1} : Finset (A))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The almost difference test for
the primitive square reduces to comparison with ordinary residues, their
restrictions, scalars and overlap stages. Both tilt squares are supplied. -/
theorem difference
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr f R)
    (w : P.HasDenominatorPower T f H) (l : Z ⟶ V) (r : Z ⟶ W)
    {I : Type} [SmallCategory I] [IsCofiltered I] (J : Stages Z.obj I) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L d
    letI := P.perfectRing_completion_locTopology Tl 1 L d (tiltZero B)
    letI := P.locUniformSpace Tr f R e
    letI := P.isUniformAddGroup_locUniformSpace Tr f R e
    letI := P.isTopologicalRing_locUniformSpace Tr f R e
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tr f R e
    letI := P.perfectRing_completion_locTopology Tr f R e (tiltZero B)
    letI := P.locUniformSpace T f H w
    letI := P.isUniformAddGroup_locUniformSpace T f H w
    letI := P.isTopologicalRing_locUniformSpace T f H w
    letI := P.isTateRing_completion_locTopology_of_isTateRing T f H w
    letI := P.perfectRing_completion_locTopology T f H w (tiltZero B)
    let D := square b P f L R H hI d e w
    Residues c S Γ a l r J D → Difference c S Γ a l r := by
  let _ := P.locUniformSpace Tl 1 L d
  have := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have := P.isTopologicalRing_locUniformSpace Tl 1 L d
  have := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L d
  have := P.perfectRing_completion_locTopology Tl 1 L d (tiltZero B)
  let _ := P.locUniformSpace Tr f R e
  have := P.isUniformAddGroup_locUniformSpace Tr f R e
  have := P.isTopologicalRing_locUniformSpace Tr f R e
  have := P.isTateRing_completion_locTopology_of_isTateRing Tr f R e
  have := P.perfectRing_completion_locTopology Tr f R e (tiltZero B)
  let _ := P.locUniformSpace T f H w
  have := P.isUniformAddGroup_locUniformSpace T f H w
  have := P.isTopologicalRing_locUniformSpace T f H w
  have := P.isTateRing_completion_locTopology_of_isTateRing T f H w
  have := P.perfectRing_completion_locTopology T f H w (tiltZero B)
  intro D h
  exact differenceOfSharpResidue c S Γ a P (Q).plus f L R H (tiltZero B) hI
    (Q).isRingOfIntegralElements.isPowerBounded_of_mem d e w l r J
    (D.X.comparison h.σ) (D.Y.comparison h.τ) (D.U.comparison h.ρ)
    ⟨D.left.map, D.left.tiltSquare, h.left⟩ ⟨D.right.map, D.right.tiltSquare, h.right⟩
    h.scalar h.continuous h.scalar_eq h.stages

end Difference

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
