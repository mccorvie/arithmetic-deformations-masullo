module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Families

/-!
# The tower of sections over the finite crystalline sites

Complete, §II.3.8.2 and Theorem II.3.8.2.1, pp. 207–209.

Let `B` be the small crystalline site over `D` and let `Tₙ` be the subsite of the thickenings on
which `pⁿ⁺¹` vanishes. A sheaf of modules `N` on `B` has sections over every `Tₙ`. Restriction along
`Tₙ ⊂ Tₙ₊₁` makes them a tower of `D`-modules. This is a functor `sectionTower` from sheaves of
modules to towers, for all sheaves.

The sections over `B` map to the limit of the tower. If `N` is injective then the transitions of the
tower are surjective, and the map to the limit is an isomorphism, because the objects of all `Tₙ`
cover `B`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

universe u

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance siteTowerFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "B" => site p γ g
local notation "T" n => finiteSite p γ g n
local notation "ι" n => inclusion p γ g n
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance] continuous cocontinuous

section Transition

private theorem exchange {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Type*) {a b c d : C} {f : a ⟶ b}
    {h : b ⟶ d} {k : a ⟶ c} {l : c ⟶ d} (e : f ≫ h = k ≫ l) (x : F.obj (op d))
    {y : F.obj (op c)} (hy : F.map l.op x = y) : F.map f.op (F.map h.op x) = F.map k.op y := by
  rw [← hy, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]

/-- Restriction of sections from `Tₙ₊₁` to `Tₙ`. A section is evaluated on the same thickening,
read in `Tₙ₊₁`. -/
@[expose] def restrictStep (n : ℕ) : levelSections p γ g (n+1) ⟶ levelSections p γ g n where
  app N := ModuleCat.ofHom (X := (levelSections p γ g (n+1)).obj N)
    (Y := (levelSections p γ g n).obj N)
    { toFun := fun x => ⟨fun A => N.val.presheaf.map (stepComparison p γ g n A.unop).op
          (x.val (op ((stepInclusion p γ g n).obj A.unop))), fun {A A'} k => by
        exact exchange (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u+1})
          (stepComparison_natural p γ g n k.unop) _
          (x.property ((stepInclusion p γ g n).map k.unop).op)⟩
      map_add' := fun x y => Subtype.ext (funext fun A => by
        exact map_add (N.val.presheaf.map (stepComparison p γ g n A.unop).op).hom _ _)
      map_smul' := fun a x => Subtype.ext (funext fun A => by
        exact (N.val.map_smul (stepComparison p γ g n A.unop).op _ _).trans
          (congrArg (· • _) ((baseRingHom (B) (scalars p γ g a)).property
            (stepComparison p γ g n A.unop).op))) }
  naturality N N' k := by
    ext x
    refine Subtype.ext (funext fun A => ?_)
    exact (PresheafOfModules.naturality_apply k.val (stepComparison p γ g n A.unop).op _).symm

/-- The value of a restricted section on a thickening in `Tₙ`. -/
theorem restrictStep_val (n : ℕ) (N : ModuleSheaf B) (x : ((restrict p γ g (n+1)).obj N).sections)
    (A : CrystallineThickening (T n)) :
    (show ((restrict p γ g n).obj N).sections from (restrictStep p γ g n).app N x).val (op A) =
      N.val.presheaf.map (stepComparison p γ g n A).op
        (x.val (op ((stepInclusion p γ g n).obj A))) := rfl

/-- Restriction from `B` to `Tₙ` factors through `Tₙ₊₁`. -/
theorem project_restrictStep (n : ℕ) :
    project p γ g (n+1) ≫ restrictStep p γ g n = project p γ g n := by
  refine NatTrans.ext (funext fun N => ?_)
  ext x
  refine Subtype.ext (funext fun A => ?_)
  exact (show N.sections from x).property (stepComparison p γ g n A.unop).op

end Transition

section Tower

/-- Paper: Complete §II.3.8.2, p. 207. The tower of `D`-modules of the sections of a sheaf of
modules over the finite sites `Tₙ`. The transitions are restrictions. -/
@[expose] def sectionTower : ModuleSheaf B ⥤ ℕᵒᵖ ⥤ ModuleCat.{u+1} D :=
  familyTower (X := levelSections p γ g) (restrictStep p γ g)

/-- The level `n` of the tower. -/
theorem sectionTower_level (n : ℕ) :
    sectionTower p γ g ⋙ (evaluation ℕᵒᵖ (ModuleCat.{u+1} D)).obj (op n) =
      levelSections p γ g n :=
  familyTower_level (X := levelSections p γ g) (restrictStep p γ g) n

/-- The transitions of the tower are the restrictions. -/
theorem sectionTower_step (N : ModuleSheaf B) (n : ℕ) :
    ((sectionTower p γ g).obj N).map (stepDown n) = (restrictStep p γ g n).app N :=
  familyTower_step (X := levelSections p γ g) (restrictStep p γ g) N n

/-- Sections over the finite sites are additive. -/
instance sectionTower_additive : (sectionTower p γ g).Additive :=
  familyTower_additive (X := levelSections p γ g) (restrictStep p γ g)

/-- The map from the sections over `B` to the limit of the sections over the finite sites. -/
@[expose] def toLimit : sections p γ g ⟶ sectionTower p γ g ⋙ lim :=
  familyLimit (restrictStep p γ g) (project p γ g) (project_restrictStep p γ g)

/-- The projections of this map are the restrictions. -/
theorem toLimit_projection (N : ModuleSheaf B) (n : ℕ) :
    (toLimit p γ g).app N ≫ limit.π _ (op n) = (project p γ g n).app N :=
  familyLimit_projection (restrictStep p γ g) (project p γ g) (project_restrictStep p γ g) N n

end Tower

section Complexes

/-- The strict complex of towers of sections of a complex of sheaves. -/
@[expose] def strictTower (K : CochainComplex (ModuleSheaf B) ℤ) :
    CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u+1} D) ℤ :=
  familyComplex (X := levelSections p γ g) (restrictStep p γ g) K

/-- The level `n` of the strict tower is the complex of sections over `Tₙ`. -/
@[expose] def strictLevel (K : CochainComplex (ModuleSheaf B) ℤ) (n : ℕ) :
    levelComplex (strictTower p γ g K) n ≅ (mc (levelSections p γ g n)).obj K :=
  familyLevel (X := levelSections p γ g) (restrictStep p γ g) K n

/-- Restriction from `B` to the limit over the finite sites, for a complex of sheaves. -/
@[expose] def strictLimitMap (K : CochainComplex (ModuleSheaf B) ℤ) :
    (mc (sections p γ g)).obj K ⟶
      (mc (lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} D) ⥤ _)).obj (strictTower p γ g K) :=
  familyLimitMap (restrictStep p γ g) (project p γ g) (project_restrictStep p γ g) K

/-- Its projection to the level `n` is the restriction `projection`. -/
theorem strictLimitMap_level (K : CochainComplex (ModuleSheaf B) ℤ) (n : ℕ) :
    strictLimitMap p γ g K ≫ limitLevel (strictTower p γ g K) n ≫ (strictLevel p γ g K n).hom =
      projection p γ g K n :=
  familyLimitMap_level (restrictStep p γ g) (project p γ g) (project_restrictStep p γ g) K n

/-- Restriction from the level `n+1` to the level `n`, for a complex of sheaves. -/
@[expose] def complexStep (K : CochainComplex (ModuleSheaf B) ℤ) (n : ℕ) :
    (mc (levelSections p γ g (n+1))).obj K ⟶ (mc (levelSections p γ g n)).obj K :=
  (NatTrans.mapHomologicalComplex (restrictStep p γ g n) (.up ℤ)).app K

/-- The transitions of the strict tower are the restrictions. -/
theorem strictTower_levelStep (K : CochainComplex (ModuleSheaf B) ℤ) (n : ℕ) :
    levelStep (strictTower p γ g K) n ≫ (strictLevel p γ g K n).hom =
      (strictLevel p γ g K (n+1)).hom ≫ complexStep p γ g K n :=
  familyComplex_step (X := levelSections p γ g) (restrictStep p γ g) K n

/-- Restriction from `B` to the level `n` factors through the level `n+1`. -/
theorem projection_complexStep (K : CochainComplex (ModuleSheaf B) ℤ) (n : ℕ) :
    projection p γ g K (n+1) ≫ complexStep p γ g K n = projection p γ g K n :=
  HomologicalComplex.hom_ext _ _ fun q =>
    congrArg (fun t => t.app (K.X q)) (project_restrictStep p γ g n)

/-- On complexes of injective sheaves the restrictions are the transitions which are used in the
Milnor triangle `milnor`. -/
theorem complexStep_eq (K : CochainComplex (ModuleSheaf B) ℤ) (hK : ∀ q, Injective (K.X q))
    (n : ℕ) : complexStep p γ g K n = (restrictions p γ g K hK).step n := by
  have (q : ℤ) : Epi ((projection p γ g K (n+1)).f q) :=
    (ModuleCat.epi_iff_surjective _).mpr ((restrictions p γ g K hK).onto (n+1) q)
  have : Epi (projection p γ g K (n+1)) := HomologicalComplex.epi_of_epi_f _ this
  refine (cancel_epi (projection p γ g K (n+1))).mp ?_
  exact (projection_complexStep p γ g K n).trans ((restrictions p γ g K hK).comp_step n).symm

private theorem restrictStep_epi (K : CochainComplex (ModuleSheaf B) ℤ)
    (hK : ∀ q, Injective (K.X q)) (q : ℤ) (n : ℕ) :
    Epi ((restrictStep p γ g n).app (K.X q)) := by
  have h : (project p γ g (n+1)).app (K.X q) ≫ (restrictStep p γ g n).app (K.X q) =
      (project p γ g n).app (K.X q) :=
    congrArg (fun t => t.app (K.X q)) (project_restrictStep p γ g n)
  have e : Epi ((project p γ g n).app (K.X q)) :=
    (ModuleCat.epi_iff_surjective _).mpr ((restrictions p γ g K hK).onto n q)
  rw [← h] at e
  exact epi_of_epi ((project p γ g (n+1)).app (K.X q)) _

/-- For injective sheaves the transitions of the tower are surjective. -/
theorem strictTower_surjective (K : CochainComplex (ModuleSheaf B) ℤ)
    (hK : ∀ q, Injective (K.X q)) : SurjectiveSteps (strictTower p γ g K) := fun q n =>
  familyComplex_epi (X := levelSections p γ g) (restrictStep p γ g) K q n
    (restrictStep_epi p γ g K hK q n)

private theorem cone_isLimit (K : CochainComplex (ModuleSheaf B) ℤ)
    (hK : ∀ q, Injective (K.X q)) (q : ℤ) : Nonempty (IsLimit (familyCone (restrictStep p γ g)
      (project p γ g) (project_restrictStep p γ g) (K.X q))) := by
  let H := restrictions p γ g K hK
  refine ⟨isLimitOfReflects (forget (ModuleCat.{u+1} D)) (Classical.choice
    ((Types.isLimit_iff _).mpr fun t ht => ?_))⟩
  choose s hs using fun n : ℕ => H.onto n q (t (op n))
  have hc (n : ℕ) : (projection p γ g K n).f q (s (n+1)) = (projection p γ g K n).f q (s n) := by
    have h₁ := congrArg (fun a => a.app (K.X q) (s (n+1))) (project_restrictStep p γ g n)
    have h₂ : (restrictStep p γ g n).app (K.X q) (t (op (n+1))) = t (op n) := by
      have e := ht (stepDown n)
      change ((sectionTower p γ g).obj (K.X q)).map (stepDown n) _ = _ at e
      rw [sectionTower_step] at e
      exact e
    exact h₁.symm.trans ((congrArg ((restrictStep p γ g n).app (K.X q)) (hs (n+1))).trans
      (h₂.trans (hs n).symm))
  obtain ⟨x, hx, hu⟩ := H.glue q s hc
  exact ⟨x, fun n => (hx n.unop).trans (hs n.unop),
    fun y hy => hu y fun n => (hy (op n)).trans (hs n).symm⟩

/-- Paper: Complete §II.3.8.2, p. 207. For a complex of injective sheaves the sections over `B` are
the limit of the sections over the finite sites. -/
theorem strictLimitMap_isIso (K : CochainComplex (ModuleSheaf B) ℤ)
    (hK : ∀ q, Injective (K.X q)) : IsIso (strictLimitMap p γ g K) :=
  familyLimitMap_isIso (restrictStep p γ g) (project p γ g) (project_restrictStep p γ g) K
    (cone_isLimit p γ g K hK)

end Complexes

end Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
