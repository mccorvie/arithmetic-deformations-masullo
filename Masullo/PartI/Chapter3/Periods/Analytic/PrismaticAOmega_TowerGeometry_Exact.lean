module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry_Powers

/-!
# Almost exactness at a cofiltered limit

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6.
Represent a cochain at a stage and kill its differential at a later
stage. In degree zero the lift lives on the unchanged base.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale Stacks.CechSite

open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic singleProducts

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {I : Type} [SmallCategory I] [IsCofiltered I]
  {U : (objects S).FullSubcategory} {F : I ⥤ Over U} {c : Cone F}

local notation "copies" X:max n:max => fun _ : Fin (n + 1) => X
local notation "H" => Over.post (X := U) (ObjectProperty.ι (objects S))
local notation "T" => FiniteEtaleTower S
variable [∀ (i : I) (n : ℕ), HasProduct (copies (F.obj i) n)]
  [∀ n : ℕ, HasProduct (copies c.pt n)]

section Cycles
variable (p : ℕ) [Fact p.Prime]
local notation "M" => modPresheaf S Γ p
local notation "P" => additivePresheaf (M)

private theorem cycle_stage (colim : ∀ n, IsColimit ((M).mapCocone
      ((Over.forget U).mapCone (powersCone F n c)).op)) (n : ℕ)
    (s : (cechComplex (PreZeroHypercover.singleton.{1} c.pt.hom) (P)).X n)
    (hs : (cechComplex (PreZeroHypercover.singleton.{1} c.pt.hom) (P)).d n (n+1) s = 0) :
    ∃ (i : I) (z : (cechComplex (PreZeroHypercover.singleton.{1} (F.obj i).hom) (P)).X n),
      (cechComplex (PreZeroHypercover.singleton.{1} (F.obj i).hom) (P)).d n (n+1) z = 0 ∧
      pull (P) (X := c.pt) (c.π.app i) n z = s := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget CommRingCat.{1}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget CommRingCat.{1})
  have col (m : ℕ) := isColimitOfPreserves (forget CommRingCat)
    (colim m)
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit (col n) (value (P) c.pt n s)
  obtain ⟨z, hz⟩ := (value_bijective (P) (F.obj i.unop) n).surjective x
  let f : c.pt ⟶ F.obj i.unop := c.π.app i.unop
  have ha : pull (P) f n z = s := by
    apply (value_bijective (P) c.pt n).injective
    rw [value_pull, hz]
    exact hx
  let w := (cechComplex (PreZeroHypercover.singleton.{1} (F.obj i.unop).hom) (P)).d n (n+1) z
  have hw : pull (P) f (n+1) w = 0 := by
    unfold w
    rw [← pull_d, ha, hs]
  have he := congrArg (value (P) c.pt (n+1)) hw
  rw [value_pull, map_zero] at he
  let a := value (P) (F.obj i.unop) (n+1) w
  obtain ⟨j, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' (col (n+1)) (i := i) a 0).mp
    (he.trans (map_zero ((P).map (powerMap f (n+1)).left.op).hom).symm)
  refine ⟨j.unop, pull (P) (F.map g.unop) n z, ?_, ?_⟩
  · rw [pull_d]
    apply (value_bijective (P) _ _).injective
    rw [value_pull, map_zero]
    exact hg.trans (map_zero ((P).map (powerMap (F.map g.unop) (n+1)).left.op).hom)
  · erw [pull_comp, c.w]
    exact ha

end Cycles

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (d : Cyclo p)
  (b : 𝒪[d.C] →+* Γ.obj (op (⊤_ C)))

/-- The mod-p test for the singleton family associated to an object of the slice. -/
@[expose] def Exact (X : Over U) [∀ n : ℕ, HasProduct (copies X n)] (x : 𝒪[d.C]) : Prop :=
  ModExact S Γ d b (PreZeroHypercover.singleton.{1} X.hom) x

/-- For arbitrary singleton arrows, passage to the limit only requires
the colimit property on their nonempty finite powers. -/
theorem modExact_of_colimits
    (colim : ∀ n, IsColimit ((modPresheaf S Γ p.val).mapCocone
      ((Over.forget U).mapCone (powersCone F n c)).op)) (x : 𝒪[d.C])
    (good : ∀ i, Exact S Γ d b (F.obj i) x) :
    Exact S Γ d b c.pt x := by
  let P := additivePresheaf (modPresheaf S Γ p.val)
  let φ := presheafAction (residueScalars S Γ d b) x
  constructor
  · intro n s hs
    obtain ⟨i, z, hz, rfl⟩ := cycle_stage S Γ p.val colim (n+1) s hs
    obtain ⟨y, hy⟩ := (good i).1 n z hz
    let f : c.pt ⟶ F.obj i := c.π.app i
    exact ⟨pull P f n y, (pull_d P f n y).trans
      ((congrArg (pull P f (n+1)) hy).trans (pull_action P φ f (n+1) z))⟩
  · intro s hs
    obtain ⟨i, z, hz, rfl⟩ := cycle_stage S Γ p.val colim 0 s hs
    obtain ⟨r, hr⟩ := (good i).2 z hz
    let f : c.pt ⟶ F.obj i := c.π.app i
    exact ⟨r, (pull_restrict P f r).symm.trans
      ((congrArg (pull P f 0) hr).trans (pull_action P φ f 0 z))⟩

/-- Almost exactness passes to a cofiltered limit with fixed target. -/
theorem modExact_limit (G : FibreProducts S) (hc : IsLimit ((H).mapCone c))
    (h : ∀ i, T (F.obj i).hom.hom) (ht : T c.pt.hom.hom) (x : 𝒪[d.C])
    (good : ∀ i, Exact S Γ d b (F.obj i) x) :
    Exact S Γ d b c.pt x :=
  modExact_of_colimits S Γ (c := c) d b (fun n => powerIsColimit S Γ p.val G hc h ht n) x good

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry
