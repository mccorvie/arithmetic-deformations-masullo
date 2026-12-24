module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLefflerDerivedVanishing

/-!
# The integral étale module as a limit

Paper: Complete I.3.5.3.2, p. 103. Work with the actual reduction maps
and projections, including the zero group at precision zero.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Masullo.Complete.BettiLattices Masullo.Complete.BettiLattices.IntegralEtale
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section Towers

/-- A tower of finite abelian groups satisfies the Mittag–Leffler condition.
No surjectivity of the reduction maps in cohomology is needed. -/
theorem mittagLeffler_of_finite (A : ℕᵒᵖ ⥤ AddCommGrpCat.{2})
    (h : ∀ k : ℕ, Finite (A.obj (op k))) :
    (A ⋙ forget AddCommGrpCat).IsMittagLeffler := by
  apply Functor.isMittagLeffler_of_exists_finite_range
  intro j
  have : Finite ((A ⋙ forget AddCommGrpCat).obj j) := h j.unop
  exact ⟨j, 𝟙 j, Set.toFinite _⟩

/-- The higher right derived limits of any finite-group tower vanish. -/
theorem derivedLimit_of_finite (A : ℕᵒᵖ ⥤ AddCommGrpCat.{2})
    (h : ∀ k : ℕ, Finite (A.obj (op k))) (i : ℕ) (hi : 0 < i) :
    IsZero ((lim.rightDerived i).obj A) :=
  Rlim.isZero_rightDerived_lim_of_isMittagLeffler A (mittagLeffler_of_finite A h) i hi

end Towers

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

variable (p : Nat.Primes) [Fact p.val.Prime] {N : ℕ+} {Y : Scheme.{0}}
  (g : Y ⟶ Base(N)) (n : ℕ)

local notation "F₀" => etaleFunctor (padicFiber p g) n

/-- The tower of étale cohomology groups of the geometric generic fibre. -/
@[expose] def etaleTower : ℕᵒᵖ ⥤ AddCommGrpCat.{2} :=
  Functor.ofOpSequence (X := fun k => (F₀).obj (coefficients p k))
    (fun k => (F₀).map (reduce p k))

section

variable {X : ℕ → AddCommGrpCat.{2}} {M : AddCommGrpCat.{2}}
    (r : ∀ k, X (k+1) ⟶ X k) (π : ∀ k, M →+ X k)

private def groupCone (hπ : ∀ k (x : M), r k (π (k+1) x) = π k x) :
    Cone (Functor.ofOpSequence r) where
  pt := M
  π := NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj M)
    (G := Functor.ofOpSequence r) (fun k => AddCommGrpCat.ofHom (π k)) (by
      intro k
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact AddCommGrpCat.ext (fun x => (hπ k x).symm))

private def groupConeLimit (hπ : ∀ k (x : M), r k (π (k+1) x) = π k x)
    (he : ∀ {x y : M}, (∀ k, π k x = π k y) → x = y)
    (hl : ∀ y : ∀ k, X k, (∀ k, r k (y (k+1)) = y k) → ∃! x, ∀ k, π k x = y k) :
    IsLimit (groupCone r π hπ) := by
  have hc (s : Cone (Functor.ofOpSequence r)) (x : s.pt) (k : ℕ) :
      r k (s.π.app (op (k+1)) x) = s.π.app (op k) x := by
    have h := s.w (homOfLE (k.le_add_right 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at h
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) x
  let lift (s : Cone (Functor.ofOpSequence r)) (x : s.pt) :=
    (hl (fun k => s.π.app (op k) x) (hc s x)).choose
  have ev (s : Cone (Functor.ofOpSequence r)) (x : s.pt) (k : ℕ) :
      π k (lift s x) = s.π.app (op k) x := (hl (fun k => s.π.app (op k) x) (hc s x)).choose_spec.1 k
  refine { lift := fun s => AddCommGrpCat.ofHom
             { toFun := lift s
               map_zero' := he fun k => by rw [ev, map_zero, map_zero]; rfl
               map_add' := fun x y => he fun k => by rw [map_add, ev, ev, ev, map_add]; rfl }
           fac := fun s j => AddCommGrpCat.ext fun x => ev s x j.unop
           uniq := ?_ }
  intro s f hf
  exact AddCommGrpCat.ext fun x => he fun k =>
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hf (op k))) x).trans (ev s x k).symm

end

/-- The cone uses the projections of `etaleCohomology` from the period comparison. -/
def integralCone : Cone (etaleTower p g n) :=
  groupCone (X := fun k => (F₀).obj (coefficients p k))
    (M := AddCommGrpCat.of (etaleCohomology p g n))
    (fun k => (F₀).map (reduce p k)) (actualPi p g n) (actualPi_reduce p g n)

/-- Paper: Complete I.3.5.3.2, p. 103. The actual integral étale cohomology
module, viewed as a group, is the categorical limit of the reduction tower. -/
def integralConeIsLimit : IsLimit (integralCone p g n) :=
  groupConeLimit (X := fun k => (F₀).obj (coefficients p k))
    (M := AddCommGrpCat.of (etaleCohomology p g n))
    (fun k => (F₀).map (reduce p k)) (actualPi p g n) (actualPi_reduce p g n)
    (actualPi_ext p g n) (actualPi_lift p g n)

/-- The comparison identifies the given module itself with the inverse limit. -/
def integralLimitIso :
    AddCommGrpCat.of (etaleCohomology p g n) ≅ limit (etaleTower p g n) :=
  (integralConeIsLimit p g n).conePointUniqueUpToIso (limit.isLimit _)

/-- Its coordinates are exactly evaluation in the original integral module. -/
theorem integralLimitIso_π (k : ℕ) :
    (integralLimitIso p g n).hom ≫ limit.π _ (op k) =
      AddCommGrpCat.ofHom (actualPi p g n k) :=
  (integralConeIsLimit p g n).conePointUniqueUpToIso_hom_comp (limit.isLimit _) (op k)

/-- Mittag–Leffler vanishing for the tower defining `etaleCohomology`,
given levelwise finiteness of the geometric fibre cohomology. -/
theorem etale_limOne_of_finite (h : ∀ k, Finite ((F₀).obj (coefficients p k))) :
    IsZero ((lim.rightDerived 1).obj (etaleTower p g n)) :=
  derivedLimit_of_finite _ h 1 Nat.one_pos

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
