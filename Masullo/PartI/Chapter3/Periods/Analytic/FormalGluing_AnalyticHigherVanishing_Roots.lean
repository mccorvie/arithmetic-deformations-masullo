module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticHigherVanishing_Slice
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Local Artin–Schreier roots and vanishing for the constant sheaf

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `F` be a sheaf of rings on a site in
which the prime `p` is zero, let `G` be its additive sheaf, and let `V` be an object.

* `LocalRoots`: for every `U ⟶ V` and every `a` in `F(U)` the equation `y ^ p - y = a` has solutions on a
  covering of `U`.
* `localRoots_iff_epi`: this is equivalent to the statement that `x ↦ x ^ p - x` is an epimorphism of the
  restriction of `G` to the slice over `V`.
* `residues_shortExact`: under `LocalRoots` the sequence `0 ⟶ ℤ/p ⟶ G ⟶ G ⟶ 0` on the slice is exact.
* `constant_subsingleton`: if in addition `H^n(V, G)` vanishes in all positive degrees, then `H^n(V, ℤ/p)`
  vanishes in all degrees `n ≥ 2`.

Scope: `LocalRoots` is a hypothesis. It concerns all objects over `V`. Exactness in the middle term does not
imply it, and neither does the existence of one covering of `V` over which a given section has a root.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open KummerCircle AnalyticCoker
open Masullo.Foundations.PrismaticSite.AOmega (additiveSheaf)
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Local Artin–Schreier roots over
`V`.** For every object `U` over `V` and every section `a` over `U`, the equation `y ^ p - y = a` has a
solution over the members of a covering of `U`. -/
@[expose] def LocalRoots (F : Sheaf J CommRingCat.{1}) (p : ℕ) (V : C) : Prop :=
  ∀ ⦃U : C⦄ (_ : U ⟶ V) (a : F.obj.obj (op U)), ∃ R ∈ J U, ∀ ⦃W : C⦄ (g : W ⟶ U), R g →
    ∃ y : F.obj.obj (op W), y ^ p - y = (F.obj.map g.op).hom a

variable (F : Sheaf J CommRingCat.{1}) (p : ℕ) [hp : Fact p.Prime]

/-- The Artin–Schreier map on the slice over `V`. -/
@[expose] def slicePhi (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (V : C) :
    (siteRestrict (J.over V) J (Over.forget V)).obj (additiveSheaf F) ⟶
      (siteRestrict (J.over V) J (Over.forget V)).obj (additiveSheaf F) :=
  (siteRestrict (J.over V) J (Over.forget V)).map (artinSchreier F p h)

theorem slicePhi_apply (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (V : C) (U : Over V)
    (x : F.obj.obj (op U.left)) :
    (show F.obj.obj (op U.left) from (slicePhi F p h V).hom.app (op U) x) = x ^ p - x := rfl

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Local roots exist over `V` exactly if
the Artin–Schreier map is an epimorphism on the slice over `V`.** -/
theorem localRoots_iff_epi (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (V : C) :
    LocalRoots F p V ↔ Epi (slicePhi F p h V) := by
  rw [← Sheaf.isLocallySurjective_iff_epi' _ (slicePhi F p h V)]
  constructor
  · refine fun H ↦ ⟨fun {U} a ↦ ?_⟩
    obtain ⟨R, hR, hy⟩ := H U.hom a
    refine (J.mem_over_iff _).mpr (J.superset_covering (fun W g hg ↦ ?_) hR)
    obtain ⟨y, hy⟩ := hy g hg
    exact (Sieve.overEquiv_iff _ _).mpr ⟨y, hy⟩
  · refine fun H U f a ↦ ?_
    have hR := (J.mem_over_iff _).mp
      (Presheaf.imageSieve_mem (J.over V) (slicePhi F p h V).hom (U := op (Over.mk f)) a)
    refine ⟨_, hR, fun W g hg ↦ ?_⟩
    obtain ⟨y, hy⟩ := (Sieve.overEquiv_iff _ _).mp hg
    exact ⟨y, hy⟩

variable {F}

/-- If the Artin–Schreier map is an epimorphism on the whole site, local roots exist over every object. -/
theorem localRoots_of_epi (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (V : C)
    (he : Epi (artinSchreier F p h)) : LocalRoots F p V :=
  (localRoots_iff_epi F p h V).mpr
    (inferInstanceAs (Epi ((siteRestrict (J.over V) J (Over.forget V)).map (artinSchreier F p h))))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The Artin–Schreier sequence on the
slice.** If idempotents are locally trivial, objects with zero sections are covered by the empty sieve, and
local roots exist over `V`, the sequence `0 ⟶ ℤ/p ⟶ G ⟶ G ⟶ 0` on the slice over `V` is exact. -/
theorem residues_shortExact (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (V : C)
    (hz : LocallyNontrivial F) (hi : LocallyTrivialIdempotents F) (hr : LocalRoots F p V) :
    (ShortComplex.mk (sliceUnit J V (residues F p h)) (slicePhi F p h V)
      (restrictUnit_comp (J.over V) J (Over.forget V) _ _ (residues_artinSchreier F p h))).ShortExact := by
  have := residues_mono p h hz
  exact
    { exact := restrictUnit_exact (J.over V) J (Over.forget V) _ _ _ (residues_exact p h hi)
      mono_f := restrictUnit_mono _ _ _ (residues F p h)
      epi_g := (localRoots_iff_epi F p h V).mp hr }

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Vanishing for `ℤ/p` in degrees at
least two.** Suppose that the sequence `0 ⟶ ℤ/p ⟶ G ⟶ G ⟶ 0` is exact on the slice over `V`, which is the
content of the first three hypotheses, and that `H^n(V, G)` vanishes in all positive degrees. Then
`H^n(V, ℤ/p)` vanishes for `n ≥ 2`. -/
theorem constant_subsingleton (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (V : C)
    (hz : LocallyNontrivial F) (hi : LocallyTrivialIdempotents F) (hr : LocalRoots F p V)
    (hv : ∀ n, 0 < n → Subsingleton (Sheaf.H.{2}
      ((siteRestrict (J.over V) J (Over.forget V)).obj (additiveSheaf F)) n)) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Sheaf.H.{2} ((constantSheaf (J.over V) Ab₁).obj (Zm p)) n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  exact first_subsingleton (residues_shortExact p h V hz hi hr) (k + 1) (hv _ (Nat.succ_pos _))
    (hv _ (Nat.succ_pos _))

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
