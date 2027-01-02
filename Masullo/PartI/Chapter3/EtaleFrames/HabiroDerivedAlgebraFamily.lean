module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Lists
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization

/-!
# Habiro cohomology as a functor to coherent commutative algebras

Paper: Complete I.1.6.4.3, p. 46 (`1:thm:infty`) and I.1.6.3.1, p. 43 (`1:thm:hab-independence`).
The cosimplicial `ℋ`-algebras `E^•(A)` are regarded as diagrams of discrete commutative algebras in
the quasicategory `TotalLoc.derivedAlgebras ℋ`. No level is assumed flat over `ℋ`. All homomorphisms
of smooth `ℤ`-algebras are retained.

The hypotheses are statements about complexes only. `NormalizationCone X` says that the normalized
cochains of one cosimplicial algebra `X` are the limit of its levels. `NormalizationFamily F` is the
same statement, natural in the parameters of `F`.

* `exists_habiroAlgebras`: the functor and its limit cones, from normalized cochains at each `A`.
* `habiroCohomologyComparison`: the underlying functor is `C_ℋ`, naturally in all homomorphisms.
* `listAlgebraMap_isEquivalence`: `C_V(A) → C_ℋ(A)` is an equivalence of coherent algebras.
* `listAlgebraChange_isEquivalence`, `listAlgebra_triangle`: maps of lists are equivalences over it.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits SSet SSet.HomotopyCategory TauCeti
open Masullo.ADII.Affine Masullo.ADII.Hab
open CAlgEndpoint SectionLimit AlgebraTotalization
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro

/-- The common cosimplicial algebras `A ↦ E^•(A)`, on all homomorphisms of smooth algebras. -/
@[expose] def commonFamily : SmoothZ ⥤ SimplexCategory ⥤ CommAlgCat.{0} HH :=
  commonFunctor habiroData

/-- All cosimplicial commutative `ℋ`-algebras, as a family with all maps as parameters. -/
@[expose] def allFamily : (SimplexCategory ⥤ CommAlgCat.{0} HH) ⥤
    SimplexCategory ⥤ CommAlgCat.{0} HH := 𝟭 _

section Affine

/-- At one smooth algebra, the underlying complex of the limit algebra is `C_ℋ(A)`. This uses
normalized cochains at this algebra alone. -/
theorem nonempty_habiroCohomology (T : TotalFamily commonFamily) (A : SmoothZ)
    (N : NormalizationCone (commonFamily.obj A)) :
    Nonempty ((algebraToDerived HH).obj ((diagram T.functor).obj A) ≅ habiroCohomology.obj A) :=
  (T.nonempty_iso A N).map fun i ↦ i ≪≫ commonCohomologyIso.app A

/-- Paper: Complete Theorem I.1.6.4.3, p. 46, clauses c1–c2. **The coherent functor of affine Habiro
algebras.** Assume that at each smooth `ℤ`-algebra `A` the normalized cochains of `E^•(A)` are the
limit of the levels, as complexes. Then there is a functor on the nerve of all smooth `ℤ`-algebras and
all their homomorphisms, with values in the commutative algebras of `D(ℋ)`, whose value at `A` is the
limit of the discrete algebras `E^a(A)` over `[a] ∈ Δ`, with underlying complex `C_ℋ(A)`. The
hypotheses at different `A` need not be related. -/
theorem exists_habiroAlgebras (h : ∀ A : SmoothZ, Nonempty (NormalizationCone (commonFamily.obj A))) :
    ∃ T : TotalFamily commonFamily, ∀ A : SmoothZ,
      IsLimitCone (T.cone ≫ evalAt (nerveEquiv.symm A) (TotalLoc.derivedAlgebras HH).obj) ∧
        Nonempty ((algebraToDerived HH).obj ((diagram T.functor).obj A) ≅ habiroCohomology.obj A) := by
  obtain ⟨T⟩ := exists_totalFamily commonFamily h
  exact ⟨T, fun A ↦ ⟨T.isLimit_at A, (h A).elim fun N ↦ nonempty_habiroCohomology T A N⟩⟩

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. On the integral affine line the coherent algebra is
nonzero. -/
theorem habiroAlgebras_line (T : TotalFamily commonFamily)
    (h : ∀ A : SmoothZ, Nonempty (NormalizationCone (commonFamily.obj A))) :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ),
      ¬ IsZero ((algebraToDerived HH).obj ((diagram T.functor).obj A)) := by
  obtain ⟨A, e, -, hA⟩ := habiroNormalizedToCohomology_line
  obtain ⟨N⟩ := h A
  obtain ⟨i⟩ := nonempty_habiroCohomology T A N
  exact ⟨A, e, fun hz ↦ hA (hz.of_iso i.symm)⟩

/-- Paper: Complete Theorem I.1.6.4.3, p. 46, clause c1. If the normalized cochains are the limit of
the levels naturally in `A`, the underlying functor to `D(ℋ)` is `A ↦ C_ℋ(A)`, naturally in all
homomorphisms of smooth `ℤ`-algebras. -/
def habiroCohomologyComparison (T : TotalFamily commonFamily) (N : NormalizationFamily commonFamily) :
    diagram T.functor ⋙ algebraToDerived HH ≅ habiroCohomology :=
  T.comparison N ≪≫ commonCohomologyIso

/-- The comparison with `C_ℋ` respects the projections to all levels `E^a(A)`. -/
theorem habiroCohomologyComparison_projection (T : TotalFamily commonFamily)
    (N : NormalizationFamily commonFamily) (n : SimplexCategory) :
    (habiroCohomologyComparison T N).hom ≫ commonCohomologyIso.inv ≫ N.projection n =
      T.projection n := by
  refine Eq.trans ?_ (T.comparison_projection N n)
  exact (Category.assoc _ _ _).trans (congrArg ((T.comparison N).hom ≫ ·)
    (Iso.hom_inv_id_assoc commonCohomologyIso (N.projection n)))

end Affine

section Lists

variable (U : TotalFamily allFamily)

/-- The coherent algebra of a cosimplicial commutative `ℋ`-algebra, as an object. -/
@[expose] def algebraOf (X : SimplexCategory ⥤ CommAlgCat.{0} HH) :
    (TotalLoc.derivedAlgebras HH).obj _⦋0⦌ :=
  U.functor.app (.op ⦋0⦌) (nerveEquiv.symm X)

/-- The map of coherent algebras attached to a map of cosimplicial algebras. -/
@[expose] def algebraMapOf {X Y : SimplexCategory ⥤ CommAlgCat.{0} HH} (f : X ⟶ Y) :
    Edge (algebraOf U X) (algebraOf U Y) := (nerve.edgeMk f).map U.functor

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The coherent algebra `C_V(A)` of a generating list. -/
@[expose] def listAlgebra (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : (TotalLoc.derivedAlgebras HH).obj _⦋0⦌ :=
  algebraOf U (cech habiroData (listPresentation A V hV))

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The map of coherent algebras `C_V(A) → C_ℋ(A)`. -/
@[expose] def listAlgebraMap (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    Edge (listAlgebra U A V hV) (algebraOf U (commonFamily.obj A)) :=
  algebraMapOf U (listToCommon A V hV)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The map of coherent algebras attached to a map of
generating lists. -/
@[expose] def listAlgebraChange (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    Edge (listAlgebra U A V hV) (listAlgebra U A W hW) :=
  algebraMapOf U (listSubstitution A V hV W hW u hu)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Maps of lists commute with the maps to `C_ℋ(A)`, by a
triangle in the quasicategory of commutative algebras. No normalization is used. -/
theorem listAlgebra_triangle (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    Nonempty ((listAlgebraChange U A V hV W hW u hu).CompStruct (listAlgebraMap U A W hW)
      (listAlgebraMap U A V hV)) :=
  ((nerve.nonempty_compStruct_iff _ _ _).2 (listSubstitution_common A V hV W hW u hu)).map
    fun t ↦ t.map U.functor

/-- The common algebras with all homomorphisms of smooth algebras are a restriction of the algebras of
all cosimplicial algebras. -/
@[expose] def commonRestriction : TotalFamily commonFamily := U.restrict commonFamily

theorem commonRestriction_functor :
    (commonRestriction U).functor = nerveMap commonFamily ≫ U.functor :=
  U.restrict_functor commonFamily

/-- The value of the restricted functor at `A` is the target of the maps from generating lists. -/
theorem commonRestriction_app (A : SmoothZ) :
    (commonRestriction U).functor.app (.op ⦋0⦌) (nerveEquiv.symm A) =
      algebraOf U (commonFamily.obj A) :=
  (congrArg (fun k : nerve SmoothZ ⟶ _ ↦ k.app (.op ⦋0⦌) (nerveEquiv.symm A))
    (commonRestriction_functor U)).trans
      (congrArg (U.functor.app (.op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm commonFamily A))

/-- Paper: Complete Theorem I.1.6.3.1, p. 43, clause c3. **Independence of the generating list.** The
map `C_V(A) → C_ℋ(A)` is an equivalence in the quasicategory of commutative algebras of `D(ℋ)`, for
every list `V` generating `A`. -/
theorem listAlgebraMap_isEquivalence (N : NormalizationFamily allFamily) (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : (listAlgebraMap U A V hV).IsEquivalence :=
  (U.equivalence_iff N (listToCommon A V hV)).2 (listToCommon_quasiIso A V hV)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Every map of generating lists is an equivalence of
coherent commutative algebras. -/
theorem listAlgebraChange_isEquivalence (N : NormalizationFamily allFamily) (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    (listAlgebraChange U A V hV W hW u hu).IsEquivalence :=
  (U.equivalence_iff N (listSubstitution A V hV W hW u hu)).2
    (listSubstitution_quasiIso A V hV W hW u hu)

/-- The complex underlying `C_V(A)` as a coherent algebra is `C_V(A)` as defined for lists. -/
def listUnderlying (N : NormalizationFamily allFamily) (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (algebraToDerived HH).obj (.mk (listAlgebra U A V hV)) ≅ listTotal A V hV :=
  (U.comparison N).app (cech habiroData (listPresentation A V hV)) ≪≫ (listTotalIso A V hV).symm

/-- The complex underlying the common coherent algebra is `C_ℋ(A)`. -/
def commonUnderlying (N : NormalizationFamily allFamily) (A : SmoothZ) :
    (algebraToDerived HH).obj (.mk (algebraOf U (commonFamily.obj A))) ≅ habiroCohomology.obj A :=
  (U.comparison N).app (commonFamily.obj A) ≪≫ commonCohomologyIso.app A

/-- The objectwise comparison is the component of the universal comparison
followed by the affine cohomology identification. -/
theorem commonUnderlying_formula (N : NormalizationFamily allFamily) (A : SmoothZ) :
    commonUnderlying U N A = (U.comparison N).app (commonFamily.obj A) ≪≫
      commonCohomologyIso.app A := (rfl)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43, clause c3. The map in `D(ℋ)` underlying the equivalence
of algebras is the canonical map `listToHabiro`, through the filtered colimit and the unit of derived
completion. -/
theorem listAlgebraMap_underlying (N : NormalizationFamily allFamily) (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (algebraToDerived HH).map (homMk (listAlgebraMap U A V hV)) ≫ (commonUnderlying U N A).hom =
      (listUnderlying U N A V hV).hom ≫ listToHabiro A V hV := by
  have h := (U.comparison N).hom.naturality (listToCommon A V hV)
  have e : (listUnderlying U N A V hV).hom ≫ listToHabiro A V hV =
      (U.comparison N).hom.app (cech habiroData (listPresentation A V hV)) ≫
        DerivedCategory.Q.map ((totalization Habiro).map (listToCommon A V hV)) ≫
          commonCohomologyIso.hom.app A :=
    (congrArg (_ ≫ ·) (listToCommon_habiro A V hV).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (listTotalIso A V hV) _)))
  refine Eq.trans ?_ e.symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ commonCohomologyIso.hom.app A) h).trans
    (Category.assoc _ _ _))

end Lists

/-- Paper: Complete Theorems I.1.6.3.1, p. 43 (c3) and I.1.6.4.3, p. 46 (c1–c2), from one statement
about complexes: the normalized cochains of cosimplicial commutative `ℋ`-algebras are the limit of the
levels, naturally in all maps of cosimplicial algebras. There is then a coherent functor of affine
Habiro algebras on all smooth `ℤ`-algebras and homomorphisms, which is the limit of the discrete
algebras `E^a(A)`, has underlying functor `C_ℋ`, and receives an equivalence of algebras from `C_V(A)`
for every generating list `V`. -/
theorem habiro_independence_and_limit (N : NormalizationFamily allFamily) :
    ∃ U : TotalFamily allFamily,
      (∀ A : SmoothZ, IsLimitCone ((commonRestriction U).cone ≫
        evalAt (nerveEquiv.symm A) (TotalLoc.derivedAlgebras HH).obj)) ∧
      Nonempty (diagram (commonRestriction U).functor ⋙ algebraToDerived HH ≅ habiroCohomology) ∧
      ∀ (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤),
        (listAlgebraMap U A V hV).IsEquivalence := by
  obtain ⟨U⟩ := exists_totalFamily allFamily fun X ↦ ⟨N.pointwise X⟩
  exact ⟨U, (commonRestriction U).isLimit_at,
    ⟨habiroCohomologyComparison _ (N.restrict commonFamily)⟩,
    fun A _ V hV ↦ listAlgebraMap_isEquivalence U N A V hV⟩

end Masullo.Complete.EInfinity.HabiroFamily
