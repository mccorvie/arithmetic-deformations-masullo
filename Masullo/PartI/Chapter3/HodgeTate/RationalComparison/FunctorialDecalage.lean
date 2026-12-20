module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.EtaOne
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeDerived
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeEta
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeNamed
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FormsBaseChange
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Etale
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Kaehler.Polynomial

/-! Complete, Theorem I.3.1.3.1, pp. 76–78. Strictly functorial décalage of the completed
affine complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.FunctorialDecalage

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Decalage

variable {R : Type} [CommRing R] (t : R) {C : Type*} [Category* C]

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Strictly functorial décalage of a diagram of
termwise `t`-regular complexes: on arrows it restricts the given cochain map to the
submodules defining `η_t`. -/
@[expose] def decalageFunctor (F : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (reg : ∀ A i, IsSMulRegular ((F.obj A).X i) t) :
    C ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj A := decalage t (F.obj A) (reg A)
  map {A B} f := NaturalEta.lift t (reg A) (reg B) (F.map f)
  map_id A := by
    rw [F.map_id]
    ext i x
    exact Subtype.ext (NaturalEta.lift_val t (reg A) (reg A) (𝟙 _) i x)
  map_comp {A B E} f g := by
    rw [F.map_comp]
    ext i x
    apply Subtype.ext
    refine (NaturalEta.lift_val t (reg A) (reg E) (F.map f ≫ F.map g) i x).trans ?_
    refine Eq.trans ?_ (NaturalEta.lift_val t (reg B) (reg E) (F.map g) i _).symm
    exact congrArg ((F.map g).f i).hom
      (NaturalEta.lift_val t (reg A) (reg B) (F.map f) i x).symm

/-- The arrow part of the functorial décalage restricts the given cochain map. -/
theorem decalageFunctor_map (F : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (reg : ∀ A i, IsSMulRegular ((F.obj A).X i) t) {A B : C} (f : A ⟶ B) :
    (decalageFunctor t F reg).map f = NaturalEta.lift t (reg A) (reg B) (F.map f) := by rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. A natural map of termwise regular diagrams
restricts to a strict natural map of their décalages. -/
@[expose] def decalageNatTrans {F F' : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (u : F ⟶ F')
    (reg : ∀ A i, IsSMulRegular ((F.obj A).X i) t)
    (reg' : ∀ A i, IsSMulRegular ((F'.obj A).X i) t) :
    decalageFunctor t F reg ⟶ decalageFunctor t F' reg' where
  app A := NaturalEta.lift t (reg A) (reg' A) (u.app A)
  naturality A B f := by
    ext i x
    apply Subtype.ext
    have h1 := NaturalEta.lift_val t (reg A) (reg B) (F.map f) i x
    have h2 := NaturalEta.lift_val t (reg A) (reg' A) (u.app A) i x
    refine (NaturalEta.lift_val t (reg B) (reg' B) (u.app B) i _).trans ?_
    refine Eq.trans ?_ (NaturalEta.lift_val t (reg' A) (reg' B) (F'.map f) i _).symm
    refine (congrArg ((u.app B).f i).hom h1).trans ?_
    refine Eq.trans ?_ (congrArg ((F'.map f).f i).hom h2).symm
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (u.naturality f) i) x.val

/-- The component of a décalage of a natural transformation is the restriction of its
component. -/
theorem decalageNatTrans_app {F F' : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (u : F ⟶ F')
    (reg : ∀ A i, IsSMulRegular ((F.obj A).X i) t)
    (reg' : ∀ A i, IsSMulRegular ((F'.obj A).X i) t) (A : C) :
    (decalageNatTrans t u reg reg').app A =
      NaturalEta.lift t (reg A) (reg' A) (u.app A) := by rfl

end Decalage

section Specialization

private theorem p28fd_isIso_right {C : Type*} [Category* C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsIso f) (hfg : IsIso (f ≫ g)) : IsIso g := by
  have := hf
  have := hfg
  exact IsIso.of_isIso_comp_left f g

variable (m : ℕ) [NeZero m]

private theorem p28fd_prim_regular : IsRegular t[cycl m] := by
  rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
  · subst m
    rw [cycl_one]
    exact isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h
  · exact isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)

private theorem p28fd_prim_kind : IsTaylorOrCyclotomic (cycl m) := by
  rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
  · subst m
    rw [cycl_one]
    exact isTaylorOrCyclotomic_h
  · exact Or.inr ⟨m, hm, rfl⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Termwise specialization at `q = ζ_m`
computes derived specialization on complexes with `Φ_m`-regular terms, for every `m ≥ 1`. -/
theorem isIso_specialization (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t[cycl m]) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app K) := by
  obtain ⟨-, g, hg, he⟩ := zetaHom_ker_flat_factor m
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl
    (p28fd_prim_regular m) K hK

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. A strict map of complexes with
`Φ_m`-regular terms which becomes invertible after derived reduction modulo `Φ_m` is a
quasi-isomorphism after termwise specialization at `q = ζ_m`: termwise specialization computes
derived specialization on both sides (`isIso_specialization`), and derived specialization is
the derived reduction modulo `Φ_m` followed by the flat extension `ℋ/Φ_m → k_m`. -/
theorem quasiIso_of_isIso_reduction {K C : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t[cycl m])
    (hC : ∀ i, IsSMulRegular (C.X i) t[cycl m]) (u : K ⟶ C)
    (hu : IsIso ((derivedReduction t[cycl m]).map (DerivedCategory.Q.map u))) :
    QuasiIso (G[m].map u) := by
  let L := derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)
  have hu' : IsIso (L.functor.map (DerivedCategory.Q.map u)) := by
    obtain ⟨-, g, hg, hz⟩ := zetaHom_ker_flat_factor m
    unfold L
    rw [← hz]
    exact isIso_baseChange_of_quotient _ g hg _ hu
  have h1 := isIso_specialization m K hK
  have h2 := isIso_specialization m C hC
  have nat := L.comparison.naturality u
  have hcomp : IsIso ((DerivedCategory.Q ⋙ L.functor).map u ≫ L.comparison.app C) := by
    have : IsIso ((DerivedCategory.Q ⋙ L.functor).map u) := hu'
    infer_instance
  rw [nat] at hcomp
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((extensionOfScalarsComplexGeneral.{0, 0, 0} (zetaHom m)).map u)
  exact p28fd_isIso_right (L.comparison.app K) _ h1 hcomp

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The strict completion unit is a
quasi-isomorphism after termwise specialization at `q = ζ_m`, for every `m ≥ 1`: it is
invertible after derived reduction modulo `Φ_m` because the strict model computes the derived
cyclotomic completion. -/
theorem quasiIso_completionUnit (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t[cycl m]) :
    QuasiIso (G[m].map (cyclotomicCompletionComplexUnit.app K)) := by
  refine quasiIso_of_isIso_reduction m hK (cyclotomicCompletionComplex_regular K _ hK) _ ?_
  obtain ⟨e, he⟩ := cyclotomicCompletionComplex_comparison.exists
  have h := (isCyclotomicCompletion_obj (DerivedCategory.Q.obj K)).unit_reduction
    (p28fd_prim_kind m) (s := 1) le_rfl
  rw [← cyclotomicCompletionUnit_app, pow_one] at h
  have hc := NatTrans.congr_app he K
  change cyclotomicCompletionUnit.app (DerivedCategory.Q.obj K) ≫ e.hom.app K =
    DerivedCategory.Q.map (cyclotomicCompletionComplexUnit.app K) at hc
  rw [← hc, Functor.map_comp]
  infer_instance

end Specialization

section Models

local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)

/-- Paper: Complete (I.1.6.1.2), p. 42. The completed enlarged affine complex: the strict
Milnor model of the cyclotomic completion of the extended enlarged nerve `E_ν`, functorial in
all maps of smooth `ℤ`-algebras before localization. -/
@[expose] def enlargedCohomologyComplex (ν : Enlargement) :
    SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  NaturalEta.nerve ν ⋙ cyclotomicCompletionComplex

/-- Paper: Complete (I.1.6.1.2), p. 42. The strict completion unit of the enlarged model. -/
def enlargedCohomologyComplexUnit (ν : Enlargement) :
    NaturalEta.nerve ν ⟶ enlargedCohomologyComplex ν :=
  Functor.whiskerLeft (NaturalEta.nerve ν) cyclotomicCompletionComplexUnit

/-- The value of the enlarged completed model is the strict completion of the enlarged nerve. -/
theorem enlargedCohomologyComplex_obj (ν : Enlargement) (A : SmoothZ) :
    (enlargedCohomologyComplex ν).obj A =
      cyclotomicCompletionComplex.obj ((NaturalEta.nerve ν).obj A) := by rfl

/-- On an algebra map the enlarged completed model applies the strict completion functor to the
nerve map. -/
theorem enlargedCohomologyComplex_map (ν : Enlargement) {A B : SmoothZ} (f : A ⟶ B) :
    (enlargedCohomologyComplex ν).map f =
      cyclotomicCompletionComplex.map ((NaturalEta.nerve ν).map f) := by rfl

/-- The component of the enlarged completion unit is the strict completion unit of the nerve. -/
theorem enlargedCohomologyComplexUnit_app (ν : Enlargement) (A : SmoothZ) :
    (enlargedCohomologyComplexUnit ν).app A =
      cyclotomicCompletionComplexUnit.app ((NaturalEta.nerve ν).obj A) := by rfl

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Every value of the enlarged completed model
realizes the derived cyclotomic completion of the enlarged nerve. -/
theorem enlargedCohomologyComplex_isCyclotomicCompletion (ν : Enlargement) (A : SmoothZ) :
    IsCyclotomicCompletion (DerivedCategory.Q.obj ((NaturalEta.nerve ν).obj A))
      (DerivedCategory.Q.obj ((enlargedCohomologyComplex ν).obj A)) :=
  cyclotomicCompletionComplex_isCyclotomicCompletion _

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Termwise regularity of either allowed scalar on
the original Habiro nerve, including the identity parameter at order one. -/
theorem habiro_regular (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ) :
    IsSMulRegular (E[A].X i) t[c] := by
  rcases hc with rfl | ⟨hm, rfl⟩
  · rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
    · subst m
      rw [qInt_one, map_one]
      intro x y hxy
      exact (one_smul Habiro x).symm.trans (hxy.trans (one_smul Habiro y))
    · exact habiro_nerve_regular A hm (Or.inr rfl) i
  · exact habiro_nerve_regular A hm (Or.inl rfl) i

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Termwise regularity passes from the
original nerve to its strict completion `K = habiroCohomologyComplex`: the cones of the tower
have terms biproducts of terms of the nerve, and products preserve regularity
(`cyclotomicCompletionComplex_regular`). -/
theorem habiroCohomologyComplex_regular (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ) :
    IsSMulRegular ((habiroCohomologyComplex.obj A).X i) t[c] :=
  cyclotomicCompletionComplex_regular _ _ (habiro_regular m hc A) i

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The completion unit of the original
nerve is a quasi-isomorphism after termwise specialization at `q = ζ_m`, for every `m ≥ 1`.
Unlike `quasiIso_completionUnit` this is stated for the named unit
`habiroCohomologyComplexUnit`, whose invertibility after derived reduction modulo `Φ_m` is
`isIso_habiroCohomologyComplexUnit_reduction`. -/
theorem quasiIso_habiroCompletionUnit (m : ℕ) [NeZero m] (A : SmoothZ)
    (hA : ∀ i, IsSMulRegular (E[A].X i) t[cycl m]) :
    QuasiIso (G[m].map (habiroCohomologyComplexUnit.app A)) := by
  refine quasiIso_of_isIso_reduction m (K := E[A]) (C := habiroCohomologyComplex.obj A) hA
    (cyclotomicCompletionComplex_regular _ _ hA) (habiroCohomologyComplexUnit.app A) ?_
  have h := isIso_habiroCohomologyComplexUnit_reduction (p28fd_prim_kind m) (s := 1) le_rfl
  rw [pow_one] at h
  have := h
  exact NatIso.isIso_app_of_isIso (Functor.whiskerRight
    (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q)
    (derivedReduction t[cycl m])) A

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The same for the enlarged completed
model and the enlarged nerve (`NaturalEta.regular`). -/
theorem enlargedCohomologyComplex_regular (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ) :
    IsSMulRegular (((enlargedCohomologyComplex ν).obj A).X i) t[c] :=
  cyclotomicCompletionComplex_regular _ _ (NaturalEta.regular ν m hc A) i

end Models

section Eta

local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Both allowed scalars are regular on `ℋ`. -/
theorem scalar_regular (m : ℕ) [NeZero m] {c : S} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    IsSMulRegular Habiro t[c] := by
  rcases hc with rfl | ⟨hm, rfl⟩
  · exact qInt_isSMulRegular (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  · exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)).left.isSMulRegular

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The strict functorial décalage `η_c` of the
completed original model `K = habiroCohomologyComplex`, a functor on smooth `ℤ`-algebras. -/
@[expose] def completedLEtaHabiro (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  decalageFunctor t[c] habiroCohomologyComplex (habiroCohomologyComplex_regular m hc)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The strict functorial décalage `η_c` of the
completed enlarged model. -/
@[expose] def completedLEtaEnlarged (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  decalageFunctor t[c] (enlargedCohomologyComplex ν) (enlargedCohomologyComplex_regular ν m hc)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Every value of `completedLEtaHabiro` is a derived
décalage `Lη_c` of the completed affine functor `C_ℋ(A) = habiroCohomology.obj A`: the strict
model is termwise `c`-regular and computes `C_ℋ(A)` by `habiroCohomologyComplex_comparison`. -/
theorem completedLEtaHabiro_isLEta (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    IsLEta t[c] (habiroCohomology.obj A) (DerivedCategory.Q.obj ((completedLEtaHabiro m hc).obj A)) :=
  ⟨scalar_regular m hc, habiroCohomologyComplex.obj A, habiroCohomologyComplex_regular m hc A,
    ⟨(habiroCohomologyComplex_comparison.exists.choose.app A).symm⟩, ⟨Iso.refl _⟩⟩

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Every value of `completedLEtaEnlarged` is a derived
décalage `Lη_c` of the completed enlarged complex. -/
theorem completedLEtaEnlarged_isLEta (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    IsLEta t[c] (DerivedCategory.Q.obj ((enlargedCohomologyComplex ν).obj A))
      (DerivedCategory.Q.obj ((completedLEtaEnlarged ν m hc).obj A)) :=
  ⟨scalar_regular m hc, (enlargedCohomologyComplex ν).obj A,
    enlargedCohomologyComplex_regular ν m hc A, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The strict natural transformation of
décalages induced by the completion unit of the original nerve. -/
def decalageUnitHabiro (m : ℕ) [NeZero m] {c : S} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    decalageFunctor t[c] (totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor _)
        (habiro_regular m hc) ⟶ completedLEtaHabiro m hc :=
  decalageNatTrans t[c] habiroCohomologyComplexUnit _ _

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The strict natural transformation of
décalages induced by the completion unit of the enlarged nerve. -/
def decalageUnitEnlarged (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    decalageFunctor t[c] (NaturalEta.nerve ν) (NaturalEta.regular ν m hc) ⟶
      completedLEtaEnlarged ν m hc :=
  decalageNatTrans t[c] (enlargedCohomologyComplexUnit ν) _ _

/-- The component of `decalageUnitHabiro` is the restriction of the strict completion unit to
the décalage submodules. -/
theorem decalageUnitHabiro_app (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    (decalageUnitHabiro m hc).app A =
      NaturalEta.lift t[c] (habiro_regular m hc A) (habiroCohomologyComplex_regular m hc A)
        (habiroCohomologyComplexUnit.app A) :=
  decalageNatTrans_app t[c] habiroCohomologyComplexUnit _ _ A

/-- The component of `decalageUnitEnlarged` is the restriction of the strict completion unit of
the enlarged nerve. -/
theorem decalageUnitEnlarged_app (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    (decalageUnitEnlarged ν m hc).app A =
      NaturalEta.lift t[c] (NaturalEta.regular ν m hc A)
        (enlargedCohomologyComplex_regular ν m hc A)
        ((enlargedCohomologyComplexUnit ν).app A) :=
  decalageNatTrans_app t[c] (enlargedCohomologyComplexUnit ν) _ _ A

/-- The component of `decalageUnitHabiro` restricts the strict completion unit. -/
theorem decalageUnitHabiro_val (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ)
    (x : decalageCycles t[c] E[A] i) :
    ((((decalageUnitHabiro m hc).app A).f i).hom x :
        decalageCycles t[c] (habiroCohomologyComplex.obj A) i).val =
      ((habiroCohomologyComplexUnit.app A).f i).hom x.val :=
  NaturalEta.lift_val t[c] _ _ (habiroCohomologyComplexUnit.app A) i x

/-- The component of `decalageUnitEnlarged` restricts the strict completion unit. -/
theorem decalageUnitEnlarged_val (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ)
    (x : decalageCycles t[c] ((NaturalEta.nerve ν).obj A) i) :
    ((((decalageUnitEnlarged ν m hc).app A).f i).hom x :
        decalageCycles t[c] ((enlargedCohomologyComplex ν).obj A) i).val =
      (((enlargedCohomologyComplexUnit ν).app A).f i).hom x.val :=
  NaturalEta.lift_val t[c] _ _ ((enlargedCohomologyComplexUnit ν).app A) i x

end Eta

section UnitFibre

local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)

private theorem p28fd_of_iso {k : Type} [CommRing k] {X Y : CochainComplex (ModuleCat.{0} k) ℤ}
    (a : X ⟶ Y) (h : IsIso a) : QuasiIso a := by
  have := h
  infer_instance

private theorem p28fd_one_case {m : ℕ} [NeZero m] {c : S} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m)
    (hm : m = 1) : t[c] = 1 := by
  subst hm
  rcases hc with rfl | ⟨hm, -⟩
  · rw [qInt_one, map_one]
  · exact absurd hm (lt_irrefl 1)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. For the identity parameter at order one
the décalage of a strict natural transformation is that transformation itself, so it stays a
quasi-isomorphism after specialization. -/
private theorem p28fd_unit_quasiIso_one {m : ℕ} [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : m = 1)
    {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t[c]) (hL : ∀ i, IsSMulRegular (L.X i) t[c])
    (u : K ⟶ L) (hu : QuasiIso (G[m].map u)) :
    QuasiIso (G[m].map (NaturalEta.lift t[c] hK hL u)) := by
  have ht := p28fd_one_case hc hm
  have hsq := congrArg G[m].map (NaturalEta.oneIso_naturality ht hK hL u)
  rw [Functor.map_comp, Functor.map_comp] at hsq
  have h1 : QuasiIso (G[m].map (NaturalEta.oneIso ht hL).hom) :=
    p28fd_of_iso _ (G[m].map_isIso _)
  have h2 : QuasiIso (G[m].map (NaturalEta.oneIso ht hK).hom) :=
    p28fd_of_iso _ (G[m].map_isIso _)
  have hcomp : QuasiIso (G[m].map (NaturalEta.lift t[c] hK hL u) ≫
      G[m].map (NaturalEta.oneIso ht hL).hom) := by
    rw [hsq]
    exact quasiIso_comp (hφ := h2) (hφ' := hu) _ _
  exact (quasiIso_iff_comp_right (φ := G[m].map (NaturalEta.lift t[c] hK hL u))
    (φ' := G[m].map (NaturalEta.oneIso ht hL).hom)).mp hcomp

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The strict décalage of the completion
unit of the enlarged nerve is a quasi-isomorphism after termwise specialization at `q = ζ_m`,
for every `m ≥ 1` and either allowed parameter: the unit itself is one
(`quasiIso_completionUnit`), and `eta_of_raw` carries that through `η_c` for `m > 1`, while at
`m = 1` the parameter is `1` and the décalage is the identity. -/
theorem quasiIso_decalageUnitEnlarged (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    QuasiIso (G[m].map ((decalageUnitEnlarged ν m hc).app A)) := by
  have hprim : ∀ i, IsSMulRegular (((NaturalEta.nerve ν).obj A).X i) t[cycl m] := by
    rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
    · subst m
      rw [cycl_one]
      exact nerve_h_regular ν A
    · exact nerve_regular ν A hm (isCyclOrQInt_cycl m)
  have hu : QuasiIso (G[m].map ((enlargedCohomologyComplexUnit ν).app A)) :=
    quasiIso_completionUnit m _ hprim
  rw [decalageUnitEnlarged_app ν m hc A]
  rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
  · exact p28fd_unit_quasiIso_one hc h.symm _ _ _ hu
  · have hc' : IsCyclOrQInt m c := hc.elim Or.inr (fun h => Or.inl h.2)
    exact Original.eta_of_raw hm hc' (NaturalEta.regular ν m hc A)
      (enlargedCohomologyComplex_regular ν m hc A) hprim
      (cyclotomicCompletionComplex_regular _ _ hprim) _ hu

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The same for the original nerve, at every
order greater than one (in particular at every prime power). -/
theorem quasiIso_decalageUnitHabiro (m : ℕ) [NeZero m] (hm : 1 < m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    QuasiIso (G[m].map ((decalageUnitHabiro m hc).app A)) := by
  have hprim : ∀ i, IsSMulRegular (E[A].X i) t[cycl m] :=
    habiro_nerve_regular A hm (isCyclOrQInt_cycl m)
  have hu : QuasiIso (G[m].map (habiroCohomologyComplexUnit.app A)) :=
    quasiIso_habiroCompletionUnit m A hprim
  have hc' : IsCyclOrQInt m c := hc.elim Or.inr (fun h => Or.inl h.2)
  rw [decalageUnitHabiro_app m hc A]
  exact Original.eta_of_raw hm hc' (habiro_regular m hc A)
    (habiroCohomologyComplex_regular m hc A) hprim
    (cyclotomicCompletionComplex_regular _ _ hprim) _ hu

end UnitFibre

section Fibre

/-! ### The completed fibres and the de Rham target as functors on smooth `ℤ`-algebras -/

local notation "k[" m "]" => CyclotomicField m ℚ

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. The de Rham target as a functor to `D(k_m)`:
the termwise base change to `k_m` of the integral de Rham diagram, extended by zero and
localized. Its value at `A` is the printed `Ω^•_{(A ⊗ k_m)/k_m}` by `deRhamFibreObjIso`. -/
@[expose] def deRhamFibre (m : ℕ) [NeZero m] :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{0} k[m]) :=
  deRham ⋙ Functor.mapHomologicalComplex
      (ModuleCat.extendScalars (algebraMap ℤ k[m])) (ComplexShape.up ℕ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. The value of the de Rham target at `A` is the
printed object `Ω^•_{(A ⊗ k_m)/k_m}` of `D(k_m)`, by the base-change identification of forms. -/
def deRhamFibreObjIso (m : ℕ) [NeZero m] (A : SmoothZ) :
    (deRhamFibre m).obj A ≅ deRhamOver k[m] A :=
  DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (NaturalForms.baseChangeIso k[m] A))

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The specialized completed enlarged décalage as a
functor to `D(k_m)`: termwise specialization of `η_c C_ν(−)` at `q = ζ_m`. -/
@[expose] def enlargedFibre (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{0} k[m]) :=
  completedLEtaEnlarged ν m hc ⋙ G[m] ⋙ DerivedCategory.Q

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The same for the original nerve. -/
@[expose] def habiroFibre (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{0} k[m]) :=
  completedLEtaHabiro m hc ⋙ G[m] ⋙ DerivedCategory.Q

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Termwise `Φ_m`-regularity of the enlarged
nerve for every `m ≥ 1` (at `m = 1` the divisor is `h`). -/
theorem nerve_prim_regular (ν : Enlargement) (m : ℕ) [NeZero m] (A : SmoothZ) (i : ℤ) :
    IsSMulRegular (((NaturalEta.nerve ν).obj A).X i) t[cycl m] := by
  rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
  · subst h
    rw [cycl_one]
    exact nerve_h_regular ν A i
  · exact nerve_regular ν A hm (isCyclOrQInt_cycl m) i

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Termwise `Φ_m`-regularity of the completed
enlarged model, for every `m ≥ 1`. -/
theorem enlargedCohomologyComplex_prim_regular (ν : Enlargement) (m : ℕ) [NeZero m]
    (A : SmoothZ) (i : ℤ) :
    IsSMulRegular (((enlargedCohomologyComplex ν).obj A).X i) t[cycl m] :=
  cyclotomicCompletionComplex_regular _ _ (fun j => nerve_prim_regular ν m A j) i

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Termwise `Φ_m`-regularity of the strict
décalage of the completed enlarged model: its terms are submodules of the terms above. -/
theorem completedLEtaEnlarged_prim_regular (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ) :
    IsSMulRegular (((completedLEtaEnlarged ν m hc).obj A).X i) t[cycl m] :=
  IsSMulRegular.submodule (decalageCycles t[c] ((enlargedCohomologyComplex ν).obj A) i) _
    (enlargedCohomologyComplex_prim_regular ν m A i)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The same for the original nerve, at every
order greater than one. -/
theorem habiroCohomologyComplex_prim_regular (m : ℕ) [NeZero m] (hm : 1 < m) (A : SmoothZ)
    (i : ℤ) : IsSMulRegular ((habiroCohomologyComplex.obj A).X i) t[cycl m] :=
  cyclotomicCompletionComplex_regular _ _ (habiro_nerve_regular A hm (isCyclOrQInt_cycl m)) i

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The same for its strict décalage. -/
theorem completedLEtaHabiro_prim_regular (m : ℕ) [NeZero m] (hm : 1 < m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ) :
    IsSMulRegular (((completedLEtaHabiro m hc).obj A).X i) t[cycl m] :=
  IsSMulRegular.submodule (decalageCycles t[c] (habiroCohomologyComplex.obj A) i) _
    (habiroCohomologyComplex_prim_regular m hm A i)

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. Termwise specialization of the strict completed
décalage computes the printed derived fibre `(Lη_c C_ν(A)) ⊗ᴸ_ℋ k_m`: the comparison from
derived to termwise extension of scalars is invertible on `Φ_m`-regular terms. -/
def enlargedFibreIso (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    derivedBaseChange (zetaHom m)
        (DerivedCategory.Q.obj ((completedLEtaEnlarged ν m hc).obj A)) ≅
      (enlargedFibre ν m hc).obj A :=
  @asIso _ _ _ _ _ (isIso_specialization m _ (completedLEtaEnlarged_prim_regular ν m hc A))

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. The same for the original nerve. -/
def habiroFibreIso (m : ℕ) [NeZero m] (hm : 1 < m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    derivedBaseChange (zetaHom m)
        (DerivedCategory.Q.obj ((completedLEtaHabiro m hc).obj A)) ≅
      (habiroFibre m hc).obj A :=
  @asIso _ _ _ _ _ (isIso_specialization m _ (completedLEtaHabiro_prim_regular m hm hc A))

end Fibre

section Comparison

/-! ### The named natural comparison with the de Rham target -/

local notation "k[" m "]" => CyclotomicField m ℚ
local notation "ext" => ComplexShape.embeddingUpNat.extendFunctor _
local notation "E[" A "]" =>
  (HomologicalComplex.extend (totalComplex habiroData A) ComplexShape.embeddingUpNat)

private def p28fd_natIsoOfQuasiIso {k : Type} [CommRing k] {C : Type*} [Category* C]
    {F F' : C ⥤ CochainComplex (ModuleCat.{0} k) ℤ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) :
    F ⋙ DerivedCategory.Q ≅ F' ⋙ DerivedCategory.Q := by
  have happ : ∀ A, IsIso ((Functor.whiskerRight u DerivedCategory.Q).app A) := fun A => by
    have := h A
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have : IsIso (Functor.whiskerRight u DerivedCategory.Q) := NatIso.isIso_of_isIso_app _
  exact asIso (Functor.whiskerRight u DerivedCategory.Q)

private theorem p28fd_map2 {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) : F.map a ≫ F.map b = F.map (a ≫ b) := by
  rw [CategoryTheory.Functor.map_comp]

private theorem p28fd_map3 {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z T : C} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T) :
    F.map a ≫ F.map b ≫ F.map c = F.map (a ≫ b ≫ c) := by
  rw [p28fd_map2, p28fd_map2]

/-- Cancel the inverse of a natural isomorphism against a tail of three maps. -/
private theorem p28fd_tail {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (a : F ≅ G) (A : C) {Z T V : D} (x : F.obj A ⟶ Z) (y : Z ⟶ T) (z : T ⟶ V)
    (w : F.obj A ⟶ T) (p : G.obj A ⟶ V) (hxy : x ≫ y = w)
    (hwz : w ≫ z = a.hom.app A ≫ p) : a.inv.app A ≫ x ≫ y ≫ z = p := by
  rw [← Category.assoc x, hxy, hwz, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Read off the components of the five-step zigzag of natural isomorphisms. -/
private theorem p28fd_chain {C D : Type*} [Category* C] [Category* D] {F G H I J L : C ⥤ D}
    (a : F ≅ G) (b : H ≅ F) (c : H ≅ I) (d : J ≅ I) (e : L ≅ J) (A : C) {Z : D}
    (X : L.obj A ⟶ Z) (p : F.obj A ⟶ Z)
    (h : b.inv.app A ≫ c.hom.app A ≫ d.inv.app A ≫ e.inv.app A ≫ X = p) :
    a.hom.app A ≫ (a.symm ≪≫ b.symm ≪≫ c ≪≫ d.symm ≪≫ e.symm).hom.app A ≫ X = p := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  exact h

private theorem p28fd_natIsoOfQuasiIso_hom_app {k : Type} [CommRing k] {C : Type*}
    [Category* C] {F F' : C ⥤ CochainComplex (ModuleCat.{0} k) ℤ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) (A : C) :
    (p28fd_natIsoOfQuasiIso u h).hom.app A = DerivedCategory.Q.map (u.app A) := by rfl

private def p28fd_extNatIso {k : Type} [CommRing k]
    {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) :
    F ⋙ ext ⋙ DerivedCategory.Q ≅ F' ⋙ ext ⋙ DerivedCategory.Q :=
  p28fd_natIsoOfQuasiIso (Functor.whiskerRight u ext)
    (fun A => (HomologicalComplex.quasiIso_extendMap_iff (u.app A) _).mpr (h A))

private theorem p28fd_extNatIso_hom_app {k : Type} [CommRing k]
    {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) (A : SmoothZ) :
    (p28fd_extNatIso u h).hom.app A =
      DerivedCategory.Q.map (HomologicalComplex.extendMap (u.app A)
        ComplexShape.embeddingUpNat) := by rfl

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The printed normalization of a comparison
`Θ` between the specialized completed décalage of the enlarged model and the de Rham target,
at order `m > 1` and for a factorization `c = t_m b`: for every `A` there are the printed
isomorphism `θ` of the de Rham complex with the specialized Bockstein complex of the nerve
(`BetaOnGenerators`: it sends `a₀ da₁ ∧ … ∧ daₙ` to the class of the divided-difference
cochain) and a strict map `π` from the specialized décalage of the nerve to that Bockstein
complex, such that
* read through the completion unit, the de Rham identification and `θ`, `Θ` is `π`;
* `π` sends the class of `x` in degree `n` to `b(ζ_m)ⁿ` times its Bockstein class.
Replacing `Θ` by `−Θ` replaces `π` by `−π`, which the last clause forbids as soon as one
Bockstein class is non-zero, so this pins the comparison (see `enlarged_pinning_witness`). -/
def BetaNormalizedEnlarged (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : 1 < m) (b : S)
    (Θ : enlargedFibre ν m hc ≅ deRhamFibre m) : Prop :=
  ∀ A : SmoothZ,
    ∃ (θ : (deRhamComplexOver k[m] A).extend ComplexShape.embeddingUpNat ≅
        G[m].obj (bockstein t[cycl m] ((NaturalEta.nerve ν).obj A)
          (nerve_regular ν A hm (isCyclOrQInt_cycl m))))
      (π : G[m].obj (decalage t[c] ((NaturalEta.nerve ν).obj A)
          (NaturalEta.regular ν m hc A)) ⟶
        G[m].obj (bockstein t[cycl m] ((NaturalEta.nerve ν).obj A)
          (nerve_regular ν A hm (isCyclOrQInt_cycl m)))),
      BetaOnGenerators ν A hm θ ∧
      DerivedCategory.Q.map (G[m].map ((decalageUnitEnlarged ν m hc).app A)) ≫
          Θ.hom.app A ≫ (deRhamFibreObjIso m A).hom ≫ DerivedCategory.Q.map θ.hom =
        DerivedCategory.Q.map π ∧
      ∀ (n : ℕ) (x : decalageCycles t[c] ((NaturalEta.nerve ν).obj A) n),
        ∃ y : decalageCycles t[cycl m] ((NaturalEta.nerve ν).obj A) n, y.val = x.val ∧
          π.f n ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x) =
            (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk
                (p := bocksteinRel t[cycl m] ((NaturalEta.nerve ν).obj A) n) y)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The named natural comparison for the enlarged
envelopes: the specialized strict décalage of the completed enlarged model is naturally
isomorphic to the de Rham target over `k_m`, by a comparison with the printed normalization. -/
theorem exists_enlargedComparison (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    ∃ Θ : enlargedFibre ν m hc ≅ deRhamFibre m,
      ∀ hm : 1 < m, ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
        BetaNormalizedEnlarged ν m hc hm b Θ := by
  obtain ⟨reg, K, D, W, κ, ω, l, r, hder, hnat, hqi, hnorm, -⟩ := rational_natural ν m hc
  let uIso := p28fd_natIsoOfQuasiIso
    (Functor.whiskerRight (decalageUnitEnlarged ν m hc) G[m])
    (fun A => quasiIso_decalageUnitEnlarged ν m hc A)
  let kIso : K ⋙ ext ≅
      decalageFunctor t[c] (NaturalEta.nerve ν) (NaturalEta.regular ν m hc) ⋙ G[m] :=
    NatIso.ofComponents κ (by
      intro A B f
      obtain ⟨uf, huf, hsq, -⟩ := hnat f
      have he : uf = NaturalEta.lift t[c] (NaturalEta.regular ν m hc A)
          (NaturalEta.regular ν m hc B) ((NaturalEta.nerve ν).map f) := by
        ext i x
        exact Subtype.ext ((huf i x).trans (NaturalEta.lift_val _ _ _ _ i x).symm)
      rw [he] at hsq
      exact hsq)
  let lIso := p28fd_extNatIso l (fun A => (hqi A).1)
  let rIso := p28fd_extNatIso r (fun A => (hqi A).2)
  let wIso : (deRham ⋙ Functor.mapHomologicalComplex
      (ModuleCat.extendScalars (algebraMap ℤ k[m])) (ComplexShape.up ℕ)) ≅ D :=
    NaturalForms.baseChangeNatIso k[m] D ω (fun {A B} f => ((hnat f).choose_spec).2.2)
  refine ⟨uIso.symm ≪≫ (Functor.isoWhiskerRight kIso DerivedCategory.Q).symm ≪≫ lIso ≪≫
    rIso.symm ≪≫ (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext)
      DerivedCategory.Q).symm, ?_⟩
  intro hm
  obtain ⟨b, hb, hb0, hA⟩ := hnorm hm
  refine ⟨b, hb, hb0, fun A => ?_⟩
  obtain ⟨γ, hγ1, hγ2⟩ := hA A
  refine ⟨(beta_normalization ν A hm).choose,
    (κ A).inv ≫ HomologicalComplex.extendMap (l.app A) ComplexShape.embeddingUpNat ≫ γ.hom,
    (beta_normalization ν A hm).choose_spec.2.2, ?_, hγ2⟩
  have hu : DerivedCategory.Q.map (G[m].map ((decalageUnitEnlarged ν m hc).app A)) =
      uIso.hom.app A :=
    (p28fd_natIsoOfQuasiIso_hom_app (Functor.whiskerRight (decalageUnitEnlarged ν m hc) G[m])
      (fun B => quasiIso_decalageUnitEnlarged ν m hc B) A).symm
  have h1 : (Functor.isoWhiskerRight kIso DerivedCategory.Q).inv.app A =
      DerivedCategory.Q.map ((κ A).inv) := by rfl
  have h2 : (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext)
      DerivedCategory.Q).inv.app A = DerivedCategory.Q.map
        (HomologicalComplex.extendMap ((ω A).hom ≫
          (NaturalForms.baseChangeIso k[m] A).inv) ComplexShape.embeddingUpNat) := by rfl
  have hl : lIso.hom.app A = DerivedCategory.Q.map
      (HomologicalComplex.extendMap (l.app A) ComplexShape.embeddingUpNat) :=
    p28fd_extNatIso_hom_app l (fun B => (hqi B).1) A
  have hr : rIso.hom.app A = DerivedCategory.Q.map
      (HomologicalComplex.extendMap (r.app A) ComplexShape.embeddingUpNat) :=
    p28fd_extNatIso_hom_app r (fun B => (hqi B).2) A
  have hdR : (deRhamFibreObjIso m A).hom = DerivedCategory.Q.map
      (HomologicalComplex.extendMap (NaturalForms.baseChangeIso k[m] A).hom
        ComplexShape.embeddingUpNat) := by rfl
  have hmerge : HomologicalComplex.extendMap ((ω A).hom ≫
        (NaturalForms.baseChangeIso k[m] A).inv) ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap (NaturalForms.baseChangeIso k[m] A).hom
        ComplexShape.embeddingUpNat =
      HomologicalComplex.extendMap (ω A).hom ComplexShape.embeddingUpNat := by
    rw [← HomologicalComplex.extendMap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2' : (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext)
        DerivedCategory.Q).inv.app A ≫ (deRhamFibreObjIso m A).hom =
      DerivedCategory.Q.map (HomologicalComplex.extendMap (ω A).hom
        ComplexShape.embeddingUpNat) := by
    rw [h2, hdR]
    exact (p28fd_map2 DerivedCategory.Q _ _).trans
      (congrArg DerivedCategory.Q.map hmerge)
  have hfin : DerivedCategory.Q.map (HomologicalComplex.extendMap (ω A).hom
        ComplexShape.embeddingUpNat) ≫
      DerivedCategory.Q.map (beta_normalization ν A hm).choose.hom =
      rIso.hom.app A ≫ DerivedCategory.Q.map γ.hom := by
    rw [hr]
    exact (p28fd_map2 DerivedCategory.Q _ _).trans
      ((congrArg DerivedCategory.Q.map hγ1).symm.trans
        (p28fd_map2 DerivedCategory.Q _ _).symm)
  rw [hu]
  refine p28fd_chain uIso (Functor.isoWhiskerRight kIso DerivedCategory.Q) lIso rIso
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext) DerivedCategory.Q) A _ _ ?_
  exact (congrArg (fun z => DerivedCategory.Q.map ((κ A).inv) ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap (l.app A)
        ComplexShape.embeddingUpNat) ≫ z)
    (p28fd_tail rIso A _ (deRhamFibreObjIso m A).hom _ _ _ h2' hfin)).trans
    (p28fd_map3 DerivedCategory.Q _ _ _)

/-- Read off the components of the five-step zigzag when the second leg points forwards. -/
private theorem p28fd_chain2 {C D : Type*} [Category* C] [Category* D] {F G H I J L : C ⥤ D}
    (a : F ≅ G) (b : F ≅ H) (c : H ≅ I) (d : J ≅ I) (e : L ≅ J) (A : C) {Z : D}
    (X : L.obj A ⟶ Z) (p : F.obj A ⟶ Z)
    (h : b.hom.app A ≫ c.hom.app A ≫ d.inv.app A ≫ e.inv.app A ≫ X = p) :
    a.hom.app A ≫ (a.symm ≪≫ b ≪≫ c ≪≫ d.symm ≪≫ e.symm).hom.app A ≫ X = p := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  exact h

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The printed normalization of a comparison `Θ`
between the specialized completed décalage of the original model `C_ℋ(−)` and the de Rham
target, at a prime power `m` and for a factorization `c = t_m b`: for every `A` there are the
printed isomorphism `β` of the de Rham complex with the specialized Bockstein complex of the
original nerve (`OrigBetaOnGenerators`) and a strict map `π` from the specialized décalage of
that nerve to the Bockstein complex, with the same two properties as
`BetaNormalizedEnlarged`. -/
def BetaNormalizedHabiro (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : IsPrimePow m) (b : S)
    (Θ : habiroFibre m hc ≅ deRhamFibre m) : Prop :=
  ∀ A : SmoothZ,
    ∃ (β : (deRhamComplexOver k[m] A).extend ComplexShape.embeddingUpNat ≅
        G[m].obj (bockstein t[cycl m] E[A]
          (habiro_nerve_regular A hm.one_lt (isCyclOrQInt_cycl m))))
      (π : G[m].obj (decalage t[c] E[A] (habiro_regular m hc A)) ⟶
        G[m].obj (bockstein t[cycl m] E[A]
          (habiro_nerve_regular A hm.one_lt (isCyclOrQInt_cycl m)))),
      Original.OrigBetaOnGenerators ν A hm β ∧
      DerivedCategory.Q.map (G[m].map ((decalageUnitHabiro m hc).app A)) ≫
          Θ.hom.app A ≫ (deRhamFibreObjIso m A).hom ≫ DerivedCategory.Q.map β.hom =
        DerivedCategory.Q.map π ∧
      ∀ (n : ℕ) (x : decalageCycles t[c] E[A] n),
        ∃ y : decalageCycles t[cycl m] E[A] n, y.val = x.val ∧
          π.f n ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x) =
            (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t[cycl m] E[A] n) y)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The named natural comparison for the original
complex `C_ℋ(−)` at a prime power: the specialized strict décalage of the completed original
model is naturally isomorphic to the de Rham target over `k_m`, by a comparison with the
printed normalization. -/
theorem exists_habiroComparison (ν : Enlargement) (m : ℕ) [NeZero m] (hm : IsPrimePow m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    ∃ Θ : habiroFibre m hc ≅ deRhamFibre m,
      ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
        BetaNormalizedHabiro ν m hc hm b Θ := by
  have hc' : IsCyclOrQInt m c := hc.elim Or.inr (fun h => Or.inl h.2)
  obtain ⟨K, D, W, φ, ω, l, r, hq, hder, hnat, hqi, hnorm, -, -⟩ :=
    Original.prime_natural_named ν hm hc'
  let uIso := p28fd_natIsoOfQuasiIso
    (Functor.whiskerRight (decalageUnitHabiro m hc) G[m])
    (fun A => quasiIso_decalageUnitHabiro m hm.one_lt hc A)
  let φNat : decalageFunctor t[c] (totalComplexFunctor habiroData ⋙
      ComplexShape.embeddingUpNat.extendFunctor _) (habiro_regular m hc) ⋙ G[m] ⟶ K ⋙ ext :=
    { app := φ, naturality := fun A B f => (hnat f).1 }
  let φIso := p28fd_natIsoOfQuasiIso φNat hq
  let lIso := p28fd_extNatIso l (fun A => (hqi A).1)
  let rIso := p28fd_extNatIso r (fun A => (hqi A).2)
  let wIso : (deRham ⋙ Functor.mapHomologicalComplex
      (ModuleCat.extendScalars (algebraMap ℤ k[m])) (ComplexShape.up ℕ)) ≅ D :=
    NaturalForms.baseChangeNatIso k[m] D ω (fun {A B} f => (hnat f).2)
  refine ⟨uIso.symm ≪≫ φIso ≪≫ lIso ≪≫ rIso.symm ≪≫
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext) DerivedCategory.Q).symm, ?_⟩
  obtain ⟨b, hb, hb0, hA⟩ := hnorm
  refine ⟨b, hb, hb0, fun A => ?_⟩
  obtain ⟨γ, β, hβ, hγ1, hγ2⟩ := hA A
  refine ⟨β, φ A ≫ HomologicalComplex.extendMap (l.app A) ComplexShape.embeddingUpNat ≫ γ.hom,
    hβ, ?_, hγ2⟩
  have hu : DerivedCategory.Q.map (G[m].map ((decalageUnitHabiro m hc).app A)) =
      uIso.hom.app A :=
    (p28fd_natIsoOfQuasiIso_hom_app (Functor.whiskerRight (decalageUnitHabiro m hc) G[m])
      (fun B => quasiIso_decalageUnitHabiro m hm.one_lt hc B) A).symm
  have h2 : (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext)
      DerivedCategory.Q).inv.app A = DerivedCategory.Q.map
        (HomologicalComplex.extendMap ((ω A).hom ≫
          (NaturalForms.baseChangeIso k[m] A).inv) ComplexShape.embeddingUpNat) := by rfl
  have hl : lIso.hom.app A = DerivedCategory.Q.map
      (HomologicalComplex.extendMap (l.app A) ComplexShape.embeddingUpNat) :=
    p28fd_extNatIso_hom_app l (fun B => (hqi B).1) A
  have hr : rIso.hom.app A = DerivedCategory.Q.map
      (HomologicalComplex.extendMap (r.app A) ComplexShape.embeddingUpNat) :=
    p28fd_extNatIso_hom_app r (fun B => (hqi B).2) A
  have hdR : (deRhamFibreObjIso m A).hom = DerivedCategory.Q.map
      (HomologicalComplex.extendMap (NaturalForms.baseChangeIso k[m] A).hom
        ComplexShape.embeddingUpNat) := by rfl
  have hmerge : HomologicalComplex.extendMap ((ω A).hom ≫
        (NaturalForms.baseChangeIso k[m] A).inv) ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap (NaturalForms.baseChangeIso k[m] A).hom
        ComplexShape.embeddingUpNat =
      HomologicalComplex.extendMap (ω A).hom ComplexShape.embeddingUpNat := by
    rw [← HomologicalComplex.extendMap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2' : (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext)
        DerivedCategory.Q).inv.app A ≫ (deRhamFibreObjIso m A).hom =
      DerivedCategory.Q.map (HomologicalComplex.extendMap (ω A).hom
        ComplexShape.embeddingUpNat) := by
    rw [h2, hdR]
    exact (p28fd_map2 DerivedCategory.Q _ _).trans
      (congrArg DerivedCategory.Q.map hmerge)
  have hfin : DerivedCategory.Q.map (HomologicalComplex.extendMap (ω A).hom
        ComplexShape.embeddingUpNat) ≫ DerivedCategory.Q.map β.hom =
      rIso.hom.app A ≫ DerivedCategory.Q.map γ.hom := by
    rw [hr]
    exact (p28fd_map2 DerivedCategory.Q _ _).trans
      ((congrArg DerivedCategory.Q.map hγ1).symm.trans
        (p28fd_map2 DerivedCategory.Q _ _).symm)
  rw [hu]
  refine p28fd_chain2 uIso φIso lIso rIso
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight wIso ext) DerivedCategory.Q) A _ _ ?_
  exact (congrArg (fun z => DerivedCategory.Q.map (φ A) ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap (l.app A)
        ComplexShape.embeddingUpNat) ≫ z)
    (p28fd_tail rIso A _ (deRhamFibreObjIso m A).hom _ _ _ h2' hfin)).trans
    (p28fd_map3 DerivedCategory.Q _ _ _)


section Named

/-! ### The named natural equivalences of Theorem I.3.1.3.1 -/

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, equation (I.3.1.3.4). The printed source of the
décalage comparison for the enlarged envelopes as a functor: `A ↦ (Lη_c C_ν(A)) ⊗ᴸ_ℋ k_m`,
where `C_ν(A)` is the strict completed model (`enlargedCohomologyComplex`, a cyclotomic
completion of `E_ν(A)` by `enlargedCohomologyComplex_isCyclotomicCompletion`) and `Lη_c` is
its strict décalage (a derived décalage by `completedLEtaEnlarged_isLEta`). -/
@[expose] def enlargedDerivedFibre (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{0} k[m]) :=
  completedLEtaEnlarged ν m hc ⋙ DerivedCategory.Q ⋙
    (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor

/-- The value of the printed source is the derived fibre of the strict décalage. -/
theorem enlargedDerivedFibre_obj (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    (enlargedDerivedFibre ν m hc).obj A = derivedBaseChange (zetaHom m)
      (DerivedCategory.Q.obj ((completedLEtaEnlarged ν m hc).obj A)) := by rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The same for the original complex `C_ℋ(−)`. -/
@[expose] def habiroDerivedFibre (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{0} k[m]) :=
  completedLEtaHabiro m hc ⋙ DerivedCategory.Q ⋙
    (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor

/-- The value of the printed source is the derived fibre of the strict décalage. -/
theorem habiroDerivedFibre_obj (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    (habiroDerivedFibre m hc).obj A = derivedBaseChange (zetaHom m)
      (DerivedCategory.Q.obj ((completedLEtaHabiro m hc).obj A)) := by rfl

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. Derived and termwise specialization of the
completed enlarged décalage agree, naturally in `A`: the comparison of
`derivedExtensionScalarsGeneral` is invertible on complexes with `Φ_m`-regular terms. -/
def enlargedSpecializationIso (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    enlargedDerivedFibre ν m hc ≅ enlargedFibre ν m hc :=
  NatIso.ofComponents (enlargedFibreIso ν m hc)
    (fun {_A _B} f => (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.naturality
      ((completedLEtaEnlarged ν m hc).map f))

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. The same for the original complex, at every
order greater than one. -/
def habiroSpecializationIso (m : ℕ) [NeZero m] (hm : 1 < m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    habiroDerivedFibre m hc ≅ habiroFibre m hc :=
  NatIso.ofComponents (habiroFibreIso m hm hc)
    (fun {_A _B} f => (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.naturality
      ((completedLEtaHabiro m hc).map f))

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, equation (I.3.1.3.4), clauses for the
enlargements. The named comparison of the specialized completed décalage with the de Rham
target, for `c = [m]_q` (`m ≥ 1`) or `c = t_m` (`m > 1`), with the printed normalization
(`enlargedFibreComparison_beta`). -/
def enlargedFibreComparison (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) : enlargedFibre ν m hc ≅ deRhamFibre m :=
  (exists_enlargedComparison ν m hc).choose

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The named comparison is the printed one: for
`m > 1` it satisfies the normalization of `BetaNormalizedEnlarged` for the factorization
`c = t_m b` of the printed proof. -/
theorem enlargedFibreComparison_beta (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    ∀ hm : 1 < m, ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
      BetaNormalizedEnlarged ν m hc hm b (enlargedFibreComparison ν m hc) :=
  (exists_enlargedComparison ν m hc).choose_spec

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, equation (I.3.1.3.4). The natural equivalence
`(Lη_c C_ν(−)) ⊗ᴸ_ℋ k_m ≃ Ω^•_{(− ⊗ k_m)/k_m}` in `D(k_m)` for the enlarged envelopes, for
`c = [m]_q` (`m ≥ 1`, including `m = 1`, where `[1]_q = 1`) and for `c = t_m` (`m > 1`). This
is a single isomorphism of functors on smooth `ℤ`-algebras, so it is natural in `A` by
construction; its value at `A` is pinned by `enlargedFibreComparison_beta`. -/
def enlargedDecalageComparison (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    enlargedDerivedFibre ν m hc ≅ deRhamFibre m :=
  enlargedSpecializationIso ν m hc ≪≫ enlargedFibreComparison ν m hc

/-- The named natural equivalence is the specialization comparison followed by the pinned
comparison of the termwise fibres. -/
theorem enlargedDecalageComparison_eq (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    enlargedDecalageComparison ν m hc =
      enlargedSpecializationIso ν m hc ≪≫ enlargedFibreComparison ν m hc := by rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, equation (I.3.1.3.4), last sentence. The named
comparison for the original complex `C_ℋ(−)` at a prime power, with the printed
normalization (`habiroFibreComparison_beta`). -/
def habiroFibreComparison (ν : Enlargement) (m : ℕ) [NeZero m] (hm : IsPrimePow m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) : habiroFibre m hc ≅ deRhamFibre m :=
  (exists_habiroComparison ν m hm hc).choose

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The named comparison for `C_ℋ(−)` is the
printed one. -/
theorem habiroFibreComparison_beta (ν : Enlargement) (m : ℕ) [NeZero m] (hm : IsPrimePow m)
    {c : S} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
      BetaNormalizedHabiro ν m hc hm b (habiroFibreComparison ν m hm hc) :=
  (exists_habiroComparison ν m hm hc).choose_spec

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, equation (I.3.1.3.4), last sentence. The natural
equivalence `(Lη_c C_ℋ(−)) ⊗ᴸ_ℋ k_m ≃ Ω^•_{(− ⊗ k_m)/k_m}` in `D(k_m)` at every prime power
`m`, for both `c = [m]_q` and `c = t_m`. -/
def habiroDecalageComparison (ν : Enlargement) (m : ℕ) [NeZero m] (hm : IsPrimePow m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    habiroDerivedFibre m hc ≅ deRhamFibre m :=
  habiroSpecializationIso m hm.one_lt hc ≪≫ habiroFibreComparison ν m hm hc

/-- The named natural equivalence is the specialization comparison followed by the pinned
comparison of the termwise fibres. -/
theorem habiroDecalageComparison_eq (ν : Enlargement) (m : ℕ) [NeZero m] (hm : IsPrimePow m)
    {c : S} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    habiroDecalageComparison ν m hm hc =
      habiroSpecializationIso m hm.one_lt hc ≪≫ habiroFibreComparison ν m hm hc := by rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, equation (I.3.1.3.4) at `m = 1`. At order one
`[1]_q = 1`, the décalage is the identity and the comparison reads
`C_ν(A) ⊗ᴸ_ℋ k_1 ≃ Ω^•_{(A ⊗ ℚ)/ℚ}`; the named equivalence covers this case. -/
theorem enlargedDecalageComparison_one (ν : Enlargement) (A : SmoothZ) :
    Nonempty ((enlargedDerivedFibre ν 1 (c := qInt 1) (Or.inl rfl)).obj A ≅
      (deRhamFibre 1).obj A) :=
  ⟨(enlargedDecalageComparison ν 1 (c := qInt 1) (Or.inl rfl)).app A⟩

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, equation (I.3.1.3.4). The printed pointwise
equivalence for the enlarged envelopes with every object and the map named: the value at `A` of
the named natural equivalence, followed by the identification of the de Rham target with
`Ω^•_{(A ⊗ k_m)/k_m}`. -/
def enlargedRationalComparison (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    derivedBaseChange (zetaHom m)
        (DerivedCategory.Q.obj ((completedLEtaEnlarged ν m hc).obj A)) ≅
      deRhamOver k[m] A :=
  (enlargedDecalageComparison ν m hc).app A ≪≫ deRhamFibreObjIso m A

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The source of `enlargedRationalComparison` is the
printed object `(Lη_c C_ν(A)) ⊗ᴸ_ℋ k_m`: the strict completed model is a cyclotomic completion
of the nerve and its strict décalage is a derived décalage of that completion. -/
theorem enlargedRationalComparison_source (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    IsCyclotomicCompletion (derivedTotal (enlargedData ν) A)
        (DerivedCategory.Q.obj ((enlargedCohomologyComplex ν).obj A)) ∧
      IsLEta t[c] (DerivedCategory.Q.obj ((enlargedCohomologyComplex ν).obj A))
        (DerivedCategory.Q.obj ((completedLEtaEnlarged ν m hc).obj A)) :=
  ⟨enlargedCohomologyComplex_isCyclotomicCompletion ν A,
    completedLEtaEnlarged_isLEta ν m hc A⟩

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, last sentence. The printed pointwise equivalence
for the original complex `C_ℋ(A)` at a prime power, with every object and the map named. -/
def habiroRationalComparison (ν : Enlargement) (m : ℕ) [NeZero m] (hm : IsPrimePow m) {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    derivedBaseChange (zetaHom m)
        (DerivedCategory.Q.obj ((completedLEtaHabiro m hc).obj A)) ≅
      deRhamOver k[m] A :=
  (habiroDecalageComparison ν m hm hc).app A ≪≫ deRhamFibreObjIso m A

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The source of `habiroRationalComparison` is the
printed object `(Lη_c C_ℋ(A)) ⊗ᴸ_ℋ k_m`. -/
theorem habiroRationalComparison_source (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    IsCyclotomicCompletion (derivedTotal habiroData A)
        (DerivedCategory.Q.obj (habiroCohomologyComplex.obj A)) ∧
      IsLEta t[c] (habiroCohomology.obj A)
        (DerivedCategory.Q.obj ((completedLEtaHabiro m hc).obj A)) :=
  ⟨habiroCohomologyComplex_isCyclotomicCompletion A, completedLEtaHabiro_isLEta m hc A⟩

end Named

/-! ### Non-degenerate witnesses and sign rigidity -/

section Witness

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. In the cyclotomic coefficient field the degree-zero
normalization `1` differs from `-1`: the printed normalization therefore fixes a sign. -/
theorem one_ne_neg_one (m : ℕ) [NeZero m] : (1 : k[m]) ≠ -1 := by
  intro h
  have h2 : (1 : k[m]) + 1 = 0 := (neg_eq_iff_add_eq_zero).mp h.symm
  have h0 : (2 : k[m]) = 0 := by rw [← h2]; norm_num
  exact two_ne_zero h0

/-- Over a field of characteristic zero a module element equal to its own negative vanishes. -/
private theorem p28fd_eq_zero_of_add_self {m : ℕ} [NeZero m] {M : ModuleCat.{0} k[m]} {w : M}
    (h : w + w = 0) : w = 0 := by
  have h2 : (2 : k[m]) • w = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Sign rigidity of the printed normalization: a map
of complexes of `k_m`-modules and its negative never take the same non-zero value on a chain.
Applied to the normalizing map `π` of `BetaNormalizedEnlarged` (or `BetaNormalizedHabiro`) at a
generator with non-zero Bockstein class, this says that the normalized comparison cannot be
replaced by its negative: `Φ ≠ -Φ`. -/
theorem normalized_value_ne_neg {m : ℕ} [NeZero m]
    {X Y : CochainComplex (ModuleCat.{0} k[m]) ℤ} (π : X ⟶ Y) (n : ℤ) (z : X.X n) (w : Y.X n)
    (hw : w ≠ 0) (h : (π.f n).hom z = w) : ((-π).f n).hom z ≠ w := by
  intro h'
  refine hw (p28fd_eq_zero_of_add_self ?_)
  have hneg : ((-π).f n).hom z = -((π.f n).hom z) := by simp
  rw [hneg, h] at h'
  exact (neg_eq_iff_add_eq_zero).mp h'

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The affine line `ℤ[x₀]` as a smooth `ℤ`-algebra:
the test object on which the de Rham target is non-degenerate in positive degree. -/
def affineLine : SmoothZ :=
  ⟨CommRingCat.of (MvPolynomial (Fin 1) ℤ), by
    show Algebra.Smooth ℤ (MvPolynomial (Fin 1) ℤ)
    exact ⟨inferInstance, inferInstance⟩⟩

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. The de Rham target of the comparison is
non-degenerate on the affine line: `Ω^1_{(ℤ[x₀] ⊗ k_m)/k_m} ≠ 0`, witnessed by `dx₀`, which is a
basis vector of the free rank-one module of differentials. So the comparisons below are not
equivalences of zero objects. -/
theorem affineLine_oneForm_ne_zero (m : ℕ) [NeZero m] :
    ∃ ω : (deRhamComplexOver k[m] affineLine).X 1, ω ≠ 0 := by
  have hB : Nontrivial (k[m] ⊗[ℤ] MvPolynomial (Fin 1) ℤ) :=
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 1) ℤ k[m]).toEquiv.nontrivial
  let b : Module.Basis (Fin 1) (k[m] ⊗[ℤ] MvPolynomial (Fin 1) ℤ)
      (Ω[(k[m] ⊗[ℤ] MvPolynomial (Fin 1) ℤ)⁄k[m]]) :=
    ((KaehlerDifferential.mvPolynomialBasis ℤ (Fin 1)).baseChange
        (k[m] ⊗[ℤ] MvPolynomial (Fin 1) ℤ)).map
      (KaehlerDifferential.tensorKaehlerEquiv ℤ k[m] (MvPolynomial (Fin 1) ℤ)
        (k[m] ⊗[ℤ] MvPolynomial (Fin 1) ℤ))
  have h0 : b 0 ≠ 0 := b.ne_zero 0
  refine ⟨(exteriorPower.oneEquiv _ _).symm (b 0), fun h => h0 ?_⟩
  exact (LinearEquiv.map_eq_zero_iff _).mp h

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The non-degenerate witness at order two for the
affine line: the de Rham target has a non-zero one-form, and both the enlarged and the original
completed décalage are equivalent to it after specialization along `ζ_2`. -/
theorem affineLine_witness_two (ν : Enlargement) :
    (∃ ω : (deRhamComplexOver k[2] affineLine).X 1, ω ≠ 0) ∧
      Nonempty ((enlargedDerivedFibre ν 2 (c := cycl 2) (Or.inr ⟨one_lt_two, rfl⟩)).obj affineLine ≅
        (deRhamFibre 2).obj affineLine) ∧
      Nonempty ((habiroDerivedFibre 2 (c := cycl 2) (Or.inr ⟨one_lt_two, rfl⟩)).obj affineLine ≅
        (deRhamFibre 2).obj affineLine) :=
  ⟨affineLine_oneForm_ne_zero 2,
    ⟨(enlargedDecalageComparison ν 2 (c := cycl 2) (Or.inr ⟨one_lt_two, rfl⟩)).app affineLine⟩,
    ⟨(habiroDecalageComparison ν 2 Nat.prime_two.isPrimePow
      (c := cycl 2) (Or.inr ⟨one_lt_two, rfl⟩)).app affineLine⟩⟩

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The non-degenerate witness at order one, where
`c = [1]_q = 1` and `k_1 = ℚ`: the de Rham target again has a non-zero one-form. -/
theorem affineLine_witness_one (ν : Enlargement) :
    (∃ ω : (deRhamComplexOver k[1] affineLine).X 1, ω ≠ 0) ∧
      Nonempty ((enlargedDerivedFibre ν 1 (c := qInt 1) (Or.inl rfl)).obj affineLine ≅
        (deRhamFibre 1).obj affineLine) :=
  ⟨affineLine_oneForm_ne_zero 1,
    ⟨(enlargedDecalageComparison ν 1 (c := qInt 1) (Or.inl rfl)).app affineLine⟩⟩

end Witness

/-! ### Étale descent -/

section Etale

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, étale descent. The named comparison of chart
complexes on the affine étale basis of a smooth scheme induced by a natural transformation of
functors on smooth algebras. -/
def chartComparison (Y : Descent.smoothSchemes.FullSubcategory) {B : Type} [CommRing B]
    {F G : SmoothZ ⥤ CochainComplex (ModuleCat.{0} B) ℕ} (i : F ⟶ G) :
    Descent.chartComplex Y F ⟶ Descent.chartComplex Y G where
  f n := Functor.whiskerLeft (Descent.chartRings Y) (Functor.whiskerRight i (eval _ _ n))
  comm' n n' _ := by
    apply NatTrans.ext
    funext X
    exact (i.app ((Descent.chartRings Y).obj X)).comm n n'

/-- The named chart comparison commutes with restriction to an affine étale chart: on the chart
`X` it is the value of the natural transformation at the ring of that chart. -/
theorem chartComparison_app (Y : Descent.smoothSchemes.FullSubcategory) {B : Type} [CommRing B]
    {F G : SmoothZ ⥤ CochainComplex (ModuleCat.{0} B) ℕ} (i : F ⟶ G) (n : ℕ) :
    ∀ X, ((chartComparison Y i).f n).app X = (i.app ((Descent.chartRings Y).obj X)).f n :=
  fun _ => rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, étale descent. The rational comparison descends to
the small étale site of every smooth scheme, against the de Rham functor itself: there are strict
models `K` (of the specialized completed décalage, pinned by `rational_natural`) and `D` (of de
Rham), a natural zigzag `K ⟶ W ⟵ D` of objectwise quasi-isomorphisms whose induced chart
comparisons are the named `chartComparison Y l` and `chartComparison Y r`, a named natural
isomorphism `D ≅ Ω^•_{(· ⊗ k_m)/k_m}`, and an isomorphism of étale hypercohomologies both with
`D` and with the de Rham functor. -/
theorem etaleDescent (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (Y : Descent.smoothSchemes.FullSubcategory) :
    ∃ (K D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℕ) (l : K ⟶ W) (r : D ⟶ W)
      (_ : ∀ A, QuasiIso (l.app A)) (_ : ∀ A, QuasiIso (r.app A))
      (_ : (deRham ⋙ Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (algebraMap ℤ k[m])) (ComplexShape.up ℕ)) ≅ D),
      Nonempty (Descent.etaleSections Y K ≅ Descent.etaleSections Y D) ∧
        Nonempty (Descent.etaleSections Y K ≅ Descent.etaleSections Y
          (deRham ⋙ Functor.mapHomologicalComplex
            (ModuleCat.extendScalars (algebraMap ℤ k[m])) (ComplexShape.up ℕ))) := by
  obtain ⟨reg, K, D, W, κ, ω, l, r, hder, hnat, hqi, hnorm, hdesc⟩ := rational_natural ν m hc
  refine ⟨K, D, W, l, r, fun A => (hqi A).1, fun A => (hqi A).2,
    NaturalForms.baseChangeNatIso k[m] D ω (fun f => ((hnat f).choose_spec).2.2), hdesc Y, ?_⟩
  obtain ⟨e⟩ := hdesc Y
  refine ⟨e ≪≫ (Descent.etaleSections_of_quasiIso Y
    (NaturalForms.baseChangeNatIso k[m] D ω (fun f => ((hnat f).choose_spec).2.2)).inv
    (fun A => ?_)).some⟩
  have : IsIso ((NaturalForms.baseChangeNatIso k[m] D ω
    (fun f => ((hnat f).choose_spec).2.2)).inv.app A) := inferInstance
  infer_instance

end Etale



end Comparison

end Masullo.ADII.Hab.FunctorialDecalage
