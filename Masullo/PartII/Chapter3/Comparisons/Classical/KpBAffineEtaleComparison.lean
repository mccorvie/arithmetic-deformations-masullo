module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBAffineEtaleComparison_Descent
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison

/-!
# The affine étale formula on `K_p`

Complete, Theorem II.3.8.4.1, p. 211, Equation (II.3.8.4.4) (`2:eq:p-etale-affine`,
lines 17500–17507), with the coefficients of Equation (II.3.8.4.2), pp. 210–211.

Let `X` be smooth over `A/I`, let `U = Spec R` be an affine open of `X` and let `(B,J) → (B',J')` be
a map to a bounded perfect prism with `J' = (e)`. For every `r ≥ 1` we prove
`RΓ(Spec(T[1/p]), ℤ/p ^ r) ≃ fib(1 - φ | ((K_p(U) ⊗ᴸ_B B')^ ⊗ᴸ ℤ/p ^ r)[1/e])`.

* `K_p(U)` is `KpSmall`, the `B`-linear complex in the universe of the scheme. Its universe lift is
  identified with `KpB` by `raiseKp`.
* `φ` is induced by `KpSmallFrobenius`, the descent of the named Frobenius `KpBFrobenius`.
* The order of the operations on the right is extension of scalars, completion at `(p,e)`, reduction
  modulo `p ^ r`, inversion of `e`, and then the fibre of `1 - φ`. See `etaleCoefficients_eq`.
* `Spec(T[1/p])` is `affineGenericFibre`, and the left side is the right derived functor of global
  sections on its small étale site, at the constant sheaf `ℤ/p ^ r`.

No chart, resolution, presentation or marked diagram occurs in the hypotheses. In the proof we
choose one Čech–Alexander diagram `D` of marked prisms. The comparison with `K_p` is `kpSmallIso`,
whose universe lift is `raiseKp` followed by `kpIsoSpec`. The Laurent chart is
`PerfectTarget.laurentChart` of the same `D`.

The fibre is expressed by distinguished triangles in the derived category of abelian groups. The
formula gives the existence of the equivalence for each `r`. We do not treat here the sheaf
statement, independence of the equivalence of choices, or compatibility in `r`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open SemilinearBaseChange ElementInversion
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local instance kpEtaleFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Fibre

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two fibres of the same map are isomorphic, compatibly with the maps to the source. -/
theorem fibre_unique {F F' M M' : C} {h : M ⟶ M'} {i : F ⟶ M} {i' : F' ⟶ M}
    {j : M' ⟶ F⟦(1 : ℤ)⟧} {j' : M' ⟶ F'⟦(1 : ℤ)⟧}
    (ht : Triangle.mk i h j ∈ distTriang C) (ht' : Triangle.mk i' h j' ∈ distTriang C) :
    ∃ e : F ≅ F', e.hom ≫ i' = i := by
  obtain ⟨a, ha, hb⟩ := complete_distinguished_triangle_morphism₁ _ _ ht ht' (𝟙 M) (𝟙 M')
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let t : Triangle.mk i h j ⟶ Triangle.mk i' h j' :=
    { hom₁ := a
      hom₂ := 𝟙 M
      hom₃ := 𝟙 M'
      comm₁ := ha
      comm₂ := (Category.comp_id _).trans (Category.id_comp _).symm
      comm₃ := hb }
  have : IsIso a := isIso₁_of_isIso₂₃ t ht ht' (inferInstanceAs (IsIso (𝟙 M)))
    (inferInstanceAs (IsIso (𝟙 M')))
  exact ⟨asIso a, ha.symm.trans (Category.comp_id _)⟩

end Fibre

section Spec

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (k : AllOrders.Choice) {p : Nat.Primes} (J : JointCompletion N)
  {R : Type u} [CommRing R] (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "𝐁" => CompletedBase (JointCompletion.prism J) p
local notation "φB" => completedFrobenius p (JointCompletion.normalization J)

variable {B' : CommAlgCat.{u} (CompletedBase J.prism p)}
  (T : PerfectTarget p J.normalization B')

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The scheme `Spec(T[1/p])` for `U = Spec R` over
`A/I`. Here `T` is the `p`-completed base change to `C' = B'/J'` of the completed Adams pullback of
`R`. -/
@[expose] def affineGenericFibre : Scheme.{u} :=
  letI := (affineScalars J g).toAlgebra
  EtaleCoefficients.genericFibre T R

/-- The rings in `affineGenericFibre`. The Adams pullback `Y` of `R` is an algebra over `C = B/J`,
and `T` is the `p`-adic completion of `C' ⊗_C Y`. -/
theorem affineGenericFibre_eq :
    letI := (affineScalars J g).toAlgebra
    let C₁ := B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism)
    let C₀ := 𝐁 ⧸ Ideal.map (algebraMap (AdicCompletion G.I A) 𝐁) (J.prism.J p)
    let Y : CommAlgCat.{u} C₀ := adamsPullback J.prism R p
    letI : Algebra C₀ C₁ := T.residue.toAlgebra
    let Z := TensorProduct C₀ C₁ Y
    affineGenericFibre J g T = Spec (CommRingCat.of
      (Localization.Away (p.val : AdicCompletion (Ideal.span {(p.val : Z)}) Z))) := by
  rfl

/-- Paper: Complete Equation (II.3.8.4.4), p. 211. The object
`((K_p(U) ⊗ᴸ_B B')^ ⊗ᴸ ℤ/p ^ r)[1/e]` of the derived category of `B'`. -/
@[expose] def etaleCoefficients [Smooth g] (r : ℕ) : DerivedCategory (ModuleCat.{u} B') :=
  (T.generic r).obj (KpSmall g N k p J)

/-- The order of the operations in `etaleCoefficients`. We extend scalars, complete at `(p,e)`,
reduce modulo `p ^ r` and invert `e`. -/
theorem etaleCoefficients_eq [Smooth g] (r : ℕ) :
    etaleCoefficients k J g T r =
      (invert T.e).obj ((FiniteFixed.derivedReduction (p.val ^ r)).obj
        ((completionFunctor (Ideal.span {(p.val : B'), T.e})
          (Submodule.fg_span (Set.Finite.insert (p.val : B') (Set.finite_singleton T.e)))).obj
            ((scalarExtension (algebraMap 𝐁 B')).obj (KpSmall g N k p J)))) := by
  rfl

/-- Paper: Complete Equation (II.3.8.4.4), p. 211. The Frobenius of `etaleCoefficients`, semilinear
for the Frobenius of `B'`. It is induced by `KpSmallFrobenius`. -/
@[expose] def etaleSemilinear [Smooth g] (r : ℕ) :
    etaleCoefficients k J g T r ⟶
      (ModuleCat.restrictScalars.{u} T.frobenius).mapDerivedCategory.obj
        (etaleCoefficients k J g T r) :=
  T.genericSemilinear r (KpSmallFrobenius g N k p J)

/-- The Frobenius of `etaleCoefficients` is the only semilinear map which restricts, on the
reduction modulo `p ^ r`, to the map induced by `KpSmallFrobenius` and the Frobenius of `B'`. -/
theorem etaleSemilinear_unique [Smooth g] (r : ℕ)
    (F : etaleCoefficients k J g T r ⟶
      (ModuleCat.restrictScalars.{u} T.frobenius).mapDerivedCategory.obj
        (etaleCoefficients k J g T r)) :
    F = etaleSemilinear k J g T r ↔
      (reduceToInvert T.e (p.val ^ r)).app (T.completedExtension.obj (KpSmall g N k p J)) ≫ F =
        reducedSemilinear T.frobenius (p.val ^ r)
            (T.completedSemilinear (KpSmallFrobenius g N k p J)) ≫
          (ModuleCat.restrictScalars.{u} T.frobenius).mapDerivedCategory.map
            ((reduceToInvert T.e (p.val ^ r)).app
              (T.completedExtension.obj (KpSmall g N k p J))) :=
  invertedSemilinear_unique T.frobenius_generator r _ F

/-- Paper: Complete Equation (II.3.8.4.4), p. 211. The Frobenius on the underlying complex of
abelian groups of `etaleCoefficients`, in the universe of étale cohomology. -/
@[expose] def etaleFrobenius [Smooth g] (r : ℕ) :
    (liftedGroups B').obj (etaleCoefficients k J g T r) ⟶
      (liftedGroups B').obj (etaleCoefficients k J g T r) :=
  liftedEnd T.frobenius (etaleSemilinear k J g T r)

/-- Paper: Complete Theorem II.3.8.4.1, Equation (II.3.8.4.4), p. 211. The affine formula for every
model of `KpB` in the universe of the scheme. Let `i` identify the universe lift of `K` with `KpB`
and let `a` be a semilinear map on `K` whose universe lift is `KpBFrobenius`. Then for every `r ≥ 1`
the derived étale sections of `ℤ/p ^ r` on `Spec(T[1/p])` are the fibre of `1 - φ` on
`((K ⊗ᴸ_B B')^ ⊗ᴸ ℤ/p ^ r)[1/e]`, where `φ` is induced by `a`. -/
theorem model_etale [Smooth g] {K : DerivedCategory (ModuleCat.{u} 𝐁)}
    (i : (raise 𝐁).obj K ≅ KpB g N k p J)
    (a : K ⟶ (ModuleCat.restrictScalars.{u} φB).mapDerivedCategory.obj K)
    (ha : (raise 𝐁).map a ≫ (restrictRaise φB).hom.app K ≫
        (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map i.hom =
      i.hom ≫ KpBFrobenius g N k p J) (r : ℕ+) :
    ∃ (s : EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val) ⟶
        (liftedGroups B').obj ((T.generic r.val).obj K))
      (t : (liftedGroups B').obj ((T.generic r.val).obj K) ⟶
        (EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val))⟦(1 : ℤ)⟧),
      Triangle.mk s (𝟙 _ - T.genericFrobenius r.val a) t ∈ distTriang _ := by
  let := (affineScalars J g).toAlgebra
  obtain ⟨S, hS⟩ := exists_generators J g
  obtain ⟨V, _, D, hD⟩ := exists_cechAlexander p J g S hS
  exact etale_isGenericFibre_of_iso T D hD a (kpModelIso k J g i (affineScalars_spec J g) D hD)
    (kpModelIso_frobenius k J g i a ha (affineScalars_spec J g) D hD) r

/-- Paper: Complete Theorem II.3.8.4.1, Equation (II.3.8.4.4), p. 211. Let `Spec R` be smooth over
`A/I`. For every `r ≥ 1` the derived étale sections of `ℤ/p ^ r` on `Spec(T[1/p])` are the fibre of
`1 - φ` on `((K_p(Spec R) ⊗ᴸ_B B')^ ⊗ᴸ ℤ/p ^ r)[1/e]`. -/
theorem kpSmall_etale [Smooth g] (r : ℕ+) :
    ∃ (s : EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val) ⟶
        (liftedGroups B').obj (etaleCoefficients k J g T r.val))
      (t : (liftedGroups B').obj (etaleCoefficients k J g T r.val) ⟶
        (EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val))⟦(1 : ℤ)⟧),
      Triangle.mk s (𝟙 _ - etaleFrobenius k J g T r.val) t ∈ distTriang _ :=
  model_etale k J g T (raiseKp g N k p J) (KpSmallFrobenius g N k p J)
    (raise_KpSmallFrobenius g N k p J) r

/-- Paper: Complete Theorem II.3.8.4.1, Equation (II.3.8.4.4), p. 211. The affine formula as an
equivalence with an arbitrary fibre `F` of `1 - φ`. -/
theorem kpSmall_etale_iso [Smooth g] (r : ℕ+) {F : DerivedCategory AddCommGrpCat.{u+1}}
    {s : F ⟶ (liftedGroups B').obj (etaleCoefficients k J g T r.val)}
    {t : (liftedGroups B').obj (etaleCoefficients k J g T r.val) ⟶ F⟦(1 : ℤ)⟧}
    (h : Triangle.mk s (𝟙 _ - etaleFrobenius k J g T r.val) t ∈ distTriang _) :
    Nonempty (EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val) ≅ F) := by
  obtain ⟨s', t', h'⟩ := kpSmall_etale k J g T r
  obtain ⟨e, -⟩ := fibre_unique h' h
  exact ⟨e⟩

/-- Paper: Complete Theorem II.3.8.4.1, Equation (II.3.8.4.4), p. 211. The affine formula stated for
`KpB` and `KpBFrobenius`. There are a complex `K` of `B`-modules in the universe of the scheme, an
identification `i` of its universe lift with `KpB` and a semilinear map `a` on `K` with universe
lift `KpBFrobenius`, such that the formula holds for `K` and `a`, for all perfect targets and all
`r ≥ 1`. By `model_etale` the formula then holds for every such triple. The proof takes `KpSmall`,
`raiseKp` and `KpSmallFrobenius`. -/
theorem kpB_etale (p : Nat.Primes) [Smooth g] :
    ∃ (K : DerivedCategory (ModuleCat.{u} (CompletedBase J.prism p)))
      (i : (raise (CompletedBase J.prism p)).obj K ≅ KpB g N k p J)
      (a : K ⟶ (ModuleCat.restrictScalars.{u}
        (completedFrobenius p J.normalization)).mapDerivedCategory.obj K),
      (raise (CompletedBase J.prism p)).map a ≫
          (restrictRaise (completedFrobenius p J.normalization)).hom.app K ≫
            (ModuleCat.restrictScalars.{u+1}
              (completedFrobenius p J.normalization)).mapDerivedCategory.map i.hom =
        i.hom ≫ KpBFrobenius g N k p J ∧
      ∀ (B' : CommAlgCat.{u} (CompletedBase J.prism p)) (T : PerfectTarget p J.normalization B')
        (r : ℕ+),
        ∃ (s : EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val) ⟶
            (liftedGroups B').obj ((T.generic r.val).obj K))
          (t : (liftedGroups B').obj ((T.generic r.val).obj K) ⟶
            (EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val))⟦(1 : ℤ)⟧),
          Triangle.mk s (𝟙 _ - T.genericFrobenius r.val a) t ∈ distTriang _ :=
  ⟨KpSmall g N k p J, raiseKp g N k p J, KpSmallFrobenius g N k p J,
    raise_KpSmallFrobenius g N k p J, fun _ T r => kpSmall_etale k J g T r⟩

end Spec

section Open

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {N : AllOrders.Normalized G}
  (k : AllOrders.Choice) {p : Nat.Primes} (J : JointCompletion N)
  {R : Type u} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X)
  {B' : CommAlgCat.{u} (CompletedBase J.prism p)} (T : PerfectTarget p J.normalization B')

/-- Paper: Complete Theorem II.3.8.4.1, Equation (II.3.8.4.4), p. 211. Let `X` be smooth over `A/I`
and let `j` be the inclusion of an affine open `U = Spec R`. For every map to a perfect prism and
every `r ≥ 1` the derived étale sections of `ℤ/p ^ r` on `Spec(T[1/p])` are the fibre of `1 - φ` on
`((K_p(U) ⊗ᴸ_B B')^ ⊗ᴸ ℤ/p ^ r)[1/e]`. -/
theorem kpSmall_etale_open [Smooth f] [IsOpenImmersion j] (r : ℕ+) :
    ∃ (s : EtaleCoefficients.value (affineGenericFibre J (j ≫ f) T) (p.val ^ r.val) ⟶
        (liftedGroups B').obj (etaleCoefficients k J (j ≫ f) T r.val))
      (t : (liftedGroups B').obj (etaleCoefficients k J (j ≫ f) T r.val) ⟶
        (EtaleCoefficients.value (affineGenericFibre J (j ≫ f) T) (p.val ^ r.val))⟦(1 : ℤ)⟧),
      Triangle.mk s (𝟙 _ - etaleFrobenius k J (j ≫ f) T r.val) t ∈ distTriang _ :=
  kpSmall_etale k J (j ≫ f) T r

end Open

end Masullo.ADIV.PrimeComparison.KpBMarked
