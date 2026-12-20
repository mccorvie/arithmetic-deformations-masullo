module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Multiplicative
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Core
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalComparison

/-!
# The chain as limits of the actual algebras

Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), and the last sentence of the
proof, p. 206. The comparison maps of the chain are multiplicative and natural in the smooth
`A₀`-scheme, where the three diagrams of chain algebras are *the homotopy limits of the actual
algebras*: the completed factorial algebras `D^a_(U,V)`, their étale descent, and the rings of the
test prisms. `ChainIsMultiplicative` alone leaves the three diagrams as free inputs, and
`ChainIsMultiplicativeO` alone leaves the identifications `iF, iE, iP` of their underlying complexes
free; `modeledChain` and `modeledChainOriginal` pin `iF` and `iP` at the whole space of every smooth
scheme to the legs of the homotopy-limit cones (`IsHolimCone`, `coneComponent`).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Modeled

open ADII.Higher

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The weak equivalences of commutative chain
algebras: the maps which are quasi-isomorphisms of the underlying complexes. -/
@[expose] def algWE (B : CommRingCat.{0}) : MorphismProperty (ChainAlgebra B) :=
  fun _ _ g => QuasiIso ((ChainAlgebra.evaluation B).map g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A chain algebra `T` computes the homotopy
limit of a diagram `D` of commutative `B`-algebras, with the discrete algebras `M` embedded in the
chain algebras. -/
@[expose] def computes {B : CommRingCat.{0}} {J : Type*} [Category* J] (M : DiscreteAlgebras B)
    (D : J ⥤ CommAlgCat.{0} B) (T : ChainAlgebra B) : Prop :=
  IAlgebra.IsHomotopyLimit (algWE B) (D ⋙ M.embed) T

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The universal property of a homotopy-limit
cone `c` from a chain algebra `T` to a diagram `S` of chain algebras: the cone in the localization at
the objectwise weak equivalences represents coherent cones from every test chain algebra. This is
the data hidden in the existential of `IAlgebra.IsHomotopyLimit`. -/
@[expose] def IsHolimCone {B : CommRingCat.{0}} {Jx : Type*} [Category* Jx]
    (S : Jx ⥤ ChainAlgebra B) (T : ChainAlgebra B)
    (c : (IAlgebra.derivedConst (algWE B) Jx).obj ((algWE B).Q.obj T) ⟶
      (IAlgebra.diagramEquivalences (algWE B) Jx).Q.obj S) : Prop :=
  ∀ T' : ChainAlgebra B, Function.Bijective
    (fun g : (algWE B).Q.obj T' ⟶ (algWE B).Q.obj T => (IAlgebra.derivedConst (algWE B) Jx).map g ≫ c)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). `computes` is the existence of a cone
satisfying `IsHolimCone`. -/
theorem computes_iff {B : CommRingCat.{0}} {J : Type*} [Category* J] (M : DiscreteAlgebras B)
    (D : J ⥤ CommAlgCat.{0} B) (T : ChainAlgebra B) :
    computes M D T ↔ ∃ c, IsHolimCone (D ⋙ M.embed) T c := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The leg at `j` of a homotopy-limit cone `c`
from `T` to a diagram `S` of chain algebras, read on underlying complexes in the derived category:
the component of the cone in the localization of the diagram category at the objectwise weak
equivalences, evaluated at `j` and sent to the derived category of modules. -/
@[expose] def coneComponent {B : CommRingCat.{0}} {Jx : Type*} [Category* Jx]
    {S : Jx ⥤ ChainAlgebra B} {T : ChainAlgebra B}
    (c : (IAlgebra.derivedConst (algWE B) Jx).obj ((algWE B).Q.obj T) ⟶
      (IAlgebra.diagramEquivalences (algWE B) Jx).Q.obj S) (j : Jx) :
    DerivedCategory.Q.obj ((ChainAlgebra.evaluation B).obj T) ⟶
      DerivedCategory.Q.obj ((ChainAlgebra.evaluation B).obj (S.obj j)) :=
  let hev : (IAlgebra.diagramEquivalences (algWE B) Jx).IsInvertedBy
      ((evaluation Jx (ChainAlgebra B)).obj j ⋙ (algWE B).Q) := by
    intro X Y f hf
    exact (algWE B).Q_inverts _ (hf j)
  let hU : (algWE B).IsInvertedBy (ChainAlgebra.evaluation B ⋙ DerivedCategory.Q) := by
    intro X Y g hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
  let ev := Localization.Construction.lift
    ((evaluation Jx (ChainAlgebra B)).obj j ⋙ (algWE B).Q) hev
  let U := Localization.Construction.lift (ChainAlgebra.evaluation B ⋙ DerivedCategory.Q) hU
  have h1 : (IAlgebra.derivedConst (algWE B) Jx).obj ((algWE B).Q.obj T) =
      (IAlgebra.diagramEquivalences (algWE B) Jx).Q.obj ((Functor.const Jx).obj T) :=
    Functor.congr_obj (Localization.Construction.fac _ _) T
  have h2 : ∀ S' : Jx ⥤ ChainAlgebra B,
      ev.obj ((IAlgebra.diagramEquivalences (algWE B) Jx).Q.obj S') = (algWE B).Q.obj (S'.obj j) :=
    fun S' => Functor.congr_obj (Localization.Construction.fac _ hev) S'
  have h3 : ∀ T' : ChainAlgebra B,
      U.obj ((algWE B).Q.obj T') = DerivedCategory.Q.obj ((ChainAlgebra.evaluation B).obj T') :=
    fun T' => Functor.congr_obj (Localization.Construction.fac _ hU) T'
  have e1 : U.obj (ev.obj ((IAlgebra.derivedConst (algWE B) Jx).obj ((algWE B).Q.obj T))) =
      DerivedCategory.Q.obj ((ChainAlgebra.evaluation B).obj T) := by
    rw [h1, h2]
    exact h3 T
  have e2 : U.obj (ev.obj ((IAlgebra.diagramEquivalences (algWE B) Jx).Q.obj S)) =
      DerivedCategory.Q.obj ((ChainAlgebra.evaluation B).obj (S.obj j)) := by
    rw [h2]
    exact h3 _
  eqToHom e1.symm ≫ U.map (ev.map c) ≫ eqToHom e2

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The underlying complex of the discrete chain
algebra of a commutative algebra `Dj` maps to the algebra placed in degree zero: it is concentrated
in degree zero, where `DiscreteAlgebras.value` identifies it with `Dj`. -/
@[expose] def discreteLeg {B : CommRingCat.{0}} (M : DiscreteAlgebras B) (Dj : CommAlgCat.{0} B) :
    DerivedCategory.Q.obj ((ChainAlgebra.evaluation B).obj (M.embed.obj Dj)) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{0} B) 0).obj ((modules B).obj Dj) :=
  DerivedCategory.Q.map (HomologicalComplex.mkHomToSingle (c := ComplexShape.up ℤ) (j := 0)
    ((M.value Dj (FintypeCat.of (Fin 1))).hom) (fun j hj => by
      have hj' : j ≠ 0 := by
        intro h; subst h; simp [ComplexShape.up] at hj
      exact ((M.zero_off Dj (FintypeCat.of (Fin 1)) j hj').eq_of_src _ _))) ≫
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} B) 0).inv.app _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The restriction map of a functor on the
small étale site from the whole space `X` to an étale `X`-scheme `Y`. -/
@[expose] def restrToWhole {X : Scheme.{0}} (Y : X.Etaleᵒᵖ) : wholeSpace X ⟶ Y :=
  Quiver.Hom.op (MorphismProperty.Over.homMk Y.unop.hom (Category.comp_id _) :
    Y.unop ⟶ (wholeSpace X).unop)

variable {A : Type} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "Bₚ" => CompletedBase G p

open scoped CategoryTheory.Prod

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. The chain
algebra `T` over `B` computes the homotopy limit of the diagram `D` of commutative `A`-algebras after
completion: there is a diagram `D'` of `B`-algebras, with a multiplicative unital map `u` from `D`
to its restriction to `A`, inducing the derived completion `LΛ_(p,I)` on every value, such that `T`
computes the homotopy limit of `D'`. -/
@[expose] def completedLimit {J : Type*} [Category* J]
    (M : DiscreteAlgebras (CommRingCat.of Bₚ))
    (D : J ⥤ CommAlgCat.{0} A) (T : ChainAlgebra (CommRingCat.of Bₚ)) : Prop :=
  let Q := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  ∃ (D' : J ⥤ CommAlgCat.{0} Bₚ) (u : D ⋙ modules A ⟶
      D' ⋙ modules Bₚ ⋙ ModuleCat.restrictScalars (toCompletedBase G p)),
    computes M D' T ∧ ∀ j,
      let φ : D.obj j → D'.obj j := fun x => u.app j x
      φ 1 = 1 ∧ (∀ x y, φ (x*y) = φ x * φ y) ∧
      ∃ e : (primeCompletion G p).obj (Q.obj ((modules A).obj (D.obj j))) ≅
        Q.obj ((D' ⋙ modules Bₚ ⋙ ModuleCat.restrictScalars (toCompletedBase G p)).obj j),
        (primeCompletionUnit G p).app _ ≫ e.hom = Q.map (u.app j)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The leg at the labelled chart `C` of the
cone on the factorial side over the completed base, in degree `0`: restrict from the whole space
to the open of `C`, project the derived limit to the chart complex of `C`, and take the
degree-zero edge map `Tot K(C) → D⁰_(U,V)`. Only the degree-zero legs are used; see
`completedLimitPinned`. -/
@[expose] def factorialLeg {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (C : EtaleChart f) :
    (factorialSections f N).obj (wholeSpace X) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
        ((modules A).obj ((EtaleChart.factorialDiagram f N).obj (SimplexCategory.mk 0)|>.obj C)) :=
  (factorialSections f N).map (restrToWhole _) ≫
    (derivedRanProjection _ (chartComplex f N)).app C ≫
    degreeZeroProjection (K := (chartComplex f N).asFunctor.obj C) (𝟙 _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The leg at a test prism `S` of the cone on
the prismatic side over the completed base: restrict the prismatic sections from the whole space to
the étale scheme of `S` and evaluate on `S`. -/
@[expose] def prismaticLeg {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (S : PrismTest f N p) :
    (prismaticSections f N p).obj (wholeSpace X) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{1} (CompletedBase G p)) 0).obj
        ((structureModules f N p).obj S) :=
  (prismaticSections f N p).map (restrToWhole _) ≫ prismaticProjection f N p S

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Lifting to the next universe after
restriction to `A` agrees, on a module `M` over `B`, with restriction after lifting: both are the
same set with the same action. -/
@[expose] def pinTransportBaseModule (M : ModuleCat.{0} (CompletedBase G p)) :
    (ModuleCat.uliftFunctor.{1, 0} A).obj
        ((ModuleCat.restrictScalars.{0} (toCompletedBase G p)).obj M) ≅
      (ModuleCat.restrictScalars.{1} (toCompletedBase G p)).obj
        ((ModuleCat.uliftFunctor.{1, 0} (CompletedBase G p)).obj M) :=
  LinearEquiv.toModuleIso
    (show (ModuleCat.uliftFunctor.{1, 0} A).obj
        ((ModuleCat.restrictScalars.{0} (toCompletedBase G p)).obj M) ≃ₗ[A]
      (ModuleCat.restrictScalars.{1} (toCompletedBase G p)).obj
        ((ModuleCat.uliftFunctor.{1, 0} (CompletedBase G p)).obj M) from
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The canonical comparison, for a module `M`
over `B` placed in degree zero, of the routes `raise ∘ restrictBaseZero` and `restrictBase ∘ raise`
to `D(A)` in the higher universe used by `iP`. -/
@[expose] def pinTransportBase (M : ModuleCat.{0} (CompletedBase G p)) :
    (restrictBaseZero G p ⋙ raise A).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶
      (restrictBase G p).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{1} (CompletedBase G p)) 0).obj
          ((ModuleCat.uliftFunctor.{1, 0} (CompletedBase G p)).obj M)) :=
  (raise A).map (((ModuleCat.restrictScalars.{0} (toCompletedBase G p)).mapDerivedCategorySingleFunctor
      0).hom.app M) ≫
    ((ModuleCat.uliftFunctor.{1, 0} A).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
    (DerivedCategory.singleFunctor (ModuleCat.{1} A) 0).map (pinTransportBaseModule p M).hom ≫
    ((ModuleCat.restrictScalars.{1} (toCompletedBase G p)).mapDerivedCategorySingleFunctor
      0).inv.app _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. The pinned form of
`completedLimit` over the completed base, for a chain algebra `T` together with an identification `ι`
of its underlying complex (restricted to `A`) with the derived completion of an object `Z` of `D(A)`
and legs `π k : Z → D_(j₀ k)` of `Z` to the values of `D`: `T` computes the homotopy limit of the
completed diagram `D'` through a cone `c`, `D` maps multiplicatively and unitally to `D'` inducing the
derived completion on every value, and `ι` is compatible with the legs, that is, the leg of the cone
at `j₀ k`, read through `discreteLeg` and the completion identification, is the completion of `π k`
after `ι`.
Deviation: pins `ι` only through the legs indexed by `κ`, a necessary condition; the comparison of
`Tot` of the chart algebras with the homotopy limit over `Δ` is not formalized, and legs alone carry
no coherence data. -/
@[expose] def completedLimitPinned {J : Type*} [Category* J]
    (M : DiscreteAlgebras (CommRingCat.of Bₚ))
    (D : J ⥤ CommAlgCat.{0} A) (T : ChainAlgebra (CommRingCat.of Bₚ))
    (Z : DerivedCategory (ModuleCat.{0} A))
    (ι : (restrictBaseZero G p).obj
      (DerivedCategory.Q.obj ((ChainAlgebra.evaluation (CommRingCat.of Bₚ)).obj T)) ≅
        (primeCompletion G p).obj Z)
    {κ : Type*} (j₀ : κ → J)
    (π : ∀ k, Z ⟶ (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
      ((modules A).obj (D.obj (j₀ k)))) : Prop :=
  let Q := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  ∃ (D' : J ⥤ CommAlgCat.{0} Bₚ) (u : D ⋙ modules A ⟶
      D' ⋙ modules Bₚ ⋙ ModuleCat.restrictScalars (toCompletedBase G p))
    (c : (IAlgebra.derivedConst (algWE (CommRingCat.of Bₚ)) J).obj
        ((algWE (CommRingCat.of Bₚ)).Q.obj T) ⟶
      (IAlgebra.diagramEquivalences (algWE (CommRingCat.of Bₚ)) J).Q.obj (D' ⋙ M.embed)),
    IsHolimCone (D' ⋙ M.embed) T c ∧
    (∀ j,
      let φ : D.obj j → D'.obj j := fun x => u.app j x
      φ 1 = 1 ∧ (∀ x y, φ (x*y) = φ x * φ y)) ∧
    ∃ e : ∀ j, (primeCompletion G p).obj (Q.obj ((modules A).obj (D.obj j))) ≅
        Q.obj ((D' ⋙ modules Bₚ ⋙ ModuleCat.restrictScalars (toCompletedBase G p)).obj j),
      (∀ j, (primeCompletionUnit G p).app _ ≫ (e j).hom = Q.map (u.app j)) ∧
      ∀ k, ι.hom ≫ (primeCompletion G p).map (π k) ≫ (e (j₀ k)).hom =
        (restrictBaseZero G p).map (coneComponent c (j₀ k) ≫ discreteLeg M (D'.obj (j₀ k))) ≫
          ((ModuleCat.restrictScalars.{0} (toCompletedBase G p)).mapDerivedCategorySingleFunctor
            0).hom.app ((modules Bₚ).obj (D'.obj (j₀ k)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. The pinned form of
the statement that `T` computes the homotopy limit of the rings of the test prisms over the completed
base: through a cone `c` for which the identification `ι` of the underlying complex of `T` (restricted
to `A`, lifted) with the prismatic sections over the whole space is compatible with the legs of `c` at
every test prism `S` and the evaluations `prismaticLeg` of the prismatic sections. -/
@[expose] def prismaticPinned
    (M : DiscreteAlgebras (CommRingCat.of Bₚ))
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (T : ChainAlgebra (CommRingCat.of Bₚ))
    (ι : (restrictBaseZero G p ⋙ raise A).obj
      (DerivedCategory.Q.obj ((ChainAlgebra.evaluation (CommRingCat.of Bₚ)).obj T)) ≅
        (restrictBase G p).obj ((prismaticSections f N p).obj (wholeSpace X))) : Prop :=
  ∃ c : (IAlgebra.derivedConst (algWE (CommRingCat.of Bₚ)) (PrismTest f N p)).obj
        ((algWE (CommRingCat.of Bₚ)).Q.obj T) ⟶
      (IAlgebra.diagramEquivalences (algWE (CommRingCat.of Bₚ)) (PrismTest f N p)).Q.obj
        (PrismTest.rings f N p ⋙ M.embed),
    IsHolimCone (PrismTest.rings f N p ⋙ M.embed) T c ∧
    ∀ S, ι.hom ≫ (restrictBase G p).map (prismaticLeg N p f S) =
      (raise A).map ((restrictBaseZero G p).map (coneComponent c S ≫ discreteLeg M S.ring)) ≫
        pinTransportBase p ((modules Bₚ).obj S.ring)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. Non-vacuity and
consistency: the pinned form of the completed limit implies the unpinned `completedLimit`. -/
theorem completedLimit_of_pinned {J : Type*} [Category* J]
    (M : DiscreteAlgebras (CommRingCat.of Bₚ))
    (D : J ⥤ CommAlgCat.{0} A) (T : ChainAlgebra (CommRingCat.of Bₚ))
    (Z : DerivedCategory (ModuleCat.{0} A))
    (ι : (restrictBaseZero G p).obj
      (DerivedCategory.Q.obj ((ChainAlgebra.evaluation (CommRingCat.of Bₚ)).obj T)) ≅
        (primeCompletion G p).obj Z)
    {κ : Type*} (j₀ : κ → J)
    (π : ∀ k, Z ⟶ (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
      ((modules A).obj (D.obj (j₀ k))))
    (h : completedLimitPinned p M D T Z ι j₀ π) : completedLimit p M D T := by
  obtain ⟨D', u, c, hc, hmul, e, hu, -⟩ := h
  exact ⟨D', u, (computes_iff M D' T).mpr ⟨c, hc⟩,
    fun j => ⟨(hmul j).1, (hmul j).2, e j, hu j⟩⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), and the last sentence of the
proof, p. 206. The multiplicative statement for the three actual algebras. There are discrete
algebras `M`, diagrams `F, E, P` of chain algebras with identifications `iF, iE, iP`, for which the
chain is multiplicative for the ideals `(p,I)` and `(p,J_p)`, and such that for every smooth
`A₀`-scheme `X`: `F` evaluated at `X` computes the completed limit of the factorial algebras
`D^a_(U,V)` over all labelled charts, `E` that of their left Kan extension to affine charts, and `P`
the homotopy limit of the rings of the relative prismatic site.
Deviation: the factorial and étale diagrams are the prime-power ones over the completed base, as in
`EtaleChart.factorialDiagram`; the original-base form is `modeledChainOriginal`. The lifts and
the identifications `iF, iE, iP` are existentially quantified, as in `ChainIsMultiplicative`, but `iF`
and `iP` are pinned at the whole space of every smooth `A₀`-scheme `X` to the legs of the
homotopy-limit cones (`completedLimitPinned` with `factorialLeg`, `prismaticPinned` with
`prismaticLeg`), exactly as in `modeledChainOriginal`, where the remaining limitations are listed:
`iE` is not pinned, and `iF` is pinned through the degree-zero legs only. -/
theorem modeledChain :
    ∃ (M : DiscreteAlgebras (CommRingCat.of Bₚ)), ∃ F E P iF iE iP,
      ChainIsMultiplicativePrime N p F E P iF iE iP ∧
      (∃ jF jE, ChainIsMultiplicativeCartier N p F E P jF jE iP) ∧
      ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        let x := (etaleInclusion f).obj (wholeSpace X)
        let D := EtaleChart.factorialDiagram f N
        let π := EtaleChart.forgetGenerators f
        completedLimitPinned p M (Functor.uncurry.obj D) (F.obj x)
          ((factorialSections f N).obj (wholeSpace X)) ((iF f).app (wholeSpace X))
          (κ := EtaleChart f) (fun C => (SimplexCategory.mk 0, C)) (fun C => factorialLeg N f C) ∧
        completedLimit p M (Functor.uncurry.obj (D ⋙ π.lan)) (E.obj x) ∧
        prismaticPinned N p M f (P.obj x) ((iP f).app (wholeSpace X)) := by
  sorry

end Modeled

section ModeledOriginal

open ADII.Higher

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (c : AllOrders.Choice) (p : Nat.Primes)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure map `A → B` of the base `B` of
the jointly completed input, through `Â`. -/
@[expose] def toCompletedBaseO : A →+* CompletedBase J.prism p :=
  (algebraMap (AdicCompletion G.I A) (CompletedBase J.prism p)).comp
    (algebraMap A (AdicCompletion G.I A))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restriction of scalars along `A → B` on
derived categories of modules in the universe of the chain algebras. -/
@[expose] def restrictBaseZeroO :
    DerivedCategory (ModuleCat.{0} (CompletedBase J.prism p)) ⥤ DerivedCategory (ModuleCat.{0} A) :=
  (ModuleCat.restrictScalars.{0} (toCompletedBaseO J p)).mapDerivedCategory

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. The original-base
form of `completedLimit`: the chain algebra `T` over `B` computes the homotopy limit of the diagram
`D` of commutative algebras over the original base `A` after derived `(p,I)`-completion over `A`. -/
@[expose] def completedLimitO {Jx : Type*} [Category* Jx]
    (M : DiscreteAlgebras (CommRingCat.of (CompletedBase J.prism p)))
    (D : Jx ⥤ CommAlgCat.{0} A) (T : ChainAlgebra (CommRingCat.of (CompletedBase J.prism p))) :
    Prop :=
  let Q := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  ∃ (D' : Jx ⥤ CommAlgCat.{0} (CompletedBase J.prism p))
    (u : D ⋙ modules A ⟶ D' ⋙ modules (CompletedBase J.prism p) ⋙
      ModuleCat.restrictScalars (toCompletedBaseO J p)),
    computes M D' T ∧ ∀ j,
      let φ : D.obj j → D'.obj j := fun x => u.app j x
      φ 1 = 1 ∧ (∀ x y, φ (x*y) = φ x * φ y) ∧
      ∃ e : (primeCompletionO G p).obj (Q.obj ((modules A).obj (D.obj j))) ≅
        Q.obj ((D' ⋙ modules (CompletedBase J.prism p) ⋙
          ModuleCat.restrictScalars (toCompletedBaseO J p)).obj j),
        (primeCompletionUnitO G p).app _ ≫ e.hom = Q.map (u.app j)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), second equivalence, with
`(p,J_p)`. The second comparison over the original base with the ideal `(p,J_p)` in place of
`(p,I)`, for the prime-power fractions. -/
theorem prismaticComparisonCartierO_exists {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    letI : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr (by assumption)
    Nonempty ((factorialSectionsO f N .primePower ⋙ cartierCompletionO G p) ⋙ raise A ≅
      prismaticSections (J.structureMap f) J.normalization p ⋙
        restrictBase J.prism p ⋙ restrictAdicRaised G) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The comparison `e : LΛ_(p,I) C_A^fac ≃
RΓ_Δ(X_p^(1)/B)` over the original base, chosen. -/
@[expose] def prismaticComparisonO {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] :
    letI : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr (by assumption)
    (factorialSectionsO f N .primePower ⋙ primeCompletionO G p) ⋙ raise A ≅
      prismaticSections (J.structureMap f) J.normalization p ⋙
        restrictBase J.prism p ⋙ restrictAdicRaised G :=
  Classical.choice (prismaticComparisonO_exists J f p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The comparison with `(p,J_p)` in place of
`(p,I)` over the original base, chosen. -/
@[expose] def prismaticComparisonCartierO {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    letI : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr (by assumption)
    (factorialSectionsO f N .primePower ⋙ cartierCompletionO G p) ⋙ raise A ≅
      prismaticSections (J.structureMap f) J.normalization p ⋙
        restrictBase J.prism p ⋙ restrictAdicRaised G :=
  Classical.choice (prismaticComparisonCartierO_exists J p f)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The leg at the labelled chart `C` of the
completed-limit cone on the factorial side, in degree `0`: restrict the factorial sections from the
whole space `X` to the open of `C`, project the derived limit to the chart complex of `C`
(`derivedRanProjection`), and take the degree-zero edge map `Tot K(C) → K(C)⁰ = D⁰_(U,V)` of the
nonnegative chart complex (`degreeZeroProjection`).
Deviation: only the degree-zero legs are used. The legs in simplicial degree `n` are the composites
of this one with the cofaces, and the comparison of `Tot` with the homotopy limit over `Δ` is not
formalized (see `modeledChainOriginal`). -/
@[expose] def factorialLegO {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N' : AllOrders.Normalized G) (C : OEtaleChart G f) :
    (factorialSectionsO f N' .primePower).obj (wholeSpace X) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
        ((modules A).obj (OEtaleChart.D N' .primePower C 0)) :=
  (factorialSectionsO f N' .primePower).map (restrToWhole _) ≫
    (derivedRanProjection _ (chartComplexO f N' .primePower)).app C ≫
    degreeZeroProjection (K := (chartComplexO f N' .primePower).asFunctor.obj C) (𝟙 _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The leg at a test prism `S` of the cone on
the prismatic side: restrict the prismatic sections from the whole space to the étale scheme of `S`
and evaluate on `S` (`prismaticProjection`). -/
@[expose] def prismaticLegO {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (S : PrismTest (J.structureMap f) J.normalization p) :
    (prismaticSections (J.structureMap f) J.normalization p).obj (wholeSpace X) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{1} (CompletedBase J.prism p)) 0).obj
        ((structureModules (J.structureMap f) J.normalization p).obj S) :=
  (prismaticSections (J.structureMap f) J.normalization p).map (restrToWhole _) ≫
    prismaticProjection (J.structureMap f) J.normalization p S

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Lifting to the next universe after
restriction to `A` agrees, on a module `N` over `B`, with restriction in two steps `A → Â → B`
after lifting: both are the same set with the same action. -/
@[expose] def pinTransportModule (N : ModuleCat.{0} (CompletedBase J.prism p)) :
    (ModuleCat.uliftFunctor.{1, 0} A).obj
        ((ModuleCat.restrictScalars.{0} (toCompletedBaseO J p)).obj N) ≅
      (ModuleCat.restrictScalars.{1} (algebraMap A (AdicCompletion G.I A))).obj
        ((ModuleCat.restrictScalars.{1} (toCompletedBase J.prism p)).obj
          ((ModuleCat.uliftFunctor.{1, 0} (CompletedBase J.prism p)).obj N)) :=
  LinearEquiv.toModuleIso
    (show (ModuleCat.uliftFunctor.{1, 0} A).obj
        ((ModuleCat.restrictScalars.{0} (toCompletedBaseO J p)).obj N) ≃ₗ[A]
      (ModuleCat.restrictScalars.{1} (algebraMap A (AdicCompletion G.I A))).obj
        ((ModuleCat.restrictScalars.{1} (toCompletedBase J.prism p)).obj
          ((ModuleCat.uliftFunctor.{1, 0} (CompletedBase J.prism p)).obj N)) from
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The canonical comparison, for a module `N`
over `B` placed in degree zero, of the two routes to `D(A)` in the higher universe used by `iP`:
`raise ∘ restrictBaseZeroO` (restrict the chain-algebra side, then lift) and
`restrictBase ∘ restrictAdicRaised` (lift, then restrict the prismatic side in two steps). -/
@[expose] def pinTransport (N : ModuleCat.{0} (CompletedBase J.prism p)) :
    (restrictBaseZeroO J p ⋙ raise A).obj ((DerivedCategory.singleFunctor _ 0).obj N) ⟶
      (restrictBase J.prism p ⋙ restrictAdicRaised G).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{1} (CompletedBase J.prism p)) 0).obj
          ((ModuleCat.uliftFunctor.{1, 0} (CompletedBase J.prism p)).obj N)) :=
  (raise A).map (((ModuleCat.restrictScalars.{0} (toCompletedBaseO J p)).mapDerivedCategorySingleFunctor
      0).hom.app N) ≫
    ((ModuleCat.uliftFunctor.{1, 0} A).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
    (DerivedCategory.singleFunctor (ModuleCat.{1} A) 0).map (pinTransportModule J p N).hom ≫
    ((ModuleCat.restrictScalars.{1} (algebraMap A (AdicCompletion G.I A))).mapDerivedCategorySingleFunctor
      0).inv.app _ ≫
    (restrictAdicRaised G).map
      (((ModuleCat.restrictScalars.{1} (toCompletedBase J.prism p)).mapDerivedCategorySingleFunctor
        0).inv.app _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. The pinned form of
`completedLimitO`, for a chain algebra `T` together with an identification `ι` of its underlying
complex (restricted to `A`) with the derived completion of an object `Z` of `D(A)`, and a family of
legs `π k : Z → D_(j₀ k)` of `Z` to the values of `D`.
The chain algebra `T` computes the homotopy limit of the completed diagram `D'` through a cone `c`
(`IsHolimCone`), the algebras `D'` receive the multiplicative unital map `u` from `D` inducing the
derived completion on every value (`e`), and, this is the new clause, `ι` is compatible with the
legs: the leg of the cone `c` at `j₀ k`, read through `discreteLeg` and `e`, equals the completion
of the leg `π k` after `ι`. Thus `ι` is an identification of `T` with `Z` *as limits of the same
diagram*, not an arbitrary isomorphism of complexes.
Deviation: this pins `ι` only through the legs indexed by `κ`, a necessary condition. A homotopy
limit cone is not determined by its legs (they carry no coherence data), and the comparison of the
chart complexes `Tot D^•` with the homotopy limit over `Δ` is not formalized. -/
@[expose] def completedLimitPinnedO {Jx : Type*} [Category* Jx]
    (M : DiscreteAlgebras (CommRingCat.of (CompletedBase J.prism p)))
    (D : Jx ⥤ CommAlgCat.{0} A) (T : ChainAlgebra (CommRingCat.of (CompletedBase J.prism p)))
    (Z : DerivedCategory (ModuleCat.{0} A))
    (ι : (restrictBaseZeroO J p).obj
      (DerivedCategory.Q.obj ((ChainAlgebra.evaluation (CommRingCat.of (CompletedBase J.prism p))).obj
        T)) ≅ (primeCompletionO G p).obj Z)
    {κ : Type*} (j₀ : κ → Jx)
    (π : ∀ k, Z ⟶ (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
      ((modules A).obj (D.obj (j₀ k)))) : Prop :=
  let Q := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  ∃ (D' : Jx ⥤ CommAlgCat.{0} (CompletedBase J.prism p))
    (u : D ⋙ modules A ⟶ D' ⋙ modules (CompletedBase J.prism p) ⋙
      ModuleCat.restrictScalars (toCompletedBaseO J p))
    (c : (IAlgebra.derivedConst (algWE (CommRingCat.of (CompletedBase J.prism p))) Jx).obj
        ((algWE (CommRingCat.of (CompletedBase J.prism p))).Q.obj T) ⟶
      (IAlgebra.diagramEquivalences (algWE (CommRingCat.of (CompletedBase J.prism p))) Jx).Q.obj
        (D' ⋙ M.embed)),
    IsHolimCone (D' ⋙ M.embed) T c ∧
    (∀ j,
      let φ : D.obj j → D'.obj j := fun x => u.app j x
      φ 1 = 1 ∧ (∀ x y, φ (x*y) = φ x * φ y)) ∧
    ∃ e : ∀ j, (primeCompletionO G p).obj (Q.obj ((modules A).obj (D.obj j))) ≅
        Q.obj ((D' ⋙ modules (CompletedBase J.prism p) ⋙
          ModuleCat.restrictScalars (toCompletedBaseO J p)).obj j),
      (∀ j, (primeCompletionUnitO G p).app _ ≫ (e j).hom = Q.map (u.app j)) ∧
      ∀ k, ι.hom ≫ (primeCompletionO G p).map (π k) ≫ (e (j₀ k)).hom =
        (restrictBaseZeroO J p).map (coneComponent c (j₀ k) ≫ discreteLeg M (D'.obj (j₀ k))) ≫
          ((ModuleCat.restrictScalars.{0} (toCompletedBaseO J p)).mapDerivedCategorySingleFunctor
            0).hom.app ((modules (CompletedBase J.prism p)).obj (D'.obj (j₀ k)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. The pinned form
of the statement that `T` computes the homotopy limit of the rings of the test prisms: through a cone
`c` for which the identification `ι` of the underlying complex of `T` (restricted to `A`, lifted) with
the prismatic sections over the whole space is compatible with the legs of `c` at every test prism `S`
and the evaluations `prismaticLegO` of the prismatic sections, transported by `pinTransport`. -/
@[expose] def prismaticPinnedO
    (M : DiscreteAlgebras (CommRingCat.of (CompletedBase J.prism p)))
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (T : ChainAlgebra (CommRingCat.of (CompletedBase J.prism p)))
    (ι : (restrictBaseZeroO J p ⋙ raise A).obj
      (DerivedCategory.Q.obj ((ChainAlgebra.evaluation (CommRingCat.of (CompletedBase J.prism p))).obj
        T)) ≅ (restrictBase J.prism p ⋙ restrictAdicRaised G).obj
          ((prismaticSections (J.structureMap f) J.normalization p).obj (wholeSpace X))) : Prop :=
  ∃ c : (IAlgebra.derivedConst (algWE (CommRingCat.of (CompletedBase J.prism p)))
      (PrismTest (J.structureMap f) J.normalization p)).obj
        ((algWE (CommRingCat.of (CompletedBase J.prism p))).Q.obj T) ⟶
      (IAlgebra.diagramEquivalences (algWE (CommRingCat.of (CompletedBase J.prism p)))
        (PrismTest (J.structureMap f) J.normalization p)).Q.obj
        (PrismTest.rings (J.structureMap f) J.normalization p ⋙ M.embed),
    IsHolimCone (PrismTest.rings (J.structureMap f) J.normalization p ⋙ M.embed) T c ∧
    ∀ S, ι.hom ≫ (restrictBase J.prism p ⋙ restrictAdicRaised G).map (prismaticLegO J p f S) =
      (raise A).map ((restrictBaseZeroO J p).map (coneComponent c S ≫ discreteLeg M S.ring)) ≫
        pinTransport J p ((modules (CompletedBase J.prism p)).obj S.ring)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Multiplicative naturality of
the chain over the original base, for a completion functor `L` over `A`, with the comparison maps
`θ` (first arrow) and `e` given on the local diagrams. The diagrams `F, E, P` of chain algebras over
`B` on smooth `A₀`-schemes have underlying complexes identified with the three completed sections of
the original chain on every étale `X`-scheme. The condition says that there are lifts `a, b` of the
two arrows to maps of derived algebras, natural in the smooth `A₀`-scheme, whose restrictions along
`etaleInclusion` are the given maps.
Deviation: as a predicate, `iF, iE, iP` are bare parameters, and by itself the condition is
satisfied after replacing `iE` and `iP` by transports of `iF` along `a` and `a ≫ b`, whatever `θ`
and `e` are. The identifications are tied to the homotopy-limit cones of the actual algebras only in
`modeledChainOriginal`, which pins `iF` and `iP` to the cone legs (`completedLimitPinnedO`,
`prismaticPinnedO`) before this predicate is applied to them. -/
@[expose] def ChainIsMultiplicativeO
    (L : DerivedCategory (ModuleCat.{0} A) ⥤ DerivedCategory (ModuleCat.{0} A))
    (θ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      factorialSectionsO f N .primePower ⋙ L ⟶ etaleSectionsO f N .primePower ⋙ L)
    (e : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      (factorialSectionsO f N .primePower ⋙ L) ⋙ raise A ≅
        prismaticSections (J.structureMap f) J.normalization p ⋙
          restrictBase J.prism p ⋙ restrictAdicRaised G)
    (F E P : (ObjectProperty.FullSubcategory
      (fun g : Over (Spec (CommRingCat.of (A ⧸ G.I))) => Smooth g.hom))ᵒᵖ ⥤
        ChainAlgebra (CommRingCat.of (CompletedBase J.prism p)))
    (iF : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      etaleInclusion f ⋙ F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
        restrictBaseZeroO J p ≅ factorialSectionsO f N .primePower ⋙ L)
    (iE : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      etaleInclusion f ⋙ E ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
        restrictBaseZeroO J p ≅ etaleSectionsO f N .primePower ⋙ L)
    (iP : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      (etaleInclusion f ⋙ P ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
        restrictBaseZeroO J p) ⋙ raise A ≅ prismaticSections (J.structureMap f) J.normalization p ⋙
          restrictBase J.prism p ⋙ restrictAdicRaised G) : Prop :=
  ∃ (a : F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⟶
      E ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q)
    (b : E ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⟶
      P ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q),
    smoothChain F E P a b ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      ((iF f).hom ≫ θ f =
        Functor.whiskerRight (Functor.whiskerLeft (etaleInclusion f) a) (restrictBaseZeroO J p) ≫
          (iE f).hom) ∧
      (Functor.whiskerRight (iF f).hom (raise A) ≫ (e f).hom =
        Functor.whiskerRight (Functor.whiskerLeft (etaleInclusion f) (a ≫ b))
          (restrictBaseZeroO J p ⋙ raise A) ≫ (iP f).hom)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Multiplicative naturality of
the chain over the original base for the ideal `(p,I)`: `ChainIsMultiplicativeO` for the completion
`LΛ_(p,I)` over `A`, the completed map `factorialToEtaleO` and the chosen `prismaticComparisonO`. -/
@[expose] def ChainIsMultiplicativePrimeO :=
  ChainIsMultiplicativeO J p (primeCompletionO G p)
    (fun f => Functor.whiskerRight (factorialToEtaleO f N .primePower) (primeCompletionO G p))
    (fun f => prismaticComparisonO J p f)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Multiplicative naturality of
the chain over the original base with `(p,J_p)` in place of `(p,I)`. -/
@[expose] def ChainIsMultiplicativeCartierO :=
  ChainIsMultiplicativeO J p (cartierCompletionO G p)
    (fun f => Functor.whiskerRight (factorialToEtaleO f N .primePower) (cartierCompletionO G p))
    (fun f => prismaticComparisonCartierO J p f)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence of the proof, p. 206. Non-vacuity and
consistency: the pinned form of the completed limit implies the unpinned `completedLimitO`, so the
legs and the identification `ι` are an additional constraint on top of it, not a replacement. -/
theorem completedLimitO_of_pinned {Jx : Type*} [Category* Jx]
    (M : DiscreteAlgebras (CommRingCat.of (CompletedBase J.prism p)))
    (D : Jx ⥤ CommAlgCat.{0} A) (T : ChainAlgebra (CommRingCat.of (CompletedBase J.prism p)))
    (Z : DerivedCategory (ModuleCat.{0} A))
    (ι : (restrictBaseZeroO J p).obj
      (DerivedCategory.Q.obj ((ChainAlgebra.evaluation (CommRingCat.of (CompletedBase J.prism p))).obj
        T)) ≅ (primeCompletionO G p).obj Z)
    {κ : Type*} (j₀ : κ → Jx)
    (π : ∀ k, Z ⟶ (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
      ((modules A).obj (D.obj (j₀ k))))
    (h : completedLimitPinnedO J p M D T Z ι j₀ π) : completedLimitO J p M D T := by
  obtain ⟨D', u, c, hc, hmul, e, hu, -⟩ := h
  exact ⟨D', u, (computes_iff M D' T).mpr ⟨c, hc⟩,
    fun j => ⟨(hmul j).1, (hmul j).2, e j, hu j⟩⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), and the last sentence of the
proof, p. 206. The multiplicative statement for the three actual algebras over the original base,
which need not be complete: the diagram of the factorial algebras `D^a_(U,V)` is built from
`AllOrders.Normalized G` with the prime-power fractions before any completion, and completed
jointly with `B` by `completedLimitO`. The prismatic algebras are those of the jointly completed
prism, whose base `B` and p-derivation are identified with those of `A` in `jointCompletion_base`.
The identifications `iF, iE, iP` are no longer free isomorphisms of underlying complexes: at the whole
space of every smooth `A₀`-scheme `X`, `iF` is compatible with the legs of the homotopy-limit cone of
`F(X)` and the derived-limit projections of `factorialSectionsO` to the degree-zero terms
`D⁰_(U,V)` of every labelled chart (`completedLimitPinnedO`, `factorialLegO`), and `iP` is
compatible with the legs of the cone of `P(X)` and the evaluations of the prismatic sections on
every test prism (`prismaticPinnedO`, `prismaticLegO`). Hence the condition `ChainIsMultiplicativeO`
at `X` says that the comparison `e` of the printed theorem, and the composite `a ≫ b`, respect the
algebra structures of `F(X)` and `P(X)`, which are those of the limits of the actual algebras.
Deviation: (1) `iE` is not pinned. The étale diagram `E` is the sheaf cohomology `RΓ(Y_ét, 𝒞)`,
whose legs to the Kan-extended diagram require the descent identification of `RΓ` with the sections
on affine charts, which is not formalized; `E(X)` only computes the homotopy limit
(`completedLimitO`). The composite statement for `e` is nevertheless pinned through `iF` and `iP`.
TODO(paper-gap): pin `iE` once the étale descent legs exist. (2) `iF` is pinned through the legs in
simplicial degree zero, a necessary condition: the comparison of `Tot` of the cosimplicial chart
algebras with the homotopy limit over `Δ` (and the legs in higher degree, which are the composites
with the cofaces) is not formalized, and legs alone carry no coherence data. (3) The pins are at the
whole space of each `X`; since every étale `X`-scheme is itself a smooth `A₀`-scheme, this covers all
étale `X`-schemes except for the compatibility of `iF f` at `Y` with `iF (Y → X → A₀)` at the whole
space of `Y`. Non-vacuity: `completedLimitO_of_pinned` shows the pinned predicate refines
`completedLimitO`. -/
theorem modeledChainOriginal :
    ∃ (M : DiscreteAlgebras (CommRingCat.of (CompletedBase J.prism p))), ∃ F E P iF iE iP,
      ChainIsMultiplicativePrimeO J p F E P iF iE iP ∧
      (∃ jF jE, ChainIsMultiplicativeCartierO J p F E P jF jE iP) ∧
      ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        let x := (etaleInclusion f).obj (wholeSpace X)
        let D := OEtaleChart.factorialDiagram f N .primePower
        let π := OEtaleChart.forgetGenerators G f
        completedLimitPinnedO J p M (Functor.uncurry.obj D) (F.obj x)
          ((factorialSectionsO f N .primePower).obj (wholeSpace X)) ((iF f).app (wholeSpace X))
          (κ := OEtaleChart G f) (fun C => (SimplexCategory.mk 0, C))
          (fun C => factorialLegO f N C) ∧
        completedLimitO J p M (Functor.uncurry.obj (D ⋙ π.lan)) (E.obj x) ∧
        prismaticPinnedO J p M f (P.obj x) ((iP f).app (wholeSpace X)) := by
  sorry

end ModeledOriginal

end Masullo.ADIV.CompletedSupplements
