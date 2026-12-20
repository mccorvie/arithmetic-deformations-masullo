module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.MainTheorem
public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras

/-!
# Multiplicative naturality of the chain

Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Lifts of natural transformations
of diagrams of chain algebras to maps of derived algebras, natural in the smooth A₀-scheme, and the
condition that the lifts restrict to the local comparison maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Multiplicative

open ADII.Higher

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). A natural transformation of
the underlying complexes of two diagrams of commutative chain algebras lifts to a morphism of
diagrams in the localization at the objectwise quasi-isomorphisms of the algebras, that is, it is a
map of derived algebras. -/
@[expose] def lifts {J : Type*} [Category* J] {R : CommRingCat.{0}} {F H : J ⥤ ChainAlgebra R}
    (α : F ⋙ ChainAlgebra.evaluation R ⋙ DerivedCategory.Q ⟶
         H ⋙ ChainAlgebra.evaluation R ⋙ DerivedCategory.Q) : Prop :=
  let U := (Functor.whiskeringRight J _ _).obj (ChainAlgebra.evaluation R ⋙ DerivedCategory.Q)
  let W := IAlgebra.diagramEquivalences
    (fun _ _ g => QuasiIso ((ChainAlgebra.evaluation R).map g)) J
  have hw : W.IsInvertedBy U := fun _ _ g hg =>
    (NatTrans.isIso_iff_isIso_app _).mpr fun j =>
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hg j)
  let L := Localization.Construction.lift U hw
  have h : W.Q ⋙ L = U := Localization.Construction.fac U hw
  ∃ i : W.Q.obj F ≅ W.Q.obj H, L.map i.hom ≫ eqToHom (Functor.congr_obj h H) =
    eqToHom (Functor.congr_obj h F) ≫ α

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Both comparison maps of the
chain, from the factorial diagram F to the étale diagram E and from E to the prismatic diagram P,
are multiplicative: they lift to maps of derived commutative algebras, natural in the smooth
A₀-scheme and not only in étale schemes over a fixed one. -/
@[expose] def smoothChain {A₀ : CommRingCat.{0}} {R : CommRingCat.{0}}
    (F E P : (ObjectProperty.FullSubcategory (fun f : Over (Spec A₀) => Smooth f.hom))ᵒᵖ ⥤
      ChainAlgebra R)
    (a : F ⋙ ChainAlgebra.evaluation R ⋙ DerivedCategory.Q ⟶
         E ⋙ ChainAlgebra.evaluation R ⋙ DerivedCategory.Q)
    (b : E ⋙ ChainAlgebra.evaluation R ⋙ DerivedCategory.Q ⟶
         P ⋙ ChainAlgebra.evaluation R ⋙ DerivedCategory.Q) : Prop :=
  lifts a ∧ lifts b

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). An étale scheme over a smooth A₀-scheme X is
a smooth A₀-scheme, and an arrow of étale X-schemes is an arrow of smooth A₀-schemes. Restricting a
diagram on smooth A₀-schemes along this functor gives the local diagram on X_ét. -/
@[expose] def etaleInclusion {A₀ : CommRingCat.{0}} {X : Scheme.{0}} (f : X ⟶ Spec A₀) [Smooth f] :
    X.Etaleᵒᵖ ⥤ (ObjectProperty.FullSubcategory
      (fun g : Over (Spec A₀) => Smooth g.hom))ᵒᵖ where
  obj Y := op ⟨Over.mk (Y.unop.hom ≫ f), by
    haveI : Etale Y.unop.hom := Y.unop.prop
    exact inferInstanceAs (Smooth (Y.unop.hom ≫ f))⟩
  map g := (ObjectProperty.homMk (Over.homMk g.unop.left (by simp))).op

end Multiplicative

section MultiplicativeChain

open ADII.Higher

variable {A : Type} [CommRing A] {G : GlobalPrism A}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restriction of scalars along A → B on
derived categories of modules in the universe of the chain algebras. -/
@[expose] def restrictBaseZero (G : GlobalPrism A) (p : Nat.Primes) :
    DerivedCategory (ModuleCat.{0} (CompletedBase G p)) ⥤ DerivedCategory (ModuleCat.{0} A) :=
  (ModuleCat.restrictScalars.{0} (toCompletedBase G p)).mapDerivedCategory

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The comparison e : LΛ_(p,I) C_A^fac ≃
RΓ_Δ(X_p^(1)/B) of the theorem, chosen. -/
def prismaticComparison {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N : Normalization G) (p : Nat.Primes) [Smooth f] :
    (factorialSections f N ⋙ primeCompletion G p) ⋙ raise A ≅
      prismaticSections f N p ⋙ restrictBase G p :=
  (prismaticComparison_exists f N p).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The definition of `prismaticComparison`. -/
theorem prismaticComparison_def {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N : Normalization G) (p : Nat.Primes) [Smooth f] :
    prismaticComparison f N p = (prismaticComparison_exists f N p).choose := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The comparison e with (p,J_p) in place of
(p,I), chosen. -/
def prismaticComparisonCartier {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N : Normalization G) (p : Nat.Primes) [Smooth f] :
    (factorialSections f N ⋙ cartierCompletion G p) ⋙ raise A ≅
      prismaticSections f N p ⋙ restrictBase G p :=
  (prismaticComparison_cartier_exists f N p).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The definition of
`prismaticComparisonCartier`. -/
theorem prismaticComparisonCartier_def {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes) [Smooth f] :
    prismaticComparisonCartier f N p = (prismaticComparison_cartier_exists f N p).choose := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Multiplicative naturality of
the chain LΛ C_A^fac → LΛ C_A^et → RΓ_Δ, for a completion functor L with the comparison maps `θ`
(first arrow) and `e` (the equivalence of the completed factorial and prismatic sections) given on
the local diagrams. The diagrams F, E, P of chain algebras over B on smooth A₀-schemes have
underlying complexes identified with the three completed sections on every étale X-scheme, by `iF`,
`iE`, `iP`. The condition says that there are lifts `a`, `b` of the two arrows to maps of derived
algebras, natural in the smooth A₀-scheme (`smoothChain`), whose restrictions along `etaleInclusion`
are the given local maps: `a` is the completion of `θ` and `a ≫ b` corresponds to `e`.
Deviation: the diagrams F, E, P are inputs. They are to be the completed factorial, étale and
prismatic algebra diagrams, whose algebra structures come from the cosimplicial rings D_(U,V)^•,
their étale descent diagram and the rings of the test prisms. These constructions need the derived
completion of chain algebras and the restriction of scalars of `ChainAlgebra`, which the library
does not have; the condition is meaningful only for diagrams of this kind, since a product can
be transported along any isomorphism of the underlying complexes. -/
@[expose] def ChainIsMultiplicative (N : Normalization G) (p : Nat.Primes)
    (L : DerivedCategory (ModuleCat.{0} A) ⥤ DerivedCategory (ModuleCat.{0} A))
    (θ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      factorialSections f N ⋙ L ⟶ etaleSections f N ⋙ L)
    (e : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      (factorialSections f N ⋙ L) ⋙ raise A ≅ prismaticSections f N p ⋙ restrictBase G p)
    (F E P : (ObjectProperty.FullSubcategory
      (fun g : Over (Spec (CommRingCat.of (A ⧸ G.I))) => Smooth g.hom))ᵒᵖ ⥤
        ChainAlgebra (CommRingCat.of (CompletedBase G p)))
    (iF : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      etaleInclusion f ⋙ F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
        restrictBaseZero G p ≅ factorialSections f N ⋙ L)
    (iE : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      etaleInclusion f ⋙ E ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
        restrictBaseZero G p ≅ etaleSections f N ⋙ L)
    (iP : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      (etaleInclusion f ⋙ P ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
        restrictBaseZero G p) ⋙ raise A ≅ prismaticSections f N p ⋙ restrictBase G p) : Prop :=
  ∃ (a : F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⟶
      E ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q)
    (b : E ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⟶
      P ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q),
    smoothChain F E P a b ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      ((iF f).hom ≫ θ f =
        Functor.whiskerRight (Functor.whiskerLeft (etaleInclusion f) a) (restrictBaseZero G p) ≫
          (iE f).hom) ∧
      (Functor.whiskerRight (iF f).hom (raise A) ≫ (e f).hom =
        Functor.whiskerRight (Functor.whiskerLeft (etaleInclusion f) (a ≫ b))
          (restrictBaseZero G p ⋙ raise A) ≫ (iP f).hom)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Multiplicative naturality of
the chain for the ideal (p,I): `ChainIsMultiplicative` for the completion LΛ_(p,I), the completed
map `factorialToEtale` and the equivalence `prismaticComparison`, to be applied to the diagrams
F, E, P and their identifications. -/
@[expose] def ChainIsMultiplicativePrime (N : Normalization G) (p : Nat.Primes) :=
  ChainIsMultiplicative N p (primeCompletion G p)
    (fun f => Functor.whiskerRight (factorialToEtale f N) (primeCompletion G p))
    (fun f => prismaticComparison f N p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). Multiplicative naturality of
the chain with (p,J_p) in place of (p,I): `ChainIsMultiplicative` for the completion LΛ_(p,J_p),
the map `factorialToEtale` completed there and the equivalence `prismaticComparisonCartier`. -/
@[expose] def ChainIsMultiplicativeCartier (N : Normalization G) (p : Nat.Primes) :=
  ChainIsMultiplicative N p (cartierCompletion G p)
    (fun f => Functor.whiskerRight (factorialToEtale f N) (cartierCompletion G p))
    (fun f => prismaticComparisonCartier f N p)

end MultiplicativeChain

end Masullo.ADIV.CompletedSupplements
