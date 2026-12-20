module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Nerve
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Comparison

/-!
# The period comparison on the small site

Complete Theorem I.3.5.3.1, pp. 101–102. The first comparison uses the
Taylor base change theorem. The second uses inverse restriction to the
q-PD envelopes followed by the map constructed from the Witt charts.

The geometric identifications for descent and the strict algebra roofs
are separate inputs. The isomorphism assumptions of BS Remark 16.16 and
Theorem 17.2 remain hypotheses.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Masullo.ADII.Higher
attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- The refinement condition on the two computations of a small nerve. -/
@[expose] def smallCompatible (b : QBase p) (t : ∀ R, QPresentation b R)
    [∀ R, SmallEnvelopes b R (t R)]
    (F : smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} b.ring))
    (n : ∀ R, F.obj R ≅ nerveTotal (smallNerve b R (t R))) : Prop :=
  compatibleTotals F (qSections b) (fun R => nerveTotal (smallNerve b R (t R)))
    (fun R => smallRes b R (t R)) n

variable (t : (R : smoothZ.FullSubcategory) → QPresentation (.period c) R)
  [∀ R, SmallEnvelopes (.period c) R (t R)]
  (n : (R : smoothZ.FullSubcategory) → (taylorOverPeriod c).obj R ≅ nerveTotal (smallNerve (.period c) R (t R)))
  [∀ R, IsIso (smallRes (.period c) R (t R))]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The intermediate
identification from a compatible computation of the totals. Locally
the computation is supplied by `labelledComparison` followed by the
normalization identification in `labelledToSite`. -/
@[expose] def taylorToSite (hn : smallCompatible (.period c) t (taylorOverPeriod c) n) :
    taylorOverPeriod c ≅ qSections (.period c) :=
  isoViaSmallRes (.period c) t (taylorOverPeriod c) n hn

variable {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)
  (D V : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ)
  (X : (i : I) → WittChart c (AsSmall.down.obj (j.obj (π.obj i))))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The second natural
arrow of (I.3.5.3.2), conditional on the two geometric computations. -/
@[expose] def secondComparison
    (hn : smallCompatible (.period c) t (taylorOverPeriod c) n)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (compat : ∀ i i' (f : i ⟶ i'), D.map f ≫ onChart c π j D V X u v i' =
      onChart c π j D V X u v i ≫ V.map f)
    (a : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D)
    (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R) :
    taylorOverPeriod c ⟶ bmsSectionsDerived c π j V e :=
  (taylorToSite c t n hn).hom ≫ periodMapDerived c π j D V X u v compat a e

theorem secondComparison_isIso
    (hn : smallCompatible (.period c) t (taylorOverPeriod c) n)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (compat : ∀ i i' (f : i ⟶ i'), D.map f ≫ onChart c π j D V X u v i' =
      onChart c π j D V X u v i ≫ V.map f)
    (a : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D)
    (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R)
    (hμ : IsIso (periodMapDerived c π j D V X u v compat a e)) :
    IsIso (secondComparison c t n π j D V X hn u v compat a e) := by
  exact Iso.isIso_hom ((taylorToSite c t n hn) ≪≫ asIso (periodMapDerived c π j D V X u v compat a e))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. For strict algebra spans
realizing the two named maps, both arrows of algebra diagrams become
invertible. The cochain calculations are used to detect equivalences
only after the strict multiplicative maps have been supplied.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem algebraComparisons
    (hn : smallCompatible (.period c) t (taylorOverPeriod c) n)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (compat : ∀ i i' (f : i ⟶ i'), D.map f ≫ onChart c π j D V X u v i' =
      onChart c π j D V X u v i ≫ V.map f)
    (a : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D)
    (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R)
    (hμ : IsIso (periodMapDerived c π j D V X u v compat a e))
    {H T B Z₁ Z₂ : smoothZ.FullSubcategory ⥤ ChainAlgebra (Ainf c)}
    (iH : H ⋙ chainValue (Ainf c) ≅ habiroOverPeriod c)
    (iT : T ⋙ chainValue (Ainf c) ≅ taylorOverPeriod c)
    (iB : B ⋙ chainValue (Ainf c) ≅ bmsSectionsDerived c π j V e)
    (l₁ : Z₁ ⟶ H) (r₁ : Z₁ ⟶ T) (l₂ : Z₂ ⟶ T) (r₂ : Z₂ ⟶ B)
    (h₁ : IAlgebra.diagramEquivalences (chainWeak (Ainf c)) _ l₁)
    (h₂ : IAlgebra.diagramEquivalences (chainWeak (Ainf c)) _ l₂)
    (s₁ : ∀ R, (chainValue (Ainf c)).map (r₁.app R) ≫ iT.hom.app R =
      (chainValue (Ainf c)).map (l₁.app R) ≫ iH.hom.app R ≫ (firstComparison c).hom.app R)
    (s₂ : ∀ R, (chainValue (Ainf c)).map (r₂.app R) ≫ iB.hom.app R =
      (chainValue (Ainf c)).map (l₂.app R) ≫ iT.hom.app R ≫
        (secondComparison c t n π j D V X hn u v compat a e).app R) :
    IsIso (algebraRoof (Ainf c) l₁ r₁ h₁) ∧ IsIso (algebraRoof (Ainf c) l₂ r₂ h₂) :=
  ⟨algebraRoof_isIso _ l₁ r₁ iH iT (firstComparison c).hom h₁ (Iso.isIso_hom _) s₁,
    algebraRoof_isIso _ l₂ r₂ iT iB _ h₂
      (secondComparison_isIso c t n π j D V X hn u v compat a e hμ) s₂⟩

end Masullo.Foundations.PrismaticSite
