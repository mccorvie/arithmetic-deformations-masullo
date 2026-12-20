module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Prismatic

/-!
# The chain of Theorem II.3.7.1.4

Paper: Complete Theorem II.3.7.1.4, p. 205, and Lemma II.3.3.3.1, p. 179. Derived completion at
(p,I) and (p,J_p), the site completion, compatibility with étale localization, and the two
comparison maps with their units and evaluations.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section MainTheorem

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Derived completion LΛ_(p,I) on complexes of
A-modules. -/
@[expose] def primeCompletion :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  completionFunctor (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The natural map from a complex to its derived
(p,I)-completion. -/
@[expose] def primeCompletionUnit : 𝟭 _ ⟶ primeCompletion G p :=
  completionUnit (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Derived completion LΛ_(p,J_p) on complexes of
A-modules. -/
@[expose] def cartierCompletion :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  completionFunctor (Ideal.span {(p.val : A)} ⊔ G.J p)
    ((Submodule.fg_span_singleton _).sup (G.fg_J p))

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The natural map from a complex to its derived
(p,J_p)-completion. -/
@[expose] def cartierCompletionUnit : 𝟭 _ ⟶ cartierCompletion G p :=
  completionUnit (Ideal.span {(p.val : A)} ⊔ G.J p)
    ((Submodule.fg_span_singleton _).sup (G.fg_J p))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.11) (proof). For every finitely
generated ideal I and every prime p of an arbitrary ring A, completion at (p,I) is completion at I
followed by completion at p, naturally in the complex Z and compatibly with the maps from Z. No
prism is needed and the ideal I is arbitrary. -/
theorem primeCompletion_stages (I : Ideal A) (hI : I.FG) (p : Nat.Primes) :
    ∃ e : completionFunctor I hI ⋙
        completionFunctor (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _) ≅
          completionFunctor (Ideal.span {(p.val : A)} ⊔ I) ((Submodule.fg_span_singleton _).sup hI),
      ∀ Z : DerivedCategory (ModuleCat.{u} A),
        (completionUnit I hI).app Z ≫
          (completionUnit (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)).app
            ((completionFunctor I hI).obj Z) ≫ e.hom.app Z =
        (completionUnit (Ideal.span {(p.val : A)} ⊔ I)
          ((Submodule.fg_span_singleton _).sup hI)).app Z := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The scheme X itself as an object of its
small étale site. -/
@[expose] def wholeSpace (X : Scheme.{u}) : X.Etaleᵒᵖ :=
  op (MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, Equation (II.3.3.3.2) (setup). Termwise derived
I-completion of modules: the I-adic completion as a functor into modules over the completed ring.
The completion of the h-factorial completions is computed termwise by Proposition II.1.5.3.1,
p. 153, Equation (II.1.5.3.2), followed by the surjective tower over the powers of I. -/
@[expose] def finish (I : Ideal A) : ModuleCat.{u} A ⥤ ModuleCat.{u} (AdicCompletion I A) where
  obj M := ModuleCat.of _ (AdicCompletion I M)
  map g := ModuleCat.ofHom (AdicCompletion.map I g.hom)
  map_id M := congrArg ModuleCat.ofHom (AdicCompletion.map_id I M)
  map_comp g k := congrArg ModuleCat.ofHom (AdicCompletion.map_comp I g.hom k.hom).symm

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, Equation (II.3.3.3.2) (setup). The complexes of the
labelled charts (U,V) with the diagonal algebras D^a_(U,V) replaced by their I-adic completions,
read as A-modules. -/
@[expose] def completedCharts : CochainComplex (EtaleChart f ⥤ ModuleCat.{u} A) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (EtaleChart.factorialDiagram f N ⋙ (Functor.whiskeringRight _ _ _).obj
      (modules A ⋙ finish G.I ⋙ ModuleCat.restrictScalars (algebraMap A (AdicCompletion G.I A))))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, Equation (II.3.3.3.2). Derived I-completion commutes
with the derived limit over all affine étale charts of X: the I-completion of C_A^fac(Y) is the
derived limit over the labelled charts of Y of the termwise I-completed chart complexes. No
I-crystallinity of the base is assumed. -/
theorem siteCompletion [Smooth f] :
    Nonempty (factorialSections f N ⋙ completionFunctor G.I G.locallyPrincipal.fg ≅
      derivedRan (EtaleChart.forgetGenerators f ⋙ chartOpen X) (completedCharts f N)) := by
  sorry

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (Zariski consequence). The derived I-completion of
C_A^fac(X) is the cohomology C_A(X) of the completed structure sheaf, as already formalized,
compatibly with the units.
Deviation: the existing C_A(X) is a derived limit over Zariski opens only, whereas C_A^fac uses all
affine étale charts. We assume the base I-crystalline, when the two topologies give the same
completed cohomology by Theorem II.3.3.3.2. This is only a consequence of the lemma. The lemma
itself, over all affine étale charts and without I-crystallinity, is `siteCompletion`. -/
theorem factorialSections_completion [Smooth f] (_hc : G.IsICrystalline) :
    ∃ e : (completionFunctor G.I G.locallyPrincipal.fg).obj
        ((factorialSections f N).obj (wholeSpace X)) ≅ PrismaticOpen.RGamma f N,
      factorialUnit f N (wholeSpace X) ≫ (completionUnit G.I G.locallyPrincipal.fg).app _ ≫
        e.hom = PrismaticOpen.unitClass f N := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Compatibility with étale localization. For Y étale
over X, the cohomology C_A^fac(Y) computed from the charts of Y agrees with the value at Y of the
functor on étale X-schemes. -/
theorem factorialSections_restrict [Smooth f] (Y : X.Etale) :
    ∃ e : (factorialSections (Y.hom ≫ f) N).obj (wholeSpace Y.left) ≅
        (factorialSections f N).obj (op Y),
      factorialUnit (Y.hom ≫ f) N (wholeSpace Y.left) ≫ e.hom = factorialUnit f N (op Y) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), first equivalence. There is
a map C_A^fac → C_A^et of functors on étale X-schemes, given on each chart by the passage to the
colimit over V and to the étale hypersheaf, which becomes an equivalence after completion at (p,I)
for every prime p. -/
theorem factorialToEtale_exists [Smooth f] :
    ∃ θ : factorialSections f N ⟶ etaleSections f N, IsFactorialToEtale f N θ ∧
      ∀ p : Nat.Primes, IsIso (Functor.whiskerRight θ (primeCompletion G p)) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison map C_A^fac → C_A^et, natural for
étale schemes over X. -/
def factorialToEtale [Smooth f] : factorialSections f N ⟶ etaleSections f N :=
  (factorialToEtale_exists f N).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The definition of `factorialToEtale`. -/
theorem factorialToEtale_def [Smooth f] :
    factorialToEtale f N = (factorialToEtale_exists f N).choose := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On each labelled chart the comparison map is the
prescribed one. -/
theorem factorialToEtale_chart [Smooth f] : IsFactorialToEtale f N (factorialToEtale f N) :=
  (factorialToEtale_exists f N).choose_spec.1

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), first equivalence. The map
LΛ_(p,I) C_A^fac(Y) → LΛ_(p,I) C_A^et(Y) is an isomorphism for every Y étale over X. -/
theorem isIso_factorialToEtale_prime [Smooth f] :
    IsIso (Functor.whiskerRight (factorialToEtale f N) (primeCompletion G p)) :=
  (factorialToEtale_exists f N).choose_spec.2 p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first equivalence with (p,J_p) in place of
(p,I). -/
theorem isIso_factorialToEtale_cartier [Smooth f] :
    IsIso (Functor.whiskerRight (factorialToEtale f N) (cartierCompletion G p)) := by
  obtain ⟨e, -⟩ := GlobalPrism.completionFunctor_iso G p
  have := isIso_factorialToEtale_prime f N p
  rw [NatTrans.isIso_iff_isIso_app] at this ⊢
  intro Y
  exact (NatIso.isIso_map_iff e ((factorialToEtale f N).app Y)).mp (this Y)

variable {f N p}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A comparison between a completion of C_A^fac
and prismatic cohomology preserves units. On scalars it is the map A → B.
Deviation: this condition and `PreservesEvaluations` record the scalars and the tests in degree
zero only. They do not assert that the comparison is multiplicative: a map of derived algebras is
much more than a map preserving the unit and the degree zero evaluations. The multiplicative
statement of the theorem is `ChainIsMultiplicativePrime` and `ChainIsMultiplicativeCartier`. The
affine comparison of cosimplicial algebras is Theorem II.3.7.1.2. -/
@[expose] def PreservesUnit
    {L : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A)} (η : 𝟭 _ ⟶ L)
    (e : (factorialSections f N ⋙ L) ⋙ raise A ≅ prismaticSections f N p ⋙ restrictBase G p) :
    Prop :=
  ∀ Y : X.Etaleᵒᵖ,
    (raise A).map (factorialUnit f N Y ≫ η.app _) ≫ e.hom.app Y =
      degreeZeroBaseMap G p (M := ModuleCat.of A A)
        (M' := ModuleCat.of (CompletedBase G p) (CompletedBase G p)) (baseUnitMap G p) ≫
        (restrictBase G p).map (prismaticUnit f N p Y)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A comparison between a completion of C_A^fac
and prismatic cohomology is compatible with evaluation. For every chart (U,V), test prism S and
elements s_v as above, the value on S of a class of C_A^fac(U) is the image of its component in
D_(U,V)^0 under the ring map D_(U,V)^0 → S. -/
@[expose] def PreservesEvaluations
    {L : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A)} (η : 𝟭 _ ⟶ L)
    (e : (factorialSections f N ⋙ L) ⋙ raise A ≅ prismaticSections f N p ⋙ restrictBase G p) :
    Prop :=
  ∀ (C : EtaleChart f) (S : PrismTest f N p) (r : RootMarks C S),
    (raise A).map (η.app ((factorialSections f N).obj ((chartOpen X).obj C.base))) ≫
      e.hom.app ((chartOpen X).obj C.base) ≫
      (restrictBase G p).map ((prismaticSections f N p).map r.space.op ≫
        prismaticProjection f N p S) =
    (raise A).map ((derivedRanProjection _ (chartComplex f N)).app C ≫
      degreeZeroProjection (K := (chartComplex f N).asFunctor.obj C) r.evaluationMap) ≫
      degreeZeroBaseMap G p (𝟙 _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). Cancel an isomorphism with its inverse
inside the image of a functor. -/
theorem map_cancel {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {W Z Z' : C} {T : D}
    (a : W ⟶ Z) (c : Z ≅ Z') (g : F.obj Z ⟶ T) :
    F.map (a ≫ c.hom) ≫ F.map c.inv ≫ g = F.map a ≫ g := by
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). Replacing the completion functor by an
isomorphic one, under the maps from the identity, keeps the unit condition. -/
theorem PreservesUnit.transport
    {L L' : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A)}
    {η : 𝟭 _ ⟶ L} {η' : 𝟭 _ ⟶ L'} (c : L ≅ L') (hc : η ≫ c.hom = η')
    {e : (factorialSections f N ⋙ L) ⋙ raise A ≅ prismaticSections f N p ⋙ restrictBase G p}
    (h : PreservesUnit η e) : PreservesUnit η'
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (factorialSections f N) c.symm)
        (raise A) ≪≫ e) := by
  subst hc
  intro Y
  refine Eq.trans ?_ (h Y)
  have k := map_cancel (raise A) (factorialUnit f N Y ≫ η.app ((factorialSections f N).obj Y))
    (c.app ((factorialSections f N).obj Y)) (e.hom.app Y)
  rw [Category.assoc] at k
  exact k

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). Replacing the completion functor by an
isomorphic one, under the maps from the identity, keeps the evaluation condition. -/
theorem PreservesEvaluations.transport
    {L L' : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A)}
    {η : 𝟭 _ ⟶ L} {η' : 𝟭 _ ⟶ L'} (c : L ≅ L') (hc : η ≫ c.hom = η')
    {e : (factorialSections f N ⋙ L) ⋙ raise A ≅ prismaticSections f N p ⋙ restrictBase G p}
    (h : PreservesEvaluations η e) : PreservesEvaluations η'
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (factorialSections f N) c.symm)
        (raise A) ≪≫ e) := by
  subst hc
  intro C S r
  refine Eq.trans ?_ (h C S r)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact map_cancel (raise A) (η.app ((factorialSections f N).obj ((chartOpen X).obj C.base)))
    (c.app ((factorialSections f N).obj ((chartOpen X).obj C.base))) _

variable (f N p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), second equivalence. For a
normalized global prism and X smooth over A₀ there is an equivalence LΛ_(p,I) C_A^fac(Y) ≃
RΓ_Δ(Y_p^(1)/B), natural in Y étale over X, compatible with the units and with evaluation on prisms.
Together with `isIso_factorialToEtale_prime` this is the chain in the theorem.
Deviation: `GlobalPrism.complete` and `Normalization.complete` make the base I-adically complete,
whereas Definitions II.1.2.1.1–2, p. 140, and this theorem allow a base which is not complete, such
as ℤ[q]. Definition II.3.6.1.1, p. 193, imposes no completeness; completeness is used only
conditionally, in Lemma II.3.6.1.2, p. 193. This statement is therefore the one for a complete base.
For an incomplete base the original-base statements are in `CompletedSupplements.OriginalBase`
(`factorialToEtaleO_exists`, `prismaticComparisonO_exists`), built from `AllOrders.Normalized`
before completion and compared with this one through the joint completion. -/
theorem prismaticComparison_exists [Smooth f] :
    ∃ e : (factorialSections f N ⋙ primeCompletion G p) ⋙ raise A ≅
        prismaticSections f N p ⋙ restrictBase G p,
      PreservesUnit (primeCompletionUnit G p) e ∧
        PreservesEvaluations (primeCompletionUnit G p) e := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence with the ideal (p,J_p) in
place of (p,I). It follows from the case of (p,I) since the two ideals have the same radical. -/
theorem prismaticComparison_cartier_exists [Smooth f] :
    ∃ e : (factorialSections f N ⋙ cartierCompletion G p) ⋙ raise A ≅
        prismaticSections f N p ⋙ restrictBase G p,
      PreservesUnit (cartierCompletionUnit G p) e ∧
        PreservesEvaluations (cartierCompletionUnit G p) e := by
  obtain ⟨c, hc⟩ := GlobalPrism.completionFunctor_iso G p
  obtain ⟨e, h₁, h₂⟩ := prismaticComparison_exists f N p
  exact ⟨_, h₁.transport (L' := cartierCompletion G p) c hc,
    h₂.transport (L' := cartierCompletion G p) c hc⟩

end MainTheorem

end Masullo.ADIV.CompletedSupplements
