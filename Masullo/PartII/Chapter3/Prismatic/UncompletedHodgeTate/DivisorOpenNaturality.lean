module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Evaluation

/-! # Naturality of the divisor-open Hodge–Tate spectral sequence

Complete, Part II, Proposition II.3.1.3.2, p. 176. For a smooth scheme `X` of finite type over `A₀`
the spectral sequence `E_2^{i,j} = H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)}) ⟹ ℍ^{i+j}(X_ét, 𝒞_{H_A,D})` is
natural in `X`. It is one spectral sequence of contravariant functors of `X`. Its second page carries
the geometric pullbacks of differential forms, its abutment is the étale hypercohomology, and its
filtration is the truncation filtration on the étale site of each `X`.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory
open Masullo.ADIV Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.ADII.Scholze (smoothAlgebras)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section NatComplex

variable {D : Type*} [Category* D] [Abelian D]

private def natComplexIso {K L : CochainComplex D ℕ} (e : K ≅ L) : natComplex K ≅ natComplex L :=
  Plus.Q.mapIso (ObjectProperty.isoMk _ ((ComplexShape.embeddingUpNat.extendFunctor D).mapIso e))

end NatComplex

section Acyclic

variable {k : Type} [CommRing k] (R : Type) [CommRing R]

local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras k)

private theorem acyclic_zero {F : B ⥤ ModuleCat.{0} R} (hF : IsZero F) : IsAffineAcyclic R F := by
  have h : IsZero ((sheafOf k R).obj F) := (sheafOf k R).map_isZero hF
  refine ⟨?_, fun T => ?_⟩
  · have h₁ : IsZero ((onBasis k R).obj ((sheafOf k R).obj F)) := (onBasis k R).map_isZero h
    exact ⟨⟨h₁.to_ _, hF.eq_of_src _ _, h₁.eq_of_src _ _⟩⟩
  · have := h.injective
    exact Functor.rightAcyclic_of_injective _ _

private theorem acyclic_single {F : B ⥤ ModuleCat.{0} R} (hF : IsAffineAcyclic R F) (a : ℕ) :
    IsAffineAcyclic R (((CochainComplex.single₀ _).obj F).homology a) := by
  cases a with
  | zero => exact hF.of_iso R (HomologicalComplex.singleObjHomologySelfIso (.up ℕ) 0 F).symm
  | succ a =>
    exact acyclic_zero R
      (HomologicalComplex.isZero_single_obj_homology (.up ℕ) 0 F (a + 1) (Nat.succ_ne_zero a))

end Acyclic

section Maps

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

section Forms

variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)

local notation "C" => Coeff n M
local notation "incl" => finiteTypeInclusion G

include N in
/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The second page with the geometric pullbacks is the
derived right Kan extension of the twisted forms on smooth algebras. -/
theorem formsDiagram_computes (j : ℕ) : computesPullback n M (affineFiniteType G)
    ((CochainComplex.single₀ _).obj (twistedForms n M j)) (fun i => formsDiagram n M i j) := by
  let S := sheafOf (A ⧸ G.I) C
  refine hypercohomology_computesPullback n M _
    (acyclic_single C (twistedForms_acyclic n M N j)) _ fun i => ⟨?_⟩
  let e : natComplex ((S.mapHomologicalComplex (.up ℕ)).obj
      ((CochainComplex.single₀ _).obj (twistedForms n M j))) ≅
      (Plus.singleFunctor _ 0).obj (S.obj (formRow n M j)) :=
    natComplexIso ((HomologicalComplex.singleMapHomologicalComplex S (.up ℕ) 0).app _) ≪≫
      natComplexSingle _ ≪≫ (Plus.singleFunctor _ 0).mapIso (S.mapIso (twistedFormsIso n M N j))
  exact (hypercohomology (incl) C i).mapIso e ≪≫ formsDiagramIso n M N i j

end Forms

variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "C" => Coeff (primeOrder p) M
local notation "incl" => finiteTypeInclusion G

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The abutment with its pullbacks is the derived right
Kan extension of the complexes `C_D(T)` on smooth algebras. -/
theorem etaleDiagram_computes (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) : computesPullback (primeOrder p) M (affineFiniteType G)
      (complexOfDiagrams (divisorCochains (primeOrder p) M N k))
      (etaleDiagram (primeOrder p) M N k) := by
  let S := sheafOf (A ⧸ G.I) C
  refine hypercohomology_computesPullback (primeOrder p) M _ (fun a => ?_) _ fun d => ⟨?_⟩
  · exact (twistedForms_acyclic (primeOrder p) M N a).of_iso C
      (divisorCochains_homology p M N k hG hM hN a).some.symm
  · exact (hypercohomology (incl) C d).mapIso
      (natComplexMap S (complexOfDiagrams (divisorCochains (primeOrder p) M N k))).symm ≪≫
        transportDiagramIso _ _ _

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The second page and the abutment carry the
geometric pullbacks determined by smooth affine schemes. -/
theorem geometricMaps_diagrams (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) : geometricMaps (primeOrder p) M N k
      (formsDiagram (primeOrder p) M) (etaleDiagram (primeOrder p) M N k) :=
  ⟨affineFiniteType G, affineFiniteType_spec G, formsDiagram_computes (primeOrder p) M N,
    etaleDiagram_computes p M N k hG hM hN⟩

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, equation (II.3.1.3.3). The Hodge–Tate spectral
sequence is natural in the smooth scheme `X` of finite type over `A₀`. It is a spectral sequence of
contravariant functors of `X`. Its second page is `H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)})` with the
geometric pullbacks of forms. Its abutment is `ℍ^d(X_ét, 𝒞_{H_A,D})`. At each `X` the filtration is the
truncation filtration of the hypercohomology, and the stable page is the associated graded. -/
theorem hodgeTate_natural (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) :
    ∃ E : E₂CohomologicalSpectralSequenceNat ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff (primeOrder p) M)),
      (∀ i j, Nonempty ((E.page 2).X (i, j) ≅ formsDiagram (primeOrder p) M i j)) ∧
      ∀ d : ℕ, ∃ (F : ℕ → Subobject (etaleDiagram (primeOrder p) M N k d)) (hF : Antitone F),
        (∀ (i : ℕ) (X : SmFT G), imageSubobject ((F i).arrow.app (op X)) =
          etaleFiltration (primeOrder p) M N k X d i) ∧
        F 0 = ⊤ ∧ F (d + 1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d → Nonempty ((E.page (d + 2)).X (i, j) ≅
          cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  refine etale_spectralSequence (primeOrder p) M N k _ fun i j => ⟨?_⟩
  exact (hypercohomology (incl) C i).mapIso ((Plus.singleFunctor _ 0).mapIso
    ((bigHypersheaf_homology p M N k hG hM hN j).some ≪≫
      (sheafOf (A ⧸ G.I) C).mapIso (twistedFormsIso (primeOrder p) M N j))) ≪≫
    formsDiagramIso (primeOrder p) M N i j

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, equation (II.3.1.3.3), "natural in `X`". There is a
functor `E` from smooth schemes of finite type over `A₀` to first-quadrant spectral sequences, so that
every map `f : Y ⟶ X` induces a map `E(X) ⟶ E(Y)`, compatibly with identities and composition.
The entries `E_2^{i,j}(X)` are `H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)})`, and `f` acts on them by the
geometric pullback of forms `formsPull`. For `i + j = d` the step `F^i` of the truncation filtration of
`ℍ^d(X_ét, 𝒞_{H_A,D})` maps onto the stable entry `E_{d+2}^{i,j}(X)` with kernel `F^{i+1}`, and these
maps commute with the pullback of hypercohomology along `f`. -/
theorem hodgeTate_functor (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) :
    ∃ E : (SmFT G)ᵒᵖ ⥤ E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} (Coeff (primeOrder p) M)),
      (∀ i j : ℕ, ∃ e : ∀ X : SmFT G,
          ((E.obj (op X)).page 2).X (i, j) ≅ spectralTerm (primeOrder p) M X i j,
        ∀ {X Y : SmFT G} (f : Y ⟶ X), ((E.map f.op).hom 2).f (i, j) ≫ (e Y).hom =
          (e X).hom ≫ formsPull (primeOrder p) M f i j) ∧
      ∀ i j d : ℕ, i + j = d → ∃ ρ : ∀ X : SmFT G,
          (etaleFiltration (primeOrder p) M N k X d i : ModuleCat.{0} (Coeff (primeOrder p) M)) ⟶
            ((E.obj (op X)).page (d + 2)).X (i, j),
        (∀ X, Epi (ρ X)) ∧
        (∀ X, ∃ w : Subobject.ofLE _ _ (etaleFiltration_antitone (primeOrder p) M N k X d
          (Nat.le_succ i)) ≫ ρ X = 0, (ShortComplex.mk _ _ w).Exact) ∧
        ∀ {X Y : SmFT G} (f : Y ⟶ X), ρ X ≫ ((E.map f.op).hom (d + 2)).f (i, j) =
          filtrationPull (primeOrder p) M N k f d i ≫ ρ Y := by
  obtain ⟨E, h₂, hE⟩ := hodgeTate_natural p M N k hG hM hN
  refine ⟨spectralFunctor E, fun i j => ⟨fun X => (h₂ i j).some.app (op X), fun f =>
    (h₂ i j).some.hom.naturality f.op⟩, fun i j d hd => ?_⟩
  obtain ⟨F, h, hF, -, -, hg⟩ := hE d
  exact exists_gradedMaps (primeOrder p) M N k F h hF (hg i j hd).some

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, "natural spectral sequence", for either Adams
algebra, in the form of the statement `hodgeTate_spectralSequence_natural_choice`. -/
theorem hodgeTate_natural_choice (hG : G.IsICrystalline)
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) :
    ∃ (P : ℕ → ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff (primeOrder p) M)))
      (T : ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff (primeOrder p) M))),
      (∀ (i j : ℕ) (X : SmFT G),
        Nonempty ((P i j).obj (op X) ≅ spectralTerm (primeOrder p) M X i j)) ∧
      (∀ (d : ℕ) (X : SmFT G),
        Nonempty ((T d).obj (op X) ≅ spectralTarget (primeOrder p) M N k X d)) ∧
      geometricMaps (primeOrder p) M N k P T ∧ IsNaturalHodgeTate (primeOrder p) M P T := by
  obtain ⟨E, h₂, hE⟩ := hodgeTate_natural p M N k hG hM hN
  refine ⟨formsDiagram (primeOrder p) M, etaleDiagram (primeOrder p) M N k,
    fun _ _ _ => ⟨Iso.refl _⟩, fun _ _ => ⟨Iso.refl _⟩,
    geometricMaps_diagrams p M N k hG hM hN, E, h₂, fun d => ?_⟩
  obtain ⟨F, hF, -, h₀, h₁, hg⟩ := hE d
  exact ⟨F, hF, h₀, h₁, hg⟩

end Maps

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
