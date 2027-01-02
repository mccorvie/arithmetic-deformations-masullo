module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_DeRham
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Path
import Masullo.PartII.Chapter2.Globalisation.Functoriality_Descent
import Masullo.PartII.Chapter2.Globalisation.Functoriality_Levels

/-! # The named affine comparison arrows

Complete, Theorem II.2.3.2.1, pp. 166–167. `fac_classical_natural` asserts that suitable
isomorphisms exist. Here they are pinned on every presentation: `toCrystalline` evaluates reduced
cochains on thickenings, and `deRham` differentiates in the last vertex. The isomorphisms of functors
of the smooth algebra are the only ones which restrict to these arrows along `reducedUnit`. They
preserve products, and the composite is evaluation on the diagonal on `H⁰`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits
open FactorialNerve
open scoped Simplicial TensorProduct

universe u

attribute [local instance] HasDerivedCategory.standard

section Reduction

open HomologicalComplex CochainComplex.DerivedExtensionScalars

private theorem cochainReduction_natural {S T : Type u} [CommRing S] [CommRing T]
    (g : S →+* T) {K L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : K ⟶ L) :
    (liftedBaseChange g).map (representedBy.map f) ≫ cochainReduction g L =
      cochainReduction g K ≫ representedBy.map ((extendCochains g).map f) := by
  let D := totalDerivedExtensionScalars.{u, u, u + 1} g
  let E : ModuleCat.{u + 1} S ⥤ ModuleCat.{u + 1} T := ModuleCat.extendScalars g
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} g).isLeftAdjoint
  let emb := ComplexShape.embeddingUpNat
  let m := extendMap f emb
  let a := (mapHomologicalComplexExtendIso E L emb).inv
  let b := (mapHomologicalComplexExtendIso E K emb).inv
  let F := E.mapHomologicalComplex (ComplexShape.up ℤ)
  let p := extendMap ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map f) emb
  have h : F.map m ≫ a = b ≫ p :=
    mapHomologicalComplexExtendIso_inv_naturality E K f emb
  let α : DerivedCategory.Q ⋙ D.functor ⟶ F ⋙ DerivedCategory.Q := D.comparison
  have hn : D.functor.map (DerivedCategory.Q.map m) ≫ α.app (L.extend emb) =
      α.app (K.extend emb) ≫ DerivedCategory.Q.map (F.map m) :=
    α.naturality m
  change D.functor.map (DerivedCategory.Q.map m) ≫
    (α.app (L.extend emb) ≫ DerivedCategory.Q.map a) =
    (α.app (K.extend emb) ≫ DerivedCategory.Q.map b) ≫ DerivedCategory.Q.map p
  rw [← Category.assoc, hn, Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    DerivedCategory.Q.map_comp b p, Category.assoc]

private theorem representedBy_isIso {S : Type u} [CommRing S]
    {X L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : X ⟶ L) (hf : QuasiIso f) :
    IsIso (representedBy.map f) := by
  change IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat))
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]
  exact hf

private theorem cup_left {S : Type u} [CommRing S]
    {X Y Z : DerivedCategory (ModuleCat.{u + 1} S)}
    (a : X ⟶ Y) (ha : IsIso a) (b : Y ⟶ Z) (c : X ⟶ Z) (h : a ≫ b = c)
    (p : CohomologyProduct X) (r : CohomologyProduct Y) (t : CohomologyProduct Z)
    (hp : PreservesCup a p r) (ht : PreservesCup c p t) : PreservesCup b r t := by
  subst c
  intro i j x y
  obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective ((cohomologyAt i).map a)).mp inferInstance x
  obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective ((cohomologyAt j).map a)).mp inferInstance y
  rw [← hp i j x' y']
  simpa only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using
    ht i j x' y'

end Reduction

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section Diagonal

attribute [local instance] ADIV.AllOrders.Presentation.pdLimitAlgebra
open ADIV.AllOrders (rationalJet rationalJet_apply)
variable (V : Presentation (A ⧸ G.I))
local notation "B" => A ⧸ G.I
local notation "F" => ADIV.AllOrders.adams N (V.Variables 0) k (V.kernel 0)
local notation "Pol" => MvPolynomial (V.Variables 0) A
local notation "P" => chart V 0

private theorem fraction_rational (f : F →+* V.R.ring)
    (hf : ∀ x : Pol, f (algebraMap Pol F x) = V.evaluation 0 x) (z : F) :
    (1 : ℚ) ⊗ₜ[ℤ] f z = rationalEvaluation V (N.evaluateJet (V.ideal_le_kernel 0) 1 z.val) := by
  let S := Algebra.algebraMapSubmonoid Pol N.denoms
  let j := N.evaluateJet (V.ideal_le_kernel 0) 1
  let e := rationalEvaluation V
  let i : V.R.ring →+* ℚ ⊗[ℤ] V.R.ring := Algebra.TensorProduct.includeRight.toRingHom
  let g := (e.comp j).comp (F).val.toRingHom
  have hpoly (x : Pol) : g (algebraMap Pol F x) = i (f (algebraMap Pol F x)) := by
    change e (j (algebraMap Pol (Localization S) x)) = i (f (algebraMap Pol F x))
    rw [N.evaluateJet_algebraMap, rationalJet_apply, hf]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S z.val
  have hz : z * algebraMap Pol F s.val = algebraMap Pol F a := Subtype.ext hs
  have hu : IsUnit (g (algebraMap Pol F s.val)) := by
    change IsUnit (e (j (algebraMap Pol (Localization S) s.val)))
    rw [N.evaluateJet_algebraMap]
    exact (N.rationalJet_isUnit (V.ideal_le_kernel 0) 1 s).map e
  change i (f z) = g z
  apply hu.mul_right_cancel
  calc
    i (f z) * g (algebraMap Pol F s.val) = i (f (z * algebraMap Pol F s.val)) := by
      rw [hpoly s.val, map_mul, map_mul]
    _ = g (algebraMap Pol F a) := by rw [hz, hpoly]
    _ = g z * g (algebraMap Pol F s.val) := by rw [← map_mul, hz]

private theorem aug_reduction (ρ : (P).Reduction N k) (z : F) :
    (1 : ℚ) ⊗ₜ[ℤ] aug V ((P).pdLevels.of (ρ.hom z)) =
      rationalEvaluation V (N.evaluateJet (V.ideal_le_kernel 0) 1 z.val) := by
  let f : F →+* V.R.ring := (aug V).toRingHom.comp ((P).pdLevels.of.comp ρ.hom)
  refine fraction_rational N k V f (fun a => ?_) z
  change aug V ((P).pdLevels.of (ρ.hom (algebraMap Pol F a))) = _
  erw [ρ.base]
  let b := MvPolynomial.map (Ideal.Quotient.mk G.I) a
  exact (aug_apply V ((P).pdLevels.of ((P).pdEnvelope.algebraMap.toRingHom b)) b rfl).trans
    ((P).baseEval_map a)

private theorem aug_diagonal (x : ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌) :
    aug V (coordinates V 0 (specialize N k V ⦋0⦌ x)) = diagonalEvaluation N k V x := by
  let : Algebra.Smooth B V.R.ring := (P).smooth
  let : Module.Flat ℤ B := N.flat
  let : Module.Flat ℤ V.R.ring := Module.Flat.trans ℤ B V.R.ring
  obtain ⟨ρ,hρ⟩ := specialize_first N k V
  obtain ⟨z,hz,he⟩ := hρ x
  have h : aug V (coordinates V 0 (specialize N k V ⦋0⦌ x)) =
      aug V ((P).pdLevels.of (ρ.hom z)) := by
    obtain ⟨w,hw⟩ := represents_exists V ((P).pdLevels.of (ρ.hom z))
    exact (aug_apply V _ w (he.trans hw)).trans (aug_apply V _ w hw).symm
  rw [h]
  apply Module.Flat.tensorProduct_mk_injective ℤ V.R.ring ℚ
  exact (aug_reduction N k V ρ z).trans
    ((exists_diagonalEvaluation N k V).choose_spec.1.2 x z hz).symm

private theorem deRham_diagonal (hc : G.IsICrystalline) :
    (deRham N k hc V).f 0 ≫ zeroForms V.R.ring = reducedDiagonal N k V := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} (Ideal.Quotient.mk G.I)
  apply (adj.homEquiv ((liftedPresentation N k V).X 0) (liftedRing V.R.ring)).injective
  change _ = adj.homEquiv _ _ ((adj.homEquiv _ _).symm (diagonalCochain N k V))
  rw [Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (deRham_zero N k hc V x.down).trans (congrArg ULift.up (aug_diagonal N k V x.down.val))

end Diagonal

section Arrows

variable (V : Presentation (A ⧸ G.I))

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The arrow
`C_{H_A,V}(R) ⊗^L_A A₀ → RΓ((Spec R/A₀)_cris, 𝒪_cris)`, on thickenings: reduce normalized cochains
modulo `I` and evaluate them on lifts of the generators. -/
@[expose] def presentationToCrystalline (hc : G.IsICrystalline) :
    (reducedPresentations N k).obj V ⟶ (crystallineDiagram (A ⧸ G.I)).obj V.R :=
  presentationReduction N k V ≫ representedBy.map (toCrystalline N k hc V)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The arrow
`C_{H_A,V}(R) ⊗^L_A A₀ → Ω^•_{R/A₀}`: reduce normalized cochains modulo `I` and differentiate. -/
@[expose] def presentationToForms (hc : G.IsICrystalline) :
    (reducedPresentations N k).obj V ⟶ (formsDiagram (A ⧸ G.I)).obj V.R :=
  presentationReduction N k V ≫ representedBy.map (deRham N k hc V)

theorem presentationToCrystalline_isIso (hc : G.IsICrystalline) :
    IsIso (presentationToCrystalline N k V hc) :=
  IsIso.comp_isIso' (presentationReduction_isIso N k V hc)
    (representedBy_isIso _ (toCrystalline_quasiIso N k hc V))

theorem presentationToForms_isIso (hc : G.IsICrystalline) : IsIso (presentationToForms N k V hc) :=
  IsIso.comp_isIso' (presentationReduction_isIso N k V hc)
    (representedBy_isIso _ (deRham_quasiIso N k hc V))

private theorem reduction_cup (hc : G.IsICrystalline) : PreservesCup (presentationReduction N k V)
    (presentationCup N k V hc) ((presentationProduct N k V).extend (Ideal.Quotient.mk G.I)).cup :=
  CohomologyProduct.preservesCup_transport _ (presentationReduction_isIso N k V hc) _

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. Evaluation on thickenings carries the cup product of
normalized cochains to the product of crystalline cochains. -/
theorem preservesCup_presentationToCrystalline (hc : G.IsICrystalline) :
    PreservesCup (presentationToCrystalline N k V hc) (presentationCup N k V hc)
      (crystallineCup V.R) :=
  cup_comp (reduction_cup N k V hc) (cup_of_mul (toCrystalline_mul N k hc V))

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The comparison with forms carries the cup product of
normalized cochains to the wedge product. -/
theorem preservesCup_presentationToForms (hc : G.IsICrystalline) :
    PreservesCup (presentationToForms N k V hc) (presentationCup N k V hc) (wedgeCup V.R) :=
  cup_comp (reduction_cup N k V hc) (cup_of_mul (deRham_mul N k hc V))

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. On `H⁰` the comparison with forms is evaluation on
the diagonal. -/
theorem presentationToForms_zero (hc : G.IsICrystalline) :
    (cohomologyAt 0).map (presentationToForms N k V hc) ≫ closedFunctions V.R =
      diagonalFunctions N k V := by
  refine (congrArg (· ≫ closedFunctions V.R) ((cohomologyAt 0).map_comp _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg ((cohomologyAt 0).map (presentationReduction N k V) ≫ ·)
      ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ zeroForms V.R.ring)
    (zero_natural (deRham N k hc V))).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (zerothCocycle _ ≫ ·) (deRham_diagonal N k V hc)

end Arrows

section Naturality

private theorem reduction_natural {V W : Presentation (A ⧸ G.I)} (g : V ⟶ W) :
    (reducedPresentations N k).map g ≫ presentationReduction N k W =
      presentationReduction N k V ≫ representedBy.map ((reduced N k).map g) :=
  cochainReduction_natural (Ideal.Quotient.mk G.I)
    (((ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((presentationCochains N k).asFunctor.map g))

private theorem paste {C : Type*} [Category* C] {X Y Z U W T : C}
    {x : X ⟶ U} {y : Y ⟶ W} {z : Z ⟶ T} {f : X ⟶ Y} {g : Y ⟶ Z}
    {a : U ⟶ W} {b : W ⟶ T} (h : x ≫ a = f ≫ y) (i : y ≫ b = g ≫ z) :
    x ≫ a ≫ b = (f ≫ g) ≫ z := by rw [← Category.assoc, h, Category.assoc, i, Category.assoc]

private def crystallineIso (hc : G.IsICrystalline) : reducedPresentations N k ≅
    Presentation.projection (A ⧸ G.I) ⋙ crystallineDiagram (A ⧸ G.I) :=
  NatIso.ofComponents
    (fun V => @asIso _ _ _ _ _ (presentationToCrystalline_isIso N k V hc))
    (fun g => paste (reduction_natural N k g) (toCrystalline_natural N k hc g))

private def formsIso (hc : G.IsICrystalline) : reducedPresentations N k ≅
    Presentation.projection (A ⧸ G.I) ⋙ formsDiagram (A ⧸ G.I) :=
  NatIso.ofComponents
    (fun V => @asIso _ _ _ _ _ (presentationToForms_isIso N k V hc))
    (fun g => paste (reduction_natural N k g) (deRham_natural N k hc g))

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. There are isomorphisms of functors
`C_{H_A}(R) ⊗^L_A A₀ ≅ RΓ((Spec R/A₀)_cris, 𝒪_cris) ≅ Ω^•_{R/A₀}` which restrict to the named
arrows on every presentation. -/
theorem exists_named (hc : G.IsICrystalline) :
    ∃ (e : reducedAffine N k ≅ crystallineDiagram (A ⧸ G.I))
      (d : crystallineDiagram (A ⧸ G.I) ≅ formsDiagram (A ⧸ G.I)),
      (∀ V, (reducedUnit N k).app V ≫ e.hom.app V.R = presentationToCrystalline N k V hc) ∧
      ∀ V, presentationToCrystalline N k V hc ≫ d.hom.app V.R = presentationToForms N k V hc := by
  obtain ⟨-, -, hu, -⟩ := fac_classical_natural N k hc
  obtain ⟨e, he⟩ := descend_comparison (reducedUnit N k) hu (crystallineIso N k hc)
  obtain ⟨d, hd⟩ := descend_comparison (crystallineIso N k hc).hom
    (fun V => ((crystallineIso N k hc).app V).isIso_hom) (formsIso N k hc)
  exact ⟨e, d, he, hd⟩

/-- The isomorphisms of `exists_named` are determined by the named arrows. -/
theorem named_unique (hc : G.IsICrystalline)
    {e e₁ : reducedAffine N k ≅ crystallineDiagram (A ⧸ G.I)}
    {d d₁ : crystallineDiagram (A ⧸ G.I) ≅ formsDiagram (A ⧸ G.I)}
    (he : ∀ V, (reducedUnit N k).app V ≫ e.hom.app V.R = presentationToCrystalline N k V hc)
    (he₁ : ∀ V, (reducedUnit N k).app V ≫ e₁.hom.app V.R = presentationToCrystalline N k V hc)
    (hd : ∀ V, presentationToCrystalline N k V hc ≫ d.hom.app V.R = presentationToForms N k V hc)
    (hd₁ : ∀ V, presentationToCrystalline N k V hc ≫ d₁.hom.app V.R =
      presentationToForms N k V hc) : e = e₁ ∧ d = d₁ := by
  obtain ⟨-, -, hu, -⟩ := fac_classical_natural N k hc
  constructor
  · refine Iso.ext (NatTrans.ext (funext fun R => ?_))
    obtain ⟨V, rfl⟩ := Presentation.exists_presentation R
    have := hu V
    exact (cancel_epi ((reducedUnit N k).app V)).mp ((he V).trans (he₁ V).symm)
  · refine Iso.ext (NatTrans.ext (funext fun R => ?_))
    obtain ⟨V, rfl⟩ := Presentation.exists_presentation R
    have := presentationToCrystalline_isIso N k V hc
    exact (cancel_epi (presentationToCrystalline N k V hc)).mp ((hd V).trans (hd₁ V).symm)

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The named isomorphism with crystalline cochains
preserves products. -/
theorem preservesCup_named (hc : G.IsICrystalline)
    (e : reducedAffine N k ≅ crystallineDiagram (A ⧸ G.I))
    (he : ∀ V, (reducedUnit N k).app V ≫ e.hom.app V.R = presentationToCrystalline N k V hc)
    (R : SmoothAlgebra (A ⧸ G.I)) :
    PreservesCup (e.hom.app R) (affineCup N k hc R) (crystallineCup R) := by
  obtain ⟨-, -, hu, huc, -⟩ := fac_classical_natural N k hc
  obtain ⟨V, rfl⟩ := Presentation.exists_presentation R
  exact cup_left _ (hu V) _ _ (he V) _ _ _ (huc V)
    (preservesCup_presentationToCrystalline N k V hc)

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The named isomorphism from crystalline cochains to
forms preserves products. -/
theorem preservesCup_named_forms (hc : G.IsICrystalline)
    (d : crystallineDiagram (A ⧸ G.I) ≅ formsDiagram (A ⧸ G.I))
    (hd : ∀ V, presentationToCrystalline N k V hc ≫ d.hom.app V.R = presentationToForms N k V hc)
    (R : SmoothAlgebra (A ⧸ G.I)) :
    PreservesCup (d.hom.app R) (crystallineCup R) (wedgeCup R) := by
  obtain ⟨V, rfl⟩ := Presentation.exists_presentation R
  exact cup_left _ (presentationToCrystalline_isIso N k V hc) _ _ (hd V) _ _ _
    (preservesCup_presentationToCrystalline N k V hc) (preservesCup_presentationToForms N k V hc)

end Naturality

end Masullo.PartII.Chapter2.AffineCup
