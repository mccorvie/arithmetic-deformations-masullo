module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Cochains
import Masullo.GeneralBases.Completion
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.EstimateFlat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! # Polynomial substitutions on the reduced Čech–Alexander complex

Complete II.2.3.2.1, pp. 166–167. Before reduction §II.1.6 uses substitutions
of labels. After reduction one can substitute arbitrary polynomials lifting
the images of the generators. We construct these maps on the completed PD
envelopes. Switching from one lift to another at a cut of the simplex gives
a cosimplicial homotopy. Comparison with the labelled substitutions then
uses a common enlargement of the target.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.AffineCrystallineFunctoriality
open CategoryTheory AlgebraicTopology Crystalline MvPolynomial FactorialNerve
open ADIV.AllOrders (envelopeHom_exists isDPMorphism_botDPRing)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
universe u

section
private theorem pd_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {I : Ideal R} {J : Ideal S} {K : Ideal T}
    {δ : DividedPowers I} {ε : DividedPowers J} {γ : DividedPowers K}
    {f : R →+* S} {g : S →+* T} {h : R →+* T}
    (hf : δ.IsDPMorphism ε f) (hg : ε.IsDPMorphism γ g) (hh : δ.IsDPMorphism γ h)
    (he : g.comp f = h) (x : (pdSystem δ).limit) :
    pdMap hg (pdMap hf x) = pdMap hh x := by
  subst h
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ g (pd_le hg n)
    (Ideal.quotientMap _ f (pd_le hf n) (x.val n)) =
    Ideal.quotientMap _ (g.comp f) (pd_le hh n) (x.val n)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hz]
  rfl

private theorem uniquePD {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u})
    {k k' : E.object →+* T}
    (hk : E.object.dividedPowers.IsDPMorphism T.dividedPowers k)
    (hk' : E.object.dividedPowers.IsDPMorphism T.dividedPowers k')
    (h : k.comp E.algebraMap.toRingHom = k'.comp E.algebraMap.toRingHom) : k = k' := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T (.mk' hk) (.mk' hk') ?_ h)
  have hcomp : k.comp E.structureMap.toRingHom = k'.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

end

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable {V W Z : Presentation (A ⧸ G.I)} {a b c : SimplexCategory}
local notation "P(" V "," a ")" => MvPolynomial (Presentation.Variables (G := G) V (SimplexCategory.len a)) B
local notation "F(" V "," a ")" => chart (G := G) V (SimplexCategory.len a)
local notation "D(" V "," a ")" => ADIV.AllOrders.Presentation.pdEnvelope (chart (G := G) V (SimplexCategory.len a))
local notation "Y(" V ")" => Functor.obj (diagram G) V

section

private def Induces (p : P(V,a) →ₐ[B] P(W,b)) (m : (Y(V)).obj a ⟶ (Y(W)).obj b) : Prop :=
  ∃ (k : (D(V,a)).object →+* (D(W,b)).object)
    (hk : (D(V,a)).object.dividedPowers.IsDPMorphism (D(W,b)).object.dividedPowers k),
    k.comp (D(V,a)).algebraMap.toRingHom = (D(W,b)).algebraMap.toRingHom.comp p.toRingHom ∧
    ∀ x, (coord W b).hom.hom (m.hom x) = pdMap hk ((coord V a).hom.hom x)

private theorem Induces.comp {p : P(V,a) →ₐ[B] P(W,b)} {q : P(W,b) →ₐ[B] P(Z,c)}
    {m : (Y(V)).obj a ⟶ (Y(W)).obj b} {n : (Y(W)).obj b ⟶ (Y(Z)).obj c}
    (h : Induces p m) (i : Induces q n) : Induces (q.comp p) (m ≫ n) := by
  obtain ⟨k,hk,ek,vk⟩ := h
  obtain ⟨l,hl,el,vl⟩ := i
  refine ⟨l.comp k,hl.comp _ hk,?_,fun x => ?_⟩
  · exact RingHom.ext fun x => (congrArg l (RingHom.congr_fun ek x)).trans
      (RingHom.congr_fun el (p x))
  · exact (vl (m.hom x)).trans ((congrArg (pdMap hl) (vk x)).trans
      (pd_comp hk hl _ rfl _))

private theorem Induces.eq {p q : P(V,a) →ₐ[B] P(W,b)}
    {m n : (Y(V)).obj a ⟶ (Y(W)).obj b} (h : Induces p m) (i : Induces q n)
    (e : ∀ j, p (X j) = q (X j)) : m = n := by
  have : p = q := MvPolynomial.algHom_ext e
  subst q
  obtain ⟨k,hk,ek,vk⟩ := h
  obtain ⟨l,hl,el,vl⟩ := i
  have : k = l := uniquePD _ _ hk hl (ek.trans el.symm)
  subst l
  apply (cancel_mono (coord W b).hom).mp
  exact CommAlgCat.hom_ext (AlgHom.ext fun x => (vk x).trans (vl x).symm)

private theorem induced (p : P(V,a) →ₐ[B] P(W,b)) (f : V.R ⟶ W.R)
    (h : ∀ i, (F(W,b)).baseEval (p (X i)) = SmoothAlgebra.map f i.2.val) :
    ∃ m, Induces p m := by
  have he : (F(W,b)).baseEval.comp p.toRingHom =
      (SmoothAlgebra.map f).toRingHom.comp (F(V,a)).baseEval := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
    · change aeval (F(W,b)).gen (p (C r)) = SmoothAlgebra.map f (aeval (F(V,a)).gen (C r))
      rw [show p (C r) = C r from p.commutes r, aeval_C, aeval_C, AlgHom.commutes]
    · exact (h j).trans (congrArg (SmoothAlgebra.map f) (aeval_X (F(V,a)).gen j).symm)
  have hi : (F(V,a)).baseKernel.map ((D(W,b)).algebraMap.toRingHom.comp p.toRingHom) ≤
      (D(W,b)).object.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx =>
      (D(W,b)).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ ?_)
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun he x).trans
      ((congrArg (SmoothAlgebra.map f) (RingHom.mem_ker.mp hx)).trans (map_zero _)))
  obtain ⟨k,ek,hk⟩ := envelopeHom_exists (D(V,a)) (D(W,b)).object _ hi
    (isDPMorphism_botDPRing _ _)
  have hs (r : B) : k ((D(V,a)).structureMap.toRingHom r) = (D(W,b)).structureMap.toRingHom r := by
    refine (congrArg k (RingHom.congr_fun (D(V,a)).algebraMap_comp r).symm).trans ?_
    exact (RingHom.congr_fun ek (C r)).trans
      ((congrArg (D(W,b)).algebraMap.toRingHom (p.commutes r)).trans
        (RingHom.congr_fun (D(W,b)).algebraMap_comp r))
  let := (F(V,a)).pdLimitAlgebra
  let := (F(W,b)).pdLimitAlgebra
  let m : term V a ⟶ term W b := CommAlgCat.ofHom {
    __ := pdMap hk
    commutes' := fun r => (pdMap_of hk ((D(V,a)).structureMap.toRingHom r)).trans
      (congrArg (F(W,b)).pdLevels.of (hs r)) }
  refine ⟨(coord V a).hom ≫ m ≫ (coord W b).inv,k,hk,ek,fun x => ?_⟩
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((coord W b).inv_hom_id))
    (m.hom ((coord V a).hom.hom x))

private theorem labels (f : V ⟶ W) (θ : a ⟶ b) :
    Induces (rename (Presentation.substitute f θ))
      (((diagram G).map f).app a ≫ (Y(W)).map θ) := by
  let s := substitution f θ
  have e : s.reducedHom = (rename (R := B) (Presentation.substitute f θ)).toRingHom :=
    MvPolynomial.ringHom_ext (fun x => (s.reducedHom_C x).trans (rename_C _ _).symm)
      (fun i => (sub_X f θ i).trans (rename_X _ _).symm)
  refine ⟨s.pdMap,s.pdMap_isDPMorphism,s.pdMap_comp_algebraMap.trans
    (congrArg (D(W,b)).algebraMap.toRingHom.comp e),fun x => ?_⟩
  exact congrArg (fun m => CommAlgCat.Hom.hom m x) (coord_map f θ)

private theorem vertices (V : Presentation B) (θ : a ⟶ b) :
    Induces (rename (Presentation.substitute (𝟙 V) θ)) ((Y(V)).map θ) := by
  have h := labels (𝟙 V) θ
  rw [(diagram G).map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

private theorem generators (f : V ⟶ W) (a : SimplexCategory) :
    Induces (rename (Presentation.substitute f (𝟙 a))) (((diagram G).map f).app a) := by
  have h := labels f (𝟙 a)
  rw [(Y(W)).map_id, Category.comp_id] at h
  exact h
end

/-- Paper: Complete II.2.3.2.1, pp. 166–167. A polynomial lift over an
affine map after reduction. The target labels may be redundant and no
condition of injectivity or preservation of labels is imposed. -/
structure PolynomialLift {S : Type u} [CommRing S] {V W : Presentation S} (f : V.R ⟶ W.R) where
  image : V.V → MvPolynomial W.V S
  eval (i : V.V) : aeval (R := S) (Subtype.val : W.V → W.R.ring) (image i) =
    SmoothAlgebra.map f i.val

/-- Every affine map has such lifts for every pair of presentations. -/
theorem liftsExist {S : Type u} [CommRing S] {V W : Presentation S} (f : V.R ⟶ W.R) :
    Nonempty (PolynomialLift (V := V) (W := W) f) :=
  ⟨⟨fun i => (W.generates (SmoothAlgebra.map f i.val)).choose,
    fun i => (W.generates (SmoothAlgebra.map f i.val)).choose_spec⟩⟩

variable {f : V.R ⟶ W.R}

section

private def sameSlot (W : Presentation B) (a : SimplexCategory) (j : Fin (a.len+1))
    (i : W.V) : W.Variables a.len := (j,i)

private def atSlots (a : SimplexCategory) (p : Fin (a.len+1) → PolynomialLift (V := V) (W := W) f) :
    P(V,a) →ₐ[B] P(W,a) :=
  aeval fun i => rename (sameSlot W a i.1) ((p i.1).image i.2)

private theorem atSlots_exists (a : SimplexCategory)
    (p : Fin (a.len+1) → PolynomialLift (V := V) (W := W) f) :
    ∃ m, Induces (atSlots a p) m := by
  apply induced _ f
  intro i
  change aeval (F(W,a)).gen (atSlots a p (X i)) = _
  rw [atSlots, aeval_X, aeval_rename]
  exact (p i.1).eval i.2

private def onSlots (a : SimplexCategory) (p : Fin (a.len+1) → PolynomialLift (V := V) (W := W) f) :
    (Y(V)).obj a ⟶ (Y(W)).obj a := (atSlots_exists a p).choose

private theorem slots_natural (θ : a ⟶ b)
    (p : Fin (b.len+1) → PolynomialLift (V := V) (W := W) f) :
    (Y(V)).map θ ≫ onSlots b p = onSlots a (p ∘ θ.toOrderHom) ≫ (Y(W)).map θ := by
  apply Induces.eq ((vertices V θ).comp (atSlots_exists b p).choose_spec)
    ((atSlots_exists a (p ∘ θ.toOrderHom)).choose_spec.comp (vertices W θ))
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, atSlots, atSlots, aeval_X, aeval_X,
    rename_rename]
  rfl

end

/-- Paper: Complete II.2.3.2.1, pp. 166–167. Apply the indicated polynomial
in each copy of the presentation, then extend by the universal property
of the PD envelope and pass to the factorial completion. -/
def substitutePD (p : PolynomialLift (V := V) (W := W) f) : Y(V) ⟶ Y(W) where
  app a := onSlots a (fun _ => p)
  naturality _ _ θ := slots_natural θ (fun _ => p)

/-- The polynomial substitution on the alternating PD cochains in the
derived category of the base. -/
@[expose] def pdAction (p : PolynomialLift (V := V) (W := W) f) :
    representedBy.obj ((cochains G).obj V) ⟶ representedBy.obj ((cochains G).obj W) :=
  representedBy.map (((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (algebraCochains.map (substitutePD p)))

section
open SSet

private theorem homotopic (p q : PolynomialLift (V := V) (W := W) f) :
    Nonempty (Homotopy (algebraCochains.map (substitutePD p))
      (algebraCochains.map (substitutePD q))) := by
  let pair : Fin 2 → PolynomialLift (V := V) (W := W) f := Fin.cases p (fun _ => q)
  refine homotopic_alternatingCofaceMapComplex_map (Relation.EqvGen.rel _ _
    ⟨fun a z => (algebraModule B).map
      (onSlots a (pair ∘ (stdSimplex.objEquiv z).toOrderHom)), ?_, ?_, ?_⟩)
  · intro a b θ z
    exact congrArg (algebraModule B).map (slots_natural θ (pair ∘ (stdSimplex.objEquiv z).toOrderHom))
  · intro a
    rfl
  · intro a
    rfl
end

/-- Two polynomial lifts of the same algebra map agree after localization. -/
theorem pdAction_eq (p q : PolynomialLift (V := V) (W := W) f) : pdAction p = pdAction q := by
  obtain ⟨h⟩ := homotopic p q
  exact DerivedCategory.Q_map_eq_of_homotopy _
    (((ModuleCat.uliftFunctor.{u+1,u} B).mapHomotopy h).extend ComplexShape.embeddingUpNat)

section

private def varImage (g : V ⟶ W) (i : V.V) : W.V :=
  ⟨SmoothAlgebra.map g.base i.val, g.labels _ i.property⟩

private def named (g : V ⟶ W) : PolynomialLift (V := V) (W := W) g.base where
  image i := X (varImage g i)
  eval _ := aeval_X _ _

private def renameTarget (p : PolynomialLift (V := V) (W := W) f) (g : W ⟶ Z) :
    PolynomialLift (V := V) (W := Z) (f ≫ g.base) where
  image i := rename (varImage g) (p.image i)
  eval i := by
    rw [aeval_rename]
    have e : (aeval (R := B) ((Subtype.val : Z.V → Z.R.ring) ∘ varImage g)) =
        (SmoothAlgebra.map g.base).comp (aeval (Subtype.val : W.V → W.R.ring)) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      rw [aeval_X, AlgHom.comp_apply, aeval_X]
      rfl
    rw [e, AlgHom.comp_apply, p.eval]
    rfl

private theorem named_eq (g : V ⟶ W) : substitutePD (named g) = (diagram G).map g := by
  refine NatTrans.ext (funext fun a => ?_)
  apply Induces.eq (atSlots_exists a (fun _ => named g)).choose_spec (generators g a)
  intro i
  rw [atSlots, aeval_X, rename_X]
  exact rename_X _ _

private theorem rename_eq (p : PolynomialLift (V := V) (W := W) f) (g : W ⟶ Z) :
    substitutePD p ≫ (diagram G).map g = substitutePD (renameTarget p g) := by
  refine NatTrans.ext (funext fun a => ?_)
  apply Induces.eq ((atSlots_exists a (fun _ => p)).choose_spec.comp (generators g a))
    (atSlots_exists a (fun _ => renameTarget p g)).choose_spec
  intro i
  rw [AlgHom.comp_apply, atSlots, atSlots, aeval_X, aeval_X, rename_rename]
  exact (rename_rename (varImage g) (sameSlot Z a i.1) (p.image i.2)).symm

private theorem named_action (g : V ⟶ W) :
    pdAction (named g) = representedBy.map ((cochains G).map g) := by
  rw [pdAction, named_eq]
  rfl

private theorem post_action (p : PolynomialLift (V := V) (W := W) f) (g : W ⟶ Z) :
    pdAction p ≫ representedBy.map ((cochains G).map g) = pdAction (renameTarget p g) := by
  let F := algebraCochains ⋙ (ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex
    (ComplexShape.up ℕ) ⋙ representedBy
  exact (F.map_comp (substitutePD p) ((diagram G).map g)).symm.trans
    (F.congr_map (rename_eq p g))

end

/-- On every variable the completed substitution has the prescribed image,
in the very same slot. This also specifies its behaviour on redundant labels. -/
theorem substitutePD_variable (p : PolynomialLift (V := V) (W := W) f)
    (a : SimplexCategory) (j : Fin (a.len+1)) (i : V.V) :
    let embed := fun w : W.V => ((j,w) : W.Variables a.len)
    let x := (F(V,a)).pdLevels.of ((D(V,a)).algebraMap.toRingHom (X (j,i)))
    (coord W a).hom.hom (((substitutePD p).app a).hom ((coord V a).inv.hom x)) =
      (F(W,a)).pdLevels.of ((D(W,a)).algebraMap.toRingHom (rename embed (p.image i))) := by
  intro embed x
  obtain ⟨k,hk,ek,vk⟩ := (atSlots_exists a (fun _ => p)).choose_spec
  refine (vk ((coord V a).inv.hom x)).trans ?_
  have e := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((coord V a).inv_hom_id)) x
  refine (congrArg (pdMap hk) e).trans ((pdMap_of hk _).trans ?_)
  apply congrArg (F(W,a)).pdLevels.of
  refine (RingHom.congr_fun ek (X (j,i))).trans ?_
  have ex : atSlots a (fun _ => p) (X (j,i)) = rename embed (p.image i) := by
    exact aeval_X (R := B) (fun t : V.Variables a.len =>
      rename (sameSlot W a t.1) (p.image t.2)) (j,i)
  exact congrArg (D(W,a)).algebraMap.toRingHom ex

/-- Paper: Complete II.2.3.2.1, pp. 166–167. Any polynomial lift over A
specializes coefficientwise to a lift over A₀. -/
def reduceLift (p : V.V → MvPolynomial W.V A)
    (h : ∀ i, eval₂Hom ((algebraMap B W.R.ring).comp (Ideal.Quotient.mk G.I))
      (Subtype.val : W.V → W.R.ring) (p i) = SmoothAlgebra.map f i.val) :
    PolynomialLift (V := V) (W := W) f where
  image i := MvPolynomial.map (Ideal.Quotient.mk G.I) (p i)
  eval i := by
    change eval₂ (algebraMap B W.R.ring) _ (MvPolynomial.map _ _) = _
    rw [eval₂_map]
    exact h i

section
open HomologicalComplex CochainComplex.DerivedExtensionScalars

private theorem isIso_iff_quasi {S : Type u} [CommRing S]
    {K L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : K ⟶ L) :
    IsIso (representedBy.map f) ↔ QuasiIso f := by
  change IsIso (DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat)) ↔ _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]

-- Compare the two orders of extension (of scalars and of the grading) before applying Q.
private theorem reduction_natural {S T : Type u} [CommRing S] [CommRing T]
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

end

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The reduction to the completed PD Čech–Alexander complex, including
the inclusion of normalized cochains in alternating cochains. -/
def presentationPD (hc : G.IsICrystalline) (V : Presentation B) :
    (reducedPresentations N k).obj V ≅ representedBy.obj ((cochains G).obj V) :=
  @asIso _ _ _ _ _ (IsIso.comp_isIso' (presentationReduction_isIso N k V hc)
    ((isIso_iff_quasi _).mpr (comparison_quasiIso N k hc V)))

/-- The comparison is the canonical derived reduction followed by the
degreewise specialization. -/
theorem presentationPD_hom (hc : G.IsICrystalline) (V : Presentation B) :
    (presentationPD N k hc V).hom =
      presentationReduction N k V ≫ representedBy.map (comparison N k hc V) := by rfl

/-- Paper: Complete II.2.3.2.1, pp. 166–167. The action of a polynomial
substitution on the reduced presentation, computed through its PD nerve. -/
@[expose] def polynomialAction (hc : G.IsICrystalline)
    (p : PolynomialLift (V := V) (W := W) f) :
    (reducedPresentations N k).obj V ⟶ (reducedPresentations N k).obj W :=
  (presentationPD N k hc V).hom ≫ pdAction p ≫ (presentationPD N k hc W).inv

section

/-- Naturality of the canonical arrow from derived to ordinary reduction. -/
theorem reduction_square (g : V ⟶ W) :
    (reducedPresentations N k).map g ≫ presentationReduction N k W =
      presentationReduction N k V ≫ representedBy.map ((reduced N k).map g) :=
  reduction_natural (Ideal.Quotient.mk G.I)
    (((ModuleCat.uliftFunctor.{u+1,u} A).mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((presentationCochains N k).asFunctor.map g))

private theorem pd_natural (hc : G.IsICrystalline) (g : V ⟶ W) :
    (reducedPresentations N k).map g ≫ (presentationPD N k hc W).hom =
      (presentationPD N k hc V).hom ≫ representedBy.map ((cochains G).map g) := by
  have h := reduction_square N k g
  have e := (representedBy.map_comp ((reduced N k).map g) (comparison N k hc W)).symm.trans
    ((representedBy.congr_map (FactorialNerve.comparison_natural N k hc g)).trans
      (representedBy.map_comp (comparison N k hc V) ((cochains G).map g)))
  rw [presentationPD_hom, presentationPD_hom]
  exact (Category.assoc _ (presentationReduction N k W) (representedBy.map (comparison N k hc W))).symm.trans
    ((congrArg (· ≫ representedBy.map (comparison N k hc W)) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (presentationReduction N k V ≫ ·) e).trans
        (Category.assoc _ _ _).symm)))

private theorem enlarge (f : V.R ⟶ W.R) :
    ∃ (Z : Presentation B) (g : W ⟶ Z) (h : V ⟶ Z), IsIso g.base ∧ f ≫ g.base = h.base := by
  classical
  let U := W.V ∪ V.V.image (SmoothAlgebra.map f)
  have hu : W.V ⊆ U := Finset.subset_union_left
  let Z : Presentation B := ⟨W.R,U,fun y => by
    obtain ⟨p,hp⟩ := W.generates y
    let j := fun i : W.V => (⟨i.val,hu i.property⟩ : U)
    exact ⟨rename j p,(eval₂Hom_rename (algebraMap B W.R.ring) j Subtype.val p).trans hp⟩⟩
  exact ⟨Z,⟨𝟙 _,fun _ h => hu h⟩,
    ⟨f,fun v hv => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩,
    inferInstanceAs (IsIso (𝟙 W.R)), Category.comp_id _⟩

private theorem after_enlargement (hc : G.IsICrystalline)
    (p : PolynomialLift (V := V) (W := W) f) (g : W ⟶ Z) (h : V ⟶ Z)
    (e : f ≫ g.base = h.base) :
    polynomialAction N k hc p ≫ (reducedPresentations N k).map g =
      (reducedPresentations N k).map h := by
  have he {a b : V.R ⟶ Z.R} (ha : a = b) (s : PolynomialLift (V := V) (W := Z) a)
      (t : PolynomialLift (V := V) (W := Z) b) : pdAction s = pdAction t := by
    subst b
    exact pdAction_eq _ _
  apply (cancel_mono (presentationPD N k hc Z).hom).mp
  rw [Category.assoc, pd_natural, pd_natural, polynomialAction, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, post_action, he e _ (named h), named_action]

end

/-- On a label-preserving map every polynomial lift gives the originally
specified map on derived reductions, including identifications of labels. -/
theorem action_named (hc : G.IsICrystalline) (g : V ⟶ W)
    (p : PolynomialLift (V := V) (W := W) g.base) :
    polynomialAction N k hc p = (reducedPresentations N k).map g := by
  rw [polynomialAction, pdAction_eq p (named g), named_action, ← Category.assoc,
    ← pd_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Paper: Complete II.2.3.2.1, pp. 166–167. The actual filtered-colimit
arrow commutes with every substitution, without requiring a named target
variable for the image of any source variable. -/
theorem polynomial_square (hc : G.IsICrystalline)
    (p : PolynomialLift (V := V) (W := W) f) :
    polynomialAction N k hc p ≫ (reducedUnit N k).app W =
      (reducedUnit N k).app V ≫ (reducedAffine N k).map f := by
  obtain ⟨Z,g,h,hg,e⟩ := enlarge (V := V) (W := W) f
  have hn (X Y : Presentation B) (t : X ⟶ Y) :
      (reducedPresentations N k).map t ≫ (reducedUnit N k).app Y =
      (reducedUnit N k).app X ≫ (reducedAffine N k).map t.base :=
    (reducedUnit N k).naturality t
  apply (cancel_mono ((reducedAffine N k).map g.base)).mp
  erw [Category.assoc, ← hn W Z g, ← Category.assoc, after_enlargement N k hc p g h e,
    hn V Z h, Category.assoc, ← (reducedAffine N k).map_comp f g.base, e]
  rfl

end Masullo.PartII.Chapter2.AffineCrystallineFunctoriality
