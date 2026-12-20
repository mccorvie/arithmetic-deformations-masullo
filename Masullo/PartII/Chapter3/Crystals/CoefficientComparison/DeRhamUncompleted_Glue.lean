module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Evaluation
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Substitutions
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Frames
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import Masullo.PartI.Chapter1.TaylorModel.DeRham.PDCompletion
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Pullback
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Mathlib.RingTheory.Etale.Kaehler

/-! # Descent of the closed fibre to affine étale charts

For Complete II.3.4.1.3, the reduction on each presentation is cartesian.
Changing generators is handled by a common refinement. We extend the
identifications from affine opens by descent, then check naturality and
horizontality on those opens by separation.
-/

noncomputable section

/-! ## Change of presentation -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory Crystalline DividedPowers
open scoped Classical Simplicial TensorProduct
attribute [local instance] dpMorphismRingHomClass
universe u

open CategoryTheory.Limits ChartDescent AdicComparison ModuleCat
section

private theorem constantDiagram {I V : Type*} [Category* I] [Category* V] [IsFiltered I]
    (F : I ⥤ V) [∀ {i j} (t : i ⟶ j), IsIso (F.map t)] :
    ∃ (B : V) (e : ∀ i, F.obj i ≅ B), ∀ {i j} (t : i ⟶ j),
      F.map t ≫ (e j).hom = (e i).hom := by
  let b : I := IsFiltered.nonempty.some
  let l i := IsFiltered.leftToMax i b
  let r i := IsFiltered.rightToMax i b
  have h {i j : I} (p q : i ⟶ j) : F.map p = F.map q := by
    rw [← cancel_mono (F.map (IsFiltered.coeqHom p q)), ← F.map_comp,
      ← F.map_comp, IsFiltered.coeq_condition]
  refine ⟨F.obj b, fun i => asIso (F.map (l i)) ≪≫ (asIso (F.map (r i))).symm, ?_⟩
  intro i j t
  let a := IsFiltered.leftToMax (IsFiltered.max i b) (IsFiltered.max j b)
  let c := IsFiltered.rightToMax (IsFiltered.max i b) (IsFiltered.max j b)
  dsimp only [Iso.trans_hom,Iso.symm_hom,asIso_hom,asIso_inv]
  rw [← cancel_mono (F.map (r i ≫ a)), Category.assoc, h (r i ≫ a) (r j ≫ c)]
  conv_rhs => rw [h (r j ≫ c) (r i ≫ a)]
  rw [F.map_comp, F.map_comp, Category.assoc, IsIso.inv_hom_id_assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, ← F.map_comp, ← F.map_comp, ← F.map_comp]
  exact h _ _
end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable (T : EtaleStratified N f) (C : Chart f)

section
variable {C D : Chart f} (g : C ⟶ D)

private theorem residue_change :
    (residue f D).comp (subst f g (𝟙 ⦋0⦌)) = g.base.left.unop.hom.comp (residue f C) := by
  let p := CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)
  let m := subst f g (𝟙 ⦋0⦌)
  obtain ⟨k,hk,_,hv,he⟩ := (etalePDMap_exists f p).choose_spec
  have hker : RingHom.ker (residue f C) ≤ RingHom.ker ((residue f D).comp m) := by
    change RingHom.ker _ ≤ (RingHom.ker (residue f D)).comap m
    unfold residue
    rw [(residue_exists f C).choose_spec.2.2.1, (residue_exists f D).choose_spec.2.2.1]
    change _ ≤ Ideal.comap (etalePDMap_exists f p).choose _
    rw [he]
    exact Ideal.map_le_iff_le_comap.mp (ADII.Affine.ClassicalCech.pdMap_isDPMorphism hk).ideal_comp
  let a := MvPolynomial.eval₂Hom (completedPDScalars f (C,⦋0⦌)) (Pair.variableAt f C)
  have h₁ : (residue f C).comp a =
      MvPolynomial.eval₂Hom (chartScalars f C.U) (fun j : C.V => j.val) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,residue_scalar]
    · intro i
      rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',Pair.variable_residue]
  have h₂ : ((residue f D).comp m).comp a = (g.base.left.unop.hom.comp (residue f C)).comp a := by
    apply MvPolynomial.ringHom_ext
    · intro t
      have hm : m (completedPDScalars f (C,⦋0⦌) t) = completedPDScalars f (D,⦋0⦌) t :=
        Adic.scalar_map f p t
      simp only [a,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,hm,residue_scalar]
      exact (RingHom.congr_fun (chartScalars_comp f g.base) t).symm
    · intro i
      have hm : m (Pair.variableAt f C i) = Pair.variableAt f D (labels f g i) := by
        change (etalePDMap_exists f p).choose _ = _
        rw [he]
        exact (pdMap_of hk _).trans (congrArg (pdSystem (diagonalPD (etaleKernel f (D,⦋0⦌))).object.dividedPowers).of (hv (0,i)))
      simp only [a,RingHom.comp_apply,MvPolynomial.eval₂Hom_X',hm,Pair.variable_residue]
      rfl
  apply RingHom.ext
  intro x
  obtain ⟨z,hz⟩ := C.generates (residue f C x)
  have e : residue f C (a z) = residue f C x := (RingHom.congr_fun h₁ z).trans hz
  have hj : ((residue f D).comp m) (a z - x) = 0 :=
    hker (show residue f C (a z - x) = 0 by rw [map_sub,e,sub_self])
  rw [map_sub,sub_eq_zero] at hj
  exact hj.symm.trans ((RingHom.congr_fun h₂ z).trans (congrArg g.base.left.unop.hom e))

end

-- The joint refinement from DeRhamUncompleted_Descent, on the double opposite.
private theorem presentation_join [Smooth f] {U : X.AffineEtale}
    (P Q : CostructuredArrow (Chart.toAffineEtale f).leftOp.op (op U)) :
    ∃ R : CostructuredArrow (Chart.toAffineEtale f).leftOp.op (op U),
      IsIso R.hom ∧ Nonempty (P ⟶ R) ∧ Nonempty (Q ⟶ R) := by
  classical
  obtain ⟨V⟩ : Nonempty (GeneratingSet f U) := (generatingSet_isFiltered U).nonempty
  let W := V.val ∪ (P.left.unop.unop.V.image P.hom.unop.left.unop ∪ Q.left.unop.unop.V.image Q.hom.unop.left.unop)
  have hW : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : W → U.left.unop)) := by
    intro y
    obtain ⟨x, rfl⟩ := V.property y
    refine ⟨MvPolynomial.rename (fun v : V.val => (⟨v.val, Finset.mem_union_left _ v.2⟩ : W)) x, ?_⟩
    exact MvPolynomial.eval₂Hom_rename _ _ _ _
  let C : Chart f := ⟨U, W, hW⟩
  let p : P.left.unop.unop ⟶ C := ⟨P.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))⟩
  let q : Q.left.unop.unop ⟶ C := ⟨Q.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  exact ⟨CostructuredArrow.mk (Y := op (op C)) (𝟙 (op U)), IsIso.id _,
    ⟨CostructuredArrow.homMk p.op.op (Category.comp_id _)⟩,
    ⟨CostructuredArrow.homMk q.op.op (Category.comp_id _)⟩⟩

private theorem presentation_filtered [Smooth f] (Y : X.AffineEtaleᵒᵖ) :
    IsFiltered (CostructuredArrow (Chart.toAffineEtale f).leftOp.op Y) := by
  obtain ⟨C, e⟩ := exists_chart (f := f) Y.unop
  have ne : Nonempty (CostructuredArrow (Chart.toAffineEtale f).leftOp.op Y) :=
    ⟨CostructuredArrow.mk (Y := op (op C)) (eqToHom (congrArg op e))⟩
  have h : IsFilteredOrEmpty (CostructuredArrow (Chart.toAffineEtale f).leftOp.op Y) := by
    constructor
    · intro P Q
      obtain ⟨R, _, ⟨p⟩, ⟨q⟩⟩ := presentation_join f P Q
      exact ⟨R, p, q, trivial⟩
    · intro P Q a b
      obtain ⟨R, hR, ⟨p⟩, _⟩ := presentation_join f Q Q
      refine ⟨R, p, CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (Chart.Hom.ext ?_)))⟩
      have e' := (cancel_mono R.hom).mp
        ((CostructuredArrow.w (a ≫ p)).trans (CostructuredArrow.w (b ≫ p)).symm)
      exact congrArg Quiver.Hom.unop e'
  exact IsFiltered.mk

private def zeroIndex : (Chart f)ᵒᵖᵒᵖ ⥤ (Chart f × SimplexCategory)ᵒᵖᵒᵖ :=
  ((𝟭 (Chart f)).prod' ((CategoryTheory.Functor.const _).obj ⦋0⦌)).op.op

local notation "O" => affineEtaleRings X
local notation "V" => CategoryTheory.Functor.leftOp (Chart.toAffineEtale f)
private def quotient : zeroIndex f ⋙ etaleCompletedPD f ⟶ (V).op ⋙ (O) where
  app i := CommRingCat.ofHom (residue f i.unop.unop)
  naturality _ _ g := CommRingCat.hom_ext (residue_change f g.unop.unop)

/-- A cartesian module on the étale basis with its specialization maps. -/
private structure Model where
  M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X)
  cart : FiniteCartesian (affineEtaleRings X) M
  e : ∀ D : Chart f, reduced f N T D ≅ fiber M D.U
  compat : ∀ {C D : Chart f} (g : C ⟶ D) (x : terms f N T C),
    (e D).toLinearEquiv (reduce f N T D
      (((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x)) =
      M.map g.base.op ((e C).toLinearEquiv (reduce f N T C x))

private theorem presentation [Smooth f] : Nonempty (Model f N T) := by
  have : (V).op.Initial := ⟨fun Y => by
    have := presentation_filtered f Y
    exact IsFiltered.isConnected _⟩
  let L := (changeSystem (zeroIndex f) (quotient f)).obj T
  obtain ⟨M,hM,⟨e⟩⟩ := extend_of_trivial (V) (O) L.property (by
    intro Y F _
    have := presentation_filtered f Y
    exact constantDiagram F)
  refine ⟨⟨M,hM,fun D =>
    (PresheafOfModules.evaluation _ (op (op D))).mapIso e.symm,?_⟩⟩
  intro C D g x
  have h := changeSystem_gen (zeroIndex f) (quotient f) T g.op.op x
  exact (congrArg (e.inv.app (op (op D))) h.symm).trans
    (PresheafOfModules.naturality_apply e.inv g.op.op _)

local notation "Z" => zariskiToEtale X

/-- Presentation of an affine open with a specified set of generators. -/
@[expose] public def chart (U : X.AffineZariskiSite) (s : GeneratingSet f ((Z).obj U)) :
    Chart f := ⟨(Z).obj U,s.val,s.property⟩

/-- The reduction map followed by an identification over the chart ring. -/
@[expose] public def evaluate {P : ModuleCat.{u} C.U.left.unop} (e : reduced f N T C ≅ P) :
    terms f N T C →+ P :=
  e.toLinearEquiv.toAddMonoidHom.comp (reduce f N T C)

private theorem eval_smul {P : ModuleCat.{u} C.U.left.unop} (e : reduced f N T C ≅ P)
    (a : etalePDRing f (C,⦋0⦌)) (x : terms f N T C) :
    evaluate f N T C e (mult f N T C 0 a x) =
      residue f C a • evaluate f N T C e x :=
  (congrArg e.toLinearEquiv (reduce_smul f N T C a x)).trans (map_smul _ _ _)

private theorem eval_onto {P : ModuleCat.{u} C.U.left.unop} (e : reduced f N T C ≅ P) :
    Function.Surjective (evaluate f N T C e) := by
  let := (residue f C).toAlgebra
  let L : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
  intro z
  obtain ⟨w,rfl⟩ := e.toLinearEquiv.surjective z
  suffices ∃ x, reduce f N T C x = w from by
    obtain ⟨x,rfl⟩ := this
    exact ⟨x,rfl⟩
  change C.U.left.unop ⊗[etalePDRing f (C,⦋0⦌)] L at w
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨u,hu⟩ := hy
    exact ⟨v+u, (map_add _ _ _).trans (congrArg₂ (· + ·) hv hu)⟩
  | tmul s x =>
    obtain ⟨t,rfl⟩ := residue_surjective f C s
    refine ⟨t • (show L from x), ?_⟩
    have h := TensorProduct.smul_tmul (R := etalePDRing f (C,⦋0⦌))
      t (1 : C.U.left.unop) (show L from x)
    rw [Algebra.smul_def,mul_one] at h
    exact h.symm

variable (E : EtaleMIC f)

/-- The identification before imposing horizontality. -/
public structure Comparison where
  e : ∀ C, reduced f N T C ≅ fiber E.M C.U
  compat : ∀ {C D : Chart f} (g : C ⟶ D) (x : terms f N T C),
    evaluate f N T D (e D) (((Adic.pdDiagram f N).obj T).map
      (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) = E.M.map g.base.op (evaluate f N T C (e C) x)

local notation "Ch" => chart f
/-- The same identification restricted to presentations of affine opens. -/
public structure OnOpens where
  e : ∀ (U : X.AffineZariskiSite) (s : GeneratingSet f ((Z).obj U)),
    reduced f N T (Ch U s) ≅ fiber E.M ((Z).obj U)
  compat : ∀ {U W : X.AffineZariskiSite} {s : GeneratingSet f ((Z).obj U)}
    {t : GeneratingSet f ((Z).obj W)} (_k : W ⟶ U) (g : Ch U s ⟶ Ch W t) (x : terms f N T (Ch U s)),
    evaluate f N T (Ch W t) (e W t) (((Adic.pdDiagram f N).obj T).map
      (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) =
      E.M.map g.base.op (evaluate f N T (Ch U s) (e U s) x)

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Descent from affine opens -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite
open Masullo.PartII.Chapter2
open scoped AlgebraicGeometry TensorProduct
universe u
section Descent
-- Affine open descent, adapted from the private argument in DeRhamUncompleted_Connection.
-- The scalar extension argument in Chapter2/Crystals/CartesianEquivalence.
open ModuleCat
variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

private theorem descent_extend {M M' : PresheafOfModulesOfCommRing.{u} R} (hM : FiniteCartesian R M)
    {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) :
    ∃! χ : M.obj j ⟶ M'.obj j, ∀ x, χ (M.map p x) = M'.map p (ψ x) := by
  let _ := hM.2 p
  have eq (χ : M.obj j ⟶ M'.obj j) : (∀ x, χ (M.map p x) = M'.map p (ψ x)) ↔
      chartPullback R M p ≫ χ =
        (extendScalars (R.map p).hom).map ψ ≫ chartPullback R M' p := by
    constructor
    · intro h
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      have h₁ := chartPullback_one_tmul R M p x
      have h₂ := chartPullback_one_tmul R M' p (ψ x)
      rw [extendRestrictScalarsAdj_unit_app_apply] at h₁ h₂
      exact (congrArg χ h₁).trans ((h x).trans h₂.symm)
    · intro h x
      exact (congrArg χ (chartPullback_one_tmul R M p x).symm).trans
        ((congrArg (fun k => k ((extendRestrictScalarsAdj (R.map p).hom).unit.app _ x)) h).trans
          (chartPullback_one_tmul R M' p (ψ x)))
  refine ⟨inv (chartPullback R M p) ≫ (extendScalars (R.map p).hom).map ψ ≫
    chartPullback R M' p, (eq _).mpr (by rw [IsIso.hom_inv_id_assoc]), fun χ hχ => ?_⟩
  rw [← cancel_epi (chartPullback R M p), IsIso.hom_inv_id_assoc, (eq χ).mp hχ]

variable {X : Scheme.{u}}
local notation "Z" => zariskiToEtale X
local notation "O" => affineEtaleRings X
variable {P Q : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X)}
  {U V W : X.AffineEtale} {B D : X.AffineZariskiSite}

private theorem descent_unique (g h : W ⟶ (Z).obj B) : g = h := by
  have : IsOpenImmersion ((Z).obj B).hom := B.2.isOpenImmersion_fromSpec
  refine MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (Spec.map_injective ((cancel_mono ((Z).obj B).hom).1 ?_)))
  exact (EtaleChart.affineEtale_w g).trans (EtaleChart.affineEtale_w h).symm

private theorem descent_mem (g : W ⟶ (Z).obj B) (x : Spec W.left.unop) :
    W.hom x ∈ B.toOpens := by
  apply B.2.range_fromSpec.le
  exact ⟨Spec.map g.left.unop x,
    congrArg (fun t : Spec W.left.unop ⟶ X => t x) (EtaleChart.affineEtale_w g)⟩

private theorem descent_piece (x : Spec W.left.unop) (hx : W.hom x ∈ B.toOpens) :
    ∃ (V : X.AffineEtale) (i : V ⟶ W), x ∈ Set.range (Spec.map i.left.unop) ∧
      Nonempty (V ⟶ (Z).obj B) := by
  obtain ⟨S, j, hj, hmem, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := W.hom ⁻¹ᵁ B.toOpens) (x := x) hx
  have : Etale W.hom := W.prop
  let V := Scheme.AffineEtale.mk (R := S) (j ≫ W.hom)
  let i : V ⟶ W := MorphismProperty.CostructuredArrow.homMk (op (Spec.preimage j))
    trivial (by change Spec.map (Spec.preimage j) ≫ W.hom = j ≫ W.hom
                rw [Spec.map_preimage])
  have h : Set.range V.hom ⊆ Set.range B.2.fromSpec := by
    rw [B.2.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hsub (Set.mem_range_self y)
  let l := IsOpenImmersion.lift B.2.fromSpec V.hom h
  refine ⟨V, i, ?_, ⟨MorphismProperty.CostructuredArrow.homMk (Spec.preimage l).op trivial
    ((congrArg (· ≫ B.2.fromSpec) (Spec.map_preimage l)).trans
      (IsOpenImmersion.lift_fac _ _ h))⟩⟩
  change x ∈ Set.range (Spec.map (Spec.preimage j))
  rw [Spec.map_preimage]
  exact hmem

private theorem descent_sep
    (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat)) {x y : Q.obj (op W)}
    (h : ∀ p : Spec W.left.unop, ∃ (V : X.AffineEtale) (i : V ⟶ W),
      Q.map i.op x = Q.map i.op y ∧ p ∈ Set.range (Spec.map i.left.unop)) : x = y := by
  let S : Sieve W :=
    { arrows := fun _ i => Q.map i.op x = Q.map i.op y
      downward_closed := by
        intro V U i hi j
        exact (Q.map_comp_apply i.op j.op x).trans
          ((congrArg (Q.map j.op) hi).trans (Q.map_comp_apply i.op j.op y).symm) }
  have hs := (EtaleChart.mem_affineEtale_topology W S).mpr h
  exact (hQ S hs).isSeparatedFor.ext
    (t₁ := x) (t₂ := y) (fun _ _ hi => hi)

private def descent_compat (i : V ⟶ U) (b : P.obj (op U) ⟶ Q.obj (op U))
    (c : P.obj (op V) ⟶ Q.obj (op V)) : Prop :=
  ∀ x, c (P.map i.op x) = Q.map i.op (b x)

private theorem descent_trans {i : V ⟶ U} {j : W ⟶ V}
    {a : P.obj (op U) ⟶ Q.obj (op U)} {b : P.obj (op V) ⟶ Q.obj (op V)}
    {c : P.obj (op W) ⟶ Q.obj (op W)}
    (ha : descent_compat (P := P) (Q := Q) i a b) (hb : descent_compat (P := P) (Q := Q) j b c) :
    descent_compat (P := P) (Q := Q) (j ≫ i) a c :=
  fun x => (congrArg c (P.map_comp_apply i.op j.op x)).trans ((hb _).trans
    ((congrArg (Q.map j.op) (ha x)).trans (Q.map_comp_apply i.op j.op (a x)).symm))

local notation "Res" => PresheafOfModules.pushforward₀OfCommRingCat (Z) (O)

private theorem descent_overlap (hP : FiniteCartesian (O) P)
    (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (b : (Res).obj P ⟶ (Res).obj Q) (g : W ⟶ (Z).obj B) (h : W ⟶ (Z).obj D)
    {a c : P.obj (op W) ⟶ Q.obj (op W)}
    (ha : descent_compat (P := P) (Q := Q) g (b.app (op B)) a) (hc : descent_compat (P := P) (Q := Q) h (b.app (op D)) c) :
    a = c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply descent_sep hQ
  intro p
  obtain ⟨s, t, e, hs⟩ := exists_basicOpen_le_affine_inter B.2 D.2 (W.hom p)
    ⟨descent_mem g p, descent_mem h p⟩
  let T := B.basicOpen s
  let i : T ⟶ B := homOfLE (B.basicOpen_le s)
  let j : T ⟶ D := homOfLE (show T ≤ D from ⟨t, e.symm⟩)
  obtain ⟨V, l, hl, ⟨k⟩⟩ := descent_piece (B := T) p hs
  obtain ⟨d, hd, _⟩ := descent_extend (M' := Q) hP k.op (b.app (op T))
  have agree (Y : X.AffineZariskiSite) (q : T ⟶ Y) (r : W ⟶ (Z).obj Y)
      (w : P.obj (op W) ⟶ Q.obj (op W)) (hw : descent_compat (P := P) (Q := Q) r (b.app (op Y)) w) :
      descent_compat (P := P) (Q := Q) l w d := by
    obtain ⟨w', hw', _⟩ := descent_extend (M' := Q) hP l.op w
    have hn : descent_compat (P := P) (Q := Q) ((Z).map q) (b.app (op Y)) (b.app (op T)) :=
      fun y => PresheafOfModules.naturality_apply b q.op y
    have he : w' = d := by
      apply (descent_extend (M' := Q) hP (l ≫ r).op (b.app (op Y))).unique
        (descent_trans (j := l) hw hw')
      rw [descent_unique (l ≫ r) (k ≫ (Z).map q)]
      exact descent_trans (j := k) hn hd
    exact he ▸ hw'
  exact ⟨V, l, ((agree B i g a ha) x).symm.trans ((agree D j h c hc) x), hl⟩

private def descent_over (V : X.AffineEtale) : Prop :=
  ∃ B : X.AffineZariskiSite, Nonempty (V ⟶ (Z).obj B)

private def descent_sieve (W : X.AffineEtale) : Sieve W where
  arrows V _ := descent_over V
  downward_closed := by
    rintro V U _ ⟨B, ⟨g⟩⟩ i
    exact ⟨B, ⟨i ≫ g⟩⟩

private theorem descent_cover (W : X.AffineEtale) :
    descent_sieve W ∈ Scheme.AffineEtale.topology X W := by
  apply (EtaleChart.mem_affineEtale_topology _ _).mpr
  intro x
  obtain ⟨B, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (W.hom x)))
  obtain ⟨V, i, hi, g⟩ := descent_piece (B := B) x hx
  exact ⟨V, i, ⟨B, g⟩, hi⟩

private theorem descent_glue (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (a : ∀ V : X.AffineEtale, descent_over V → (P.obj (op V) ⟶ Q.obj (op V)))
    (ha : ∀ {U V : X.AffineEtale} (i : V ⟶ U) hu hv, descent_compat (P := P) (Q := Q) i (a U hu) (a V hv))
    (W : X.AffineEtale) (x : P.obj (op W)) :
    ∃! y : Q.obj (op W), ∀ (V : X.AffineEtale) (i : V ⟶ W) (hv : descent_over V),
      Q.map i.op y = a V hv (P.map i.op x) := by
  let S := descent_sieve W
  let t : Presieve.FamilyOfElements (Q.presheaf ⋙ forget AddCommGrpCat) (S : Presieve W) :=
    fun V i hv => a V hv (P.map i.op x)
  have ht : t.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro V U i j h
    exact (congrArg (a U (S.downward_closed h j)) (P.map_comp_apply i.op j.op x)).trans
      (ha j h (S.downward_closed h j) _)
  exact hQ S (descent_cover W) t ht

private theorem descent_morphism (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (a : ∀ V : X.AffineEtale, descent_over V → (P.obj (op V) ⟶ Q.obj (op V)))
    (ha : ∀ {U V : X.AffineEtale} (i : V ⟶ U) hu hv, descent_compat (P := P) (Q := Q) i (a U hu) (a V hv)) :
    ∃! b : P ⟶ Q, ∀ (V : X.AffineEtale) (hv : descent_over V), b.app (op V) = a V hv := by
  let e := descent_glue hQ a ha
  let t (W : X.AffineEtale) x := (e W x).choose
  have ht (W : X.AffineEtale) x V (i : V ⟶ W) hv :
      Q.map i.op (t W x) = a V hv (P.map i.op x) := (e W x).choose_spec.1 V i hv
  let c (W : X.AffineEtale) : P.obj (op W) ⟶ Q.obj (op W) := ModuleCat.ofHom
    { toFun := t W
      map_add' := by
        intro x y
        symm
        apply (e W (x+y)).choose_spec.2
        intro V i hv
        exact (map_add (Q.map i.op).hom _ _).trans
          ((congrArg₂ (· + ·) (ht W x V i hv) (ht W y V i hv)).trans
            ((map_add (a V hv).hom _ _).symm.trans
              (congrArg (a V hv) (map_add (P.map i.op).hom x y).symm)))
      map_smul' := by
        intro r x
        rw [RingHom.id_apply]
        symm
        apply (e W (r • x)).choose_spec.2
        intro V i hv
        exact (Q.map_smul i.op r _).trans
          ((congrArg (fun z : Q.obj (op V) => ((O).map i.op r) • z) (ht W x V i hv)).trans
            (((a V hv).hom.map_smul _ _).symm.trans
              (congrArg (a V hv) (P.map_smul i.op r x).symm))) }
  have hn {W V : X.AffineEtale} (g : V ⟶ W) : descent_compat (P := P) (Q := Q) g (c W) (c V) := by
    intro x
    symm
    apply (e V (P.map g.op x)).choose_spec.2
    intro U i hu
    exact (Q.map_comp_apply g.op i.op _).symm.trans
      ((ht W x U (i ≫ g) hu).trans (congrArg (a U hu) (P.map_comp_apply g.op i.op x)))
  refine ⟨{ app := fun W => c W.unop
            naturality := fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext (hn g.unop)) }, ?_, ?_⟩
  · intro V hv
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    symm
    exact (e V x).choose_spec.2 _ (fun _ i hi => (ha i hv hi x).symm)
  · intro b hb
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (e W.unop x).choose_spec.2
    intro V i hv
    exact (PresheafOfModules.naturality_apply b i.op x).symm.trans
      (congrArg (fun k => k (P.map i.op x)) (hb V hv))

-- Restriction of finite cartesian modules to affine opens is fully faithful.
private theorem jet_extendToSheaf (hP : FiniteCartesian (O) P)
    (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (b : (Res).obj P ⟶ (Res).obj Q) : ∃! c : P ⟶ Q, (Res).map c = b := by
  have ext (V : X.AffineEtale) (hv : descent_over V) :
      ∃ a : P.obj (op V) ⟶ Q.obj (op V),
        ∀ (B : X.AffineZariskiSite) (g : V ⟶ (Z).obj B), descent_compat (P := P) (Q := Q) g (b.app (op B)) a := by
    obtain ⟨D, ⟨h⟩⟩ := hv
    obtain ⟨c, hc, _⟩ := descent_extend (M' := Q) hP h.op (b.app (op D))
    refine ⟨c, fun B g => ?_⟩
    obtain ⟨a, ha, _⟩ := descent_extend (M' := Q) hP g.op (b.app (op B))
    rw [descent_overlap hP hQ b h g (a := c) (c := a) hc ha]
    exact ha
  choose a ha using ext
  have hn {U V : X.AffineEtale} (i : V ⟶ U) hu hv :
      descent_compat (P := P) (Q := Q) i (a U hu) (a V hv) := by
    obtain ⟨B, ⟨g⟩⟩ := hu
    obtain ⟨c, hc, _⟩ := descent_extend (M' := Q) hP i.op (a U ⟨B, ⟨g⟩⟩)
    have he : c = a V hv := (descent_extend (M' := Q) hP (i ≫ g).op (b.app (op B))).unique
      (descent_trans (j := i) (ha U ⟨B, ⟨g⟩⟩ B g) hc) (ha V hv B _)
    exact he ▸ hc
  obtain ⟨c, hc, huniq⟩ := descent_morphism hQ a hn
  refine ⟨c, ?_, fun d hd => huniq d ?_⟩
  · apply PresheafOfModules.hom_ext
    intro U
    let W := (Z).obj U.unop
    have hw : descent_over W := ⟨U.unop, ⟨𝟙 _⟩⟩
    change c.app (op W) = b.app U
    rw [hc W hw]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hy := ha W hw U.unop (𝟙 W) x
    rw [op_id, P.map_id_apply, Q.map_id_apply] at hy
    exact hy
  · intro V hv
    obtain ⟨B, ⟨g⟩⟩ := hv
    subst b
    exact (descent_extend (M' := Q) hP g.op (d.app (op ((Z).obj B)))).unique
      (fun x => PresheafOfModules.naturality_apply d g.op x) (ha V ⟨B, ⟨g⟩⟩ B g)

private theorem jet_sheaf (hP : FiniteCartesian (O) P) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology X) (P.presheaf ⋙ forget AddCommGrpCat) :=
  fun _ S hS => projective_sheafFor P hP S (affineEtaleRings_isSheaf X S hS)

private theorem descent_restriction (hP : FiniteCartesian (O) P) (hQ : FiniteCartesian (O) Q)
    (b : (Res).obj P ⟶ (Res).obj Q) : ∃! c : P ⟶ Q, (Res).map c = b :=
  jet_extendToSheaf hP (jet_sheaf hQ) b

end Descent

open CompletionBridge SimplexCategory
open scoped Simplicial Classical
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable (T : EtaleStratified N f) (C : Chart f)
variable (E : EtaleMIC f)
local notation "Zar" => zariskiToEtale X
local notation "O" => affineEtaleRings X
local notation "Res" => PresheafOfModules.pushforward₀OfCommRingCat (Zar) (O)
local notation "Ch" => chart f

section
variable {f N T E} (M : Model f N T) (Q : OnOpens f N T E)

private def atOpen (U : X.AffineZariskiSite) (s : GeneratingSet f ((Zar).obj U)) :
    fiber M.M ((Zar).obj U) ≅ fiber E.M ((Zar).obj U) :=
  (M.e (Ch U s)).symm ≪≫ Q.e U s

private theorem atOpen_eval (U : X.AffineZariskiSite) (s : GeneratingSet f ((Zar).obj U))
    (x : terms f N T (Ch U s)) :
    (atOpen M Q U s).hom (evaluate f N T (Ch U s) (M.e _) x) =
      evaluate f N T (Ch U s) (Q.e U s) x := by
  exact congrArg (Q.e U s).toLinearEquiv (ConcreteCategory.congr_hom (M.e (Ch U s)).hom_inv_id
    (reduce f N T (Ch U s) x))

private theorem atOpen_step {U W : X.AffineZariskiSite}
    {s : GeneratingSet f ((Zar).obj U)} {t : GeneratingSet f ((Zar).obj W)}
    (k : W ⟶ U) (g : Ch U s ⟶ Ch W t) (x : fiber M.M ((Zar).obj U)) :
    (atOpen M Q W t).hom (M.M.map g.base.op x) = E.M.map g.base.op ((atOpen M Q U s).hom x) := by
  obtain ⟨x,rfl⟩ := eval_onto f N T (Ch U s) (M.e _) x
  exact (congrArg (atOpen M Q W t).hom (M.compat g x).symm).trans
    ((atOpen_eval M Q W t _).trans ((Q.compat k g x).trans
      (congrArg (E.M.map g.base.op) (atOpen_eval M Q U s x).symm)))

private theorem atOpen_independent [Smooth f] (U : X.AffineZariskiSite)
    (s t : GeneratingSet f ((Zar).obj U)) :
    atOpen M Q U s = atOpen M Q U t := by
  have := generatingSet_isFiltered (f := f) ((Zar).obj U)
  have aux {s t : GeneratingSet f ((Zar).obj U)} (g : s ⟶ t) :
      atOpen M Q U s = atOpen M Q U t := by
    apply Iso.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := atOpen_step M Q (s := s) (t := t) (𝟙 U) ((GeneratingSet.toChart _).map g) x
    change (atOpen M Q U t).hom (M.M.map (𝟙 (op ((Zar).obj U))) x) =
      E.M.map (𝟙 (op ((Zar).obj U))) ((atOpen M Q U s).hom x) at h
    exact (E.M.map_id_apply (op ((Zar).obj U)) _).symm.trans (h.symm.trans
      (congrArg (atOpen M Q U t).hom (M.M.map_id_apply (op ((Zar).obj U)) x)))
  exact (aux (IsFiltered.leftToMax s t)).trans (aux (IsFiltered.rightToMax s t)).symm

private theorem atOpen_natural [Smooth f] {U W : X.AffineZariskiSite}
    (s : GeneratingSet f ((Zar).obj U)) (t : GeneratingSet f ((Zar).obj W))
    (g : W ⟶ U) (x : fiber M.M ((Zar).obj U)) :
    (atOpen M Q W t).hom (M.M.map ((Zar).map g).op x) =
      E.M.map ((Zar).map g).op ((atOpen M Q U s).hom x) := by
  let V := t.val ∪ s.val.image ((Zar).map g).left.unop
  let m : t.val → V := fun v => ⟨v.val,Finset.mem_union_left _ v.property⟩
  have h : Function.Surjective (MvPolynomial.eval₂Hom (chartScalars f ((Zar).obj W))
      (Subtype.val : V → _)) := by
    intro y
    obtain ⟨z,hz⟩ := t.property y
    exact ⟨MvPolynomial.rename m z,(MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz⟩
  let a : GeneratingSet f ((Zar).obj W) := ⟨V,h⟩
  let u : Ch U s ⟶ Ch W a := ⟨(Zar).map g,
    fun _ hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
  rw [atOpen_independent M Q W t a]
  exact atOpen_step M Q g u x

private theorem extend_iso [Smooth f] :
    ∃ a : M.M ≅ E.M, ∀ U s (x : terms f N T (Ch U s)),
      a.hom.app (op ((Zar).obj U)) (evaluate f N T (Ch U s) (M.e _) x) =
        evaluate f N T (Ch U s) (Q.e U s) x := by
  let s := fun U => (generatingSet_isFiltered (f := f) ((Zar).obj U)).nonempty.some
  let b : (Res).obj M.M ≅ (Res).obj E.M :=
    PresheafOfModules.isoMk (fun U => atOpen M Q U.unop (s U.unop))
      (fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext (atOpen_natural M Q _ _ g.unop)))
  obtain ⟨c,hc,_⟩ := descent_restriction M.cart E.cart b.hom
  obtain ⟨d,hd,_⟩ := descent_restriction E.cart M.cart b.inv
  have l : c ≫ d = 𝟙 _ := (descent_restriction M.cart M.cart ((Res).map (𝟙 M.M))).unique
    (by rw [CategoryTheory.Functor.map_comp,hc,hd,b.hom_inv_id,CategoryTheory.Functor.map_id]) rfl
  have r : d ≫ c = 𝟙 _ := (descent_restriction E.cart E.cart ((Res).map (𝟙 E.M))).unique
    (by rw [CategoryTheory.Functor.map_comp,hc,hd,b.inv_hom_id,CategoryTheory.Functor.map_id]) rfl
  refine ⟨⟨c,d,l,r⟩,fun U t x => ?_⟩
  have he : c.app (op ((Zar).obj U)) = (atOpen M Q U (s U)).hom :=
    congrArg (fun z => z.app (op U)) hc
  exact (ConcreteCategory.congr_hom he _).trans
    ((ConcreteCategory.congr_hom (congrArg Iso.hom (atOpen_independent M Q U (s U) t)) _).trans
      (atOpen_eval M Q U t x))

end

public theorem glue [Smooth f] (Q : OnOpens f N T E) :
    ∃ L : Comparison f N T E, ∀ U s (x : terms f N T (Ch U s)),
      evaluate f N T (Ch U s) (L.e _) x = evaluate f N T (Ch U s) (Q.e U s) x := by
  obtain ⟨M⟩ := presentation f N T
  obtain ⟨a,ha⟩ := extend_iso M Q
  refine ⟨⟨fun C => M.e C ≪≫ (PresheafOfModules.evaluation _ (op C.U)).mapIso a, ?_⟩,ha⟩
  intro C D g x
  exact (congrArg (a.hom.app (op D.U)) (M.compat g x)).trans
    (PresheafOfModules.naturality_apply a.hom g.base.op _)

section
variable (W : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))
  (d : ∀ C : Chart f, terms f N T C →+ fiber W C.U)

private theorem restrict_zero {C D : Chart f} (g : C ⟶ D)
    (hm : ∀ (a : etalePDRing f (D,⦋0⦌)) x,
      d D (mult f N T D 0 a x) = residue f D a • d D x)
    (h : ∀ x : terms f N T C, d D (((Adic.pdDiagram f N).obj T).map
      (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) = 0) :
    ∀ x, d D x = 0 := by
  let t := CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)
  let := (subst f g (𝟙 ⦋0⦌)).toAlgebra
  let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
  let Q : ModuleCat.{u} (etalePDRing f (D,⦋0⦌)) := T.obj.obj (op (op (D,⦋0⦌)))
  have hT := T.property.2 t.op.op
  rw [chartPullback_eq] at hT
  obtain ⟨e,he⟩ := DiagonalChart.scalar_extension_tmul (subst f g (𝟙 ⦋0⦌))
    (P := P) (Q := Q) (T.obj.map t.op.op) hT
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add]
    exact (map_add (d D) _ _).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))
  | tmul a x =>
    rw [he]
    exact (hm a _).trans ((congrArg (fun y : fiber W D.U => residue f D a • y)
      (h x)).trans (smul_zero _))

/-- A natural semilinear map on all presentations vanishes as soon as it
vanishes on affine opens. Use joint refinements on the inverse images of
the opens, and the cartesian property to test on generators. -/
private theorem detect [Smooth f] (hW : FiniteCartesian (O) W)
    (hm : ∀ C (a : etalePDRing f (C,⦋0⦌)) x,
      d C (mult f N T C 0 a x) = residue f C a • d C x)
    (hn : ∀ {C D : Chart f} (g : C ⟶ D) (x : terms f N T C),
      d D (((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) =
        W.map g.base.op (d C x))
    (ho : ∀ U s x, d (Ch U s) x = 0) (C : Chart f) (x : terms f N T C) :
    d C x = 0 := by
  apply descent_sep (W := C.U) (jet_sheaf hW)
  intro p
  obtain ⟨B,hB⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (C.U.hom p)))
  obtain ⟨V,i,hi,⟨j⟩⟩ := descent_piece (B := B) p hB
  obtain ⟨s⟩ := (generatingSet_isFiltered (f := f) ((Zar).obj B)).nonempty
  obtain ⟨t⟩ := (generatingSet_isFiltered (f := f) V).nonempty
  let L := t.val ∪ (C.V.image i.left.unop ∪ s.val.image j.left.unop)
  have hL : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f V) (Subtype.val : L → V.left.unop)) := by
    intro y
    obtain ⟨z,rfl⟩ := t.property y
    refine ⟨MvPolynomial.rename (fun v : t.val => (⟨v.val, Finset.mem_union_left _ v.2⟩ : L)) z, ?_⟩
    exact MvPolynomial.eval₂Hom_rename _ _ _ _
  let D : Chart f := ⟨V,L,hL⟩
  let u : C ⟶ D := ⟨i,fun _ hv => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))⟩
  let v : Ch B s ⟶ D := ⟨j,fun _ hv => Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩
  have hd := restrict_zero f N T W d v (hm D) (fun z =>
    (hn v z).trans ((congrArg (W.map j.op) (ho B s z)).trans (map_zero _)))
  exact ⟨V,i,(hn u x).symm.trans ((hd _).trans (map_zero _).symm),hi⟩
end

section
variable {f N T E} {T' : EtaleStratified N f} {E' : EtaleMIC f}
  (L : Comparison f N T E) (L' : Comparison f N T' E')
  (b : T ⟶ T') (c : E.M ⟶ E'.M)
local notation "r" C:arg => evaluate f N T C (L.e C)
local notation "r'" C:arg => evaluate f N T' C (L'.e C)
local notation "m" C:arg => NatTrans.app (CategoryTheory.Functor.map (Adic.pdDiagram f N) b) (C,⦋0⦌)

private def difference (C : Chart f) : terms f N T C →+ fiber E'.M C.U :=
  let l : terms f N T C →+ fiber E'.M C.U := (r' C).comp (m C).hom.toAddMonoidHom
  let k : terms f N T C →+ fiber E'.M C.U := (c.app (op C.U)).hom.toAddMonoidHom.comp (r C)
  l - k

private theorem difference_smul (C : Chart f) (a : etalePDRing f (C,⦋0⦌)) (x : terms f N T C) :
    difference L L' b c C (mult f N T C 0 a x) =
      residue f C a • difference L L' b c C x := by
  have h : (m C) (mult f N T C 0 a x) = mult f N T' C 0 a ((m C) x) :=
    map_smul (b.hom.app (op (op (C,⦋0⦌)))).hom (show (etaleCompletedPD f).obj (op (op (C,⦋0⦌))) from a)
      (show T.obj.obj (op (op (C,⦋0⦌))) from x)
  refine Eq.trans ?_ (smul_sub _ _ _).symm
  exact congrArg₂ (fun u v : fiber E'.M C.U => u - v)
    ((congrArg (r' C) h).trans (eval_smul f N T' C (L'.e C) _ _))
    ((congrArg (c.app (op C.U)) (eval_smul f N T C (L.e C) a x)).trans
      (map_smul (c.app (op C.U)).hom _ _))

private theorem difference_natural {C D : Chart f} (g : C ⟶ D) (x : terms f N T C) :
    difference L L' b c D (((Adic.pdDiagram f N).obj T).map
      (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) =
      E'.M.map g.base.op (difference L L' b c C x) := by
  let u := CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)
  have h := ConcreteCategory.congr_hom (((Adic.pdDiagram f N).map b).naturality u) x
  exact (congrArg₂ (fun u v : fiber E'.M D.U => u - v) ((congrArg (r' D) h).trans (L'.compat g _))
    ((congrArg (c.app (op D.U)) (L.compat g x)).trans
      (PresheafOfModules.naturality_apply c g.base.op _))).trans (map_sub _ _ _).symm

public theorem natural [Smooth f]
    (h : ∀ U s (x : terms f N T (Ch U s)),
      (r' (Ch U s)) ((m (Ch U s)) x) = c.app (op ((Zar).obj U)) ((r (Ch U s)) x))
    (C : Chart f) (x : terms f N T C) :
    (r' C) ((m C) x) = c.app (op C.U) ((r C) x) :=
  sub_eq_zero.mp (detect f N T E'.M (difference L L' b c) E'.cart (difference_smul L L' b c)
    (difference_natural L L' b c) (fun U s x => sub_eq_zero.mpr (h U s x)) C x)
end

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Descent of the connection formula -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite
open Masullo.PartII.Chapter2
open scoped AlgebraicGeometry TensorProduct
universe u
section OneForms
open KaehlerDifferential
open scoped MonoidalCategory
open CompletionBridge
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)

local notation "A₀" => A ⧸ G.I

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  {M V P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  [AddCommGroup P]

-- Scalars in the spanning set of forms may be absorbed in the coefficient.
private theorem tensor_ext {ι : Type u} (s : ι → V)
    (hs : Submodule.span R (Set.range s) = ⊤)
    (g h : M ⊗[R] V →+ P)
    (he : ∀ x i, g (x ⊗ₜ[R] s i) = h (x ⊗ₜ[R] s i)) : g = h := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m v =>
    have hv : v ∈ Submodule.span R (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction generalizing m with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact he m i
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | smul a v _ hv => rw [← TensorProduct.smul_tmul, hv]

local notation "O" => affineEtaleRings X

-- Pull back ordinary relative forms before tensoring with the coefficient.
private def forms_forms (U : X.AffineEtale) : ModuleCat.{u} U.left.unop :=
  letI := (chartScalars f U).toAlgebra
  ModuleCat.of U.left.unop Ω[U.left.unop⁄A₀]

private def forms_pull {U V : X.AffineEtale} (g : V ⟶ U) :
    forms_forms f U ⟶ (ModuleCat.restrictScalars g.left.unop.hom).obj (forms_forms f V) :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f V).toAlgebra
  letI := g.left.unop.hom.toAlgebra
  letI : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  let l := KaehlerDifferential.map A₀ A₀ U.left.unop V.left.unop
  ConcreteCategory.ofHom (C := ModuleCat.{u} U.left.unop) (X := forms_forms f U)
    (Y := (ModuleCat.restrictScalars g.left.unop.hom).obj (forms_forms f V))
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun a x =>
        (l.map_smul a x).trans (algebraMap_smul V.left.unop a (l x)).symm }

private def forms_exact (U : X.AffineEtale) (t : U.left.unop) : forms_forms f U :=
  letI := (chartScalars f U).toAlgebra
  D A₀ U.left.unop t

private theorem forms_pull_exact {U V : X.AffineEtale} (g : V ⟶ U)
    (t : U.left.unop) :
    forms_pull f g (forms_exact f U t) = forms_exact f V (g.left.unop t) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  let := g.left.unop.hom.toAlgebra
  have : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  exact map_D A₀ A₀ U.left.unop V.left.unop t

private theorem forms_forms_ext (U : X.AffineEtale)
    {P : ModuleCat.{u} U.left.unop} (a b : forms_forms f U ⟶ P)
    (h : ∀ t : U.left.unop, a (forms_exact f U t) = b (forms_exact f U t)) :
    a = b := by
  let := (chartScalars f U).toAlgebra
  apply ModuleCat.hom_ext
  exact LinearMap.ext_on (span_range_derivation A₀ U.left.unop) (by rintro _ ⟨t, rfl⟩; exact h t)

private def forms_omega : PresheafOfModulesOfCommRing.{u} O :=
  PresheafOfModulesOfCommRing.mk (R := O) (fun U => forms_forms f U.unop)
    (fun g => forms_pull f g.unop)
    (fun U => forms_forms_ext f U.unop _ _ (fun t => forms_pull_exact f (𝟙 U.unop) t))
    (fun {U _ _} g h => forms_forms_ext f U.unop _ _ (fun t =>
      (forms_pull_exact f (h.unop ≫ g.unop) t).trans
        ((congrArg (forms_pull f h.unop) (forms_pull_exact f g.unop t)).trans
          (forms_pull_exact f h.unop _)).symm))

private theorem forms_cart [Smooth f] : FiniteCartesian (O) (forms_omega f) := by
  refine ⟨fun U => ?_, fun {U V} g => ?_⟩
  · let := (chartScalars f U.unop).toAlgebra
    have : Algebra.Smooth A₀ U.unop.left.unop := etaleAlgebra_smooth f U.unop
    have hp : Module.Projective U.unop.left.unop Ω[U.unop.left.unop⁄A₀] :=
      Algebra.FormallySmooth.projective_kaehlerDifferential
    exact ⟨inferInstanceAs (Module.Finite U.unop.left.unop Ω[U.unop.left.unop⁄A₀]), hp⟩
  · let := (chartScalars f U.unop).toAlgebra
    let := (chartScalars f V.unop).toAlgebra
    let := g.unop.left.unop.hom.toAlgebra
    have : IsScalarTower A₀ U.unop.left.unop V.unop.left.unop :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (RingHom.congr_fun (chartScalars_comp f g.unop) a).symm
    have h : Etale ((Scheme.AffineEtale.Spec X).map g.unop).left := inferInstance
    have he : g.unop.left.unop.hom.Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.unop.left.unop)).mp h
    have := he.toAlgebra
    have hb := isBaseChange_of_formallyEtale A₀ U.unop.left.unop V.unop.left.unop
    let e : (ModuleCat.extendScalars ((O).map g).hom).obj ((forms_omega f).obj U) ≅
        (forms_omega f).obj V := hb.equiv.toModuleIso
    have eq : chartPullback (O) (forms_omega f) g = e.hom := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      have hx := chartPullback_one_tmul (O) (forms_omega f) g x
      rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hx
      exact hx.trans ((hb.equiv_tmul 1 x).trans (one_smul _ _)).symm
    rw [eq]
    infer_instance

variable {f}
private def forms_res (L : EtaleMIC f) {U V : X.AffineEtale} (g : V ⟶ U) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    fiber L.M U ⊗[U.left.unop] Ω[U.left.unop⁄A₀] →+
      fiber L.M V ⊗[V.left.unop] Ω[V.left.unop⁄A₀] :=
  ((L.M ⊗ forms_omega f).map g.op).hom.toAddMonoidHom

private theorem forms_res_exact (L : EtaleMIC f) {U V : X.AffineEtale} (g : V ⟶ U)
    (v : fiber L.M U) (t : U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    forms_res L g (v ⊗ₜ[U.left.unop] D A₀ U.left.unop t) =
      (show fiber L.M V from L.M.map g.op v) ⊗ₜ[V.left.unop] D A₀ V.left.unop (g.left.unop t) := by
  let := (chartScalars f V).toAlgebra
  exact congrArg (fun w : forms_forms f V =>
    (show fiber L.M V from L.M.map g.op v) ⊗ₜ[V.left.unop]
      (show Ω[V.left.unop⁄A₀] from w)) (forms_pull_exact f g t)

private theorem forms_res_D (L : EtaleMIC f) {U V : X.AffineEtale} (g : V ⟶ U)
    (v : fiber L.M U) :
    forms_res L g (L.D U v) = L.D V (L.M.map g.op v) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  obtain ⟨e, he, hn⟩ := L.natural g
  have h : forms_res L g = e :=
    tensor_ext _ (span_range_derivation A₀ U.left.unop) _ _
      (fun m t => (forms_res_exact L g m t).trans (he m t).symm)
  exact (DFunLike.congr_fun h _).trans (hn v)

end OneForms

open CompletionBridge SimplexCategory
open scoped MonoidalCategory Simplicial Classical
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
local notation "R₀" => A ⧸ G.I
variable (T : EtaleStratified N f) (C : Chart f)

local notation "F" => CategoryTheory.Functor.obj (Adic.pdDiagram f N) T
local notation "changeAt" g:arg n:arg => CategoryTheory.Prod.mkHom g (𝟙 (SimplexCategory.mk n))
local notation "pull" C:arg => CategoryTheory.Prod.mkHom (𝟙 C) (δ (1 : Fin 2))
local notation "collapse" C:arg => CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin 1))

private theorem square {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D) (θ : a ⟶ b)
    (x : (F).obj (C,a)) :
    (F).map (CategoryTheory.Prod.mkHom (𝟙 D) θ)
      ((F).map (CategoryTheory.Prod.mkHom g (𝟙 a)) x) =
    (F).map (CategoryTheory.Prod.mkHom g (𝟙 b))
      ((F).map (CategoryTheory.Prod.mkHom (𝟙 C) θ) x) := by
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  exact ConcreteCategory.congr_hom (congrArg (F).map
    (Prod.ext ((Category.comp_id g).trans (Category.id_comp g).symm)
      ((Category.id_comp θ).trans (Category.comp_id θ).symm))) x

private theorem chain {C D : Chart f} (g : C ⟶ D) (j : D.V) (x : terms f N T C) :
    connection f N T D j ((F).map (changeAt g 0) x) = ∑ i : C.V,
      @ite _ (labels f g i = j) (Classical.propDecidable _)
        (show terms f N T D from (F).map (changeAt g 0) (connection f N T C i x)) 0 := by
  let θ := 𝟙 ⦋0+1⦌
  have h := transport f N (T:=T) (S:=T) g θ (fun _ => Iff.rfl)
    ((F).map (changeAt g 1)) ((F).map (changeAt g 0))
    (transportChart f N T g θ (𝟙 ⦋0⦌) ((Category.comp_id _).trans (Category.id_comp _).symm))
    j ((F).map (pull C) x)
  refine (congrArg ((F).map (collapse D)) ((congrArg (partials f N T D 0 j)
    (square f N T g (δ (1 : Fin 2)) x)).trans h)).trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact square f N T g (σ (0 : Fin 1)) _
  · exact map_zero _

variable {f N T} {E : EtaleMIC f} (L : Comparison f N T E)
local notation "r" C:arg => evaluate f N T C (L.e C)
local notation "W" => E.M ⊗ forms_omega f
open KaehlerDifferential

private def form (C : Chart f) :
    letI := (chartScalars f C.U).toAlgebra
    terms f N T C →+ fiber E.M C.U ⊗[C.U.left.unop] Ω[C.U.left.unop⁄R₀] := by
  let := (chartScalars f C.U).toAlgebra
  refine AddMonoidHom.mk' (fun x => ∑ i : C.V,
    (r C) (connection f N T C i x) ⊗ₜ[C.U.left.unop] D R₀ C.U.left.unop i.val) ?_
  intro x y
  simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib]

private theorem form_apply (C : Chart f) (x : terms f N T C) :
    letI := (chartScalars f C.U).toAlgebra
    form L C x = ∑ i : C.V,
      (r C) (connection f N T C i x) ⊗ₜ[C.U.left.unop] D R₀ C.U.left.unop i.val := rfl

private theorem form_res {C Y : Chart f} (g : C ⟶ Y) (x : terms f N T C) :
    forms_res E g.base (form L C x) = form L Y ((F).map (changeAt g 0) x) := by
  let := (chartScalars f C.U).toAlgebra
  let := (chartScalars f Y.U).toAlgebra
  rw [form_apply,form_apply L Y ((F).map (changeAt g 0) x),map_sum]
  simp only [chain,map_sum,TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (labels f g i)]
  · have hv : @ite (terms f N T Y) (labels f g i = labels f g i) (Classical.propDecidable _)
        ((F).map (changeAt g 0) (connection f N T C i x)) 0 =
          (F).map (changeAt g 0) (connection f N T C i x) := ite_eq_left rfl
    exact (forms_res_exact E g.base ((r C) (connection f N T C i x)) i.val).trans
      (congrArg (fun z : fiber E.M Y.U => z ⊗ₜ[Y.U.left.unop] D R₀ Y.U.left.unop (labels f g i).val)
        ((congrArg (r Y) hv).trans (L.compat g _)).symm)
  · intro j _ h
    have hv : @ite (terms f N T Y) (labels f g i = j) (Classical.propDecidable _)
        ((F).map (changeAt g 0) (connection f N T C i x)) 0 = 0 := ite_eq_right (Ne.symm h)
    exact (congrArg (fun z : fiber E.M Y.U => z ⊗ₜ[Y.U.left.unop] D R₀ Y.U.left.unop j.val)
      ((congrArg (r Y) hv).trans (map_zero _))).trans (TensorProduct.zero_tmul _ _)
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem form_mul (C : Chart f) (a : etalePDRing f (C,⦋0⦌)) (x : terms f N T C) :
    letI := (chartScalars f C.U).toAlgebra
    form L C (mult f N T C 0 a x) = residue f C a • form L C x +
      ((r C) x ⊗ₜ[C.U.left.unop] D R₀ C.U.left.unop (residue f C a)) := by
  let := (chartScalars f C.U).toAlgebra
  rw [form_apply L C (mult f N T C 0 a x),form_apply L C x,residue_d,
    TensorProduct.tmul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hv : (r C) (connection f N T C i (mult f N T C 0 a x)) =
      residue f C (deriv f C 0 i a) • (r C) x +
        residue f C a • (r C) (connection f N T C i x) :=
    (congrArg (r C) (leibniz f N T C i a x)).trans
      ((map_add (r C) _ _).trans (congrArg₂ (· + ·)
        (eval_smul f N T C (L.e C) _ _) (eval_smul f N T C (L.e C) _ _)))
  rw [hv,TensorProduct.add_tmul,add_comm,TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul]

private def defect (C : Chart f) : terms f N T C →+ fiber (W) C.U :=
  letI := (chartScalars f C.U).toAlgebra
  ((E.D C.U).toAddMonoidHom.comp (r C)) - form L C

private theorem defect_mul (C : Chart f) (a : etalePDRing f (C,⦋0⦌)) (x : terms f N T C) :
    defect L C (mult f N T C 0 a x) = residue f C a • defect L C x := by
  let := (chartScalars f C.U).toAlgebra
  change E.D C.U ((r C) (mult f N T C 0 a x)) - form L C (mult f N T C 0 a x) =
    residue f C a • (E.D C.U ((r C) x) - form L C x)
  rw [eval_smul f N T C (L.e C) a x,(E.D C.U).leibniz,
    form_mul L C a x,add_sub_add_right_eq_sub,smul_sub]

private theorem defect_natural {C Y : Chart f} (g : C ⟶ Y) (x : terms f N T C) :
    defect L Y ((F).map (changeAt g 0) x) = (W).map g.base.op (defect L C x) := by
  let := (chartScalars f C.U).toAlgebra
  let := (chartScalars f Y.U).toAlgebra
  refine Eq.trans ?_ (map_sub (forms_res E g.base) (E.D C.U ((r C) x)) (form L C x)).symm
  exact congrArg₂ (· - ·) ((congrArg (E.D Y.U) (L.compat g x)).trans
    (forms_res_D E g.base _).symm) (form_res L g x).symm

local notation "Ch" => chart f

/-- Horizontality tested on the presentations of affine opens. -/
@[expose] public def Horizontal (Q : OnOpens f N T E) : Prop :=
  ∀ U s, let C := Ch U s
    letI := (chartScalars f C.U).toAlgebra
    let a : terms f N T C →+ fiber E.M C.U := evaluate f N T C (Q.e U s)
    ∀ x, E.D C.U (a x) =
      ∑ i : C.V, a (connection f N T C i x) ⊗ₜ[C.U.left.unop] D R₀ C.U.left.unop i.val

/-- The horizontal square is linear after subtracting the Leibniz terms.
It therefore suffices to check it over affine opens. -/
public theorem fibre [Smooth f] (Q : OnOpens f N T E)
    (h : ∀ U s (x : terms f N T (Ch U s)),
      (r (Ch U s)) x = evaluate f N T (Ch U s) (Q.e U s) x) (hq : Horizontal Q) (C : Chart f) :
    ∃ q : Fibre f N T C E, q.r = (r C) := by
  have hz : ∀ U s x, defect L (Ch U s) x = 0 := by
    intro U s x
    let := (chartScalars f (Ch U s).U).toAlgebra
    apply sub_eq_zero.mpr
    exact ((congrArg (E.D (Ch U s).U) (h U s x)).trans (hq U s x)).trans
      (Finset.sum_congr rfl fun i _ => congrArg (fun z : fiber E.M (Ch U s).U =>
        z ⊗ₜ[(Ch U s).U.left.unop] D R₀ (Ch U s).U.left.unop i.val)
          (h U s (connection f N T (Ch U s) i x)).symm)
  refine ⟨⟨r C,?_,fun x => ?_⟩,rfl⟩
  · let := (residue f C).toAlgebra
    let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
    refine ⟨(L.e C).toLinearEquiv,fun s x => ?_⟩
    have he : s • reduce f N T C x = s ⊗ₜ[etalePDRing f (C,⦋0⦌)] (show P from x) := by
      change s • ((1 : C.U.left.unop) ⊗ₜ[etalePDRing f (C,⦋0⦌)] (show P from x)) = _
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    exact (congrArg (L.e C).toLinearEquiv he.symm).trans (map_smul _ _ _)
  · exact sub_eq_zero.mp (detect f N T (W) (defect L)
      (finiteCartesian_tensor _ E.cart (forms_cart f)) (defect_mul L) (defect_natural L) hz C x)

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
