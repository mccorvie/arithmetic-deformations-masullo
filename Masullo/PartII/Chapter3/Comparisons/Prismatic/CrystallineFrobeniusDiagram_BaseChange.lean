module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram_Extension
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Eval
import Masullo.Foundations.PrismaticSite.SectionDiagram_Models

/-!
# Coherent completed base change of prismatic sections

Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4) (TeX 17233-17261).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 1.8(5), p. 4, and
Construction 4.4, p. 37.

For a map `a : P ⟶ Q'` of bounded prisms and a diagram `V` of formal targets over `P`, the
restriction of tests `prismChangeTests a V` is transposed under the derived extension of
scalars of diagrams, and then completed. The result `completedDiagramBC a V` is one arrow in
the derived category of diagrams. Its value at every index is the completed base-change map
`(complete Q').map (rawBC a (V.obj i).unop)`, naturally in the index.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.DiagramExtension

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory

section Paste
variable {C : Type*} [Category* C]

private theorem regroup {A B D E F G : C} (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F)
    (e : F ⟶ G) : (a ≫ b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ d ≫ e := by
  simp only [Category.assoc]

private theorem cancel_front {A B D E F : C} (x : A ⟶ B) [IsIso x] {e : B ⟶ D} {s : D ⟶ E}
    {f : A ⟶ F} {r : F ⟶ E} (h : (x ≫ e) ≫ s = f ≫ r) : e ≫ s = (inv x ≫ f) ≫ r := by
  rw [Category.assoc, ← h, Category.assoc, IsIso.inv_hom_id_assoc]

private theorem paste_natural {A A' B B' D D' : C} (x : A ⟶ B) (x' : A' ⟶ B') [IsIso x]
    [IsIso x'] {m : A ⟶ A'} {n : B ⟶ B'} {f : A ⟶ D} {f' : A' ⟶ D'} {r : D ⟶ D'}
    (h : m ≫ x' = x ≫ n) (h' : m ≫ f' = f ≫ r) :
    n ≫ inv x' ≫ f' = (inv x ≫ f) ≫ r := by
  rw [Category.assoc, ← h', IsIso.eq_inv_comp, ← reassoc_of% h, IsIso.hom_inv_id_assoc]

private theorem paste_value {A A' B B' D D' : C} {m : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'}
    {n : B ⟶ B'} {f : B ⟶ D} {f' : B' ⟶ D'} {r : D ⟶ D'}
    (h : m ≫ x' = x ≫ n) (h' : n ≫ f' = f ≫ r) : m ≫ x' ≫ f' = (x ≫ f) ≫ r := by
  rw [reassoc_of% h, h', Category.assoc]

private theorem paste_unit {A B B' D D' E : C} {e : A ⟶ B} {t : B ⟶ B'} {m : A ⟶ B'}
    {c : B' ⟶ D} {v : B ⟶ D} {s : B ⟶ E} {w : E ⟶ D'} {s' : D ⟶ D'}
    (h : e ≫ t = m) (h' : t ≫ c = v) (h'' : s ≫ w = v ≫ s') :
    (e ≫ s) ≫ w = m ≫ c ≫ s' := by
  rw [Category.assoc, h'', ← h', ← h]
  simp only [Category.assoc]

private theorem isIso_front {A B D : C} {t : A ⟶ B} (c : B ≅ D) {v : A ⟶ D}
    (h : t ≫ c.hom = v) (hv : IsIso v) : IsIso t := by
  rw [(Iso.eq_comp_inv c).mpr h]
  infer_instance

private theorem unit_transport {F : C ⥤ C} (u : 𝟭 C ⟶ F) {A B : C} (e : A ≅ B)
    (h : IsIso (u.app B)) : IsIso (u.app A) :=
  isIso_front (F.mapIso e) (u.naturality e.hom).symm inferInstance

private theorem map_square {D : Type*} [Category* D] (F : C ⥤ D) {A B B' E : C} {a : A ⟶ B}
    {b : B ⟶ E} {c : A ⟶ B'} {d : B' ⟶ E} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]
end Paste

universe u
attribute [local instance] HasDerivedCategory.standard

variable {l : ℕ} [Fact l.Prime] {P Q' : BP.{u} l} (a : P ⟶ Q')
  {D₀ : Type (u + 1)} [SmallCategory D₀] (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). The coherent sections of the
targets `V` over `P`, extended to the base of `Q'` in the derived category of diagrams. -/
@[expose] def extendedSections : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} Q'.obj.carrier) :=
  (extDiagram D₀ a.hom.toRingHom).obj (Plus.ι.obj (sectionDiagram P V))

/-- The coherent sections of the base-changed targets. -/
@[expose] def changedSections : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} Q'.obj.carrier) :=
  Plus.ι.obj (sectionDiagram Q' (V ⋙ (bcFunctor a).op))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). The base-change map of
coherent sections before completion: the transpose of `prismChangeTests` under the derived
extension of scalars of diagrams. -/
@[expose] def diagramBC : extendedSections a V ⟶ changedSections a V :=
  ((extDiagramAdj D₀ a.hom.toRingHom).homEquiv _ _).symm (prismChangeTests a V)

/-- The transpose of `diagramBC` is the restriction of tests. -/
theorem diagramBC_adj :
    (extDiagramAdj D₀ a.hom.toRingHom).homEquiv _ _ (diagramBC a V) = prismChangeTests a V :=
  Equiv.apply_symm_apply _ _

/-- The value of the extended sections at an index is the extension of scalars of the sections
of the target at that index. -/
@[expose] def extendedSectionsAt (i : D₀) :
    (evalDerived i).obj (extendedSections a V) ≅ (ext a).obj (RGammaDelta P (V.obj i).unop) :=
  (@asIso _ _ _ _ ((extEval D₀ a.hom.toRingHom i).app (Plus.ι.obj (sectionDiagram P V)))
    (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (extEval_isIso D₀ a.hom.toRingHom i) _)).symm ≪≫
    (ext a).mapIso (sectionDiagramAt P V i)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). The value of the coherent
base-change map before completion is `rawBC` for the target at the index. -/
theorem diagramBC_at (i : D₀) :
    letI := instCocontinuous_of_bs_3_12 a
    (evalDerived i).map (diagramBC a V) ≫ (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom =
      (extendedSectionsAt a V i).hom ≫ rawBC a (V.obj i).unop := by
  let := instCocontinuous_of_bs_3_12 a
  have hi := extEval_isIso D₀ a.hom.toRingHom i
  let σ := a.hom.toRingHom
  let X := Plus.ι.obj (sectionDiagram P V)
  let Y := changedSections a V
  let s := (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom
  have h₁ := mate_transpose (extDiagramAdj D₀ σ) (extAdj a) (evalSquare D₀ σ i)
    (X := X) (Y := Y) (prismChangeTests a V)
  have h₂ : ((extEval D₀ σ i).app X ≫ (evalDerived i).map (diagramBC a V)) ≫ s =
      (ext a).map (sectionDiagramAt P V i).hom ≫ rawBC a (V.obj i).unop := by
    refine (congrArg (· ≫ s) h₁).trans ?_
    refine ((extAdj a).homEquiv_naturality_right_symm _ _).symm.trans ?_
    refine Eq.trans ?_ ((extAdj a).homEquiv_naturality_left_symm _ _)
    refine congrArg ((extAdj a).homEquiv _ _).symm ?_
    exact (regroup _ _ _ _ _).trans (sectionDiagramAt_changeTests a V i)
  exact cancel_front ((extEval D₀ σ i).app X) h₂

/-- The values of the extended sections respect the arrows of the indexing category. -/
theorem extendedSectionsAt_natural {i j : D₀} (g : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u+1} Q'.obj.carrier)).map g)).app
          (extendedSections a V) ≫ (extendedSectionsAt a V j).hom =
      (extendedSectionsAt a V i).hom ≫ (ext a).map (deltaPullback P (V.map g).unop) := by
  have hi := extEval_isIso D₀ a.hom.toRingHom i
  have hj := extEval_isIso D₀ a.hom.toRingHom j
  let X := Plus.ι.obj (sectionDiagram P V)
  have h₁ := extEval_natural D₀ a.hom.toRingHom g X
  have h₂ := map_square (ext a) (sectionDiagramAt_natural P V g)
  exact paste_natural ((extEval D₀ a.hom.toRingHom i).app X)
    ((extEval D₀ a.hom.toRingHom j).app X) h₁ h₂

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4) (TeX 17233-17261). The
completed base-change map of coherent sections, one arrow in the derived category of diagrams. -/
@[expose] def completedDiagramBC :
    (completeDiag Q' D₀).obj (extendedSections a V) ⟶
      (completeDiag Q' D₀).obj (changedSections a V) :=
  (completeDiag Q' D₀).map (diagramBC a V)

/-- The value of the completed extended sections at an index. -/
@[expose] def completedExtendedAt (i : D₀) :
    (evalDerived i).obj ((completeDiag Q' D₀).obj (extendedSections a V)) ≅
      (complete Q').obj ((ext a).obj (RGammaDelta P (V.obj i).unop)) :=
  (completeDiagEval Q' i).app (extendedSections a V) ≪≫
    (complete Q').mapIso (extendedSectionsAt a V i)

/-- The value of the completed sections of the base-changed targets at an index. -/
@[expose] def completedChangedAt (i : D₀) :
    (evalDerived i).obj ((completeDiag Q' D₀).obj (changedSections a V)) ≅
      (complete Q').obj (RGammaDelta Q' (bc a (V.obj i).unop)) :=
  (completeDiagEval Q' i).app (changedSections a V) ≪≫
    (complete Q').mapIso (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). The value at every index of the completed base-change map of coherent
sections is the completed base-change map `(complete Q').map (rawBC a (V.obj i).unop)`. -/
theorem completedDiagramBC_at (i : D₀) :
    letI := instCocontinuous_of_bs_3_12 a
    (evalDerived i).map (completedDiagramBC a V) ≫ (completedChangedAt a V i).hom =
      (completedExtendedAt a V i).hom ≫ (complete Q').map (rawBC a (V.obj i).unop) := by
  let := instCocontinuous_of_bs_3_12 a
  have h := map_square (complete Q') (diagramBC_at a V i)
  exact paste_value ((completeDiagEval Q' i).hom.naturality (diagramBC a V)) h

/-- The values of the completed extended sections respect the arrows of the index. -/
theorem completedExtendedAt_natural {i j : D₀} (g : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u+1} Q'.obj.carrier)).map g)).app
          ((completeDiag Q' D₀).obj (extendedSections a V)) ≫ (completedExtendedAt a V j).hom =
      (completedExtendedAt a V i).hom ≫
        (complete Q').map ((ext a).map (deltaPullback P (V.map g).unop)) := by
  have h := map_square (complete Q') (extendedSectionsAt_natural a V g)
  exact paste_value (completeDiagEval_natural Q' g (extendedSections a V)) h

/-- The values of the completed sections of the base-changed targets respect the arrows of
the index. -/
theorem completedChangedAt_natural {i j : D₀} (g : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u+1} Q'.obj.carrier)).map g)).app
          ((completeDiag Q' D₀).obj (changedSections a V)) ≫ (completedChangedAt a V j).hom =
      (completedChangedAt a V i).hom ≫
        (complete Q').map (deltaPullback Q' (bcMap a (V.map g).unop)) := by
  have h := map_square (complete Q')
    (sectionDiagramAt_natural Q' (V ⋙ (bcFunctor a).op) g)
  exact paste_value (completeDiagEval_natural Q' g (changedSections a V)) h

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). The completed base-change map of coherent sections is an isomorphism in the
derived category of diagrams as soon as the completed base-change map of every target is. -/
theorem completedDiagramBC_isIso
    (h : letI := instCocontinuous_of_bs_3_12 a
      ∀ i, IsIso ((complete Q').map (rawBC a (V.obj i).unop))) :
    IsIso (completedDiagramBC a V) := by
  let := instCocontinuous_of_bs_3_12 a
  refine SectionModels.detect _ fun i => ?_
  have hi := h i
  have e := (Iso.eq_comp_inv (completedChangedAt a V i)).mpr (completedDiagramBC_at a V i)
  have : IsIso ((evalDerived i).map (completedDiagramBC a V)) := by
    rw [e]
    infer_instance
  exact this

/-- The completion unit of the coherent sections of the base-changed targets is an isomorphism
as soon as the unit of every target is. -/
theorem changedSections_unit_isIso
    (h : ∀ i, IsIso ((completeUnit Q').app (RGammaDelta Q' (bc a (V.obj i).unop)))) :
    IsIso ((completeDiagUnit Q' D₀).app (changedSections a V)) := by
  refine SectionModels.detect _ fun i => ?_
  have hi := h i
  have e := (completeDiagEval_unit Q' i (changedSections a V))
  have n := (completeUnit Q').naturality (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom
  have hu : IsIso ((completeUnit Q').app ((evalDerived i).obj (changedSections a V))) :=
    unit_transport (completeUnit Q') (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i) hi
  have : IsIso ((evalDerived i).map ((completeDiagUnit Q' D₀).app (changedSections a V))) :=
    isIso_front ((completeDiagEval Q' i).app (changedSections a V)) e hu
  exact this

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). The coherent base-change isomorphism, with the sections of the base-changed
targets themselves as its target: the completed base-change map followed by the inverse of the
completion unit of diagrams. -/
def diagramBCIso
    (h : letI := instCocontinuous_of_bs_3_12 a
      ∀ i, IsIso ((complete Q').map (rawBC a (V.obj i).unop)))
    (hu : ∀ i, IsIso ((completeUnit Q').app (RGammaDelta Q' (bc a (V.obj i).unop)))) :
    (completeDiag Q' D₀).obj (extendedSections a V) ≅ changedSections a V :=
  @asIso _ _ _ _ (completedDiagramBC a V) (completedDiagramBC_isIso a V h) ≪≫
    (@asIso _ _ _ _ ((completeDiagUnit Q' D₀).app (changedSections a V))
      (changedSections_unit_isIso a V hu)).symm

/-- The coherent isomorphism followed by the completion unit is the completed base-change map.
Since the unit is invertible this determines `diagramBCIso`. -/
theorem diagramBCIso_unit
    (h : letI := instCocontinuous_of_bs_3_12 a
      ∀ i, IsIso ((complete Q').map (rawBC a (V.obj i).unop)))
    (hu : ∀ i, IsIso ((completeUnit Q').app (RGammaDelta Q' (bc a (V.obj i).unop)))) :
    (diagramBCIso a V h hu).hom ≫ (completeDiagUnit Q' D₀).app (changedSections a V) =
      completedDiagramBC a V := by
  have hc := changedSections_unit_isIso a V hu
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). The value of the coherent isomorphism at an index, followed by the
completion unit, is the completed base-change map of the target at that index. -/
theorem diagramBCIso_at
    (h : letI := instCocontinuous_of_bs_3_12 a
      ∀ i, IsIso ((complete Q').map (rawBC a (V.obj i).unop)))
    (hu : ∀ i, IsIso ((completeUnit Q').app (RGammaDelta Q' (bc a (V.obj i).unop)))) (i : D₀) :
    letI := instCocontinuous_of_bs_3_12 a
    ((evalDerived i).map (diagramBCIso a V h hu).hom ≫
        (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom) ≫
          (completeUnit Q').app (RGammaDelta Q' (bc a (V.obj i).unop)) =
      (completedExtendedAt a V i).hom ≫ (complete Q').map (rawBC a (V.obj i).unop) := by
  let := instCocontinuous_of_bs_3_12 a
  refine Eq.trans ?_ (completedDiagramBC_at a V i)
  have e₁ := congrArg (evalDerived i).map (diagramBCIso_unit a V h hu)
  exact paste_unit ((CategoryTheory.Functor.map_comp _ _ _).symm.trans e₁)
    (completeDiagEval_unit Q' i (changedSections a V))
    ((completeUnit Q').naturality (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom)

/-- The completed extended sections, as a diagram in the derived category: the values
`completedExtendedAt` at all indices with all their restriction maps. -/
def completedExtendedValues :
    (CoherentChange.derivedEval D₀ (ModuleCat.{u+1} Q'.obj.carrier)).obj
        ((completeDiag Q' D₀).obj (extendedSections a V)) ≅
      V ⋙ (deltaFunctor P ⋙ ext a) ⋙ complete Q' :=
  NatIso.ofComponents (fun i =>
      (CoherentChange.derivedEvalApp (ModuleCat.{u+1} Q'.obj.carrier) i).app _ ≪≫
        completedExtendedAt a V i)
    fun g => paste_value
      (NatTrans.congr_app (CoherentChange.derivedEvalApp_natural
        (ModuleCat.{u+1} Q'.obj.carrier) g) ((completeDiag Q' D₀).obj (extendedSections a V)))
      (completedExtendedAt_natural a V g)

/-- The completed sections of the base-changed targets, as a diagram in the derived category. -/
def completedChangedValues :
    (CoherentChange.derivedEval D₀ (ModuleCat.{u+1} Q'.obj.carrier)).obj
        ((completeDiag Q' D₀).obj (changedSections a V)) ≅
      V ⋙ ((bcFunctor a).op ⋙ deltaFunctor Q') ⋙ complete Q' :=
  NatIso.ofComponents (fun i =>
      (CoherentChange.derivedEvalApp (ModuleCat.{u+1} Q'.obj.carrier) i).app _ ≪≫
        completedChangedAt a V i)
    fun g => paste_value
      (NatTrans.congr_app (CoherentChange.derivedEvalApp_natural
        (ModuleCat.{u+1} Q'.obj.carrier) g) ((completeDiag Q' D₀).obj (changedSections a V)))
      (completedChangedAt_natural a V g)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). The diagram in the derived
category underlying the coherent map `completedDiagramBC` is the natural transformation of
`completedBC_diagram`, whose components are the completed maps `rawBC`. -/
theorem completedDiagramBC_values :
    letI := instCocontinuous_of_bs_3_12 a
    (CoherentChange.derivedEval D₀ (ModuleCat.{u+1} Q'.obj.carrier)).map
          (completedDiagramBC a V) ≫ (completedChangedValues a V).hom =
      (completedExtendedValues a V).hom ≫
        Functor.whiskerLeft V (Functor.whiskerRight (rawBCNat a) (complete Q')) := by
  let := instCocontinuous_of_bs_3_12 a
  refine NatTrans.ext (funext fun i => ?_)
  exact paste_value
    ((CoherentChange.derivedEvalApp (ModuleCat.{u+1} Q'.obj.carrier) i).hom.naturality
      (completedDiagramBC a V))
    (completedDiagramBC_at a V i)

end Masullo.Foundations.PrismaticSite.DiagramExtension

end
end
