module

public import Masullo.Foundations.PrismaticSite.SectionDiagram
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram_Completion_Imports

/-!
# Derived completion of diagrams of modules

Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4) (TeX 17233-17261).

A functor on complexes that preserves quasi-isomorphisms acts on every value of a complex of
diagrams, and descends to the derived category of diagrams. Applied to the strict Koszul
completion `KoszulCompletion.coefficientCompletionComplex` this gives the derived completion
`completeDiag` of a coherent diagram with its unit. Evaluation at an index is the derived
completion of the value, with its unit, naturally in the index.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.DiagramExtension

open CategoryTheory CategoryTheory.Limits DerivedCategory

section Valuewise

variable (J : Type*) [Category* J] {C : Type*} [Category* C] [Abelian C]

/-- A diagram of complexes, as a complex of diagrams. -/
private def gather : (J ⥤ CochainComplex C ℤ) ⥤ CochainComplex (J ⥤ C) ℤ where
  obj F :=
    { X := fun n => F ⋙ HomologicalComplex.eval C (.up ℤ) n
      d := fun m n => { app := fun j => (F.obj j).d m n
                        naturality := fun _ _ g => (F.map g).comm m n }
      shape := fun m n h => by ext j; exact (F.obj j).shape m n h
      d_comp_d' := fun l m n _ _ => by ext j; exact (F.obj j).d_comp_d l m n }
  map s :=
    { f := fun n => Functor.whiskerRight s (HomologicalComplex.eval C (.up ℤ) n)
      comm' := fun m n _ => by ext j; exact (s.app j).comm m n }

/-- A functor on complexes that preserves quasi-isomorphisms. -/
private def KeepsQuasiIso (T : CochainComplex C ℤ ⥤ CochainComplex C ℤ) : Prop :=
  ∀ ⦃K L : CochainComplex C ℤ⦄ (s : K ⟶ L), QuasiIso s → QuasiIso (T.map s)

variable (T : CochainComplex C ℤ ⥤ CochainComplex C ℤ) (η : 𝟭 _ ⟶ T)

/-- A functor on complexes applied to every value of a complex of diagrams. -/
private def onValues : CochainComplex (J ⥤ C) ℤ ⥤ CochainComplex (J ⥤ C) ℤ :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight J _ _).obj T ⋙ gather J

variable {J} in
/-- On complexes, evaluation commutes strictly with an operation on values. -/
private def onValuesEval (j : J) :
    onValues J T ⋙ ((evaluation J C).obj j).mapHomologicalComplex (.up ℤ) ≅
      ((evaluation J C).obj j).mapHomologicalComplex (.up ℤ) ⋙ T :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

variable {T}

/-- The unit of an operation on values. -/
private def onValuesUnit : 𝟭 _ ⟶ onValues J T where
  app K :=
    { f := fun n =>
        { app := fun j =>
            (η.app (((evaluation J C).obj j).mapHomologicalComplex (.up ℤ) |>.obj K)).f n
          naturality := fun i j g => congrArg (fun t => t.f n) (η.naturality
            ((NatTrans.mapHomologicalComplex ((evaluation J C).map g) (.up ℤ)).app K)) }
      comm' := fun m n _ => by
        ext j
        exact (η.app (((evaluation J C).obj j).mapHomologicalComplex (.up ℤ) |>.obj K)).comm m n }
  naturality K L s := by
    ext n j
    exact congrArg (fun t => t.f n)
      (η.naturality ((((evaluation J C).obj j).mapHomologicalComplex (.up ℤ)).map s))

variable [HasDerivedCategory C] [HasDerivedCategory (J ⥤ C)]

private theorem onValues_inverts (hT : KeepsQuasiIso T) :
    (HomologicalComplex.quasiIso (J ⥤ C) (.up ℤ)).IsInvertedBy (onValues J T ⋙ Q) := by
  intro K L s hs
  refine (isIso_Q_map_iff_quasiIso _ _).mpr ((HomologicalComplex.quasiIso_iff_evaluation _).mpr
    fun j => ?_)
  exact hT _ ((HomologicalComplex.quasiIso_iff_evaluation s).mp hs j)

/-- The derived operation on coherent diagrams. -/
private def derivedOnValues (hT : KeepsQuasiIso T) :
    DerivedCategory (J ⥤ C) ⥤ DerivedCategory (J ⥤ C) :=
  Localization.lift _ (onValues_inverts J hT) Q

/-- On a complex of diagrams the derived operation is the strict one. -/
private def derivedOnValuesQ (hT : KeepsQuasiIso T) : Q ⋙ derivedOnValues J hT ≅ onValues J T ⋙ Q :=
  Localization.fac _ (onValues_inverts J hT) Q

/-- The derived unit of an operation on values. -/
private def derivedOnValuesUnit (hT : KeepsQuasiIso T) : 𝟭 _ ⟶ derivedOnValues J hT :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso (J ⥤ C) (.up ℤ))
    (Q ⋙ 𝟭 _) (Q ⋙ derivedOnValues J hT) _ _
    (Functor.whiskerRight (onValuesUnit J η) Q ≫ (derivedOnValuesQ J hT).inv)

private theorem derivedOnValuesUnit_app_Q (hT : KeepsQuasiIso T) (K : CochainComplex (J ⥤ C) ℤ) :
    (derivedOnValuesUnit J η hT).app (Q.obj K) =
      Q.map ((onValuesUnit J η).app K) ≫ (derivedOnValuesQ J hT).inv.app K := by
  simp only [derivedOnValuesUnit, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

variable {J} {F : DerivedCategory C ⥤ DerivedCategory C}

/-- Derived evaluation commutes with the derived operation on values. -/
private def derivedOnValuesEval (hT : KeepsQuasiIso T) (e : Q ⋙ F ≅ T ⋙ Q) (j : J) :
    derivedOnValues J hT ⋙ ((evaluation J C).obj j).mapDerivedCategory ≅
      ((evaluation J C).obj j).mapDerivedCategory ⋙ F :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (J ⥤ C) (.up ℤ))
    (Q ⋙ derivedOnValues J hT ⋙ ((evaluation J C).obj j).mapDerivedCategory)
    (Q ⋙ ((evaluation J C).obj j).mapDerivedCategory ⋙ F) _ _
    (Functor.isoWhiskerRight (derivedOnValuesQ J hT) ((evaluation J C).obj j).mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft (onValues J T) ((evaluation J C).obj j).mapDerivedCategoryFactors ≪≫
      (Functor.isoWhiskerRight (onValuesEval T j) Q : _) ≪≫
      (Functor.isoWhiskerLeft (((evaluation J C).obj j).mapHomologicalComplex (.up ℤ))
        e.symm : _) ≪≫
      Functor.isoWhiskerRight ((evaluation J C).obj j).mapDerivedCategoryFactors.symm F)

private theorem derivedOnValuesEval_app_Q (hT : KeepsQuasiIso T) (e : Q ⋙ F ≅ T ⋙ Q) (j : J)
    (K : CochainComplex (J ⥤ C) ℤ) :
    (derivedOnValuesEval hT e j).hom.app (Q.obj K) =
      ((evaluation J C).obj j).mapDerivedCategory.map ((derivedOnValuesQ J hT).hom.app K) ≫
        ((evaluation J C).obj j).mapDerivedCategoryFactors.hom.app ((onValues J T).obj K) ≫
        Q.map ((onValuesEval T j).hom.app K) ≫
        e.inv.app ((((evaluation J C).obj j).mapHomologicalComplex (.up ℤ)).obj K) ≫
        F.map (((evaluation J C).obj j).mapDerivedCategoryFactors.inv.app K) := by
  simp only [derivedOnValuesEval, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

/-- Evaluation of the unit on diagrams is the unit on values. -/
private theorem derivedOnValuesEval_unit (hT : KeepsQuasiIso T) (e : Q ⋙ F ≅ T ⋙ Q)
    (u : 𝟭 _ ⟶ F)
    (hu : ∀ K, u.app (Q.obj K) = Q.map (η.app K) ≫ e.inv.app K) (j : J)
    (X : DerivedCategory (J ⥤ C)) :
    ((evaluation J C).obj j).mapDerivedCategory.map ((derivedOnValuesUnit J η hT).app X) ≫
        (derivedOnValuesEval hT e j).hom.app X =
      u.app (((evaluation J C).obj j).mapDerivedCategory.obj X) := by
  have key : Functor.whiskerRight (derivedOnValuesUnit J η hT)
        ((evaluation J C).obj j).mapDerivedCategory ≫ (derivedOnValuesEval hT e j).hom =
      (Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv ≫
        Functor.whiskerLeft ((evaluation J C).obj j).mapDerivedCategory u := by
    refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso (J ⥤ C) (.up ℤ)) fun K => ?_
    let E := ((evaluation J C).obj j).mapDerivedCategory
    let H := ((evaluation J C).obj j).mapHomologicalComplex (.up ℤ)
    let f := ((evaluation J C).obj j).mapDerivedCategoryFactors
    have hs : H.map ((onValuesUnit J η).app K) ≫ (onValuesEval T j).hom.app K =
        η.app (H.obj K) := Category.comp_id _
    have n₁ := f.hom.naturality ((onValuesUnit J η).app K)
    have n₂ := u.naturality (f.inv.app K)
    have l : E.map ((derivedOnValuesUnit J η hT).app (Q.obj K)) ≫
        (derivedOnValuesEval hT e j).hom.app (Q.obj K) =
        f.hom.app K ≫ Q.map (η.app (H.obj K)) ≫ e.inv.app (H.obj K) ≫ F.map (f.inv.app K) := by
      rw [derivedOnValuesUnit_app_Q, derivedOnValuesEval_app_Q, ← hs]
      dsimp only [E, H, f, Functor.comp_obj, Functor.comp_map] at n₁ ⊢
      simp only [Functor.map_comp, Category.assoc]
      erw [← Functor.map_comp_assoc _ ((derivedOnValuesQ J hT).inv.app K), Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% n₁]
    have r : u.app (E.obj (Q.obj K)) =
        f.hom.app K ≫ Q.map (η.app (H.obj K)) ≫ e.inv.app (H.obj K) ≫ F.map (f.inv.app K) := by
      rw [← Category.assoc (Q.map _), ← hu]
      erw [← n₂]
      exact (Iso.hom_inv_id_app_assoc f K _).symm
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app]
    exact l.trans (r.symm.trans ((Category.id_comp _).trans (Category.id_comp _)).symm)
  have := NatTrans.congr_app key X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app] at this
  exact this.trans ((Category.id_comp _).trans (Category.id_comp _))

/-- The evaluation comparisons are natural in the index. -/
private theorem derivedOnValuesEval_natural (hT : KeepsQuasiIso T) (e : Q ⋙ F ≅ T ⋙ Q) {i j : J}
    (g : i ⟶ j) (X : DerivedCategory (J ⥤ C)) :
    (NatTrans.mapDerivedCategory ((evaluation J C).map g)).app ((derivedOnValues J hT).obj X) ≫
        (derivedOnValuesEval hT e j).hom.app X =
      (derivedOnValuesEval hT e i).hom.app X ≫
        F.map ((NatTrans.mapDerivedCategory ((evaluation J C).map g)).app X) := by
  have key : Functor.whiskerLeft (derivedOnValues J hT)
        (NatTrans.mapDerivedCategory ((evaluation J C).map g)) ≫ (derivedOnValuesEval hT e j).hom =
      (derivedOnValuesEval hT e i).hom ≫
        Functor.whiskerRight (NatTrans.mapDerivedCategory ((evaluation J C).map g)) F := by
    refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso (J ⥤ C) (.up ℤ)) fun K => ?_
    let v := NatTrans.mapDerivedCategory ((evaluation J C).map g)
    let w := NatTrans.mapHomologicalComplex ((evaluation J C).map g) (.up ℤ)
    let f (k : J) := ((evaluation J C).obj k).mapDerivedCategoryFactors
    have hs : w.app ((onValues J T).obj K) ≫ (onValuesEval T j).hom.app K =
        (onValuesEval T i).hom.app K ≫ T.map (w.app K) :=
      (Category.comp_id _).trans (Category.id_comp _).symm
    have n₁ := v.naturality ((derivedOnValuesQ J hT).hom.app K)
    have n₂ := e.inv.naturality (w.app K)
    have hv (L : CochainComplex (J ⥤ C) ℤ) : v.app (Q.obj L) =
        (f i).hom.app L ≫ Q.map (w.app L) ≫ (f j).inv.app L :=
      NatTrans.mapDerivedCategory_app_Q_obj _ _
    have hv' (L : CochainComplex (J ⥤ C) ℤ) : v.app (Q.obj L) ≫ (f j).hom.app L =
        (f i).hom.app L ≫ Q.map (w.app L) := by
      rw [hv]
      simp only [Category.assoc, Iso.inv_hom_id_app]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    have hv'' (L : CochainComplex (J ⥤ C) ℤ) : (f i).inv.app L ≫ v.app (Q.obj L) =
        Q.map (w.app L) ≫ (f j).inv.app L := by
      rw [hv]
      exact Iso.inv_hom_id_app_assoc (f i) L _
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [derivedOnValuesEval_app_Q, derivedOnValuesEval_app_Q]
    dsimp only [v, w, f, Functor.comp_obj, Functor.comp_map] at n₁ n₂ hv' hv'' hs ⊢
    simp only [Category.assoc]
    erw [← reassoc_of% n₁, reassoc_of% (hv' ((onValues J T).obj K)), ← Functor.map_comp F, hv'' K,
      ← Functor.map_comp_assoc Q, hs, Functor.map_comp F, Functor.map_comp Q, Category.assoc,
      ← reassoc_of% n₂]
  exact NatTrans.congr_app key X
end Valuewise

section Koszul
universe u
attribute [local instance] HasDerivedCategory.standard
variable {l : ℕ} [Fact l.Prime] (Q' : BP.{u} l) {D₀ : Type (u + 1)} [SmallCategory D₀]

section Family
variable {R : Type u} [CommRing R] {r : ℕ} (f : Fin r → R)

private theorem strict_quasiIso : ∀ ⦃K L : CochainComplex (ModuleCat.{u+1} R) ℤ⦄
    (s : K ⟶ L), QuasiIso s →
      QuasiIso ((KoszulCompletion.coefficientCompletionComplex f).map s) :=
  fun _ _ s _ => KoszulCompletion.coefficientCompletion_preserves_quasiIso f s

private def strictFactors : Q ⋙ KoszulCompletion.completionFunctor.{u,u+1} f ≅
    KoszulCompletion.coefficientCompletionComplex f ⋙ Q :=
  Localization.fac _ (KoszulCompletion.coefficientCompletion_isInvertedBy f) Q

private theorem strictFactors_unit (K : CochainComplex (ModuleCat.{u+1} R) ℤ) :
    (KoszulCompletion.completionUnit f).app (Q.obj K) =
      Q.map ((KoszulCompletion.coefficientCompletionUnit f).app K) ≫
        (strictFactors f).inv.app K := by
  let : Localization.Lifting (Q (C := ModuleCat.{u+1} R))
      (HomologicalComplex.quasiIso (ModuleCat.{u+1} R) (ComplexShape.up ℤ))
      (KoszulCompletion.coefficientCompletionComplex f ⋙ Q)
      (KoszulCompletion.completionFunctor f) :=
    Localization.liftingLift _ (KoszulCompletion.coefficientCompletion_isInvertedBy f) _
  exact (Localization.liftNatTrans_app Q
    (HomologicalComplex.quasiIso (ModuleCat.{u+1} R) (.up ℤ)) Q
    (KoszulCompletion.coefficientCompletionComplex f ⋙ Q) (𝟭 _)
    (KoszulCompletion.completionFunctor f)
    (Functor.whiskerRight (KoszulCompletion.coefficientCompletionUnit f) Q) K).trans
      (Category.id_comp _)
end Family

variable (D₀) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). Derived p-completion of a
coherent diagram of modules over the base of a bounded prism, computed on each value by the
strict Koszul completion that defines `complete`. -/
def completeDiag : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} Q'.obj.carrier) ⥤
    DerivedCategory (D₀ ⥤ ModuleCat.{u+1} Q'.obj.carrier) :=
  derivedOnValues D₀ (strict_quasiIso (generators Q'))

variable (D₀) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). The unit of the derived
p-completion of coherent diagrams. -/
def completeDiagUnit : 𝟭 _ ⟶ completeDiag Q' D₀ :=
  derivedOnValuesUnit D₀ (KoszulCompletion.coefficientCompletionUnit (generators Q'))
    (strict_quasiIso (generators Q'))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). The value of the derived
completion of a coherent diagram is the derived completion `complete` of its value. -/
def completeDiagEval (i : D₀) :
    completeDiag Q' D₀ ⋙ evalDerived i ≅ evalDerived i ⋙ complete Q' :=
  derivedOnValuesEval (strict_quasiIso (generators Q')) (strictFactors (generators Q')) i

/-- The value of the completion unit of a coherent diagram is the completion unit of its value. -/
theorem completeDiagEval_unit (i : D₀)
    (X : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} Q'.obj.carrier)) :
    (evalDerived i).map ((completeDiagUnit Q' D₀).app X) ≫ (completeDiagEval Q' i).hom.app X =
      (completeUnit Q').app ((evalDerived i).obj X) :=
  derivedOnValuesEval_unit _ (strict_quasiIso (generators Q')) (strictFactors (generators Q'))
    (completeUnit Q')
    (strictFactors_unit (generators Q')) i X

/-- The identifications of the values of a completed diagram respect the arrows of the
indexing category. -/
theorem completeDiagEval_natural {i j : D₀} (g : i ⟶ j)
    (X : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} Q'.obj.carrier)) :
    (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u+1} Q'.obj.carrier)).map g)).app
          ((completeDiag Q' D₀).obj X) ≫ (completeDiagEval Q' j).hom.app X =
      (completeDiagEval Q' i).hom.app X ≫ (complete Q').map
        ((NatTrans.mapDerivedCategory
          ((evaluation D₀ (ModuleCat.{u+1} Q'.obj.carrier)).map g)).app X) :=
  derivedOnValuesEval_natural (strict_quasiIso (generators Q')) (strictFactors (generators Q')) g X
end Koszul

end Masullo.Foundations.PrismaticSite.DiagramExtension

end
end
