module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Coefficients
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Integral

/-!
# Composition of base change on pro-étale sites

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS §5.2.
Base change of analytic charts along a composite is base change in two steps. The comparison
extends to towers. Integral functions pull back compatibly, since maps of integral functions on
towers are determined by the constant towers.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale FixedCech.Rigid

section Charts

variable {X Y Z : AdicSpace.{0}} (m : Y ⟶ X) (n : Z ⟶ Y)

private theorem pasteSquare (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    IsPullback (changeObj n hZ (changeObj m hY V)).π
      (proj n hZ (changeObj m hY V) ≫ proj m hY V) (n ≫ m) V.π :=
  (changeSquare n hZ (changeObj m hY V)).paste_vert (changeSquare m hY V)

/-- Base change of a chart in two steps. -/
private def chartComp (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    changeObj n hZ (changeObj m hY V) ≅ changeObj (n ≫ m) hZ V where
  hom := homMk ((changeSquare (n ≫ m) hZ V).lift _ _ (pasteSquare m n hY hZ V).w)
    ((changeSquare (n ≫ m) hZ V).lift_fst _ _ _)
  inv := homMk ((pasteSquare m n hY hZ V).lift _ _ (changeSquare (n ≫ m) hZ V).w)
    ((pasteSquare m n hY hZ V).lift_fst _ _ _)
  hom_inv_id := by
    apply (toAdic Z).map_injective
    rw [Functor.map_comp, map_homMk, map_homMk, CategoryTheory.Functor.map_id]
    apply (pasteSquare m n hY hZ V).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
      exact (Category.id_comp _).symm
    · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd]
      exact (Category.id_comp _).symm
  inv_hom_id := by
    apply (toAdic Z).map_injective
    rw [Functor.map_comp, map_homMk, map_homMk, CategoryTheory.Functor.map_id]
    apply (changeSquare (n ≫ m) hZ V).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
      exact (Category.id_comp _).symm
    · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd]
      exact (Category.id_comp _).symm

private theorem chartComp_proj (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    (toAdic Z).map (chartComp m n hY hZ V).hom ≫ proj (n ≫ m) hZ V =
      proj n hZ (changeObj m hY V) ≫ proj m hY V := by
  unfold chartComp
  rw [map_homMk, IsPullback.lift_snd]

private def chartProj {X Y : AdicSpace.{0}} (f : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    (U : AnalyticEtale X) : (toAdic Y).obj ((baseChange f hY).obj U) ⟶ (toAdic X).obj U :=
  proj f hY U

private theorem chartProj_natural {X Y : AdicSpace.{0}} (f : Y ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : AnalyticEtale X} (a : U ⟶ V) :
    (toAdic Y).map ((baseChange f hY).map a) ≫ chartProj f hY V =
      chartProj f hY U ≫ (toAdic X).map a :=
  baseChange_proj f hY a

/-- Base change of analytic charts along a composite, in two steps. -/
def baseChangeComp (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic) :
    baseChange m hY ⋙ baseChange n hZ ≅ baseChange (n ≫ m) hZ :=
  NatIso.ofComponents (chartComp m n hY hZ) (by
    intro U V a
    apply (toAdic Z).map_injective
    apply (changeSquare (n ≫ m) hZ V).hom_ext
    · exact (w _).trans (w _).symm
    · let k (W : AnalyticEtale X) : (baseChange n hZ).obj ((baseChange m hY).obj W) ⟶
          (baseChange (n ≫ m) hZ).obj W := (chartComp m n hY hZ W).hom
      have hk (W : AnalyticEtale X) : (toAdic Z).map (k W) ≫ chartProj (n ≫ m) hZ W =
          chartProj n hZ ((baseChange m hY).obj W) ≫ chartProj m hY W :=
        chartComp_proj m n hY hZ W
      have key : (toAdic Z).map ((baseChange n hZ).map ((baseChange m hY).map a) ≫ k V) ≫
          chartProj (n ≫ m) hZ V =
          (toAdic Z).map (k U ≫ (baseChange (n ≫ m) hZ).map a) ≫ chartProj (n ≫ m) hZ V := by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hk,
          reassoc_of% chartProj_natural n hZ, chartProj_natural, chartProj_natural,
          reassoc_of% hk U]
      exact key)

/-- The comparison of base changes respects the projections. -/
theorem baseChangeComp_proj (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    (toAdic Z).map ((baseChangeComp m n hY hZ).hom.app V) ≫ proj (n ≫ m) hZ V =
      proj n hZ ((baseChange m hY).obj V) ≫ proj m hY V :=
  chartComp_proj m n hY hZ V

end Charts

section Extension

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {D : Type*} [Category* D] [HasCofilteredLimitsOfSize.{0,0} D]
    (F : C ⥤ B) (G : B ⥤ D) (H : C ⥤ D) (e : F ⋙ G ⟶ H)

private def stageCone (X : Pro C) : Cone (Pro.diagram H X) :=
  let a := Functor.whiskerLeft (CostructuredArrow.proj yoneda (Pro.stages X)).leftOp
    (Functor.whiskerLeft F (Pro.extendConst G).hom ≫ e)
  (Cone.postcompose a).obj
    ((Pro.extend G).mapCone (limit.cone (Pro.diagram (F ⋙ constPro B) X)))

/-- Extend a comparison of functors on stages to pro-objects. -/
def stageChange : Pro.map F ⋙ Pro.extend G ⟶ Pro.extend H where
  app X := limit.lift _ (stageCone F G H e X)
  naturality X Y f := by
    apply limit.hom_ext
    intro a
    change ((Pro.extend G).map ((Pro.map F).map f) ≫
        limit.lift _ (stageCone F G H e Y)) ≫
        limit.π (Pro.diagram H Y) a =
      (limit.lift _ (stageCone F G H e X) ≫ (Pro.extend H).map f) ≫ limit.π (Pro.diagram H Y) a
    erw [Category.assoc, Category.assoc, Pro.extend_map_π, limit.lift_π, limit.lift_π]
    let T := F ⋙ constPro B
    change (Pro.extend G).map ((Pro.extend T).map f) ≫
        (Pro.extend G).map (limit.π (Pro.diagram T Y) a) ≫ _ =
      (Pro.extend G).map (limit.π (Pro.diagram T X) ((Pro.reindex f).obj a)) ≫ _
    erw [← Category.assoc, ← Functor.map_comp, Pro.extend_map_π]
    rfl

/-- The extended comparison on a constant pro-object. -/
theorem stageChange_constant (V : C) :
    (stageChange F G H e).app ((constPro C).obj V) ≫ Pro.atConstant H V =
      (Pro.extend G).map (Pro.atConstant (F ⋙ constPro B) V) ≫
        Pro.atConstant G (F.obj V) ≫ e.app V :=
  limit.lift_π (stageCone F G H e ((constPro C).obj V))
    (op (CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app (op V))))

/-- Maps out of the sections of a functor on towers are determined by the constant towers. -/
theorem sections_ext (S : Data C) (N : Pro C ⥤ Dᵒᵖ)
    (hN : ∀ {I : Type} [SmallCategory I] [IsCofiltered I] (W : I ⥤ C),
      PreservesLimit (W ⋙ constPro C) N)
    {Ψ : ((objects S).FullSubcategory)ᵒᵖ ⥤ D} {α β : (objects S).ι.op ⋙ N.leftOp ⟶ Ψ}
    (h : ∀ V : C, α.app (op ((ν S).obj V)) = β.app (op ((ν S).obj V))) : α = β := by
  apply NatTrans.ext
  funext P
  obtain ⟨P⟩ := P
  obtain ⟨I, _, _, U, _, ⟨e⟩⟩ := P.property
  have := hN U
  let q := isLimitOfPreserves N (constantsLimit U)
  apply Quiver.Hom.op_inj
  rw [← cancel_mono (N.map e.hom)]
  apply q.hom_ext
  intro i
  let ρ : P ⟶ (ν S).obj (U.obj i) := ObjectProperty.homMk (e.hom ≫ Pro.π U i)
  have key (γ : (objects S).ι.op ⋙ N.leftOp ⟶ Ψ) :
      ((γ.app (op P)).op ≫ N.map e.hom) ≫ N.map (Pro.π U i) =
        (Ψ.map ρ.op).op ≫ (γ.app (op ((ν S).obj (U.obj i)))).op := by
    rw [Category.assoc, ← N.map_comp]
    exact congrArg Quiver.Hom.op (γ.naturality ρ.op)
  exact (key α).trans ((congrArg (fun g => (Ψ.map ρ.op).op ≫ Quiver.Hom.op g)
    (h (U.obj i))).trans (key β).symm)

end Extension

section Site

variable {X Y Z : AdicSpace.{0}} (m : Y ⟶ X) (n : Z ⟶ Y)

local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "b" => baseChange

private def towerComp
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic) :
    Pro.map (b m hY) ⋙ Pro.map (b n hZ) ⟶ Pro.map (b (n ≫ m) hZ) :=
  stageChange (b m hY) (b n hZ ⋙ constPro _) (b (n ≫ m) hZ ⋙ constPro _)
    (Functor.whiskerRight (baseChangeComp m n hY hZ).hom (constPro _))

private theorem towerComp_constant
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (V : AnalyticEtale X) :
    (towerComp m n hY hZ).app ((constPro _).obj V) ≫
        Pro.atConstant (b (n ≫ m) hZ ⋙ constPro _) V =
      (Pro.map (b n hZ)).map (Pro.atConstant (b m hY ⋙ constPro _) V) ≫
        Pro.atConstant (b n hZ ⋙ constPro _) ((b m hY).obj V) ≫
          (constPro _).map ((baseChangeComp m n hY hZ).hom.app V) :=
  stageChange_constant _ _ _ _ V

private theorem towerComp_isIso
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) :
    IsIso (Functor.whiskerLeft (objects (ProEtale.analyticData X hX)).ι
      (towerComp m n hY hZ)) := by
  refine detectConstants (ProEtale.analyticData X hX)
    (Pro.map (b m hY) ⋙ Pro.map (b n hZ)) (Pro.map (b (n ≫ m) hZ))
    (fun W => change_preserves W _ _) (fun W => extend_preserves W _) _ fun V => ?_
  have hc := towerComp_constant m n hY hZ V
  have : IsIso ((towerComp m n hY hZ).app ((constPro _).obj V) ≫
      Pro.atConstant (b (n ≫ m) hZ ⋙ constPro _) V) := by
    rw [hc]
    have h₁ := Pro.isoAtConstant (b m hY ⋙ constPro _) V
    have h₂ := Pro.isoAtConstant (b n hZ ⋙ constPro _) ((b m hY).obj V)
    have h₃ : IsIso ((constPro _).map ((baseChangeComp m n hY hZ).hom.app V)) := inferInstance
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' h₂ h₃)
  exact (isIso_comp_right_iff _ (Pro.atConstant (b (n ≫ m) hZ ⋙ constPro _) V)).mp this

/-- Base change of pro-étale objects along a composite, in two steps. -/
def proChangeComp
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) :
    proChange m hX hY ⋙ proChange n hY hZ ≅ proChange (n ≫ m) hX hZ :=
  have := towerComp_isIso m n hX hY hZ
  let i := asIso (Functor.whiskerLeft (objects (ProEtale.analyticData X hX)).ι
    (towerComp m n hY hZ))
  NatIso.ofComponents (fun U => ObjectProperty.isoMk _ (i.app U)) (by
    intro U V f
    apply InducedCategory.hom_ext
    exact i.hom.naturality f)

private theorem map_square {C D : Type*} [Category* C] [Category* D] (I : Cᵒᵖ ⥤ D)
    {A₁ A₂ A₃ A₄ A₅ : C} {κ : A₁ ⟶ A₂} {τ : A₂ ⟶ A₃} {a : A₁ ⟶ A₄} {s : A₄ ⟶ A₅} {e : A₅ ⟶ A₃}
    (h : κ ≫ τ = a ≫ s ≫ e) :
    I.map τ.op ≫ I.map κ.op = I.map e.op ≫ I.map s.op ≫ I.map a.op := by
  rw [← I.map_comp, ← op_comp, h, op_comp, op_comp, I.map_comp, I.map_comp, Category.assoc]

private theorem op_square {C D : Type*} [Category* C] [Category* D] (I : Cᵒᵖ ⥤ D)
    {A₁ A₂ A₃ A₄ : C} {j : A₁ ⟶ A₂} {a : A₂ ⟶ A₃} {d : A₁ ⟶ A₄} {c : A₄ ⟶ A₃}
    (h : j ≫ a = d ≫ c) : I.map a.op ≫ I.map j.op = I.map c.op ≫ I.map d.op := by
  rw [← I.map_comp, ← op_comp, h, op_comp, I.map_comp]

private theorem chain_eq {D : Type*} [Category* D] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ A₁₀ A₁₁ : D}
    {cX : A₀ ⟶ A₁} {i₁ : A₁ ⟶ A₂} {χm : A₀ ⟶ A₃} {cY : A₃ ⟶ A₄} {r : A₄ ⟶ A₂} {i₂ : A₂ ⟶ A₅}
    {i₂' : A₄ ⟶ A₆} {r' : A₆ ⟶ A₅} {χn : A₃ ⟶ A₇} {cZ : A₇ ⟶ A₈} {s : A₈ ⟶ A₆}
    {i₃ : A₁ ⟶ A₉} {χ : A₀ ⟶ A₁₀} {cZ' : A₁₀ ⟶ A₁₁} {t : A₁₁ ⟶ A₉} {k : A₉ ⟶ A₅}
    {n : A₁₁ ⟶ A₈} {g : A₁₀ ⟶ A₇}
    (f₁ : cX ≫ i₁ = χm ≫ cY ≫ r) (f₂ : r ≫ i₂ = i₂' ≫ r') (f₃ : cY ≫ i₂' = χn ≫ cZ ≫ s)
    (f₄ : cX ≫ i₃ = χ ≫ cZ' ≫ t) (f₅ : t ≫ k = n ≫ s ≫ r') (f₆ : cZ' ≫ n = g ≫ cZ)
    (f₇ : χ ≫ g = χm ≫ χn) : cX ≫ i₁ ≫ i₂ = cX ≫ i₃ ≫ k := by
  rw [reassoc_of% f₁, f₂, reassoc_of% f₃, reassoc_of% f₄, f₅, reassoc_of% f₆, reassoc_of% f₇]

/-- Integral functions pull back along a composite in two steps. -/
theorem integralChange_comp
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) :
    integralChange m hX hY ≫ Functor.whiskerLeft (proChange m hX hY).op (integralChange n hY hZ) =
      integralChange (n ≫ m) hX hZ ≫
        Functor.whiskerRight (NatTrans.op (proChangeComp m n hX hY hZ).hom)
          (integralPresheaf (ProEtale.analyticData Z hZ) (Γ Z)) := by
  refine sections_ext (ProEtale.analyticData X hX) (Pro.extend (Γ X).rightOp)
    (fun W => extend_preserves W _) fun V => ?_
  let IY := integralPresheaf (ProEtale.analyticData Y hY) (Γ Y)
  let IZ := integralPresheaf (ProEtale.analyticData Z hZ) (Γ Z)
  let νX := ν (ProEtale.analyticData X hX)
  let νY := ν (ProEtale.analyticData Y hY)
  let νZ := ν (ProEtale.analyticData Z hZ)
  let W := (b m hY).obj V
  let cX := (Pro.atConstant (Γ X).rightOp V).unop
  let cY := (Pro.atConstant (Γ Y).rightOp W).unop
  let cZ := (Pro.atConstant (Γ Z).rightOp ((b n hZ).obj W)).unop
  let cZ' := (Pro.atConstant (Γ Z).rightOp ((b (n ≫ m) hZ).obj V)).unop
  have : IsIso cX := by unfold cX; infer_instance
  let ρ : (proChange m hX hY).obj (νX.obj V) ⟶ νY.obj W :=
    ObjectProperty.homMk (Pro.atConstant (b m hY ⋙ constPro _) V)
  let σ : (proChange n hY hZ).obj (νY.obj W) ⟶ νZ.obj ((b n hZ).obj W) :=
    ObjectProperty.homMk (Pro.atConstant (b n hZ ⋙ constPro _) W)
  let τ : (proChange (n ≫ m) hX hZ).obj (νX.obj V) ⟶ νZ.obj ((b (n ≫ m) hZ).obj V) :=
    ObjectProperty.homMk (Pro.atConstant (b (n ≫ m) hZ ⋙ constPro _) V)
  let κ := (proChangeComp m n hX hY hZ).hom.app (νX.obj V)
  let ε := (baseChangeComp m n hY hZ).hom.app V
  let χm := (chartSectionsChange m hY).app (op V)
  let χn := (chartSectionsChange n hZ).app (op W)
  let χ := (chartSectionsChange (n ≫ m) hZ).app (op V)
  let i₁ := (integralChange m hX hY).app (op (νX.obj V))
  let i₂ := (integralChange n hY hZ).app (op ((proChange m hX hY).obj (νX.obj V)))
  let i₂' := (integralChange n hY hZ).app (op (νY.obj W))
  let i₃ := (integralChange (n ≫ m) hX hZ).app (op (νX.obj V))
  have f₁ : cX ≫ i₁ = χm ≫ cY ≫ IY.map ρ.op := integralChange_constant m hX hY V
  have f₂ : IY.map ρ.op ≫ i₂ = i₂' ≫ IZ.map ((proChange n hY hZ).map ρ).op :=
    (integralChange n hY hZ).naturality ρ.op
  have f₃ : cY ≫ i₂' = χn ≫ cZ ≫ IZ.map σ.op := integralChange_constant n hY hZ W
  have f₄ : cX ≫ i₃ = χ ≫ cZ' ≫ IZ.map τ.op := integralChange_constant (n ≫ m) hX hZ V
  have f₅ : κ ≫ τ = (proChange n hY hZ).map ρ ≫ σ ≫ νZ.map ε := by
    apply InducedCategory.hom_ext
    exact towerComp_constant m n hY hZ V
  have f₅' : IZ.map τ.op ≫ IZ.map κ.op = IZ.map (νZ.map ε).op ≫ IZ.map σ.op ≫
      IZ.map ((proChange n hY hZ).map ρ).op := map_square IZ f₅
  have f₆ : cZ' ≫ IZ.map (νZ.map ε).op = (Γ Z).map ε.op ≫ cZ :=
    congrArg Quiver.Hom.unop ((Pro.extendConst (Γ Z).rightOp).hom.naturality ε)
  have f₇ : χ ≫ (Γ Z).map ε.op = χm ≫ χn :=
    op_square adicPlus (baseChangeComp_proj m n hY hZ V)
  exact (cancel_epi cX).mp (chain_eq f₁ f₂ f₃ f₄ f₅' f₆ f₇)

/-- The underlying map of a composite change is the extension of the chart comparison. -/
theorem proChangeComp_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (V : AnalyticProEtale X hX) :
    ((proChangeComp m n hX hY hZ).hom.app V).hom =
      (stageChange (baseChange m hY) (baseChange n hZ ⋙ constPro _)
        (baseChange (n ≫ m) hZ ⋙ constPro _)
        (Functor.whiskerRight (baseChangeComp m n hY hZ).hom (constPro _))).app V.obj := by rfl

end Site

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
