module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Endpoints
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms

/-!
# Pullback of the period-ring action
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

private theorem tiltExt (U : (objects S).FullSubcategoryᵒᵖ) (p : ℕ) [Fact p.Prime]
    {x y : (tiltedSheaf S Γ p).obj.obj U}
    (h : ∀ n : ℕ, ((limit.π (tiltTower S Γ p) (op n)).hom.app U).hom x =
      ((limit.π (tiltTower S Γ p) (op n)).hom.app U).hom y) : x = y := by
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj U)
    (limit.isLimit (tiltTower S Γ p)))
  rintro ⟨n⟩
  exact h n

private theorem integralChart (V : C) :
    (integralBase S Γ c b).app (op ((ν S).obj V)) =
      (CommRingCat.ofHom b ≫ Γ.map (terminal.from V).op) ≫ (Pro.atConstant Γ.rightOp V).unop := by
  have he : (IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))).from
      ((ν S).obj V) = (ν S).map (terminal.from V) :=
    (terminal_image S).hom_ext _ _
  erw [integralBase_app, he, Category.assoc, Category.assoc]
  apply congrArg (CommRingCat.ofHom b ≫ ·)
  exact congrArg Quiver.Hom.unop ((Pro.extendConst Γ.rightOp).hom.naturality (terminal.from V))

end

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [u.IsContinuous J K]
    {P : Cᵒᵖ ⥤ CommRingCat.{0}} {Q : Dᵒᵖ ⥤ CommRingCat.{0}}
    (α : P ⟶ u.op ⋙ Q) (p : ℕ) [Fact p.Prime]

private theorem specialChange (V : Cᵒᵖ) {O : Type} [CommRing O]
    (b : CommRingCat.of O ⟶ P.obj V) (d : CommRingCat.of O ⟶ Q.obj (u.op.obj V))
    (h : b ≫ α.app V = d) (x : ModP O p) :
    (((sectionsChange J K u α).app (reduction p)).hom.app V).hom
      (((toSheafify J ((P ⋙ reduction p) ⋙ liftRing)).app V).hom (ULift.up (ModP.map p b.hom x))) =
    ((toSheafify K ((Q ⋙ reduction p) ⋙ liftRing)).app (u.op.obj V)).hom
      (ULift.up (ModP.map p d.hom x)) := by
  subst d
  refine (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (NatTrans.congr_app (sectionsChange_unit J K u α (reduction p)) V))
    (ULift.up (ModP.map p b.hom x))).trans ?_
  change ((toSheafify K ((Q ⋙ reduction p) ⋙ liftRing)).app (u.op.obj V)).hom
    (ULift.up (ModP.map p (α.app V).hom (ModP.map p b.hom x))) = _
  rw [CommRingCat.hom_comp, ModP.map_comp]
  rfl

end

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z)

local notation "m" hf:max => (D.map E Side.formal f hf : D.rigid ⟶ E.rigid)
local notation "S" => ProEtale.analyticData E.rigid (rigid_analytic E)
local notation "S'" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "u" hf:max => baseChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic D)
local notation "v" hf:max => (proChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D) :
  ObjectProperty.FullSubcategory (objects S) ⥤ ObjectProperty.FullSubcategory (objects S'))
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "R" => (ULift ℤ_[l.val] : Type 1)

local notation "Γ" => (Functor.op (toAdic E.rigid) ⋙ adicPlus)
local notation "Γ'" => (Functor.op (toAdic D.rigid) ⋙ adicPlus)
local notation "b" => analyticScalars c (Specialization.scalars E) (rigid_analytic E)
local notation "b'" => analyticScalars c (Specialization.scalars D) (rigid_analytic D)
local notation "δ" hf:max => integralChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)

private theorem chartBase (X : TauCeti.AdicSpace.{0}) (h : X.IsLocallyNoetherianAnalytic)
    (W : AnalyticEtale X) (a : 𝒪[c.C] →+* adicPlus.obj (op X)) :
    letI := finiteLimits h
    CommRingCat.ofHom (analyticScalars c a h) ≫
        ((toAdic X).op ⋙ adicPlus).map (terminal.from W).op =
      CommRingCat.ofHom a ≫ adicPlus.map W.π.op := by
  let := finiteLimits h
  change (CommRingCat.ofHom a ≫ adicPlus.map (⊤_ (AnalyticEtale X)).π.op) ≫
    adicPlus.map ((toAdic X).map (terminal.from W)).op = _
  rw [Category.assoc, ← adicPlus.map_comp, ← op_comp, AnalyticEtale.w]

private theorem chartSquare (hf : f ≫ q = p) (V : AnalyticEtale E.rigid) :
    letI := finiteLimits (rigid_analytic E)
    letI := finiteLimits (rigid_analytic D)
    (CommRingCat.ofHom b ≫ (Γ).map (terminal.from V).op) ≫
      (chartSectionsChange (m hf) (rigid_analytic D)).app (op V) =
      CommRingCat.ofHom b' ≫ (Γ').map (terminal.from ((u hf).obj V)).op := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  refine (congrArg (· ≫ (chartSectionsChange (m hf) (rigid_analytic D)).app (op V))
    (chartBase c E.rigid (rigid_analytic E) V (Specialization.scalars E))).trans ?_
  refine Eq.trans ?_
    (chartBase c D.rigid (rigid_analytic D) ((u hf).obj V) (Specialization.scalars D)).symm
  exact CommRingCat.hom_ext (chartScalars_change c D E f hf V)

private theorem integralChartChange (hf : f ≫ q = p) (V : AnalyticEtale E.rigid) :
    letI := finiteLimits (rigid_analytic E)
    letI := finiteLimits (rigid_analytic D)
    ((integralBase S Γ c b).app (op ((ν S).obj V))) ≫ (δ hf).app (op ((ν S).obj V)) =
      (integralBase S' Γ' c b').app (op ((v hf).obj ((ν S).obj V))) := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  let g : (v hf).obj ((ν S).obj V) ⟶ (ν S').obj ((u hf).obj V) :=
    ObjectProperty.homMk (Pro.atConstant ((u hf) ⋙ constPro _) V)
  have e := (integralBase S' Γ' c b').naturality g.op
  erw [Functor.const_obj_map, Category.id_comp] at e
  erw [e, integralChart, integralChart, Category.assoc, integralChange_constant]
  erw [← Category.assoc, chartSquare c D E f hf V, Category.assoc]

private theorem integralCompatible (hf : f ≫ q = p) (X : (objects S).FullSubcategoryᵒᵖ) :
    letI := finiteLimits (rigid_analytic E)
    letI := finiteLimits (rigid_analytic D)
    (integralBase S Γ c b).app X ≫ (δ hf).app X =
      (integralBase S' Γ' c b').app ((v hf).op.obj X) := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  let t := ((terminal_image S).from X.unop).op
  have e := (integralBase S Γ c b ≫ (δ hf)).naturality t
  have e' := (integralBase S' Γ' c b').naturality ((v hf).op.map t)
  erw [Functor.const_obj_map, Category.id_comp, NatTrans.comp_app, NatTrans.comp_app] at e
  erw [Functor.const_obj_map, Category.id_comp] at e'
  exact e.trans ((congrArg (· ≫ (integralPresheaf S' Γ').map ((v hf).op.map t))
    (integralChartChange c D E f hf (⊤_ _))).trans e'.symm)

local notation "α" hf:max => tiltedChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E)
  (rigid_analytic D) l.val

private theorem tiltCompatible (hf : f ≫ q = p) (X : (objects S).FullSubcategoryᵒᵖ) (z : PreTilt 𝒪[c.C] l.val) :
    letI := finiteLimits (rigid_analytic E)
    letI := finiteLimits (rigid_analytic D)
    letI := proChangeContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
    ((α hf).hom.app X).hom (((tiltBase S Γ c b).app X).hom (ULift.up z)) =
      ((tiltBase S' Γ' c b').app ((v hf).op.obj X)).hom (ULift.up z) := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := proChangeContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
  apply tiltExt S' Γ' ((v hf).op.obj X) l.val
  intro n
  have e := tiltedChange_proj (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D) l.val n
  have w := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun t => t.hom.app X) e))
    (((tiltBase S Γ c b).app X).hom (ULift.up z))
  refine w.trans (Eq.trans ?_ (tiltBase_proj S' Γ' c b' ((v hf).op.obj X) z n).symm)
  have hc : (v hf).IsContinuous (ProEtaleSite S) (ProEtaleSite S') := proChangeContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
  refine (congrArg (((@sectionsChange _ _ _ _ (ProEtaleSite S) (ProEtaleSite S') (v hf) hc
    (integralPresheaf S Γ) (integralPresheaf S' Γ') (δ hf)).app
    (reduction l.val)).hom.app X).hom (tiltBase_proj S Γ c b X z n)).trans ?_
  exact @specialChange _ _ _ _ (ProEtaleSite S) (ProEtaleSite S') (v hf) hc
    (integralPresheaf S Γ) (integralPresheaf S' Γ') (δ hf) l.val inferInstance X _ _ _ _
    (integralCompatible c D E f hf X) _

/-- Pullback of tilted sections preserves the full Witt scalar map
for every proper model morphism. -/
theorem wittCompatible (hf : f ≫ q = p) (X : (objects S).FullSubcategoryᵒᵖ) (x : A) :
    letI := finiteLimits (rigid_analytic E)
    letI := finiteLimits (rigid_analytic D)
    letI := proChangeContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
    WittVector.map ((α hf).hom.app X).hom (((modelWittBase c E).app X).hom x) =
      ((modelWittBase c D).app ((v hf).op.obj X)).hom x := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := proChangeContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
  apply WittVector.ext
  intro n
  erw [WittVector.map_coeff]
  exact (congrArg ((α hf).hom.app X).hom (wittBase_coeff S Γ c b X x.down n)).trans
    ((tiltCompatible c D E f hf X _).trans (wittBase_coeff S' Γ' c b' _ x.down n).symm)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
