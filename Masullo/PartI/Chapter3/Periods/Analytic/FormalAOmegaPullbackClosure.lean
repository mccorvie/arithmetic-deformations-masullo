module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Lex
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Cohomology

/-!
# Pullback of formal AΩ

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definitions 5.4(vi) and 9.1.
To compare scalars for arbitrary model maps, factor the structure maps
through one common model of the base. Only that auxiliary target is proper.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification AnalyticEtale
open Stacks.DerivedFunctor
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
open AlgebraicGeometry (Scheme Spec)

/-- Inverse image on pro-étale sheaves of modules preserves finite limits. -/
instance proChangeSheafPullbackLex {X Y : AdicSpace.{0}} (m : Y ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (A : Type 1) [CommRing A] :
    PreservesFiniteLimits ((proChange m hX hY).sheafPullback (ModuleCat.{1} A)
      (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)) :=
  inverseImageLex _ _ A (proChange m hX hY)

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)

private def baseModel : ModelCover (𝟙 (Spec (CommRingCat.of 𝒪[c.C]))) := by
  have hp : Huber.IsPseudoUniformizer ((l.val : 𝒪[c.C]) : c.C) := by
    rw [Subring.coe_natCast]
    exact Period.pseudo c
  refine ModelCover.ofAffineCover _ (l.val : 𝒪[c.C]) hp
    (fun _ : Unit => CommRingCat.of 𝒪[c.C]) (fun _ => 𝟙 _) (fun _ => ?_)
    (fun x => ⟨(), x, rfl⟩)
  rw [Category.id_comp]
  exact (AlgebraicGeometry.Spec.map_id _).symm

private theorem overBase :
    (adicPlus.map (formalMap D (baseModel c) p (Category.comp_id p)).op).hom.comp
      (Specialization.scalars (baseModel c)) = Specialization.scalars D := by
  rw [formalMap_eq_map]
  exact Specialization.scalars_natural D (baseModel c) p (Category.comp_id p)

/-- Naturality of the scalar map without a properness condition on the target. -/
theorem formalMap_scalars (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (adicPlus.map (formalMap D E f hf).op).hom.comp (Specialization.scalars E) =
      Specialization.scalars D := by
  subst p
  rw [← overBase c D, ← overBase c E, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
    ← Functor.map_comp, ← op_comp, formalMap_comp D E (baseModel c) f q rfl (Category.comp_id q)]

/-- The cartesian projection of an analytic chart preserves integral scalars. -/
theorem chartScalars_change (f : Y ⟶ Z) (hf : f ≫ q = p)
    (V : AnalyticEtale E.rigid) :
    let m : D.rigid ⟶ E.rigid := formalMap D E f hf
    (adicPlus.map (proj m (rigid_analytic D) V).op).hom.comp
      ((adicPlus.map V.π.op).hom.comp (Specialization.scalars E)) =
    (adicPlus.map (changeObj m (rigid_analytic D) V).π.op).hom.comp (Specialization.scalars D) := by
  intro m
  have h : (adicPlus.map m.op).hom.comp (Specialization.scalars E) = Specialization.scalars D :=
    formalMap_scalars c D E f hf
  rw [← h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    (changeSquare m (rigid_analytic D) V).w]

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

private theorem integralBase_constant (V : C) :
    (integralBase S Γ c b).app (op ((ν S).obj V)) =
      (CommRingCat.ofHom b ≫ Γ.map (terminal.from V).op) ≫
        (Pro.atConstant Γ.rightOp V).unop := by
  let t := IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))
  have ht : t.from ((ν S).obj V) = (ν S).map (terminal.from V) := t.hom_ext _ _
  rw [integralBase_app]
  erw [ht, Category.assoc, Category.assoc]
  exact congrArg (fun g => CommRingCat.ofHom b ≫ g)
    (congrArg Quiver.Hom.unop ((Pro.extendConst Γ.rightOp).hom.naturality (terminal.from V)))

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y : AdicSpace.{0}}
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" h:max => ProEtale.analyticData X h
local notation "SY" h:max => ProEtale.analyticData Y h

private theorem chartBase_constant (hX : X.IsLocallyNoetherianAnalytic)
    (b : 𝒪[c.C] →+* adicPlus.obj (op X)) (V : AnalyticEtale X) :
    letI := finiteLimits hX
    (integralBase (SX hX) (Γ X) c (analyticScalars c b hX)).app (op ((ν (SX hX)).obj V)) =
      (CommRingCat.ofHom b ≫ adicPlus.map V.π.op) ≫ (Pro.atConstant (Γ X).rightOp V).unop := by
  let := finiteLimits hX
  rw [integralBase_constant]
  change ((CommRingCat.ofHom b ≫ adicPlus.map (⊤_ (AnalyticEtale X)).π.op) ≫
      adicPlus.map ((toAdic X).map (terminal.from V)).op) ≫ _ = _
  rw [Category.assoc (CommRingCat.ofHom b) _ (adicPlus.map _), ← adicPlus.map_comp,
    ← op_comp, AnalyticEtale.w]

private theorem integralScalars_natural (m : Y ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : ∀ V : AnalyticEtale X, (adicPlus.map (proj m hY V).op).hom.comp
        ((adicPlus.map V.π.op).hom.comp a) =
      (adicPlus.map (changeObj m hY V).π.op).hom.comp b) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    integralBase (SX hX) (Γ X) c (analyticScalars c a hX) ≫ integralChange m hX hY =
      Functor.whiskerLeft (proChange m hX hY).op
        (integralBase (SY hY) (Γ Y) c (analyticScalars c b hY)) := by
  let := finiteLimits hX
  let := finiteLimits hY
  let V := ⊤_ (AnalyticEtale X)
  let T := (ν (SX hX)).obj V
  let t := IsTerminal.isTerminalObj (ν (SX hX)) _ (terminalIsTerminal (C := AnalyticEtale X))
  let W := (baseChange m hY).obj V
  let F := proChange m hX hY
  let B := integralBase (SY hY) (Γ Y) c (analyticScalars c b hY)
  let A := integralBase (SX hX) (Γ X) c (analyticScalars c a hX) ≫ integralChange m hX hY
  have eq : A.app (op T) = B.app (op (F.obj T)) := by
    let ρ : F.obj T ⟶ (ν (SY hY)).obj W :=
      ObjectProperty.homMk (Pro.atConstant (baseChange m hY ⋙ constPro _) V)
    have r := B.naturality ρ.op
    erw [Functor.const_obj_map, Category.id_comp] at r
    have hc : (CommRingCat.ofHom a ≫ adicPlus.map V.π.op) ≫ (chartSectionsChange m hY).app (op V) =
        CommRingCat.ofHom b ≫ adicPlus.map W.π.op := CommRingCat.hom_ext (h V)
    refine Eq.trans ?_ r.symm
    dsimp only [A, B, NatTrans.comp_app, T]
    erw [chartBase_constant c hX a V, chartBase_constant c hY b W,
      Category.assoc (_ ≫ _), integralChange_constant,
      ← Category.assoc, hc, Category.assoc]
  apply NatTrans.ext
  funext P
  have u := A.naturality (t.from P.unop).op
  have v := B.naturality (F.map (t.from P.unop)).op
  erw [Functor.const_obj_map, Category.id_comp] at u v
  exact u.trans ((congrArg (fun g => g ≫ _) eq).trans v.symm)

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y : AdicSpace.{0}} (m : Y ⟶ X)
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" h:max => ProEtale.analyticData X h
local notation "SY" h:max => ProEtale.analyticData Y h
local notation "JX" h:max => ProEtale.analyticTopology X h
local notation "JY" h:max => ProEtale.analyticTopology Y h

private theorem tiltScalars_natural
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : ∀ V : AnalyticEtale X, (adicPlus.map (proj m hY V).op).hom.comp
        ((adicPlus.map V.π.op).hom.comp a) =
      (adicPlus.map (changeObj m hY V).π.op).hom.comp b)
    (P : (AnalyticProEtale X hX)ᵒᵖ) (z : PreTilt 𝒪[c.C] l.val) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    ((tiltedChange m hX hY l.val).hom.app P).hom
      (((tiltBase (SX hX) (Γ X) c (analyticScalars c a hX)).app P).hom (ULift.up z)) =
      ((tiltBase (SY hY) (Γ Y) c (analyticScalars c b hY)).app
        ((proChange m hX hY).op.obj P)).hom (ULift.up z) := by
  let := finiteLimits hX
  let := finiteLimits hY
  let F := proChange m hX hY
  let Q : (objects (SY hY)).FullSubcategoryᵒᵖ := F.op.obj P
  let a' := analyticScalars c a hX
  let b' := analyticScalars c b hY
  let d := integralChange m hX hY
  let r := (integralBase (SX hX) (Γ X) c a').app P
  let s := (integralBase (SY hY) (Γ Y) c b').app Q
  have hs : r ≫ d.app P = s :=
    NatTrans.congr_app (integralScalars_natural c m hX hY a b h) P
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite (SY hY)) CommRingCat.{1} ⋙
      (evaluation _ _).obj Q) (limit.isLimit (tiltTower (SY hY) (Γ Y) l.val)))
  rintro ⟨n⟩
  let t := ((tiltBase (SX hX) (Γ X) c a').app P).hom (ULift.up z)
  let δ := (sectionsChange (JX hX) (JY hY) F d).app (reduction l.val)
  let x := PreTilt.coeff (O := 𝒪[c.C]) (p := l.val) n z
  have hπ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun v => v.hom.app P) (tiltedChange_proj m hX hY l.val n))) t
  refine hπ.trans (Eq.trans ?_ (tiltBase_proj (SY hY) (Γ Y) c b' Q z n).symm)
  refine (congrArg (δ.hom.app P).hom (tiltBase_proj (SX hX) (Γ X) c a' P z n)).trans ?_
  have hu := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (NatTrans.congr_app (sectionsChange_unit (JX hX) (JY hY) F d (reduction l.val)) P))
      (ULift.up (ModP.map l.val r.hom x))
  refine hu.trans ?_
  have hm : ModP.map l.val (d.app P).hom (ModP.map l.val r.hom x) = ModP.map l.val s.hom x := by
    rw [← hs, CommRingCat.hom_comp, ModP.map_comp, RingHom.comp_apply]
  exact congrArg (fun y => ((toSheafify (JY hY)
    ((integralPresheaf (SY hY) (Γ Y) ⋙ reduction l.val) ⋙ liftRing)).app Q).hom (ULift.up y)) hm

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)

local notation "JD" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "m" f:max h:max => (formalMap D E f h :
  ModelCover.rigid D ⟶ ModelCover.rigid E)
local notation "U" f:max h:max => proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
  (m f h) (rigid_analytic E) (rigid_analytic D)

/-- Compatibility of the Witt ring map with the period base. -/
theorem wittChange_base (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalWittBase c E ≫
        (wittChange (X := E.rigid) (Y := D.rigid) (m f hf) (rigid_analytic E)
        (rigid_analytic D) l.val).hom =
      Functor.whiskerLeft (U f hf).op (formalWittBase c D) := by
  erw [wittChange_hom (X := E.rigid) (Y := D.rigid) (m f hf) (rigid_analytic E)
    (rigid_analytic D) l.val]
  apply NatTrans.ext
  funext P
  apply CommRingCat.hom_ext
  apply RingHom.ext
  rintro ⟨w⟩
  refine WittVector.ext fun i => ?_
  let T := ((tiltedChange (X := E.rigid) (Y := D.rigid) (m f hf) (rigid_analytic E)
        (rigid_analytic D) l.val).hom.app P).hom
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have he := wittBase_coeff (ProEtale.analyticData E.rigid (rigid_analytic E))
    ((toAdic E.rigid).op ⋙ adicPlus) c
    (analyticScalars c (Specialization.scalars E) (rigid_analytic E)) P w i
  have hd := wittBase_coeff (ProEtale.analyticData D.rigid (rigid_analytic D))
    ((toAdic D.rigid).op ⋙ adicPlus) c
    (analyticScalars c (Specialization.scalars D) (rigid_analytic D)) ((U f hf).op.obj P) w i
  exact (congrArg T he).trans
    ((tiltScalars_natural c (X := E.rigid) (Y := D.rigid) (m f hf) (rigid_analytic E) (rigid_analytic D)
      (Specialization.scalars E) (Specialization.scalars D) (chartScalars_change c D E f hf)
      P (WittVector.coeff w i)).trans hd.symm)

/-- Pullback of ordinary period modules, before derived completion. -/
@[expose] def periodModule_pullback (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalPeriodModule c E ⟶
      ((U f hf).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} (Ainf c))) JE JD).obj
        (formalPeriodModule c D) :=
  scalarModuleMap (formalWittBase c E)
    (G := ((U f hf).sheafPushforwardContinuous CommRingCat.{1} JE JD).obj
      (analyticWitt (rigid_analytic D) l.val))
    (Functor.whiskerLeft (U f hf).op (formalWittBase c D)) _ (wittChange_base c D E f hf)

end

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])} (A : Type 1) [CommRing A]
    (D : ModelCover p) (E : ModelCover q) [AlgebraicGeometry.IsSeparated p]
    [AlgebraicGeometry.IsSeparated q]

local notation "JD" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "U" f:max h:max => proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
  (formalMap D E f h) (rigid_analytic E) (rigid_analytic D)

/-- The two orders of derived direct image for separated models. -/
@[expose] def RνFormalChangeIso (f : Y ⟶ Z) (hf : f ≫ q = p) :
    RνFormal A D ⋙ derivedPush (formalZariski q) (formalZariski p) A (formalOpenMap f hf) ≅
      derivedPush JE JD A (U f hf) ⋙ RνFormal A E := by
  have := Functor.isContinuous_comp (ν_formal E) (U f hf) (formalZariski q) JE JD
  exact (derivedPushTriangle (formalZariski q) (formalZariski p) JD A (formalOpenMap f hf)
    (ν_formal D) _ (formalMap_νChange D E f hf).symm).symm ≪≫
      @asIso _ _ _ _ _ (derivedPushComparison_isIso (formalZariski q) JE JD A (ν_formal E)
        (U f hf) _ (Iso.refl _))

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated q]

local notation "JD" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "m" f:max h:max => (formalMap D E f h :
  ModelCover.rigid D ⟶ ModelCover.rigid E)
local notation "U" f:max h:max => proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
  (m f h) (rigid_analytic E) (rigid_analytic D)

/-- The map of derived p-completed coefficients. -/
@[expose] def formalPeriodComplex_pullback (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalPeriodComplex c E ⟶
      (derivedPush JE JD (ULift.{1} (Ainf c)) (U f hf)).obj (formalPeriodComplex c D) := by
  have := completeTowerInjectives JE (ULift.{1} (Ainf c))
  have := completeTowerInjectives JD (ULift.{1} (Ainf c))
  have := towerLimitAdditive (M := Sheaf JE (ModuleCat.{1} (ULift.{1} (Ainf c))))
  have := towerLimitAdditive (M := Sheaf JD (ModuleCat.{1} (ULift.{1} (Ainf c))))
  rw [formalPeriodComplex_eq, formalPeriodComplex_eq, completeDerived_eq, completeDerived_eq]
  exact koszulCompletionPush JE JD (ULift.{1} (Ainf c)) (U f hf) l.val
    (periodModule_pullback c D E f hf)

/-- Pull back the derived direct image, before décalage. -/
@[expose] def formalBeforeEta [AlgebraicGeometry.IsSeparated p] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (formalPull (ULift.{1} (Ainf c)) f hf).obj
      ((RνFormal _ E).obj (formalPeriodComplex c E)) ⟶
      (RνFormal _ D).obj (formalPeriodComplex c D) :=
  ((formalPullAdjunction _ f hf).homEquiv _ _).symm
    ((RνFormal _ E).map (formalPeriodComplex_pullback c D E f hf) ≫
      (RνFormalChangeIso _ D E f hf).inv.app (formalPeriodComplex c D))

end

section

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B)
    [u.IsContinuous J K] [RepresentablyFlat u]

/-- Identification of the two definitions of sheaf décalage. -/
@[expose] def LηIso (J' : GrothendieckTopology C) :
    Lη J' A x ≅ sheafifiedEta J' A x :=
  eqToIso (Lη_eq J' A x)

/-- The natural map comparing inverse image of décalage to décalage
of the inverse image. -/
@[expose] def LηPull :
    Lη J A x ⋙ derivedPull J K A u ⟶ derivedPull J K A u ⋙ Lη K A x :=
  (Functor.isoWhiskerRight (LηIso A x J) (derivedPull J K A u)).hom ≫
    sheafifiedEtaPull J K A x u ≫
      (Functor.isoWhiskerLeft (derivedPull J K A u) (LηIso A x K)).inv

/-- Cohomology of Lη commutes with inverse image along any of these site maps. -/
def LηPullCohomologyIso (i : ℤ) :
    (Lη J A x ⋙ derivedPull J K A u) ⋙ DerivedCategory.homologyFunctor (Sheaf K (ModuleCat.{1} A)) i ≅
    (derivedPull J K A u ⋙ Lη K A x) ⋙ DerivedCategory.homologyFunctor (Sheaf K (ModuleCat.{1} A)) i :=
  Functor.isoWhiskerRight (Functor.isoWhiskerRight (LηIso A x J) (derivedPull J K A u)) _ ≪≫
    etaPullCohomologyIso J K A x u i ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (derivedPull J K A u) (LηIso A x K).symm) _

/-- Transport invertibility through the identification of the two definitions. -/
theorem LηPull_isIso_of [IsIso (sheafifiedEtaPull J K A x u)] :
    IsIso (LηPull J K A x u) := by
  unfold LηPull
  infer_instance

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated q]

/-- Apply the décalage comparison on the formal Zariski site to the
pullback on derived direct images of completed periods. -/
@[expose] def AΩ_formal_pullback [AlgebraicGeometry.IsSeparated p] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (formalPull (ULift.{1} (Ainf c)) f hf).obj (AΩ_formal c E) ⟶ AΩ_formal c D :=
  (LηPull (formalZariski q) (formalZariski p) _ (periodMu c) (formalOpenMap f hf)).app
    ((RνFormal _ E).obj (formalPeriodComplex c E)) ≫
    (Lη (formalZariski p) _ (periodMu c)).map (formalBeforeEta c D E f hf)

/-- Compose pullback to the inverse image with the map of coefficients. -/
@[expose] def formalSections_pullback [AlgebraicGeometry.IsSeparated p] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalSections c E ⟶ formalSections c D :=
  formalSectionsToInverseImage c E f hf ≫
    (RΓ (formalZariski p) (ULift.{1} (Ainf c)) ⋙
      (ModuleCat.restrictScalars.{1}
        (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).map
          (AΩ_formal_pullback c D E f hf)

end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {M : D ⥤ E} {N : C ⥤ E} {P : D ⥤ C} {Q : E ⥤ D} {R : E ⥤ C}

private theorem adjointComposite (a : L ⊣ P) (b : M ⊣ Q) (d : N ⊣ R) (e : R ≅ Q ⋙ P)
    {X : C} {Y : D} {Z : E} (f : X ⟶ P.obj Y) (g : Y ⟶ Q.obj Z) (h : X ⟶ R.obj Z) :
    (d.homEquiv _ _).symm h =
      ((d.ofNatIsoRight e).leftAdjointUniq (a.comp b)).hom.app X ≫
        M.map ((a.homEquiv _ _).symm f) ≫ (b.homEquiv _ _).symm g ↔
    h ≫ e.hom.app Z = f ≫ P.map g := by
  let d' := d.ofNatIsoRight e
  let k : (L ⋙ M).obj X ⟶ Z := M.map ((a.homEquiv _ _).symm f) ≫ (b.homEquiv _ _).symm g
  have left : (d'.homEquiv X Z) ((d.homEquiv _ _).symm h) = h ≫ e.hom.app Z := by
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Equiv.apply_symm_apply]
  have right : (d'.homEquiv X Z) ((d'.leftAdjointUniq (a.comp b)).hom.app X ≫ k) =
      f ≫ P.map g := by
    rw [d'.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      ← Adjunction.homEquiv_unit, Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply, k]
    rw [b.homEquiv_naturality_left, Equiv.apply_symm_apply, a.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  exact (d'.homEquiv X Z).injective.eq_iff.symm.trans (by rw [left, right])

end

section

variable {C D E V : Type*} [Category* C] [Category* D] [Category* E] [Category* V]
    {L : C ⥤ D} {M : D ⥤ E} {N : C ⥤ E} (e : N ≅ L ⋙ M) {X : C} {Y : D} {Z : E}

private theorem etaComposite {S : C ⥤ C} {T : D ⥤ D} {U : E ⥤ E}
    (a : S ⋙ L ⟶ L ⋙ T) (b : T ⋙ M ⟶ M ⋙ U) (c : S ⋙ N ⟶ N ⋙ U)
    (f : L.obj X ⟶ Y) (g : M.obj Y ⟶ Z) (h : N.obj X ⟶ Z)
    (h₁ : h = e.hom.app X ≫ M.map f ≫ g)
    (h₂ : c.app X ≫ U.map (e.hom.app X) =
      e.hom.app (S.obj X) ≫ M.map (a.app X) ≫ b.app (L.obj X)) :
    c.app X ≫ U.map h =
      e.hom.app (S.obj X) ≫ M.map (a.app X ≫ T.map f) ≫ b.app Y ≫ U.map g := by
  have hb : M.map (T.map f) ≫ b.app Y = b.app (L.obj X) ≫ U.map (M.map f) := b.naturality f
  rw [h₁, U.map_comp, ← Category.assoc, h₂, U.map_comp, M.map_comp]
  simp only [Category.assoc, reassoc_of% hb]

private theorem sectionsComposite (P : D ⥤ V) (Q : E ⥤ V) (t : P ⟶ M ⋙ Q) {W : V}
    (a : W ⟶ P.obj (L.obj X)) (b : W ⟶ Q.obj (N.obj X))
    (f : L.obj X ⟶ Y) (g : M.obj Y ⟶ Z) (h : N.obj X ⟶ Z)
    (h₁ : h = e.hom.app X ≫ M.map f ≫ g)
    (h₂ : b ≫ Q.map (e.hom.app X) = a ≫ t.app (L.obj X)) :
    b ≫ Q.map h = (a ≫ P.map f) ≫ t.app Y ≫ Q.map g := by
  have ht : P.map f ≫ t.app Y = t.app (L.obj X) ≫ Q.map (M.map f) := t.naturality f
  rw [h₁, Q.map_comp, ← Category.assoc, h₂, Q.map_comp]
  simp only [Category.assoc, reassoc_of% ht]

end

section
variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
    [AlgebraicGeometry.IsSeparated r]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "H" D:max => Functor.obj (RνFormal A D) (formalPeriodComplex c D)
local notation "η" p:max => Lη (formalZariski p) A (periodMu c)
local notation "θ" f:max hf:max => LηPull _ _ A (periodMu c) (formalOpenMap f hf)
local notation "R" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))
local notation "G" p:max => (RΓ (formalZariski p) A ⋙ R)

/-- The direct image of the coefficient map across the specialization square. -/
@[expose] def beforeEtaPush (f : Y ⟶ Z) (hf : f ≫ q = p) :
    H E ⟶ (derivedPush (formalZariski q) (formalZariski p) A (formalOpenMap f hf)).obj (H D) :=
  (RνFormal A E).map (formalPeriodComplex_pullback c D E f hf) ≫
    (RνFormalChangeIso A D E f hf).inv.app (formalPeriodComplex c D)

/-- The actual coefficient pullback is adjoint to the direct image
comparison across the square of sites. -/
theorem formalBeforeEta_adj (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (formalPullAdjunction A f hf).homEquiv _ _ (formalBeforeEta c D E f hf) =
      beforeEtaPush c D E f hf :=
  Equiv.apply_symm_apply _ _

/-- Pullback composition before décalage is equivalent to the direct image
law with precisely the derived comparison used to define formalPullComp. -/
theorem formalBeforeEta_comp_iff
    (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p) :
    formalBeforeEta c D F (f ≫ g) hfg = (formalPullComp A f hf g hg).hom.app (H F) ≫
      (formalPull A f hf).map (formalBeforeEta c E F g hg) ≫ formalBeforeEta c D E f hf ↔
    beforeEtaPush c D F (f ≫ g) hfg ≫
      (derivedPushTriangle (formalZariski r) (formalZariski q) (formalZariski p) A
        (formalOpenMap g hg) (formalOpenMap f hf) (formalOpenMap (f ≫ g) hfg)
        (Iso.refl _)).hom.app (H D) =
    beforeEtaPush c E F g hg ≫
      (derivedPush (formalZariski r) (formalZariski q) A (formalOpenMap g hg)).map
        (beforeEtaPush c D E f hf) :=
  adjointComposite (formalPullAdjunction A g hg) (formalPullAdjunction A f hf)
    (formalPullAdjunction A (f ≫ g) hfg)
    (derivedPushTriangle (formalZariski r) (formalZariski q) (formalZariski p) A
      (formalOpenMap g hg) (formalOpenMap f hf) (formalOpenMap (f ≫ g) hfg) (Iso.refl _))
    (beforeEtaPush c E F g hg) (beforeEtaPush c D E f hf) (beforeEtaPush c D F (f ≫ g) hfg)

/-- Identity for formal AΩ given the identity computations on coefficients
and on the décalage comparison. -/
theorem AΩ_formal_pullback_id_of
    (hb : formalBeforeEta c D D (𝟙 Y) (Category.id_comp p) = (formalPullId A p).hom.app (H D))
    (hη : (θ (𝟙 Y) (Category.id_comp p)).app (H D) ≫
        (η p).map ((formalPullId A p).hom.app (H D)) =
      (formalPullId A p).hom.app (AΩ_formal c D)) :
    AΩ_formal_pullback c D D (𝟙 Y) (Category.id_comp p) =
      (formalPullId A p).hom.app (AΩ_formal c D) := by
  unfold AΩ_formal_pullback
  rw [hb]
  exact hη

/-- Identity on sections given the identity computations on AΩ and the
section map to inverse image. -/
theorem formalSections_pullback_id_of
    (ha : AΩ_formal_pullback c D D (𝟙 Y) (Category.id_comp p) =
      (formalPullId A p).hom.app (AΩ_formal c D))
    (hs : formalSectionsToInverseImage c D (𝟙 Y) (Category.id_comp p) =
      (G p).map ((formalPullId A p).inv.app (AΩ_formal c D))) :
    formalSections_pullback c D D (𝟙 Y) (Category.id_comp p) = 𝟙 _ := by
  unfold formalSections_pullback
  rw [ha, hs]
  exact ((G p).mapIso ((formalPullId A p).app (AΩ_formal c D))).inv_hom_id

/-- Composition for formal AΩ follows from the coefficient composition
law and compatibility of décalage with composition of inverse images. -/
theorem AΩ_formal_pullback_comp_of
    (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p)
    (hb : formalBeforeEta c D F (f ≫ g) hfg = (formalPullComp A f hf g hg).hom.app (H F) ≫
      (formalPull A f hf).map (formalBeforeEta c E F g hg) ≫ formalBeforeEta c D E f hf)
    (hη : (θ (f ≫ g) hfg).app (H F) ≫ (η p).map ((formalPullComp A f hf g hg).hom.app (H F)) =
      (formalPullComp A f hf g hg).hom.app (AΩ_formal c F) ≫ (formalPull A f hf).map ((θ g hg).app (H F)) ≫
        (θ f hf).app ((formalPull A g hg).obj (H F))) :
    AΩ_formal_pullback c D F (f ≫ g) hfg = (formalPullComp A f hf g hg).hom.app (AΩ_formal c F) ≫
      (formalPull A f hf).map (AΩ_formal_pullback c E F g hg) ≫
        AΩ_formal_pullback c D E f hf :=
  etaComposite (formalPullComp A f hf g hg) (X := H F)
    (θ g hg) (θ f hf) (θ (f ≫ g) hfg) _ _ _ hb hη

/-- Composition on formal sections follows by naturality on the intermediate
site once the two section comparisons and the AΩ composition law are known. -/
theorem formalSections_pullback_comp_of
    (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p)
    (ha : AΩ_formal_pullback c D F (f ≫ g) hfg = (formalPullComp A f hf g hg).hom.app (AΩ_formal c F) ≫
      (formalPull A f hf).map (AΩ_formal_pullback c E F g hg) ≫ AΩ_formal_pullback c D E f hf)
    (hs : formalSectionsToInverseImage c E f hf =
      (R).map ((formalPullSections A f hf).app (AΩ_formal c E)))
    (hc : formalSectionsToInverseImage c F (f ≫ g) hfg ≫
        (G p).map ((formalPullComp A f hf g hg).hom.app (AΩ_formal c F)) =
      formalSectionsToInverseImage c F g hg ≫
        (R).map ((formalPullSections A f hf).app ((formalPull A g hg).obj (AΩ_formal c F)))) :
    formalSections_pullback c D F (f ≫ g) hfg =
      formalSections_pullback c E F g hg ≫ formalSections_pullback c D E f hf := by
  unfold formalSections_pullback
  rw [hs]
  exact sectionsComposite (formalPullComp A f hf g hg) (X := AΩ_formal c F)
    (G q) (G p) (Functor.whiskerRight (formalPullSections A f hf) R)
    (formalSectionsToInverseImage c F g hg) (formalSectionsToInverseImage c F (f ≫ g) hfg)
    _ _ _ ha hc

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
