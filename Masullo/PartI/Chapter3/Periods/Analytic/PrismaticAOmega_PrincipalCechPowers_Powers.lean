module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Category

/-!
# The Čech powers of the localized Kummer towers

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. Let `F` be a very small
frame of `E`. For every `f` in `𝒪_C ⊗ E` we consider the fibre powers of the localized pro-object
`overObject c F f` over the open `|f| = 1`. Together they form a diagram over the product of the
poset of principal formal opens and the simplex category. The empty open is allowed.

* `overPowers`: the fibre powers with their presentation by the powers of the finite levels.
* `cechToOpen_fibre`, `cechProj_power`: they are fibre powers over the open `|f| = 1`, and they are
  also the products of copies of `overObject c F f` in the pro-étale site.
* `cechMap`, `cechDiagram`: restriction to a smaller open together with a simplicial operator.
* `cechAugmentation`: the augmentation to the opens `|f| = 1`.

The comparison with the powers of the fixed frame is in the file `_Frame`, and the Kummer action on
the factors is in the file `_Twist`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber TopologicalSpace
open Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance cechFibreLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Cover

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

/-- The projections of the localized levels to the affine generic fibre. -/
@[expose] def overLegs : overTower c F f ⟶ (baseStages (AnalyticEtale.base hX)).F where
  app _ := (AnalyticEtale.baseIsTerminal hX).from _
  naturality _ _ _ := (AnalyticEtale.baseIsTerminal hX).hom_ext _ _

/-- The projection of level zero of the localized tower to the affine generic fibre. -/
@[expose] def overBaseMap : (overTower c F f).obj (op 0) ⟶ AnalyticEtale.base hX :=
  (AnalyticEtale.baseIsTerminal hX).from _

/-- The projection of the localized pro-object to the affine generic fibre. -/
@[expose] def overCover : overObject c F f ⟶ (ν_X Xₐ hX).obj (AnalyticEtale.base hX) :=
  sequenceProjection Dₓ (overTower c F f) (overTower_step c F f) ≫ (ν Dₓ).map (overBaseMap c F f)

theorem overLegs_represents : (sequenceStages (overTower c F f)).Represents
    (baseStages (AnalyticEtale.base hX)) (overCover c F f).hom (overLegs c F f) := by
  intro i
  let t := (homOfLE (Nat.zero_le i.unop)).op
  have h := (Cone.mk _ (sequenceStages (overTower c F f)).π).w t
  have e : (overLegs c F f).app i = (overTower c F f).map t ≫ overBaseMap c F f :=
    (AnalyticEtale.baseIsTerminal hX).hom_ext _ _
  change (towerProjection (overTower c F f) ≫ (constPro _).map (overBaseMap c F f)) ≫ 𝟙 _ = _
  erw [Category.comp_id, e, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (constPro _).map (overBaseMap c F f)) h.symm

theorem overCover_isProEtale : IsProEtale Dₓ (overCover c F f).hom :=
  (IsProEtale Dₓ).comp_mem (towerProjection (overTower c F f)) ((constPro _).map (overBaseMap c F f))
    (projection_isProEtale (overTower c F f) Dₓ (sequence_transitions Dₓ _ (overTower_step c F f)))
    (const_isProEtale Dₓ (AnalyticEtale.etale_map hX (overBaseMap c F f)))

/-- The inclusion of the open `|f| = 1` on the pro-étale site. -/
@[expose] def openToBase : (ν_X Xₐ hX).obj (openObject c f) ⟶
    (ν_X Xₐ hX).obj (AnalyticEtale.base hX) :=
  (ν_X Xₐ hX).map ((AnalyticEtale.baseIsTerminal hX).from (openObject c f))

/-- The affine generic fibre is a terminal object of the pro-étale site. -/
@[expose] def proTerminal : IsTerminal ((ν_X Xₐ hX).obj (AnalyticEtale.base hX)) :=
  (AnalyticEtale.baseIsTerminal hX).isTerminalObj (ν_X Xₐ hX)

theorem openToBase_mono : Mono (openToBase c f) :=
  ⟨fun _ _ _ => proOpen_unique c _ _⟩

theorem overToOpen_base : overToOpen c F f ≫ openToBase c f = overCover c F f :=
  (proTerminal c).hom_ext _ _

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The Čech powers of the localized pro-object at
`f`. The power of degree `k` has `k + 1` factors. It is presented by the powers of the finite
levels. -/
def overPowers (k : ℕ) : PowerPresentation Dₓ (overCover c F f) (sequenceStages (overTower c F f))
    (overLegs c F f) k :=
  (simultaneousPowers Dₓ (overCover c F f) (sequenceStages (overTower c F f)) (overLegs c F f)
    (analyticFibreProducts Xₐ hX) (overCover_isProEtale c F f) (overLegs_represents c F f)
      (AnalyticEtale.baseIsTerminal hX) k).some

/-- The underlying pro-étale object of the Čech power of degree `k`. -/
@[expose] def cechObject (k : ℕ) : AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E) := (overPowers c F f k).Z

/-- The projections of the Čech power to its factors. -/
@[expose] def cechProj (k : ℕ) (t : Fin (k+1)) : cechObject c F f k ⟶ overObject c F f :=
  (overPowers c F f k).proj t

/-- The projections exhibit the Čech power as a product of copies of the localized pro-object. -/
theorem cechProj_power (k : ℕ) : IsPower (cechProj c F f k) := (overPowers c F f k).power

/-- The projection of a Čech power to the open `|f| = 1`. -/
@[expose] def cechToOpen (k : ℕ) : cechObject c F f k ⟶ (ν_X Xₐ hX).obj (openObject c f) :=
  cechProj c F f k 0 ≫ overToOpen c F f

/-- All projections of a Čech power give the same map to the open `|f| = 1`. -/
theorem cechToOpen_proj (k : ℕ) (t : Fin (k+1)) :
    cechProj c F f k t ≫ overToOpen c F f = cechToOpen c F f k := proOpen_unique c _ _

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The Čech power is the iterated fibre product of
the covering `overToOpen c F f` of the open `|f| = 1`. -/
theorem cechToOpen_fibre (k : ℕ) : IsFibrePower (overToOpen c F f) k (cechToOpen c F f k) := by
  have := openToBase_mono c f
  have h : IsFibrePower (overToOpen c F f ≫ openToBase c f) k (overPowers c F f k).g :=
    (overToOpen_base c F f).symm ▸ (overPowers c F f k).fibre
  obtain ⟨g, -, hg⟩ := isFibrePower_of_mono h
  exact (proOpen_unique c g (cechToOpen c F f k)) ▸ hg

/-- The Čech powers have the universal property of fibre products over the open `|f| = 1`. The
condition that the components agree on the open is automatic. -/
theorem cechObject_lift (k : ℕ) {T : AnalyticProEtale Xₐ hX}
    (u : Fin (k+1) → (T ⟶ overObject c F f)) :
    (∀ s t, u s ≫ overToOpen c F f = u t ≫ overToOpen c F f) ∧
      ∃! v : T ⟶ cechObject c F f k, ∀ t, v ≫ cechProj c F f k t = u t :=
  ⟨fun _ _ => proOpen_unique c _ _, cechProj_power c F f k T u⟩

end Cover

section Maps

variable {f g h : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj} {k l m : ℕ}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Restriction from `D(f)` to `D(g)` together with a map
`σ` of the sets of factors. -/
@[expose] def cechMap (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1)) :
    cechObject c F g l ⟶ cechObject c F f k :=
  powerLift (cechProj_power c F f k) fun t => cechProj c F g l (σ t) ≫ overRestrict c F i

theorem cechMap_proj (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1))
    (t : Fin (k+1)) : cechMap c F i σ ≫ cechProj c F f k t =
      cechProj c F g l (σ t) ≫ overRestrict c F i := powerLift_proj _ _ t

theorem cechMap_id (i : principalOpen ψ f ≤ principalOpen ψ f) :
    cechMap c F i (id : Fin (k+1) → Fin (k+1)) = 𝟙 _ :=
  (cechProj_power c F f k).ext fun t => by
    rw [cechMap_proj, overRestrict_id, Category.comp_id, Category.id_comp, id]

theorem cechMap_comp (i : principalOpen ψ g ≤ principalOpen ψ f)
    (j : principalOpen ψ h ≤ principalOpen ψ g) (σ : Fin (k+1) → Fin (l+1))
    (τ : Fin (l+1) → Fin (m+1)) :
    cechMap c F (j.trans i) (τ ∘ σ) = cechMap c F j τ ≫ cechMap c F i σ :=
  (cechProj_power c F f k).ext fun t => by
    rw [cechMap_proj, Category.assoc, cechMap_proj, ← Category.assoc, cechMap_proj, Category.assoc,
      ← overRestrict_comp, Function.comp_apply]

/-- For a fixed `f` the maps are the selections of factors in the presentation. -/
theorem cechMap_select (i : principalOpen ψ f ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1)) :
    cechMap c F i σ = (overPowers c F f k).select (overPowers c F f l) σ :=
  (cechProj_power c F f k).ext fun t => (cechMap_proj c F i σ t).trans
    (((congrArg (_ ≫ ·) (overRestrict_id c F i)).trans (Category.comp_id _)).trans
      (PowerPresentation.select_proj (overPowers c F f k) (overPowers c F f l) σ t).symm)

/-- The description of the maps on the finite levels. -/
@[expose] def cechStages (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1)) :
    (overPowers c F g l).W.F ⟶ (overPowers c F f k).W.F :=
  intoStages (overPowers c F f k) (overPowers c F g l).W fun t =>
    (overPowers c F g l).leg (σ t) ≫ overTowerRestrict c F i

theorem cechMap_represents (i : principalOpen ψ g ≤ principalOpen ψ f)
    (σ : Fin (k+1) → Fin (l+1)) : (overPowers c F g l).W.Represents (overPowers c F f k).W
      (cechMap c F i σ).hom (cechStages c F i σ) :=
  into_represents _ _ _ _ fun t =>
    represents_comp ((overPowers c F g l).represents (σ t)) (towerMap_represents _)

/-- The maps between the Čech powers lie over the inclusions of the opens. -/
theorem cechMap_open (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1)) :
    cechMap c F i σ ≫ cechToOpen c F f k =
      cechToOpen c F g l ≫ (ν_X Xₐ hX).map (openRestrict c i) := proOpen_unique c _ _

end Maps

section Diagram

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. The Čech powers of
the localized Kummer towers, as a diagram over the product of the poset of principal formal opens
and the simplex category. The empty open is included. -/
@[expose] def cechDiagram : BasisOpens 𝓑 × SimplexCategoryᵒᵖ ⥤ AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E) where
  obj x := cechObject c F (equation c x.1) x.2.unop.len
  map a := cechMap c F (equation_le c a.1) a.2.unop.toOrderHom
  map_id _ := cechMap_id c F _
  map_comp a a' := cechMap_comp c F (equation_le c a'.1) (equation_le c a.1)
    a'.2.unop.toOrderHom a.2.unop.toOrderHom

/-- The Čech powers with a fixed number of factors, on all principal formal opens. -/
@[expose] def cechPower : SimplicialObject (BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E)) :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ cechDiagram c F)

/-- The Čech nerve of the localized tower over one principal formal open. -/
@[expose] def cechNerve (b : BasisOpens 𝓑) : SimplicialObject (AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E)) := (Functor.curry.obj (cechDiagram c F)).obj b

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The augmentation of the Čech diagram to the opens
`|f| = 1`. -/
@[expose] def cechAugmentation :
    cechDiagram c F ⟶ CategoryTheory.Prod.fst _ _ ⋙ chosenProDiagram c E where
  app x := cechToOpen c F (equation c x.1) x.2.unop.len
  naturality _ _ _ := proOpen_unique c _ _

/-- Maps from any diagram to the diagram of the opens are unique, so the augmentation is the only
one. -/
theorem cechAugmentation_unique
    (a : cechDiagram c F ⟶ CategoryTheory.Prod.fst _ _ ⋙ chosenProDiagram c E) :
    a = cechAugmentation c F := NatTrans.ext (funext fun _ => proOpen_unique c _ _)

/-- For every number of factors the augmentation of the powers on all principal opens. -/
@[expose] def powerAugmentation (n : SimplexCategoryᵒᵖ) :
    (cechPower c F).obj n ⟶ chosenProDiagram c E where
  app b := cechToOpen c F (equation c b) n.unop.len
  naturality _ _ _ := proOpen_unique c _ _

theorem powerAugmentation_map {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m) :
    (cechPower c F).map σ ≫ powerAugmentation c F m = powerAugmentation c F n :=
  NatTrans.ext (funext fun _ => proOpen_unique c _ _)

end Diagram

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
