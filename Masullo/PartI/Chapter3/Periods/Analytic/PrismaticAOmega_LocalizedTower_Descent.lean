module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Principal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris

/-!
# Descent for complexes with exact terms

Paper: BMS Proposition 9.14, pp. 77–80. A complex of presheaves on the principal formal opens
satisfies descent for a covering by two opens as soon as each of its terms does. We apply this to
the presheaf of completed localizations and its reductions modulo `pᵏ`, in the form required by
the field `descent` of `SeparatedModel`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Ideal KummerTorus
open EtaleKummerTower Masullo.ADI.Scholze AOmega AOmega.FormalLeg DerivedCategory
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Terms

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] {b : B} {S : Sieve b}
  (q : PairSquare S)

/-- Exactness of `0 ⟶ F(b) ⟶ F(V) × F(W) ⟶ F(D) ⟶ 0` for one presheaf of modules. -/
structure TermExact (F : Bᵒᵖ ⥤ ModuleCat.{1} A) : Prop where
  injective : ∀ x, (FormalLeg.restrictPair q).app F x = 0 → x = 0
  glue : ∀ y, (pairDifference q).app F y = 0 → ∃ x, (FormalLeg.restrictPair q).app F x = y
  split : Function.Surjective ((pairDifference q).app F)

theorem TermExact.shortExact {F : Bᵒᵖ ⥤ ModuleCat.{1} A} (h : TermExact q F) :
    (ShortComplex.mk ((FormalLeg.restrictPair q).app F) ((pairDifference q).app F)
      (congrArg (fun r => r.app F) (restrictPair_difference q))).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro y
    constructor
    · exact h.glue y
    · rintro ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom
        (congrArg (fun r => r.app F) (restrictPair_difference q)) x
  · exact (injective_iff_map_eq_zero ((FormalLeg.restrictPair q).app F).hom).mpr h.injective
  · exact h.split

theorem TermExact.of_isZero {F : Bᵒᵖ ⥤ ModuleCat.{1} A} (h : IsZero F) : TermExact q F := by
  have hz (V : B) : Subsingleton (F.obj (op V)) :=
    ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff F).mp h (op V))
  refine ⟨fun x _ => (hz b).elim _ _, fun y _ => ⟨0, ?_⟩, fun y => ⟨0, (hz q.D).elim _ _⟩⟩
  exact Prod.ext ((hz q.V).elim _ _) ((hz q.W).elim _ _)

theorem TermExact.of_iso {F G : Bᵒᵖ ⥤ ModuleCat.{1} A} (h : TermExact q F) (e : F ≅ G) :
    TermExact q G := by
  have h₁ := h.shortExact
  let i := ShortComplex.isoMk (S₁ := ShortComplex.mk ((FormalLeg.restrictPair q).app F)
      ((pairDifference q).app F) (congrArg (fun r => r.app F) (restrictPair_difference q)))
    (S₂ := ShortComplex.mk ((FormalLeg.restrictPair q).app G)
      ((pairDifference q).app G) (congrArg (fun r => r.app G) (restrictPair_difference q)))
    (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapIso e)
    ((pairSections A q.V q.W).mapIso e)
    (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op q.D)).mapIso e)
    ((FormalLeg.restrictPair q).naturality e.hom) ((pairDifference q).naturality e.hom)
  have h₂ := ShortComplex.shortExact_of_iso i h₁
  exact ⟨(injective_iff_map_eq_zero ((FormalLeg.restrictPair q).app G).hom).mp
      ((ModuleCat.mono_iff_injective _).mp h₂.mono_f),
    (ShortComplex.moduleCat_exact_iff _).mp h₂.exact, (ModuleCat.epi_iff_surjective _).mp h₂.epi_g⟩

/-- Paper: BMS Proposition 9.14, pp. 77–80. A complex of presheaves satisfies descent for a
two-element covering if each of its terms does. -/
theorem descentAt_of_terms (E : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ)
    (h : ∀ i, TermExact q (E.X i)) : DescentAt S (Q.obj E) := by
  refine (descentAt_iff q E).mpr (coneExact_of_shortExact ?_)
  exact HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => (h i).shortExact

/-- Descent for a presheaf placed in degree zero. -/
theorem descentAt_single {F : Bᵒᵖ ⥤ ModuleCat.{1} A} (h : TermExact q F) :
    DescentAt S ((DerivedCategory.singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).obj F) := by
  refine DescentAt.of_iso (descentAt_of_terms q
    ((CochainComplex.singleFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).obj F) fun i => ?_)
    ((singleFunctorIsoCompQ (Bᵒᵖ ⥤ ModuleCat.{1} A) 0).app F).symm
  by_cases hi : i = 0
  · subst hi
    exact h.of_iso q (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F).symm
  · exact .of_isZero q (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 F i hi)

end Terms

section Modules

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A]

/-- The value of a ring presheaf as a module over a ring of constants, in the large universe. -/
@[expose] def liftedModule {R : Type} [CommRing R] (a : A →+* R) : ModuleCat.{1} A :=
  letI : Module A R := Module.compHom R a
  ModuleCat.of A (ULift.{1} R)

/-- A ring map compatible with the constants as a linear map. -/
@[expose] def liftedMap {R R' : Type} [CommRing R] [CommRing R'] (a : A →+* R) (a' : A →+* R')
    (f : R →+* R') (h : f.comp a = a') : liftedModule a ⟶ liftedModule a' :=
  letI : Module A R := Module.compHom R a
  letI : Module A R' := Module.compHom R' a'
  ModuleCat.ofHom
    { toFun := fun x => ULift.up (f x.down)
      map_add' := fun x y => congrArg ULift.up (map_add f x.down y.down)
      map_smul' := fun t x => congrArg ULift.up ((map_mul f (a t) x.down).trans
        (congrArg (· * f x.down) (DFunLike.congr_fun h t))) }

/-- A presheaf of rings with a compatible ring of constants, as a presheaf of modules. -/
@[expose] def constantModules (F : Bᵒᵖ ⥤ CommRingCat.{0}) (a : ∀ V, A →+* F.obj V)
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W) : Bᵒᵖ ⥤ ModuleCat.{1} A where
  obj V := liftedModule (a V)
  map i := liftedMap (a _) (a _) (F.map i).hom (h i)
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (ConcreteCategory.congr_hom (F.map_id V) x.down))
  map_comp i j := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (ConcreteCategory.congr_hom (F.map_comp i j) x.down))

/-- Exactness for a ring presheaf gives exactness for the presheaf of modules. -/
theorem constantModules_termExact {b : B} {S : Sieve b} (q : PairSquare S)
    (F : Bᵒᵖ ⥤ CommRingCat.{0}) (a : ∀ V, A →+* F.obj V)
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W)
    (he : PairExact (F.map q.iV.op).hom (F.map q.iW.op).hom (F.map q.dV.op).hom
      (F.map q.dW.op).hom) : TermExact q (constantModules F a h) where
  injective x hx := ULift.down_injective (he.injective x.down
    (congrArg (fun z => ULift.down (Prod.fst z)) hx) (congrArg (fun z => ULift.down (Prod.snd z)) hx))
  glue y hy := by
    obtain ⟨x, h₁, h₂⟩ := he.glue y.1.down y.2.down (sub_eq_zero.mp (congrArg ULift.down hy))
    exact ⟨ULift.up x, Prod.ext (congrArg ULift.up h₁) (congrArg ULift.up h₂)⟩
  split z := by
    obtain ⟨x, y, e⟩ := he.split z.down
    exact ⟨(ULift.up x, ULift.up y), congrArg ULift.up e⟩

end Modules

section Principal

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {S : Type} [CommRing S] {φ : 𝒪[c.C] →+* S} {T : Type} [CommRing T] (σ : S →+* T)
  {A : Type 1} [CommRing A] (a : A →+* T)

local notation "q" => (p : ℕ)
local notation "𝓑" => principalOpens φ

/-- The presheaf of completed localizations modulo `pᵏ`. -/
@[expose] def openReduction (k : ℕ) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} where
  obj b := CommRingCat.of ModK(q, k, OpenRing c σ b.unop)
  map i := CommRingCat.ofHom (modMap q k (openRestrict c σ (basis_le i.unop)))
  map_id _ := CommRingCat.hom_ext ((congrArg (modMap q k) (restrict_id _)).trans (modMap_id _ _ _))
  map_comp i j := CommRingCat.hom_ext ((congrArg (modMap q k)
    (restrict_comp (equation_unit c σ (basis_le i.unop)) (equation_unit c σ (basis_le j.unop))
      (equation_unit c σ (basis_le (i ≫ j).unop))).symm).trans (modMap_comp _ _ _ _).symm)

theorem openPresheaf_constants {V W : (BasisOpens 𝓑)ᵒᵖ} (i : V ⟶ W) :
    ((openPresheaf c σ).map i).hom.comp ((toOpen c σ V.unop).comp a) =
      (toOpen c σ W.unop).comp a :=
  RingHom.ext fun x => openRestrict_apply c σ (basis_le i.unop) (a x)

theorem openReduction_constants (k : ℕ) {V W : (BasisOpens 𝓑)ᵒᵖ} (i : V ⟶ W) :
    ((openReduction c σ k).map i).hom.comp
        ((Ideal.Quotient.mk (span {(q : OpenRing c σ V.unop) ^ k})).comp
          ((toOpen c σ V.unop).comp a)) =
      (Ideal.Quotient.mk (span {(q : OpenRing c σ W.unop) ^ k})).comp
        ((toOpen c σ W.unop).comp a) :=
  RingHom.ext fun x => (modMap_apply _ _ _ _).trans
    (congrArg (Ideal.Quotient.mk _) (openRestrict_apply c σ (basis_le i.unop) (a x)))

/-- The presheaf of completed localizations as a presheaf of modules over a ring mapping to
`T`. -/
@[expose] def openModules : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (openPresheaf c (φ := φ) σ) (fun V => (toOpen c σ V.unop).comp a)
    (openPresheaf_constants c σ a)

/-- The reductions modulo `pᵏ` as presheaves of modules. -/
@[expose] def openReductionModules (k : ℕ) : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (openReduction c (φ := φ) σ k)
    (fun V => (Ideal.Quotient.mk (span {(q : OpenRing c σ V.unop) ^ k})).comp
      ((toOpen c σ V.unop).comp a)) (openReduction_constants c σ a k)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Descent for the completed localizations and every
covering of a principal open by two principal opens. -/
theorem openModules_descent {b V W : BasisOpens 𝓑} (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) : DescentAt (pairSieve b V W)
      ((DerivedCategory.singleFunctor _ 0).obj (openModules c (φ := φ) σ a)) :=
  descentAt_single (pairSquare (principalOpens_inter φ) b V W hV hW)
    (constantModules_termExact (pairSquare (principalOpens_inter φ) b V W hV hW)
      (openPresheaf c σ) _ (openPresheaf_constants c σ a) (open_pairExact c σ hV hW hb))

/-- Paper: BMS Proposition 9.14, pp. 77–80. Descent for the reductions modulo `pᵏ` and every
covering of a principal open by two principal opens. -/
theorem openReductionModules_descent (k : ℕ) {b V W : BasisOpens 𝓑} (hV : V.open ≤ b.open)
    (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) : DescentAt (pairSieve b V W)
      ((DerivedCategory.singleFunctor _ 0).obj (openReductionModules c (φ := φ) σ a k)) :=
  descentAt_single (pairSquare (principalOpens_inter φ) b V W hV hW)
    (constantModules_termExact (pairSquare (principalOpens_inter φ) b V W hV hW)
      (openReduction c σ k) _ (openReduction_constants c σ a k) (open_pairExact_mod c σ hV hW hb k))

end Principal

end Masullo.Foundations.PrismaticSite.LocalizedTower
