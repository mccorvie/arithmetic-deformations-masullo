module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris_Square
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris_Eta
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Evaluation

/-!
# Décalage and descent for a two-element covering

Paper: BMS Proposition 9.14, pp. 77–80, and BhattBMS Lemma 5.14, p. 25. Let `P` be a complex of
presheaves satisfying descent for a covering of `b` by `V` and `W`. Then `Lη_f P` satisfies
descent for the same covering exactly when the classes in `H(P(b)/f)` vanishing on `V` and `W`
form an acyclic complex under the Bockstein.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory CochainComplex
open Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

section Strict

variable {A : Type 1} [CommRing A] (f : A)

theorem eta_quasiIso {K L : CochainComplex (ModuleCat.{1} A) ℤ} (g : K ⟶ L) (hg : QuasiIso g) :
    QuasiIso ((etaComplex f).map g) := by
  have h := (isIso_Q_map_iff_quasiIso _ g).mpr hg
  exact (isIso_Q_map_iff_quasiIso _ _).mp ((NatIso.isIso_map_iff (moduleLEtaFactors f) g).mp
    (inferInstanceAs (IsIso ((moduleLEta f).map (Q.map g)))))

theorem koszulMod_quasiIso {K L : CochainComplex (ModuleCat.{1} A) ℤ} (g : K ⟶ L)
    (hg : QuasiIso g) : QuasiIso ((koszulModComplex f).map g) := by
  have h := (isIso_Q_map_iff_quasiIso _ g).mpr hg
  exact (isIso_Q_map_iff_quasiIso _ _).mp ((NatIso.isIso_map_iff (koszulModFactors f) g).mp
    (inferInstanceAs (IsIso ((koszulMod f).map (Q.map g)))))

private theorem hmap_comp {K L M : CochainComplex (ModuleCat.{1} A) ℤ} (g : K ⟶ L) (h : L ⟶ M)
    (i : ℤ) (x : (koszulModObj f K).homology i) :
    HomologicalComplex.homologyMap ((koszulModComplex f).map (g ≫ h)) i x =
      HomologicalComplex.homologyMap ((koszulModComplex f).map h) i
        (HomologicalComplex.homologyMap ((koszulModComplex f).map g) i x) := by
  rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
  rfl

private theorem hmap_bijective {K L : CochainComplex (ModuleCat.{1} A) ℤ} (g : K ⟶ L)
    (hg : QuasiIso g) (i : ℤ) : Function.Bijective
      (HomologicalComplex.homologyMap ((koszulModComplex f).map g) i) := by
  have := koszulMod_quasiIso f g hg
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap ((koszulModComplex f).map g) i)

private theorem beta_natural {K L : CochainComplex (ModuleCat.{1} A) ℤ} (g : K ⟶ L) (i : ℤ)
    (x : (koszulModObj f K).homology i) :
    HomologicalComplex.homologyMap ((koszulModComplex f).map g) (i + 1) (bocksteinHom f K i x) =
      bocksteinHom f L i (HomologicalComplex.homologyMap ((koszulModComplex f).map g) i x) :=
  ConcreteCategory.congr_hom (bocksteinHom_natural f g i) x

/-- Exactness of the killed classes is invariant under quasi-isomorphisms. -/
theorem bocksteinExact_iff {K K' L L' : CochainComplex (ModuleCat.{1} A) ℤ} {g : K ⟶ L}
    {g' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L') (ha : QuasiIso a) (hb : QuasiIso b)
    (h : g ≫ b = a ≫ g') : BocksteinExact f g ↔ BocksteinExact f g' := by
  have hz (i) (x : (koszulModObj f K).homology i) :
      HomologicalComplex.homologyMap ((koszulModComplex f).map g) i x = 0 ↔
        HomologicalComplex.homologyMap ((koszulModComplex f).map g') i
          (HomologicalComplex.homologyMap ((koszulModComplex f).map a) i x) = 0 := by
    rw [← hmap_comp, ← h, hmap_comp]
    exact ⟨fun e => (congrArg _ e).trans (map_zero _),
      fun e => (hmap_bijective f b hb i).1 (e.trans (map_zero _).symm)⟩
  have hβ (i) (x : (koszulModObj f K).homology i) : bocksteinHom f K i x = 0 ↔
      bocksteinHom f K' i
        (HomologicalComplex.homologyMap ((koszulModComplex f).map a) i x) = 0 := by
    rw [← beta_natural]
    exact ⟨fun e => (congrArg _ e).trans (map_zero _),
      fun e => (hmap_bijective f a ha _).1 (e.trans (map_zero _).symm)⟩
  constructor
  · intro H i x' hx hb'
    obtain ⟨x, rfl⟩ := (hmap_bijective f a ha _).2 x'
    obtain ⟨y, hy, e⟩ := H i x ((hz _ x).mpr hx) ((hβ _ x).mpr hb')
    exact ⟨_, (hz _ y).mp hy, (beta_natural f a i y).symm.trans (congrArg _ e)⟩
  · intro H i x hx hb'
    obtain ⟨y', hy, e⟩ := H i _ ((hz _ x).mp hx) ((hβ _ x).mp hb')
    obtain ⟨y, rfl⟩ := (hmap_bijective f a ha _).2 y'
    exact ⟨y, (hz _ y).mpr hy, (hmap_bijective f a ha _).1 ((beta_natural f a i y).trans e)⟩

end Strict

section Presheaf

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] (f : A)

/-- A presheaf of complexes is a complex of presheaves. -/
@[expose] def assemblePresheaf :
    (Bᵒᵖ ⥤ CochainComplex (ModuleCat.{1} A) ℤ) ⥤ CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ where
  obj F :=
    { X := fun i => F ⋙ HomologicalComplex.eval _ _ i
      d := fun i j => { app := fun s => (F.obj s).d i j,
                         naturality := fun _ _ g => (F.map g).comm i j }
      shape := fun i j h => NatTrans.ext (funext fun s => (F.obj s).shape i j h)
      d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun s => (F.obj s).d_comp_d i j k) }
  map g :=
    { f := fun i => Functor.whiskerRight g (HomologicalComplex.eval _ _ i)
      comm' := fun i j _ => NatTrans.ext (funext fun s => (g.app s).comm i j) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Objectwise strict décalage of a complex of presheaves. -/
@[expose] def etaPresheaf (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  assemblePresheaf.obj
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj J ⋙ etaComplex f)

private def upDownMap (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    assemblePresheaf.obj (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj J ⋙ leta f) ⟶
      etaPresheaf f J :=
  assemblePresheaf.map (Functor.whiskerLeft _ (Functor.whiskerRight freeCounit (etaComplex f)))

private theorem upDownMap_quasiIso (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    QuasiIso (upDownMap f J) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro s
  exact eta_quasiIso f _ (freeCounit_quasiIso
    ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj J).obj s))

private theorem upDown_eq (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    (((Functor.whiskeringLeft Bᵒᵖ (AsSmall.{1} Bᵒᵖ) (ModuleCat.{1} A)).obj
      AsSmall.up).mapHomologicalComplex (.up ℤ)).obj ((etaDiagram (AsSmall.{1} Bᵒᵖ) f).obj
        ((((Functor.whiskeringLeft (AsSmall.{1} Bᵒᵖ) Bᵒᵖ (ModuleCat.{1} A)).obj
          AsSmall.down).mapHomologicalComplex (.up ℤ)).obj J)) =
    assemblePresheaf.obj
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj J ⋙ leta f) := rfl

/-- Derived décalage of presheaves is computed by strict décalage. -/
theorem presheafEta_strict (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    Nonempty ((presheafEta B A f).obj (Q.obj J) ≅ Q.obj (etaPresheaf f J)) := by
  let i := (Functor.whiskeringLeft (AsSmall.{1} Bᵒᵖ) Bᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Bᵒᵖ (AsSmall.{1} Bᵒᵖ) (ModuleCat.{1} A)).obj AsSmall.up
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (upDownMap_quasiIso f J)
  exact ⟨(derivedEtaDiagram _ f ⋙ r.mapDerivedCategory).mapIso
      (i.mapDerivedCategoryFactors.app J) ≪≫
    r.mapDerivedCategory.mapIso ((diagramFactors f).app _) ≪≫
    r.mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (eqToIso (upDown_eq f J)) ≪≫
    asIso (Q.map (upDownMap f J))⟩

variable {b : B} {S : Sieve b} (q : PairSquare S)

private def pairTerm (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) (i : ℤ) :
    etaTerm f (pairSequence q J).X₂ i →ₗ[A]
      (etaTerm f (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op q.V)).mapHomologicalComplex
        (.up ℤ) |>.obj J) i ×
      etaTerm f (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op q.W)).mapHomologicalComplex
        (.up ℤ) |>.obj J) i) where
  toFun x := (⟨(x.val.1.1, x.val.2.1), congrArg Prod.fst x.property.1,
    congrArg Prod.fst x.property.2⟩, ⟨(x.val.1.2, x.val.2.2), congrArg Prod.snd x.property.1,
    congrArg Prod.snd x.property.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pairEta (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    (etaSequence f (pairSequence q J)).X₂ ⟶ (pairSequence q (etaPresheaf f J)).X₂ where
  f i := ModuleCat.ofHom (pairTerm f q J i)
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h₁ := ConcreteCategory.congr_hom (etaObj_d f (pairSequence q J).X₂ i) x
    have h₂ := ConcreteCategory.congr_hom (etaObj_d f
      (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op q.V)).mapHomologicalComplex (.up ℤ) |>.obj J) i)
      (pairTerm f q J i x).1
    have h₃ := ConcreteCategory.congr_hom (etaObj_d f
      (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op q.W)).mapHomologicalComplex (.up ℤ) |>.obj J) i)
      (pairTerm f q J i x).2
    exact (Prod.ext h₂ h₃).trans (congrArg (pairTerm f q J (i + 1)) h₁).symm

private theorem pairEta_iso (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    IsIso (pairEta f q J) := by
  have (i : ℤ) : IsIso ((pairEta f q J).f i) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y h
      exact Subtype.ext (Prod.ext
        (Prod.ext (congrArg (fun z => z.1.val.1) h) (congrArg (fun z => z.2.val.1) h))
        (Prod.ext (congrArg (fun z => z.1.val.2) h) (congrArg (fun z => z.2.val.2) h)))
    · rintro ⟨x, y⟩
      exact ⟨⟨((x.val.1, y.val.1), (x.val.2, y.val.2)), Prod.ext x.property.1 y.property.1,
        Prod.ext x.property.2 y.property.2⟩, rfl⟩
  exact HomologicalComplex.Hom.isIso_of_components _

private def etaPairMap (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    etaSequence f (pairSequence q J) ⟶ pairSequence q (etaPresheaf f J) where
  τ₁ := 𝟙 _
  τ₂ := pairEta f q J
  τ₃ := 𝟙 _
  comm₁₂ := rfl
  comm₂₃ := rfl

/-- Strict décalage commutes with the sequence of sections of a two-element covering. -/
theorem etaPresheaf_coneExact_iff (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    ConeExact (pairSequence q (etaPresheaf f J)) ↔
      ConeExact (etaSequence f (pairSequence q J)) := by
  have := pairEta_iso f q J
  exact (coneExact_iff (etaPairMap f q J) (inferInstanceAs (QuasiIso (𝟙 _)))
    (inferInstanceAs (QuasiIso (pairEta f q J))) (inferInstanceAs (QuasiIso (𝟙 _)))).symm

/-- For injective terms and an exact sequence of sections, décalage of the sequence is exact
precisely when the classes killed on the covering are acyclic under the Bockstein. -/
theorem eta_pair_injective (J : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ)
    (hJ : ∀ n, Injective (J.X n)) (h : ConeExact (pairSequence q J)) :
    ConeExact (etaSequence f (pairSequence q J)) ↔ BocksteinExact f (pairSequence q J).f := by
  have hk := (pairSequence_coneExact_iff_quasiIso q J hJ).mp h
  let u : etaSequence f (pairSequence q J) ⟶ etaSequence f (compatiblePairs q J) :=
    { τ₁ := (etaComplex f).map (toCompatiblePairs q J)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := ((etaComplex f).map_comp _ _).symm.trans
        ((congrArg (etaComplex f).map (toCompatiblePairs_comp q J)).trans (Category.comp_id _).symm)
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  refine (coneExact_iff u (eta_quasiIso f _ hk) (inferInstanceAs (QuasiIso (𝟙 _)))
    (inferInstanceAs (QuasiIso (𝟙 _)))).trans
    ((eta_coneExact_iff f (compatiblePairs_shortExact q J hJ)).trans ?_)
  exact (bocksteinExact_iff f (toCompatiblePairs q J) (𝟙 _) hk (inferInstanceAs (QuasiIso (𝟙 _)))
    ((Category.comp_id _).trans (toCompatiblePairs_comp q J).symm)).symm

/-- Descent for the décalage of a complex of presheaves satisfying descent, on a strict
representative. -/
theorem descentAt_eta_strict (E : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ)
    (h : DescentAt S (Q.obj E)) : DescentAt S ((presheafEta B A f).obj (Q.obj E)) ↔
      BocksteinExact f (pairSequence q E).f := by
  obtain ⟨J, j, hj, _, hJ⟩ := exists_injective_model E
  have hq : IsIso (Q.map j) := (isIso_Q_map_iff_quasiIso _ _).mpr hj
  obtain ⟨e⟩ := presheafEta_strict f J
  let e' := (presheafEta B A f).mapIso (asIso (Q.map j)) ≪≫ e
  have hJ' := (descentAt_iff q J).mp (h.of_iso (asIso (Q.map j)))
  have h₁ : DescentAt S ((presheafEta B A f).obj (Q.obj E)) ↔
      DescentAt S (Q.obj (etaPresheaf f J)) := ⟨fun h => h.of_iso e', fun h => h.of_iso e'.symm⟩
  rw [h₁, descentAt_iff q, etaPresheaf_coneExact_iff, eta_pair_injective f q J hJ hJ']
  exact (bocksteinExact_iff f (pairSequenceMap q j).τ₁ (pairSequenceMap q j).τ₂
    (inferInstanceAs (QuasiIso ((((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj
      (op b)).mapHomologicalComplex (.up ℤ)).map j)))
    (inferInstanceAs (QuasiIso (((pairSections A q.V q.W).mapHomologicalComplex (.up ℤ)).map j)))
    (pairSequenceMap q j).comm₁₂.symm).symm

end Presheaf

section Intrinsic

variable {A : Type 1} [CommRing A] (f : A)

private def strictBockstein (i : ℤ) :
    koszulModComplex f ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{1} A) (.up ℤ) i ⟶
      koszulModComplex f ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{1} A) (.up ℤ) (i + 1) where
  app K := bocksteinHom f K i
  naturality _ _ g := (bocksteinHom_natural f g i).symm

/-- Paper: BhattBMS Construction 5.6, p. 23. The Bockstein on the cohomology of the derived
reduction modulo `f`. -/
def modBockstein (i : ℤ) : modHomology f i ⟶ modHomology f (i + 1) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso (ModuleCat.{1} A) (.up ℤ))
    (Q ⋙ modHomology f i) (Q ⋙ modHomology f (i + 1)) _ _
    ((modHomologyFactors f i).hom ≫ strictBockstein f i ≫ (modHomologyFactors f (i + 1)).inv)

/-- The Bockstein on a strict complex. -/
theorem modBockstein_strict (K : CochainComplex (ModuleCat.{1} A) ℤ) (i : ℤ) :
    (modBockstein f i).app (Q.obj K) ≫ (modHomologyFactors f (i + 1)).hom.app K =
      (modHomologyFactors f i).hom.app K ≫ bocksteinHom f K i := by
  have h : (modBockstein f i).app (Q.obj K) = (modHomologyFactors f i).hom.app K ≫
      bocksteinHom f K i ≫ (modHomologyFactors f (i + 1)).inv.app K :=
    Localization.liftNatTrans_app ..
  refine (congrArg (· ≫ (modHomologyFactors f (i + 1)).hom.app K) h).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Iso.inv_hom_id_app (modHomologyFactors f (i + 1)) K)).trans (Category.comp_id _))

/-- The classes modulo `f` killed by two maps form an acyclic complex under the Bockstein. -/
@[expose] def KilledExact {M N N' : DerivedCategory (ModuleCat.{1} A)} (u : M ⟶ N)
    (v : M ⟶ N') : Prop :=
  ∀ (i : ℤ) (x : (modHomology f (i + 1)).obj M),
    (modHomology f (i + 1)).map u x = 0 → (modHomology f (i + 1)).map v x = 0 →
    (modBockstein f (i + 1)).app M x = 0 →
    ∃ y : (modHomology f i).obj M, (modHomology f i).map u y = 0 ∧
      (modHomology f i).map v y = 0 ∧ (modBockstein f i).app M y = x

/-- No nonzero class modulo `f` is killed by both maps. -/
theorem killedExact_of_injective {M N N' : DerivedCategory (ModuleCat.{1} A)} (u : M ⟶ N)
    (v : M ⟶ N') (h : ∀ (i : ℤ) (x : (modHomology f i).obj M),
      (modHomology f i).map u x = 0 → (modHomology f i).map v x = 0 → x = 0) :
    KilledExact f u v := by
  intro i x hu hv _
  exact ⟨0, map_zero _, map_zero _, (map_zero _).trans (h _ x hu hv).symm⟩

/-- The condition on killed classes is invariant under isomorphisms. -/
theorem KilledExact.of_iso {M N P M' N' P' : DerivedCategory (ModuleCat.{1} A)} {u : M ⟶ N}
    {v : M ⟶ P} {u' : M' ⟶ N'} {v' : M' ⟶ P'} (h : KilledExact f u v) (a : M ≅ M') (b : N ≅ N')
    (c : P ≅ P') (hu : u ≫ b.hom = a.hom ≫ u') (hv : v ≫ c.hom = a.hom ≫ v') :
    KilledExact f u' v' := by
  have hu' : a.inv ≫ u = u' ≫ b.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hu, Category.assoc, b.hom_inv_id, Category.comp_id]
  have hv' : a.inv ≫ v = v' ≫ c.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hv, Category.assoc, c.hom_inv_id, Category.comp_id]
  have move {X Y Z W : DerivedCategory (ModuleCat.{1} A)} {r : X ⟶ Y} {s : Y ⟶ Z} {t : X ⟶ W}
      {w : W ⟶ Z} (e : r ≫ s = t ≫ w) (i : ℤ) (x : (modHomology f i).obj X)
      (hx : (modHomology f i).map t x = 0) :
      (modHomology f i).map s ((modHomology f i).map r x) = 0 := by
    have e' := ConcreteCategory.congr_hom (((modHomology f i).map_comp r s).symm.trans
      ((congrArg (modHomology f i).map e).trans ((modHomology f i).map_comp t w))) x
    exact e'.trans ((congrArg ((modHomology f i).map w) hx).trans (map_zero _))
  have hβ {X Y : DerivedCategory (ModuleCat.{1} A)} (r : X ⟶ Y) (i : ℤ)
      (x : (modHomology f i).obj X) : (modBockstein f i).app Y ((modHomology f i).map r x) =
        (modHomology f (i + 1)).map r ((modBockstein f i).app X x) :=
    ConcreteCategory.congr_hom ((modBockstein f i).naturality r) x
  intro i x h₁ h₂ h₃
  obtain ⟨y, k₁, k₂, k₃⟩ := h i ((modHomology f (i + 1)).map a.inv x)
    (move hu' _ x h₁) (move hv' _ x h₂)
    ((hβ _ _ _).trans ((congrArg _ h₃).trans (map_zero _)))
  refine ⟨(modHomology f i).map a.hom y, move hu.symm _ y k₁, move hv.symm _ y k₂, ?_⟩
  refine (hβ _ _ _).trans ((congrArg _ k₃).trans ?_)
  exact ConcreteCategory.congr_hom (((modHomology f (i + 1)).map_comp a.inv a.hom).symm.trans
    ((congrArg (modHomology f (i + 1)).map a.inv_hom_id).trans
      ((modHomology f (i + 1)).map_id M'))) x

/-- The condition on killed classes for isomorphic pairs of maps. -/
theorem killedExact_iff {M N P M' N' P' : DerivedCategory (ModuleCat.{1} A)} {u : M ⟶ N}
    {v : M ⟶ P} {u' : M' ⟶ N'} {v' : M' ⟶ P'} (a : M ≅ M') (b : N ≅ N')
    (c : P ≅ P') (hu : u ≫ b.hom = a.hom ≫ u') (hv : v ≫ c.hom = a.hom ≫ v') :
    KilledExact f u v ↔ KilledExact f u' v' := by
  refine ⟨fun h => h.of_iso f a b c hu hv, fun h => h.of_iso f a.symm b.symm c.symm ?_ ?_⟩
  · change u' ≫ b.inv = a.inv ≫ u
    rw [Iso.comp_inv_eq, Category.assoc, hu, a.inv_hom_id_assoc]
  · change v' ≫ c.inv = a.inv ≫ v
    rw [Iso.comp_inv_eq, Category.assoc, hv, a.inv_hom_id_assoc]

/-- The condition on killed classes for maps of strict complexes. -/
theorem killedExact_strict_iff {K L L' : CochainComplex (ModuleCat.{1} A) ℤ} (g : K ⟶ L)
    (g' : K ⟶ L') : KilledExact f (Q.map g) (Q.map g') ↔
      ∀ (i : ℤ) (x : (koszulModObj f K).homology (i + 1)),
        HomologicalComplex.homologyMap ((koszulModComplex f).map g) (i + 1) x = 0 →
        HomologicalComplex.homologyMap ((koszulModComplex f).map g') (i + 1) x = 0 →
        bocksteinHom f K (i + 1) x = 0 →
        ∃ y : (koszulModObj f K).homology i,
          HomologicalComplex.homologyMap ((koszulModComplex f).map g) i y = 0 ∧
          HomologicalComplex.homologyMap ((koszulModComplex f).map g') i y = 0 ∧
            bocksteinHom f K i y = x := by
  let e (X : CochainComplex (ModuleCat.{1} A) ℤ) (i : ℤ) := (modHomologyFactors f i).app X
  have he (X) (i) : Function.Bijective (e X i).hom := ConcreteCategory.bijective_of_isIso _
  have hz {X Y : CochainComplex (ModuleCat.{1} A) ℤ} (r : X ⟶ Y) (i : ℤ)
      (x : (modHomology f i).obj (Q.obj X)) : (modHomology f i).map (Q.map r) x = 0 ↔
        HomologicalComplex.homologyMap ((koszulModComplex f).map r) i ((e X i).hom x) = 0 := by
    have h : (e Y i).hom ((modHomology f i).map (Q.map r) x) =
        HomologicalComplex.homologyMap ((koszulModComplex f).map r) i ((e X i).hom x) :=
      ConcreteCategory.congr_hom ((modHomologyFactors f i).hom.naturality r) x
    rw [← h]
    exact ⟨fun k => (congrArg _ k).trans (map_zero _),
      fun k => (he Y i).1 (k.trans (map_zero _).symm)⟩
  have hβ (i : ℤ) (x : (modHomology f i).obj (Q.obj K)) :
      (e K (i + 1)).hom ((modBockstein f i).app (Q.obj K) x) = bocksteinHom f K i ((e K i).hom x) :=
    ConcreteCategory.congr_hom (modBockstein_strict f K i) x
  constructor
  · intro h i x h₁ h₂ h₃
    obtain ⟨x, rfl⟩ := (he K _).2 x
    obtain ⟨y, k₁, k₂, k₃⟩ := h i x ((hz _ _ _).mpr h₁) ((hz _ _ _).mpr h₂)
      ((he K _).1 (((hβ _ _).trans h₃).trans (map_zero _).symm))
    exact ⟨_, (hz _ _ _).mp k₁, (hz _ _ _).mp k₂, (hβ _ _).symm.trans (congrArg _ k₃)⟩
  · intro h i x h₁ h₂ h₃
    obtain ⟨y, k₁, k₂, k₃⟩ := h i _ ((hz _ _ _).mp h₁) ((hz _ _ _).mp h₂)
      ((hβ _ _).symm.trans ((congrArg _ h₃).trans (map_zero _)))
    obtain ⟨y, rfl⟩ := (he K _).2 y
    exact ⟨y, (hz _ _ _).mpr k₁, (hz _ _ _).mpr k₂, (he K _).1 ((hβ _ _).trans k₃)⟩

end Intrinsic

section Main

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] (f : A)

/-- The value of a complex of presheaves on an object. -/
@[expose] def valueAt (b : B) :
    DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ DerivedCategory (ModuleCat.{1} A) :=
  ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapDerivedCategory

/-- Restriction of values along an arrow. -/
@[expose] def restrictValue {V b : B} (i : V ⟶ b) :
    valueAt (A := A) b ⟶ valueAt V :=
  NatTrans.mapDerivedCategory ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map i.op)

private theorem restrict_square {V b : B} (i : V ⟶ b)
    (E : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    (restrictValue i).app (Q.obj E) ≫
        (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op V)).mapDerivedCategoryFactors.app E).hom =
      (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapDerivedCategoryFactors.app E).hom ≫
        Q.map ((NatTrans.mapHomologicalComplex
          ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map i.op) (.up ℤ)).app E) := by
  refine (congrArg (· ≫ _) (NatTrans.mapDerivedCategory_app_Q_obj _ E)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (Q.map ((NatTrans.mapHomologicalComplex
    ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map i.op) (.up ℤ)).app E) ≫ ·)
      ((((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op V)).mapDerivedCategoryFactors.app
        E).inv_hom_id)).trans (Category.comp_id _))

/-- Restriction along an isomorphism is an isomorphism. -/
theorem restrictValue_isIso {V b : B} (i : V ⟶ b) (hi : IsIso i)
    (P : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)) : IsIso ((restrictValue i).app P) := by
  have h (E : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
      IsIso ((restrictValue i).app (Q.obj E)) := by
    let r := (NatTrans.mapHomologicalComplex
      ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map i.op) (.up ℤ)).app E
    have hr (n : ℤ) : IsIso (r.f n) := inferInstanceAs (IsIso ((E.X n).map i.op))
    have : IsIso r := HomologicalComplex.Hom.isIso_of_components r
    have e := (Iso.eq_comp_inv _).mpr (restrict_square i E)
    rw [e]
    have hq : IsIso (Q.map r) := inferInstance
    exact IsIso.comp_isIso' (IsIso.comp_isIso' (Iso.isIso_hom _) hq) (Iso.isIso_inv _)
  let e := Q.objObjPreimageIso P
  exact (NatTrans.isIso_app_iff_of_iso (restrictValue i) e).mp (h _)

variable {b : B} {S : Sieve b} (q : PairSquare S)

private theorem pair_class_zero (E : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) (i : ℤ)
    (x : (koszulModObj f (pairSequence q E).X₁).homology i) :
    HomologicalComplex.homologyMap ((koszulModComplex f).map (pairSequence q E).f) i x = 0 ↔
      HomologicalComplex.homologyMap ((koszulModComplex f).map ((NatTrans.mapHomologicalComplex
        ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map q.iV.op) (.up ℤ)).app E)) i x = 0 ∧
      HomologicalComplex.homologyMap ((koszulModComplex f).map ((NatTrans.mapHomologicalComplex
        ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map q.iW.op) (.up ℤ)).app E)) i x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by lia⟩
  obtain ⟨z, rfl⟩ := reductionClass_surj f _ _ x
  have key {L : CochainComplex (ModuleCat.{1} A) ℤ} (g : (pairSequence q E).X₁ ⟶ L) :
      HomologicalComplex.homologyMap ((koszulModComplex f).map g) (n + 1)
        (reductionClass f _ (n + 1) z) = 0 ↔ ∃ (a : L.X n) (c : L.X (n + 1)),
          L.d n (n + 1) a - f • c = g.f (n + 1) z.val.1 ∧
          -L.d (n + 1) (n + 1 + 1) c = g.f (n + 1 + 1) z.val.2 := by
    rw [reductionClass_map]
    exact reductionClass_zero f L n (etaMap f g (n + 1) z)
  refine (key _).trans (Iff.trans ?_ (and_congr (key _) (key _)).symm)
  constructor
  · rintro ⟨⟨a, a'⟩, ⟨c, c'⟩, h₁, h₂⟩
    exact ⟨⟨a, c, congrArg Prod.fst h₁, congrArg Prod.fst h₂⟩,
      ⟨a', c', congrArg Prod.snd h₁, congrArg Prod.snd h₂⟩⟩
  · rintro ⟨⟨a, c, h₁, h₂⟩, ⟨a', c', h₁', h₂'⟩⟩
    exact ⟨(a, a'), (c, c'), Prod.ext h₁ h₁', Prod.ext h₂ h₂'⟩

/-- Paper: BMS Proposition 9.14, pp. 77–80. Let `P` satisfy descent for the covering of `b` by
`V` and `W`. Then `Lη_f P` satisfies descent for this covering if and only if the classes in
`H(P(b)/f)` which vanish on `V` and `W` form an acyclic complex under the Bockstein. -/
theorem descentAt_eta_iff (P : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)) (h : DescentAt S P) :
    DescentAt S ((presheafEta B A f).obj P) ↔
      KilledExact f ((restrictValue q.iV).app P) ((restrictValue q.iW).app P) := by
  let E := Q.objPreimage P
  let e : Q.obj E ≅ P := Q.objObjPreimageIso P
  let ε (X : B) := ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op X)).mapDerivedCategoryFactors.app E
  have h₁ : DescentAt S ((presheafEta B A f).obj P) ↔
      DescentAt S ((presheafEta B A f).obj (Q.obj E)) :=
    ⟨fun h => h.of_iso ((presheafEta B A f).mapIso e.symm),
      fun h => h.of_iso ((presheafEta B A f).mapIso e)⟩
  have h₂ : KilledExact f ((restrictValue q.iV).app P) ((restrictValue q.iW).app P) ↔
      KilledExact f ((restrictValue q.iV).app (Q.obj E)) ((restrictValue q.iW).app (Q.obj E)) :=
    killedExact_iff f ((valueAt b).mapIso e.symm) ((valueAt q.V).mapIso e.symm)
      ((valueAt q.W).mapIso e.symm) ((restrictValue q.iV).naturality e.inv).symm
      ((restrictValue q.iW).naturality e.inv).symm
  have h₃ : KilledExact f ((restrictValue q.iV).app (Q.obj E))
      ((restrictValue q.iW).app (Q.obj E)) ↔ KilledExact f
        (Q.map ((NatTrans.mapHomologicalComplex
          ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map q.iV.op) (.up ℤ)).app E))
        (Q.map ((NatTrans.mapHomologicalComplex
          ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map q.iW.op) (.up ℤ)).app E)) :=
    killedExact_iff f (ε b) (ε q.V) (ε q.W) (restrict_square q.iV E) (restrict_square q.iW E)
  rw [h₁, h₂, h₃, descentAt_eta_strict f q E (h.of_iso e.symm), killedExact_strict_iff]
  constructor
  · intro H i x hV hW hβ
    obtain ⟨y, hy, k⟩ := H i x ((pair_class_zero f q E _ x).mpr ⟨hV, hW⟩) hβ
    exact ⟨y, ((pair_class_zero f q E _ y).mp hy).1, ((pair_class_zero f q E _ y).mp hy).2, k⟩
  · intro H i x hx hβ
    obtain ⟨y, k₁, k₂, k⟩ := H i x ((pair_class_zero f q E _ x).mp hx).1
      ((pair_class_zero f q E _ x).mp hx).2 hβ
    exact ⟨y, (pair_class_zero f q E _ y).mpr ⟨k₁, k₂⟩, k⟩

end Main

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
