module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparisonScalars
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Two natural computations of the derived row

Complete, Theorem II.3.8.2.1, pp. 208–209. Use the same derived unit for
the cobar model and for the injective resolutions in the crystalline tower.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre

open CategoryTheory CategoryTheory.Limits DerivedCategory Masullo.Roos
open Masullo.ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
local notation "D" => I ⥤ ModuleCat R
local notation "Γ" => lim (J := I) (C := ModuleCat R)
local notation "lc" => Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℤ)
local notation "emb" => ComplexShape.embeddingUpNat

/-- The functor whose object part is `derivedRow`. Its action on isomorphisms
is the formula defining `derivedRowIso` in HodgeTateSpectral.Limits. -/
@[expose] def row (I : Type u) [SmallCategory I] (R : Type u) [CommRing R] :
    (I ⥤ ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Plus.singleFunctor _ 0 ⋙ lim.rightDerivedFunctorPlus ⋙ Plus.ι

section Models

variable {V W : I ⥤ ModuleCat.{u} R}

private def pos (K : CochainComplex (D) ℤ) [K.IsStrictlyGE 0] :
    CochainComplex.Plus (D) := ⟨K, 0, inferInstance⟩

private theorem unitInjective (K : CochainComplex (D) ℤ) [K.IsStrictlyGE 0]
    (h : ∀ n, Injective (K.X n)) :
    IsIso ((Γ).rightDerivedFunctorPlusUnit.app (pos K)) := by
  let Z : CochainComplex (InjectiveObject (D)) ℤ :=
    HomologicalComplex.liftObjectProperty _ K h
  have hZ : Z.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (K.IsStrictlyGE 0)
  let J := (InjectiveObject.ι (D)).mapCochainComplexPlus.obj ⟨Z, 0, hZ⟩
  exact inferInstanceAs (IsIso ((Γ).rightDerivedFunctorPlusUnit.app J))

local notation "s₀" => CochainComplex.singleFunctor (D) 0
local notation "δ" => (Plus.singleFunctorιIso (D) 0 ≪≫ singleFunctorIsoCompQ (D) 0)

private def aug {K : CochainComplex (D) ℤ} [K.IsStrictlyGE 0]
    (a : (s₀).obj V ⟶ K) [QuasiIso a] :
    (Plus.singleFunctor (D) 0).obj V ≅ Plus.Q.obj (pos K) :=
  have h : IsIso (Q.map a) := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  Plus.ι.preimageIso ((δ).app V ≪≫ @asIso _ _ _ _ (Q.map a) h)

private def model {K : CochainComplex (D) ℤ} [K.IsStrictlyGE 0]
    (a : (s₀).obj V ⟶ K) [QuasiIso a]
    (h : IsIso ((Γ).rightDerivedFunctorPlusUnit.app (pos K))) :
    derivedRow V ≅ Q.obj ((lc).obj K) :=
  Plus.ι.mapIso ((Γ).rightDerivedFunctorPlus.mapIso (aug a) ≪≫
    (asIso ((Γ).rightDerivedFunctorPlusUnit.app (pos K))).symm)

private theorem model_natural {K L : CochainComplex (D) ℤ} [K.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (a : (s₀).obj V ⟶ K) (b : (s₀).obj W ⟶ L) [QuasiIso a] [QuasiIso b]
    (h : IsIso ((Γ).rightDerivedFunctorPlusUnit.app (pos K)))
    (k : IsIso ((Γ).rightDerivedFunctorPlusUnit.app (pos L)))
    (f : V ⟶ W) (g : K ⟶ L) (w : (s₀).map f ≫ b = a ≫ g) :
    (row I R).map f ≫ (model b k).hom = (model a h).hom ≫ Q.map ((lc).map g) := by
  let t : pos K ⟶ pos L := ObjectProperty.homMk g
  have e : (Plus.singleFunctor (D) 0).map f ≫ (aug b).hom =
      (aug a).hom ≫ Plus.Q.map t := by
    apply Plus.ι.map_injective
    rw [Functor.map_comp, Functor.map_comp, aug, aug, Functor.preimageIso_hom,
      Functor.preimageIso_hom, Functor.map_preimage, Functor.map_preimage]
    change (Plus.singleFunctor (D) 0 ⋙ Plus.ι).map f ≫ (δ).hom.app W ≫ Q.map b =
      ((δ).hom.app V ≫ Q.map a) ≫ Q.map g
    rw [NatTrans.naturality_assoc, Functor.comp_map, Category.assoc, ← Q.map_comp,
      w, Q.map_comp]
  let U := (Γ).rightDerivedFunctorPlusUnit
  let F := (Γ).rightDerivedFunctorPlus
  have n : F.map (Plus.Q.map t) ≫ inv (U.app (pos L)) =
      inv (U.app (pos K)) ≫ Plus.Q.map ((Γ).mapCochainComplexPlus.map t) := by
    rw [IsIso.comp_inv_eq, Category.assoc]
    erw [U.naturality t, IsIso.inv_hom_id_assoc]
    rfl
  change Plus.ι.map (F.map ((Plus.singleFunctor (D) 0).map f)) ≫
      Plus.ι.map (F.map (aug b).hom ≫ inv (U.app (pos L))) =
    Plus.ι.map (F.map (aug a).hom ≫ inv (U.app (pos K))) ≫
      Plus.ι.map (Plus.Q.map ((Γ).mapCochainComplexPlus.map t))
  rw [← Functor.map_comp, ← Functor.map_comp, ← F.map_comp_assoc, e, F.map_comp,
    Category.assoc, n, Category.assoc]

/-- The derived unit on the injective resolution, inverted after the augmentation. -/
def resolution (K : InjectiveResolution V) :
    derivedRow V ≅ Q.obj ((lc).obj K.cochainComplex) :=
  model K.ι' (unitInjective _ fun _ => inferInstance)

/-- All maps of resolutions over the given diagram map give the same square. -/
theorem resolution_natural {K : InjectiveResolution V} {L : InjectiveResolution W}
    {f : V ⟶ W} (x : InjectiveResolution.Hom K L f) :
    (row I R).map f ≫ (resolution L).hom =
      (resolution K).hom ≫ Q.map ((lc).map x.hom') :=
  model_natural K.ι' L.ι' (unitInjective _ fun _ => inferInstance)
    (unitInjective _ fun _ => inferInstance) f x.hom' x.ι'_comp_hom'.symm

/-- Inverse of the resolution isomorphism, with the unit written out. -/
theorem resolution_inv (J : InjectiveResolution V) :
    let Z : CochainComplex.Plus (D) := ⟨J.cochainComplex, 0, inferInstance⟩
    let e : (Plus.singleFunctor (D) 0).obj V ≅ Plus.Q.obj Z :=
      Plus.ι.preimageIso ((δ).app V ≪≫ asIso (Q.map J.ι'))
    (resolution J).inv = Plus.ι.map ((Γ).rightDerivedFunctorPlusUnit.app Z ≫
      (Γ).rightDerivedFunctorPlus.map e.inv) := by rfl

end Models

section Cobar

open HomologicalComplex CochainComplex
variable {V W : I ⥤ ModuleCat.{u} R} (φ : V ⟶ W)

-- The coordinate formula used in LubinTateCrystals_Descent works in every universe.
private def changeCobar (n : ℕ) : cbObj V n ⟶ cbObj W n where
  app _ := ModuleCat.ofHom (LinearMap.pi fun σ ↦ LinearMap.pi fun g ↦
    (φ.app _).hom.comp (cbEv V σ g))
  naturality _ _ _ := rfl

private def cobarMap : cobar V ⟶ cobar W :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map
    (show cbCosimp V ⟶ cbCosimp W from
      { app i := changeCobar φ i.len
        naturality := by
          intro i j θ
          refine NatTrans.ext (funext fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
            cbObj_ext W fun σ g ↦ ?_))
          let f := θ.toOrderHom
          exact ConcreteCategory.congr_hom (φ.naturality
            (σ.map (homOfLE (Fin.le_last (f (Fin.last i.len))))))
            (cbEv V (f.monotone.functor ⋙ σ) (g ≫ σ.map (homOfLE (Fin.zero_le (f 0)))) x) })

private theorem cobar_naturality :
    (single₀ _).map φ ≫ cobarι W = cobarι V ≫ cobarMap φ := by
  apply (fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [fromSingle₀Equiv_apply_coe, comp_f, single₀_map_f_zero, cobarι]
  exact NatTrans.ext (funext fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    cbObj_ext W fun σ g ↦ ConcreteCategory.congr_hom (φ.naturality g).symm x))

private theorem limCobar_naturality :
    (lim.mapHomologicalComplex _).map (cobarMap φ) ≫ (limCobarIso W).hom =
      (limCobarIso V).hom ≫ Roos.complexFunctor.map φ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext σ
  exact congrArg (cbEv W σ (𝟙 _)) (ConcreteCategory.congr_hom
    (limMap_π (changeCobar φ n) (σ.obj 0)) x)

private def fromRoos (V : I ⥤ ModuleCat.{u} R) :
    (Roos.complexFunctor.obj V).extend emb ≅
      (lim.mapHomologicalComplex _).obj ((cobar V).extend emb) :=
  ((emb).extendFunctor _).mapIso (limCobarIso V).symm ≪≫
    mapHomologicalComplexExtendIso lim (cobar V) emb

private theorem fromRoos_natural {V W : I ⥤ ModuleCat.{u} R} (φ : V ⟶ W) :
    extendMap (Roos.complexFunctor.map φ) emb ≫ (fromRoos W).hom =
      (fromRoos V).hom ≫ (lim.mapHomologicalComplex _).map (extendMap (cobarMap φ) emb) := by
  have e : Roos.complexFunctor.map φ ≫ (limCobarIso W).inv =
      (limCobarIso V).inv ≫ (lim.mapHomologicalComplex _).map (cobarMap φ) := by
    rw [← cancel_mono (limCobarIso W).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, limCobar_naturality, Iso.inv_hom_id_assoc]
  dsimp only [fromRoos, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
    ComplexShape.Embedding.extendFunctor_map]
  rw [← Category.assoc, ← extendMap_comp, e, extendMap_comp, Category.assoc, Category.assoc,
    ← cancel_mono (mapHomologicalComplexExtendIso lim (cobar W) emb).inv, Category.assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, Category.assoc,
    mapHomologicalComplexExtendIso_inv_naturality, Iso.hom_inv_id_assoc]

end Cobar

section Realization
open HomologicalComplex
variable (V : I ⥤ ModuleCat.{u} R)

private theorem cobarUnit :
    IsIso ((Γ).rightDerivedFunctorPlusUnit.app (pos ((cobar V).extend emb))) := by
  let K := pos ((cobar V).extend emb)
  have : K.obj.IsStrictlyGE 0 := inferInstanceAs (CochainComplex.IsStrictlyGE ((cobar V).extend emb) 0)
  obtain ⟨J, -, hJ⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K.obj
  let t : K ⟶ pos J.cocomplex := ObjectProperty.homMk J.ι
  have qi : QuasiIso ((lc).map t.hom) :=
    lim_quasiIso J.ι (isZero_extend_X_neg _) (fun i hi => J.cocomplex.isZero_of_isStrictlyGE 0 i hi)
      (roAcyclic_extend_X _ (roAcyclic_cbObj V)) (fun i => roAcyclic_injective _)
  have h₁ : IsIso (Plus.Q.map ((Γ).mapCochainComplexPlus.map t)) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ qi
  have h₂ : IsIso (Plus.Q.map t) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ J.quasiIso
  have h₃ := unitInjective J.cocomplex J.injective
  rw [← isIso_comp_right_iff _ ((Γ).rightDerivedFunctorPlus.map (Plus.Q.map t))]
  erw [← (Γ).rightDerivedFunctorPlusUnit.naturality t]
  exact IsIso.comp_isIso' h₁ h₃

private def singleExtendUpNatIso (A : Type*) [Category* A] [Abelian A] :
    HomologicalComplex.single A (.up ℕ) 0 ⋙ ComplexShape.embeddingUpNat.extendFunctor A ≅
      HomologicalComplex.single A (.up ℤ) 0 :=
  have h0 : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) := by simp
  NatIso.ofComponents (fun X => HomologicalComplex.extendSingleIso
    ComplexShape.embeddingUpNat X 0 0 h0) (by
    intro X Y f
    apply HomologicalComplex.to_single_hom_ext
    change (HomologicalComplex.extendMap ((HomologicalComplex.single A (.up ℕ) 0).map f)
          ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Y 0 0 h0).hom).f 0 =
      ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 h0).hom ≫
        (HomologicalComplex.single A (.up ℤ) 0).map f).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat h0,
      HomologicalComplex.extendSingleIso_hom_f, HomologicalComplex.extendSingleIso_hom_f,
      HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc])


private def cobarAug : (CochainComplex.singleFunctor (D) 0).obj V ⟶ (cobar V).extend emb :=
  (singleExtendUpNatIso (D)).inv.app V ≫ extendMap (cobarι V) emb

private instance cobarAugQuasi : QuasiIso (cobarAug V) :=
  quasiIso_comp _ _ (hφ' := (quasiIso_extendMap_iff (cobarι V) emb).mpr inferInstance)

/-- The derived row computed by last-vertex Roos cochains. -/
def roosIso : derivedRow V ≅ Q.obj ((complexFunctor.obj V).extend emb) :=
  model (cobarAug V) (cobarUnit V) ≪≫ Q.mapIso (fromRoos V).symm

/-- The map on the derived row acts coordinatewise on the Roos model. -/
theorem roosIso_natural {V W : I ⥤ ModuleCat.{u} R} (f : V ⟶ W) :
    (row I R).map f ≫ (roosIso W).hom =
      (roosIso V).hom ≫ Q.map (extendMap (complexFunctor.map f) emb) := by
  have w : (CochainComplex.singleFunctor (D) 0).map f ≫ cobarAug W =
      cobarAug V ≫ extendMap (cobarMap f) emb := by
    unfold cobarAug
    erw [NatTrans.naturality_assoc, Functor.comp_map, Category.assoc,
      ← extendMap_comp, cobar_naturality, extendMap_comp]
  have s := model_natural _ _ (cobarUnit V) (cobarUnit W) f _ w
  have t : CommSq (extendMap (complexFunctor.map f) emb) (fromRoos V).hom
      (fromRoos W).hom ((lc).map (extendMap (cobarMap f) emb)) := ⟨fromRoos_natural f⟩
  exact (CommSq.vert_comp ⟨s⟩ (Q.map_commSq t.vert_inv)).w

/-- Inverse of the Roos comparison via the same unit on the cobar complex. -/
theorem roosIso_inv :
    let Z : CochainComplex.Plus (D) := ⟨(cobar V).extend emb, 0, inferInstance⟩
    let a := (extendSingleIso emb V 0 0 rfl).inv ≫ extendMap (cobarι V) emb
    have _ha : QuasiIso a := quasiIso_comp _ _
      (hφ' := (quasiIso_extendMap_iff (cobarι V) emb).mpr inferInstance)
    let e : (Plus.singleFunctor (D) 0).obj V ≅ Plus.Q.obj Z :=
      Plus.ι.preimageIso ((Plus.singleFunctorιIso (D) 0 ≪≫ singleFunctorIsoCompQ (D) 0).app V ≪≫
        asIso (Q.map a))
    (roosIso V).inv =
      Q.map (extendMap (limCobarIso V).inv emb ≫ (mapHomologicalComplexExtendIso lim (cobar V) emb).hom) ≫
      Plus.ι.map ((Γ).rightDerivedFunctorPlusUnit.app Z ≫
        (Γ).rightDerivedFunctorPlus.map e.inv) := by rfl

/-- Read the inverse Roos comparison through the nonnegative components
of the limit cone and the derived unit on the cobar resolution. -/
theorem roosIso_inv_of_components (V : I ⥤ ModuleCat.{u} R)
    (s : (complexFunctor.obj V).extend emb ⟶ (lc).obj ((cobar V).extend emb))
    (hs : ∀ n i, ∀ h : (emb).f n = i, s.f i =
      ((complexFunctor.obj V).extendXIso emb h).hom ≫
        (limCobarIso V).inv.f n ≫ lim.map ((cobar V).extendXIso emb h).inv) :
    let K := (cobar V).extend emb
    let Z : CochainComplex.Plus (D) := ⟨K, 0, inferInstance⟩
    let a := (extendSingleIso emb V 0 0 rfl).inv ≫ extendMap (cobarι V) emb
    letI : QuasiIso a := quasiIso_comp _ _
      (hφ' := (quasiIso_extendMap_iff (cobarι V) emb).mpr inferInstance)
    letI : IsIso (Q.map a) := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
    let e : (Plus.singleFunctor (D) 0).obj V ≅ Plus.Q.obj Z :=
      Plus.ι.preimageIso (((Plus.singleFunctorιIso (D) 0) ≪≫ singleFunctorIsoCompQ (D) 0).app V ≪≫
        asIso (Q.map a))
    (roosIso V).inv = Q.map s ≫ Plus.ι.map ((Γ).rightDerivedFunctorPlusUnit.app Z ≫
      (Γ).rightDerivedFunctorPlus.map e.inv) := by
  have w : s = (fromRoos V).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    cases hi : (emb).r i with
    | none => exact ((complexFunctor.obj V).isZero_extend_X' emb i hi).eq_of_src _ _
    | some n =>
      have h := (emb).f_eq_of_r_eq_some hi
      exact (hs n i h).trans
        (extendMap_mapHomologicalComplexExtendIso_f lim _ (limCobarIso V).inv emb h).symm
  subst s
  rfl

end Realization

section Ordinary
open HomologicalComplex
variable (H : Ideal R)
local notation "q" => Ideal.Quotient.mk H
local notation "E" => ModuleCat.extendScalars q

/-- Ordinary reduction on the extended Roos model, via the canonical map
from the tensor product of a product to the product of the tensor products. -/
def ordinary (V : I ⥤ ModuleCat.{u} R) (h : ∃ d : R, H = Ideal.span {d}) :
    ((ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (.up ℤ)).obj
        ((complexFunctor.obj V).extend emb) ≅
      (complexFunctor.obj (V ⋙ E)).extend emb :=
  have := reduceProducts_isIso H V h
  (mapHomologicalComplexExtendIso (E) (complexFunctor.obj V) emb).symm ≪≫
    ((emb).extendFunctor _).mapIso (asIso (reduceProducts H V))

/-- Ordinary reduction is natural on extended complexes. -/
theorem ordinary_natural {V W : I ⥤ ModuleCat.{u} R}
    (h : ∃ d : R, H = Ideal.span {d}) (f : V ⟶ W) :
    ((ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (.up ℤ)).map
        (extendMap (complexFunctor.map f) emb) ≫ (ordinary H W h).hom =
      (ordinary H V h).hom ≫ extendMap (complexFunctor.map (Functor.whiskerRight f (E))) emb := by
  have s := CommSq.mk (mapHomologicalComplexExtendIso_inv_naturality
    (ModuleCat.extendScalars.{u,u,u} q) _ (complexFunctor.map f) emb)
  have t := CommSq.mk (reduceProducts_natural H f)
  exact (s.vert_comp (((emb).extendFunctor _).map_commSq t)).w

/-- The ordinary comparison before localization. -/
theorem ordinary_hom (V : I ⥤ ModuleCat.{u} R) (h : ∃ d : R, H = Ideal.span {d}) :
    (ordinary H V h).hom =
      (mapHomologicalComplexExtendIso (E) (complexFunctor.obj V) emb).inv ≫
        extendMap (reduceProducts H V) emb := by rfl

end Ordinary
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre
