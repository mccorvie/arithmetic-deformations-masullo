module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerConnectionChange
public import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Masullo.PartI.Chapter2.Globalisation.NativeFConnections_Reconstruction

/-!
# Crystals and connections on the prime-power charts

Complete Theorem I.2.3.5.1, pp. 68–69. Evaluation uses the identity charts
of F. The chart modules, the first diagonal and the Taylor equation are all
defined over F. Multiplication enters in the comparison proofs.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
  Masullo.ADII.Scholze.RelativeNerve Masullo.ADII.Site.ChartLabels
  Masullo.Complete.Crystals
open Masullo.ADII.Site (finiteCartesian)
open scoped Simplicial
open Masullo.Complete.CrystallineSite (diagram)
open Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.EtaleChart

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "RX" X:max => etaleRings X
local notation "SiteF" X:max =>
  ObjectProperty.FullSubcategory (finiteLocallyFreeCrystal (diagramF X))
local notation "FC" D:max => ObjectProperty.FullSubcategory (finiteCartesian D)

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

section Charts

variable (R)

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Cartesian finite projective modules
over all the prime-power charts. -/
@[expose] def CrysF := FC (chartRingsF R)

instance instCategoryCrysF : Category (CrysF R) :=
  inferInstanceAs (Category (FC (chartRingsF R)))

instance instMonoidalCrysF : MonoidalCategory (CrysF R) :=
  inferInstanceAs (MonoidalCategory (FC (chartRingsF R)))

instance instSymmetricCrysF : SymmetricCategory (CrysF R) :=
  inferInstanceAs (SymmetricCategory (FC (chartRingsF R)))

/-- Degree-zero prime-power rings with all precision maps. -/
@[expose] def chartRings0F := (chartIncl R).op ⋙ chartRingsF R

/-- Restriction of a Cartesian F module to the zero vertices. -/
@[expose] def zeroF : CrysF R ⥤ PresheafOfModulesOfCommRing.{0} (chartRings0F R) :=
  (finiteCartesian (chartRingsF R)).ι ⋙
    PresheafOfModules.pushforward₀OfCommRingCat (chartIncl R) (chartRingsF R)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Evaluation on the identity
charts in every degree, using the original F module sheaf. -/
@[expose] def Native.readFScalars (X : SmSch) : SiteF X ⥤ CrysF (RX X) :=
  readCharts (diagramF X) (wholeCharts (RX X) (diagramF X))

theorem Native.readFScalars_equivalence (X : SmSch) : (Native.readFScalars X).IsEquivalence :=
  wholeCharts_equivalence (RX X) (diagramF X)

/-- The cosimplicial ring of F at a chart. -/
@[expose] def cosimpF (c : Chart R) : SimplexCategory ⥤ CommRingCat.{0} where
  obj a := (chartRingsF R).obj (op ⟨c, a⟩)
  map θ := (chartRingsF R).map (Index.degMap R c θ).op
  map_id a := (chartRingsF R).map_id (op ⟨c, a⟩)
  map_comp θ θ' := by
    rw [← (chartRingsF R).map_comp]
    exact congrArg (chartRingsF R).map (Quiver.Hom.unop_inj (Index.degMap_comp R c θ θ').symm)

/-- The cosimplicial map attached to a chart substitution. -/
@[expose] def cosimpMapF {c c' : Chart R} (f : c ⟶ c') : cosimpF R c' ⟶ cosimpF R c where
  app a := (chartRingsF R).map (Index.chartMap R f a).op
  naturality _ _ θ := by
    simp only [cosimpF, ← (chartRingsF R).map_comp]
    exact congrArg (chartRingsF R).map (Quiver.Hom.unop_inj (Index.chartMap_degMap R f θ))

/-- Paper: Complete Proposition I.2.2.1.1, p. 57 and Theorem I.2.3.5.1, p. 69.
Normalized, cocyclic F isomorphisms between the actual two tensor products,
compatible with substitutions and precision changes. -/
structure StratifiedF where
  M : PresheafOfModulesOfCommRing.{0} (chartRings0F R)
  cart : finiteCartesian (chartRings0F R) M
  strat : ∀ c : Chart R, Stratification (cosimpF R c) (M.obj (op c))
  natural : ∀ {c c' : Chart R} (f : c ⟶ c'),
    (pullSwap (cosimpMapF R f) (M' := M.obj (Opposite.op c')) 1 ≪≫
      pullMapIso (B := cosimpF R c) 1 (cartIso cart.1 f.op) ≪≫ (strat c).ε).hom =
    ((ModuleCat.extendScalars ((cosimpMapF R f).app ⦋1⦌).hom).mapIso (strat c').ε ≪≫
      pullSwap (cosimpMapF R f) (M' := M.obj (Opposite.op c')) 0 ≪≫
      pullMapIso (B := cosimpF R c) (0 : Fin 2) (cartIso cart.1 f.op)).hom

variable {R}

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. "Morphisms commute with all the indicated
isomorphisms": a morphism of the underlying presheaves of modules commuting with the
isomorphisms `ε₀₁` of every chart. -/
@[ext] structure StratifiedF.Hom (X Y : StratifiedF R) where
  hom : X.M ⟶ Y.M
  comm : ∀ c : Chart R,
    pullMap (B := cosimpF R c) 1 (hom.app (Opposite.op c)) ≫ (Y.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimpF R c) 0 (hom.app (Opposite.op c))

section

/-- The two pullback functors on the degree zero presheaves at a chart. -/
private def chartPull (c : Chart R) (i : Fin 2) :
    PresheafOfModulesOfCommRing.{0} (chartRings0F R) ⥤ ModuleCat.{0} ((cosimpF R c).obj ⦋1⦌) :=
  (show PresheafOfModulesOfCommRing.{0} (chartRings0F R) ⥤
      ModuleCat.{0} ((cosimpF R c).obj ⦋0⦌) from
    PresheafOfModules.evaluation (chartRings0F R ⋙ forget₂ _ _) (Opposite.op c)) ⋙
      ModuleCat.extendScalars ((cosimpF R c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom

end

section
variable {E F : Type*} [Category* E] [Category* F]

private theorem map_comm_id (P Q : E ⥤ F) (X : E) (x : P.obj X ⟶ Q.obj X) :
    P.map (𝟙 X) ≫ x = x ≫ Q.map (𝟙 X) := by
  rw [P.map_id, Q.map_id, Category.id_comp, Category.comp_id]

private theorem map_comm_comp (P Q : E ⥤ F) {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y) (z : P.obj Z ⟶ Q.obj Z)
    (hf : P.map f ≫ y = x ≫ Q.map f) (hg : P.map g ≫ z = y ≫ Q.map g) :
    P.map (f ≫ g) ≫ z = x ≫ Q.map (f ≫ g) := by
  rw [P.map_comp, Q.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private theorem map_comm_inv (P Q : E ⥤ F) {X Y : E} (e : X ≅ Y)
    (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y)
    (h : P.map e.hom ≫ y = x ≫ Q.map e.hom) :
    P.map e.inv ≫ x = y ≫ Q.map e.inv := by
  have h₀ := (Q.mapIso e).hom_inv_id
  have h₁ := (P.mapIso e).inv_hom_id
  change Q.map e.hom ≫ Q.map e.inv = 𝟙 _ at h₀
  change P.map e.inv ≫ P.map e.hom = 𝟙 _ at h₁
  calc
    _ = P.map e.inv ≫ (x ≫ Q.map e.hom) ≫ Q.map e.inv := by
      simp only [Category.assoc, h₀, Category.comp_id]
    _ = _ := by rw [← h, ← Category.assoc, ← Category.assoc, h₁, Category.id_comp]

end

theorem StratifiedF.comm_id (X : StratifiedF R) (c : Chart R) :
    pullMap (B := cosimpF R c) 1 ((𝟙 X.M : X.M ⟶ X.M).app (Opposite.op c)) ≫ (X.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimpF R c) 0 ((𝟙 X.M : X.M ⟶ X.M).app (Opposite.op c)) := by
  exact map_comm_id (chartPull c 1) (chartPull c 0) X.M (X.strat c).ε.hom

theorem StratifiedF.comm_comp {X Y Z : StratifiedF R} (f : StratifiedF.Hom X Y) (g : StratifiedF.Hom Y Z)
    (c : Chart R) :
    pullMap (B := cosimpF R c) 1 ((f.hom ≫ g.hom).app (Opposite.op c)) ≫ (Z.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimpF R c) 0 ((f.hom ≫ g.hom).app (Opposite.op c)) := by
  exact map_comm_comp (chartPull c 1) (chartPull c 0) f.hom g.hom
    (X.strat c).ε.hom (Y.strat c).ε.hom (Z.strat c).ε.hom (f.comm c) (g.comm c)

instance instCategoryStratifiedF : Category (StratifiedF R) where
  Hom := StratifiedF.Hom
  id X := ⟨𝟙 X.M, StratifiedF.comm_id X⟩
  comp f g := ⟨f.hom ≫ g.hom, StratifiedF.comm_comp f g⟩
  id_comp f := StratifiedF.Hom.ext (Category.id_comp f.hom)
  comp_id f := StratifiedF.Hom.ext (Category.comp_id f.hom)
  assoc f g h := StratifiedF.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The underlying degree zero presheaf of a stratified module. -/
@[expose] def StratifiedF.forgetM : StratifiedF R ⥤ PresheafOfModulesOfCommRing.{0} (chartRings0F R) where
  obj X := X.M
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulStratifiedFForgetM : (StratifiedF.forgetM (R := R)).Faithful where
  map_injective h := StratifiedF.Hom.ext h
/-- An isomorphism of the underlying presheaves of modules that commutes with the isomorphisms
`ε₀₁` of every chart is an isomorphism of stratified modules: its inverse commutes as well. -/
theorem StratifiedF.comm_inv (X Y : StratifiedF R) (e : X.M ≅ Y.M)
    (h : ∀ c : Chart R, pullMap (B := cosimpF R c) 1 (e.hom.app (Opposite.op c)) ≫
      (Y.strat c).ε.hom = (X.strat c).ε.hom ≫ pullMap (B := cosimpF R c) 0 (e.hom.app (Opposite.op c)))
    (c : Chart R) :
    pullMap (B := cosimpF R c) 1 (e.inv.app (Opposite.op c)) ≫ (X.strat c).ε.hom =
      (Y.strat c).ε.hom ≫ pullMap (B := cosimpF R c) 0 (e.inv.app (Opposite.op c)) := by
  exact map_comm_inv (chartPull c 1) (chartPull c 0) e
    (X.strat c).ε.hom (Y.strat c).ε.hom (h c)

/-- An isomorphism of stratified modules from a commuting isomorphism of the underlying
presheaves of modules. -/
@[expose] def StratifiedF.isoMk (X Y : StratifiedF R) (e : X.M ≅ Y.M)
    (h : ∀ c : Chart R, pullMap (B := cosimpF R c) 1 (e.hom.app (Opposite.op c)) ≫
      (Y.strat c).ε.hom = (X.strat c).ε.hom ≫ pullMap (B := cosimpF R c) 0 (e.hom.app (Opposite.op c))) :
    X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, StratifiedF.comm_inv X Y e h⟩
  hom_inv_id := StratifiedF.Hom.ext e.hom_inv_id
  inv_hom_id := StratifiedF.Hom.ext e.inv_hom_id

/-- The actual F tensor extension at a vertex, identified with the
module on the first diagonal by the Cartesian property. -/
@[expose] def Native.pullFTensor (A : CrysF R) (c : Chart R) (i : Fin 2) :
    pull (cosimpF R c) i ((zeroF R).obj A |>.obj (op c)) ≅ A.obj.obj (op ⟨c, ⦋1⦌⟩) :=
  cartIso A.2.1 (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The two Cartesian
identifications over the first F diagonal. -/
@[expose] def Native.epsilonF (A : CrysF R) (c : Chart R) :
    pull (cosimpF R c) (1 : Fin 2) ((zeroF R).obj A |>.obj (op c)) ≅
      pull (cosimpF R c) (0 : Fin 2) ((zeroF R).obj A |>.obj (op c)) :=
  Native.pullFTensor A c 1 ≪≫ (Native.pullFTensor A c 0).symm

/-- The native stratification obtained from a Cartesian F diagram. -/
@[expose] def stratifyFObj (A : CrysF R) : StratifiedF R where
  M := (zeroF R).obj A
  cart := ⟨fun _ _ f => A.2.1 ((chartIncl R).op.map f), fun i => A.2.2 ((chartIncl R).op.obj i)⟩
  strat c := ⟨Native.epsilonF A c, by exact (ChartReconstruction.forwardStrat A c).normalized,
    by exact (ChartReconstruction.forwardStrat A c).cocycle⟩
  natural := by
    intro c d f
    exact (ChartReconstruction.forwardObj A).natural f

variable (R)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Evaluation in degree zero with
the first-diagonal isomorphism on F. -/
@[expose] def stratifyF : CrysF R ⥤ StratifiedF R where
  obj := stratifyFObj
  map {A B} f := ⟨(zeroF R).map f, by exact fun c => ChartReconstruction.epsilon_morphism A c f⟩
  map_id A := StratifiedF.Hom.ext ((zeroF R).map_id A)
  map_comp f g := StratifiedF.Hom.ext ((zeroF R).map_comp f g)

theorem stratifyF_equivalence : (stratifyF R).IsEquivalence := by
  have h (A B : CrysF R) (f : (stratifyF R).obj A ⟶ (stratifyF R).obj B) :
      ∃! t : A ⟶ B, (stratifyF R).map t = f := by
    obtain ⟨t, ht, hu⟩ := ChartReconstruction.unique_lift A B ⟨f.hom, f.comm⟩
    exact ⟨t, StratifiedF.Hom.ext ht, fun t' h' => hu t' (congrArg StratifiedF.Hom.hom h')⟩
  refine ⟨⟨fun {_ _ _ _} e => (h _ _ _).unique e rfl⟩, ⟨fun f => (h _ _ f).exists⟩, ⟨?_⟩⟩
  intro S
  obtain ⟨A, e, he⟩ := ChartReconstruction.realize (chartRingsF R) ⟨S.M, S.cart, S.strat, S.natural⟩
  exact ⟨A, ⟨(StratifiedF.isoMk S (stratifyFObj A) e he).symm⟩⟩

/-- The equivalence on the affine diagram, before introducing any operators. -/
@[expose] def crystalsStratifiedF : CrysF R ≌ StratifiedF R :=
  @Functor.asEquivalence _ _ _ _ (stratifyF R) (stratifyF_equivalence R)

end Charts

namespace Native

section Towers

variable (M : PresheafOfModulesOfCommRing.{0} (chartRings0F R)) (ℓ : Label R)

/-- The F module at a specified precision. -/
@[expose] def level (r : ℕ+) : ModuleCat.{0} (ringF (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R)) :=
  M.obj (op ⟨ℓ, r⟩)

/-- The inverse system before imposing the transition equations. -/
@[expose] def Families : Type := ∀ r : ℕ+, level M ℓ r

instance instAddFamilies : AddCommGroup (Families M ℓ) :=
  inferInstanceAs (AddCommGroup (∀ r : ℕ+, level M ℓ r))

instance instModuleFamilies : Module (coeffAF ℓ) (Families M ℓ) :=
  Module.compHom (∀ r : ℕ+, level M ℓ r) (RingHom.pi fun r : ℕ+ => coeffProjF ℓ r)

/-- The precision equations, with the actual maps of the given F presheaf. -/
@[expose] def Compatible (v : Families M ℓ) : Prop :=
  ∀ {r s : ℕ+} (h : r ≤ s), v r = (M.map (precisionHom ℓ h).op).hom (v s)

section

private theorem compatible_smul (a : coeffAF ℓ) {v : Families M ℓ} (hv : Compatible M ℓ v) :
    Compatible M ℓ (a • v) := by
  obtain ⟨b, rfl⟩ := (coeffChange ℓ).surjective a
  let β := Functor.whiskerRight (indexAlgebrasChange R)
    (forget₂ _ CommRingCat ⋙ forget₂ CommRingCat RingCat)
  let N : PresheafOfModulesOfCommRing.{0} (chartRings0 R) :=
    (PresheafOfModules.restrictScalars (Functor.whiskerLeft (chartIncl R).op β)).obj M
  intro r s hrs
  change coeffProjF ℓ r (coeffChange ℓ b) • v r =
    (M.map (precisionHom ℓ hrs).op).hom (coeffProjF ℓ s (coeffChange ℓ b) • v s)
  rw [coeffProjF_change, coeffProjF_change]
  exact systemCompat_smul N ℓ b (v := v) hv hrs

end

/-- Paper: Complete §I.2.2.2, p. 59. Inverse limit over the F quotient rings. -/
@[expose] def limit : Submodule (coeffAF ℓ) (Families M ℓ) where
  carrier := {v | Compatible M ℓ v}
  add_mem' {v w} hv hw := by
    intro r s h
    exact (congrArg₂ (· + ·) (hv h) (hw h)).trans
      ((M.map (precisionHom ℓ h).op).hom.map_add (v s) (w s)).symm
  zero_mem' := by
    intro r s h
    exact (M.map (precisionHom ℓ h).op).hom.map_zero.symm
  smul_mem' a _ hv := by exact compatible_smul M ℓ a hv

/-- Paper: Complete Definition I.2.2.3.1, p. 60. A flat `q`-connection on the limit
`M = lim_r M_r`: commuting continuous `ℋ`-linear operators `D_i : M → M`, `i ∈ V`, satisfying the
twisted Leibniz rule `D_i(f v) = ∂_{q,i}(f) v + σ_i(f) D_i(v)`. Continuity is with respect to the
topology defined by the projections `M → M_r`: each `M → M_r` of `D_i v` depends only on a
projection `M → M_s`. -/
structure Connection where
  D : Fin ℓ.generators.val.card → (limit M ℓ →+ limit M ℓ)
  habiro_linear : ∀ i (c : Habiro) (v : limit M ℓ),
    D i (algebraMap Habiro (coeffAF ℓ) c • v) = algebraMap Habiro (coeffAF ℓ) c • D i v
  continuous : ∀ i (r : ℕ+), ∃ s : ℕ+, ∀ v : limit M ℓ, v.1 s = 0 → (D i v).1 r = 0
  commute : ∀ i j v, D i (D j v) = D j (D i v)
  leibniz : ∀ i (f : coeffAF ℓ) (v : limit M ℓ),
    D i (f • v) = coeffPartialF ℓ i f • v + coeffSigmaF ℓ i f • D i v

variable {M ℓ}

/-- The operator `D_i` as an element of the monoid of additive endomorphisms. -/
@[expose] def Connection.op (nab : Connection M ℓ) (i : Fin ℓ.generators.val.card) :
    AddMonoid.End (limit M ℓ) := nab.D i

/-- The iterate `D^ν = ∏_i D_i^{ν_i}` of the operators of a connection. -/
@[expose] def Connection.pow (nab : Connection M ℓ) (ν : Exps ℓ.generators.val.card) :
    AddMonoid.End (limit M ℓ) :=
  (List.ofFn fun i : Fin ℓ.generators.val.card => nab.op i ^ (ν i)).prod
/-- Paper: Complete Definition I.2.2.3.1, p. 60. A `q`-connection is `h`-factorially
quasi-nilpotent if (i) `D^ν M ⊆ b_ν M` for every multi-index `ν`, and (ii) for `v ∈ M` and
`r ≥ 1` the image of `D^ν(v)/b_ν` in `M_r/d_r M_r` vanishes for all sufficiently large `|ν|`.
Division by `b_ν` is unique, since each cyclotomic factor of `b_ν` acts injectively on `M`
(Lemma I.2.2.2.2); the quotient is quantified as every `w` with `b_ν w = D^ν(v)`. -/
structure Connection.IsFactorialQN (nab : Connection M ℓ) : Prop where
  divisible : ∀ (ν : Exps ℓ.generators.val.card) (v : limit M ℓ),
    ∃ w : limit M ℓ, coeffScalarF ℓ ν.b • w = nab.pow ν v
  eventually_zero : ∀ (v : limit M ℓ) (r : ℕ+), ∃ N : ℕ,
    ∀ (ν : Exps ℓ.generators.val.card), N ≤ ν.deg → ∀ w : limit M ℓ,
      coeffScalarF ℓ ν.b • w = nab.pow ν v →
        ∃ y : level M ℓ r,
          w.1 r = coeffProjF ℓ r (coeffScalarF ℓ (dScalar r.val)) • y

end Towers

section Sections

open scoped Classical

variable {M N : PresheafOfModulesOfCommRing.{0} (chartRings0F R)} {ℓ ℓ' : Label R}

private theorem compatible_map (M : PresheafOfModulesOfCommRing.{0} (chartRings0F R)) (g : ℓ ⟶ ℓ')
    {v : Families M ℓ} (hv : Compatible M ℓ v) :
    Compatible M ℓ' (fun r : ℕ+ => (M.map (labelChartHom g r).op).hom (v r)) := by
  intro r s h
  have he : (precisionHom ℓ h).op ≫ (labelChartHom g r).op =
      (labelChartHom g s).op ≫ (precisionHom ℓ' h).op :=
    Quiver.Hom.unop_inj (Chart.Hom.ext (Arrow.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  exact (congrArg (M.map (labelChartHom g r).op).hom (hv h)).trans
    ((M.map_comp_apply (precisionHom ℓ h).op (labelChartHom g r).op (v s)).symm.trans
      ((M.congr_map_apply he (v s)).trans (M.map_comp_apply _ _ (v s))))

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The image `v ↦ v'` of a section of `M` over `(U, V)`
in the module over the new chart `(U', V')` along a map of labels, through the base change
isomorphisms `F^0_{c'} ⊗ M_c ≅ M_{c'}` at every precision. -/
@[expose] def Mmap (M : PresheafOfModulesOfCommRing.{0} (chartRings0F R)) (g : ℓ ⟶ ℓ')
    (v : limit M ℓ) : limit M ℓ' :=
  ⟨fun r : ℕ+ => (M.map (labelChartHom g r).op).hom (v.1 r), by exact compatible_map M g v.2⟩

theorem systemCompat_hom (φ : M ⟶ N) {v : Families M ℓ} (hv : Compatible M ℓ v) :
    Compatible N ℓ (fun r : ℕ+ => (φ.app (Opposite.op ⟨ℓ, r⟩)).hom (v r)) := by
  intro r s h
  have h0 : v r = (M.map (precisionHom ℓ h).op).hom (v s) := hv h
  show (φ.app (Opposite.op ⟨ℓ, r⟩)).hom (v r) =
    (N.map (precisionHom ℓ h).op).hom ((φ.app (Opposite.op ⟨ℓ, s⟩)).hom (v s))
  rw [h0]
  exact (PresheafOfModules.naturality_apply φ (precisionHom ℓ h).op (v s))

/-- The map `M → N` of limits induced by a morphism of presheaves of modules. -/
@[expose] def MlimMap (φ : M ⟶ N) (ℓ : Label R) (v : limit M ℓ) : limit N ℓ :=
  ⟨fun r : ℕ+ => (φ.app (Opposite.op ⟨ℓ, r⟩)).hom (v.1 r), systemCompat_hom φ v.2⟩

theorem MlimMap_id (M : PresheafOfModulesOfCommRing.{0} (chartRings0F R)) (ℓ : Label R)
    (v : limit M ℓ) : MlimMap (𝟙 M) ℓ v = v := by
  apply Subtype.ext
  funext r
  rfl

theorem MlimMap_comp {P : PresheafOfModulesOfCommRing.{0} (chartRings0F R)} (φ : M ⟶ N) (ψ : N ⟶ P)
    (ℓ : Label R) (v : limit M ℓ) : MlimMap (φ ≫ ψ) ℓ v = MlimMap ψ ℓ (MlimMap φ ℓ v) := by
  apply Subtype.ext
  funext r
  rfl
/-- Paper: Complete Equation (I.2.2.3.4), p. 61. The right hand side
`∑_{∅ ≠ E ⊆ α^{-1}(u)} (h X'_u)^{|E|−1} ((∏_{i∈E} D_i) v)'`. -/
@[expose] def collisionSum (nab : Connection M ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (v : limit M ℓ) : limit M ℓ' :=
  ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
      (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u),
    coeffHXF ℓ' u ^ (E.card - 1) • Mmap M g ((E.toList.map nab.op).prod v)

end Sections

end Native

open Native (limit)

section Systems

variable (R)

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The category of systems: a finite projective
Cartesian module `(M_r)` on the degree zero charts (compatible systems of finite projective
`F^0_{U,V,r}`-modules with base change isomorphisms), with for each `(U, V)` a flat
`h`-factorially quasi-nilpotent `q`-connection on the limit `M`, such that a map of labels
`α : V → V'` satisfies the collision formula
`D'_u(v') = ∑_{∅ ≠ E ⊆ α^{-1}(u)} (h X'_u)^{|E|−1} ((∏_{i∈E} D_i) v)'`. -/
structure SystemF where
  M : PresheafOfModulesOfCommRing.{0} (chartRings0F R)
  cart : finiteCartesian (chartRings0F R) M
  nab : ∀ ℓ : Label R, Native.Connection M ℓ
  quasiNilpotent : ∀ ℓ : Label R, (nab ℓ).IsFactorialQN
  collision : ∀ {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card) (v : limit M ℓ),
    (nab ℓ').D u (Native.Mmap M g v) = Native.collisionSum (nab ℓ) g u v

variable {R}

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. "Morphisms are compatible families of module
homomorphisms commuting with the connections." -/
@[ext] structure SystemF.Hom (X Y : SystemF R) where
  hom : X.M ⟶ Y.M
  comm : ∀ (ℓ : Label R) i (v : limit X.M ℓ),
    Native.MlimMap hom ℓ ((X.nab ℓ).D i v) = (Y.nab ℓ).D i (Native.MlimMap hom ℓ v)

theorem SystemF.comm_id (X : SystemF R) (ℓ : Label R) (i : Fin ℓ.generators.val.card)
    (v : limit X.M ℓ) :
    Native.MlimMap (𝟙 X.M) ℓ ((X.nab ℓ).D i v) = (X.nab ℓ).D i (Native.MlimMap (𝟙 X.M) ℓ v) := by
  rw [Native.MlimMap_id, Native.MlimMap_id]

theorem SystemF.comm_comp {X Y Z : SystemF R} (f : SystemF.Hom X Y) (g : SystemF.Hom Y Z)
    (ℓ : Label R) (i : Fin ℓ.generators.val.card) (v : limit X.M ℓ) :
    Native.MlimMap (f.hom ≫ g.hom) ℓ ((X.nab ℓ).D i v) = (Z.nab ℓ).D i (Native.MlimMap (f.hom ≫ g.hom) ℓ v) := by
  rw [Native.MlimMap_comp, Native.MlimMap_comp, f.comm, g.comm]

instance instCategorySystemF : Category (SystemF R) where
  Hom := SystemF.Hom
  id X := ⟨𝟙 X.M, SystemF.comm_id X⟩
  comp f g := ⟨f.hom ≫ g.hom, SystemF.comm_comp f g⟩
  id_comp f := SystemF.Hom.ext (Category.id_comp f.hom)
  comp_id f := SystemF.Hom.ext (Category.comp_id f.hom)
  assoc f g h := SystemF.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The underlying degree zero presheaf of a system. -/
@[expose] def SystemF.forgetM : SystemF R ⥤ PresheafOfModulesOfCommRing.{0} (chartRings0F R) where
  obj X := X.M
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

end Systems

namespace Native

open Masullo.PartII.Chapter2 (Pull pullGen pullSquare pullSquare_gen pull_induction pull_hom_ext)
open ModuleCat

section Taylor

variable (S : SystemF R) (Y : StratifiedF R)

/-- The actual F vertex inclusion on a tensor generator. -/
@[expose] def gen (c : Chart R) (i : Fin 2) (x : Y.M.obj (op c)) :
    pull (cosimpF R c) i (Y.M.obj (op c)) :=
  pullGen ((cosimpF R c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom _ x

/-- Paper: Complete (I.2.2.3.5), p. 61. The F fraction times the section
at the zero vertex on the first F diagonal. -/
@[expose] def term (ℓ : Label R) (r : ℕ+) (ν : Exps ℓ.generators.val.card)
    (x : Y.M.obj (op ⟨ℓ, r⟩)) :
    pull (cosimpF R ⟨ℓ, r⟩) (0 : Fin 2) (Y.M.obj (op ⟨ℓ, r⟩)) :=
  (show (cosimpF R ⟨ℓ, r⟩).obj ⦋1⦌ from
    resF (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonF (labelPresentation ℓ) ν)) •
      gen Y ⟨ℓ, r⟩ 0 x

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The native Taylor relation.
The identification of systems is allowed to be any isomorphism. The
equation is required for every family of divided iterates. -/
@[expose] def Taylor (e : S.M ⟶ Y.M) : Prop :=
  ∀ (ℓ : Label R) (r : ℕ+) (v : limit S.M ℓ) (w : Exps ℓ.generators.val.card → limit S.M ℓ),
    (∀ ν, coeffScalarF ℓ ν.b • w ν = (S.nab ℓ).pow ν v) →
    (Y.strat ⟨ℓ, r⟩).ε.hom (gen Y ⟨ℓ, r⟩ 1 (e.app (op ⟨ℓ, r⟩) (v.val r))) =
      ∑ᶠ ν, term Y ℓ r ν (e.app (op ⟨ℓ, r⟩) ((w ν).val r))

variable (R)

/-- A simultaneous presentation by F stratification and F connection,
with the comparison on the underlying degree-zero modules. Morphisms
in the comma category commute with both structures and the comparison. -/
@[expose] def paired : ObjectProperty
    (Comma (SystemF.forgetM (R := R)) (StratifiedF.forgetM (R := R))) :=
  fun P => IsIso P.hom ∧ Taylor P.left P.right P.hom

/-- Projection to systems and horizontal maps. -/
@[expose] def systems : (paired R).FullSubcategory ⥤ SystemF R :=
  (paired R).ι ⋙ Comma.fst _ _

/-- Projection to stratifications and edge-preserving maps. -/
@[expose] def strata : (paired R).FullSubcategory ⥤ StratifiedF R :=
  (paired R).ι ⋙ Comma.snd _ _

end Taylor

section Scalars

variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  (a : A ≃+* A') (b : B ≃+* B') (p : A →+* B) (q : A' →+* B')

local instance invPairScalar (e : A ≃+* A') :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

private def linearId (M : ModuleCat.{0} A') :
    (restrictScalars a.toRingHom).obj M ≃ₛₗ[a.toRingHom] M where
  __ := AddEquiv.refl _
  map_smul' _ _ := rfl

private theorem restrict_fp (M : ModuleCat.{0} A')
    (h : Module.Finite A' M ∧ Module.Projective A' M) :
    let N := (restrictScalars a.toRingHom).obj M
    Module.Finite A N ∧ Module.Projective A N := by
  obtain ⟨_, _⟩ := h
  let e := (linearId a M).symm
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Projective.of_equiv e⟩

private theorem reverse (h : b.toRingHom.comp p = q.comp a.toRingHom) :
    b.symm.toRingHom.comp q = p.comp a.symm.toRingHom := by
  ext x
  obtain ⟨y, rfl⟩ := a.surjective x
  change b.symm (q (a y)) = p (a.symm (a y))
  rw [a.symm_apply_apply, ← show b (p y) = q (a y) from RingHom.congr_fun h y,
    b.symm_apply_apply]

private theorem cancelSquare (h : b.toRingHom.comp p = q.comp a.toRingHom)
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} A'} (u : M ≃ₛₗ[a.toRingHom] N)
    (x : Pull p M) :
    pullSquare b.symm.toRingHom (reverse a b p q h) u.symm.toLinearMap
      (pullSquare b.toRingHom h u.toLinearMap x) = x := by
  refine pull_induction p M (P := fun z =>
    pullSquare b.symm.toRingHom (reverse a b p q h) u.symm.toLinearMap
      (pullSquare b.toRingHom h u.toLinearMap z) = z) ?_ ?_ x
  · intro c v
    rw [map_smulₛₗ, map_smulₛₗ, pullSquare_gen, pullSquare_gen]
    exact congrArg₂ (· • ·) (b.symm_apply_apply c)
      (congrArg (pullGen p M) (u.symm_apply_apply v))
  · intro v w hv hw
    rw [map_add, map_add, hv, hw]

private def scalarTensor (h : b.toRingHom.comp p = q.comp a.toRingHom)
    (M : ModuleCat.{0} A') :
    Pull p ((restrictScalars a.toRingHom).obj M) ≅ (restrictScalars b.toRingHom).obj (Pull q M) :=
  let u := linearId a M
  let t := pullSquare b.toRingHom h u.toLinearMap
  let f := ModuleCat.ofHom (X := Pull p ((restrictScalars a.toRingHom).obj M))
    (Y := (restrictScalars b.toRingHom).obj (Pull q M))
    { toFun := t, map_add' := t.map_add, map_smul' := t.map_smulₛₗ }
  haveI : IsIso f := (ConcreteCategory.isIso_iff_bijective _).mpr
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun x => pullSquare b.symm.toRingHom (reverse a b p q h) u.symm.toLinearMap x,
        fun x => cancelSquare a b p q h u x,
        fun x => cancelSquare a.symm b.symm q p (reverse a b p q h) u.symm x⟩)
  asIso f

private theorem scalarTensor_gen (h : b.toRingHom.comp p = q.comp a.toRingHom)
    (M : ModuleCat.{0} A') (x : (restrictScalars a.toRingHom).obj M) :
    (scalarTensor a b p q h M).hom (pullGen p _ x) = pullGen q M x :=
  pullSquare_gen _ h (linearId a M).toLinearMap x

end Scalars

section Diagram

variable {D : Type} [SmallCategory D] {B F : Dᵒᵖ ⥤ CommRingCat.{0}} (e : B ≅ F)

private def res : PresheafOfModulesOfCommRing.{0} F ⥤ PresheafOfModulesOfCommRing.{0} B :=
  PresheafOfModules.restrictScalars (Functor.whiskerRight e.hom (forget₂ _ RingCat))

private theorem restrict_cart {M : PresheafOfModulesOfCommRing.{0} F} (hM : finiteCartesian F M) :
    finiteCartesian B ((res e).obj M) := by
  refine ⟨?_, fun i => restrict_fp (Iso.commRingCatIsoToRingEquiv (e.app i)) (M.obj i) (hM.2 i)⟩
  intro i j f
  let a := Iso.commRingCatIsoToRingEquiv (e.app i)
  let b := Iso.commRingCatIsoToRingEquiv (e.app j)
  have h : b.toRingHom.comp (B.map f).hom = (F.map f).hom.comp a.toRingHom :=
    congrArg CommRingCat.Hom.hom (e.hom.naturality f)
  let t := scalarTensor a b _ _ h (M.obj i)
  let u := t ≪≫ (restrictScalars b.toRingHom).mapIso (cartIso hM.1 f)
  have hu : ((extendRestrictScalarsAdj (B.map f).hom).homEquiv
      (((res e).obj M).obj i) (((res e).obj M).obj j)) u.hom = ((res e).obj M).map f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    exact (congrArg (cartIso hM.1 f).hom.hom (scalarTensor_gen a b _ _ h (M.obj i) x)).trans
      (congrArg (fun k => k.hom x)
        (((extendRestrictScalarsAdj (F.map f).hom).homEquiv _ _).apply_symm_apply (M.map f)))
  let L := (extendRestrictScalarsAdj (B.map f).hom).homEquiv
    (((res e).obj M).obj i) (((res e).obj M).obj j)
  have hh : L.symm (((res e).obj M).map f) = u.hom :=
    (congrArg L.symm hu.symm).trans (L.symm_apply_apply _)
  exact hh.symm ▸ (show IsIso u.hom from u.isIso_hom)

end Diagram

end Native

namespace Native

section Change

variable (R)

/-- Multiplication on the diagram of all F charts. -/
@[expose] def ringIso : chartRings R ≅ chartRingsF R :=
  haveI := isIso_indexAlgebrasChange R
  Functor.isoWhiskerRight (asIso (indexAlgebrasChange R)) (forget₂ _ CommRingCat)

/-- The same comparison on degree zero. -/
@[expose] def zeroIso : chartRings0 R ≅ chartRings0F R :=
  Functor.isoWhiskerLeft (chartIncl R).op (ringIso R)

/-- The functor in the reverse scalar direction, on degree-zero modules. -/
@[expose] def bModules : PresheafOfModulesOfCommRing.{0} (chartRings0F R) ⥤
    PresheafOfModulesOfCommRing.{0} (chartRings0 R) :=
  PresheafOfModules.restrictScalars (Functor.whiskerRight (zeroIso R).hom (forget₂ _ RingCat))

/-- Multiplication on all Cartesian modules. -/
@[expose] def chartChangeF : Crys R ⥤ CrysF R :=
  (finiteCartesian (chartRingsF R)).lift
    (Crys.toPresheaf R ⋙ PresheafOfModules.restrictScalars (backScalars R))
    (fun M => by exact restrict_cart (ringIso R).symm M.2)

variable {R} {ℓ ℓ' : Label R}

section

variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}

/-- The identification of additive groups is the identity at every precision. -/
@[expose] def fromCommon : MlimF M ℓ ≃+ limit ((systemFChange R).obj M) ℓ :=
  AddEquiv.refl _

theorem fromCommon_smul (a : coeffAF ℓ) (v : MlimF M ℓ) :
    fromCommon (a • v) = a • fromCommon v :=
  Subtype.ext (funext fun r => projF_smul r a v)

/-- The connection in the new F modules, with the same additive operators. -/
@[expose] def fromOperators (d : QConnectionF M ℓ) :
    Connection ((systemFChange R).obj M) ℓ where
  D := d.D
  continuous := d.continuous
  commute := d.commute
  habiro_linear i a v := by
    obtain ⟨v, rfl⟩ := (fromCommon (M := M) (ℓ := ℓ)).surjective v
    rw [← fromCommon_smul]
    exact (congrArg fromCommon (d.habiro_linear i a v)).trans (fromCommon_smul _ _)
  leibniz i f v := by
    obtain ⟨v, rfl⟩ := (fromCommon (M := M) (ℓ := ℓ)).surjective v
    rw [← fromCommon_smul]
    exact (congrArg fromCommon (d.leibniz i f v)).trans
      ((map_add fromCommon _ _).trans (congrArg₂ (· + ·) (fromCommon_smul _ _) (fromCommon_smul _ _)))

theorem fromOperators_qn (d : QConnectionF M ℓ) (h : d.IsFactorialQN) :
    (fromOperators d).IsFactorialQN := by
  refine ⟨fun ν v => ?_, fun v r => ?_⟩
  · obtain ⟨w, hw⟩ := h.divisible ν v
    exact ⟨fromCommon w, (fromCommon_smul _ _).symm.trans (congrArg fromCommon hw)⟩
  · obtain ⟨k, hk⟩ := h.eventually_zero v r
    refine ⟨k, fun ν hn w hw => hk ν hn w ?_⟩
    exact fromCommon.injective ((fromCommon_smul _ _).trans hw)

/-- Paper: Complete Equation (I.2.2.3.4), p. 61. The collision sum in the
new system is the sum calculated with the fractional operators. -/
theorem fromOperators_collision (d : QConnectionF M ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) (v : MlimF M ℓ) :
    collisionSum (fromOperators d) g u (fromCommon v) = fromCommon (collisionSumF d g u v) := by
  classical
  rw [collisionSumF, map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  exact (fromCommon_smul (coeffHXF ℓ' u ^ (E.card - 1))
    (MmapF M g ((E.toList.map d.op).prod v))).symm

end

/-- Change of a B system along the multiplication maps at every precision. -/
@[expose] def changeSystemObj (P : Crystals.System R) : SystemF R where
  M := (systemFChange R).obj P.M
  cart := by exact restrict_cart (zeroIso R).symm P.cart
  nab ℓ := fromOperators (transportConn (P.nab ℓ))
  quasiNilpotent ℓ := fromOperators_qn _ ((factorialQN_change _).mpr (P.quasiNilpotent ℓ))
  collision g u v := by
    exact (congrArg fromCommon ((congrArg transfer (P.collision g u v)).trans
      (collision_change (P.nab _) g u v).symm)).trans (fromOperators_collision _ g u v).symm

variable (R)

/-- The comparison on horizontal arrows. -/
@[expose] def changeSystem : Crystals.System R ⥤ SystemF R where
  obj := changeSystemObj
  map f := ⟨(systemFChange R).map f.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Change

section Inverse

section

variable {D : Type} [SmallCategory D] {B F : Dᵒᵖ ⥤ CommRingCat.{0}} (e : B ≅ F)

private def round (M : PresheafOfModulesOfCommRing.{0} F) :
    (res e.symm).obj ((res e).obj M) ≅ M :=
  PresheafOfModules.isoMk
    (fun i => ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (e.app i).commRingCatIsoToRingEquiv).unitIso.app (M.obj i)).symm)
    (fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end

variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0F R)} {ℓ ℓ' : Label R}

private def back : limit M ℓ ≃+ Mlim ((bModules R).obj M) ℓ := AddEquiv.refl _

private theorem back_smul (a : coeffA ℓ) (v : limit M ℓ) :
    back (coeffChange ℓ a • v) = a • back v := by
  refine Subtype.ext (funext fun r => ?_)
  change coeffProjF ℓ r (coeffChange ℓ a) • v.val r =
    quotEquiv (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) (coeffProj ℓ r a) • v.val r
  rw [coeffProjF_change]

private theorem back_scalar (s : Polynomial ℤ) (v : limit M ℓ) :
    back (coeffScalarF ℓ s • v) = coeffScalar ℓ s • back v := by
  rw [coeffScalarF_change, back_smul]

private def backConnection (d : Connection M ℓ) : QConnection ((bModules R).obj M) ℓ where
  D := d.D
  continuous := d.continuous
  commute := d.commute
  habiro_linear i a v := by
    obtain ⟨v, rfl⟩ := (back (M := M) (ℓ := ℓ)).surjective v
    rw [← back_smul, AlgEquiv.commutes]
    exact (congrArg back (d.habiro_linear i a v)).trans (by
      rw [← (coeffChange ℓ).commutes]
      exact back_smul _ (d.D i v))
  leibniz i f v := by
    obtain ⟨v, rfl⟩ := (back (M := M) (ℓ := ℓ)).surjective v
    rw [← back_smul]
    have h := d.leibniz i (coeffChange ℓ f) v
    rw [coeffPartialF_change, coeffSigmaF_change] at h
    exact (congrArg back h).trans
      ((map_add back _ _).trans (congrArg₂ (· + ·) (back_smul _ _) (back_smul _ _)))

private theorem back_qn (d : Connection M ℓ) (h : d.IsFactorialQN) :
    (backConnection d).IsFactorialQN := by
  refine ⟨fun ν v => ?_, fun v r => ?_⟩
  · obtain ⟨w, hw⟩ := h.divisible ν v
    exact ⟨back w, (back_scalar _ _).symm.trans (congrArg back hw)⟩
  · obtain ⟨k, hk⟩ := h.eventually_zero v r
    refine ⟨k, fun ν hn w hw => ?_⟩
    obtain ⟨y, hy⟩ := hk ν hn w ((back (M := M) (ℓ := ℓ)).injective
      ((back_scalar _ w).trans hw))
    rw [coeffScalarF_change, coeffProjF_change] at hy
    exact ⟨y, hy⟩

private theorem back_collision (d : Connection M ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) (v : limit M ℓ) :
    back (collisionSum d g u v) = Crystals.collisionSum (backConnection d) g u (back v) := by
  classical
  rw [Native.collisionSum, Crystals.collisionSum, map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [coeffHXF_change, ← map_pow]
  exact back_smul _ _

private def backSystem (P : SystemF R) : Crystals.System R where
  M := (bModules R).obj P.M
  cart := restrict_cart (zeroIso R) P.cart
  nab ℓ := backConnection (P.nab ℓ)
  quasiNilpotent ℓ := back_qn _ (P.quasiNilpotent ℓ)
  collision g u v := (congrArg back (P.collision g u v)).trans (back_collision _ g u v)

variable (R)

private def inverseSystem : SystemF R ⥤ Crystals.System R where
  obj := backSystem
  map f := ⟨(bModules R).map f.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The comparison of systems is
an equivalence, also on horizontal morphisms. -/
theorem changeSystem_equivalence : (changeSystem R).IsEquivalence := by
  let u : 𝟭 _ ≅ changeSystem R ⋙ inverseSystem R :=
    NatIso.ofComponents (fun P =>
      Crystals.System.isoMk P _ (round (zeroIso R).symm P.M).symm (fun _ _ _ => rfl))
      (fun _ => Crystals.System.Hom.ext (PresheafOfModules.hom_ext fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  let v : inverseSystem R ⋙ changeSystem R ≅ 𝟭 _ :=
    NatIso.ofComponents (fun P => {
      hom := ⟨(round (zeroIso R) P.M).hom, fun _ _ _ => rfl⟩
      inv := ⟨(round (zeroIso R) P.M).inv, fun _ _ _ => rfl⟩
      hom_inv_id := SystemF.Hom.ext (round (zeroIso R) P.M).hom_inv_id
      inv_hom_id := SystemF.Hom.ext (round (zeroIso R) P.M).inv_hom_id })
      (fun _ => SystemF.Hom.ext (PresheafOfModules.hom_ext fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  exact (CategoryTheory.Equivalence.mk _ _ u v).isEquivalence_functor

end Inverse

section Whole

private def liftChartIso {D E : Type*} [Category* D] [Category* E] (P : ObjectProperty E)
    (F G : D ⥤ P.FullSubcategory) (e : F ⋙ P.ι ≅ G ⋙ P.ι) : F ≅ G :=
  NatIso.ofComponents (fun A => P.isoMk (e.app A)) (fun f => P.hom_ext (e.hom.naturality f))

variable (X : SmSch)

private def comparePresheaves :
    Native.readFScalars X ⋙ (finiteCartesian (chartRingsF (RX X))).ι ≅
      readF X ⋙ Crys.toPresheaf (RX X) ⋙
        PresheafOfModules.restrictScalars.{0} (backScalars (RX X)) :=
  Globalisation.readFScalars X

private def compareCharts : Native.readFScalars X ≅ readF X ⋙ chartChangeF (RX X) :=
  liftChartIso (finiteCartesian (chartRingsF (RX X))) (Native.readFScalars X)
    (readF X ⋙ chartChangeF (RX X)) (comparePresheaves X)

/-- The comparison is induced by the isomorphism from the image of the
whole B chart to the whole F chart, at each index independently. -/
def chartSquare : Native.readFScalars X ≅ changeCrystal X ⋙ readB X ⋙ chartChangeF (RX X) :=
  compareCharts X ≪≫ Functor.isoWhiskerRight (readChange X).symm (chartChangeF (RX X))

theorem chartChangeF_equivalence : (chartChangeF (RX X)).IsEquivalence := by
  have := Native.readFScalars_equivalence X
  have := change_finite_locally_free_crystals X
  have := readB_equivalence X
  have : ((changeCrystal X ⋙ readB X) ⋙ chartChangeF (RX X)).IsEquivalence :=
    Functor.isEquivalence_of_iso (chartSquare X)
  exact Functor.isEquivalence_of_comp_left (changeCrystal X ⋙ readB X) _

/-- Restricting the inverse B equivalence to its zero vertices. -/
private def identify : Stratified.forgetM (R := RX X) ≅
    (stratificationEquiv X).inverse ⋙ Crys.toPresheaf (RX X) ⋙ degZero (RX X) :=
  let E := stratificationEquiv X
  let e := (crystals_stratifications (RX X)).choose_spec.2.choose
  (E.invFunIdAssoc Stratified.forgetM).symm ≪≫ Functor.isoWhiskerLeft E.inverse e

end Whole

section Edge

private theorem diagram_comp {D : Type*} [Category* D] {A B C U V W T : D}
    (e : A ⟶ B) (e' : C ⟶ U) (a : A ⟶ C) (b : B ⟶ U) (p : C ⟶ V) (q : U ⟶ W)
    (s : V ⟶ T) (t : W ⟶ T) (h : e' ≫ q ≫ t = p ≫ s) (k : a ≫ e' = e ≫ b) :
    e ≫ (b ≫ q) ≫ t = (a ≫ p) ≫ s := by
  rw [Category.assoc, Category.assoc, ← h, ← Category.assoc, ← k, Category.assoc]

open ModuleCat
open Masullo.PartII.Chapter2 (Pull pullGen pull_hom_ext pullMap_gen)
local notation "atV" R:max c:max i:max =>
  Quiver.Hom.op (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))

private theorem cart_gen {D : Type} [SmallCategory D] {B : Dᵒᵖ ⥤ CommRingCat.{0}}
    {M : PresheafOfModulesOfCommRing.{0} B} (h : Masullo.ADII.Site.Cartesian B M)
    {i j : Dᵒᵖ} (f : i ⟶ j) (x : M.obj i) :
    (cartIso h f).hom (pullGen (B.map f).hom _ x) = M.map f x :=
  congrArg (fun k => k.hom x)
    (((extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).apply_symm_apply (M.map f))

private theorem map_gen {D : SimplexCategory ⥤ CommRingCat.{0}}
    {M N : ModuleCat.{0} (D.obj ⦋0⦌)} (i : Fin 2) (f : M ⟶ N) (x : M) :
    let p := (D.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
    pullMap (B := D) i f (pullGen p M x) = pullGen p N (f x) :=
  pullMap_gen _ _ _

variable {X : SmSch}

/-- The vertex square for the inverse comparison isomorphism on B. -/
private theorem identify_edge (Y : Stratified (RX X)) (c : Chart (RX X)) :
    let A := (stratificationEquiv X).inverse.obj Y
    let f := ((identify X).hom.app Y).app (op c)
    (Y.strat c).ε.hom ≫ pullMap (B := cosimp (RX X) c) 0 f ≫ (cartIso A.2.1 (atV (RX X) c 0)).hom =
      pullMap (B := cosimp (RX X) c) 1 f ≫ (cartIso A.2.1 (atV (RX X) c 1)).hom := by
  let E := stratificationEquiv X
  let A := E.inverse.obj Y
  let u := (E.counitIso.inv.app Y).hom.app (op c)
  let v := ((crystals_stratifications (RX X)).choose_spec.2.choose.hom.app A).app (op c)
  let p := fun i : Fin 2 => cartIso A.2.1 (atV (RX X) c i)
  let D := cosimp (RX X) c
  have h : ((E.functor.obj A).strat c).ε.hom ≫ pullMap (B := D) 0 v ≫ (p 0).hom =
      pullMap (B := D) 1 v ≫ (p 1).hom :=
    (crystals_stratifications (RX X)).choose_spec.2.choose_spec A c
  have k := (E.counitIso.inv.app Y).comm c
  have comp (i : Fin 2) : pullMap (B := D) i (u ≫ v) =
      pullMap (B := D) i u ≫ pullMap (B := D) i v := Functor.map_comp _ _ _
  change (Y.strat c).ε.hom ≫ pullMap (B := D) 0 (u ≫ v) ≫ (p 0).hom =
    pullMap (B := D) 1 (u ≫ v) ≫ (p 1).hom
  change pullMap (B := D) 1 u ≫ ((E.functor.obj A).strat c).ε.hom =
    (Y.strat c).ε.hom ≫ pullMap (B := D) 0 u at k
  rw [comp, comp]
  exact diagram_comp _ _ _ _ _ _ _ _ h k

end Edge

section Comparison

open ModuleCat
open Masullo.PartII.Chapter2 (pullGen pull_hom_ext)

private theorem mapFinsum {A : Type} [CommRing A] {M N : ModuleCat.{0} A}
    (u : M ≅ N) {I : Type} (f : I → M) (g : I → N) (h : ∀ i, u.hom (f i) = g i) :
    u.hom (∑ᶠ i, f i) = ∑ᶠ i, g i :=
  (u.hom.hom.toAddMonoidHom.map_finsum_of_injective
    (ConcreteCategory.bijective_of_isIso u.hom).1 f).trans
      (congrArg (fun k : I → N => ∑ᶠ i, k i) (funext h))

variable (X : SmSch)

/-- The F stratification obtained by changing a Cartesian B module in all
degrees, after realizing the given B stratification. -/
@[expose] def changeStrata : Stratified (RX X) ⥤ StratifiedF (RX X) :=
  (stratificationEquiv X).inverse ⋙ chartChangeF (RX X) ⋙ stratifyF (RX X)

private def identifyF : Stratified.forgetM ⋙ systemFChange (RX X) ≅
    changeStrata X ⋙ StratifiedF.forgetM :=
  Functor.isoWhiskerRight (identify X) (systemFChange (RX X))

variable {X} (Y : Stratified (RX X)) (ℓ : Label (RX X)) (r : ℕ+)

local notation "c₀" => (Chart.mk ℓ r : Chart (RX X))
local notation "A₀" => Functor.obj (CategoryTheory.Equivalence.inverse (stratificationEquiv X)) Y
local notation "Z₀" => Functor.obj (changeStrata X) Y
local notation "β₀" => Iso.app (identify X) Y
local notation "α₀" => Iso.app (identifyF X) Y
local notation "position" i:max =>
  Quiver.Hom.op (Index.degMap (RX X) c₀ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))

private def targetPull (i : Fin 2) : ModuleCat.{0} (ringF (⟨c₀, ⦋1⦌⟩ : Index (RX X))) :=
  pull (cosimpF (RX X) c₀) i ((Z₀).M.obj (op c₀))

private theorem vertex_edge_aux {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E)
    {A B C U V : D} {S T : E}
    (e : A ⟶ B) (a : A ≅ C) (b : B ≅ U) (p : C ≅ V) (q : U ≅ V)
    (r : S ≅ F.obj V) (s : T ≅ F.obj V)
    (h : e ≫ b.hom ≫ q.hom = a.hom ≫ p.hom) :
    F.map e ≫ (F.mapIso (b ≪≫ q) ≪≫ s.symm).hom =
      (F.mapIso (a ≪≫ p) ≪≫ r.symm).hom ≫ (r ≪≫ s.symm).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← F.map_comp, h]

/-- The identification at a vertex, through the common degree-one
module. Its normalization is checked on tensor generators below. -/
private def vertexTensor (i : Fin 2) :
    pullF Y.M ℓ r i ≅ targetPull Y ℓ r i :=
  let t := (PresheafOfModules.evaluation (chartRings0 (RX X) ⋙ forget₂ _ RingCat) (op c₀)).mapIso β₀
  let p := pullMapIso (B := cosimp (RX X) c₀) i t ≪≫ (cartIso (A₀).2.1 (position i))
  let z := (quotEquiv (⟨c₀, ⦋1⦌⟩ : Index (RX X))).symm.toRingHom
  (restrictScalars z).mapIso p ≪≫ (cartIso ((chartChangeF (RX X)).obj A₀).2.1 (position i)).symm

private theorem vertexTensor_gen (i : Fin 2) (x : systemModule Y.M ℓ r) :
    (vertexTensor Y ℓ r i).hom
      (pullGen ((cosimp (RX X) c₀).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom (Y.M.obj (op c₀)) x) =
      gen Z₀ c₀ i ((α₀).hom.app (op c₀) x) := by
  let F := (chartChangeF (RX X)).obj A₀
  let a := cartIso F.2.1 (position i)
  let p := cartIso (A₀).2.1 (position i)
  let f := (β₀).hom.app (op c₀)
  have h := (congrArg p.hom.hom (map_gen (D := cosimp (RX X) c₀) i f x)).trans
    (cart_gen (A₀).2.1 (position i) (f x))
  have e := cart_gen F.2.1 (position i) ((α₀).hom.app (op c₀) x)
  exact (congrArg a.inv.hom (h.trans e.symm)).trans
    (congrArg (fun k => k.hom (gen Z₀ c₀ i ((α₀).hom.app (op c₀) x))) a.hom_inv_id)

/-- The old F-linear isomorphism agrees with the actual stratification
between the two F tensor products under these two identifications. -/
private theorem vertexTensor_edge :
    (Globalisation.epsilonF Y ℓ r).hom ≫ (vertexTensor Y ℓ r 0).hom =
      (vertexTensor Y ℓ r 1).hom ≫ ((Z₀).strat c₀).ε.hom := by
  let F := (chartChangeF (RX X)).obj A₀
  let p := fun i : Fin 2 => cartIso F.2.1 (position i)
  let z := (quotEquiv (⟨c₀, ⦋1⦌⟩ : Index (RX X))).symm.toRingHom
  let t := (PresheafOfModules.evaluation (chartRings0 (RX X) ⋙ forget₂ _ RingCat) (op c₀)).mapIso β₀
  let a := fun i : Fin 2 => pullMapIso (B := cosimp (RX X) c₀) i t
  exact vertex_edge_aux (restrictScalars z) (Y.strat c₀).ε.hom (a 1) (a 0)
    (cartIso (A₀).2.1 (position 1)) (cartIso (A₀).2.1 (position 0))
    (p 1) (p 0) (identify_edge Y c₀)

private theorem vertexTensor_term (ν : Exps ℓ.generators.val.card) (x : systemModuleF Y.M ℓ r) :
    (vertexTensor Y ℓ r 0).hom (newtonTermF ℓ ν r x) =
      term Z₀ ℓ r ν ((α₀).hom.app (op c₀) x) := by
  let a := resF (⟨c₀, ⦋1⦌⟩ : Index (RX X)) (newtonF (labelPresentation ℓ) ν)
  exact (map_smul (vertexTensor Y ℓ r 0).hom.hom a (show pullF Y.M ℓ r 0 from
    powUnit Y.M ℓ 1 r x)).trans (congrArg (a • ·) (vertexTensor_gen Y ℓ r 0 x))

private theorem vertexTensor_series (w : Exps ℓ.generators.val.card → MlimF Y.M ℓ) :
    (vertexTensor Y ℓ r 0).hom (seriesAtF ℓ w r) =
      ∑ᶠ ν, term Z₀ ℓ r ν ((α₀).hom.app (op c₀) (projF r (w ν))) :=
  mapFinsum (vertexTensor Y ℓ r 0) (fun ν => newtonTermF ℓ ν r (projF r (w ν))) _
    (fun ν => vertexTensor_term Y ℓ r ν _)

private theorem vertexTensor_value (v : MlimF Y.M ℓ) :
    (vertexTensor Y ℓ r 0).hom (taylorValueF Y ℓ r v) =
      ((Z₀).strat c₀).ε.hom (gen Z₀ c₀ 1 ((α₀).hom.app (op c₀) (projF r v))) :=
  (congrArg (fun k => k.hom (pullUnitOne Y.M ℓ r (projF r v))) (vertexTensor_edge Y ℓ r)).trans
    (congrArg ((Z₀).strat c₀).ε.hom.hom (vertexTensor_gen Y ℓ r 1 _))

/-- The comparison on the operator side, forgetting the common-coordinate
stratification. The resulting object contains only F modules. -/
@[expose] def realizeSystem (X : SmSch) : ConnPairF X ⥤ SystemF (RX X) :=
  (connChange X).inverse ⋙ ConnPair.toSystem (RX X) ⋙ changeSystem (RX X)

private theorem unique_division (P : ConnPairF X) (v w : MlimF P.Y.M ℓ)
    (ν : Exps ℓ.generators.val.card)
    (hw : coeffScalarF ℓ ν.b • fromCommon w =
      (((realizeSystem X).obj P).nab ℓ).pow ν (fromCommon v)) :
    divIterF (P.nab ℓ) (P.quasiNilpotent ℓ) ν v = w := by
  have h : coeffScalarF ℓ ν.b • w = (P.nab ℓ).pow ν v :=
    (fromCommon (M := P.Y.M) (ℓ := ℓ)).injective ((fromCommon_smul _ _).trans hw)
  have eq (x : MlimF P.Y.M ℓ) := divided_eq_iff (P.toB.nab ℓ) ν (transfer.symm v) (transfer.symm x)
  exact congrArg transfer (localTaylor_b_cancel (TowerAt.of_finiteCartesian P.Y.cart ℓ) ν
    (((eq _).mp ((P.quasiNilpotent ℓ).divisible ν v).choose_spec).trans ((eq w).mp h).symm))

/-- The independent F edge has the Taylor coefficients computed on the
prime-power algebra. The comparison uses the two Cartesian vertex maps. -/
private theorem realizesTaylor (P : ConnPairF X) :
    Taylor ((realizeSystem X).obj P) ((changeStrata X).obj P.Y) ((identifyF X).hom.app P.Y) := by
  intro ℓ r v w hw
  let z : MlimF P.Y.M ℓ := v
  let t := fun ν => divIterF (P.nab ℓ) (P.quasiNilpotent ℓ) ν z
  have he : t = fun ν => (show MlimF P.Y.M ℓ from w ν) :=
    funext fun ν => unique_division ℓ P z (w ν) ν (hw ν)
  exact (vertexTensor_value P.Y ℓ r z).symm.trans
    ((congrArg (vertexTensor P.Y ℓ r 0).hom.hom (P.taylor ℓ r z)).trans
      ((vertexTensor_series P.Y ℓ r t).trans
        (congrArg (fun f : Exps ℓ.generators.val.card → MlimF P.Y.M ℓ =>
          ∑ᶠ ν, term ((changeStrata X).obj P.Y) ℓ r ν
            (((identifyF X).hom.app P.Y).app (op ⟨ℓ, r⟩) (projF r (f ν)))) he)))

end Comparison

section Pairs

variable (X : SmSch)

/-- Change both components, using the actual Cartesian F diagram on
the stratification side. -/
private def realize : ConnPairF X ⥤ (paired (RX X)).FullSubcategory where
  obj P := ⟨⟨(realizeSystem X).obj P, (changeStrata X).obj P.Y, (identifyF X).hom.app P.Y⟩,
    inferInstanceAs (IsIso ((identifyF X).hom.app P.Y)), realizesTaylor P⟩
  map f := ObjectProperty.homMk ⟨(realizeSystem X).map f, (changeStrata X).map f.hom,
    (identifyF X).hom.naturality f.hom⟩
  map_id P := ObjectProperty.hom_ext _ (Comma.hom_ext _ _ ((realizeSystem X).map_id P)
    ((changeStrata X).map_id P.Y))
  map_comp f g := ObjectProperty.hom_ext _ (Comma.hom_ext _ _ ((realizeSystem X).map_comp f g)
    ((changeStrata X).map_comp f.hom g.hom))

theorem realizeSystem_equivalence : (realizeSystem X).IsEquivalence := by
  have := (crystals_connections (R := RX X)).2.1
  have := changeSystem_equivalence (RX X)
  exact Functor.isEquivalence_trans (connChange X).inverse
    (ConnPair.toSystem (RX X) ⋙ changeSystem (RX X))

private theorem realizeStrata_equivalence :
    (realize X ⋙ strata (RX X)).IsEquivalence := by
  have := (crystals_connections (R := RX X)).1
  have := chartChangeF_equivalence X
  have := stratifyF_equivalence (RX X)
  have : (ConnPairF.toStratified X).IsEquivalence :=
    Functor.isEquivalence_trans (connChange X).inverse (ConnPair.toStratified (RX X))
  exact Functor.isEquivalence_trans (ConnPairF.toStratified X)
    ((stratificationEquiv X).inverse ⋙ chartChangeF (RX X) ⋙ stratifyF (RX X))

end Pairs

section Horizontal

open ModuleCat
open Masullo.PartII.Chapter2 (pull_hom_ext)
private theorem commute_iterates {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    {n : ℕ} (p : Fin n → AddMonoid.End A) (q : Fin n → AddMonoid.End B)
    (h : ∀ i x, f (p i x) = q i (f x)) (x : A) :
    f ((List.ofFn p).prod x) = (List.ofFn q).prod (f x) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0 _).trans (congrArg (q 0) (ih (fun i => p i.succ) (fun i => q i.succ)
      (fun i => h i.succ)))

private theorem commute_powers {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (p : AddMonoid.End A) (q : AddMonoid.End B) (h : ∀ x, f (p x) = q (f x))
    (n : ℕ) (x : A) : f ((p ^ n) x) = (q ^ n) (f x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (h _).trans (congrArg q ih)

variable {S T : SystemF R} {Y Z : StratifiedF R}

private theorem divided_map (f : S ⟶ T) (ℓ : Label R) (ν : Exps ℓ.generators.val.card)
    (v w : limit S.M ℓ) (h : coeffScalarF ℓ ν.b • w = (S.nab ℓ).pow ν v) :
    coeffScalarF ℓ ν.b • MlimMap f.hom ℓ w = (T.nab ℓ).pow ν (MlimMap f.hom ℓ v) := by
  have hm : MlimMap f.hom ℓ (coeffScalarF ℓ ν.b • w) = coeffScalarF ℓ ν.b • MlimMap f.hom ℓ w :=
    Subtype.ext (funext fun r => map_smul (f.hom.app (op ⟨ℓ, r⟩)).hom
      (show (chartRings0F R).obj (op ⟨ℓ, r⟩) from coeffProjF ℓ r (coeffScalarF ℓ ν.b))
      (show S.M.obj (op ⟨ℓ, r⟩) from w.val r))
  rw [← hm, h]
  exact commute_iterates (MlimMap f.hom ℓ) (fun i => (S.nab ℓ).op i ^ ν i)
    (fun i => (T.nab ℓ).op i ^ ν i)
    (fun i => commute_powers _ _ _ (f.comm ℓ i) _) v

private theorem gen_map (u : Y.M ≅ Z.M) (c : Chart R) (i : Fin 2) (x : Y.M.obj (op c)) :
    pullMap (B := cosimpF R c) i (u.hom.app (op c)) (gen Y c i x) =
      gen Z c i (u.hom.app (op c) x) :=
  map_gen (D := cosimpF R c) i _ x

private theorem term_map (u : Y.M ≅ Z.M) (ℓ : Label R) (r : ℕ+)
    (ν : Exps ℓ.generators.val.card) (x : Y.M.obj (op ⟨ℓ, r⟩)) :
    pullMap (B := cosimpF R ⟨ℓ, r⟩) 0 (u.hom.app (op ⟨ℓ, r⟩)) (term Y ℓ r ν x) =
      term Z ℓ r ν (u.hom.app (op ⟨ℓ, r⟩) x) := by
  let a : (cosimpF R ⟨ℓ, r⟩).obj ⦋1⦌ :=
    resF (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonF (labelPresentation ℓ) ν)
  exact (map_smul (pullMap (B := cosimpF R ⟨ℓ, r⟩) 0 (u.hom.app (op ⟨ℓ, r⟩))).hom a
    (gen Y _ 0 x)).trans (congrArg (a • ·) (gen_map (Y := Y) (Z := Z) u _ 0 x))

/-- Transport the Taylor equation along an isomorphism of F stratifications. -/
theorem Taylor.iso {e : S.M ⟶ Y.M} (h : Taylor S Y e) (a : Y ≅ Z) :
    Taylor S Z (e ≫ a.hom.hom) := by
  intro ℓ r v w hw
  let c : Chart R := ⟨ℓ, r⟩
  let u := StratifiedF.forgetM.mapIso a
  let ev := PresheafOfModules.evaluation.{0} (chartRings0F R ⋙ forget₂ _ RingCat) (op c)
  let p := pullMapIso (B := cosimpF R c) (0 : Fin 2) (ev.mapIso u)
  let x := e.app (op c) (v.val r)
  have hu := congrArg (fun k => k.hom (gen Y c 1 x)) (a.hom.comm c)
  exact (congrArg (Z.strat c).ε.hom.hom (gen_map (Y := Y) (Z := Z) u c 1 x).symm).trans
    (hu.trans ((congrArg p.hom.hom (h ℓ r v w hw)).trans
      (mapFinsum p _ _ fun ν => term_map (Y := Y) (Z := Z) u ℓ r ν _)))

private theorem taylor_compatible (e : S.M ≅ Y.M) (d : T.M ≅ Z.M)
    (he : Taylor S Y e.hom) (hd : Taylor T Z d.hom) (f : S ⟶ T)
    (u : Y.M ≅ Z.M) (hu : e.hom ≫ u.hom = f.hom ≫ d.hom) (ℓ : Label R) (r : ℕ+) :
    let c : Chart R := ⟨ℓ, r⟩
    pullMap (B := cosimpF R c) 1 (u.hom.app (op c)) ≫ (Z.strat c).ε.hom =
      (Y.strat c).ε.hom ≫ pullMap (B := cosimpF R c) 0 (u.hom.app (op c)) := by
  intro c
  apply pull_hom_ext
  intro y
  let ev := PresheafOfModules.evaluation.{0} (chartRings0F R ⋙ forget₂ _ RingCat) (op c)
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (ev.mapIso e).hom).2 y
  obtain ⟨v, hv⟩ := limit_lift (TowerAt.of_finiteCartesian (backSystem S).cart ℓ) r x
  let z : limit S.M ℓ := v
  have hz : x = z.val r := hv.symm
  clear hv
  subst x
  choose w hw using fun ν => (S.quasiNilpotent ℓ).divisible ν z
  have eq (x : S.M.obj (op c)) :
      u.hom.app (op c) (e.hom.app (op c) x) = d.hom.app (op c) (f.hom.app (op c) x) :=
    congrArg (fun k => (k.app (op c)).hom x) hu
  let w' := fun ν => MlimMap f.hom ℓ (w ν)
  have h1 := hd ℓ r (MlimMap f.hom ℓ z) w' (fun ν => divided_map f ℓ ν z _ (hw ν))
  have h2 := he ℓ r z w hw
  let p := pullMapIso (B := cosimpF R c) (0 : Fin 2) (ev.mapIso u)
  refine (congrArg (Z.strat c).ε.hom.hom ((gen_map (Y := Y) (Z := Z) u c 1 _).trans
    (congrArg (gen Z c 1) (eq (z.val r))))).trans (h1.trans ?_)
  symm
  exact (congrArg p.hom.hom h2).trans (mapFinsum p _ _ fun ν =>
    (term_map (Y := Y) (Z := Z) u ℓ r ν _).trans (congrArg (term Z ℓ r ν) (eq ((w ν).val r))))

private def pairedIso {P Q : (paired R).FullSubcategory}
    (f : P.obj.left ≅ Q.obj.left) : P ≅ Q := by
  have := P.property.1
  have := Q.property.1
  let e := asIso P.obj.hom
  let d := asIso Q.obj.hom
  let u := e.symm ≪≫ SystemF.forgetM.mapIso f ≪≫ d
  have hu : e.hom ≫ u.hom = f.hom.hom ≫ d.hom := e.hom_inv_id_assoc _
  let a := StratifiedF.isoMk P.obj.right Q.obj.right u (fun c =>
    taylor_compatible e d P.property.2 Q.property.2 f.hom u hu c.label c.r)
  exact ObjectProperty.isoMk _ (Comma.isoMk f a hu.symm)

instance instFaithfulSystems : (systems R).Faithful where
  map_injective {P Q} f g h := by
    have : f.hom.left = g.hom.left := h
    refine ObjectProperty.hom_ext _ (Comma.hom_ext _ _ this (StratifiedF.Hom.ext ?_))
    have := P.property.1
    apply (cancel_epi P.obj.hom).mp
    exact (CommaMorphism.w f.hom).symm.trans
      ((congrArg (fun k => SystemF.forgetM.map k ≫ Q.obj.hom) h).trans (CommaMorphism.w g.hom))

end Horizontal

section Projections

variable (X : SmSch)

private theorem realize_equivalence : (realize X).IsEquivalence := by
  let F := realize X ⋙ systems (RX X)
  have : F.IsEquivalence := realizeSystem_equivalence X
  refine ⟨⟨fun {_ _ _ _} e => F.map_injective ((systems _).congr_map e)⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro P Q f
    exact ⟨F.preimage ((systems _).map f), (systems _).map_injective (F.map_preimage _)⟩
  · intro P
    exact ⟨F.objPreimage P.obj.left, ⟨pairedIso (F.objObjPreimageIso P.obj.left)⟩⟩

theorem systems_equivalence : (systems (RX X)).IsEquivalence := by
  have := realize_equivalence X
  have : (realize X ⋙ systems (RX X)).IsEquivalence := realizeSystem_equivalence X
  exact Functor.isEquivalence_of_comp_left (realize X) _

theorem strata_equivalence : (strata (RX X)).IsEquivalence := by
  have := realize_equivalence X
  have := realizeStrata_equivalence X
  exact Functor.isEquivalence_of_comp_left (realize X) _

/-- The Taylor relation determines a stratification up to unique isomorphism
over a fixed system. -/
@[expose] def systemEquiv : (paired (RX X)).FullSubcategory ≌ SystemF (RX X) :=
  @Functor.asEquivalence _ _ _ _ _ (systems_equivalence X)

/-- The Taylor relation determines a connection up to unique isomorphism
over a fixed stratification. -/
@[expose] def strataEquiv : (paired (RX X)).FullSubcategory ≌ StratifiedF (RX X) :=
  @Functor.asEquivalence _ _ _ _ _ (strata_equivalence X)

end Projections
end Native

section Correspondence

variable (X : SmSch)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Equivalence between the
native F stratifications and factorially quasi-nilpotent F systems. -/
@[expose] def stratificationEquivF : StratifiedF (RX X) ≌ SystemF (RX X) :=
  (Native.strataEquiv X).symm.trans (Native.systemEquiv X)

end Correspondence

namespace Native
section Projections

variable (X : SmSch)

/-- Underlying modules of the two presentations are naturally identified. -/
def underlying (R : C ⥤ smoothRings.FullSubcategory) :
    systems R ⋙ SystemF.forgetM ≅ strata R ⋙ StratifiedF.forgetM :=
  NatIso.ofComponents (fun P => by
    have : IsIso P.obj.hom := P.property.1
    let i := asIso P.obj.hom
    exact i) (fun f => f.hom.w)

/-- The underlying comparison at degree zero, natural on horizontal maps. -/
def stratificationUnderlying :
    (stratificationEquivF X).functor ⋙ SystemF.forgetM ≅ StratifiedF.forgetM :=
  Functor.isoWhiskerLeft (strataEquiv X).inverse (underlying (RX X)) ≪≫
    (strataEquiv X).invFunIdAssoc StratifiedF.forgetM

end Projections
end Native

section Square

variable (X : SmSch)

/-- Whole-chart evaluation for F, without a change of rings. -/
@[expose] def nativeChartsF : SiteF X ≌ CrysF (RX X) :=
  @Functor.asEquivalence _ _ _ _ _ (Native.readFScalars_equivalence X)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Evaluate on F charts, take
the two vertex maps and extract the connection through the Taylor relation. -/
@[expose] def nativeEvaluation : SiteF X ≌ SystemF (RX X) :=
  (nativeChartsF X).trans ((crystalsStratifiedF (RX X)).trans (stratificationEquivF X))

/-- The evaluation comparison at all precisions, natural in maps of crystals. -/
def nativeEvaluation_zero :
    (nativeEvaluation X).functor ⋙ SystemF.forgetM ≅ Native.readFScalars X ⋙ zeroF (RX X) :=
  Functor.isoWhiskerLeft (Native.readFScalars X ⋙ stratifyF (RX X))
    (Native.stratificationUnderlying X)

/-- The connection obtained by evaluation expands to the original F
diagonal, with the comparison on the original identity charts. -/
theorem nativeEvaluation_taylor (M : SiteF X) :
    Native.Taylor ((nativeEvaluation X).functor.obj M)
      ((stratifyF (RX X)).obj ((Native.readFScalars X).obj M))
      ((nativeEvaluation_zero X).hom.app M) := by
  let Y := (stratifyF (RX X)).obj ((Native.readFScalars X).obj M)
  let E := Native.strataEquiv X
  let P := E.inverse.obj Y
  exact Native.Taylor.iso (S := P.obj.left) (Y := P.obj.right) P.property.2 (E.counitIso.app Y)

/-- Extend an F system by its native stratification to the full F diagram. -/
@[expose] def nativeExtension : SystemF (RX X) ⥤ CrysF (RX X) :=
  (stratificationEquivF X).inverse ⋙ (crystalsStratifiedF (RX X)).inverse

/-- The native inverse on the F crystalline site. -/
@[expose] def nativeToCrystalF : SystemF (RX X) ⥤ SiteF X :=
  (nativeEvaluation X).inverse

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Comparison before descent to
the site. The isomorphism uses both the uniqueness in the Taylor relation
and the reconstruction from the first diagonal. -/
def nativeChartSquare :
    (connChange X).functor ⋙ Native.realizeSystem X ⋙ nativeExtension X ≅
      ConnPair.toStratified (RX X) ⋙ (stratificationEquiv X).inverse ⋙ Native.chartChangeF (RX X) :=
  let T := (connChange X).functor ⋙ Native.realize X
  let U := ConnPair.toStratified (RX X) ⋙ (stratificationEquiv X).inverse ⋙ Native.chartChangeF (RX X)
  Functor.isoWhiskerLeft T ((Native.systemEquiv X).funInvIdAssoc
      (Native.strata (RX X) ⋙ (crystalsStratifiedF (RX X)).inverse)) ≪≫
    Functor.isoWhiskerLeft U (crystalsStratifiedF (RX X)).unitIso.symm

private def descendSquare {A B D E K : Type*} [Category* A] [Category* B] [Category* D]
    [Category* E] [Category* K] (m : D ⥤ B) (b : B ≌ E) (d : D ≌ K)
    (g : E ⥤ K) [g.IsEquivalence] (a : A ⥤ K) (c : A ⥤ E)
    (h : d.functor ≅ m ⋙ b.functor ⋙ g) (k : a ≅ c ⋙ g) :
    a ⋙ d.inverse ⋙ m ≅ c ⋙ b.inverse :=
  let t := b.functor ⋙ g
  ((Functor.whiskeringRight A B K).obj t).preimageIso
    (Functor.isoWhiskerLeft (a ⋙ d.inverse) h.symm ≪≫
      Functor.isoWhiskerLeft a d.counitIso ≪≫ k ≪≫
      Functor.isoWhiskerLeft c (b.invFunIdAssoc g).symm)

/-- Paper: Complete Theorem I.2.3.5.1, pp. 68–69. The crystal built from
the F operators by native Taylor expansion and then pushed forward to B
agrees naturally with the crystal built from the B stratification. -/
def nativeChangeSquare :
    (connChange X).functor ⋙ Native.realizeSystem X ⋙ nativeToCrystalF X ⋙ changeCrystal X ≅
      toCrystalB X := by
  have := Native.chartChangeF_equivalence X
  exact descendSquare (changeCrystal X) (chartsB X) (nativeChartsF X)
    (Native.chartChangeF (RX X))
    ((connChange X).functor ⋙ Native.realizeSystem X ⋙ nativeExtension X)
    (ConnPair.toStratified (RX X) ⋙ (stratificationEquiv X).inverse)
    (Native.chartSquare X) (nativeChartSquare X)

end Square

namespace Native

section Transport

open Monoidal

variable {A B : Type*} [Category* A] [Category* B]
  [MonoidalCategory A] [SymmetricCategory A] (e : A ≌ B)

@[instance_reducible, expose] def viaMonoidal : MonoidalCategory B :=
  inferInstanceAs (MonoidalCategory (Transported e))

@[instance_reducible, expose] def viaSymmetric :
    letI := viaMonoidal e
    SymmetricCategory B :=
  inferInstanceAs (SymmetricCategory (Transported e))

@[instance_reducible, expose] def viaForward :
    letI := viaMonoidal e
    letI := viaSymmetric e
    e.functor.Braided :=
  inferInstanceAs (equivalenceTransported e).functor.Braided

@[instance_reducible, expose] def viaBackward :
    letI := viaMonoidal e
    letI := viaSymmetric e
    e.inverse.Braided :=
  inferInstanceAs (equivalenceTransported e).inverse.Braided

end Transport

section Products

open ChartReconstruction

private theorem lift_braided {B D : Type*} [Category* B] [Category* D]
    [MonoidalCategory B] [MonoidalCategory D] [BraidedCategory B] [BraidedCategory D]
    (P : ObjectProperty D) [P.IsMonoidal] (F : B ⥤ D) [F.Braided] (h : ∀ X, P (F.obj X)) :
    Nonempty (P.lift F h).Braided := by
  let := Masullo.PartII.Chapter2.liftMonoidal P F h
  exact ⟨{ braided := fun X Y => P.hom_ext (Functor.Braided.braided (F := F) X Y) }⟩

private theorem sub_braided {B D : Type*} [Category* B] [Category* D]
    [MonoidalCategory B] [MonoidalCategory D] [BraidedCategory B] [BraidedCategory D]
    (P : ObjectProperty B) [P.IsMonoidal] (Q : ObjectProperty D) [Q.IsMonoidal]
    (F : B ⥤ D) (b : F.Braided) (h : ∀ X, Q ((P.ι ⋙ F).obj X)) :
    Nonempty (Q.lift (P.ι ⋙ F) h).Braided :=
  lift_braided Q (P.ι ⋙ F) h

/-- Multiplication respects the pointwise tensor, unit and symmetry.
The tensor comparison sends a pure tensor to the same pure tensor. -/
theorem chartChangeF_braided (R : C ⥤ smoothRings.FullSubcategory) :
    Nonempty (chartChangeF R).Braided := by
  obtain ⟨b⟩ := scalarBraided (ringIso R).symm
  exact sub_braided (finiteCartesian (chartRings R)) (finiteCartesian (chartRingsF R))
    (scalarRes (ringIso R).symm) b (fun X => restrict_cart (ringIso R).symm X.property)

/-- The tensor product of F stratifications is induced from the Cartesian
modules in every degree. In particular the two vertex maps tensor as well. -/
scoped instance instMonoidalStratifiedF : MonoidalCategory (StratifiedF R) :=
  viaMonoidal (crystalsStratifiedF R)

scoped instance instSymmetricStratifiedF : SymmetricCategory (StratifiedF R) :=
  viaSymmetric (crystalsStratifiedF R)

variable (X : SmSch)

/-- Tensor the corresponding F stratifications and take their Taylor connection. -/
scoped instance instMonoidalSystemF : MonoidalCategory (SystemF (RX X)) :=
  viaMonoidal (stratificationEquivF X)

scoped instance instSymmetricSystemF : SymmetricCategory (SystemF (RX X)) :=
  viaSymmetric (stratificationEquivF X)

/-- Both sites use the pointwise tensor product on their own identity charts. -/
scoped instance instMonoidalFSite : MonoidalCategory (SiteF X) :=
  viaMonoidal (nativeChartsF X).symm

scoped instance instSymmetricFSite : SymmetricCategory (SiteF X) :=
  viaSymmetric (nativeChartsF X).symm

scoped instance instMonoidalBSite :
    MonoidalCategory (finiteLocallyFreeCrystal (diagram X)).FullSubcategory :=
  viaMonoidal (chartsB X).symm

scoped instance instSymmetricBSite :
    SymmetricCategory (finiteLocallyFreeCrystal (diagram X)).FullSubcategory :=
  viaSymmetric (chartsB X).symm

/-- Forgetting the redundant common-coordinate presentation. -/
@[expose] def operatorEquiv : ConnPairF X ≌ SystemF (RX X) :=
  @Functor.asEquivalence _ _ _ _ _ (realizeSystem_equivalence X)

scoped instance instMonoidalConnPairF : MonoidalCategory (ConnPairF X) :=
  viaMonoidal (operatorEquiv X).symm

scoped instance instSymmetricConnPairF : SymmetricCategory (ConnPairF X) :=
  viaSymmetric (operatorEquiv X).symm

scoped instance instBraidedReadF : (readFScalars X).Braided :=
  viaBackward (nativeChartsF X).symm

scoped instance instBraidedReadB : (readB X).Braided :=
  viaBackward (chartsB X).symm

scoped instance instBraidedStratifyF : (stratifyF R).Braided :=
  viaForward (crystalsStratifiedF R)

scoped instance instBraidedTaylor : (stratificationEquivF X).functor.Braided :=
  viaForward (stratificationEquivF X)

scoped instance instBraidedRealizeSystem : (realizeSystem X).Braided :=
  viaBackward (operatorEquiv X).symm

scoped instance instBraidedNativeEvaluation : (nativeEvaluation X).functor.Braided :=
  inferInstanceAs (readFScalars X ⋙ stratifyF (RX X) ⋙ (stratificationEquivF X).functor).Braided

scoped instance instBraidedNativeToCrystalF : (nativeToCrystalF X).Braided :=
  let _a : (stratificationEquivF X).inverse.Braided := viaBackward (stratificationEquivF X)
  let _b : (crystalsStratifiedF (RX X)).inverse.Braided := viaBackward (crystalsStratifiedF (RX X))
  let _c : (nativeChartsF X).inverse.Braided := viaForward (nativeChartsF X).symm
  inferInstanceAs (((stratificationEquivF X).inverse ⋙ (crystalsStratifiedF (RX X)).inverse) ⋙
    (nativeChartsF X).inverse).Braided

theorem toCrystalB_braided : Nonempty (toCrystalB X).Braided := by
  have h : Nonempty (stratificationEquiv X).functor.Braided :=
    (crystals_stratifications (RX X)).choose_spec.1
  obtain ⟨b⟩ := h
  let := inverseBraided (stratificationEquiv X)
  let c : (chartsB X).inverse.Braided := viaForward (chartsB X).symm
  exact ⟨inferInstanceAs ((ConnPair.toStratified (RX X) ⋙ (stratificationEquiv X).inverse) ⋙
    (chartsB X).inverse).Braided⟩

/-- The comparison of identity charts respects the tensor product on
the two diagrams of Cartesian modules. -/
theorem chartSquare_monoidal :
    ∃ b : (chartChangeF (RX X)).Braided, ∃ c : (changeCrystal X).Braided,
      letI := b
      letI := c
      (chartSquare X).inv.IsMonoidal := by
  obtain ⟨b⟩ := chartChangeF_braided (RX X)
  have := chartChangeF_equivalence X
  have := readB_equivalence X
  exact ⟨b, braidedLeg (changeCrystal X) (readB X ⋙ chartChangeF (RX X))
    (readFScalars X) (chartSquare X).symm⟩

/-- Degree-zero restriction preserves tensor products pointwise. -/
theorem zeroF_braided (R : C ⥤ smoothRings.FullSubcategory) : Nonempty (zeroF R).Braided := by
  obtain ⟨b⟩ := push_braided (chartIncl R) (chartRingsF R)
  exact ⟨inferInstanceAs ((finiteCartesian (chartRingsF R)).ι ⋙
    PresheafOfModules.pushforward₀OfCommRingCat (chartIncl R) (chartRingsF R)).Braided⟩

end Products
end Native

open Native in
/-- The degree-zero identification preserves the tensor and unit at every
precision. Forgetting a system to its underlying F modules is symmetric monoidal. -/
theorem nativeEvaluation_zero_monoidal (X : SmSch) :
    ∃ b : (zeroF (RX X)).Braided, ∃ d : (SystemF.forgetM (R := RX X)).Braided,
      letI := b
      letI := d
      (nativeEvaluation_zero X).hom.IsMonoidal := by
  obtain ⟨b⟩ := Native.zeroF_braided (RX X)
  exact ⟨b, ChartReconstruction.braidedAfter (nativeEvaluation X) SystemF.forgetM
    (Native.readFScalars X ⋙ zeroF (RX X)) (nativeEvaluation_zero X)⟩

open Native in
/-- Paper: Complete Theorem I.2.3.5.1, pp. 68–69. With pointwise tensor
on the charts and its induced products on the sites and F systems, both
changes are symmetric monoidal. The very same comparison of crystals
intertwines their tensor and unit maps. -/
theorem nativeChangeSquare_monoidal (X : SmSch) :
    ∃ b : (Native.chartChangeF (RX X)).Braided, ∃ c : (changeCrystal X).Braided,
      ∃ d : (toCrystalB X).Braided, ∃ a : (connChange X).functor.Braided,
      letI := b
      letI := c
      letI := d
      letI := a
      (Native.chartSquare X).inv.IsMonoidal ∧ (nativeChangeSquare X).hom.IsMonoidal := by
  obtain ⟨b, c, h⟩ := Native.chartSquare_monoidal X
  obtain ⟨d⟩ := Native.toCrystalB_braided X
  have := Native.realizeSystem_equivalence X
  have := change_finite_locally_free_crystals X
  have : (nativeToCrystalF X).IsEquivalence := (nativeEvaluation X).isEquivalence_inverse
  obtain ⟨a, ha⟩ := ChartReconstruction.braidedLeg (connChange X).functor
    (Native.realizeSystem X ⋙ nativeToCrystalF X ⋙ changeCrystal X)
    (toCrystalB X) (nativeChangeSquare X)
  exact ⟨b, c, d, a, h, ha⟩

end Masullo.Complete.Globalisation
