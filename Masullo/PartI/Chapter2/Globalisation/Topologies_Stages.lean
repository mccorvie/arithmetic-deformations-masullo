module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Transfer
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.QCAffineSections
import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Imports

/-! # Étale base change on individual normal charts

Complete Theorem I.2.3.3.1, pp. 65–66. A comparison at finite presentations
simultaneously gives independence of the chosen generating set and a
quasi-coherent description after passage to the common complex.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.AffineDescent
open CategoryTheory Limits HomologicalComplex Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Hab Descent PowerDescent.NormalCone Masullo.Complete.Globalisation.Normal

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Ab" => (AddCommGrpCat : Type 1)
private theorem smooth_target (A : SmoothZ) (B : (etaleAlgebras A.obj).FullSubcategory) :
    Algebra.Smooth ℤ B.obj.right := by
  have h := (RingHom.smooth_algebraMap.mpr
    (show Algebra.Smooth ℤ A.obj from A.property)).comp
    ((RingHom.etale_iff_formallyUnramified_and_smooth B.obj.hom.hom).mp B.property).2
  rw [show B.obj.hom.hom.comp (algebraMap ℤ A.obj) = algebraMap ℤ B.obj.right from
    Subsingleton.elim _ _] at h
  exact RingHom.smooth_algebraMap.mp h

/-- Forget the map from the fixed smooth algebra. -/
@[expose] public def targets (A : SmoothZ) : (etaleAlgebras A.obj).FullSubcategory ⥤ SmoothZ where
  obj B := ⟨B.obj.right, by exact smooth_target A B⟩
  map g := ObjectProperty.homMk g.hom.right

/-- After fixing A, the functor on étale A-algebras is given by tensoring with a module.
This only concerns additive groups and restriction maps. -/
@[expose] public def TensorValues (F : SmoothZ ⥤ Ab) (A : SmoothZ) : Prop :=
  ∃ M : ModuleCat.{0} A.obj, Nonempty
    (targets A ⋙ F ≅ (etaleAlgebras A.obj).ι ⋙ qcTensorFunctor M)

variable (p n : ℕ) [Fact p.Prime] [NeZero n]
local notation "U" => (completeBase p n)
local notation "L" => (U ⧸ Ideal.span {algebraMap (Polynomial ℤ) U (cycl n)})
local notation "ModL" => (ModuleCat L : Type 1)
local notation "E" => ComplexShape.embeddingUpNat
local notation "J[" i "]" => (homologyFunctor ModL (ComplexShape.up ℤ) i ⋙ forget₂ ModL Ab)

/-- A finite ordinary normal chart, placed in nonnegative integral degrees. -/
@[expose] public def finiteChart (A : SmoothZ) (V : generatingSets A.obj) :=
  (model p n none A V).extend E

/-- The chart map induced by taking the image of each label. -/
@[expose] public def finiteMap {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    finiteChart p n A V ⟶ finiteChart p n B W :=
  extendMap (changeLabels p n f V W none hw) E

/-- The tensor calculation concerns one cohomology group at a time and
only the maps given by changing labels at finite presentations. -/
private structure FiniteValues (A : SmoothZ) (i : ℤ) where
  coeff : ModuleCat.{0} A.obj
  val : ∀ (B : (etaleAlgebras A.obj).FullSubcategory) (V : generatingSets B.obj.right),
    J[i].obj (finiteChart p n ((targets A).obj B) V) ≅ (qcTensorFunctor coeff).obj B.obj
  natural : ∀ {B C : (etaleAlgebras A.obj).FullSubcategory} (f : B ⟶ C)
      (V : generatingSets B.obj.right) (W : generatingSets C.obj.right)
      (hw : ∀ x ∈ V.val, f.hom.right.hom x ∈ W.val),
    J[i].map (finiteMap p n ((targets A).map f) V W hw) ≫ (val C W).hom =
      (val B V).hom ≫ (qcTensorFunctor coeff).map f.hom

section Compute

variable {p n} {F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} (completeBase p n ⧸
  Ideal.span {algebraMap (Polynomial ℤ) (completeBase p n) (cycl n)})) ℤ}
  (d : Normal.Diagram p n F)

/-- The comparison from an individual ordinary normal chart. -/
public def stageMap (A : SmoothZ) (V : generatingSets A.obj) :
    finiteChart p n A V ⟶ F.obj A :=
  extendMap ((d.inc A).app V) E ≫ (F.obj A).ιStupidTrunc E

/-- The stage comparison is compatible with every change of generators. -/
public theorem stageMap_natural {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap d A V ≫ F.map f = finiteMap p n f V W hw ≫ stageMap d B W := by
  erw [stageMap, stageMap, Category.assoc, ← ιStupidTrunc_naturality,
    stupidTruncMap, ← Category.assoc, ← extendMap_comp, d.natural f V W hw,
    extendMap_comp, Category.assoc]

end Compute

section NormalCalculation

open AlgebraicTopology
open Masullo.ADII.Hab.PowerDescent.NormalCone.IntegralNerve
open scoped TensorProduct Simplicial ZeroObject
attribute [local instance high] Ring.toIntAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Category
variable {C : Type*} [Category C]

private theorem viaComparisonIso {X Y U₀ V X' Y' : C}
    (f : X ⟶ Y) (a : X ⟶ U₀) (b : Y ⟶ V) (g : U₀ ⟶ V)
    (e : X' ≅ U₀) (d : Y' ≅ V) (h : X' ⟶ Y')
    (h₁ : f ≫ b = a ≫ g) (h₂ : e.hom ≫ g = h ≫ d.hom) :
    f ≫ (b ≫ d.inv) = (a ≫ e.inv) ≫ h := by
  rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
  apply congrArg (a ≫ ·)
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, h₂, Category.assoc, d.hom_inv_id, Category.comp_id,
    ← Category.assoc, e.hom_inv_id, Category.id_comp]

private theorem appendComparisonIso {X Y U₀ V Z W : C}
    (f : X ⟶ Y) (g : U₀ ⟶ V) (h : Z ⟶ W)
    (a : X ≅ U₀) (b : Y ≅ V) (c : U₀ ≅ Z) (d : V ≅ W)
    (h₁ : f ≫ b.hom = a.hom ≫ g) (h₂ : g ≫ d.hom = c.hom ≫ h) :
    f ≫ (b ≪≫ d).hom = (a ≪≫ c).hom ≫ h := by
  simp only [Iso.trans_hom]
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

end Category
section Intrinsic
variable (q m : ℕ) [Fact q.Prime] [NeZero m]
local notation "Lres" => (Residue q m)
local notation "L₀" => (completeBase q m ⧸ Ideal.span {algebraMap (Polynomial ℤ) (completeBase q m) (cycl m)})
local notation "K[" A "]" => (Lres ⊗[ℤ] (ObjectProperty.FullSubcategory.obj (C := CommRingCat) (P := smoothRings) A))
local notation "Ω[" A "]" => Ω[K[A]⁄Lres]
local notation "O[" A "," j "]" => SymmetricAlgebra K[A] (Fin j →₀ Ω[A])
local notation "AltK[" A "]" => alternatingCofaceMapComplex (ModuleCat K[A] : Type 1)
local notation "ModL₀" => (ModuleCat L₀ : Type 1)
local notation "ForgetL" => forget₂ ModL₀ Ab
local notation "N" => ComplexShape.up ℕ
local notation "F" => (Functor.mapHomologicalComplex ForgetL N)

variable (A : SmoothZ)

private local instance barModule (j : ℕ) : Module A.obj O[A,j] := Module.compHom _ (algebraMap A.obj K[A])

private def barOver : CochainComplex (ModuleCat.{0} A.obj) ℕ :=
  ((ModuleCat.restrictScalars (algebraMap A.obj K[A])).mapHomologicalComplex N).obj
    ((AltK[A]).obj (IntrinsicBar.modules (R := K[A]) Ω[A]))

local notation "T" => (targets A)
local notation "Et" => ObjectProperty.FullSubcategory (etaleAlgebras (ObjectProperty.FullSubcategory.obj (C := CommRingCat) (P := smoothRings) A))
local notation "Tensor" => (tensorComplex (barOver q m A))

private def barTarget (B : Et) : CochainComplex Ab ℕ :=
  (F).obj (barComplex q m ((T).obj B))

private theorem tensorTerm_exists (B : Et) (j : ℕ) :
    ∃ e : ((Tensor).obj B.obj).X j ≅ (barTarget q m A B).X j,
      ∀ (b : B.obj) (x : O[A,j]), e.hom (b ⊗ₜ[A.obj] x) =
        b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)) j x := by
  obtain ⟨e,he⟩ := IntrinsicBar.relative_baseChange (k := Lres) (A := A.obj) (B := B.obj) B.property j
  refine ⟨(e.toAddEquiv.toAddCommGrpIso :
    AddCommGrpCat.of (B.obj ⊗[A.obj] O[A,j]) ≅ AddCommGrpCat.of O[(T).obj B,j]), ?_⟩
  intro b x
  exact he b x

private def tensorTerm (B : Et) (j : ℕ) :
    ((Tensor).obj B.obj).X j ≅ (barTarget q m A B).X j :=
  (tensorTerm_exists q m A B j).choose

private theorem tensorTerm_tmul (B : Et) (j : ℕ) (b : B.obj) (x : O[A,j]) :
    (tensorTerm q m A B j).hom (b ⊗ₜ[A.obj] x) =
      b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)) j x :=
  (tensorTerm_exists q m A B j).choose_spec b x

private theorem barOver_d (A : SmoothZ) (j : ℕ) (x : O[A,j]) :
    (barOver q m A).d j (j+1) x = (barComplex q m A).d j (j+1) x := by rfl

private theorem barMap_d {A B : SmoothZ} (f : A.obj →+* B.obj) (j : ℕ) (x : O[A,j]) :
    (barComplex q m B).d j (j+1)
      (IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres f)) j x) =
    IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres f)) (j+1)
      ((barComplex q m A).d j (j+1) x) := by
  erw [bar_d, bar_d, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_zsmul, IntrinsicBar.map_subst]

private theorem barOver_smul (B : SmoothZ) (j : ℕ) (b : B.obj) (x : O[B,j]) :
    (barOver q m B).d j (j+1) (b • x) =
      b • (barOver q m B).d j (j+1) x :=
  (barOver q m B).d j (j+1) |>.hom.map_smul b x

private theorem tensorTerm_d_pure (B : Et) (j : ℕ) (b : B.obj) (x : O[A,j]) :
    (barTarget q m A B).d j (j+1) ((tensorTerm q m A B j).hom (b ⊗ₜ[A.obj] x)) =
      (tensorTerm q m A B (j+1)).hom (((Tensor).obj B.obj).d j (j+1) (b ⊗ₜ[A.obj] x)) := by
  let b' : ((T).obj B).obj := b
  let v := IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)
  have hA := tensorTerm_tmul q m A B j b x
  have hB := tensorTerm_tmul q m A B (j+1) b ((barOver q m A).d j (j+1) x)
  have hd := tensorComplex_d_tmul (barOver q m A) B.obj j (j+1) b x
  let y : O[(T).obj B,j] := IntrinsicBar.map v j x
  let z : O[(T).obj B,j+1] := IntrinsicBar.map v (j+1) ((barOver q m A).d j (j+1) x)
  have hsm := barOver_smul q m ((T).obj B) j b' y
  have hm : (barOver q m ((T).obj B)).d j (j+1) y = z :=
    barMap_d q m (A := A) (B := (T).obj B) B.obj.hom.hom j x
  have h₁ := congrArg (fun z => (barTarget q m A B).d j (j+1) z) hA
  have h₃ := congrArg (fun w : (barOver q m ((T).obj B)).X (j+1) => b' • w) hm
  have h₅ := congrArg (fun z => (tensorTerm q m A B (j+1)).hom z) hd.symm
  exact h₁.trans (hsm.trans (h₃.trans (hB.symm.trans h₅)))

private theorem tensorTerm_d (B : Et) (j : ℕ) :
    (tensorTerm q m A B j).hom ≫ (barTarget q m A B).d j (j+1) =
      ((Tensor).obj B.obj).d j (j+1) ≫ (tensorTerm q m A B (j+1)).hom :=
  tensor_hom_ext (R := A.obj) (S := B.obj) (M := O[A,j]) _ _
    (tensorTerm_d_pure q m A B j)

private def tensorIso (B : Et) : (Tensor).obj B.obj ≅ barTarget q m A B :=
  HomologicalComplex.Hom.isoOfComponents (tensorTerm q m A B) (by
    rintro j _ (rfl : j+1 = _)
    exact tensorTerm_d q m A B j)

private theorem barMap_smul {B C : SmoothZ} (g : B.obj →+* C.obj) (j : ℕ) (b : B.obj)
    (x : O[B,j]) :
    IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres g)) j (b • x) =
      g b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres g)) j x := by
  let v := IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres g)
  change IntrinsicBar.map v j ((algebraMap B.obj K[B] b) • x) =
    (algebraMap C.obj K[C] (g b)) • IntrinsicBar.map v j x
  rw [IntrinsicBar.map, SymmetricAlgebra.mapₛₗ_smul]
  congr 1

private theorem barMap_composite {B C : Et} (g : B ⟶ C) (j : ℕ) (b : B.obj) (x : O[A,j]) :
    IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres g.hom.right.hom)) j
        (b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)) j x) =
      g.hom.right.hom b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres C.obj.hom.hom)) j x := by
  have hs := barMap_smul q m (B := (T).obj B) (C := (T).obj C) g.hom.right.hom j b
    (IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)) j x)
  have h := IntrinsicBar.map_omega_comp (IntrinsicBar.ringMap Lres B.obj.hom.hom)
    (IntrinsicBar.ringMap Lres g.hom.right.hom) j x
  have hg : g.hom.right.hom.comp B.obj.hom.hom = C.obj.hom.hom :=
    congrArg CommRingCat.Hom.hom (Under.w g.hom)
  rw [IntrinsicBar.ringMap_comp, hg] at h
  have hs' : IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres g.hom.right.hom)) j
        (b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)) j x) =
      g.hom.right.hom b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres g.hom.right.hom)) j
        (IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)) j x) := hs
  exact hs'.trans (congrArg (fun z : SymmetricAlgebra (Lres ⊗[ℤ] C.obj)
    (Fin j →₀ Ω[(Lres ⊗[ℤ] C.obj)⁄Lres]) => g.hom.right.hom b • z) h)

private theorem tensorTerm_natural_pure {B C : Et} (g : B ⟶ C) (j : ℕ) (b : B.obj) (x : O[A,j]) :
    ((F).map (barMap q m ((T).map g))).f j ((tensorTerm q m A B j).hom (b ⊗ₜ[A.obj] x)) =
      (tensorTerm q m A C j).hom (((Tensor).map g.hom).f j (b ⊗ₜ[A.obj] x)) := by
  have hB := tensorTerm_tmul q m A B j b x
  have hC := tensorTerm_tmul q m A C j (g.hom.right.hom b) x
  have hm := tensorComplex_map_tmul (barOver q m A) g.hom j b x
  have hf := barMap_apply q m ((T).map g) j
    (b • IntrinsicBar.map (IntrinsicBar.omegaMap (IntrinsicBar.ringMap Lres B.obj.hom.hom)) j x)
  exact (congrArg (fun z => ((F).map (barMap q m ((T).map g))).f j z) hB).trans
    (hf.trans ((barMap_composite q m A g j b x).trans
      (hC.symm.trans (congrArg (fun z => (tensorTerm q m A C j).hom z) hm.symm))))

private theorem tensorTerm_natural {B C : Et} (g : B ⟶ C) (j : ℕ) :
    (tensorTerm q m A B j).hom ≫ ((F).map (barMap q m ((T).map g))).f j =
      ((Tensor).map g.hom).f j ≫ (tensorTerm q m A C j).hom :=
  tensor_hom_ext (R := A.obj) (S := B.obj) (M := O[A,j]) _ _
    (tensorTerm_natural_pure q m A g j)

private theorem tensorIso_natural {B C : Et} (g : B ⟶ C) :
    (tensorIso q m A B).hom ≫ (F).map (barMap q m ((T).map g)) =
      (Tensor).map g.hom ≫ (tensorIso q m A C).hom := by
  apply HomologicalComplex.Hom.ext
  funext j
  exact tensorTerm_natural q m A g j

local notation "H[" j "]" =>
  homologyFunctor ModL₀ (ComplexShape.up ℕ) j ⋙ ForgetL
local notation "HA[" j "]" => homologyFunctor Ab (ComplexShape.up ℕ) j

private def toTensor (B : Et) (V : generatingSets B.obj.right) :
    (F).obj (model q m none ((T).obj B) V) ⟶ (Tensor).obj B.obj :=
  (F).map (barChartMap q m ((T).obj B) V) ≫ (tensorIso q m A B).inv

private theorem toTensor_quasiIso (B : Et) (V : generatingSets B.obj.right) :
    QuasiIso (toTensor q m A B V) := by
  have : QuasiIso (barChartMap q m ((T).obj B) V) := barChartMap_quasiIso q m _ _
  have : QuasiIso ((F).map (barChartMap q m ((T).obj B) V)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  have hi : QuasiIso (tensorIso q m A B).inv := quasiIso_of_isIso _
  unfold toTensor
  exact quasiIso_comp _ _ (hφ' := hi)

private theorem toTensor_natural {B C : Et} (g : B ⟶ C)
    (V : generatingSets B.obj.right) (W : generatingSets C.obj.right)
    (hw : ∀ x ∈ V.val, g.hom.right.hom x ∈ W.val) :
    (F).map (changeLabels q m ((T).map g) V W none hw) ≫ toTensor q m A C W =
      toTensor q m A B V ≫ (Tensor).map g.hom := by
  unfold toTensor
  apply viaComparisonIso
  · exact ((F).map_comp _ _).symm.trans
      ((congrArg (F).map (barChartMap_natural q m ((T).map g) V W hw)).trans ((F).map_comp _ _))
  · exact tensorIso_natural q m A g

section Forget
variable {R : Type} [CommRing R]

private def forgetHomologyIso (j : ℕ) (X : CochainComplex (ModuleCat.{0} R) ℕ) :
    (homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) j).obj
      (((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).mapHomologicalComplex (.up ℕ)).obj X) ≅
    ((homologyFunctor (ModuleCat.{0} R) (.up ℕ) j) ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).obj X :=
  (X.sc j).mapHomologyIso (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})

private theorem forgetHomologyIso_natural (j : ℕ) {X Y : CochainComplex (ModuleCat.{0} R) ℕ}
    (g : X ⟶ Y) :
    ((homologyFunctor (ModuleCat.{0} R) (.up ℕ) j) ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map g ≫
      (forgetHomologyIso j Y).inv =
      (forgetHomologyIso j X).inv ≫ (homologyFunctor AddCommGrpCat.{0} (.up ℕ) j).map
        (((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).mapHomologicalComplex (.up ℕ)).map g) :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ j).map g)
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
end Forget

private def valueNat (j : ℕ) (B : Et) (V : generatingSets B.obj.right) :
    (H[j]).obj (model q m none ((T).obj B) V) ≅ (qcTensorFunctor ((barOver q m A).homology j)).obj B.obj :=
  have : QuasiIso (toTensor q m A B V) := toTensor_quasiIso q m A B V
  have : IsIso ((HA[j]).map (toTensor q m A B V)) := (quasiIsoAt_iff_isIso_homologyMap _ j).mp inferInstance
  (forgetHomologyIso j _).symm ≪≫ asIso ((HA[j]).map (toTensor q m A B V)) ≪≫
    (homologyTensorIso (barOver q m A) j).app B

private theorem valueNat_natural (j : ℕ) {B C : Et} (g : B ⟶ C)
    (V : generatingSets B.obj.right) (W : generatingSets C.obj.right)
    (hw : ∀ x ∈ V.val, g.hom.right.hom x ∈ W.val) :
    (H[j]).map (changeLabels q m ((T).map g) V W none hw) ≫ (valueNat q m A j C W).hom =
      (valueNat q m A j B V).hom ≫ (qcTensorFunctor ((barOver q m A).homology j)).map g.hom := by
  let c := changeLabels q m ((T).map g) V W none hw
  have h := (homologyTensorIso (barOver q m A) j).hom.naturality g
  have h₁ := forgetHomologyIso_natural j c
  have h₂ : (HA[j]).map ((F).map c) ≫ (HA[j]).map (toTensor q m A C W) =
      (HA[j]).map (toTensor q m A B V) ≫ (HA[j]).map ((Tensor).map g.hom) :=
    ((HA[j]).map_comp _ _).symm.trans
      ((congrArg (HA[j]).map (toTensor_natural q m A g V W hw)).trans ((HA[j]).map_comp _ _))
  have : IsIso ((HA[j]).map (toTensor q m A B V)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ j).mp ((quasiIso_iff _).mp (toTensor_quasiIso q m A B V) j)
  have : IsIso ((HA[j]).map (toTensor q m A C W)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ j).mp ((quasiIso_iff _).mp (toTensor_quasiIso q m A C W) j)
  exact appendComparisonIso _ _ _ ((forgetHomologyIso j _).symm) ((forgetHomologyIso j _).symm)
    (asIso _ ≪≫ (homologyTensorIso (barOver q m A) j).app B)
    (asIso _ ≪≫ (homologyTensorIso (barOver q m A) j).app C) h₁
    (appendComparisonIso _ _ _ (asIso _) (asIso _) _ _ h₂ h)

end Intrinsic
end NormalCalculation

section NormalBaseChange

open scoped ZeroObject
local notation "ForgetL" => forget₂ ModL Ab

/-- Paper: Complete Theorem I.2.3.3.1, p. 65, calculation (I.2.3.3.3)
away from π. For étale B over A the cohomology of the ordinary normal
chart for any finite set of generators of B is B ⊗[A] M. The
identifications must commute with relabelling the generators. -/
private theorem normal_etale_base_change (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (A : SmoothZ) (i : ℤ) : Nonempty (FiniteValues p n A i) := by
  by_cases hi : i < 0
  · have hs (B : (etaleAlgebras A.obj).FullSubcategory) (V : generatingSets B.obj.right) :
        IsZero (J[i].obj (finiteChart p n ((targets A).obj B) V)) :=
      (ForgetL).map_isZero ((exactAt_iff_isZero_homology _ _).mp
        ((model p n none ((targets A).obj B) V).extend_exactAt E i (by
          intro j hj
          change (j : ℤ) = i at hj
          omega)))
    have ht (B : (etaleAlgebras A.obj).FullSubcategory) : IsZero ((qcTensorFunctor (0 : ModuleCat.{0} A.obj)).obj B.obj) :=
      (tensorAt B.obj).map_isZero (isZero_zero _)
    refine ⟨⟨0, fun B V => (hs B V).iso (ht B), ?_⟩⟩
    intro B C g V W hw
    exact (hs B V).eq_of_src _ _
  · let j := i.toNat
    have hj : (E).f j = i := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨(barOver p n A).homology j, fun B V =>
      (ForgetL).mapIso ((model p n none ((targets A).obj B) V).extendHomologyIso E hj) ≪≫
        valueNat p n A j B V, ?_⟩⟩
    intro B C g V W hw
    let u := changeLabels p n ((targets A).map g) V W none hw
    have h := extendHomologyIso_hom_naturality u E hj
    apply appendComparisonIso
    · exact ((ForgetL).map_comp _ _).symm.trans
        ((congrArg (ForgetL).map h).trans ((ForgetL).map_comp _ _))
    · exact valueNat_natural p n A j g V W hw

end NormalBaseChange

private theorem via_iso {X Y Z : Ab} (f : X ⟶ Y) (g : Y ≅ Z) (h : X ≅ Z)
    (hf : f ≫ g.hom = h.hom) : IsIso f := by
  have : IsIso (f ≫ g.hom) := by rw [hf]; infer_instance
  exact IsIso.of_isIso_comp_right f g.hom

private theorem iso_transition (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (A : SmoothZ) {V W : generatingSets A.obj} (v : V ⟶ W) :
    QuasiIso ((system p n none A).map v) := by
  let B : (etaleAlgebras A.obj).FullSubcategory :=
    ⟨Under.mk (𝟙 A.obj), RingHom.Etale.of_bijective Function.bijective_id⟩
  apply (quasiIso_extendMap_iff _ E).mp
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  obtain ⟨t⟩ := normal_etale_base_change p n hn hpn A i
  let u := extendMap ((system p n none A).map v) E
  have h : J[i].map u ≫ (t.val B W).hom = (t.val B V).hom := by
    have h' := t.natural (𝟙 B) V W (fun _ hx => leOfHom v hx)
    exact h'.trans (by rw [ObjectProperty.FullSubcategory.id_hom, (qcTensorFunctor _).map_id,
      Category.comp_id])
  have h₁ : IsIso ((forget₂ ModL Ab).map ((homologyFunctor ModL (ComplexShape.up ℤ) i).map u)) :=
    via_iso (J[i].map u) (t.val B W) (t.val B V) h
  exact isIso_of_reflects_iso ((homologyFunctor ModL (ComplexShape.up ℤ) i).map u) (forget₂ ModL Ab)

section ComputeProof

variable {p n} {F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} (completeBase p n ⧸
  Ideal.span {algebraMap (Polynomial ℤ) (completeBase p n) (cycl n)})) ℤ}
  (d : Normal.Diagram p n F)

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The identity étale map in the
base-change calculation gives invariance under change of presentation. -/
public theorem stageMap_quasiIso (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (A : SmoothZ) (V : generatingSets A.obj) : QuasiIso (stageMap d A V) := by
  have := generatingSets_filtered A
  have ht : QuasiIso ((d.inc A).app V) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let H := homologyFunctor ModL (ComplexShape.up ℕ) i
    have hc : (system p n none A ⋙ H).IsEventuallyConstantFrom V := fun _ u =>
      (quasiIsoAt_iff_isIso_homologyMap _ i).mp
        ((quasiIso_iff _).mp (iso_transition p n hn hpn A u) i)
    exact hc.isIso_ι_of_isColimit (d.computes A i).some
  have : QuasiIso (extendMap ((d.inc A).app V) E) := (quasiIso_extendMap_iff _ _).mpr ht
  have : (F.obj A).IsStrictlySupported E := by
    constructor
    intro i hi
    apply d.negative
    by_contra! h
    exact hi i.toNat (Int.toNat_of_nonneg h)
  exact quasiIso_comp (extendMap ((d.inc A).app V) E) ((F.obj A).ιStupidTrunc E)

variable {A : SmoothZ} {i : ℤ} (t : FiniteValues p n A i)

local notation "T" => (targets A)
local notation "P" => (T ⋙ F ⋙ J[i])

private theorem stage_iso (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (B : SmoothZ) (V : generatingSets B.obj) (i : ℤ) :
    IsIso (J[i].map (stageMap d B V)) :=
  have : IsIso ((homologyFunctor ModL (ComplexShape.up ℤ) i).map (stageMap d B V)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).mp
      ((quasiIso_iff _).mp (stageMap_quasiIso d hn hpn B V) i)
  (forget₂ ModL Ab).map_isIso _

private def value (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (B : (etaleAlgebras A.obj).FullSubcategory) (V : generatingSets B.obj.right) :
    (P).obj B ≅ (qcTensorFunctor t.coeff).obj B.obj :=
  have := stage_iso d hn hpn ((T).obj B) V i
  (asIso (J[i].map (stageMap d ((T).obj B) V))).symm ≪≫ t.val B V

private theorem through_square {X Y X' Y' M N : Ab} (l : X ⟶ X') (r : Y ⟶ Y')
    [IsIso l] [IsIso r] (a : X ≅ M) (b : Y ≅ N)
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : M ⟶ N) (hf : f ≫ b.hom = a.hom ≫ h)
    (hg : l ≫ g = f ≫ r) :
    g ≫ ((asIso r).symm ≪≫ b).hom = ((asIso l).symm ≪≫ a).hom ≫ h := by
  apply (cancel_epi l).mp
  dsimp only [Iso.trans_hom, Iso.symm_hom, asIso_inv]
  rw [← Category.assoc, hg, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc,
    IsIso.hom_inv_id_assoc, hf]

private theorem value_natural (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    {B C : (etaleAlgebras A.obj).FullSubcategory} (f : B ⟶ C)
    (V : generatingSets B.obj.right) (W : generatingSets C.obj.right)
    (hw : ∀ x ∈ V.val, f.hom.right.hom x ∈ W.val) :
    (P).map f ≫ (value d t hn hpn C W).hom = (value d t hn hpn B V).hom ≫ (qcTensorFunctor t.coeff).map f.hom := by
  have := stage_iso d hn hpn ((T).obj B) V i
  have := stage_iso d hn hpn ((T).obj C) W i
  exact through_square (J[i].map (stageMap d ((T).obj B) V))
    (J[i].map (stageMap d ((T).obj C) W)) (t.val B V) (t.val C W)
    (J[i].map (finiteMap p n ((T).map f) V W hw)) (J[i].map (F.map ((T).map f)))
    ((qcTensorFunctor t.coeff).map f.hom) (t.natural f V W hw)
    ((J[i].map_comp _ _).symm.trans ((congrArg J[i].map
      (stageMap_natural d ((T).map f) V W hw)).trans (J[i].map_comp _ _)))

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The natural tensor description
passes to the common nerve. For an arbitrary étale arrow, enlarge the target
presentation to contain both the source images and the existing labels. -/
public theorem primePower_tensor_away (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (d : Normal.Diagram p n F) (i : ℤ) (A : SmoothZ) : TensorValues (F ⋙ J[i]) A := by
  obtain ⟨t⟩ := normal_etale_base_change p n hn hpn A i
  let V (B : (etaleAlgebras A.obj).FullSubcategory) : generatingSets B.obj.right :=
    have : IsFiltered (generatingSets B.obj.right) := generatingSets_filtered ((targets A).obj B)
    Classical.choice IsFiltered.nonempty
  refine ⟨t.coeff, ⟨NatIso.ofComponents (fun B => value d t hn hpn B (V B)) ?_⟩⟩
  intro B C f
  obtain ⟨W, hw⟩ := exists_targetStage ((targets A).map f) (V B)
  have := generatingSets_filtered ((targets A).obj C)
  let Z := IsFiltered.max W (V C)
  have e := value_natural d t hn hpn (𝟙 C) (V C) Z
    (fun _ hx => leOfHom (IsFiltered.rightToMax W (V C)) hx)
  erw [CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at e
  erw [← e]
  exact value_natural d t hn hpn f (V B) Z
    (fun x hx => leOfHom (IsFiltered.leftToMax W (V C)) (hw x hx))

end ComputeProof
end Masullo.Complete.Globalisation.AffineDescent
