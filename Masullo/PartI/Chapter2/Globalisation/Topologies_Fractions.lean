module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Roots
import Masullo.PartI.Chapter2.Globalisation.Topologies_Fractions_Imports

/-! # Computing with the fractional algebras at a prime-power root

For the normal bundle calculation, all completions can be removed before
passing to the diagram over finite generating sets (Complete I.2.3.3.1, p. 65).
We describe the stages and their maps on the generators of the tensors. -/

noncomputable section
namespace Masullo.Complete.Globalisation.Fractions

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine
open PowerDescent.NormalCone
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S

section BaseChange

open TensorProduct.AlgebraTensorModule

-- The quotient and balancing arguments of I.3.1.5.1 apply to any ring killing the divisor.
private theorem baseChange_of_quotient {R K A B : Type}
    [CommRing R] [CommRing K] [CommRing A] [CommRing B] [Algebra R K] [Algebra R A] [Algebra R B]
    (c : R) (hc : algebraMap R K c = 0) (f : A →ₐ[R] B)
    (hf : Function.Bijective (Ideal.quotientMap (Ideal.span {f (algebraMap R A c)}) f.toRingHom
      (show Ideal.span {algebraMap R A c} ≤ _ from
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))))) :
    Function.Bijective (f.toLinearMap.baseChange K) := by
  let h := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _)) :
    Ideal.span {algebraMap R A c} ≤ (Ideal.span {f (algebraMap R A c)}).comap f)
  have hg := PowerDescent.tensor_bijective K R c hc f h hf
  have hmap : (Algebra.TensorProduct.map (AlgHom.id R R) f).toLinearMap =
      f.toLinearMap.baseChange R := TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
  rw [hmap, LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp] at hg
  exact (Function.Bijective.of_comp_iff _ (cancelBaseChange R R K K A).bijective).mp
    ((Function.Bijective.of_comp_iff' (cancelBaseChange R R K K B).symm.bijective _).mp hg)

private theorem balance {R H K M : Type} [CommRing R] [CommRing H] [CommRing K]
    [Algebra R H] [Algebra R K] [Algebra H K] [IsScalarTower R H K]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    (c : R) (hc : algebraMap R K c = 0)
    (h : ∀ b : H, ∃ a u, b = algebraMap R H a + algebraMap R H c * u) :
    TensorProduct.CompatibleSMul R H K M := by
  have hz (x : K) : c • x = 0 := by rw [Algebra.smul_def, hc, zero_mul]
  constructor
  intro b x y
  obtain ⟨a, u, rfl⟩ := h b
  simp only [add_smul, mul_smul, algebraMap_smul, hz, add_zero, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul, TensorProduct.zero_tmul]

end BaseChange

variable (p n : ℕ) [Fact p.Prime] [NeZero n]
local notation "U" => (completeBase p n)
local notation "L" => (U ⧸ Ideal.span {algebraMap S U (cycl n)})
local notation "ι" => algebraMap S Habiro
local notation "E" => ModuleCat.extendScalars (normalPoint p n)

section Stage
variable {e k : ℕ} {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
  (D : ToricPresentation e R)

local notation "B" => D.toAmbient.Bf D.J

private theorem lift_scalar (hn : 1 < n) (b : Habiro) :
    ∃ (a : S) (u : Habiro), b = ι a + ι (cycl n) * u := by
  have hs := (quotient_bijective (Or.inr ⟨n, hn, rfl⟩) (s := 1) le_rfl).2
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton] at hy
  obtain ⟨u, hu⟩ := hy
  exact ⟨a, u, sub_eq_iff_eq_add'.mp hu⟩

/-- The degree of the fractional nerve, without either completion. -/
@[expose] public def term : ModuleCat.{0} L :=
  letI : Algebra S (B) := ((algebraMap P[e] (B)).comp (algebraMap S P[e])).toAlgebra
  ModuleCat.of L (L ⊗[S] (B))

/-- A pure tensor in the uncompleted algebra. -/
@[expose] public def pureTensor (z : L) (x : B) : term p n D :=
  letI : Algebra S (B) := ((algebraMap P[e] (B)).comp (algebraMap S P[e])).toAlgebra
  z ⊗ₜ[S] x

private theorem stageEquiv (hn : 1 < n) :
    ∃ a : term p n D ≅ (E).obj (ModuleCat.of Habiro D.habiroEnvelope),
      ∀ z x, a.hom (pureTensor p n D z x) = z ⊗ₜ[Habiro,normalPoint p n] D.toHabiroEnvelope x := by
  let := (normalPoint p n).toAlgebra
  have : IsScalarTower S Habiro L := IsScalarTower.of_algebraMap_eq
    (fun r => (normalPoint_polynomial p n r).symm)
  let _ : Algebra S (B) := ((algebraMap P[e] (B)).comp (algebraMap S P[e])).toAlgebra
  let _ := (D.toHabiroEnvelope.comp (algebraMap S (B))).toAlgebra
  have : IsScalarTower S Habiro D.habiroEnvelope :=
    IsScalarTower.of_algebraMap_eq D.toHabiroEnvelope_algebraMap
  let a : (B) →ₐ[S] D.habiroEnvelope := { D.toHabiroEnvelope with commutes' := fun _ => rfl }
  have hz : algebraMap S L (cycl n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have ha : Function.Bijective (a.toLinearMap.baseChange L) := by
    apply baseChange_of_quotient (cycl n) hz a
    have hq := habiroEnvelope_quotient_bijective D hn (isCyclOrQInt_cycl n) 1
    rw [pow_one] at hq
    exact hq
  have : TensorProduct.CompatibleSMul S Habiro L D.habiroEnvelope :=
    balance (cycl n) hz (lift_scalar n hn)
  let b := TensorProduct.equivOfCompatibleSMul Habiro S L L D.habiroEnvelope
  exact ⟨((LinearEquiv.ofBijective _ ha).trans b).toModuleIso, fun _ _ => rfl⟩

end Stage

open HomologicalComplex
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModL" => (ModuleCat L : Type 1)
local notation "CxL" => CochainComplex ModL ℤ
local notation "D[" A "," V "," j "]" => ToricPresentation.blocks (Affine.stage A V) j
local notation "G" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro))
local notation "emb" => ComplexShape.embeddingUpNat

section Substitutions
variable {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (j : ℕ)

/-- A relabelling acts on fractions by applying the given ring map to
each label in each block. This condition prescribes the entire linear map. -/
@[expose] public def Relabel (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (u : term p n D[A,V,j] ⟶ term p n D[B,W,j]) : Prop :=
  let labels := fun t : Fin ((j+1) * V.val.card) =>
    let ji := finProdFinEquiv.symm t
    finProdFinEquiv (ji.1, labelMap f V W hw ji.2)
  ∃ g : PresentationMap D[A,V,j].toAmbient D[A,V,j].J D[B,W,j].toAmbient D[B,W,j].J,
    g.toRingHom = (MvPolynomial.rename labels (R := S)).toRingHom ∧
    ∀ z x, u (pureTensor p n D[A,V,j] z x) =
      pureTensor p n D[B,W,j] z (ToricPresentation.fractionalMap g x)

end Substitutions

/-- The alternation of the fractional algebras. Every term has a finite
representative, which vanishes precisely when it vanishes after enlarging
the set of labels. Ring maps relabel all blocks and cofaces omit a block. -/
public structure Diagram (F : SmoothZ ⥤ CxL) where
  inc : ∀ (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ),
    term p n D[A,V,j] ⟶ (F.obj A).X (j : ℤ)
  negative : ∀ A i, i < 0 → IsZero ((F.obj A).X i)
  covers : ∀ (A : SmoothZ) (j : ℕ) (y : (F.obj A).X (j : ℤ)),
    ∃ V x, inc A V j x = y
  kernel : ∀ (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ) (x : term p n D[A,V,j]),
    inc A V j x = 0 → ∃ (W : generatingSets A.obj) (hw : ∀ b ∈ V.val, b ∈ W.val)
      (u : term p n D[A,V,j] ⟶ term p n D[A,W,j]), Relabel p n (𝟙 A) V W j hw u ∧ u x = 0
  natural : ∀ {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
      (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ),
    ∃ u, Relabel p n f V W j hw u ∧ inc A V j ≫ (F.map f).f j = u ≫ inc B W j
  differential : ∀ (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ) z x,
    (F.obj A).d j (↑(j + 1 : ℕ)) (inc A V j (pureTensor p n D[A,V,j] z x)) =
    ∑ i : Fin (j+2), (-1 : ℤ) ^ i.val • inc A V (j+1) (pureTensor p n D[A,V,j+1] z
      (ToricPresentation.fractionalMap (blockPresentationMap (Affine.stage A V)
        (SimplexCategory.δ i).toOrderHom) x))

section Model

variable (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ)

private def evalTerm (j : ℕ) : (SimplexCategory ⥤ CommAlgCat.{0} Habiro) ⥤ ModL :=
  (evaluation _ _).obj ⦋j⦌ ⋙ G ⋙ E

private def termColimit :
    IsColimit ((evalTerm p n j ⋙ forget ModL).mapCocone
      (colimit.cocone (Hab.stages habiroData A))) := by
  have := generatingSets_filtered A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋j⦌
  have hc : IsColimit ((G).mapCocone (ev.mapCocone (colimit.cocone (Hab.stages habiroData A)))) := by
    apply isColimitOfReflects (forget (ModuleCat.{0} Habiro))
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit _))
  exact isColimitOfPreserves (forget ModL) (isColimitOfPreserves (E) hc)

private def stageIso (h : 1 < n) :
    term p n D[A,V,j] ≅ (evalTerm p n j).obj ((Hab.stages habiroData A).obj V) :=
  (stageEquiv p n D[A,V,j] h).choose

private def degreeIso : ((normalNerve p n).obj A).X j ≅
    (evalTerm p n j).obj (Hab.common habiroData A) :=
  (E).mapIso (((totalComplexFunctor habiroData).obj A).extendXIso emb (i := j) rfl)

private def inc (h : 1 < n) : term p n D[A,V,j] ⟶ ((normalNerve p n).obj A).X j :=
  (stageIso p n A V j h).hom ≫ (evalTerm p n j).map (colimit.ι _ V) ≫ (degreeIso p n A j).inv

private theorem stageIso_apply (h : 1 < n) (z : L) (x : D[A,V,j].Bf D[A,V,j].J) :
    (stageIso p n A V j h).hom (pureTensor p n D[A,V,j] z x) =
      z ⊗ₜ[Habiro,normalPoint p n] D[A,V,j].toHabiroEnvelope x :=
  (stageEquiv p n D[A,V,j] h).choose_spec z x

private theorem covers (h : 1 < n) (y : ((normalNerve p n).obj A).X j) :
    ∃ V x, inc p n A V j h x = y := by
  obtain ⟨V, x, hx⟩ := Types.jointly_surjective _ (termColimit p n A j)
    ((degreeIso p n A j).hom y)
  refine ⟨V, (stageIso p n A V j h).inv x, ?_⟩
  change ((stageIso p n A V j h).inv ≫ (stageIso p n A V j h).hom ≫
    (evalTerm p n j).map (colimit.ι _ V) ≫ (degreeIso p n A j).inv) x = _
  erw [Iso.inv_hom_id_assoc, ModuleCat.comp_apply]
  have he : (evalTerm p n j).map (colimit.ι _ V) x = (degreeIso p n A j).hom y := hx
  erw [he, ← ModuleCat.comp_apply, Iso.hom_inv_id]
  rfl

private theorem relabel {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (h : 1 < n) :
    Relabel p n f V W j hw ((stageIso p n A V j h).hom ≫
      (evalTerm p n j).map (Hab.stageMap habiroData f V W hw) ≫
      (stageIso p n B W j h).inv) := by
  obtain ⟨g, hg, eg, em⟩ := substitution_app habiroData (Affine.stage A V) (Affine.stage B W)
    (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom) (labelMap f V W hw)
    (stage_eval_labelMap f V W hw) ⦋j⦌
  refine ⟨g, eg, fun z x => ?_⟩
  apply (ModuleCat.mono_iff_injective (stageIso p n B W j h).hom).mp inferInstance
  erw [← ModuleCat.comp_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ModuleCat.comp_apply, stageIso_apply, stageIso_apply]
  change (E).map ((G).map ((Hab.stageMap habiroData f V W hw).app ⦋j⦌)) _ = _
  erw [Hab.stageMap, em, ModuleCat.ExtendScalars.map_tmul]
  exact congrArg (fun y => z ⊗ₜ[Habiro,normalPoint p n] y)
    (ToricPresentation.habiroEnvelopeMap_apply g x)

private theorem kernel (h : 1 < n) (x : term p n D[A,V,j]) (hx : inc p n A V j h x = 0) :
    ∃ (W : generatingSets A.obj) (hw : ∀ b ∈ V.val, b ∈ W.val)
      (u : term p n D[A,V,j] ⟶ term p n D[A,W,j]), Relabel p n (𝟙 A) V W j hw u ∧ u x = 0 := by
  have := generatingSets_filtered A
  let F := Hab.stages habiroData A
  let G₀ := evalTerm p n j
  let y := (stageIso p n A V j h).hom x
  have he : G₀.map (colimit.ι F V) y = G₀.map (colimit.ι F V) 0 := by
    rw [map_zero]
    apply (ModuleCat.mono_iff_injective (degreeIso p n A j).inv).mp inferInstance
    exact hx.trans (map_zero (degreeIso p n A j).inv.hom).symm
  obtain ⟨W, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (termColimit p n A j) (i := V) y (0 : G₀.obj (F.obj V))).mp he
  change G₀.map (F.map u) y = G₀.map (F.map u) 0 at hu
  rw [map_zero] at hu
  refine ⟨W, fun _ hb => leOfHom u hb, _, relabel p n j (𝟙 A) V W (fun _ hb => leOfHom u hb) h, ?_⟩
  change (stageIso p n A W j h).inv (G₀.map (F.map u) y) = 0
  rw [hu, map_zero]

private theorem degreeIso_natural {A B : SmoothZ} (f : A ⟶ B) :
    ((normalNerve p n).map f).f j ≫ (degreeIso p n B j).hom =
      (degreeIso p n A j).hom ≫ (evalTerm p n j).map (Hab.commonMap habiroData f) := by
  let φ := (totalComplexFunctor habiroData).map f
  let u := (totalComplexFunctor habiroData).obj A
  let v := (totalComplexFunctor habiroData).obj B
  change (E).map ((extendMap φ emb).f j) ≫ (E).map (v.extendXIso emb (i := j) rfl).hom =
    (E).map (u.extendXIso emb (i := j) rfl).hom ≫ (E).map (φ.f j)
  rw [← Functor.map_comp, ← Functor.map_comp, extendMap_f φ emb (i := j) (i' := (j : ℤ)) rfl,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem pasted {C : Type*} [Category* C] {X Y Z W X' Y' Z' W' : C}
    (a : X' ≅ X) (b : Y' ≅ Y) (c : Z' ≅ Z) (d : W' ≅ W)
    (u : X ⟶ Y) (v : Z ⟶ W) (f : X ⟶ Z) (g : Y ⟶ W) (k : Y' ⟶ W')
    (h : u ≫ g = f ≫ v) (hk : k ≫ d.hom = b.hom ≫ g) :
    (a.hom ≫ u ≫ b.inv) ≫ k = (a.hom ≫ f ≫ c.inv) ≫ (c.hom ≫ v ≫ d.inv) := by
  rw [← cancel_mono d.hom]
  simp only [Category.assoc, hk, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, h]

private theorem natural {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (h : 1 < n) :
    ∃ u, Relabel p n f V W j hw u ∧
      inc p n A V j h ≫ ((normalNerve p n).map f).f j = u ≫ inc p n B W j h := by
  refine ⟨_, relabel p n j f V W hw h, ?_⟩
  let T := evalTerm p n j
  have he : T.map (colimit.ι (Hab.stages habiroData A) V) ≫ T.map (Hab.commonMap habiroData f) =
      T.map (Hab.stageMap habiroData f V W hw) ≫ T.map (colimit.ι (Hab.stages habiroData B) W) := by
    exact (T.map_comp _ _).symm.trans ((congrArg T.map (ι_commonMap habiroData f V W hw)).trans
      (T.map_comp _ _))
  exact pasted (stageIso p n A V j h) (degreeIso p n A j)
    (stageIso p n B W j h) (degreeIso p n B j) _ _ _ _ _ he (degreeIso_natural p n j f)

private def cf (i : Fin (j+2)) :
    (evalTerm p n j).obj (Hab.common habiroData A) ⟶
    (evalTerm p n (j+1)).obj (Hab.common habiroData A) :=
  (E).map ((G).map ((Hab.common habiroData A).map (SimplexCategory.δ i)))

open AlgebraicTopology in
private theorem degreeIso_d :
    (degreeIso p n A j).inv ≫ ((normalNerve p n).obj A).d j (↑(j+1 : ℕ)) =
      (∑ i : Fin (j+2), (-1 : ℤ) ^ i.val • cf p n A j i) ≫ (degreeIso p n A (j+1)).inv := by
  have : (ModuleCat.extendScalars.{0,0,0} (normalPoint p n)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{0} (normalPoint p n)).left_adjoint_additive
  let K := (totalComplexFunctor habiroData).obj A
  let X := Hab.cosimplicialModule habiroData A
  have hd : K.d j (j+1) = AlternatingCofaceMapComplex.objD X j :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) j
  change (E).map (K.extendXIso emb (i := j) rfl).inv ≫
    (E).map ((K.extend emb).d (j : ℤ) (↑(j+1 : ℕ))) =
    _ ≫ (E).map (K.extendXIso emb (i := j+1) rfl).inv
  erw [K.extend_d_eq emb (i := j) (j := j+1) (i' := (j : ℤ)) (j' := (↑(j+1 : ℕ) : ℤ)) rfl rfl, ← Functor.map_comp, Iso.inv_hom_id_assoc,
    Functor.map_comp, hd, AlternatingCofaceMapComplex.objD, Functor.map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Functor.map_zsmul (E)

private theorem face (h : 1 < n) (i : Fin (j+2)) (z : L) (x : D[A,V,j].Bf D[A,V,j].J) :
    ((stageIso p n A V j h).hom ≫ (evalTerm p n j).map (colimit.ι _ V) ≫
      cf p n A j i ≫ (degreeIso p n A (j+1)).inv) (pureTensor p n D[A,V,j] z x) =
    inc p n A V (j+1) h (pureTensor p n D[A,V,j+1] z
      (ToricPresentation.fractionalMap (blockPresentationMap (Affine.stage A V)
        (SimplexCategory.δ i).toOrderHom) x)) := by
  let u := colimit.ι (Hab.stages habiroData A) V
  let H := (G) ⋙ E
  let a := SimplexCategory.δ i
  let M := Hab.common habiroData A
  let N := (Hab.stages habiroData A).obj V
  have he : (evalTerm p n j).map u ≫ cf p n A j i =
      H.map (N.map a) ≫ (evalTerm p n (j+1)).map u := by
    change H.map (u.app _) ≫ H.map (M.map a) = H.map (N.map a) ≫ H.map (u.app _)
    erw [← H.map_comp, ← H.map_comp, u.naturality]
    rfl
  erw [← Category.assoc ((evalTerm p n j).map u), he, Category.assoc, inc]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, stageIso_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, stageIso_apply]
  have hh : H.map (N.map a) (z ⊗ₜ[Habiro,normalPoint p n] D[A,V,j].toHabiroEnvelope x) =
      z ⊗ₜ[Habiro,normalPoint p n] D[A,V,j+1].toHabiroEnvelope
        (ToricPresentation.fractionalMap (blockPresentationMap (Affine.stage A V)
          (SimplexCategory.δ i).toOrderHom) x) := by
    exact congrArg (fun y => z ⊗ₜ[Habiro,normalPoint p n] y)
      (ToricPresentation.habiroEnvelopeMap_apply
        (blockPresentationMap (Affine.stage A V) (SimplexCategory.δ i).toOrderHom) x)
  erw [hh]
  rfl

private theorem eval_sum {R : Type} [CommRing R] {M N C D : ModuleCat.{0} R}
    {m : ℕ} (a : M ⟶ N) (b : C ⟶ D) (f : Fin m → (N ⟶ C)) (x : M) :
    (a ≫ (∑ i, (-1 : ℤ) ^ i.val • f i) ≫ b) x =
      ∑ i, (-1 : ℤ) ^ i.val • (a ≫ f i ≫ b) x := by
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul]
  change (∑ i, (-1 : ℤ) ^ i.val • (a ≫ f i ≫ b) : M ⟶ D).hom x = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem differential (h : 1 < n) (z : L) (x : D[A,V,j].Bf D[A,V,j].J) :
    ((normalNerve p n).obj A).d j (↑(j + 1 : ℕ)) (inc p n A V j h (pureTensor p n D[A,V,j] z x)) =
    ∑ i : Fin (j+2), (-1 : ℤ) ^ i.val • inc p n A V (j+1) h (pureTensor p n D[A,V,j+1] z
      (ToricPresentation.fractionalMap (blockPresentationMap (Affine.stage A V)
        (SimplexCategory.δ i).toOrderHom) x)) := by
  let a := (stageIso p n A V j h).hom ≫ (evalTerm p n j).map (colimit.ι _ V)
  have he : inc p n A V j h = a ≫ (degreeIso p n A j).inv := (Category.assoc _ _ _).symm
  erw [he, ← ModuleCat.comp_apply, Category.assoc, degreeIso_d, eval_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only [a]
  erw [Category.assoc, face]

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. Reduction removes the
factorial completion on the finite stages. These formulas include the
differential, all substitutions and the filtered-colimit zero test. -/
public theorem normal_diagram (h : 1 < n) : Nonempty (Diagram p n (normalNerve p n)) := by
  refine ⟨{ inc := fun A V j => inc p n A V j h
            negative := ?_
            covers := fun A j => covers p n A j h
            kernel := fun A V j => kernel p n A V j h
            natural := fun f V W hw j => natural p n j f V W hw h
            differential := fun A V j => differential p n A V j h }⟩
  intro A i hi
  exact (E).map_isZero (((totalComplexFunctor habiroData).obj A).isZero_extend_X emb i
    (fun j => by change (j : ℤ) ≠ i; omega))

end Model
end Masullo.Complete.Globalisation.Fractions
