module

public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.Functor
import Masullo.PartI.Chapter2.Globalisation.Topologies_Connected_Imports

/-! # Descent on the basis of nonempty connected affine opens

Complete I.2.3.2.1, p. 64. Use two-open covers inside a connected affine,
where normality ensures that nonempty opens and their intersections stay
irreducible. On an injective presheaf complex the kernel of restriction
computes relative cohomology. We test excision for these kernels by
cyclotomic completeness, then use the first possible cohomology of the
comparison cone to pass from local vanishing to objectwise vanishing.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.ConnectedDescent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab CochainComplex Pretriangulated

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap (Polynomial ℤ) Habiro
variable {Y : SmSch}

private theorem irreducible (W : ConnOpens Y) : IsIrreducible (W.1 : Set Y.obj) := by
  have hn : IsNormal Y.obj := by
    apply ((isNormal_tfae Y.obj).out 1 2).mpr
    intro V
    have : Algebra.Smooth ℤ Γ(Y.obj, V) :=
      ((Descent.chartRings Y).obj (op (openChartObj (Y := Y) ⟨V.1, V.2⟩))).property
    exact Algebra.isNormalRing_of_smooth ℤ _ (IsNormalRing.of_isIntegrallyClosed ℤ)
  have hsm : Smooth (specZIsTerminal.from Y.obj) := Y.property
  have : IsLocallyNoetherian Y.obj :=
    LocallyOfFiniteType.isLocallyNoetherian (specZIsTerminal.from Y.obj)
  have : ConnectedSpace W.1.toScheme := isConnected_iff_connectedSpace.mp W.2.2
  have : IsAffine W.1.toScheme := W.2.1
  have : AlgebraicGeometry.IsNoetherian W.1.toScheme := {}
  exact isIrreducible_iff_irreducibleSpace.mpr
    (irreducibleSpace_of_isNormal_of_connectedSpace W.1.toScheme inferInstance)

local notation "J" => connZariski Y
local notation "PSh" => ((ConnOpens Y)ᵒᵖ ⥤ ModH)

private def Separated (H : PSh) : Prop :=
  ∀ (s : (J).MayerVietorisSquare) (x : H.obj (op s.X₄)),
    H.map s.f₂₄.op x = 0 → H.map s.f₃₄.op x = 0 → x = 0

private theorem separated_on_pair (H : PSh) (hH : Separated H) (W : ConnOpens Y)
    (A B : Y.obj.Opens) (hA : IsAffineOpen A) (hB : IsAffineOpen B)
    (hAB : IsAffineOpen (A ⊓ B)) (ha : A ≤ W.1) (hb : B ≤ W.1) (hc : W.1 ≤ A ⊔ B)
    (x : H.obj (op W))
    (hx : ∀ (V : ConnOpens Y) (f : V ⟶ W), V.1 ≤ A ∨ V.1 ≤ B → H.map f.op x = 0) :
    x = 0 := by
  have h0 (h : W.1 ≤ A ∨ W.1 ≤ B) : x = 0 := by
    simpa only [op_id, H.map_id, ModuleCat.id_apply] using hx W (𝟙 _) h
  by_cases u : (A : Set Y.obj).Nonempty
  · by_cases v : (B : Set Y.obj).Nonempty
    · have hir := (irreducible W).2
      have hne : ((A : Set Y.obj) ∩ (B : Set Y.obj)).Nonempty := by
        obtain ⟨a, hu⟩ := u
        obtain ⟨b, hv⟩ := v
        obtain ⟨c, -, h⟩ := hir _ _ A.isOpen B.isOpen ⟨a, ha hu, hu⟩ ⟨b, hb hv, hv⟩
        exact ⟨c, h⟩
      let V : ConnOpens Y := ⟨A, hA, IsIrreducible.isConnected ⟨u, hir.open_subset A.isOpen ha⟩⟩
      let Z : ConnOpens Y := ⟨B, hB, IsIrreducible.isConnected ⟨v, hir.open_subset B.isOpen hb⟩⟩
      let T : ConnOpens Y := ⟨A ⊓ B, hAB, IsIrreducible.isConnected
        ⟨hne, hir.open_subset (A ⊓ B).isOpen (inf_le_left.trans ha)⟩⟩
      let s : Square (ConnOpens Y) := {
        X₁ := T, X₂ := V, X₃ := Z, X₄ := W
        f₁₂ := homOfLE (inf_le_left : A ⊓ B ≤ A), f₁₃ := homOfLE (inf_le_right : A ⊓ B ≤ B)
        f₂₄ := homOfLE ha, f₃₄ := homOfLE hb
        fac := Subsingleton.elim _ _ }
      have hp : s.IsPullback := by
        refine IsPullback.mk' s.fac (fun _ _ _ _ _ => Subsingleton.elim _ _) ?_
        intro D₀ i j _
        exact ⟨homOfLE (show D₀.1 ≤ A ⊓ B from le_inf (leOfHom i) (leOfHom j)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      have hcov : Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ (J) W := by
        intro y hy
        rcases (show y ∈ A ∨ y ∈ B from hc hy) with h | h
        · exact ⟨V, s.f₂₄, Sieve.ofArrows_mk _ _ WalkingPair.left, h⟩
        · exact ⟨Z, s.f₃₄, Sieve.ofArrows_mk _ _ WalkingPair.right, h⟩
      exact hH (.mk_of_isPullback s hp hcov) x (hx V _ (.inl le_rfl)) (hx Z _ (.inr le_rfl))
    · exact h0 (.inl fun y hy => (show y ∈ A ∨ y ∈ B from hc hy).resolve_right fun h => v ⟨y, h⟩)
  · exact h0 (.inr fun y hy => (show y ∈ A ∨ y ∈ B from hc hy).resolve_left fun h => u ⟨y, h⟩)

private theorem affine_inf_basic {U W : ConnOpens Y} (h : W.1 ≤ U.1) (r : Γ(Y.obj, U.1)) :
    IsAffineOpen (W.1 ⊓ Y.obj.basicOpen r) := by
  rw [← Y.obj.basicOpen_res r (homOfLE h).op]
  exact W.2.1.basicOpen _

-- Work with all connected subopens of D(f), so the empty basic open needs no chart.
private def vanishing (H : PSh) (hH : Separated H) {U : ConnOpens Y}
    (x : H.obj (op U)) : Ideal Γ(Y.obj, U.1) where
  carrier := {r | ∀ (V : ConnOpens Y) (i : V ⟶ U), V.1 ≤ Y.obj.basicOpen r → H.map i.op x = 0}
  zero_mem' := by
    intro V _ hv
    rw [Scheme.basicOpen_zero] at hv
    obtain ⟨y, hy⟩ := V.2.2.1
    exact (show False from hv hy).elim
  smul_mem' := by
    intro r t ht V i hv
    rw [smul_eq_mul, Scheme.basicOpen_mul] at hv
    exact ht V i (hv.trans inf_le_right)
  add_mem' := by
    intro r t hr ht W i hw
    let A := Y.obj.basicOpen r
    let B := Y.obj.basicOpen t
    have hi : W.1 ≤ U.1 := leOfHom i
    have hab : IsAffineOpen ((W.1 ⊓ A) ⊓ (W.1 ⊓ B)) := by
      rw [show (W.1 ⊓ A) ⊓ (W.1 ⊓ B) = W.1 ⊓ (A ⊓ B) by rw [inf_inf_inf_comm, inf_idem]]
      rw [show A ⊓ B = Y.obj.basicOpen (r * t) from (Y.obj.basicOpen_mul r t).symm]
      exact affine_inf_basic hi _
    refine separated_on_pair H hH W _ _ (affine_inf_basic hi r) (affine_inf_basic hi t)
      hab inf_le_left inf_le_left ?_ _ ?_
    · rw [← inf_sup_left]
      exact le_inf le_rfl (hw.trans (Y.obj.basicOpen_add_le _ _))
    · intro V j hj
      rw [← ModuleCat.comp_apply, ← H.map_comp]
      rcases hj with h | h
      · exact hr V (j ≫ i) (h.trans inf_le_right)
      · exact ht V (j ≫ i) (h.trans inf_le_right)

-- Local vanishing gives a cover by principal opens whose equations
-- lie in the vanishing ideal. Thus that ideal contains the unit.
private theorem zero_of_separated (H : PSh) (hH : Separated H)
    (hz : IsZero ((presheafToSheaf (J) ModH).obj H)) : IsZero H := by
  rw [Functor.isZero_iff]
  intro X
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices ∀ x : H.obj X, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  have he : (toSheafify (J) H).app X x = (toSheafify (J) H).app X 0 := by
    have h := (sheafToPresheaf (J) ModH).map_isZero hz
    exact (ModuleCat.isZero_iff_subsingleton.mp (h.obj X)).elim _ _
  have hc := Presheaf.equalizerSieve_mem (J) (toSheafify (J) H) x 0 he
  change ∀ y ∈ X.unop.1, ∃ (V : ConnOpens Y) (i : V ⟶ X.unop),
    H.map i.op x = H.map i.op 0 ∧ y ∈ V.1 at hc
  let U := X.unop
  let I := vanishing H hH (U := U) x
  have hI : I = ⊤ := by
    rw [← Ideal.span_eq I, ← U.2.1.self_le_iSup_basicOpen_iff]
    intro y hy
    obtain ⟨W, i, hi, hyW⟩ := hc y hy
    obtain ⟨r, hr, hyr⟩ := U.2.1.exists_basicOpen_le ⟨y, hyW⟩ hy
    have hrI : r ∈ I := by
      intro V j hv
      let k : V ⟶ W := homOfLE (hv.trans hr)
      have hx : H.map i.op x = H.map i.op 0 := hi
      rw [Subsingleton.elim j (k ≫ i), op_comp, H.map_comp, ModuleCat.comp_apply, hx,
        map_zero, map_zero]
    exact (le_iSup (fun r : (I : Set _) => Y.obj.basicOpen r.val) ⟨r, hrI⟩) hyr
  have h1 : (1 : Γ(Y.obj, U.1)) ∈ I := by rw [hI]; trivial
  simpa only [op_id, H.map_id, ModuleCat.id_apply] using
    h1 U (𝟙 U) (by rw [Scheme.basicOpen_one])

local notation "Kx" => CochainComplex PSh ℤ
local notation "ev" => evaluation (ConnOpens Y)ᵒᵖ ModH

section Supports
variable {U V : ConnOpens Y} (i : V ⟶ U)

/-- Sections restricting to zero on V. -/
private def support : PSh ⥤ ModH where
  obj H := kernel (H.map i.op)
  map {H G} u := kernel.map _ _ (u.app _) (u.app _) (u.naturality _)
  map_id H := by apply (cancel_mono (kernel.ι _)).mp; simp
  map_comp u v := by apply (cancel_mono (kernel.ι _)).mp; simp

private instance support_additive : (support i).Additive where
  map_add := by
    intro H G f g
    apply (cancel_mono (kernel.ι (G.map i.op))).mp
    erw [Preadditive.add_comp]
    simp only [support, kernel.map, kernel.lift_ι, NatTrans.app_add, Preadditive.comp_add]
    rfl

private instance support_linear : (support i).Linear Habiro where
  map_smul := by
    intro H G f r
    apply (cancel_mono (kernel.ι (G.map i.op))).mp
    erw [Linear.smul_comp]
    simp only [support, kernel.map, kernel.lift_ι, NatTrans.app_smul, Linear.comp_smul]
    rfl

private def inclusion : support i ⟶ (ev).obj (op U) where
  app H := kernel.ι (H.map i.op)
  naturality _ _ _ := kernel.lift_ι _ _ _

private def relative (P : Kx) : ShortComplex Cx :=
  ShortComplex.mk ((inclusion i).mapHomologicalComplex upZ |>.app P)
    (((ev).map i.op).mapHomologicalComplex upZ |>.app P)
    (HomologicalComplex.Hom.ext (funext fun n => kernel.condition ((P.X n).map i.op)))

private theorem injective_epi (F : PSh) (h : Injective F) : Epi (F.map i.op) := by
  let L := (Functor.whiskeringRight (ConnOpens Y)ᵒᵖ _ _).obj (ModuleCat.free Habiro)
  let a := (ModuleCat.adj Habiro).whiskerRight (ConnOpens Y)ᵒᵖ
  have hm : Mono (L.map (yoneda.map i)) := by
    have hh (j : (ConnOpens Y)ᵒᵖ) : Mono ((L.map (yoneda.map i)).app j) :=
      (ModuleCat.mono_iff_injective _).mpr
        (Finsupp.mapDomain_injective ((mono_iff_injective ((yoneda.map i).app j)).mp inferInstance))
    exact NatTrans.mono_of_mono_app _
  rw [ModuleCat.epi_iff_surjective]
  intro x
  let e := (a.homEquiv (yoneda.obj V) F).trans yonedaEquiv
  let y := e.symm x
  let z := Injective.factorThru y (L.map (yoneda.map i))
  refine ⟨yonedaEquiv ((a.homEquiv (yoneda.obj U) F) z), ?_⟩
  have hh := congrArg yonedaEquiv (a.homEquiv_naturality_left (yoneda.map i) z)
  exact (yonedaEquiv_naturality _ i).trans (hh.symm.trans
    ((congrArg e (Injective.comp_factorThru y _)).trans (e.apply_symm_apply x)))

private theorem relative_exact (P : Kx) (h : ∀ n, Injective (P.X n)) :
    (relative i P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact ((P.X n).map i.op))
    (inferInstanceAs (Mono (kernel.ι ((P.X n).map i.op)))) (injective_epi i (P.X n) (h n))

private def relativeMap {P R : Kx} (u : P ⟶ R) : relative i P ⟶ relative i R where
  τ₁ := ((support i).mapHomologicalComplex upZ).map u
  τ₂ := (((ev).obj (op U)).mapHomologicalComplex upZ).map u
  τ₃ := (((ev).obj (op V)).mapHomologicalComplex upZ).map u
  comm₁₂ := ((inclusion i).mapHomologicalComplex upZ).naturality u
  comm₂₃ := (((ev).map i.op).mapHomologicalComplex upZ).naturality u

end Supports

section Squares

variable (s : (connZariski Y).MayerVietorisSquare)

private def excision : support s.f₂₄ ⟶ support s.f₁₃ where
  app H := kernel.map _ _ (H.map s.f₃₄.op) (H.map s.f₁₂.op)
    (by rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, s.fac])
  naturality H G u := by
    apply (cancel_mono (kernel.ι (G.map s.f₁₃.op))).mp
    simp only [support, Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, u.naturality]

private def squareMap (P : Kx) : relative s.f₂₄ P ⟶ relative s.f₁₃ P where
  τ₁ := ((excision s).mapHomologicalComplex upZ).app P
  τ₂ := (((ev).map s.f₃₄.op).mapHomologicalComplex upZ).app P
  τ₃ := (((ev).map s.f₁₂.op).mapHomologicalComplex upZ).app P
  comm₁₂ := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact kernel.lift_ι _ _ _
  comm₂₃ := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (P.X n).map _ ≫ (P.X n).map _ = (P.X n).map _ ≫ (P.X n).map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, s.fac]

private theorem excision_sheaf (P : Kx) (h : ∀ n, Presheaf.IsSheaf (J) (P.X n)) :
    IsIso ((excision s).mapHomologicalComplex upZ |>.app P) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  exact isIso_kernel_map_of_isPullback (s.sheafCondition_of_sheaf ⟨_, h n⟩)

end Squares

private theorem detect_exact {A B : ShortComplex Cx} (ha : A.ShortExact) (hb : B.ShortExact)
    (u : A ⟶ B) (hu : QuasiIso u.τ₁) (n : ℤ) (hn : IsZero (B.X₃.homology (n - 1)))
    (x : A.X₂.homology n) (hx : HomologicalComplex.homologyMap A.g n x = 0)
    (hy : HomologicalComplex.homologyMap u.τ₂ n x = 0) : x = 0 := by
  have hi : Mono (HomologicalComplex.homologyMap B.f n) :=
    (hb.homology_exact₁ (n - 1) n (by change n - 1 + 1 = n; omega)).mono_g (hn.eq_of_src _ _)
  have : IsIso (HomologicalComplex.homologyMap u.τ₁ n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hu n)
  obtain ⟨y, hy'⟩ := (ShortComplex.moduleCat_exact_iff _).mp (ha.homology_exact₂ n) x hx
  change HomologicalComplex.homologyMap A.f n y = x at hy'
  subst x
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, ← u.comm₁₂,
    HomologicalComplex.homologyMap_comp] at hy
  have hz := (ModuleCat.mono_iff_injective _).mp
    (inferInstanceAs (Mono (HomologicalComplex.homologyMap u.τ₁ n ≫
      HomologicalComplex.homologyMap B.f n))) (hy.trans (map_zero _).symm)
  rw [hz, map_zero]

private theorem detect (P : Kx) (h : ∀ n, Injective (P.X n))
    (he : ∀ s : (J).MayerVietorisSquare, QuasiIso (((excision s).mapHomologicalComplex upZ).app P))
    (n : ℤ) (hn : IsZero (P.homology (n - 1))) :
    Separated (P.asFunctor ⋙ HomologicalComplex.homologyFunctor ModH upZ n) := by
  intro s x hx hy
  have hz : IsZero ((relative s.f₁₃ P).X₃.homology (n - 1)) :=
    (hn.obj (op s.X₁)).of_iso ((P.sc (n - 1)).mapHomologyIso ((ev).obj (op s.X₁)))
  exact detect_exact (relative_exact _ P h) (relative_exact _ P h) (squareMap s P)
    (he s) n hz x hx hy

-- If lower cohomology has vanished then excision makes degree n
-- separated on pairs. Sheafification now detects its vanishing.
private theorem acyclic (P : Kx) (h : ∀ n, Injective (P.X n))
    (he : ∀ s : (J).MayerVietorisSquare, QuasiIso (((excision s).mapHomologicalComplex upZ).app P))
    (hb : ∃ b : ℤ, ∀ n < b, IsZero (P.X n))
    (hz : ∀ n, IsZero ((presheafToSheaf (J) ModH).obj (P.homology n))) :
    P.Acyclic := by
  obtain ⟨b, hb⟩ := hb
  have H (k : ℕ) : ∀ n : ℤ, n < b + k → IsZero (P.homology n) := by
    induction k with
    | zero =>
      intro n hn
      exact ShortComplex.isZero_homology_of_isZero_X₂ (P.sc n) (hb n (by omega))
    | succ k ih =>
      intro n hn
      let e : P.asFunctor ⋙ HomologicalComplex.homologyFunctor ModH upZ n ≅ P.homology n :=
        NatIso.ofComponents
          (fun U => (P.sc n).mapHomologyIso ((ev).obj U))
          (fun {X Y} f => by
            let t := (ev).map f
            change ShortComplex.homologyMap ((P.sc n).mapNatTrans t) ≫
              ((P.sc n).mapHomologyIso ((ev).obj Y)).hom =
              ((P.sc n).mapHomologyIso ((ev).obj X)).hom ≫ t.app (P.sc n).homology
            rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
              Iso.inv_hom_id, Category.comp_id])
      exact (zero_of_separated _ (detect P h he n (ih _ (by omega)))
        ((hz n).of_iso ((presheafToSheaf (J) ModH).mapIso e))).of_iso e.symm
  intro n
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ n).mpr (H (n+1-b).toNat n (by omega))

section Cone
open HomComplex HomologicalComplex

private theorem cone_naturality {C : Type*} [Category* C] [Abelian C]
    {F G : C ⥤ ModH} [F.Additive] [G.Additive] (α : F ⟶ G)
    {P R : CochainComplex C ℤ} (u : P ⟶ R) :
    let t := α.mapHomologicalComplex upZ
    mappingCone.map _ _ (t.app P) (t.app R) (t.naturality u) ≫
        (mappingCone.mapHomologicalComplexIso u G).inv =
      (mappingCone.mapHomologicalComplexIso u F).inv ≫ t.app (mappingCone u) := by
  intro t
  apply Hom.ext
  funext i
  let a := (mappingCone.inl u).v (i + 1) i (by omega)
  let b := (mappingCone.inr u).f i
  have he (H : C ⥤ ModH) [H.Additive] :
      let v := (H.mapHomologicalComplex upZ).map u
      (mappingCone.mapHomologicalComplexIso u H).inv.f i =
        (mappingCone.fst v).val.v i (i+1) rfl ≫ H.map a +
          (mappingCone.snd v).v i i (add_zero i) ≫ H.map b := by rfl
  rw [comp_f, comp_f, he, he]
  apply mappingCone.ext_from _ (i+1) i rfl
  · erw [mappingCone.map, mappingCone.inl_v_desc_f_assoc, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Category.assoc, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero,
      ← Category.assoc _ (_ + _) _, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]
    exact (α.naturality a).symm
  · erw [mappingCone.map, mappingCone.inr_f_desc_f_assoc, comp_f, Category.assoc,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add, ← Category.assoc _ (_ + _) _,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add]
    exact (α.naturality b).symm

private theorem cone_quasiIso {C : Type*} [Category* C] [Abelian C]
    {F G : C ⥤ ModH} [F.Additive] [G.Additive] (α : F ⟶ G)
    {P R : CochainComplex C ℤ} (u : P ⟶ R)
    (hp : QuasiIso ((α.mapHomologicalComplex upZ).app P))
    (hr : QuasiIso ((α.mapHomologicalComplex upZ).app R)) :
    QuasiIso ((α.mapHomologicalComplex upZ).app (mappingCone u)) := by
  let t := α.mapHomologicalComplex upZ
  have hi : IsIso (DerivedCategory.Q.map
      (mappingCone.map _ _ (t.app P) (t.app R) (t.naturality u))) :=
    isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map
      (mappingCone.triangleMap _ _ _ _ (t.naturality u)))
      (DerivedCategory.mappingCone_triangle_distinguished _)
      (DerivedCategory.mappingCone_triangle_distinguished _)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hp)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hr)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff
    (DerivedCategory.Q.map (mappingCone.mapHomologicalComplexIso u F).inv), ← Functor.map_comp,
    ← cone_naturality α u, Functor.map_comp]
  infer_instance

private theorem cone_injective {P R : Kx} (u : P ⟶ R) (hp : ∀ i, Injective (P.X i))
    (hr : ∀ i, Injective (R.X i)) (i : ℤ) : Injective ((mappingCone u).X i) := by
  exact Injective.of_iso (homotopyCofiber.XIsoBiprod u i (i+1) rfl).symm inferInstance

end Cone

section ScalarTests

local notation "Q" => (DerivedCategory.Q (C := ModH))

private theorem complete_relative {A : ShortComplex Cx} (hA : A.ShortExact)
    (h₂ : IsCyclotomicallyComplete ((Q).obj A.X₂))
    (h₃ : IsCyclotomicallyComplete ((Q).obj A.X₃)) :
    IsCyclotomicallyComplete ((Q).obj A.X₁) := by
  intro W hw f
  let F := CategoryTheory.shiftFunctor D (1 : ℤ)
  have hs (n : ℕ) : IsIso (ι (a n) • 𝟙 (F.obj W)) := by
    rw [← F.map_id, ← Functor.map_smul]
    infer_instance
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ (DerivedCategory.triangleOfSES_distinguished hA)
    (F.map f) (by
      change _ ≫ F.map ((Q).map A.f) = 0
      rw [← F.map_comp, h₂ W hw (f ≫ (Q).map A.f), F.map_zero])
  apply F.map_injective
  rw [hg, h₃ _ hs g, zero_comp, F.map_zero]

private theorem invertible_a (W : D)
    (hw : ∀ {t : S}, IsTaylorOrCyclotomic t → IsIso (ι t • 𝟙 W)) (n : ℕ) :
    IsIso (ι (a n) • 𝟙 W) := by
  let P : S → Prop := fun x => IsIso (ι x • 𝟙 W)
  have mul (x y : S) (hx : P x) (hy : P y) : P (x * y) := by
    have e : ι (x * y) • 𝟙 W = (ι x • 𝟙 W) ≫ (ι y • 𝟙 W) := by
      rw [map_mul, mul_smul, Linear.smul_comp, Category.id_comp]
    dsimp only [P] at *
    rw [e]
    infer_instance
  have one : P 1 := by
    dsimp only [P]
    rw [map_one, one_smul]
    infer_instance
  have minus : P (-1) := by
    dsimp only [P]
    rw [map_neg, map_one, neg_smul, one_smul]
    exact ⟨-𝟙 W, by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg], by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg]⟩
  refine Finset.prod_induction _ P mul one fun j _ => ?_
  rw [← neg_sub, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos j) ℤ,
    ← neg_one_mul]
  refine mul _ _ minus (Finset.prod_induction _ P mul one fun m hm => ?_)
  have hm' : 1 ≤ m := Nat.pos_of_mem_divisors hm
  apply hw
  rcases hm'.eq_or_lt with h1 | h1
  · subst m
    exact Or.inl (Polynomial.cyclotomic_one ℤ)
  · exact Or.inr ⟨_, h1, rfl⟩

private theorem iso_of_complete {X Y : D} (hX : IsCyclotomicallyComplete X)
    (hY : IsCyclotomicallyComplete Y) (f : X ⟶ Y)
    (hf : ∀ n, IsIso ((derivedReduction (ι (a n))).map f)) : IsIso f := by
  obtain ⟨g, hg⟩ := (bijective_precomp_of_cyclotomic_reduction hf hX).surjective (𝟙 X)
  change f ≫ g = 𝟙 X at hg
  refine ⟨g, hg, (bijective_precomp_of_cyclotomic_reduction hf hY).injective ?_⟩
  simp only [← Category.assoc, hg, Category.id_comp, Category.comp_id]

variable (B : Submonoid S)

local notation "loc" => (ModuleCat.restrictScalars ι ⋙ ModuleCat.localizedModuleFunctor B :
  ModH ⥤ (ModuleCat (Localization B) : Type 1))
local notation "L" => Functor.mapHomologicalComplex (loc) upZ

private theorem zero_of_localize (M : ModH) (ht : ∀ s ∈ B, IsIso (ι s • 𝟙 M))
    (hz : IsZero ((loc).obj M)) : IsZero M := by
  let N := (ModuleCat.restrictScalars ι).obj M
  have : Subsingleton (N.localizedModule B) := ModuleCat.subsingleton_of_isZero hz
  rw [IsZero.iff_id_eq_zero]
  ext x
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff B (N.localizedModuleMkLinearMap B)
    (m := x)).mp (Subsingleton.elim _ _)
  have := ht s s.property
  exact (ModuleCat.mono_iff_injective (ι s.val • 𝟙 M)).mp inferInstance
    (hs.trans (map_zero _).symm)

-- Vanishing modulo every s in B makes s act invertibly on the cone.
-- Consequently localization at B detects vanishing of its cohomology.
private theorem local_test {P R : Cx} (f : P ⟶ R)
    (hr : ∀ s ∈ B, IsSMulRegular Habiro (ι s))
    (hi : ∀ s ∈ B, IsIso ((derivedReduction (ι s)).map ((Q).map f)))
    (hl : QuasiIso ((L).map f)) : QuasiIso f := by
  have h := (Masullo.Roos.quasiIso_iff_acyclic_mappingCone _).mp hl
  have hd := DerivedCategory.mappingCone_triangle_distinguished f
  have hinv (s : S) (hs : s ∈ B) : IsIso (ι s • 𝟙 ((Q).obj (mappingCone f))) :=
    (isIso_derivedReduction_map_iff hd (hr s hs)).mp (hi s hs)
  apply (Masullo.Roos.quasiIso_iff_acyclic_mappingCone _).mpr
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  apply zero_of_localize B
  · intro s hs
    let C := mappingCone f
    let r := ι s
    have hq : QuasiIso (r • 𝟙 C) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, CategoryTheory.Functor.map_id]
      exact hinv s hs
    have hi' := (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hq n)
    have he : (HomologicalComplex.shortComplexFunctor ModH upZ n).map (r • 𝟙 C) =
        r • 𝟙 (C.sc n) := by ext <;> rfl
    rw [HomologicalComplex.homologyMap, he, ShortComplex.homologyMap_smul,
      ShortComplex.homologyMap_id] at hi'
    exact hi'
  · have hh : ((L).obj (mappingCone f)).ExactAt n :=
      (h n).of_iso (mappingCone.mapHomologicalComplexIso f (loc)).symm
    exact hh.isZero_homology.of_iso (((mappingCone f).sc n).mapHomologyIso (loc)).symm

private theorem relative_reduction (r : Habiro) {A E : ShortComplex Cx}
    (hA : A.ShortExact) (hE : E.ShortExact) (u : A ⟶ E)
    (h₂ : IsIso ((derivedReduction r).map ((Q).map u.τ₂)))
    (h₃ : IsIso ((derivedReduction r).map ((Q).map u.τ₃))) :
    IsIso ((derivedReduction r).map ((Q).map u.τ₁)) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor ModH 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let R := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  exact isIso₁_of_isIso₂₃ (R.mapTriangle.map (DerivedCategory.triangleOfSES.map hA hE u))
    (R.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished _))
    (R.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished _)) h₂ h₃

private theorem relative_zero {A : ShortComplex Cx} (hA : A.ShortExact)
    (hg : QuasiIso ((L).map A.g)) : IsZero (DerivedCategory.Q.obj ((L).obj A.X₁)) := by
  have hm := hA.map_of_exact (L)
  exact Triangle.isZero₁_of_isIso₂ _ (DerivedCategory.triangleOfSES_distinguished hm)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg)

end ScalarTests

section Localization
variable (B : Submonoid S)
local notation "loc" => (ModuleCat.restrictScalars ι ⋙ ModuleCat.localizedModuleFunctor B :
  ModH ⥤ (ModuleCat (Localization B) : Type 1))
local notation "L" => Functor.mapHomologicalComplex (loc) upZ
local notation "Q" => (DerivedCategory.Q (C := ModH))

private theorem localized_cone {F G : PSh ⥤ ModH} [F.Additive] [G.Additive]
    [F.Linear Habiro] [G.Linear Habiro] (α : F ⟶ G) (P : Kx) (r : Habiro) :
    QuasiIso ((L).map (scalarConeMap r ((α.mapHomologicalComplex upZ).app P))) ↔
      QuasiIso ((L).map ((α.mapHomologicalComplex upZ).app (mappingCone (r • 𝟙 P)))) := by
  let u := r • 𝟙 P
  let a := (α.mapHomologicalComplex upZ).app P
  have h := cone_naturality α u
  have he (X Y : Cx) (p : X ⟶ X) (q : Y ⟶ Y) (f : X ⟶ Y)
      (w : p ≫ f = f ≫ q) (hp : p = r • 𝟙 X) (hq : q = r • 𝟙 Y) :
      QuasiIso ((L).map (scalarConeMap r f)) ↔ QuasiIso ((L).map (mappingCone.map p q f f w)) := by
    subst p q
    rfl
  refine (he _ _ ((F.mapHomologicalComplex upZ).map u) ((G.mapHomologicalComplex upZ).map u) a
    ((α.mapHomologicalComplex upZ).naturality u) ?_ ?_).trans ?_
  · unfold u; rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  · unfold u; rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  · rw [← quasiIso_iff_comp_right _ ((L).map (mappingCone.mapHomologicalComplexIso u G).inv),
      ← Functor.map_comp, h, Functor.map_comp, quasiIso_iff_comp_left]

private theorem relative_localized {U V : ConnOpens Y} (i : V ⟶ U) (P : Kx)
    (hp : ∀ n, Injective (P.X n)) (r : Habiro)
    (hi : QuasiIso ((L).map (scalarConeMap r (P.asFunctor.map i.op)))) :
    IsZero (DerivedCategory.Q.obj ((L).obj
      (scalarCone r (((support i).mapHomologicalComplex upZ).obj P)))) := by
  let u := r • 𝟙 P
  have evlin (X : ConnOpens Y) : ((ev).obj (op X)).Linear Habiro :=
    ⟨fun {_ _} _ _ => rfl⟩
  have hx := (localized_cone B ((ev).map i.op) P r).mp hi
  have hz := relative_zero B (relative_exact i (mappingCone u) (cone_injective u hp hp)) hx
  have e : ((support i).mapHomologicalComplex upZ).map u =
      r • 𝟙 (((support i).mapHomologicalComplex upZ).obj P) := by
    unfold u
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  have ec : ∀ {C : Cx} (a b : C ⟶ C), a = b → mappingCone a = mappingCone b := by
    intro C a b h
    subst b
    rfl
  unfold scalarCone
  rw [← ec _ _ e]
  exact hz.of_iso (DerivedCategory.Q.mapIso ((L).mapIso
    (mappingCone.mapHomologicalComplexIso u (support i)).symm))

end Localization

section Descent
local notation "Q" => (DerivedCategory.Q (C := ModH))
variable (B : Submonoid S)
local notation "loc" => (ModuleCat.restrictScalars ι ⋙ ModuleCat.localizedModuleFunctor B :
  ModH ⥤ (ModuleCat (Localization B) : Type 1))
local notation "L" => Functor.mapHomologicalComplex (loc) upZ

private theorem excision_reduced {P R : Kx} (u : P ⟶ R)
    (hp : ∀ n, Injective (P.X n)) (hr : ∀ n, Injective (R.X n))
    (hs : ∀ n, Presheaf.IsSheaf (J) (R.X n))
    (s : (J).MayerVietorisSquare) (r : Habiro)
    (hi : ∀ U, IsIso ((derivedReduction r).map ((Q).map
      ((((ev).obj U).mapHomologicalComplex upZ).map u)))) :
    IsIso ((derivedReduction r).map ((Q).map (((excision s).mapHomologicalComplex upZ).app P))) := by
  let F := (Q) ⋙ derivedReduction r
  have h {U V : ConnOpens Y} (i : V ⟶ U) :
      IsIso (F.map (((support i).mapHomologicalComplex upZ).map u)) :=
    relative_reduction r (relative_exact i P hp) (relative_exact i R hr)
      (relativeMap i u) (hi _) (hi _)
  have := excision_sheaf s R hs
  have := h s.f₂₄
  have := h s.f₁₃
  let t := (excision s).mapHomologicalComplex upZ
  change IsIso (F.map (t.app P))
  rw [← isIso_comp_right_iff _ (F.map (((support s.f₁₃).mapHomologicalComplex upZ).map u)),
    ← F.map_comp, ← t.naturality, F.map_comp]
  infer_instance

-- First test the comparison modulo each prime-power factor. For
-- each remaining cyclotomic test, localization loses no information
-- because the comparison cone already vanishes modulo those factors.
private theorem excision_complete (f : Cx) (g : Cx) (u : f ⟶ g)
    (hf : IsCyclotomicallyComplete ((Q).obj f)) (hg : IsCyclotomicallyComplete ((Q).obj g))
    (hr : ∀ s ∈ B, IsSMulRegular Habiro (ι s))
    (hi : ∀ s ∈ B, IsIso ((derivedReduction (ι s)).map ((Q).map u)))
    (hh : h ∈ B)
    (hm : ∀ n, 1 < n → QuasiIso ((L).map (scalarConeMap (ι (cycl n)) u)))
    (detectCone : ∀ r {K T : Cx} (v : K ⟶ T), QuasiIso (scalarConeMap r v) →
      IsIso ((derivedReduction r).map ((Q).map v)))
    (reduceCone : ∀ {K T : Cx} (v : K ⟶ T) t r,
      IsIso ((derivedReduction r).map ((Q).map v)) →
      IsIso ((derivedReduction r).map ((Q).map (scalarConeMap t v)))) : QuasiIso u := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  apply iso_of_complete hf hg
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle ((Q).map u)
  intro k
  apply (isIso_derivedReduction_map_iff hd (a_isRegular k).left).mpr
  refine invertible_a W (fun {t} ht => ?_) k
  apply (isIso_derivedReduction_map_iff hd (isRegular_of_isTaylorOrCyclotomic ht).left).mp
  rcases ht with ht | ⟨n, hn, rfl⟩
  · rw [ht]
    exact hi _ hh
  · exact detectCone _ u (local_test B _ hr (fun s hs => reduceCone u _ _ (hi s hs)) (hm n hn))

/-- Paper: Complete Theorem I.2.3.2.1, p. 64. Compare an injective presheaf resolution
with an injective sheaf resolution. Test the kernel of restriction on a two-open cover
first modulo the designated scalars and then on the locus where all of them are units.
The latter test requires only that restrictions there become isomorphisms modulo each Φₙ. -/
public theorem of_reductions
    {P R : Kx} (u : P ⟶ R)
    (hp : ∀ n, Injective (P.X n)) (hr : ∀ n, Injective (R.X n))
    (bp : ∃ b : ℤ, ∀ n < b, IsZero (P.X n)) (br : ∃ b : ℤ, ∀ n < b, IsZero (R.X n))
    (hs : ∀ n, Presheaf.IsSheaf (J) (R.X n))
    (hu : QuasiIso (((presheafToSheaf (J) ModH).mapHomologicalComplex upZ).map u))
    (hc : ∀ U, IsCyclotomicallyComplete ((Q).obj (P.asFunctor.obj U)))
    (hreg : ∀ s ∈ B, IsSMulRegular Habiro (ι s)) (hh : h ∈ B)
    (hi : ∀ s ∈ B, ∀ U, IsIso ((derivedReduction (ι s)).map ((Q).map
      ((((ev).obj U).mapHomologicalComplex upZ).map u))))
    (hm : ∀ n, 1 < n → ∀ {U V : ConnOpens Y} (i : V ⟶ U),
      QuasiIso ((L).map (scalarConeMap (ι (cycl n)) (P.asFunctor.map i.op))))
    (detectCone : ∀ r {K T : Cx} (v : K ⟶ T), QuasiIso (scalarConeMap r v) →
      IsIso ((derivedReduction r).map ((Q).map v)))
    (reduceCone : ∀ {K T : Cx} (v : K ⟶ T) t r,
      IsIso ((derivedReduction r).map ((Q).map v)) →
      IsIso ((derivedReduction r).map ((Q).map (scalarConeMap t v)))) : QuasiIso u := by
  apply (Masullo.Roos.quasiIso_iff_acyclic_mappingCone _).mpr
  apply acyclic _ (cone_injective u hp hr)
  · intro s
    apply cone_quasiIso (excision s) u _ (by have := excision_sheaf s R hs; infer_instance)
    have complete {U V : ConnOpens Y} (i : V ⟶ U) :
        IsCyclotomicallyComplete ((Q).obj (((support i).mapHomologicalComplex upZ).obj P)) :=
      complete_relative (relative_exact i P hp) (hc _) (hc _)
    refine excision_complete B _ _ _ (complete _) (complete _) hreg
      (fun t ht => excision_reduced u hp hr hs s _ (hi t ht)) hh ?_ detectCone reduceCone
    intro n hn
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact IsZero.isIso (relative_localized B _ P hp _ (hm n hn s.f₂₄))
      (relative_localized B _ P hp _ (hm n hn s.f₁₃)) _
  · obtain ⟨b, hb⟩ := bp
    obtain ⟨c, h'⟩ := br
    exact ⟨min (b - 1) c, fun n hn => (mappingCone.isZero_X_iff _ n).mpr
      ⟨hb _ (by omega), h' _ (by omega)⟩⟩
  · intro n
    let A := presheafToSheaf (J) ModH
    have ha := (Masullo.Roos.quasiIso_iff_acyclic_mappingCone _).mp hu
    have he : ((A.mapHomologicalComplex upZ).obj (mappingCone u)).ExactAt n :=
      (ha n).of_iso (mappingCone.mapHomologicalComplexIso u A).symm
    exact he.isZero_homology.of_iso (((mappingCone u).sc n).mapHomologyIso A).symm

end Descent

end Masullo.Complete.Globalisation.ConnectedDescent
