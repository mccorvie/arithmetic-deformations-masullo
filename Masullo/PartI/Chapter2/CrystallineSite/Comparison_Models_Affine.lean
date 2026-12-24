module

public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models_Affine_Imports

/-!
# Excision with the empty affine retained (Complete I.2.3.2.1, p. 64)

Adapt the kernel-of-restriction argument of Globalisation.Topologies_Connected
to all affine opens. The target complex only needs surjective restrictions
and descent for pairs. Its local comparison must hold even on the empty open.
The prime-power test uses a separate étale resolution. In the other test
the mixed-order restriction equivalence also applies to the empty intersection.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.Comparison.OpenDescent
open Masullo.Complete.Globalisation
open Replacement (asComplex)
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

private theorem ore (Y : SmSch) : GrothendieckTopology.RightOreCondition (AffOpens Y) := by
  intro X U V i j
  let T : AffOpens Y := ⟨⊥, isAffineOpen_bot _⟩
  exact ⟨T, homOfLE (show T.1 ≤ U.1 from bot_le),
    homOfLE (show T.1 ≤ V.1 from bot_le), Subsingleton.elim _ _⟩

/-- Zariski covers of affine opens with at least one member, even over the empty open. -/
public def topology (Y : SmSch) : GrothendieckTopology (AffOpens Y) :=
  sInf {zariski Y, GrothendieckTopology.atomic (ore Y)}

/-- A covering sieve contains an arrow and covers every point. -/
public theorem mem_topology {U : AffOpens Y} (s : Sieve U) :
    s ∈ topology Y U ↔ (∃ (V : AffOpens Y) (i : V ⟶ U), s i) ∧
      ∀ x ∈ U.1, ∃ (V : AffOpens Y) (i : V ⟶ U), s i ∧ x ∈ V.1 := by
  rw [topology, GrothendieckTopology.mem_sInf]
  constructor
  · exact fun h => ⟨h _ (Set.mem_insert_of_mem _ rfl), h _ (Set.mem_insert _ _)⟩
  · rintro ⟨ha, hz⟩ _ (rfl | h)
    · exact hz
    · rw [Set.mem_singleton_iff.mp h]
      exact ha

local notation "J₀" => topology Y
local notation "PSh" => ((AffOpens Y)ᵒᵖ ⥤ ModH)

/-- A square of two affine opens, their affine intersection and their union. -/
@[expose] public def Pair (s : Square (AffOpens Y)) : Prop :=
  s.X₁.1 = s.X₂.1 ⊓ s.X₃.1 ∧ s.X₄.1 ≤ s.X₂.1 ⊔ s.X₃.1

private def Separated (H : PSh) : Prop :=
  ∀ (s : Square (AffOpens Y)), Pair s → ∀ x : H.obj (op s.X₄),
    H.map s.f₂₄.op x = 0 → H.map s.f₃₄.op x = 0 → x = 0

private theorem separated_on_pair (H : PSh) (hH : Separated H) (W : AffOpens Y)
    (A B : Y.obj.Opens) (hA : IsAffineOpen A) (hB : IsAffineOpen B)
    (hAB : IsAffineOpen (A ⊓ B)) (ha : A ≤ W.1) (hb : B ≤ W.1) (hc : W.1 ≤ A ⊔ B)
    (x : H.obj (op W))
    (hx : ∀ (V : AffOpens Y) (f : V ⟶ W), V.1 ≤ A ∨ V.1 ≤ B → H.map f.op x = 0) :
    x = 0 := by
  let V : AffOpens Y := ⟨A, hA⟩
  let Z : AffOpens Y := ⟨B, hB⟩
  let T : AffOpens Y := ⟨A ⊓ B, hAB⟩
  let s : Square (AffOpens Y) := {
    X₁ := T, X₂ := V, X₃ := Z, X₄ := W
    f₁₂ := homOfLE (inf_le_left : A ⊓ B ≤ A), f₁₃ := homOfLE (inf_le_right : A ⊓ B ≤ B)
    f₂₄ := homOfLE ha, f₃₄ := homOfLE hb
    fac := Subsingleton.elim _ _ }
  exact hH s ⟨rfl, hc⟩ x (hx V _ (.inl le_rfl)) (hx Z _ (.inr le_rfl))

private theorem affine_inf_basic {U W : AffOpens Y} (h : W.1 ≤ U.1) (r : Γ(Y.obj, U.1)) :
    IsAffineOpen (W.1 ⊓ Y.obj.basicOpen r) := by
  rw [← Y.obj.basicOpen_res r (homOfLE h).op]
  exact W.2.basicOpen _

-- Include vanishing over the empty open as the constant term of the ideal.
private def vanishing (H : PSh) (hH : Separated H) {U : AffOpens Y}
    (x : H.obj (op U))
    (h0 : ∀ (V : AffOpens Y) (i : V ⟶ U), V.1 ≤ ⊥ → H.map i.op x = 0) :
    Ideal Γ(Y.obj, U.1) where
  carrier := {r | ∀ (V : AffOpens Y) (i : V ⟶ U), V.1 ≤ Y.obj.basicOpen r → H.map i.op x = 0}
  zero_mem' := by
    intro V i h
    rw [Scheme.basicOpen_zero] at h
    exact h0 V i h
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
    (hz : IsZero ((presheafToSheaf (J₀) ModH).obj H)) : IsZero H := by
  rw [Functor.isZero_iff]
  intro X
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices ∀ x : H.obj X, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  have he : (toSheafify (J₀) H).app X x = (toSheafify (J₀) H).app X 0 := by
    have h := (sheafToPresheaf (J₀) ModH).map_isZero hz
    exact (ModuleCat.isZero_iff_subsingleton.mp (h.obj X)).elim _ _
  have hc := Presheaf.equalizerSieve_mem (J₀) (toSheafify (J₀) H) x 0 he
  obtain ⟨⟨T, g, hg⟩, hc'⟩ := (mem_topology _).mp hc
  let U := X.unop
  have h0 (V : AffOpens Y) (i : V ⟶ U) (hv : V.1 ≤ ⊥) : H.map i.op x = 0 := by
    let j : V ⟶ T := homOfLE (hv.trans bot_le)
    have e : H.map g.op x = H.map g.op 0 := hg
    rw [Subsingleton.elim i (j ≫ g), op_comp, H.map_comp, ModuleCat.comp_apply, e,
      map_zero, map_zero]
  let I := vanishing H hH (U := U) x h0
  have hI : I = ⊤ := by
    rw [← Ideal.span_eq I, ← U.2.self_le_iSup_basicOpen_iff]
    intro y hy
    obtain ⟨W, i, hi, hyW⟩ := hc' y hy
    obtain ⟨r, hr, hyr⟩ := U.2.exists_basicOpen_le ⟨y, hyW⟩ hy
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
local notation "ev" => evaluation (AffOpens Y)ᵒᵖ ModH

section Supports
variable {U V : AffOpens Y} (i : V ⟶ U)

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

/-- Injectivity of a module presheaf makes restriction along a mono surjective. -/
public theorem injective_epi {B : Type} [SmallCategory B] {U V : B} (i : V ⟶ U) [Mono i]
    (F : Bᵒᵖ ⥤ ModH) (h : Injective F) : Epi (F.map i.op) := by
  let L := (Functor.whiskeringRight Bᵒᵖ _ _).obj (ModuleCat.free Habiro)
  let a := (ModuleCat.adj Habiro).whiskerRight Bᵒᵖ
  have hm : Mono (L.map (yoneda.map i)) := by
    have hh (j : Bᵒᵖ) : Mono ((L.map (yoneda.map i)).app j) :=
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

private def Flasque (A : PSh) : Prop :=
  ∀ ⦃U V : AffOpens Y⦄ (i : V ⟶ U), Epi (A.map i.op)

private theorem relative_exact (P : Kx) (h : ∀ n, Flasque (P.X n)) :
    (relative i P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact ((P.X n).map i.op))
    (inferInstanceAs (Mono (kernel.ι ((P.X n).map i.op)))) (h n i)

private def relativeMap {P R : Kx} (u : P ⟶ R) : relative i P ⟶ relative i R where
  τ₁ := ((support i).mapHomologicalComplex upZ).map u
  τ₂ := (((ev).obj (op U)).mapHomologicalComplex upZ).map u
  τ₃ := (((ev).obj (op V)).mapHomologicalComplex upZ).map u
  comm₁₂ := ((inclusion i).mapHomologicalComplex upZ).naturality u
  comm₂₃ := (((ev).map i.op).mapHomologicalComplex upZ).naturality u

end Supports

section Squares

variable (s : Square (AffOpens Y))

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

private theorem excision_sheaf (P : Kx)
    (h : ∀ n, (s.op.map (P.X n)).IsPullback) :
    IsIso ((excision s).mapHomologicalComplex upZ |>.app P) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  exact isIso_kernel_map_of_isPullback (h n)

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

private theorem detect (P : Kx) (h : ∀ n, Flasque (P.X n))
    (he : ∀ s : Square (AffOpens Y), Pair s → QuasiIso (((excision s).mapHomologicalComplex upZ).app P))
    (n : ℤ) (hn : IsZero (P.homology (n - 1))) :
    Separated (P.asFunctor ⋙ HomologicalComplex.homologyFunctor ModH upZ n) := by
  intro s hs x hx hy
  have hz : IsZero ((relative s.f₁₃ P).X₃.homology (n - 1)) :=
    (hn.obj (op s.X₁)).of_iso ((P.sc (n - 1)).mapHomologyIso ((ev).obj (op s.X₁)))
  exact detect_exact (relative_exact _ P h) (relative_exact _ P h) (squareMap s P)
    (he s hs) n hz x hx hy

-- If lower cohomology has vanished then excision makes degree n
-- separated on pairs. Sheafification now detects its vanishing.
private theorem acyclic (P : Kx) (h : ∀ n, Flasque (P.X n))
    (he : ∀ s : Square (AffOpens Y), Pair s → QuasiIso (((excision s).mapHomologicalComplex upZ).app P))
    (hb : ∃ b : ℤ, ∀ n < b, IsZero (P.X n))
    (hz : ∀ n, IsZero ((presheafToSheaf (J₀) ModH).obj (P.homology n))) :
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
        ((hz n).of_iso ((presheafToSheaf (J₀) ModH).mapIso e))).of_iso e.symm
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

private theorem flasque_of_iso {A B : PSh} (e : A ≅ B) (h : Flasque B) : Flasque A := by
  intro U V i
  have := h i
  rw [← epi_comp_iff_of_isIso _ (e.hom.app (op V)), e.hom.naturality]
  infer_instance

private theorem flasque_biprod {A B : PSh} (ha : Flasque A) (hb : Flasque B) :
    Flasque (A ⊞ B) := by
  intro U V i
  have := ha i
  have := hb i
  have (T : (AffOpens Y)ᵒᵖ) := preservesBinaryBiproducts_of_preservesBinaryProducts ((ev).obj T)
  let e (T : AffOpens Y) := ((ev).obj (op T)).mapBiprod A B
  have h : (A ⊞ B).map i.op ≫ (e V).hom =
      (e U).hom ≫ biprod.map (A.map i.op) (B.map i.op) := by
    apply biprod.hom_ext
    · simp only [e, Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst]
      erw [biprod.map_fst, biprod.lift_fst_assoc]
      exact (biprod.fst : A ⊞ B ⟶ A).naturality i.op
    · simp only [e, Functor.mapBiprod_hom, Category.assoc, biprod.lift_snd]
      erw [biprod.map_snd, biprod.lift_snd_assoc]
      exact (biprod.snd : A ⊞ B ⟶ B).naturality i.op
  rw [← epi_comp_iff_of_isIso _ (e V).hom, h]
  infer_instance

private theorem cone_flasque {P R : Kx} (u : P ⟶ R) (hp : ∀ i, Flasque (P.X i))
    (hr : ∀ i, Flasque (R.X i)) (i : ℤ) : Flasque ((mappingCone u).X i) :=
  flasque_of_iso (homotopyCofiber.XIsoBiprod u i (i+1) rfl) (flasque_biprod (hp _) (hr _))

end Cone

section ScalarTests

local notation "Q₀" => (DerivedCategory.Q (C := ModH))

private theorem complete_relative {A : ShortComplex Cx} (hA : A.ShortExact)
    (h₂ : IsCyclotomicallyComplete ((Q₀).obj A.X₂))
    (h₃ : IsCyclotomicallyComplete ((Q₀).obj A.X₃)) :
    IsCyclotomicallyComplete ((Q₀).obj A.X₁) := by
  intro W hw f
  let F := CategoryTheory.shiftFunctor D (1 : ℤ)
  have hs (n : ℕ) : IsIso (ι (a n) • 𝟙 (F.obj W)) := by
    rw [← F.map_id, ← Functor.map_smul]
    infer_instance
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ (DerivedCategory.triangleOfSES_distinguished hA)
    (F.map f) (by
      change _ ≫ F.map ((Q₀).map A.f) = 0
      rw [← F.map_comp, h₂ W hw (f ≫ (Q₀).map A.f), F.map_zero])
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
    (hi : ∀ s ∈ B, IsIso ((derivedReduction (ι s)).map ((Q₀).map f)))
    (hl : QuasiIso ((L).map f)) : QuasiIso f := by
  have h := (Masullo.Roos.quasiIso_iff_acyclic_mappingCone _).mp hl
  have hd := DerivedCategory.mappingCone_triangle_distinguished f
  have hinv (s : S) (hs : s ∈ B) : IsIso (ι s • 𝟙 ((Q₀).obj (mappingCone f))) :=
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
    (h₂ : IsIso ((derivedReduction r).map ((Q₀).map u.τ₂)))
    (h₃ : IsIso ((derivedReduction r).map ((Q₀).map u.τ₃))) :
    IsIso ((derivedReduction r).map ((Q₀).map u.τ₁)) := by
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
local notation "Q₀" => (DerivedCategory.Q (C := ModH))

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

private theorem relative_localized {U V : AffOpens Y} (i : V ⟶ U) (P : Kx)
    (hp : ∀ n, Flasque (P.X n)) (r : Habiro)
    (hi : QuasiIso ((L).map (scalarConeMap r (P.asFunctor.map i.op)))) :
    IsZero (DerivedCategory.Q.obj ((L).obj
      (scalarCone r (((support i).mapHomologicalComplex upZ).obj P)))) := by
  let u := r • 𝟙 P
  have evlin (X : AffOpens Y) : ((ev).obj (op X)).Linear Habiro :=
    ⟨fun {_ _} _ _ => rfl⟩
  have hx := (localized_cone B ((ev).map i.op) P r).mp hi
  have hz := relative_zero B (relative_exact i (mappingCone u) (cone_flasque u hp hp)) hx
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
local notation "Q₀" => (DerivedCategory.Q (C := ModH))
variable (B : Submonoid S)
local notation "loc" => (ModuleCat.restrictScalars ι ⋙ ModuleCat.localizedModuleFunctor B :
  ModH ⥤ (ModuleCat (Localization B) : Type 1))
local notation "L" => Functor.mapHomologicalComplex (loc) upZ

private theorem excision_reduced {P R : Kx} (u : P ⟶ R)
    (hp : ∀ n, Flasque (P.X n)) (hr : ∀ n, Flasque (R.X n))
    (s : Square (AffOpens Y))
    (hs : ∀ n, (s.op.map (R.X n)).IsPullback)
    (r : Habiro)
    (hi : ∀ U, IsIso ((derivedReduction r).map ((Q₀).map
      ((((ev).obj U).mapHomologicalComplex upZ).map u)))) :
    IsIso ((derivedReduction r).map ((Q₀).map (((excision s).mapHomologicalComplex upZ).app P))) := by
  let F := (Q₀) ⋙ derivedReduction r
  have h {U V : AffOpens Y} (i : V ⟶ U) :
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
    (hf : IsCyclotomicallyComplete ((Q₀).obj f)) (hg : IsCyclotomicallyComplete ((Q₀).obj g))
    (hr : ∀ s ∈ B, IsSMulRegular Habiro (ι s))
    (hi : ∀ s ∈ B, IsIso ((derivedReduction (ι s)).map ((Q₀).map u)))
    (hh : h ∈ B)
    (hm : ∀ n, 1 < n → QuasiIso ((L).map (scalarConeMap (ι (cycl n)) u)))
    (detectCone : ∀ r {K T : Cx} (v : K ⟶ T), QuasiIso (scalarConeMap r v) →
      IsIso ((derivedReduction r).map ((Q₀).map v)))
    (reduceCone : ∀ {K T : Cx} (v : K ⟶ T) t r,
      IsIso ((derivedReduction r).map ((Q₀).map v)) →
      IsIso ((derivedReduction r).map ((Q₀).map (scalarConeMap t v)))) : QuasiIso u := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  apply iso_of_complete hf hg
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle ((Q₀).map u)
  intro k
  apply (isIso_derivedReduction_map_iff hd (a_isRegular k).left).mpr
  refine invertible_a W (fun {t} ht => ?_) k
  apply (isIso_derivedReduction_map_iff hd (isRegular_of_isTaylorOrCyclotomic ht).left).mp
  rcases ht with ht | ⟨n, hn, rfl⟩
  · rw [ht]
    exact hi _ hh
  · exact detectCone _ u (local_test B _ hr (fun s hs => reduceCone u _ _ (hi s hs)) (hm n hn))
end Descent

section Etale
-- Restrict injectives as in Globalisation.ThreeValues. The comparison
-- with an étale model is used only on prime-power reductions.
private def affineOpens (Y : SmSch) : AffOpens Y ⥤ Y.obj.Opens where
  obj U := U.1
  map f := homOfLE (leOfHom f)

private def affineOpensFullyFaithful (Y : SmSch) : (affineOpens Y).FullyFaithful where
  preimage f := homOfLE (leOfHom f)

private theorem affineOpensCoverDense (Y : SmSch) :
    (affineOpens Y).IsCoverDense (Opens.grothendieckTopology Y.obj) where
  is_cover U x hx := by
    obtain ⟨V, hV, hxV, hVU⟩ := affine_isOpenBasis Y x U hx
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, Category.id_comp _⟩, hxV⟩

private def chartComparison (Y : SmSch) :
    openChart Y ⋙ Scheme.AffineEtale.Spec Y.obj ≅ affineOpens Y ⋙ opensToEtale Y.obj :=
  NatIso.ofComponents (fun U =>
    { hom := MorphismProperty.Over.homMk U.2.isoSpec.inv (U.2.isoSpec_inv_ι) trivial
      inv := MorphismProperty.Over.homMk U.2.isoSpec.hom U.2.isoSpec_hom_fromSpec trivial
      hom_inv_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.inv_hom_id
      inv_hom_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.hom_inv_id }) (fun {_ V} _ =>
    @Subsingleton.elim _ (subsingleton_hom_opensToEtale _ (V : AffOpens Y).1) _ _)

private theorem zariskiInduced (Y : SmSch) :
    zariski Y = (affineOpens Y).inducedTopology (Opens.grothendieckTopology Y.obj) := by
  let := (affineOpensFullyFaithful Y).full
  let := (affineOpensFullyFaithful Y).faithful
  let := affineOpensCoverDense Y
  ext U sieve
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  constructor
  · intro h x hx
    obtain ⟨V, f, hf, hxV⟩ := h x hx
    exact ⟨V.1, (affineOpens Y).map f, Sieve.image_mem_functorPushforward _ sieve hf, hxV⟩
  · intro h x hx
    obtain ⟨V, f, ⟨W, g, k, hk, rfl⟩, hxV⟩ := h x hx
    exact ⟨W, g, hk, (leOfHom k) hxV⟩

private theorem restrictSheafInjective (Y : SmSch)
    (E : Sheaf (Scheme.AffineEtale.topology Y.obj) ModH) (hE : Injective E) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((openChart Y).op ⋙ E.obj),
      Injective (⟨(openChart Y).op ⋙ E.obj, h⟩ : Sheaf (zariski Y) ModH) := by
  rw [zariskiInduced]
  let := (affineOpensFullyFaithful Y).full
  let := (affineOpensFullyFaithful Y).faithful
  let := affineOpensCoverDense Y
  let O := Opens.grothendieckTopology Y.obj
  let J := (affineOpens Y).inducedTopology O
  let s := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let z := (affineOpens Y).sheafInducedTopologyEquivOfIsCoverDense O ModH
  let u := opensToEtale Y.obj
  let P := u.sheafPushforwardContinuous ModH O Y.obj.smallEtaleTopology
  let L := Functor.sheafPullbackConstruction.sheafPullback u ModH O Y.obj.smallEtaleTopology
  let adj : L ⊣ P := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
  let : PreservesFiniteLimits (u.op.lan : (_ ⥤ ModH) ⥤ (_ ⥤ ModH)) :=
    Stacks.Topology.lan_preservesFiniteLimits_of_flat u (fun W => by
      have : IsFiltered (CostructuredArrow u.op W) :=
        IsFiltered.of_equivalence (structuredArrowOpEquivalence u (unop W))
      infer_instance)
  let : PreservesFiniteLimits L := by
    change PreservesFiniteLimits (sheafToPresheaf O ModH ⋙ u.op.lan ⋙
      presheafToSheaf Y.obj.smallEtaleTopology ModH)
    infer_instance
  let F := s.functor.obj E
  have hF := s.functor.injective_obj_of_injective hE
  have hP := adj.map_injective F hF
  have hZ := z.inverse.injective_obj_of_injective hP
  let e₁ : (Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj ≅ E.obj :=
    (sheafToPresheaf _ _).mapIso (s.unitIso.app E).symm
  let e₂ : (openChart Y).op ⋙ ((Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj) ≅
      (z.inverse.obj (P.obj F)).obj :=
    Functor.isoWhiskerRight (NatIso.op (chartComparison Y)).symm F.obj
  let e := e₂.symm ≪≫ Functor.isoWhiskerLeft (openChart Y).op e₁
  let h := (Presheaf.isSheaf_of_iso_iff (J := J) e).1 (z.inverse.obj (P.obj F)).property
  refine ⟨h, ?_⟩
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf J ModH).preimageIso
    (X := z.inverse.obj (P.obj F)) (Y := (⟨_, h⟩ : Sheaf J ModH)) e) hZ

end Etale

section
variable {C : Type*} [Category.{0} C]

/-- Compare the two ways of computing homology in a diagram. -/
private def diagramHomologyIso (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH upZ n) ≅
      (asComplex.obj F).homology n :=
  NatIso.ofComponents
    (fun U => ((asComplex.obj F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (asComplex.obj F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem localQuasiIso_iff_sheafify (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex upZ).map
        (asComplex.map f)) := by
  simp only [IsLocalQuasiIso]
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH upZ n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) upZ n
  let φ := sc.map (asComplex.map f)
  have hn : (Functor.whiskerRight f H) ≫ (diagramHomologyIso G n).hom =
      (diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  rw [← isIso_comp_right_iff _ (a.map (diagramHomologyIso G n).hom),
    ← a.map_comp, hn, a.map_comp, isIso_comp_left_iff,
    ← isIso_comp_right_iff (ShortComplex.homologyMap (a.mapShortComplex.map φ))
      (((asComplex.obj G).sc n).mapHomologyIso a).hom,
    ShortComplex.mapHomologyIso_hom_naturality, isIso_comp_left_iff]

end

/-- Once the scalar acts by zero, the inclusion into its cone is monic and the projection
is epic. An isomorphism on cones therefore detects both properties of the reduced map. -/
private theorem reducedTriangle_cancel {T T' : Triangle D} (u : T ⟶ T')
    (hT : T ∈ distTriang D) (hT' : T' ∈ distTriang D)
    (hz : T.mor₁ = 0) (hz' : T'.mor₁ = 0) (hu : IsIso u.hom₃) :
    Mono u.hom₂ ∧ Epi u.hom₁ := by
  have := T.mono₂ hT hz
  have := T'.epi₃ hT' hz'
  exact ⟨mono_of_mono_fac u.comm₂.symm,
    (CategoryTheory.shiftFunctor D (1 : ℤ)).epi_of_epi_map (epi_of_epi_fac u.comm₃)⟩

private theorem scalarCone_detects_reduction (r : Habiro) {K L : Cx} (f : K ⟶ L)
    (hf : QuasiIso (scalarConeMap r f)) :
    IsIso ((derivedReduction r).map (DerivedCategory.Q.map f)) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor ModH 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let R := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  let Q := DerivedCategory.Q (C := ModH)
  have e : (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let u := Q.mapTriangle.map (mappingCone.triangleMap _ _ _ _ e)
  have hzero (X : Cx) : R.map (Q.map (r • 𝟙 X)) = 0 := by
    rw [Functor.map_smul, Q.map_id]
    exact derivedReduction_map_scalar r _
  have hi : IsIso (Q.map (scalarConeMap r f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  obtain ⟨hm, he⟩ := reducedTriangle_cancel (R.mapTriangle.map u)
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
    (hzero K) (hzero L) (R.map_isIso (Q.map (scalarConeMap r f)))
  have : Mono (R.map (Q.map f)) := hm
  have : Epi (R.map (Q.map f)) := he
  exact isIso_of_mono_of_epi (R.map (Q.map f))

private theorem reduction_scalarCone {P Q : Cx} (f : P ⟶ Q) (t r : Habiro)
    (hf : IsIso ((derivedReduction r).map (DerivedCategory.Q.map f))) :
    IsIso ((derivedReduction r).map (DerivedCategory.Q.map (scalarConeMap t f))) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor ModH 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let R := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  have e : (t • 𝟙 P) ≫ f = f ≫ (t • 𝟙 Q) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let u := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap _ _ _ _ e)
  exact isIso₃_of_isIso₁₂ (R.mapTriangle.map u)
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _)) hf hf

local notation "Q₀" => (DerivedCategory.Q (C := ModH))
local notation "L₀" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars ι ⋙
  ModuleCat.localizedModuleFunctor primePowerScalars :
  ModH ⥤ (ModuleCat (Localization primePowerScalars) : Type 1)) upZ

private theorem pair_pullback (s : Square (AffOpens Y)) (hs : Pair s) (H : PSh)
    (hh : Presheaf.IsSheaf (zariski Y) H) : (s.op.map H).IsPullback := by
  have hp : s.IsPullback := by
    refine IsPullback.mk' s.fac (fun _ _ _ _ _ => Subsingleton.elim _ _) ?_
    intro T i j _
    have ht : T.1 ≤ s.X₁.1 := by
      rw [hs.1]
      exact le_inf (leOfHom i) (leOfHom j)
    exact ⟨homOfLE ht, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hc : Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ zariski Y s.X₄ := by
    intro y hy
    rcases (show y ∈ s.X₂.1 ∨ y ∈ s.X₃.1 from hs.2 hy) with h | h
    · exact ⟨_, s.f₂₄, Sieve.ofArrows_mk _ _ WalkingPair.left, h⟩
    · exact ⟨_, s.f₃₄, Sieve.ofArrows_mk _ _ WalkingPair.right, h⟩
  exact (GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback s hp hc).sheafCondition_of_sheaf
    ⟨H, hh⟩

section Tests
private def atOpen {P : Kx} (i : asComplex.obj (openRule Y) ⟶ P) :
    openRule Y ⟶ P.asFunctor :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex.map i

-- After prime-power reduction the affine comparison with an étale
-- resolution is invertible at every open. Its restriction satisfies
-- excision by the ordinary sheaf condition.
private theorem prime_test {P : Kx} (i : asComplex.obj (openRule Y) ⟶ P)
    (hi : QuasiIso i) (hp : ∀ n, Flasque (P.X n))
    (s : Square (AffOpens Y)) (hs : Pair s) (r : S) (hr : r ∈ primePowerScalars) :
    IsIso ((derivedReduction (ι r)).map
      ((Q₀).map (((excision s).mapHomologicalComplex upZ).app P))) := by
  obtain ⟨T⟩ := exists_threeValues Y
  let E := (openChart Y).op ⋙ T.et.val
  let η : openRule Y ⟶ E := Functor.whiskerLeft (openChart Y).op T.et.unit
  have hE (n : ℤ) : ∃ h : Presheaf.IsSheaf (zariski Y) (termPresheaf E n),
      Injective (⟨_, h⟩ : Sheaf (zariski Y) ModH) :=
    restrictSheafInjective Y ⟨_, T.et.isSheaf n⟩ (T.et.injective n)
  have hj (n : ℤ) : Injective (termPresheaf E n) :=
    (sheafificationAdjunction (zariski Y) ModH).map_injective ⟨_, (hE n).choose⟩ (hE n).choose_spec
  obtain ⟨b, hb⟩ := T.et.bounded
  have := Replacement.kInjective E b (fun n hn V => hb n hn ((openChart Y).op.obj V)) hj
  obtain ⟨v, ⟨h⟩⟩ := (IsKInjective.exists_factorization_of_quasiIso i (asComplex.map η)).1
  refine excision_reduced v hp (fun n _ _ f => injective_epi f _ (hj n)) s
    (fun n => pair_pullback s hs _ (hE n).choose) _ ?_
  intro V
  let e := ((ev).obj V).mapHomologicalComplex upZ
  have he := DerivedCategory.Q_map_eq_of_homotopy ModH (((ev).obj V).mapHomotopy h)
  rw [Functor.map_comp, DerivedCategory.Q.map_comp] at he
  have hv : QuasiIso (e.map i) := (HomologicalComplex.quasiIso_iff_evaluation i).mp hi V
  have : IsIso ((Q₀).map (e.map i)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hv
  let L := derivedReduction (ι r)
  have : IsIso (L.map ((Q₀).map (e.map i))) := L.map_isIso _
  apply (isIso_comp_left_iff (L.map ((Q₀).map (e.map i))) (L.map ((Q₀).map (e.map v)))).mp
  erw [← L.map_comp, he]
  exact affine_unit_reduction hr T.et ((openChart Y).op.obj V)

-- After inverting the prime-power factors, mixed-order restriction
-- maps are equivalences even when the smaller open is empty.
private theorem mixed_test {P : Kx} (i : asComplex.obj (openRule Y) ⟶ P)
    (hi : QuasiIso i) (n : ℕ) (hn : 1 < n)
    {U V : AffOpens Y} (f : V ⟶ U) :
    QuasiIso ((L₀).map (scalarConeMap (ι (cycl n)) (P.asFunctor.map f.op))) := by
  let t := ι (cycl n)
  let T := scalarConeFunctor t ⋙ (L₀)
  have hu (W) : QuasiIso (T.map ((atOpen i).app W)) := by
    have : IsIso ((Q₀).map ((atOpen i).app W)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        ((HomologicalComplex.quasiIso_iff_evaluation i).mp hi W)
    have : QuasiIso (scalarConeMap t ((atOpen i).app W)) :=
      AffineDescent.scalarCone_of_reduction
        (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)).left.isSMulRegular _
        (Functor.map_isIso _ _)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology
      (scalarConeMap t ((atOpen i).app W))
      (ModuleCat.restrictScalars ι ⋙ ModuleCat.localizedModuleFunctor primePowerScalars)
  have h : QuasiIso (T.map ((openRule Y).map f.op)) :=
    Mixed.restriction primePowerScalars (fun _ _ hp ha => cycl_mem_primePowerScalars hp ha)
      hn ((Descent.chartRings Y).map ((openChart Y).op.map f.op))
  change QuasiIso (T.map (P.asFunctor.map f.op))
  rw [← quasiIso_iff_comp_left (T.map ((atOpen i).app (op U))), ← T.map_comp,
    ← (atOpen i).naturality, T.map_comp]
  exact (quasiIso_iff_comp_left _ _ (hφ := h)).mpr (hu _)

private theorem excision_affine {P : Kx} (i : asComplex.obj (openRule Y) ⟶ P)
    (hi : QuasiIso i) (hp : ∀ n, Flasque (P.X n))
    (s : Square (AffOpens Y)) (hs : Pair s) :
    QuasiIso (((excision s).mapHomologicalComplex upZ).app P) := by
  have hc (U) : IsCyclotomicallyComplete ((Q₀).obj (P.asFunctor.obj U)) := by
    let A := (Descent.chartRings Y).obj ((openChart Y).op.obj U)
    have : IsIso ((Q₀).map ((atOpen i).app U)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        ((HomologicalComplex.quasiIso_iff_evaluation i).mp hi U)
    intro W hw f
    rw [← cancel_mono (inv ((Q₀).map ((atOpen i).app U))), zero_comp]
    exact (habiroCohomologyComplex_isCyclotomicCompletion A).complete W hw _
  have complete {U V : AffOpens Y} (j : V ⟶ U) :
      IsCyclotomicallyComplete ((Q₀).obj (((support j).mapHomologicalComplex upZ).obj P)) :=
    complete_relative (relative_exact j P hp) (hc _) (hc _)
  refine excision_complete primePowerScalars _ _ _ (complete s.f₂₄) (complete s.f₁₃)
    (fun _ ht => primePowerScalars_regular ht) (prime_test i hi hp s hs)
    h_mem_primePowerScalars ?_ scalarCone_detects_reduction reduction_scalarCone
  intro n hn
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact IsZero.isIso
    (relative_localized primePowerScalars s.f₂₄ P hp (ι (cycl n)) (mixed_test i hi n hn s.f₂₄))
    (relative_localized primePowerScalars s.f₁₃ P hp (ι (cycl n)) (mixed_test i hi n hn s.f₁₃)) _

end Tests

private theorem compare_flasque {P R : Kx} (i : asComplex.obj (openRule Y) ⟶ P) (u : P ⟶ R)
    (hi : QuasiIso i)
    (hp : ∀ n, Flasque (P.X n)) (hr : ∀ n, Flasque (R.X n))
    (bp : ∃ b : ℤ, ∀ n < b, IsZero (P.X n)) (br : ∃ b : ℤ, ∀ n < b, IsZero (R.X n))
    (hs : ∀ (s : Square (AffOpens Y)), Pair s → ∀ n, (s.op.map (R.X n)).IsPullback)
    (hu : QuasiIso (((presheafToSheaf (J₀) ModH).mapHomologicalComplex upZ).map u)) :
    QuasiIso u := by
  apply (Masullo.Roos.quasiIso_iff_acyclic_mappingCone _).mpr
  apply acyclic _ (cone_flasque u hp hr)
  · intro s h
    have := excision_sheaf s R (hs s h)
    exact cone_quasiIso (excision s) u (excision_affine i hi hp s h) inferInstance
  · obtain ⟨b, hb⟩ := bp
    obtain ⟨c, h'⟩ := br
    exact ⟨min (b - 1) c, fun n hn => (mappingCone.isZero_X_iff _ n).mpr
      ⟨hb _ (by omega), h' _ (by omega)⟩⟩
  · intro n
    let A := presheafToSheaf (J₀) ModH
    have ha := (Masullo.Roos.quasiIso_iff_acyclic_mappingCone _).mp hu
    have he : ((A.mapHomologicalComplex upZ).obj (mappingCone u)).ExactAt n :=
      (ha n).of_iso (mappingCone.mapHomologicalComplexIso u A).symm
    exact he.isZero_homology.of_iso (((mappingCone u).sc n).mapHomologyIso A).symm

private theorem bound (G : (AffOpens Y)ᵒᵖ ⥤ Cx) (b : ℤ)
    (h : ∀ n < b, ∀ U, IsZero ((G.obj U).X n)) : (asComplex.obj G).IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  exact NatTrans.ext (funext fun U => (IsZero.iff_id_eq_zero _).mp (h n hn U))

/-- Paper: Complete I.2.3.2.1, p. 64.
Reconstruction: excision for the affine rule detects any local comparison to
a bounded-below complex with surjective restrictions and gluing for pairs
of affine opens. Covering families must be nonempty. -/
public theorem of_local {G : (AffOpens Y)ᵒᵖ ⥤ Cx} (u : openRule Y ⟶ G)
    (h : IsLocalQuasiIso (topology Y) u)
    (he : ∀ n, ∀ ⦃U V : AffOpens Y⦄ (i : V ⟶ U), Epi ((termPresheaf G n).map i.op))
    (hs : ∀ (s : Square (AffOpens Y)), Pair s → ∀ n, (s.op.map (termPresheaf G n)).IsPullback)
    (hb : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero ((G.obj U).X n)) (W : (AffOpens Y)ᵒᵖ) :
    QuasiIso (u.app W) := by
  obtain ⟨c, hc⟩ := hb
  let b := min (-2) c
  have hG := bound G b (fun n hn => hc n (lt_of_lt_of_le hn (min_le_right _ _)))
  have hF : (asComplex.obj (openRule Y)).IsStrictlyGE (b + 1) := by
    apply bound
    intro n hn U
    let A := (Descent.chartRings Y).obj ((openChart Y).op.obj U)
    have ha : (habiroCohomologyComplex.obj A).IsStrictlyGE (-1) := by
      simp only [habiroCohomologyComplex, Functor.comp_obj, ComplexShape.Embedding.extendFunctor_obj]
      simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE
        (((totalComplexFunctor habiroData).obj A).extend ComplexShape.embeddingUpNat) 0
    exact (habiroCohomologyComplex.obj A).isZero_of_isStrictlyGE (-1) n (by unfold b at hn; omega)
  obtain ⟨P, hP, i, p, _, hi, hp, hfac⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.cm5a (asComplex.map u) b
  have hfl (n : ℤ) : Flasque (P.X n) := by
    obtain ⟨I, hI, a, ha, ⟨σ⟩⟩ := (Abelian.epiWithInjectiveKernel_iff (p.f n)).mp (hp n)
    exact flasque_of_iso σ.isoBinaryBiproduct
      (flasque_biprod (fun _ _ f => injective_epi f I hI) (he n))
  have hq : QuasiIso p := by
    refine compare_flasque i p hi hfl he ⟨b, fun n hn => P.isZero_of_isStrictlyGE b n hn⟩
      ⟨b, fun n hn => (asComplex.obj G).isZero_of_isStrictlyGE b n hn⟩ hs ?_
    let A := presheafToSheaf (topology Y) ModH
    have := HomologicalComplex.quasiIso_map_of_preservesHomology i A
    rw [← quasiIso_iff_comp_left ((A.mapHomologicalComplex upZ).map i), ← Functor.map_comp, hfac]
    exact (localQuasiIso_iff_sheafify _ _).mp h
  apply (HomologicalComplex.quasiIso_iff_evaluation (asComplex.map u)).mp _ W
  rw [← hfac]
  infer_instance

end Masullo.Complete.CrystallineSite.Comparison.OpenDescent
