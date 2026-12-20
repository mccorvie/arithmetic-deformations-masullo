module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Frames
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Pullback
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Mathlib.RingTheory.Etale.Kaehler
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-!

On the affine Zariski basis the Leibniz rule gives a linear splitting into the
first jet module. The jet module is a sheaf, so the splitting extends uniquely
from the affine opens to all affine étale objects. The same descent argument
applied to the defect of horizontality treats morphisms.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Realization
open AlgebraicGeometry CategoryTheory Opposite
open Masullo.PartII.Chapter2
open scoped AlgebraicGeometry TensorProduct
universe u
section Descent
-- The scalar extension argument in Chapter2/Crystals/CartesianEquivalence.
open ModuleCat
variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

private theorem descent_extend {M M' : PresheafOfModulesOfCommRing.{u} R} (hM : FiniteCartesian R M)
    {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) :
    ∃! χ : M.obj j ⟶ M'.obj j, ∀ x, χ (M.map p x) = M'.map p (ψ x) := by
  let _ := hM.2 p
  have eq (χ : M.obj j ⟶ M'.obj j) : (∀ x, χ (M.map p x) = M'.map p (ψ x)) ↔
      chartPullback R M p ≫ χ =
        (extendScalars (R.map p).hom).map ψ ≫ chartPullback R M' p := by
    constructor
    · intro h
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      have h₁ := chartPullback_one_tmul R M p x
      have h₂ := chartPullback_one_tmul R M' p (ψ x)
      rw [extendRestrictScalarsAdj_unit_app_apply] at h₁ h₂
      exact (congrArg χ h₁).trans ((h x).trans h₂.symm)
    · intro h x
      exact (congrArg χ (chartPullback_one_tmul R M p x).symm).trans
        ((congrArg (fun k => k ((extendRestrictScalarsAdj (R.map p).hom).unit.app _ x)) h).trans
          (chartPullback_one_tmul R M' p (ψ x)))
  refine ⟨inv (chartPullback R M p) ≫ (extendScalars (R.map p).hom).map ψ ≫
    chartPullback R M' p, (eq _).mpr (by rw [IsIso.hom_inv_id_assoc]), fun χ hχ => ?_⟩
  rw [← cancel_epi (chartPullback R M p), IsIso.hom_inv_id_assoc, (eq χ).mp hχ]

variable {X : Scheme.{u}}
local notation "Z" => zariskiToEtale X
local notation "O" => affineEtaleRings X
variable {P Q : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X)}
  {U V W : X.AffineEtale} {B D : X.AffineZariskiSite}

private theorem descent_unique (g h : W ⟶ (Z).obj B) : g = h := by
  have : IsOpenImmersion ((Z).obj B).hom := B.2.isOpenImmersion_fromSpec
  refine MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (Spec.map_injective ((cancel_mono ((Z).obj B).hom).1 ?_)))
  exact (EtaleChart.affineEtale_w g).trans (EtaleChart.affineEtale_w h).symm

private theorem descent_mem (g : W ⟶ (Z).obj B) (x : Spec W.left.unop) :
    W.hom x ∈ B.toOpens := by
  apply B.2.range_fromSpec.le
  exact ⟨Spec.map g.left.unop x,
    congrArg (fun t : Spec W.left.unop ⟶ X => t x) (EtaleChart.affineEtale_w g)⟩

private theorem descent_piece (x : Spec W.left.unop) (hx : W.hom x ∈ B.toOpens) :
    ∃ (V : X.AffineEtale) (i : V ⟶ W), x ∈ Set.range (Spec.map i.left.unop) ∧
      Nonempty (V ⟶ (Z).obj B) := by
  obtain ⟨S, j, hj, hmem, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := W.hom ⁻¹ᵁ B.toOpens) (x := x) hx
  have : Etale W.hom := W.prop
  let V := Scheme.AffineEtale.mk (R := S) (j ≫ W.hom)
  let i : V ⟶ W := MorphismProperty.CostructuredArrow.homMk (op (Spec.preimage j))
    trivial (by change Spec.map (Spec.preimage j) ≫ W.hom = j ≫ W.hom
                rw [Spec.map_preimage])
  have h : Set.range V.hom ⊆ Set.range B.2.fromSpec := by
    rw [B.2.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hsub (Set.mem_range_self y)
  let l := IsOpenImmersion.lift B.2.fromSpec V.hom h
  refine ⟨V, i, ?_, ⟨MorphismProperty.CostructuredArrow.homMk (Spec.preimage l).op trivial
    ((congrArg (· ≫ B.2.fromSpec) (Spec.map_preimage l)).trans
      (IsOpenImmersion.lift_fac _ _ h))⟩⟩
  change x ∈ Set.range (Spec.map (Spec.preimage j))
  rw [Spec.map_preimage]
  exact hmem

private theorem descent_sep (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat)) {x y : Q.obj (op W)}
    (h : ∀ p : Spec W.left.unop, ∃ (V : X.AffineEtale) (i : V ⟶ W),
      Q.map i.op x = Q.map i.op y ∧ p ∈ Set.range (Spec.map i.left.unop)) : x = y := by
  let S : Sieve W :=
    { arrows := fun _ i => Q.map i.op x = Q.map i.op y
      downward_closed := by
        intro V U i hi j
        exact (Q.map_comp_apply i.op j.op x).trans
          ((congrArg (Q.map j.op) hi).trans (Q.map_comp_apply i.op j.op y).symm) }
  have hs := (EtaleChart.mem_affineEtale_topology W S).mpr h
  exact (hQ S hs).isSeparatedFor.ext
    (t₁ := x) (t₂ := y) (fun _ _ hi => hi)

private def descent_compat (i : V ⟶ U) (b : P.obj (op U) ⟶ Q.obj (op U))
    (c : P.obj (op V) ⟶ Q.obj (op V)) : Prop :=
  ∀ x, c (P.map i.op x) = Q.map i.op (b x)

private theorem descent_trans {i : V ⟶ U} {j : W ⟶ V}
    {a : P.obj (op U) ⟶ Q.obj (op U)} {b : P.obj (op V) ⟶ Q.obj (op V)}
    {c : P.obj (op W) ⟶ Q.obj (op W)}
    (ha : descent_compat (P := P) (Q := Q) i a b) (hb : descent_compat (P := P) (Q := Q) j b c) : descent_compat (P := P) (Q := Q) (j ≫ i) a c :=
  fun x => (congrArg c (P.map_comp_apply i.op j.op x)).trans ((hb _).trans
    ((congrArg (Q.map j.op) (ha x)).trans (Q.map_comp_apply i.op j.op (a x)).symm))

local notation "Res" => PresheafOfModules.pushforward₀OfCommRingCat (Z) (O)

private theorem descent_overlap (hP : FiniteCartesian (O) P) (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (b : (Res).obj P ⟶ (Res).obj Q) (g : W ⟶ (Z).obj B) (h : W ⟶ (Z).obj D)
    {a c : P.obj (op W) ⟶ Q.obj (op W)}
    (ha : descent_compat (P := P) (Q := Q) g (b.app (op B)) a) (hc : descent_compat (P := P) (Q := Q) h (b.app (op D)) c) :
    a = c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply descent_sep hQ
  intro p
  obtain ⟨s, t, e, hs⟩ := exists_basicOpen_le_affine_inter B.2 D.2 (W.hom p)
    ⟨descent_mem g p, descent_mem h p⟩
  let T := B.basicOpen s
  let i : T ⟶ B := homOfLE (B.basicOpen_le s)
  let j : T ⟶ D := homOfLE (show T ≤ D from ⟨t, e.symm⟩)
  obtain ⟨V, l, hl, ⟨k⟩⟩ := descent_piece (B := T) p hs
  obtain ⟨d, hd, _⟩ := descent_extend (M' := Q) hP k.op (b.app (op T))
  have agree (Y : X.AffineZariskiSite) (q : T ⟶ Y) (r : W ⟶ (Z).obj Y)
      (w : P.obj (op W) ⟶ Q.obj (op W)) (hw : descent_compat (P := P) (Q := Q) r (b.app (op Y)) w) :
      descent_compat (P := P) (Q := Q) l w d := by
    obtain ⟨w', hw', _⟩ := descent_extend (M' := Q) hP l.op w
    have hn : descent_compat (P := P) (Q := Q) ((Z).map q) (b.app (op Y)) (b.app (op T)) :=
      fun y => PresheafOfModules.naturality_apply b q.op y
    have he : w' = d := by
      apply (descent_extend (M' := Q) hP (l ≫ r).op (b.app (op Y))).unique
        (descent_trans (j := l) hw hw')
      rw [descent_unique (l ≫ r) (k ≫ (Z).map q)]
      exact descent_trans (j := k) hn hd
    exact he ▸ hw'
  exact ⟨V, l, ((agree B i g a ha) x).symm.trans ((agree D j h c hc) x), hl⟩

private def descent_over (V : X.AffineEtale) : Prop :=
  ∃ B : X.AffineZariskiSite, Nonempty (V ⟶ (Z).obj B)

private def descent_sieve (W : X.AffineEtale) : Sieve W where
  arrows V _ := descent_over V
  downward_closed := by
    rintro V U _ ⟨B, ⟨g⟩⟩ i
    exact ⟨B, ⟨i ≫ g⟩⟩

private theorem descent_cover (W : X.AffineEtale) :
    descent_sieve W ∈ Scheme.AffineEtale.topology X W := by
  apply (EtaleChart.mem_affineEtale_topology _ _).mpr
  intro x
  obtain ⟨B, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (W.hom x)))
  obtain ⟨V, i, hi, g⟩ := descent_piece (B := B) x hx
  exact ⟨V, i, ⟨B, g⟩, hi⟩

private theorem descent_glue (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (a : ∀ V : X.AffineEtale, descent_over V → (P.obj (op V) ⟶ Q.obj (op V)))
    (ha : ∀ {U V : X.AffineEtale} (i : V ⟶ U) hu hv, descent_compat (P := P) (Q := Q) i (a U hu) (a V hv))
    (W : X.AffineEtale) (x : P.obj (op W)) :
    ∃! y : Q.obj (op W), ∀ (V : X.AffineEtale) (i : V ⟶ W) (hv : descent_over V),
      Q.map i.op y = a V hv (P.map i.op x) := by
  let S := descent_sieve W
  let t : Presieve.FamilyOfElements (Q.presheaf ⋙ forget AddCommGrpCat) (S : Presieve W) :=
    fun V i hv => a V hv (P.map i.op x)
  have ht : t.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro V U i j h
    exact (congrArg (a U (S.downward_closed h j)) (P.map_comp_apply i.op j.op x)).trans
      (ha j h (S.downward_closed h j) _)
  exact hQ S (descent_cover W) t ht

private theorem descent_morphism (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (a : ∀ V : X.AffineEtale, descent_over V → (P.obj (op V) ⟶ Q.obj (op V)))
    (ha : ∀ {U V : X.AffineEtale} (i : V ⟶ U) hu hv, descent_compat (P := P) (Q := Q) i (a U hu) (a V hv)) :
    ∃! b : P ⟶ Q, ∀ (V : X.AffineEtale) (hv : descent_over V), b.app (op V) = a V hv := by
  let e := descent_glue hQ a ha
  let t (W : X.AffineEtale) x := (e W x).choose
  have ht (W : X.AffineEtale) x V (i : V ⟶ W) hv :
      Q.map i.op (t W x) = a V hv (P.map i.op x) := (e W x).choose_spec.1 V i hv
  let c (W : X.AffineEtale) : P.obj (op W) ⟶ Q.obj (op W) := ModuleCat.ofHom
    { toFun := t W
      map_add' := by
        intro x y
        symm
        apply (e W (x+y)).choose_spec.2
        intro V i hv
        exact (map_add (Q.map i.op).hom _ _).trans
          ((congrArg₂ (· + ·) (ht W x V i hv) (ht W y V i hv)).trans
            ((map_add (a V hv).hom _ _).symm.trans
              (congrArg (a V hv) (map_add (P.map i.op).hom x y).symm)))
      map_smul' := by
        intro r x
        rw [RingHom.id_apply]
        symm
        apply (e W (r • x)).choose_spec.2
        intro V i hv
        exact (Q.map_smul i.op r _).trans
          ((congrArg (fun z : Q.obj (op V) => ((O).map i.op r) • z) (ht W x V i hv)).trans
            (((a V hv).hom.map_smul _ _).symm.trans
              (congrArg (a V hv) (P.map_smul i.op r x).symm))) }
  have hn {W V : X.AffineEtale} (g : V ⟶ W) : descent_compat (P := P) (Q := Q) g (c W) (c V) := by
    intro x
    symm
    apply (e V (P.map g.op x)).choose_spec.2
    intro U i hu
    exact (Q.map_comp_apply g.op i.op _).symm.trans
      ((ht W x U (i ≫ g) hu).trans (congrArg (a U hu) (P.map_comp_apply g.op i.op x)))
  refine ⟨{ app := fun W => c W.unop
            naturality := fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext (hn g.unop)) }, ?_, ?_⟩
  · intro V hv
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    symm
    exact (e V x).choose_spec.2 _ (fun _ i hi => (ha i hv hi x).symm)
  · intro b hb
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (e W.unop x).choose_spec.2
    intro V i hv
    exact (PresheafOfModules.naturality_apply b i.op x).symm.trans
      (congrArg (fun k => k (P.map i.op x)) (hb V hv))

-- Restriction of finite cartesian modules to affine opens is fully faithful.
theorem jet_extendToSheaf (hP : FiniteCartesian (O) P) (hQ : Presieve.IsSheaf (Scheme.AffineEtale.topology X) (Q.presheaf ⋙ forget AddCommGrpCat))
    (b : (Res).obj P ⟶ (Res).obj Q) : ∃! c : P ⟶ Q, (Res).map c = b := by
  have ext (V : X.AffineEtale) (hv : descent_over V) :
      ∃ a : P.obj (op V) ⟶ Q.obj (op V),
        ∀ (B : X.AffineZariskiSite) (g : V ⟶ (Z).obj B), descent_compat (P := P) (Q := Q) g (b.app (op B)) a := by
    obtain ⟨D, ⟨h⟩⟩ := hv
    obtain ⟨c, hc, _⟩ := descent_extend (M' := Q) hP h.op (b.app (op D))
    refine ⟨c, fun B g => ?_⟩
    obtain ⟨a, ha, _⟩ := descent_extend (M' := Q) hP g.op (b.app (op B))
    rw [descent_overlap hP hQ b h g (a := c) (c := a) hc ha]
    exact ha
  choose a ha using ext
  have hn {U V : X.AffineEtale} (i : V ⟶ U) hu hv :
      descent_compat (P := P) (Q := Q) i (a U hu) (a V hv) := by
    obtain ⟨B, ⟨g⟩⟩ := hu
    obtain ⟨c, hc, _⟩ := descent_extend (M' := Q) hP i.op (a U ⟨B, ⟨g⟩⟩)
    have he : c = a V hv := (descent_extend (M' := Q) hP (i ≫ g).op (b.app (op B))).unique
      (descent_trans (j := i) (ha U ⟨B, ⟨g⟩⟩ B g) hc) (ha V hv B _)
    exact he ▸ hc
  obtain ⟨c, hc, huniq⟩ := descent_morphism hQ a hn
  refine ⟨c, ?_, fun d hd => huniq d ?_⟩
  · apply PresheafOfModules.hom_ext
    intro U
    let W := (Z).obj U.unop
    have hw : descent_over W := ⟨U.unop, ⟨𝟙 _⟩⟩
    change c.app (op W) = b.app U
    rw [hc W hw]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hy := ha W hw U.unop (𝟙 W) x
    rw [op_id, P.map_id_apply, Q.map_id_apply] at hy
    exact hy
  · intro V hv
    obtain ⟨B, ⟨g⟩⟩ := hv
    subst b
    exact (descent_extend (M' := Q) hP g.op (d.app (op ((Z).obj B)))).unique
      (fun x => PresheafOfModules.naturality_apply d g.op x) (ha V ⟨B, ⟨g⟩⟩ B g)

private theorem jet_sheaf (hP : FiniteCartesian (O) P) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology X) (P.presheaf ⋙ forget AddCommGrpCat) :=
  fun _ S hS => projective_sheafFor P hP S (affineEtaleRings_isSheaf X S hS)

theorem descent_restriction (hP : FiniteCartesian (O) P) (hQ : FiniteCartesian (O) Q)
    (b : (Res).obj P ⟶ (Res).obj Q) : ∃! c : P ⟶ Q, (Res).map c = b :=
  jet_extendToSheaf hP (jet_sheaf hQ) b

end Descent

section OneForms
open KaehlerDifferential
open scoped MonoidalCategory
open CompletionBridge
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)

local notation "A₀" => A ⧸ G.I
local notation "Bundles" => UncompletedTaylorBundle N f
local notation "Zar" => zariskiToEtale X

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  {M V P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  [AddCommGroup P]

-- Scalars in the spanning set of forms may be absorbed in the coefficient.
private theorem tensor_ext {ι : Type u} (s : ι → V)
    (hs : Submodule.span R (Set.range s) = ⊤)
    (g h : M ⊗[R] V →+ P)
    (he : ∀ x i, g (x ⊗ₜ[R] s i) = h (x ⊗ₜ[R] s i)) : g = h := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m v =>
    have hv : v ∈ Submodule.span R (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction generalizing m with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact he m i
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | smul a v _ hv => rw [← TensorProduct.smul_tmul, hv]

local notation "O" => affineEtaleRings X

-- Pull back ordinary relative forms before tensoring with the coefficient.
private def forms_forms (U : X.AffineEtale) : ModuleCat.{u} U.left.unop :=
  letI := (chartScalars f U).toAlgebra
  ModuleCat.of U.left.unop Ω[U.left.unop⁄A₀]

private def forms_pull {U V : X.AffineEtale} (g : V ⟶ U) :
    forms_forms f U ⟶ (ModuleCat.restrictScalars g.left.unop.hom).obj (forms_forms f V) :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f V).toAlgebra
  letI := g.left.unop.hom.toAlgebra
  letI : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  let l := KaehlerDifferential.map A₀ A₀ U.left.unop V.left.unop
  ConcreteCategory.ofHom (C := ModuleCat.{u} U.left.unop) (X := forms_forms f U)
    (Y := (ModuleCat.restrictScalars g.left.unop.hom).obj (forms_forms f V))
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun a x =>
        (l.map_smul a x).trans (algebraMap_smul V.left.unop a (l x)).symm }

private def forms_exact (U : X.AffineEtale) (t : U.left.unop) : forms_forms f U :=
  letI := (chartScalars f U).toAlgebra
  D A₀ U.left.unop t

private theorem forms_pull_exact {U V : X.AffineEtale} (g : V ⟶ U)
    (t : U.left.unop) :
    forms_pull f g (forms_exact f U t) = forms_exact f V (g.left.unop t) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  let := g.left.unop.hom.toAlgebra
  have : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  exact map_D A₀ A₀ U.left.unop V.left.unop t

private theorem forms_forms_ext (U : X.AffineEtale)
    {P : ModuleCat.{u} U.left.unop} (a b : forms_forms f U ⟶ P)
    (h : ∀ t : U.left.unop, a (forms_exact f U t) = b (forms_exact f U t)) :
    a = b := by
  let := (chartScalars f U).toAlgebra
  apply ModuleCat.hom_ext
  exact LinearMap.ext_on (span_range_derivation A₀ U.left.unop) (by rintro _ ⟨t, rfl⟩; exact h t)

private def forms_omega : PresheafOfModulesOfCommRing.{u} O :=
  PresheafOfModulesOfCommRing.mk (R := O) (fun U => forms_forms f U.unop)
    (fun g => forms_pull f g.unop)
    (fun U => forms_forms_ext f U.unop _ _ (fun t => forms_pull_exact f (𝟙 U.unop) t))
    (fun {U _ _} g h => forms_forms_ext f U.unop _ _ (fun t =>
      (forms_pull_exact f (h.unop ≫ g.unop) t).trans
        ((congrArg (forms_pull f h.unop) (forms_pull_exact f g.unop t)).trans
          (forms_pull_exact f h.unop _)).symm))

private theorem forms_cart [Smooth f] : FiniteCartesian (O) (forms_omega f) := by
  refine ⟨fun U => ?_, fun {U V} g => ?_⟩
  · let := (chartScalars f U.unop).toAlgebra
    have : Algebra.Smooth A₀ U.unop.left.unop := etaleAlgebra_smooth f U.unop
    have hp : Module.Projective U.unop.left.unop Ω[U.unop.left.unop⁄A₀] :=
      Algebra.FormallySmooth.projective_kaehlerDifferential
    exact ⟨inferInstanceAs (Module.Finite U.unop.left.unop Ω[U.unop.left.unop⁄A₀]), hp⟩
  · let := (chartScalars f U.unop).toAlgebra
    let := (chartScalars f V.unop).toAlgebra
    let := g.unop.left.unop.hom.toAlgebra
    have : IsScalarTower A₀ U.unop.left.unop V.unop.left.unop :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (RingHom.congr_fun (chartScalars_comp f g.unop) a).symm
    have h : Etale ((Scheme.AffineEtale.Spec X).map g.unop).left := inferInstance
    have he : g.unop.left.unop.hom.Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.unop.left.unop)).mp h
    have := he.toAlgebra
    have hb := isBaseChange_of_formallyEtale A₀ U.unop.left.unop V.unop.left.unop
    let e : (ModuleCat.extendScalars ((O).map g).hom).obj ((forms_omega f).obj U) ≅
        (forms_omega f).obj V := hb.equiv.toModuleIso
    have eq : chartPullback (O) (forms_omega f) g = e.hom := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      have hx := chartPullback_one_tmul (O) (forms_omega f) g x
      rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hx
      exact hx.trans ((hb.equiv_tmul 1 x).trans (one_smul _ _)).symm
    rw [eq]
    infer_instance

-- The failure of horizontality is linear over the chart ring.
private def forms_defect {B C Y Z : Type u} [CommRing B] [CommRing C] [Algebra B C]
    [AddCommGroup Y] [Module C Y] [AddCommGroup Z] [Module C Z]
    (c : TauCeti.ModuleConnection (D B C) Y) (d : TauCeti.ModuleConnection (D B C) Z)
    (l : Y →ₗ[C] Z) : Y →ₗ[C] Z ⊗[C] Ω[C⁄B] where
  toFun m := d (l m) - l.rTensor _ (c m)
  map_add' x y := by rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
  map_smul' a m := by
    rw [RingHom.id_apply, map_smul, d.leibniz, c.leibniz, map_add, map_smul,
      LinearMap.rTensor_tmul, add_sub_add_right_eq_sub, smul_sub]

variable {f} {E F : EtaleMIC f} (a : E.M ⟶ F.M)
local notation "W" => F.M ⊗ forms_omega f
private def forms_difference (U : X.AffineEtale) :
    E.M.obj (op U) ⟶ (W).obj (op U) :=
  letI := (chartScalars f U).toAlgebra
  let l : fiber E.M U →ₗ[U.left.unop] fiber F.M U := (a.app (op U)).hom
  let b := forms_defect (E.D U) (F.D U) l
  ConcreteCategory.ofHom (C := ModuleCat.{u} U.left.unop)
    (X := fiber E.M U) (Y := fiber (W) U) b

private def forms_res (L : EtaleMIC f) {U V : X.AffineEtale} (g : V ⟶ U) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    fiber L.M U ⊗[U.left.unop] Ω[U.left.unop⁄A₀] →+
      fiber L.M V ⊗[V.left.unop] Ω[V.left.unop⁄A₀] :=
  ((L.M ⊗ forms_omega f).map g.op).hom.toAddMonoidHom

private theorem forms_res_exact (L : EtaleMIC f) {U V : X.AffineEtale} (g : V ⟶ U)
    (v : fiber L.M U) (t : U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    forms_res L g (v ⊗ₜ[U.left.unop] D A₀ U.left.unop t) =
      (show fiber L.M V from L.M.map g.op v) ⊗ₜ[V.left.unop] D A₀ V.left.unop (g.left.unop t) := by
  let := (chartScalars f V).toAlgebra
  exact congrArg (fun w : forms_forms f V =>
    (show fiber L.M V from L.M.map g.op v) ⊗ₜ[V.left.unop]
      (show Ω[V.left.unop⁄A₀] from w)) (forms_pull_exact f g t)

private theorem forms_res_D (L : EtaleMIC f) {U V : X.AffineEtale} (g : V ⟶ U)
    (v : fiber L.M U) :
    forms_res L g (L.D U v) = L.D V (L.M.map g.op v) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  obtain ⟨e, he, hn⟩ := L.natural g
  have h : forms_res L g = e :=
    tensor_ext _ (span_range_derivation A₀ U.left.unop) _ _
      (fun m t => (forms_res_exact L g m t).trans (he m t).symm)
  exact (DFunLike.congr_fun h _).trans (hn v)

private theorem forms_compat {U V : X.AffineEtale} (g : V ⟶ U) (v : fiber E.M U) :
    forms_difference (E := E) (F := F) a V (E.M.map g.op v) =
      (W).map g.op (forms_difference (E := E) (F := F) a U v) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  let l : fiber E.M U →ₗ[U.left.unop] fiber F.M U := (a.app (op U)).hom
  let k : fiber E.M V →ₗ[V.left.unop] fiber F.M V := (a.app (op V)).hom
  have ha (x : fiber E.M U) : k (E.M.map g.op x) = F.M.map g.op (l x) :=
    PresheafOfModules.naturality_apply a g.op x
  have he : (k.rTensor Ω[V.left.unop⁄A₀]).toAddMonoidHom.comp (forms_res E g) =
      (forms_res F g).comp (l.rTensor Ω[U.left.unop⁄A₀]).toAddMonoidHom := by
    apply tensor_ext _ (span_range_derivation A₀ U.left.unop)
    intro x t
    simp only [AddMonoidHom.comp_apply, forms_res_exact,
      LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul]
    exact congrArg (fun z : fiber F.M V =>
      z ⊗ₜ[V.left.unop] D A₀ V.left.unop (g.left.unop t)) (ha x)
  have h : k.rTensor _ (E.D V (E.M.map g.op v)) =
      forms_res F g (l.rTensor _ (E.D U v)) :=
    (congrArg (k.rTensor Ω[V.left.unop⁄A₀]) (forms_res_D E g v).symm).trans
      (DFunLike.congr_fun he (E.D U v))
  exact (congrArg₂ (· - ·)
    ((congrArg (F.D V) (ha v)).trans (forms_res_D F g (l v)).symm) h).trans
    (map_sub (forms_res F g) _ _).symm

private theorem forms_horizontal [Smooth f]
    (h : ∀ B : X.AffineZariskiSite, let U := (Zar).obj B
      letI := (chartScalars f U).toAlgebra
      (E.D U).IsHorizontal (F.D U) (a.app (op U)).hom)
    (U : X.AffineEtale) : letI := (chartScalars f U).toAlgebra
    (E.D U).IsHorizontal (F.D U) (a.app (op U)).hom := by
  let d : E.M ⟶ (W) :=
    { app := fun V => forms_difference (E := E) (F := F) a V.unop
      naturality := fun {_ _} g =>
        ModuleCat.hom_ext (LinearMap.ext (forms_compat (E := E) (F := F) a g.unop)) }
  let r := PresheafOfModules.pushforward₀OfCommRingCat (Zar) (O)
  have hd : d = 0 := by
    apply (descent_restriction E.cart (finiteCartesian_tensor _ F.cart (forms_cart f))
      (r.map (0 : E.M ⟶ (W)))).unique _ rfl
    apply PresheafOfModules.hom_ext
    intro B
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let := (chartScalars f ((Zar).obj B.unop)).toAlgebra
    exact sub_eq_zero.mpr ((TauCeti.ModuleConnection.isHorizontal_iff _ _ _).mp (h B.unop) x)
  let := (chartScalars f U).toAlgebra
  apply (TauCeti.ModuleConnection.isHorizontal_iff _ _ _).mpr
  intro x
  apply sub_eq_zero.mp
  exact congrArg (fun k : E.M ⟶ (W) => k.app (op U) x) hd

end OneForms

section Realization
open CompletionBridge
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "Bundles" => UncompletedTaylorBundle N f
local notation "Zar" => zariskiToEtale X
local notation "Res" => PresheafOfModules.pushforward₀OfCommRingCat (Zar) (affineEtaleRings X)

variable {f N} (R : EtaleObjects f N)
private def forms_conjugate {B : Type u} [CommRing B] (Y Y' Z Z' : ModuleCat.{u} B)
    (e : Y ≃+ Y') (d : Z ≃+ Z') (he : ∀ (r : B) (x : Y), e (r • x) = r • e x)
    (hd : ∀ (r : B) (x : Z), d (r • x) = r • d x) (l : Y ⟶ Z) : Y' ⟶ Z' :=
  let i : Y ≃ₗ[B] Y' := { e with map_smul' := he }
  let j : Z ≃ₗ[B] Z' := { d with map_smul' := hd }
  ModuleCat.ofHom (j.toLinearMap.comp (l.hom.comp i.symm.toLinearMap))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. A horizontal sheaf map determines
a unique map on the étale basis with the indicated action on open charts. -/
public theorem EtaleObjects.lift {M L : Bundles} (b : M ⟶ L) :
    ∃! a : (R.obj M).M ⟶ (R.obj L).M, ∀ (U : X.AffineZariskiSite) v,
      R.sections L U (b.val.app U.toOpens v) = a.app (op ((Zar).obj U)) (R.sections M U v) := by
  let m (U : X.AffineZariskiSite) :
      (R.obj M).M.obj (op ((Zar).obj U)) ⟶ (R.obj L).M.obj (op ((Zar).obj U)) :=
    forms_conjugate (B := Γ(X, U.toOpens))
      (M.sheaf.val.obj (op U.toOpens)) (fiber (R.obj M).M ((Zar).obj U))
      (L.sheaf.val.obj (op U.toOpens)) (fiber (R.obj L).M ((Zar).obj U))
      (R.sections M U) (R.sections L U) (R.scalar M U) (R.scalar L U)
      (b.val.val.app (op U.toOpens))
  have hm (U : X.AffineZariskiSite) v :
      R.sections L U (b.val.app U.toOpens v) = m U (R.sections M U v) :=
    congrArg (fun w => R.sections L U (b.val.app U.toOpens w))
      ((R.sections M U).symm_apply_apply v).symm
  have hn {U V : X.AffineZariskiSite} (g : V ⟶ U) (x : fiber (R.obj M).M ((Zar).obj U)) :
      m V ((R.obj M).M.map ((Zar).map g).op x) = (R.obj L).M.map ((Zar).map g).op (m U x) := by
    obtain ⟨v, rfl⟩ := (R.sections M U).surjective x
    let i := ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op
    refine (congrArg (m V) (R.restrict M g v).symm).trans ?_
    refine (hm V (M.sheaf.val.map i v)).symm.trans ?_
    refine (congrArg (R.sections L V) (PresheafOfModules.naturality_apply b.val.val i v)).trans ?_
    exact (R.restrict L g _).trans (congrArg ((R.obj L).M.map ((Zar).map g).op) (hm U v))
  let ψ : (Res).obj (R.obj M).M ⟶ (Res).obj (R.obj L).M :=
    { app := fun U => m U.unop
      naturality := fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext (hn g.unop)) }
  obtain ⟨a, ha, huniq⟩ := descent_restriction (R.obj M).cart (R.obj L).cart ψ
  refine ⟨a, fun U v => ?_, fun c hc => huniq c ?_⟩
  · have e : a.app (op ((Zar).obj U)) = m U := congrArg (fun t => t.app (op U)) ha
    exact (hm U v).trans (congrArg
      (fun t : (R.obj M).M.obj (op ((Zar).obj U)) ⟶ (R.obj L).M.obj (op ((Zar).obj U)) =>
        t (R.sections M U v)) e.symm)
  · apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (R.sections M U.unop).surjective x
    exact (hc U.unop v).symm.trans (hm U.unop v)

open KaehlerDifferential
private theorem forms_open {M L : Bundles} (b : M ⟶ L)
    (a : (R.obj M).M ⟶ (R.obj L).M)
    (ha : ∀ (U : X.AffineZariskiSite) v,
      R.sections L U (b.val.app U.toOpens v) = a.app (op ((Zar).obj U)) (R.sections M U v))
    (B : X.AffineZariskiSite) : let U := (Zar).obj B
    letI := (chartScalars f U).toAlgebra
    ((R.obj M).D U).IsHorizontal ((R.obj L).D U) (a.app (op U)).hom := by
  let c : GlobalCris.Chart (uncompletedSituation f) :=
    ⟨⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A₀))⟩, B, fun _ _ => trivial⟩
  let U := (Zar).obj B
  let := (chartScalars f U).toAlgebra
  let k : c.sections M.sheaf ⟶ c.sections L.sheaf := b.val.val.app (op B.toOpens)
  let l : fiber (R.obj M).M U →ₗ[U.left.unop] fiber (R.obj L).M U := (a.app (op U)).hom
  obtain ⟨e, he, hn⟩ := R.connection M c
  obtain ⟨e', he', hn'⟩ := R.connection L c
  have h : e'.toAddMonoidHom.comp (k.hom.rTensor Ω[c.base.R⁄c.A]).toAddMonoidHom =
      (l.rTensor Ω[U.left.unop⁄A₀]).toAddMonoidHom.comp e.toAddMonoidHom := by
    apply tensor_ext _ (span_range_derivation c.A c.base.R)
    intro x t
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AddEquiv.coe_toAddMonoidHom,
      LinearMap.rTensor_tmul, he, he']
    exact congrArg (fun z : fiber (R.obj L).M U =>
      z ⊗ₜ[U.left.unop] D A₀ U.left.unop t) (ha B x)
  apply (TauCeti.ModuleConnection.isHorizontal_iff _ _ _).mpr
  intro y
  obtain ⟨v, rfl⟩ := (R.sections M B).surjective y
  refine (congrArg ((R.obj L).D U) (ha B v).symm).trans ?_
  refine (hn' (k v)).symm.trans ?_
  refine (congrArg e' (b.property c v).symm).trans ?_
  exact (DFunLike.congr_fun h (M.conn.nabla c v)).trans
    (congrArg (l.rTensor Ω[U.left.unop⁄A₀]) (hn v))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The extension of a horizontal
sheaf map is horizontal on all affine étale charts. -/
public theorem EtaleObjects.horizontal {M L : Bundles} (b : M ⟶ L)
    (a : (R.obj M).M ⟶ (R.obj L).M)
    (ha : ∀ (U : X.AffineZariskiSite) v,
      R.sections L U (b.val.app U.toOpens v) = a.app (op ((Zar).obj U)) (R.sections M U v))
    (U : X.AffineEtale) : letI := (chartScalars f U).toAlgebra
    ((R.obj M).D U).IsHorizontal ((R.obj L).D U) (a.app (op U)).hom :=
  forms_horizontal (E := R.obj M) (F := R.obj L) a (forms_open R b a ha) U

end Realization
end Masullo.ADIV.UncompletedCoefficientComparison.Realization
namespace Masullo.ADIV.UncompletedCoefficientComparison.Realization
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2
open scoped MonoidalCategory TensorProduct
open KaehlerDifferential
universe u

section Jet
variable {R : Type u} [CommRing R] (P : ModuleCat.{u} R)

@[instance_reducible] private def jet_jetMod (S : Type u) [CommRing S] [Algebra S R] :
    Module R (P × (P ⊗[R] Ω[R⁄S])) where
  smul r z := (r • z.1, r • z.2 + z.1 ⊗ₜ[R] D S R r)
  one_smul z := Prod.ext (one_smul R z.1) (by
    suffices (1 : R) • z.2 + z.1 ⊗ₜ[R] D S R 1 = z.2 from this
    rw [one_smul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, add_zero])
  mul_smul a b z := Prod.ext (mul_smul a b z.1) (by
    suffices (a*b) • z.2 + z.1 ⊗ₜ[R] D S R (a*b) =
        a • (b • z.2 + z.1 ⊗ₜ[R] D S R b) + (b • z.1) ⊗ₜ[R] D S R a from this
    simp only [mul_smul, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_add, add_assoc])
  smul_add r x y := Prod.ext (smul_add r x.1 y.1) (by
    suffices r • (x.2 + y.2) + (x.1 + y.1) ⊗ₜ[R] D S R r =
        (r • x.2 + x.1 ⊗ₜ[R] D S R r) + (r • y.2 + y.1 ⊗ₜ[R] D S R r) from this
    rw [smul_add, TensorProduct.add_tmul, add_add_add_comm])
  smul_zero r := Prod.ext (smul_zero r) (by
    suffices r • (0 : P ⊗[R] Ω[R⁄S]) + (0 : P) ⊗ₜ[R] D S R r = 0 from this
    rw [smul_zero, TensorProduct.zero_tmul, add_zero])
  add_smul a b z := Prod.ext (add_smul a b z.1) (by
    suffices (a+b) • z.2 + z.1 ⊗ₜ[R] D S R (a+b) =
        (a • z.2 + z.1 ⊗ₜ[R] D S R a) + (b • z.2 + z.1 ⊗ₜ[R] D S R b) from this
    rw [add_smul, map_add, TensorProduct.tmul_add, add_add_add_comm])
  zero_smul z := Prod.ext (zero_smul R z.1) (by
    suffices (0 : R) • z.2 + z.1 ⊗ₜ[R] D S R 0 = 0 from this
    rw [zero_smul, map_zero, TensorProduct.tmul_zero, add_zero])
end Jet

section Lift
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "A₀" => A ⧸ G.I
local notation "O" => affineEtaleRings X
local notation "Z" => zariskiToEtale X
local notation "Res" => PresheafOfModules.pushforward₀OfCommRingCat (Z) (O)
variable (P : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))
local notation "Q" => P ⊗ forms_omega f

private def jet_obj (U : X.AffineEtale) : ModuleCat.{u} U.left.unop :=
  letI := (chartScalars f U).toAlgebra
  @ModuleCat.of U.left.unop _ (fiber P U × (fiber P U ⊗[U.left.unop] Ω[U.left.unop⁄A₀]))
    _ (jet_jetMod (fiber P U) A₀)

private def jet_map {U V : X.AffineEtale} (g : V ⟶ U) :
    jet_obj f P U ⟶ (ModuleCat.restrictScalars g.left.unop.hom).obj (jet_obj f P V) :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f V).toAlgebra
  ConcreteCategory.ofHom (C := ModuleCat.{u} U.left.unop) (X := jet_obj f P U)
    (Y := (ModuleCat.restrictScalars g.left.unop.hom).obj (jet_obj f P V))
    { toFun := fun z => (P.map g.op (Prod.fst z), (Q).map g.op (Prod.snd z))
      map_add' := fun x y => Prod.ext (map_add (P.map g.op).hom (Prod.fst x) (Prod.fst y))
        (map_add ((Q).map g.op).hom (Prod.snd x) (Prod.snd y))
      map_smul' := by
        intro r z
        refine Prod.ext (P.map_smul g.op r (Prod.fst z)) ?_
        let : Module U.left.unop (P.obj (op U)) := (fiber P U).isModule
        let : Module V.left.unop (P.obj (op V)) := (fiber P V).isModule
        let : Module U.left.unop ((forms_omega f).obj (op U)) := (forms_forms f U).isModule
        let : Module V.left.unop ((forms_omega f).obj (op V)) := (forms_forms f V).isModule
        let x : fiber P U := Prod.fst z
        let y : fiber P V := P.map g.op x
        let t : fiber (Q) U := x ⊗ₜ[U.left.unop] D A₀ U.left.unop r
        have h : (Q).map g.op t = (show fiber (Q) V from
            y ⊗ₜ[V.left.unop]
              D A₀ V.left.unop (g.left.unop r)) :=
          congrArg (fun w : forms_forms f V =>
            y ⊗ₜ[V.left.unop] (show Ω[V.left.unop⁄A₀] from w))
              (forms_pull_exact f g r)
        exact (map_add ((Q).map g.op).hom (r • (show fiber (Q) U from (Prod.snd z))) t).trans
          (congrArg₂ (fun a b : fiber (Q) V => a + b) ((Q).map_smul g.op r (Prod.snd z)) h) }

private def jet_jet : PresheafOfModulesOfCommRing.{u} (O) :=
  PresheafOfModulesOfCommRing.mk (R := O) (fun U => jet_obj f P U.unop)
    (fun g => jet_map f P g.unop)
    (fun U => ModuleCat.hom_ext (LinearMap.ext fun z =>
      Prod.ext (P.map_id_apply U (Prod.fst z)) ((Q).map_id_apply U (Prod.snd z))))
    (fun {_ _ _} g h => ModuleCat.hom_ext (LinearMap.ext fun z =>
      Prod.ext (P.map_comp_apply g h (Prod.fst z)) ((Q).map_comp_apply g h (Prod.snd z))))

local notation "J" => jet_jet f P

private theorem jet_jetSheaf [Smooth f] (hP : FiniteCartesian (O) P) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology X) ((J).presheaf ⋙ forget AddCommGrpCat) := by
  intro U S hS t ht
  let a : Presieve.FamilyOfElements (P.presheaf ⋙ forget AddCommGrpCat) (S : Presieve U) :=
    fun _ g h => Prod.fst (t g h)
  let b : Presieve.FamilyOfElements ((Q).presheaf ⋙ forget AddCommGrpCat) (S : Presieve U) :=
    fun _ g h => Prod.snd (t g h)
  obtain ⟨x,hx,ux⟩ := jet_sheaf hP S hS a ((Presieve.compatible_iff_sieveCompatible _).2
    (fun ⦃_ _⦄ g i h => congrArg Prod.fst (ht.to_sieveCompatible g i h)))
  obtain ⟨y,hy,uy⟩ := jet_sheaf (finiteCartesian_tensor _ hP (forms_cart f)) S hS b
    ((Presieve.compatible_iff_sieveCompatible _).2
      (fun ⦃_ _⦄ g i h => congrArg Prod.snd (ht.to_sieveCompatible g i h)))
  exact ⟨(x,y), fun _ g h => Prod.ext (hx g h) (hy g h), fun z hz =>
    Prod.ext (ux (Prod.fst z) (fun _ g h => congrArg Prod.fst (hz g h)))
      (uy (Prod.snd z) (fun _ g h => congrArg Prod.snd (hz g h)))⟩

private def jet_proj : (J) ⟶ P :=
  PresheafOfModulesOfCommRing.homMk (R := O) (M₁ := J) (M₂ := P)
    (fun U => ConcreteCategory.ofHom (C := ModuleCat.{u} ((O).obj U))
      (X := (J).obj U) (Y := P.obj U)
      { toFun := fun z => (Prod.fst z), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    (fun {_ _} _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem jet_split [Smooth f] (hP : FiniteCartesian (O) P)
    (b : (Res).obj P ⟶ (Res).obj (J))
    (hb : b ≫ (Res).map (jet_proj f P) = 𝟙 _) :
    ∃ c : P ⟶ (J), (Res).map c = b ∧ c ≫ jet_proj f P = 𝟙 _ := by
  obtain ⟨c,hc,_⟩ := jet_extendToSheaf hP (jet_jetSheaf f P hP) b
  refine ⟨c,hc,(descent_restriction hP hP (𝟙 _)).unique ?_ ((Res).map_id _)⟩
  exact ((Res).map_comp c _).trans ((congrArg (· ≫ (Res).map (jet_proj f P)) hc).trans hb)

private def jet_connection (c : P ⟶ (J)) (hc : c ≫ jet_proj f P = 𝟙 P)
    (U : X.AffineEtale) :
    letI := (chartScalars f U).toAlgebra
    TauCeti.ModuleConnection (D A₀ U.left.unop) (fiber P U) :=
  letI := (chartScalars f U).toAlgebra
  { toAddMonoidHom :=
      { toFun := fun x => Prod.snd (c.app (op U) x)
        map_zero' := congrArg Prod.snd (map_zero (c.app (op U)).hom)
        map_add' := fun x y => congrArg Prod.snd (map_add (c.app (op U)).hom x y) }
    leibniz' := by
      intro a x
      have h : Prod.fst (c.app (op U) x) = x :=
        congrArg (fun k : P ⟶ P => k.app (op U) x) hc
      exact (congrArg Prod.snd ((c.app (op U)).hom.map_smul a x)).trans
        (congrArg (fun y : fiber P U =>
          a • (show fiber P U ⊗[U.left.unop] Ω[U.left.unop⁄A₀] from Prod.snd (c.app (op U) x)) +
            y ⊗ₜ[U.left.unop] D A₀ U.left.unop a) h) }

private def jet_data (hP : FiniteCartesian (O) P) (c : P ⟶ (J))
    (hc : c ≫ jet_proj f P = 𝟙 P) : EtaleConnection f where
  M := P
  cart := hP
  D := jet_connection f P c hc
  natural {U V} g := by
    let := (chartScalars f U).toAlgebra
    let := (chartScalars f V).toAlgebra
    refine ⟨((Q).map g.op).hom.toAddMonoidHom, fun x t => ?_, fun x => ?_⟩
    · exact congrArg (fun w : forms_forms f V =>
        (show fiber P V from P.map g.op x) ⊗ₜ[V.left.unop]
          (show Ω[V.left.unop⁄A₀] from w)) (forms_pull_exact f g t)
    · exact congrArg Prod.snd (PresheafOfModules.naturality_apply c g.op x).symm

variable [Smooth f]

private def jet_lift (hP : FiniteCartesian (O) P)
    (b : (Res).obj P ⟶ (Res).obj (J))
    (hb : b ≫ (Res).map (jet_proj f P) = 𝟙 _) : EtaleConnection f :=
  let h := jet_split f P hP b hb
  jet_data f P hP h.choose h.choose_spec.2

private theorem jet_lift_open (hP : FiniteCartesian (O) P)
    (b : (Res).obj P ⟶ (Res).obj (J))
    (hb : b ≫ (Res).map (jet_proj f P) = 𝟙 _) (U : X.AffineZariskiSite)
    (x : fiber P ((Z).obj U)) :
    (jet_lift f P hP b hb).D ((Z).obj U) x = Prod.snd (b.app (op U) x) :=
  congrArg (fun t : (Res).obj P ⟶ (Res).obj (J) => Prod.snd (t.app (op U) x))
    (jet_split f P hP b hb).choose_spec.1

end Lift

section AffineConnection
open CompletionBridge
open scoped AlgebraicGeometry

private theorem changeBase {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R T] [Algebra S T] (b : R →+* S) (hb : b.Etale)
    (he : (algebraMap S T).comp b = algebraMap R T) :
    ∃ e : Ω[T⁄S] ≃ₗ[T] Ω[T⁄R], ∀ t, e (D S T t) = D R T t := by
  let := b.toAlgebra
  have := hb.toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun x =>
    (RingHom.congr_fun he x).symm
  have hi : Function.Injective (KaehlerDifferential.map R S T T) := by
    rw [← LinearMap.ker_eq_bot, ← range_mapBaseChange]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  let e := LinearEquiv.ofBijective (KaehlerDifferential.map R S T T)
    ⟨hi, map_surjective R S T⟩
  refine ⟨e.symm, fun t => e.symm_apply_eq.mpr ?_⟩
  exact (map_D R S T T t).symm

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "A₀" => A ⧸ G.I
local notation "Zar" => zariskiToEtale X
local notation "Chart₀" => GlobalCris.Chart (uncompletedSituation f)

private theorem omegaChart (c : Chart₀) :
    let W := (Zar).obj c.U
    letI : Algebra A₀ c.base.R := (chartScalars f W).toAlgebra
    ∃ e : Ω[c.base.R⁄c.A] ≃ₗ[c.base.R] Ω[c.base.R⁄A₀],
      ∀ t, e (D c.A c.base.R t) = D A₀ c.base.R t := by
  let W := (Zar).obj c.U
  let : Algebra A₀ c.base.R := (chartScalars f W).toAlgebra
  let b : CommRingCat.of A₀ ⟶ Γ((uncompletedSituation f).S.scheme,c.V.1) := Spec.preimage c.V.2.fromSpec
  have hb : b.hom.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := b)).mp
    rw [show Spec.map b = c.V.2.fromSpec from Spec.map_preimage _]
    have := c.V.2.isOpenImmersion_fromSpec
    exact inferInstanceAs (Etale c.V.2.fromSpec)
  refine changeBase (T := c.base.R) (S := c.A) b.hom hb ?_
  have h : b ≫ (uncompletedSituation f).f.appLE c.V.1 c.U.1 c.over =
      CommRingCat.ofHom (chartScalars f W) := by
    apply Spec.map_injective
    erw [Spec.map_comp, show Spec.map b = c.V.2.fromSpec from Spec.map_preimage _,
      IsAffineOpen.SpecMap_appLE_fromSpec _ c.V.2 c.U.2, chartScalars_map]
    exact congrArg (W.hom ≫ ·) (show (uncompletedSituation f).f = f by
      change f ≫ Spec.map (𝟙 _) = f
      rw [Spec.map_id, Category.comp_id])
  exact congrArg CommRingCat.Hom.hom h

variable (N : AllOrders.Normalized G) [Smooth f]
local notation "Bundles" => UncompletedTaylorBundle N f
local notation "O" => affineEtaleRings X
local notation "Res" => PresheafOfModules.pushforward₀OfCommRingCat (Zar) (O)

variable {f N} {M : UncompletedTaylorBundle N f} (L : OpenModel f N M)

@[instance_reducible] private def wholeBase (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (U : X.AffineZariskiSite) :
    GlobalCris.Chart (uncompletedSituation f) :=
  ⟨⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A₀))⟩, U, fun _ _ => trivial⟩

private def tensorSections (c : Chart₀) :
    c.sections M.sheaf ⊗[c.base.R] Ω[c.base.R⁄c.A] ≃+ fiber (L.P ⊗ forms_omega f) ((Zar).obj c.U) :=
  letI : Algebra A₀ c.base.R := (chartScalars f ((Zar).obj c.U)).toAlgebra
  let Y : ModuleCat.{u} c.base.R := fiber L.P ((Zar).obj c.U)
  let l : c.sections M.sheaf ≃ₗ[c.base.R] Y :=
    { L.s c.U with map_smul' := L.scalar c.U }
  (TensorProduct.congr l (omegaChart f c).choose).toAddEquiv

private theorem tensorSections_smul (c : Chart₀) (a : c.base.R)
    (z : c.sections M.sheaf ⊗[c.base.R] Ω[c.base.R⁄c.A]) :
    tensorSections L c (a • z) =
      (show ((Zar).obj c.U).left.unop from a) • tensorSections L c z :=
  letI : Algebra A₀ c.base.R := (chartScalars f ((Zar).obj c.U)).toAlgebra
  let Y : ModuleCat.{u} c.base.R := fiber L.P ((Zar).obj c.U)
  let l : c.sections M.sheaf ≃ₗ[c.base.R] Y :=
    { L.s c.U with map_smul' := L.scalar c.U }
  (TensorProduct.congr l (omegaChart f c).choose).map_smul a z

private theorem tensorSections_exact (c : Chart₀) (v : c.sections M.sheaf) (t : c.base.R) :
    let W := (Zar).obj c.U
    letI := (chartScalars f W).toAlgebra
    tensorSections L c (v ⊗ₜ[c.base.R] D c.A c.base.R t) =
      L.s c.U v ⊗ₜ[W.left.unop] D A₀ W.left.unop t := by
  let : Algebra A₀ c.base.R := (chartScalars f ((Zar).obj c.U)).toAlgebra
  let Y : ModuleCat.{u} c.base.R := fiber L.P ((Zar).obj c.U)
  exact congrArg (fun w : Ω[c.base.R⁄A₀] =>
    (show Y from L.s c.U v) ⊗ₜ[c.base.R] w) ((omegaChart f c).choose_spec t)

private def connValue (c : Chart₀) :
    fiber L.P ((Zar).obj c.U) →+ fiber (L.P ⊗ forms_omega f) ((Zar).obj c.U) :=
  (tensorSections L c).toAddMonoidHom.comp
    ((M.conn.nabla c).toAddMonoidHom.comp (L.s c.U).symm.toAddMonoidHom)

private theorem connValue_apply (c : Chart₀) (x : c.sections M.sheaf) :
    connValue L c (L.s c.U x) = tensorSections L c (M.conn.nabla c x) :=
  congrArg (fun y => tensorSections L c (M.conn.nabla c y)) ((L.s c.U).symm_apply_apply x)

private theorem connValue_leibniz (U : X.AffineZariskiSite) (a : Γ(X,U.toOpens))
    (x : fiber L.P ((Zar).obj U)) :
    let W := (Zar).obj U
    letI := (chartScalars f W).toAlgebra
    let T : fiber L.P W →+ fiber L.P W ⊗[W.left.unop] Ω[W.left.unop⁄A₀] := connValue L (wholeBase f U)
    T ((show W.left.unop from a) • x) =
      (show W.left.unop from a) • T x + x ⊗ₜ[W.left.unop] D A₀ W.left.unop a := by
  let W := (Zar).obj U
  let := (chartScalars f W).toAlgebra
  let c := wholeBase f U
  obtain ⟨v,rfl⟩ := (L.s U).surjective x
  refine (congrArg (connValue L c) (L.scalar U a v).symm).trans ?_
  refine (connValue_apply L c (a • v)).trans ?_
  refine (congrArg (tensorSections L c) ((M.conn.nabla c).leibniz a v)).trans ?_
  refine (map_add (tensorSections L c) _ _).trans ?_
  refine (congrArg₂ (fun x y : fiber L.P W ⊗[W.left.unop] Ω[W.left.unop⁄A₀] => x + y)
    (tensorSections_smul L c a _) (tensorSections_exact L c v a)).trans ?_
  exact congrArg (fun z : fiber L.P W ⊗[W.left.unop] Ω[W.left.unop⁄A₀] => (show W.left.unop from a) • z +
    (L.s U v ⊗ₜ[W.left.unop] D A₀ W.left.unop a)) (connValue_apply L c v).symm

private theorem connValue_restrict (a b : Chart₀) (g : (show X.AffineZariskiSite from a.U) ⟶
    (show X.AffineZariskiSite from b.U)) (hv : a.V.1 ≤ b.V.1)
    (v : b.sections M.sheaf) :
    tensorSections L a (M.conn.nabla a
        (M.sheaf.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v)) =
      (L.P ⊗ forms_omega f).map ((Zar).map g).op (tensorSections L b (M.conn.nabla b v)) := by
  let U := (Zar).obj b.U
  let V := (Zar).obj a.U
  let i : V ⟶ U := (Zar).map g
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  have h : a.U.1 ≤ b.U.1 := Scheme.AffineZariskiSite.toOpens_mono (leOfHom g)
  obtain ⟨e,he,hd⟩ := M.conn.laws.restrict (a := a) (b := b) h hv
  let j : fiber (L.P ⊗ forms_omega f) U →+ fiber (L.P ⊗ forms_omega f) V :=
    ((L.P ⊗ forms_omega f).map i.op).hom.toAddMonoidHom
  have hcomp : (tensorSections L a).toAddMonoidHom.comp e =
      j.comp (tensorSections L b).toAddMonoidHom := by
    apply tensor_ext _ (span_range_derivation b.A b.base.R)
    intro x t
    refine (congrArg (tensorSections L a) (he x t)).trans ?_
    refine (tensorSections_exact L a _ _).trans ?_
    refine Eq.trans ?_ (congrArg j (tensorSections_exact L b x t).symm)
    refine (congrArg (fun v : fiber L.P V =>
      v ⊗ₜ[V.left.unop] D A₀ V.left.unop (i.left.unop t)) (L.restrict g x)).trans ?_
    exact congrArg (fun w : forms_forms f V =>
      (show fiber L.P V from L.P.map i.op (L.s b.U x)) ⊗ₜ[V.left.unop]
        (show Ω[V.left.unop⁄A₀] from w)) (forms_pull_exact f i t).symm
  exact (congrArg (tensorSections L a) (hd v).symm).trans
    (DFunLike.congr_fun hcomp (M.conn.nabla b v))

private def jetApp (U : X.AffineZariskiSite) :
    L.P.obj (op ((Zar).obj U)) ⟶ (jet_jet f L.P).obj (op ((Zar).obj U)) :=
  let T := connValue L (wholeBase f U)
  ConcreteCategory.ofHom (C := ModuleCat.{u} ((Zar).obj U).left.unop)
    (X := fiber L.P ((Zar).obj U)) (Y := jet_obj f L.P ((Zar).obj U))
    { toFun := fun x => (x,T x)
      map_add' := fun x y => Prod.ext rfl (map_add T x y)
      map_smul' := fun a x => Prod.ext rfl (connValue_leibniz L U a x) }

private theorem jet_naturality {U V : X.AffineZariskiSite} (g : V ⟶ U)
    (x : fiber L.P ((Zar).obj U)) :
    jetApp L V (L.P.map ((Zar).map g).op x) =
      (jet_jet f L.P).map ((Zar).map g).op (jetApp L U x) := by
  obtain ⟨v,rfl⟩ := (L.s U).surjective x
  refine Prod.ext rfl ?_
  refine (congrArg (connValue L (wholeBase f V)) (L.restrict g v).symm).trans ?_
  refine (connValue_apply L (wholeBase f V) _).trans ?_
  refine (connValue_restrict L (wholeBase f V) (wholeBase f U) g le_rfl v).trans ?_
  exact congrArg ((L.P ⊗ forms_omega f).map ((Zar).map g).op)
    (connValue_apply L (wholeBase f U) v).symm

private def jetOpen : (Res).obj L.P ⟶ (Res).obj (jet_jet f L.P) where
  app U := jetApp L U.unop
  naturality {_ _} g := ModuleCat.hom_ext (LinearMap.ext (jet_naturality L g.unop))

private theorem jetOpen_connection (c : Chart₀) (v : c.sections M.sheaf) :
    tensorSections L c (M.conn.nabla c v) =
      Prod.snd ((jetOpen L).app (op (show X.AffineZariskiSite from c.U)) (L.s c.U v)) := by
  let U : X.AffineZariskiSite := c.U
  let b := wholeBase f U
  let Q := L.P ⊗ forms_omega f
  have h := connValue_restrict L c b (𝟙 U) le_top v
  have hi : M.sheaf.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map (𝟙 U)).op v = v := by
    rw [CategoryTheory.Functor.map_id, op_id]
    exact M.sheaf.val.map_id_apply _ _
  refine (congrArg (fun z => tensorSections L c (M.conn.nabla c z)) hi.symm).trans (h.trans ?_)
  refine Eq.trans ?_ (connValue_apply L b v).symm
  rw [CategoryTheory.Functor.map_id, op_id]
  exact Q.map_id_apply _ _

private theorem jetOpen_split :
    jetOpen L ≫ (Res).map (jet_proj f L.P) = 𝟙 _ :=
  PresheafOfModules.hom_ext (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private def makeObjects (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
    [Smooth f] (R : ∀ M, OpenModel f N M) : ExtensionData f N where
  obj M := jet_lift f (R M).P (R M).cart (jetOpen (R M)) (jetOpen_split (R M))
  sections M := (R M).s
  scalar M := (R M).scalar
  restrict M := (R M).restrict
  connection M c := ⟨tensorSections (R M) c, tensorSections_exact _ _, fun v =>
    (jetOpen_connection (R M) c v).trans
      (jet_lift_open f (R M).P (R M).cart (jetOpen (R M)) (jetOpen_split (R M)) _ _).symm⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The étale realizations of
the bundles and their connections exist simultaneously. -/
public theorem etaleObjects_nonempty (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N : AllOrders.Normalized G) [Smooth f] : Nonempty (EtaleObjects f N) :=
  ⟨(makeObjects f N (fun M => (openModel_nonempty f N M).some)).toObjects⟩

end AffineConnection
end Masullo.ADIV.UncompletedCoefficientComparison.Realization
