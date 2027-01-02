module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Binary
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.LaurentCover.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.GlobalSections
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.IsSheafFor

/-!
# The sheaf equalizer for two Laurent opens

Paper: Complete I.3.5.3.1, pp. 102–103.
Use the sheaf condition on the two Laurent opens and identify sections
on the whole space, the opens and their overlap with their respective
complete Tate rings.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

open CategoryTheory TopologicalSpace TauCeti TauCeti.ValuationSpectrum PairOfDefinition
open scoped Classical

section

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  {P : PairOfDefinition A} {O : Subring A}

local notation "L(" U ")" => presentationLimit (P := P) O U
local notation "res" => presentationLimitMap (P := P) (Aplus := O)

private theorem uniquePair (hO : IsSheafyForEveryPresentation O) (hP : P.ringOfDefinition ≤ O)
    (U : Bool → Opens (spa O)) (cover : ∀ v : spa O, ∃ b, v ∈ U b)
    (x : ∀ b, L(U b))
    (hx : (res (inf_le_left : U true ⊓ U false ≤ U true)).hom.val (x true) =
      (res (inf_le_right : U true ⊓ U false ≤ U false)).hom.val (x false)) :
    ∃! a : L(⊤), ∀ b, (res (le_top : U b ≤ ⊤)).hom.val a = x b := by
  have h := Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
    (presentationLimitPresheaf P O ⋙ TopCommRingCat.isCompleteSeparated.ι)
    (forget _root_.TopCommRingCat)
    (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (hO.isSheaf P hP))
  have hs := (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp h
  refine (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap P
    (fun b => (le_top : U b ≤ ⊤))).mp (hs.isSheafFor _ ?_) x ?_
  · refine (Opens.mem_grothendieckTopology _).mpr fun v _ => ?_
    obtain ⟨b, hb⟩ := cover v
    exact ⟨_, _, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk b), hb⟩
  · rintro (_ | _) (_ | _)
    · rfl
    · have he := congrArg (res (le_of_eq (inf_comm (U false) (U true)))).hom.val hx.symm
      simpa only [presentationLimitMap_apply_presentationLimitMap_apply] using he
    · exact hx
    · rfl

private def coord (P : PairOfDefinition A) (O : Subring A) (U : Opens (spa O)) :
    A →+* presentationLimit (P := P) O U :=
  (toPresentationLimit (P := P) O U).hom.val.comp
    (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm).val

private theorem coord_map {U V : Opens (spa O)} (h : U ≤ V) (x : A) :
    (res h).hom.val (coord P O V x) = coord P O U x :=
  congrArg (fun f => f.hom.val
    ((eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm).val x))
    (toPresentationLimit_comp_presentationLimitMap (P := P) O h)

private theorem coord_top (P : PairOfDefinition A) (hO : IsSheafyForEveryPresentation O) :
    Function.Bijective (coord P O ⊤) := by
  have := isIso_toPresentationLimit_top (P := P) O hO.isRingOfIntegralElements.isPowerBounded_of_mem
  let e := asIso (toPresentationLimit (P := P) O ⊤)
  let t := (eqToIso (CompleteSeparatedTopCommRingCat.of_obj A)).symm ≪≫
    TopCommRingCat.isCompleteSeparated.ι.mapIso e
  exact ⟨Function.LeftInverse.injective t.hom_inv_id_apply,
    Function.RightInverse.surjective t.inv_hom_id_apply⟩

private theorem realization {J : Set Bool} {a : A} (hO : IsSheafyForEveryPresentation O)
    (P : PairOfDefinition A) (U : Opens (spa O)) (T : Finset A) (s : A) (ht : 1 ∈ T)
    (hu : U = spaBasicOpen O T s)
    (test : ∀ {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
      [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E] (l : A →+* E),
        (∀ b ∈ J, Fits b (l a)) ↔
          ∃ u : IsUnit (l s), ∀ t ∈ T, IsPowerBounded (l t * ↑u.unit⁻¹)) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (i : A →+* B) (e : B ≃+* presentationLimit (P := P) O U),
      Piece J a i ∧ Continuous e ∧ Continuous e.symm ∧ ∀ x, e (i x) = coord P O U x := by
  subst U
  have hop : IsOpen (Ideal.span (T : Set A) : Set A) :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ht) ▸ isOpen_univ
  have hd := hasDenominatorPower_of_isOpen_span P T s (Localization.Away s) hop
  let p : Presentation P := ⟨T, s, hd⟩
  let _ := locUniformSpace P T s _ hd
  have := isUniformAddGroup_locUniformSpace P T s _ hd
  have := isTopologicalRing_locUniformSpace P T s _ hd
  have := isHuberRing_completion_locTopology P T s _ hd
  have hj := pieceLoc P T s _ hd test
  let B := UniformSpace.Completion (Localization.Away s)
  have : IsTateRing B := IsTateRing.of_continuous hj.cont
  let hpow := hO.isRingOfIntegralElements.isPowerBounded_of_mem
  let q := presentationLimitRationalIso O hpow p hop
  let e := (eqToIso (completionLocObj_obj P T s _ hd)).symm ≪≫
    TopCommRingCat.isCompleteSeparated.ι.mapIso q.symm
  let r : B ≃+* presentationLimit (P := P) O (spaBasicOpen O T s) :=
    RingEquiv.ofRingHom e.hom.val e.inv.val
      (RingHom.ext fun x => e.inv_hom_id_apply x) (RingHom.ext fun x => e.hom_inv_id_apply x)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, r, hj, e.hom.property, e.inv.property, fun x => ?_⟩
  have eq := toCompletionLocObjHom_comp_presentationLimitRationalIso_inv O hpow p hop
  have eqx := congrArg (fun g => eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
    g.hom) eq
  simp only [ObjectProperty.FullSubcategory.comp_hom, Presentation.toCompletionLocObjHom_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at eqx
  exact congrArg (fun g => g.val x) eqx

private theorem overlap (O : Subring A) (a : A) :
    laurentCoverOpen O a true ⊓ laurentCoverOpen O a false =
      spaBasicOpen O {a * a, 1} a := by
  ext v
  let x := (v.val.valuation a)
  have e : 1 ≤ x → (x * x ≤ x ↔ x ≤ 1) := by
    intro h
    simpa only [one_mul] using (mul_le_mul_iff_left₀ (zero_lt_one.trans_le h) (b := x) (c := 1))
  simp [laurentCoverOpen, ← valuation_le_iff, v.property, ← show x = v.val.valuation a from rfl]
  tauto

variable {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
  [UniformSpace B] [UniformSpace C] [UniformSpace D]
  [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
  [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
  [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [T2Space B] [T2Space C] [T2Space D]

private theorem restrictMap {U V : Opens (spa O)} (h : V ≤ U)
    {i : A →+* B} {d : A →+* D} (e : B ≃+* L(U)) (r : D ≃+* L(V))
    (he : Continuous e) (hr : Continuous r.symm)
    (ei : ∀ x, e (i x) = coord P O U x) (ed : ∀ x, r (d x) = coord P O V x) :
    ∃ f : B →+* D, Continuous f ∧ f.comp i = d ∧ ∀ b, r (f b) = (res h).hom.val (e b) := by
  let f := r.symm.toRingHom.comp ((res h).hom.val.comp e.toRingHom)
  have eq (b : B) : r (f b) = (res h).hom.val (e b) := r.apply_symm_apply _
  refine ⟨f, hr.comp ((res h).hom.property.comp he), RingHom.ext fun x => r.injective ?_, eq⟩
  rw [RingHom.comp_apply, eq, ei, ed, coord_map]

private theorem fromSections [IsStronglyNoetherian B] [IsStronglyNoetherian C]
    (hO : IsSheafyForEveryPresentation O) (hP : P.ringOfDefinition ≤ O)
    (U : Bool → Opens (spa O)) (cover : ∀ v : spa O, ∃ b, v ∈ U b)
    {a : A} {i : A →+* B} {j : A →+* C} {d : A →+* D}
    (hi : Piece {true} a i) (hj : Piece {false} a j) (hd : Piece Set.univ a d)
    (e : B ≃+* L(U true)) (q : C ≃+* L(U false)) (r : D ≃+* L(U true ⊓ U false))
    (he : Continuous e) (hq : Continuous q) (hr : Continuous r.symm)
    (ei : ∀ x, e (i x) = coord P O (U true) x)
    (ej : ∀ x, q (j x) = coord P O (U false) x)
    (ed : ∀ x, r (d x) = coord P O (U true ⊓ U false) x) : IsStronglyNoetherian A := by
  obtain ⟨f, hf, ef, h₁⟩ := restrictMap inf_le_left e r he hr ei ed
  obtain ⟨g, hg, eg, h₂⟩ := restrictMap inf_le_right q r hq hr ej ed
  have htop := coord_top P hO
  refine binary hi hj hd f g hf hg ef eg ?_ ?_
  · intro x y ex
    have eq : ∀ b, coord P O (U b) x = coord P O (U b) y := by
      rintro (_ | _)
      · rw [← ej, ← ej, show j x = j y from congrArg Prod.snd ex]
      · rw [← ei, ← ei, show i x = i y from congrArg Prod.fst ex]
    have h := uniquePair hO hP U cover (fun b => coord P O (U b) y) (by rw [coord_map, coord_map])
    exact htop.1 (h.unique (fun b => (coord_map le_top x).trans (eq b)) (fun _ => coord_map _ y))
  · intro b c h
    let z : ∀ t, L(U t) := fun t => Bool.rec (motive := fun t => L(U t)) (q c) (e b) t
    obtain ⟨y, hy, _⟩ := uniquePair hO hP U cover z
      ((h₁ b).symm.trans ((congrArg r h).trans (h₂ c)))
    obtain ⟨x, rfl⟩ := htop.2 y
    refine ⟨x, e.injective ?_, q.injective ?_⟩
    · rw [ei, ← coord_map (le_top : U true ≤ ⊤), hy]
    · rw [ej, ← coord_map (le_top : U false ≤ ⊤), hy]

/-- A sheafy Tate pair is strongly Noetherian when both Laurent pieces are.
The quantifiers permit any presentation of either piece. -/
theorem strongOfSides (hO : IsSheafyForEveryPresentation O) (a : A)
    (sides : ∀ (b : Bool) (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
      [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
      (i : A →+* B), Piece {b} a i → IsStronglyNoetherian B) :
    IsStronglyNoetherian A := by
  obtain ⟨P, hP, _⟩ := hO.exists_compatible_isSheaf
  let U := laurentCoverOpen O a
  obtain ⟨B, _, _, _, _, _, _, _, i, e, hi, he, _, ei⟩ :=
    realization (J := {true}) (a := a) hO P (U true) {a, 1} 1 (by simp)
      rfl (fun l => fitsInner a l)
  obtain ⟨C, _, _, _, _, _, _, _, j, q, hj, hq, _, ej⟩ :=
    realization (J := {false}) (a := a) hO P (U false) {1} a (by simp)
      rfl (fun l => fitsOuter a l)
  obtain ⟨D, _, _, _, _, _, _, _, d, r, hd, _, hr, ed⟩ :=
    realization (J := Set.univ) (a := a) hO P (U true ⊓ U false) {a * a, 1} a (by simp)
      (overlap O a) (fun l => fitsBoth a l)
  have := sides true B i hi
  have := sides false C j hj
  refine fromSections hO hP U ?_ hi hj hd e q r he hq hr ei ej ed
  intro v
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (spa_subset_iUnion_laurentCover O a v.property)
  exact ⟨b, mem_spaBasicOpen.mpr hb⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
