module

public import Masullo.PartIV.Chapter2.FixedVectorRank
import Masullo.PartIV.Chapter2.HigherDirectImages_Decalage_Imports

/-! Complete IV.2.5.3, p. 427. Removing décalage after derived sections.

The upper truncation preserves the degree under consideration. A common lower bound
lets us compare both truncations by maps whose composites are nonzero scalar multiples. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Eta
open CategoryTheory Limits CochainComplex CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
section
variable {R : Type 1} [CommRing R] {C : Type*} [Category C] [Abelian C] [Linear R C]
variable {A B : CochainComplex C ℤ}

structure Scale (t : R) (A B : CochainComplex C ℤ) where
  j (n : ℤ) : B.X n ⟶ A.X n
  k (n : ℤ) : A.X n ⟶ B.X n
  mono (n : ℤ) : Mono (j n)
  kj (n : ℤ) : k n ≫ j n = t • 𝟙 _
  jj (n : ℤ) : j n ≫ A.d n (n+1) = t • (B.d n (n+1) ≫ j (n+1))
  kd (n : ℤ) : k n ≫ B.d n (n+1) ≫ j (n+1) = A.d n (n+1)

variable {t : R} (D : Scale t A B)
include D

private theorem transferGE (l : ℤ) [ha : A.IsGE l] : B.IsGE l := by
  rw [isGE_iff] at ha ⊢
  intro n hn
  have he := (A.exactAt_iff' (n-1) n (n+1) (by simp) (by simp)).mp (ha n hn)
  rw [B.exactAt_iff' (n-1) n (n+1) (by simp) (by simp),
    ShortComplex.exact_iff_exact_up_to_refinements]
  intro M y hy
  change y ≫ B.d n (n+1) = 0 at hy
  have h : (y ≫ D.j n) ≫ A.d n (n+1) = 0 := by
    rw [Category.assoc, D.jj, Linear.comp_smul, ← Category.assoc, hy, zero_comp, smul_zero]
  obtain ⟨N, p, hp, z, hz⟩ := he.exact_up_to_refinements (y ≫ D.j n) h
  refine ⟨N, p, hp, z ≫ D.k (n-1), ?_⟩
  change p ≫ y = (z ≫ D.k (n-1)) ≫ B.d (n-1) n
  have := D.mono n
  apply (cancel_mono (D.j n)).mp
  have hkd := D.kd (n-1)
  rw [sub_add_cancel] at hkd
  rw [Category.assoc, hz, Category.assoc, Category.assoc, hkd]
  rfl

omit D in
def toLower (t : R) (j : ∀ n, B.X n ⟶ A.X n)
    (hj : ∀ n, j n ≫ A.d n (n+1) = t • (B.d n (n+1) ≫ j (n+1))) (l : ℤ) :
    B ⟶ A.truncGE l where
  f n := t ^ (n-l+1).toNat • (j n ≫ (A.πTruncGE l).f n)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    by_cases hn : n+1 < l
    · exact ((A.truncGE l).isZero_of_isStrictlyGE l _ hn).eq_of_tgt _ _
    rw [Linear.smul_comp, Category.assoc, (A.πTruncGE l).comm,
      ← Category.assoc, hj, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      smul_smul, ← pow_succ, show (n-l+1).toNat + 1 = (n+1-l+1).toNat by omega]

def fromUpper (i : ℤ) : A.truncLE i ⟶ B where
  f n := t ^ (i-n+1).toNat • ((A.ιTruncLE i).f n ≫ D.k n)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    by_cases hn : i < n
    · exact ((A.truncLE i).isZero_of_isStrictlyLE i _ hn).eq_of_src _ _
    have := D.mono (n+1)
    apply (cancel_mono (D.j (n+1))).mp
    rw [Linear.smul_comp, Linear.smul_comp, Category.assoc, Category.assoc, D.kd,
      Linear.comp_smul, Linear.smul_comp, Category.assoc, Category.assoc,
      D.kj, Linear.comp_smul, Linear.comp_smul, Category.comp_id,
      ← (A.ιTruncLE i).comm, smul_smul, ← pow_succ,
      show (i-(n+1)+1).toNat + 1 = (i-n+1).toNat by omega]

private theorem factors (i l : ℤ) :
    (∃ (u : A.truncLE i ⟶ B) (v : B ⟶ A.truncGE l),
        u ≫ v = t ^ (i-l+3).toNat • (A.ιTruncLE i ≫ A.πTruncGE l)) ∧
    (∃ (Z : CochainComplex C ℤ) (u : B.truncLE i ⟶ Z) (v : Z ⟶ B.truncGE l),
        u ≫ v = t ^ (i-l+4).toNat • (B.ιTruncLE i ≫ B.πTruncGE l) ∧
        Nonempty (Z ≅ (A.truncLE (i+1)).truncGE l)) := by
  constructor
  · refine ⟨fromUpper D i, toLower t D.j D.jj l, ?_⟩
    ext n
    by_cases hlo : n < l
    · exact ((A.truncGE l).isZero_of_isStrictlyGE l _ hlo).eq_of_tgt _ _
    by_cases hhi : i < n
    · exact ((A.truncLE i).isZero_of_isStrictlyLE i _ hhi).eq_of_src _ _
    change (t ^ (i-n+1).toNat • ((A.ιTruncLE i).f n ≫ D.k n)) ≫
      (t ^ (n-l+1).toNat • (D.j n ≫ (A.πTruncGE l).f n)) =
      t ^ (i-l+3).toNat • ((A.ιTruncLE i).f n ≫ (A.πTruncGE l).f n)
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc (D.k n),
      D.kj, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      smul_smul, smul_smul, ← pow_add, ← pow_succ]
    congr 2
    omega
  · have hlift (n : ℤ) : ∃ g : (B.truncLE i).X n ⟶ (A.truncLE (i+1)).X n,
        g ≫ (A.ιTruncLE (i+1)).f n = (B.ιTruncLE i).f n ≫ D.j n := by
      by_cases hn : i < n
      · exact ⟨0, ((B.truncLE i).isZero_of_isStrictlyLE i _ hn).eq_of_src _ _⟩
      have := A.isIso_ιTruncLE_f_of_lt (i+1) n (by omega)
      exact ⟨((B.ιTruncLE i).f n ≫ D.j n) ≫ inv ((A.ιTruncLE (i+1)).f n), by simp⟩
    choose g hg using hlift
    have hgj (n : ℤ) : g n ≫ (A.truncLE (i+1)).d n (n+1) =
        t • ((B.truncLE i).d n (n+1) ≫ g (n+1)) := by
      have : Mono ((A.ιTruncLE (i+1)).f (n+1)) := by
        dsimp only [ιTruncLE]
        infer_instance
      apply (cancel_mono ((A.ιTruncLE (i+1)).f (n+1))).mp
      rw [Category.assoc, ← (A.ιTruncLE (i+1)).comm, ← Category.assoc, hg,
        Category.assoc, D.jj, Linear.comp_smul, (B.ιTruncLE i).comm_assoc,
        Linear.smul_comp, Category.assoc, hg]
    refine ⟨_, toLower t g hgj l, truncGEMap (fromUpper D (i+1)) l, ?_, ⟨Iso.refl _⟩⟩
    ext n
    by_cases hlo : n < l
    · exact ((B.truncGE l).isZero_of_isStrictlyGE l _ hlo).eq_of_tgt _ _
    by_cases hhi : i < n
    · exact ((B.truncLE i).isZero_of_isStrictlyLE i _ hhi).eq_of_src _ _
    have hnat := congrArg (fun f => HomologicalComplex.Hom.f f n)
      (πTruncGE_naturality (fromUpper D (i+1)) l)
    dsimp only [HomologicalComplex.comp_f] at hnat
    have hjk : D.j n ≫ D.k n = t • 𝟙 _ := by
      have := D.mono n
      apply (cancel_mono (D.j n)).mp
      rw [Category.assoc, D.kj, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
    change (t ^ (n-l+1).toNat • (g n ≫ ((A.truncLE (i+1)).πTruncGE l).f n)) ≫ _ =
      t ^ (i-l+4).toNat • ((B.ιTruncLE i).f n ≫ (B.πTruncGE l).f n)
    rw [Linear.smul_comp, Category.assoc, hnat]
    dsimp only [fromUpper]
    rw [Linear.smul_comp, Linear.comp_smul, ← Category.assoc, ← Category.assoc, hg,
      Category.assoc _ (D.j n) (D.k n), hjk, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
      smul_smul, smul_smul, ← pow_add, ← pow_succ]
    congr 2
    omega

omit D in
private theorem rank_le [IsDomain R] {M N P : ModuleCat.{1} R} (u : M ⟶ N) (v : N ⟶ P)
    (e : M ⟶ P) [IsIso e] (ht : t ≠ 0) (h : u ≫ v = t • e) :
    Module.rank R M ≤ Module.rank R N := by
  rw [Module.rank_def]
  refine ciSup_le' fun s => ?_
  let w : s.val → M := Subtype.val
  have hi : LinearIndependent R w := s.property
  have hv : LinearIndependent R (u.hom ∘ w) := by
    apply LinearIndependent.of_comp (v ≫ inv e).hom
    have he : u ≫ v ≫ inv e = t • 𝟙 _ := by
      rw [← Category.assoc, h, Linear.smul_comp, IsIso.hom_inv_id]
    change LinearIndependent R ((u ≫ v ≫ inv e).hom ∘ w)
    rw [he]
    exact hi.smul_of_isRightRegular (w := fun _ => t) fun _ => mul_left_injective₀ ht
  exact hv.cardinal_le_rank

private theorem sameRank [IsDomain R] (ht : t ≠ 0) (i l : ℤ) (hli : l ≤ i) [hA : A.IsGE l]
    (H : CochainComplex C ℤ ⥤ ModuleCat.{1} R)
    (hι : ∀ (K : CochainComplex C ℤ) (m : ℤ), i ≤ m → IsIso (H.map (K.ιTruncLE m)))
    (hπ : ∀ (K : CochainComplex C ℤ) [K.IsGE l], IsIso (H.map (K.πTruncGE l)))
    (hsm : ∀ (K : CochainComplex C ℤ) [K.IsGE l] (r : R),
      H.map (r • 𝟙 K) = r • 𝟙 _) :
    Module.rank R (H.obj A) = Module.rank R (H.obj B) := by
  have hB := transferGE D l
  have hπA := hπ A
  have hπB := hπ B
  have hιA := hι A i le_rfl
  have hιB := hι B i le_rfl
  have hιA' := hι A (i+1) (by omega)
  have : (A.truncLE (i+1)).IsGE l := by
    rw [isGE_iff] at hA ⊢
    intro n hn
    exact (quasiIsoAt_iff_exactAt' (A.ιTruncLE (i+1)) n (hA n hn)).mp
      (A.quasiIsoAt_ιTruncLE _ _ (by omega))
  have hπA' := hπ (A.truncLE (i+1))
  have haux (K : CochainComplex C ℤ) [K.IsGE l] (r : R) :
      H.map (r • (K.ιTruncLE i ≫ K.πTruncGE l)) =
        r • (H.map (K.ιTruncLE i) ≫ H.map (K.πTruncGE l)) := by
    rw [show r • (K.ιTruncLE i ≫ K.πTruncGE l) =
        K.ιTruncLE i ≫ (r • 𝟙 _) ≫ K.πTruncGE l by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul],
      H.map_comp, H.map_comp, hsm, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  obtain ⟨⟨u, v, huv⟩, ⟨Z, f, g, hfg, ⟨e⟩⟩⟩ := factors D i l
  apply le_antisymm
  · rw [← (asIso (H.map (A.ιTruncLE i))).toLinearEquiv.rank_eq]
    apply rank_le (H.map u) (H.map v) (H.map (A.ιTruncLE i) ≫ H.map (A.πTruncGE l))
      (pow_ne_zero (i-l+3).toNat ht)
    rw [← H.map_comp, huv, haux]
  · let E := H.mapIso e ≪≫ (asIso (H.map ((A.truncLE (i+1)).πTruncGE l))).symm ≪≫
      asIso (H.map (A.ιTruncLE (i+1)))
    rw [← (asIso (H.map (B.ιTruncLE i))).toLinearEquiv.rank_eq, ← E.toLinearEquiv.rank_eq]
    apply rank_le (H.map f) (H.map g) (H.map (B.ιTruncLE i) ≫ H.map (B.πTruncGE l))
      (pow_ne_zero (i-l+4).toNat ht)
    rw [← H.map_comp, hfg, haux]

end

open Stacks.DerivedFunctor
open DerivedCategory (Q Qh)
section
variable {R : Type 1} [CommRing R] {C : Type*} [Category C] [Abelian C]
    [IsGrothendieckAbelian.{1} C] (F : C ⥤ ModuleCat.{1} R) [F.Additive]

-- As in StacksFrontier BoundedAmplitude, use exactness at the K-injective resolutions.
private theorem tr : ∃ _ : (totalRightDerived F).CommShift ℤ,
    (totalRightDerived F).IsTriangulated := by
  let α := (homotopyMap F).totalRightDerivedUnit Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  let := Functor.IsRightDerivedFunctor.commShift (totalRightDerived F) α
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) ℤ
  exact ⟨inferInstance, isTriangulated_of_isRightDerivedFunctor
    Stacks.Injectives.exists_kInjective_resolution_of_grothendieck (homotopyMap F) _ α⟩

def hyper (i : ℤ) :=
  Q ⋙ totalRightDerived F ⋙ DerivedCategory.homologyFunctor _ i

private theorem topIso [EnoughInjectives C] (i : ℤ) (A : CochainComplex C ℤ) (m : ℤ) (hi : i ≤ m) :
    IsIso ((hyper F i).map (A.ιTruncLE m)) := by
  obtain ⟨_, _⟩ := tr F
  let T := DerivedCategory.triangleOfSES (A.shortComplexTruncLE_shortExact m)
  have h := (totalRightDerived F).map_distinguished T
    (DerivedCategory.triangleOfSES_distinguished _)
  let T' := (totalRightDerived F).mapTriangle.obj T
  have hZ : T.obj₃.IsGE (m+1) := by
    apply DerivedCategory.TStructure.t.isGE_of_iso
      (asIso (Q.map (A.shortComplexTruncLEX₃ToTruncGE m (m+1)))).symm
  have hz : T'.obj₃.IsGE (m+1) := isGE_totalRightDerived_obj F T.obj₃ _
  have : Epi ((DerivedCategory.homologyFunctor _ i).map T'.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ h i]
    exact (DerivedCategory.isZero_of_isGE T'.obj₃ (m+1) i (by omega)).eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor _ i).map T'.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ h (i - 1) i (by omega)]
    exact (DerivedCategory.isZero_of_isGE T'.obj₃ (m+1) (i - 1) (by omega)).eq_of_src _ _
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ i).map T'.mor₁)

def comp :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ⟶ Q ⋙ totalRightDerived F :=
  Functor.whiskerLeft _ (DerivedCategory.quotientCompQhIso _).inv ≫
  Functor.whiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv Qh ≫
  Functor.whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    ((homotopyMap F).totalRightDerivedUnit Qh
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))) ≫
  Functor.whiskerRight (DerivedCategory.quotientCompQhIso C).hom (totalRightDerived F)

instance isIso_comp_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso ((comp F).app I) := by
  have := isIso_totalRightDerivedUnit_app_of_isKInjective F I
  dsimp only [comp, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

def toHyper (i : ℤ) : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor _ _ i ⟶ hyper F i :=
  Functor.whiskerLeft _ (DerivedCategory.homologyFunctorFactors _ i).inv ≫
    Functor.whiskerRight (comp F) (DerivedCategory.homologyFunctor _ i)

instance isIso_toHyper_app (i : ℤ) (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso ((toHyper F i).app I) := by
  change IsIso ((DerivedCategory.homologyFunctorFactors _ i).inv.app
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
      (DerivedCategory.homologyFunctor _ i).map ((comp F).app I))
  infer_instance

private theorem hyper_smul [Linear R C] [F.Linear R] (i : ℤ) (K : CochainComplex C ℤ) (r : R) :
    (hyper F i).map (r • 𝟙 K) = r • 𝟙 _ := by
  obtain ⟨I, q, hI, hq⟩ := Stacks.Injectives.exists_kInjective_resolution_of_grothendieck K
  have h : (hyper F i).map (r • 𝟙 I) = r • 𝟙 _ := by
    apply (cancel_epi ((toHyper F i).app I)).mp
    rw [← NatTrans.naturality, Linear.comp_smul, Category.comp_id]
    dsimp only [Functor.comp_map]
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp]
    exact congrArg (r • ·) (Category.id_comp ((toHyper F i).app I))
  have : IsIso ((hyper F i).map q) := by
    dsimp only [hyper, Functor.comp_map]
    infer_instance
  apply (cancel_mono ((hyper F i).map q)).mp
  rw [← Functor.map_comp, show (r • 𝟙 K) ≫ q = q ≫ (r • 𝟙 I) by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id],
    Functor.map_comp, h, Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

private theorem hyper_rank [Linear R C] [IsDomain R] [F.Linear R] [EnoughInjectives C]
    {t : R} (ht : t ≠ 0) {A B : CochainComplex C ℤ} (D : Scale t A B)
    (i l : ℤ) (hli : l ≤ i) [A.IsGE l] :
    Module.rank R ((hyper F i).obj A) = Module.rank R ((hyper F i).obj B) := by
  refine sameRank D ht i l hli (hyper F i) (topIso F i) ?_ (fun K _ => hyper_smul F i K)
  intro K _
  dsimp only [hyper, Functor.comp_map]
  infer_instance

end

section
variable {W : Type} [CommRing W] {U : Type 1} [Category.{0} U] {J : GrothendieckTopology U}

private theorem lift_smul (t : (ULift.{1} W)) {A B : (Sheaf J (ModuleCat.{1} (ULift.{1} W)))} (j : B ⟶ A)
    (hinj : ∀ V, Function.Injective (j.hom.app V))
    (h : ∀ V (a : A.obj.obj V), t • a ∈ Set.range (j.hom.app V)) :
    ∃ k : A ⟶ B, k ≫ j = t • 𝟙 A := by
  choose f hf using h
  let v (V : Uᵒᵖ) : A.obj.obj V ⟶ B.obj.obj V := ModuleCat.ofHom
    { toFun := f V
      map_add' := fun a b => hinj V (by rw [map_add, hf, hf, hf, smul_add])
      map_smul' := fun r a => hinj V (by
        rw [map_smul, hf, hf, smul_comm]
        rfl) }
  have hv (V) : v V ≫ j.hom.app V = t • 𝟙 (A.obj.obj V) := by
    exact ModuleCat.hom_ext (LinearMap.ext (hf V))
  have hnat {V W} (p : V ⟶ W) : A.obj.map p ≫ v W = v V ≫ B.obj.map p := by
    have : Mono (j.hom.app W) := (ModuleCat.mono_iff_injective _).mpr (hinj W)
    apply (cancel_mono (j.hom.app W)).mp
    rw [Category.assoc, hv, Category.assoc, j.hom.naturality,
        ← Category.assoc, hv, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  exact ⟨⟨⟨v, fun _ _ => hnat⟩⟩, Sheaf.hom_ext (NatTrans.ext (funext hv))⟩

private theorem makeScale (t : (ULift.{1} W)) {A B : CochainComplex (Sheaf J (ModuleCat.{1} (ULift.{1} W))) ℤ}
    (j : ∀ n, B.X n ⟶ A.X n)
    (hj : ∀ i V, IsSMulRegular ((A.X i).obj.obj V) t ∧ Function.Injective ((j i).hom.app V) ∧
      (∀ z, (A.d i (i+1)).hom.app V ((j i).hom.app V z) =
        t • (j (i+1)).hom.app V ((B.d i (i+1)).hom.app V z)) ∧
      ∀ z, z ∈ Set.range ((j i).hom.app V) ↔ ∃ y, (A.d i (i+1)).hom.app V z = t • y) :
    Nonempty (Scale t A B) := by
  have hh (n : ℤ) : ∃ k : A.X n ⟶ B.X n, k ≫ j n = t • 𝟙 _ := by
    apply lift_smul t (j n) fun V => (hj n V).2.1
    intro V a
    exact ((hj n V).2.2.2 _).mpr ⟨_, map_smul _ t a⟩
  choose k hk using hh
  have he (n : ℤ) : j n ≫ A.d n (n+1) = t • (B.d n (n+1) ≫ j (n+1)) :=
    Sheaf.hom_ext (NatTrans.ext (funext fun V =>
      ModuleCat.hom_ext (LinearMap.ext (hj n V).2.2.1)))
  refine ⟨⟨j, k, ?_, hk, he, ?_⟩⟩
  · intro n
    constructor
    intro Z x y hxy
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    have : Mono ((j n).hom.app V) := (ModuleCat.mono_iff_injective _).mpr (hj n V).2.1
    exact (cancel_mono ((j n).hom.app V)).mp (congrArg (fun a => a.hom.app V) hxy)
  · intro n
    have hw : t • (k n ≫ B.d n (n+1) ≫ j (n+1)) = t • A.d n (n+1) := by
      rw [← Linear.comp_smul, ← he, ← Category.assoc, hk, Linear.smul_comp, Category.id_comp]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (hj (n+1) V).1 (congrArg (fun a => a.hom.app V z) hw)

end

open AlgebraicGeometry Masullo.ADIII
section
variable {V : Type} [CommRing V] [IsDomain V] {Y : Scheme.{0}} {π : V}
variable {K L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))}
    {g g' : ℕ → DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))}
    {e p q : ℕ}

private theorem etaRank (F : Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⥤
    ModuleCat.{1} (ULift.{1} V)) [F.Additive] [F.Linear (ULift.{1} V)]
    [IsGrothendieckAbelian.{1} (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))]
    (D : DecalageComparisons π K L g g' e p q) (hπ : π ≠ 0)
    (i l : ℤ) (hli : l ≤ i)
    (X : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))))
    (n : ℕ) [X.IsGE l] :
    let H := totalRightDerived F ⋙ DerivedCategory.homologyFunctor _ i
    Module.rank (ULift.{1} V) (H.obj X) =
      Module.rank (ULift.{1} V) (H.obj ((D.eta n).obj X)) := by
  intro H
  obtain ⟨A, B, a, b, j, hj⟩ := D.model n X
  have : A.IsGE l := (DerivedCategory.isGE_Q_obj_iff _ _).mp
    (DerivedCategory.TStructure.t.isGE_of_iso a.symm _)
  obtain ⟨s⟩ := makeScale ((ULift.up π : ULift.{1} V) ^ n) j hj
  have : EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))) :=
    IsGrothendieckAbelian.enoughInjectives
  have hπ' : (ULift.up π : ULift.{1} V) ≠ 0 := fun h => hπ (congrArg ULift.down h)
  exact (H.mapIso a).symm.toLinearEquiv.rank_eq.trans
    ((hyper_rank F (pow_ne_zero n hπ') s i l hli).trans (H.mapIso b).toLinearEquiv.rank_eq)

private theorem compareRank (F : Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⥤
    ModuleCat.{1} (ULift.{1} V)) [F.Additive] [F.Linear (ULift.{1} V)]
    [IsGrothendieckAbelian.{1} (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))]
    (D : DecalageComparisons π K L g g' e p q) (hπ : π ≠ 0)
    (i l : ℤ) (hli : l ≤ i) [K.IsGE l] [L.IsGE l] :
    let H := totalRightDerived F ⋙ DerivedCategory.homologyFunctor _ i
    Module.rank (ULift.{1} V) (H.obj K) = Module.rank (ULift.{1} V) (H.obj L) := by
  intro H
  exact (etaRank F D hπ i l hli K D.N).trans ((H.mapIso D.origin).toLinearEquiv.rank_eq.trans
    (etaRank F D hπ i l hli L _).symm)

end

section
variable {C : Type*} [Category C] [Abelian C]

private theorem coneInj (I : CochainComplex C ℤ) [I.IsKInjective] (f : I ⟶ I) :
    (mappingCone f).IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal]
  have h := (CochainComplex.isKInjective_iff_rightOrthogonal I).mp inferInstance
  exact ObjectProperty.ext_of_isTriangulatedClosed₃
    (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) h h

private theorem coneGE (I : CochainComplex C ℤ) (l : ℤ) [I.IsGE l] (f : I ⟶ I) :
    (mappingCone f).IsGE (l-1) := by
  have hi := (DerivedCategory.isGE_Q_obj_iff I l).mpr inferInstance
  rw [← DerivedCategory.isGE_Q_obj_iff]
  apply DerivedCategory.TStructure.t.isGE₂ _
    (rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished f))
  · exact DerivedCategory.TStructure.t.isGE_of_ge (Q.obj I) _ l (by omega)
  · exact DerivedCategory.TStructure.t.isGE_shift (Q.obj I) l 1 _ (by omega)

private theorem productGE [HasProductsOfShape ℕ C] (X : ℕ → CochainComplex C ℤ) (l : ℤ)
    (hX : ∀ n, (X n).IsKInjective) (hl : ∀ n, (X n).IsGE l) :
    (∏ᶜ X).IsGE l := by
  rw [← DerivedCategory.isGE_Q_obj_iff]
  apply (DerivedCategory.TStructure.t.isGE_iff_orthogonal (l-1) l (by omega) _).mpr
  intro Z f hZ
  let K := Q.objPreimage Z
  let e := Q.objObjPreimageIso Z
  apply (cancel_epi e.hom).mp
  apply (Stacks.Injectives.KInjectiveProduct.product_repr_derived X hX K).injective
  funext n
  change (e.hom ≫ f) ≫ Q.map (Pi.π X n) = (e.hom ≫ 0) ≫ Q.map (Pi.π X n)
  have : (Q.obj (X n)).IsGE l := (DerivedCategory.isGE_Q_obj_iff _ _).mpr (hl n)
  rw [Category.assoc, DerivedCategory.TStructure.t.zero (f ≫ Q.map (Pi.π X n))
    (l-1) l (by omega), comp_zero, comp_zero, zero_comp]

private theorem completionGE (l : ℤ) [HasProductsOfShape ℕ C] {R : Type 1} [CommRing R] [Linear R C]
    (t : R) (I : CochainComplex C ℤ) [I.IsGE l] [I.IsKInjective] :
    (derivedElemCompletion t I).IsGE (l-1) := by
  have hz : (∏ᶜ derivedElemStage t I).IsGE (l-1) :=
    productGE _ _ (fun n => coneInj I (t ^ (n+1) • 𝟙 I)) (fun n => coneGE I l _)
  let f := derivedElemOneMinusShift t I
  have := coneGE _ (l-1) f
  exact (mappingCone f).isGE_shift (l-1-1) (-1) (l-1) (by omega)

end

section
variable {C : Type*} [Category C] [Abelian C]
private theorem completionResGE (l : ℤ) [HasProductsOfShape ℕ C] {R : Type 1} [CommRing R] [Linear R C]
    (t : R) (J : KResolutions C) (K : CochainComplex C ℤ) [K.IsGE l] :
    (Q.obj (derivedElemCompletion t (J.J.obj K))).IsGE (l-1) := by
  have hq := J.qi K
  have hI := J.inj K
  have : (Q.obj ((𝟭 _).obj K)).IsGE l := (DerivedCategory.isGE_Q_obj_iff K l).mpr inferInstance
  have : (J.J.obj K).IsGE l := (DerivedCategory.isGE_Q_obj_iff _ _).mp
    (DerivedCategory.TStructure.t.isGE_of_iso (asIso (Q.map (J.ι.app K))) l)
  exact (DerivedCategory.isGE_Q_obj_iff _ _).mpr (completionGE l t _)
end

section
open NumberField IsDedekindDomain Opposite
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

private theorem formsGE (x : PlaceIndex F H) (X : Sm) :
    (Q.obj (formsC (g := g) x X)).IsGE (-1) := by
  dsimp only [formsC]
  apply completionResGE 0

local notation "S" => PowerSeries (𝓞 H)
-- Use the nonnegative model on the deformation site and then reduce before completing.
private theorem push_zero (X : Sm) :
    (deformationPushforwardFunctor G X).PreservesZeroMorphisms := by
  obtain ⟨P, hp, he⟩ := deformationPushforwardFunctor_def G X
  have : P.PreservesZeroMorphisms := by
    constructor
    intro A B
    apply NatTrans.ext
    funext U
    change (P ⋙ (evaluation _ _).obj U).map (0 : A ⟶ B) = 0
    rw [he U.unop]
    simp only [Functor.comp_map, Functor.map_zero]
  rw [hp]
  infer_instance

private theorem crisModel (x : PlaceIndex F H) (X : Sm) :
    let V := x.w.adicCompletionIntegers H
    let J := (exists_formalSiteKResolutions x.w X V).some
    ∃ K : CochainComplex (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} V))) ℤ, K.IsStrictlyGE (-1) ∧
      Nonempty (Q.obj (derivedElemCompletion (ULift.up π[x]) (J.J.obj K)) ≅
        Q.obj (completedRamifiedCrisComplex G x.liesOver π[x] X)) := by
  intro V J
  let D := PowerSeries V
  let Z := formalSiteFibre x.w X
  let Φ := sheafExtendScalars (X := X.obj.left) (localDiscMap x.w) ⋙ onFormalSite x.w X D
  let P := (Φ.mapHomologicalComplex (.up ℤ)).obj
    ((deformationPushforwardComplexFunctor G X).obj (hPowerSubsheaf G X 0))
  have hP : CochainComplex.IsStrictlyGE P 0 := by
    have := push_zero G X
    dsimp only [P]
    rw [deformationPushforwardComplexFunctor_def]
    dsimp only [Functor.comp_obj, ComplexShape.Embedding.extendFunctor_obj]
    infer_instance
  let res := sheafRestrictScalars (X := Z) (PowerSeries.C (R := V))
  let K := (res.mapHomologicalComplex (.up ℤ)).obj
    (derivedElemStage (ULift.up (PowerSeries.X : D)) P 0)
  have hK : CochainComplex.IsStrictlyGE K (-1) := by
    have : (derivedElemStage (ULift.up (PowerSeries.X : D)) P 0).IsStrictlyGE (-1) :=
      isStrictlyGE_mappingCone _ 0 0 (-1)
    infer_instance
  have : Module.IsTorsionFree V D := Module.IsTorsionFree.of_smul_eq_zero (fun r p h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun h' => PowerSeries.C_injective (h'.trans (map_zero _).symm)) id)
  have hf : (PowerSeries.C (R := V)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨a⟩ := formalSiteCompletion_of_specialFibre Z π[x] hf
    (exists_formalSiteKResolutions x.w X D).some J P K (Iso.refl _)
  obtain ⟨b⟩ := completedRamifiedCris_iso_specialFibre G x.liesOver π[x]
    (localUniformizer_irreducible (canonicalLocalGround g x.liesOver) _
      (canonicalLocalUniformizer_irreducible x.v)) X
  refine ⟨K, hK, ⟨a ≪≫ ?_⟩⟩
  dsimp only [lubinTateComplex, filteredLubinTateComplex] at b
  rw [formalDeformationResolution_def] at b
  exact b.symm

private theorem crisGE (x : PlaceIndex F H) (X : Sm) :
    (Q.obj (completedRamifiedCrisComplex G x.liesOver π[x] X)).IsGE (-2) := by
  obtain ⟨K, hk, ⟨e⟩⟩ := crisModel G x X
  have := completionResGE (-1) (ULift.up π[x])
    (exists_formalSiteKResolutions x.w X (x.w.adicCompletionIntegers H)).some K
  exact DerivedCategory.TStructure.t.isGE_of_iso e ((-1 : ℤ)-1)

def gamma (w : HeightOneSpectrum (𝓞 H)) (X : Sm) (V : Type) [CommRing V] :
    Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⥤
      ModuleCat.{1} (ULift.{1} V) :=
  let Y := formalSiteFibre w X
  let pt : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance
  sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⋙
    (evaluation _ _).obj (op pt)

instance gamma_add (w : HeightOneSpectrum (𝓞 H)) (X : Sm) (V : Type) [CommRing V] :
    (gamma w X V).Additive where
  map_add := by intros; rfl

instance gamma_lin (w : HeightOneSpectrum (𝓞 H)) (X : Sm) (V : Type) [CommRing V] :
    (gamma w X V).Linear (ULift.{1} V) where
  map_smul := by intros; rfl

private theorem resolutionIso {C : Type*} [Category C] [Abelian C] [IsGrothendieckAbelian.{1} C]
    {R : Type 1} [CommRing R] (Φ : C ⥤ ModuleCat.{1} R) [Φ.Additive] (J : KResolutions C)
    (K : CochainComplex C ℤ) :
    Nonempty (Q.obj ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (J.J.obj K)) ≅
      (totalRightDerived Φ).obj (Q.obj K)) := by
  have := J.inj K
  have := J.qi K
  exact ⟨asIso ((comp Φ).app (J.J.obj K)) ≪≫
    (totalRightDerived Φ).mapIso (asIso (Q.map (J.ι.app K))).symm⟩

/-- Derived sections of the completed relative forms on the formal étale site. -/
@[expose] public def formsSections (x : PlaceIndex F H) (X : Sm) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H))) :=
  let V := x.w.adicCompletionIntegers H
  let Y := formalSiteFibre x.w X
  let pt : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance
  let Γét := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⋙
    (evaluation _ _).obj (op pt)
  Q.obj ((Γét.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((exists_formalSiteKResolutions x.w X V).some.J.obj (formsC (g := g) x X)))

/-- Paper: Complete IV.2.5.3, p. 427. Sheaf décalage preserves ranks after taking
derived sections. Factor multiples of the truncation maps in each direction. -/
public theorem cris_rank (x : PlaceIndex F H) (X : Sm) (i : ℕ)
    (D : sheafComparisons G x X (formsC (g := g) x X)) :
    let V := x.w.adicCompletionIntegers H
    let H' := DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} V)) (i : ℤ)
    Module.rank (ULift.{1} V) (H'.obj (completedCrisSections G x X)) =
      Module.rank (ULift.{1} V) (H'.obj (formsSections (g := g) x X)) := by
  intro V H'
  let A := Sheaf (formalSiteFibre x.w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))
  let : IsGrothendieckAbelian.{1} A := Sheaf.isGrothendieckAbelian_of_small _ _
  let J := (exists_formalSiteKResolutions x.w X V).some
  let Φ := gamma x.w X V
  have hb := crisGE G x X
  have hf := formsGE (g := g) x X
  have := DerivedCategory.TStructure.t.isGE_of_ge (Q.obj (formsC (g := g) x X)) (-2) (-1)
    (by decide)
  have hπ := (localUniformizer_irreducible (canonicalLocalGround g x.liesOver) _
    (canonicalLocalUniformizer_irreducible x.v)).ne_zero
  obtain ⟨a⟩ := resolutionIso Φ J (completedRamifiedCrisComplex G x.liesOver π[x] X)
  obtain ⟨b⟩ := resolutionIso Φ J (formsC (g := g) x X)
  exact (H'.mapIso a).toLinearEquiv.rank_eq.trans
    ((compareRank Φ D hπ i (-2) (by omega)).trans (H'.mapIso b).symm.toLinearEquiv.rank_eq)

end
end Masullo.PartIV.Shtukas.DirectImage.Eta
