module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import StacksFrontier.Homology.CompositeCollapse
import Masullo.PartIII.Chapter4.LubinTateCrystals_Derived_Imports

/-! Complete III.4.3.5.1, p. 335. Natural comparison of derived sections
with the derived limit using two acyclicity tests. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.ChartLimit
open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open Stacks.RightDerivedComp
attribute [local instance] HasDerivedCategory.standard

variable {C D A L : Type*} [Category* C] [Category* D] [Category* A] [Category* L]
    [Abelian D] [Abelian A] [Abelian L]

/-- Extract injective presentations from functorial resolutions. -/
theorem enough (J : Resolutions A) : EnoughInjectives A where
  presentation X := by
    let I : InjectiveResolution X :=
      { cocomplex := J.I.obj X, ι := J.ι.app X, quasiIso := J.qi X, injective := J.inj X }
    exact ⟨⟨_, I.injective 0, I.ι.f 0, mono_of_isLimit_fork I.isLimitKernelFork⟩⟩

local notation "emb" => ComplexShape.embeddingUpNat

section Compare
variable [EnoughInjectives A] (G : C ⥤ A) (V : C ⥤ CochainComplex A ℕ)
    (u : G ⋙ single₀ _ ⟶ V) (J : Resolutions A)
    (T : A ⥤ L) [T.Additive] [PreservesFiniteLimits T]

private theorem compare (hu : ∀ c, QuasiIso (u.app c))
    (hv : ∀ c n, acyclic T ((V.obj c).X n)) :
    Nonempty (V ⋙ T.mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ ⋙ Q ≅
      G ⋙ J.I ⋙ T.mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ ⋙ Q) := by
  have hi (c : C) : ∀ n, Injective ((J.I.obj (G.obj c)).X n) := J.inj _
  choose f hf using fun c ↦ exists_desc_of_quasiIso (u.app c) (J.ι.app (G.obj c))
  let P := T.mapHomologicalComplex (.up ℕ)
  have hq (c : C) : QuasiIso (extendMap (P.map (f c)) emb) := by
    have : QuasiIso (u.app c ≫ f c) := by rw [hf]; exact J.qi _
    have : QuasiIso (f c) := quasiIso_of_comp_left (u.app c) (f c)
    apply (quasiIso_extendMap_iff _ _).mpr
    exact quasiIso_mapHomologicalComplex_map_of_acyclic T _ (hv c)
      (fun n ↦ acyclic_of_injective T _)
  refine ⟨NatIso.ofComponents (fun c ↦ asIso (Q.map (extendMap (P.map (f c)) emb))) ?_⟩
  intro c d a
  have he : u.app c ≫ (V.map a ≫ f d) = u.app c ≫ (f c ≫ J.I.map (G.map a)) := by
    rw [← Category.assoc, ← u.naturality, Category.assoc, hf, ← Category.assoc,
      hf, ← J.ι.naturality]
    rfl
  obtain ⟨h⟩ := nonempty_homotopy_of_precomp_quasiIso (u.app c) (β₁ := V.map a ≫ f d)
    (β₂ := f c ≫ J.I.map (G.map a)) (Homotopy.ofEq he)
  have hh := Q_map_eq_of_homotopy L ((T.mapHomotopy h).extend emb)
  rw [Functor.map_comp, Functor.map_comp, extendMap_comp, extendMap_comp, Q.map_comp, Q.map_comp] at hh
  exact hh

end Compare

/-- Apply the acyclic resolution comparison after a restriction functor.
The augmentation must be a quasi-isomorphism on the selected objects and
restriction of injectives must be acyclic for the second functor. -/
theorem compare_restriction [EnoughInjectives A] (F : C ⥤ D) (E : D ⥤ A) [E.Additive]
    (S : D ⥤ L) [S.PreservesZeroMorphisms] (T : A ⥤ L) [T.Additive] [PreservesFiniteLimits T]
    (R : Resolutions D) (J : Resolutions A) (e : S ≅ E ⋙ T)
    (hu : ∀ c, QuasiIso ((E.mapHomologicalComplex _).map (R.ι.app (F.obj c))))
    (hi : ∀ I : D, Injective I → acyclic T (E.obj I)) :
    Nonempty (F ⋙ R.I ⋙ S.mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ ⋙ Q ≅
      F ⋙ E ⋙ J.I ⋙ T.mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ ⋙ Q) := by
  let V := F ⋙ R.I ⋙ E.mapHomologicalComplex (.up ℕ)
  let u : (F ⋙ E) ⋙ single₀ _ ⟶ V :=
    Functor.whiskerLeft F ((singleMapHomologicalComplex E (.up ℕ) 0).inv ≫
      Functor.whiskerRight R.ι (E.mapHomologicalComplex _))
  have h (c : C) : QuasiIso (u.app c) := by
    have := hu c
    exact inferInstanceAs (QuasiIso ((singleMapHomologicalComplex E (.up ℕ) 0).inv.app (F.obj c) ≫
      (E.mapHomologicalComplex _).map (R.ι.app (F.obj c))))
  obtain ⟨a⟩ := compare (F ⋙ E) V u J T h (fun c n ↦ hi _ (R.inj (F.obj c) n))
  exact ⟨Functor.isoWhiskerLeft (F ⋙ R.I) (Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso e.symm (.up ℕ)).symm
    ((emb).extendFunctor _ ⋙ Q)) ≪≫ a⟩

end Masullo.ADIII.LTCrystals.ChartLimit
