module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_JointMap
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Ordinary and derived reduction modulo a regular pair

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). For complexes whose terms are regular
for the pair `(b, p)`, a map is an isomorphism on the derived fibre exactly when it is a
quasi-isomorphism after the ordinary quotient modulo the pair in each degree.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open CategoryTheory CategoryTheory.Limits Pretriangulated CochainComplex HomologicalComplex
open PrimewiseComparisonUncompleted DerivedCategory
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard

universe u v

section Quotient
variable {A : Type u} [CommRing A] (b p : A)

private def modScalar : ModuleCat.{v} A ⥤ ModuleCat.{v} A where
  obj M := ModuleCat.of A (QuotSMulTop b M)
  map f := ModuleCat.ofHom (QuotSMulTop.map b f.hom)
  map_id M := ModuleCat.hom_ext (QuotSMulTop.map_id b M)
  map_comp f g := ModuleCat.hom_ext (QuotSMulTop.map_comp b g.hom f.hom)

private instance modScalarAdd : (modScalar b).Additive where
  map_add {M N f g} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rfl

private def toMod (M : ModuleCat.{v} A) : M →ₗ[A] (modScalar b).obj M := Submodule.mkQ (b • ⊤)

private theorem toMod_surj (M : ModuleCat.{v} A) : Function.Surjective (toMod b M) :=
  Submodule.mkQ_surjective _

private theorem toMod_zero (M : ModuleCat.{v} A) (x : M) :
    toMod b M x = 0 ↔ ∃ y, x = b • y := by
  change Submodule.Quotient.mk x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, eq_comm]

/-- The ordinary quotient of a module by `b`, and then by `p`. -/
def fibre : ModuleCat.{v} A ⥤ ModuleCat.{v} A := modScalar b ⋙ modScalar p

theorem fibre_additive : (fibre.{u,v} b p).Additive :=
  inferInstanceAs (modScalar b ⋙ modScalar p).Additive

/-- The projection of a module onto its ordinary fibre. -/
def toFibre (M : ModuleCat.{v} A) : M →ₗ[A] (fibre b p).obj M :=
  (toMod p _).comp (toMod b M)

theorem toFibre_surjective (M : ModuleCat.{v} A) : Function.Surjective (toFibre b p M) :=
  (toMod_surj p _).comp (toMod_surj b _)

theorem toFibre_zero (M : ModuleCat.{v} A) (x : M) :
    toFibre b p M x = 0 ↔ ∃ y z : M, x = p • y + b • z := by
  change toMod p _ (toMod b M x) = 0 ↔ _
  rw [toMod_zero]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := toMod_surj b M y
    rw [← map_smul, ← sub_eq_zero, ← map_sub, toMod_zero] at hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨y, z, by rw [add_comm, ← hz, sub_add_cancel]⟩
  · rintro ⟨y, z, rfl⟩
    exact ⟨toMod b M y, by rw [map_add, (toMod_zero _ _ _).mpr ⟨z, rfl⟩, add_zero, map_smul]⟩

theorem toFibre_natural {M M' : ModuleCat.{v} A} (g : M ⟶ M') (x : M) :
    ((fibre b p).map g).hom (toFibre b p M x) = toFibre b p M' (g.hom x) := by rfl

local notation "F(" r ")" => Functor.mapHomologicalComplex (modScalar r) (ComplexShape.up ℤ)

private def project (X : CochainComplex (ModuleCat.{v} A) ℤ) : X ⟶ (F(b)).obj X where
  f i := ModuleCat.ofHom (toMod b (X.X i))
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem project_exact (X : CochainComplex (ModuleCat.{v} A) ℤ)
    (h : ∀ i, IsSMulRegular (X.X i) b) :
    ∃ w : (b • 𝟙 X) ≫ project b X = 0,
      (ShortComplex.mk (b • 𝟙 X) (project b X) w).ShortExact := by
  have hex (i : ℤ) : Function.Exact (fun x : X.X i => b • x) ((project b X).f i) := by
    intro x
    change toMod b _ x = 0 ↔ _
    rw [toMod_zero]
    simp only [Set.mem_range, eq_comm]
  have w : (b • 𝟙 X) ≫ project b X = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => ((hex i) _).mpr ⟨x, rfl⟩)
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  exact ModuleCat.shortComplex_shortExact _ (hex i) (h i) (toMod_surj b _)

private theorem project_zero (X : CochainComplex (ModuleCat.{v} A) ℤ) :
    IsIso (project (0 : A) X) := by
  suffices h : ∀ i, IsIso ((project (0 : A) X).f i) from
    HomologicalComplex.Hom.isIso_of_components _
  intro i
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero (toMod 0 (X.X i))).mpr fun x hx => ?_, toMod_surj _ _⟩
  obtain ⟨y, hy⟩ := (toMod_zero _ _ x).mp hx
  exact hy.trans (zero_smul _ _)

private theorem cone_regular {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) b) (hY : ∀ i, IsSMulRegular (Y.X i) b) (i : ℤ) :
    IsSMulRegular ((mappingCone f).X i) b := by
  let a := homotopyCofiber.XIsoBiprod f i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
  apply (a.toLinearEquiv.isSMulRegular_congr b).mpr
  exact fun _ _ h => Prod.ext (hX _ (congrArg Prod.fst h)) (hY _ (congrArg Prod.snd h))

private theorem second_regular {X : ModuleCat.{v} A} (h : JointRegular b p X) :
    IsSMulRegular ((modScalar b).obj X) p := by
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro x hx
  obtain ⟨x, rfl⟩ := toMod_surj b X x
  rw [← map_smul, toMod_zero] at hx
  exact (toMod_zero _ _ _).mpr (h.second _ _ hx.choose_spec)


private theorem scalar_Q (X : CochainComplex (ModuleCat.{v} A) ℤ) :
    Q.map (b • 𝟙 X) = b • 𝟙 (Q.obj X) := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

private theorem invert_iff (X : CochainComplex (ModuleCat.{v} A) ℤ)
    (h : ∀ i, IsSMulRegular (X.X i) p) :
    IsIso (p • 𝟙 (Q.obj X)) ↔ IsZero (Q.obj ((F(p)).obj X)) := by
  obtain ⟨w, hw⟩ := project_exact p X h
  rw [← scalar_Q]
  exact (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hw)).symm

private theorem cone_zero_iff {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y) :
    IsZero (Q.obj (mappingCone f)) ↔ QuasiIso f := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished f)

private def fibreCone {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y) :
    (F(p)).obj ((F(b)).obj (mappingCone f)) ≅ mappingCone ((F(p)).map ((F(b)).map f)) :=
  (F(p)).mapIso (mappingCone.mapHomologicalComplexIso f (modScalar b)) ≪≫
    mappingCone.mapHomologicalComplexIso ((F(b)).map f) (modScalar p)

private theorem mod_regular {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, JointRegular b p (X.X i)) (hY : ∀ i, JointRegular b p (Y.X i)) (i : ℤ) :
    IsSMulRegular (((F(b)).obj (mappingCone f)).X i) p :=
  (((HomologicalComplex.eval _ _ i).mapIso
    (mappingCone.mapHomologicalComplexIso f (modScalar b))).toLinearEquiv.isSMulRegular_congr
      p).mpr (cone_regular p ((F(b)).map f) (fun j => second_regular b p (hX j))
        (fun j => second_regular b p (hY j)) i)

private theorem ordinary_iff {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, JointRegular b p (X.X i)) (hY : ∀ i, JointRegular b p (Y.X i)) :
    IsIso (p • 𝟙 (Q.obj ((F(b)).obj (mappingCone f)))) ↔
      QuasiIso ((F(p)).map ((F(b)).map f)) := by
  rw [invert_iff p _ (mod_regular b p f hX hY), ← cone_zero_iff]
  exact (Q.mapIso (fibreCone b p f)).isZero_iff

private theorem mod_acyclic (Z : CochainComplex (ModuleCat.{v} A) ℤ)
    (h : b = 0 ∨ ∀ i, IsSMulRegular (Z.X i) b) (hz : QuasiIso (b • 𝟙 Z)) :
    IsZero (Q.obj ((F(b)).obj Z)) := by
  have hq : IsIso (b • 𝟙 (Q.obj Z)) := by
    rw [← scalar_Q]
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hz
  rcases h with rfl | h
  · have := project_zero Z
    have hz : IsZero (Q.obj Z) := by
      rw [IsZero.iff_id_eq_zero]
      have h0 := IsIso.hom_inv_id ((0 : A) • 𝟙 (Q.obj Z))
      rw [← h0]
      simp only [zero_smul, zero_comp]
    exact hz.of_iso (Q.mapIso (asIso (project (0 : A) Z)).symm)
  · exact (invert_iff b Z h).mp hq

private theorem scalar_transport {C : Type*} [Category* C] [Preadditive C] [Linear A C] {X Y : C}
    (e : X ≅ Y) (h : IsIso (p • 𝟙 X)) : IsIso (p • 𝟙 Y) := by
  have he : p • 𝟙 Y = e.inv ≫ (p • 𝟙 X) ≫ e.hom := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  rw [he]
  infer_instance

/-- The derived fibre test on iterated cones gives a quasi-isomorphism on ordinary fibres. The
cones are given up to isomorphism. -/
theorem fibre_of_cones {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, JointRegular b p (X.X i)) (hY : ∀ i, JointRegular b p (Y.X i))
    {Z B : CochainComplex (ModuleCat.{v} A) ℤ} (e : Z ≅ mappingCone f)
    (e' : B ≅ mappingCone (p • 𝟙 Z)) (h : QuasiIso (b • 𝟙 B)) :
    haveI := fibre_additive.{u,v} b p
    QuasiIso (((fibre b p).mapHomologicalComplex (.up ℤ)).map f) := by
  have hb : b = 0 ∨ ∀ i, IsSMulRegular (Z.X i) b := by
    by_cases h0 : b = 0
    · exact Or.inl h0
    · exact Or.inr fun i => (((HomologicalComplex.eval _ _ i).mapIso
        e).toLinearEquiv.isSMulRegular_congr b).mpr (cone_regular b f
          (fun i => (hX i).first.resolve_left h0) (fun i => (hY i).first.resolve_left h0) i)
  have h' : QuasiIso (b • 𝟙 (mappingCone (p • 𝟙 Z))) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, scalar_Q] at h ⊢
    exact scalar_transport b (Q.mapIso e') h
  have hz := mod_acyclic b _ (hb.imp_right fun hr => cone_regular b (p • 𝟙 Z) hr hr) h'
  have hm : (F(b)).map (p • 𝟙 Z) = p • 𝟙 ((F(b)).obj Z) := by
    ext i : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := toMod_surj b _ x
    rfl
  have hp : IsIso (p • 𝟙 (Q.obj ((F(b)).obj Z))) := by
    rw [← scalar_Q, DerivedCategory.isIso_Q_map_iff_quasiIso, ← hm, ← cone_zero_iff]
    exact hz.of_iso (Q.mapIso (mappingCone.mapHomologicalComplexIso _ (modScalar b)).symm)
  exact (ordinary_iff b p f hX hY).mp (scalar_transport p (Q.mapIso ((F(b)).mapIso e)) hp)

end Quotient

section Closed
variable {A : Type u} [CommRing A] {b p : A}

local notation "F(" r ")" => Functor.mapHomologicalComplex (modScalar r) (ComplexShape.up ℤ)

/-- A quasi-isomorphism on ordinary fibres gives an isomorphism on the derived fibre. -/
theorem closed_of_fibre {X Y : CochainComplex (ModuleCat.{u+1} A) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, JointRegular b p (X.X i)) (hY : ∀ i, JointRegular b p (Y.X i))
    (h : haveI := fibre_additive.{u,u+1} b p
      QuasiIso (((fibre b p).mapHomologicalComplex (.up ℤ)).map f)) :
    ClosedFibreIso b p (Q.map f) := by
  let Z := mappingCone f
  have hp := (ordinary_iff b p f hX hY).mpr h
  let t := Q.mapTriangle.obj (mappingCone.triangle f)
  refine ⟨Q.obj Z, t.mor₂, t.mor₃,
    DerivedCategory.mappingCone_triangle_distinguished f, ?_⟩
  by_cases hb : b = 0
  · subst b
    have := project_zero Z
    have hp' : IsIso (p • 𝟙 (Q.obj Z)) := by
      let w := Q.map (project (0 : A) Z)
      rw [← isIso_comp_right_iff _ w, Linear.smul_comp, Category.id_comp,
        ← Category.comp_id w, ← Linear.comp_smul]
      have : IsIso (p • 𝟙 (Q.obj ((F(0)).obj Z))) := hp
      infer_instance
    obtain ⟨W, g, d, hT⟩ := distinguished_cocone_triangle ((0 : A) • 𝟙 (Q.obj Z))
    refine ⟨W, g, d, hT, ?_⟩
    let T := Triangle.mk ((0 : A) • 𝟙 (Q.obj Z)) g d
    let φ : T ⟶ T := Triangle.homMk T T (p • 𝟙 _) (p • 𝟙 _) (p • 𝟙 _)
      (by simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id])
      (by simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id])
      (by simp only [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
        Linear.smul_comp, Category.id_comp, Category.comp_id])
    exact isIso₃_of_isIso₁₂ φ hT hT hp' hp'
  · obtain ⟨w, hw⟩ := project_exact b Z (cone_regular b f
      (fun i => (hX i).first.resolve_left hb) (fun i => (hY i).first.resolve_left hb))
    refine ⟨Q.obj ((F(b)).obj Z), Q.map (project b Z), DerivedCategory.triangleOfSESδ hw,
      ?_, hp⟩
    rw [← scalar_Q]
    exact DerivedCategory.triangleOfSES_distinguished hw

end Closed

end Masullo.ADIV.CompletedSiteAlgebras
