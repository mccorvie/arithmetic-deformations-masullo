module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Basic
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Masullo.PartIII.Chapter4.LubinTateCrystals.Completions
import Masullo.PartIII.Chapter4.LubinTateCrystals_Reduction_Imports

/-! Complete, Theorem III.4.3.5.1, pp. 334–335. Principal reduction of the Roos complex
of a tower of diagrams, natural in the coefficients. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.ChartLimit
open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped Pointwise TensorProduct
attribute [local instance] HasDerivedCategory.standard

section Reduction

variable {R B : Type 1} [CommRing R] [CommRing B] (q : R →+* B) (t : R)

private theorem extendLeft : (ModuleCat.extendScalars.{1, 1, 1} q).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).isLeftAdjoint

attribute [local instance] extendLeft

section Principal

-- The unit of extension to a principal quotient is reduction modulo the generator.
private theorem unit_exact (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (N : ModuleCat.{1} R) :
    Function.Exact (fun x : N ↦ t • x) ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.app N) ∧
      Function.Surjective ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.app N) := by
  let : Algebra R B := q.toAlgebra
  let a : R →ₐ[R] B := Algebra.ofId R B
  have ha : Function.Surjective a := hs
  have hker : RingHom.ker a = Ideal.span {t} := hk
  let e := Ideal.quotientKerAlgEquivOfSurjective ha
  let w := (e.toLinearEquiv.rTensor N).symm.trans
    (TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a))
  let u := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.app N
  have hj (x : N) : w (u x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a)
      ((e.toLinearEquiv.symm.rTensor N) ((1 : B) ⊗ₜ[R] x)) = _
    rw [LinearEquiv.rTensor_tmul, show e.toLinearEquiv.symm (1 : B) = 1 from map_one e.symm,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hz : u x = 0 ↔ w (u x) = 0 :=
      ⟨fun h ↦ (congrArg w h).trans w.map_zero, fun h ↦ w.injective (h.trans w.map_zero.symm)⟩
    change u x = 0 ↔ _
    rw [hz, hj, Submodule.Quotient.mk_eq_zero, hker,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (w y)
    exact ⟨x, w.injective ((hj x).trans hx)⟩

private def unitMap (K : CochainComplex (ModuleCat.{1} R) ℤ) :
    K ⟶ ((ModuleCat.restrictScalars.{1, 1, 1} q).mapHomologicalComplex (.up ℤ)).obj
      (((ModuleCat.extendScalars.{1, 1, 1} q).mapHomologicalComplex (.up ℤ)).obj K) where
  f i := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.app (K.X i)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.naturality (K.d i j)).symm

private theorem unit_shortExact (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (K : CochainComplex (ModuleCat.{1} R) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ w : (t • 𝟙 K) ≫ unitMap q K = 0,
      (ShortComplex.mk (t • 𝟙 K) (unitMap q K) w).ShortExact := by
  have w : (t • 𝟙 K) ≫ unitMap q K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((unit_exact q t hs hk (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hsur⟩ := unit_exact q t hs hk (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hsur

-- A quasi-isomorphism between termwise regular complexes remains one modulo t.
private theorem quasiIso_mod (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    {P K : CochainComplex (ModuleCat.{1} R) ℤ} (f : P ⟶ K) [QuasiIso f]
    (hP : ∀ i, IsSMulRegular (P.X i) t) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    QuasiIso (((ModuleCat.extendScalars.{1, 1, 1} q).mapHomologicalComplex (.up ℤ)).map f) := by
  obtain ⟨wP, sP⟩ := unit_shortExact q t hs hk P hP
  obtain ⟨wK, sK⟩ := unit_shortExact q t hs hk K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := ((ModuleCat.restrictScalars.{1, 1, 1} q).mapHomologicalComplex (.up ℤ)).map
        (((ModuleCat.extendScalars.{1, 1, 1} q).mapHomologicalComplex (.up ℤ)).map f)
      comm₁₂ := by
        change f ≫ (t • 𝟙 K) = (t • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit.naturality (f.f i)).symm }
  have hf : IsIso (DerivedCategory.Q.map f) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars.{1, 1, 1} q)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hf hf)

private theorem comparison_iso (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (ht : IsRegular t) (K : CochainComplex (ModuleCat.{1} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    IsIso ((derivedExtensionScalarsGeneral.{1, 1, 1} q).comparison.app K) := by
  let L := derivedExtensionScalarsGeneral.{1, 1, 1} q
  obtain ⟨P, f, hP, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{1, 1} K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) t :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular ht
  have hq := quasiIso_mod q t hs hk f hreg hK
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral.{1, 1, 1} q).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) :=
    L.functor.map_isIso (DerivedCategory.Q.map f)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app K) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

end Principal

section Families

variable {I : Type 1} [Category.{0} I] {J : Type 1} [Category.{1} J]
    (A : ℕ → J ⥤ I) (s : (n : ℕ) → A (n + 1) ⟶ A n)
    (G : I ⥤ ModuleCat.{1} R)

/-- Compatible families of sections on the tower at a fixed diagram index. -/
@[expose] def families (j : J) : Submodule R (∀ n, G.obj ((A n).obj j)) where
  carrier := {x | ∀ n, G.map ((s n).app j) (x (n + 1)) = x n}
  add_mem' := fun hx hy n ↦ (map_add (G.map ((s n).app j)).hom _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  zero_mem' := fun n ↦ map_zero (G.map ((s n).app j)).hom
  smul_mem' := fun a _ hx n ↦ (map_smul (G.map ((s n).app j)).hom a _).trans (congrArg (a • ·) (hx n))

/-- The limit over orders, with the maps of presentations and simplices. -/
@[expose] def diagram : J ⥤ ModuleCat.{1} R where
  obj j := ModuleCat.of R (families A s G j)
  map {j k} f := ModuleCat.ofHom
    (X := ModuleCat.of R (families A s G j)) (Y := ModuleCat.of R (families A s G k))
    { toFun x := ⟨fun n ↦ G.map ((A n).map f) (x.val n), fun n ↦ by
        rw [← ModuleCat.comp_apply, ← G.map_comp, (s n).naturality, G.map_comp,
          ModuleCat.comp_apply, x.property]⟩
      map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
      map_smul' a _ := Subtype.ext (funext fun n ↦ map_smul (G.map ((A n).map f)).hom a _) }
  map_id j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    change G.map ((A n).map (𝟙 j)) (x.val n) = x.val n
    rw [(A n).map_id, G.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    change G.map ((A n).map (f ≫ g)) (x.val n) = _
    rw [(A n).map_comp, G.map_comp]
    rfl

/-- Functoriality in a presheaf of coefficients. -/
@[expose] def diagrams : (I ⥤ ModuleCat.{1} R) ⥤ (J ⥤ ModuleCat.{1} R) where
  obj := diagram A s
  map {G G'} φ :=
    { app j := ModuleCat.ofHom
        (X := ModuleCat.of R (families A s G j)) (Y := ModuleCat.of R (families A s G' j))
        { toFun x := ⟨fun n ↦ φ.app _ (x.val n), fun n ↦ by
            rw [← ModuleCat.comp_apply, ← φ.naturality, ModuleCat.comp_apply, x.property]⟩
          map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
          map_smul' a _ := Subtype.ext (funext fun n ↦ map_smul (φ.app ((A n).obj j)).hom a _) }
      naturality j k f := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subtype.ext (funext fun n ↦
          ConcreteCategory.congr_hom (φ.naturality ((A n).map f)) (x.val n)) }
  map_id _ := NatTrans.ext (funext fun _ ↦ rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ rfl)

/-- The complex of the diagram after taking the ordinary limit over orders. -/
@[expose] def complex : (I ⥤ ModuleCat.{1} R) ⥤ CochainComplex (ModuleCat.{1} R) ℕ :=
  diagrams A s ⋙ Roos.complexFunctor

private theorem families_regular (j : J)
    (ht : ∀ n (x : G.obj ((A (n + 1)).obj j)), t • x = 0 → G.map ((s n).app j) x = 0) :
    IsSMulRegular (families A s G j) t := by
  intro x y e
  apply Subtype.ext
  funext n
  have he : t • x.val (n + 1) = t • y.val (n + 1) :=
    congrArg (fun z : families A s G j ↦ z.val (n + 1)) e
  have hz := ht n (x.val (n + 1) - y.val (n + 1)) (by rw [smul_sub, he, sub_self])
  rw [map_sub, x.property, y.property, sub_eq_zero] at hz
  exact hz

private theorem complex_regular
    (ht : ∀ j n (x : G.obj ((A (n + 1)).obj j)), t • x = 0 → G.map ((s n).app j) x = 0)
    (i : ℤ) : IsSMulRegular ((((complex A s).obj G).extend ComplexShape.embeddingUpNat).X i) t := by
  let K := (complex A s).obj G
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    apply ((K.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).toLinearEquiv.isSMulRegular_congr _).mpr
    exact IsSMulRegular.pi (f := fun σ : Fin (n + 1) ⥤ J ↦ ↥(families A s G (σ.obj (Fin.last n))))
      fun _ ↦ families_regular t A s G _ (ht _)
  · have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X
      ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
    exact Function.injective_of_subsingleton _

private def reduce (j : J) :
    (diagram A s G).obj j ⟶ (ModuleCat.restrictScalars.{1, 1, 1} q).obj
      ((diagram A s (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q)).obj j) :=
  ((diagrams A s).map (Functor.whiskerLeft G
    (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit)).app j

-- For a compatible multiple of t, shift an arbitrary list of divisors one step.
-- The compatibility defects are t-torsion and hence vanish after this shift.
private theorem reduce_exact (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (j : J) (ht : ∀ n (x : G.obj ((A (n + 1)).obj j)), t • x = 0 → G.map ((s n).app j) x = 0) :
    Function.Exact (fun x : (diagram A s G).obj j ↦ t • x) (reduce q A s G j) := by
  let u := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit
  let f := fun n ↦ (G.map ((s n).app j)).hom
  intro x
  constructor
  · intro hx
    have he (n : ℕ) : u.app (G.obj ((A n).obj j)) (x.val n) = 0 :=
      congrArg (fun z : families A s (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q) j ↦ z.val n) hx
    choose y hy using fun n ↦ ((unit_exact q t hs hk _).1 _).mp (he n)
    dsimp only at hy
    have hf (n : ℕ) : t • f n (y (n + 1)) = x.val n := by
      rw [← map_smul, hy]
      exact x.property n
    refine ⟨⟨fun n ↦ f n (y (n + 1)), fun n ↦ ?_⟩, Subtype.ext (funext hf)⟩
    have hz := ht n (f (n + 1) (y (n + 2)) - y (n + 1)) (by rw [smul_sub, hf, hy, sub_self])
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (funext fun n ↦ ((unit_exact q t hs hk _).1 _).mpr ⟨y.val n, rfl⟩)

-- Correct arbitrary representatives by t times a recursively chosen sequence.
private theorem reduce_onto (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (j : J) (hf : ∀ n, Function.Surjective (G.map ((s n).app j))) :
    Function.Surjective (reduce q A s G j) := by
  let u := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit
  let V := fun n ↦ G.obj ((A n).obj j)
  let f := fun n ↦ (G.map ((s n).app j)).hom
  intro z
  choose x hx using fun n ↦ (show ∃ x : V n, u.app (V n) x = z.val n from
    (unit_exact q t hs hk (V n)).2 (z.val n))
  have hd (n : ℕ) : u.app (V n) (f n (x (n + 1)) - x n) = 0 := by
    rw [map_sub, sub_eq_zero]
    refine (ConcreteCategory.congr_hom (u.naturality (G.map ((s n).app j))) (x (n + 1))).trans ?_
    exact ((congrArg ((G ⋙ ModuleCat.extendScalars.{1, 1, 1} q).map ((s n).app j)) (hx (n + 1))).trans
      (z.property n)).trans (hx n).symm
  choose c hc using fun n ↦ ((unit_exact q t hs hk _).1 _).mp (hd n)
  dsimp only at hc
  choose lift hl using hf
  let y : ∀ n, V n := Nat.rec (motive := fun n ↦ V n) 0 (fun n b ↦ lift n (b - c n))
  have hy (n : ℕ) : f n (y (n + 1)) = y n - c n := hl n _
  refine ⟨⟨fun n ↦ x n + t • y n, fun n ↦ ?_⟩, Subtype.ext (funext fun n ↦ ?_)⟩
  · change f n (x (n + 1) + t • y (n + 1)) = x n + t • y n
    rw [map_add, map_smul, hy, smul_sub, hc]
    abel
  · exact (map_add (u.app (V n)).hom (x n) (t • y n)).trans
      ((congrArg₂ (· + ·) (hx n) (((unit_exact q t hs hk (V n)).1 _).mpr ⟨y n, rfl⟩)).trans
        (add_zero _))

private def reduceDegree (n : ℕ) :
    ((complex A s).obj G).X n ⟶ (ModuleCat.restrictScalars.{1, 1, 1} q).obj
      (((complex A s).obj (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q)).X n) :=
  ((complex A s).map (Functor.whiskerLeft G
    (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit)).f n

-- The last-vertex formula for the Roos differential commutes with restriction of scalars.
private theorem reduce_comm (n : ℕ) :
    ((complex A s).obj G).d n (n + 1) ≫ reduceDegree q A s G (n + 1) =
      reduceDegree q A s G n ≫ (ModuleCat.restrictScalars.{1, 1, 1} q).map
        (((complex A s).obj (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q)).d n (n + 1)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let u := Functor.whiskerLeft G (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).unit
  refine (ConcreteCategory.congr_hom (((complex A s).map u).comm n (n + 1)).symm x).trans ?_
  funext σ
  exact (Roos.dₗ_apply (diagram A s (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q ⋙
    ModuleCat.restrictScalars.{1, 1, 1} q)) n (reduceDegree q A s G n x) σ).trans
    (Roos.dₗ_apply (diagram A s (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q)) n
      (reduceDegree q A s G n x) σ).symm

private def reducedMap :
    ((ModuleCat.extendScalars.{1, 1, 1} q).mapHomologicalComplex (.up ℕ)).obj
      ((complex A s).obj G) ⟶ (complex A s).obj (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q) where
  f n := ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).homEquiv _ _).symm
    (reduceDegree q A s G n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    let d := ((complex A s).obj G).d i (i + 1)
    let d' := ((complex A s).obj (G ⋙ ModuleCat.extendScalars.{1, 1, 1} q)).d i (i + 1)
    let a := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q
    exact (a.homEquiv_naturality_right_symm (reduceDegree q A s G i) d').symm.trans
      ((congrArg (a.homEquiv _ _).symm (reduce_comm q A s G i).symm).trans
        (a.homEquiv_naturality_left_symm d (reduceDegree q A s G (i + 1))))

private theorem reducedMap_naturality {G G' : I ⥤ ModuleCat.{1} R} (φ : G ⟶ G') :
    ((ModuleCat.extendScalars.{1, 1, 1} q).mapHomologicalComplex (.up ℕ)).map ((complex A s).map φ) ≫
        reducedMap q A s G' =
      reducedMap q A s G ≫ (complex A s).map
        (Functor.whiskerRight φ (ModuleCat.extendScalars.{1, 1, 1} q)) := by
  apply HomologicalComplex.hom_ext
  intro n
  let a := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q
  let f := ((complex A s).map φ).f n
  let f' := ((complex A s).map (Functor.whiskerRight φ (ModuleCat.extendScalars.{1, 1, 1} q))).f n
  refine (a.homEquiv_naturality_left_symm f (reduceDegree q A s G' n)).symm.trans
    ((congrArg (a.homEquiv _ _).symm ?_).trans
      (a.homEquiv_naturality_right_symm (reduceDegree q A s G n) f'))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact funext fun σ ↦ Subtype.ext (funext fun r ↦
    ConcreteCategory.congr_hom (a.unit.naturality (φ.app ((A r).obj (σ.obj (Fin.last n)))))
      ((x σ).val r))

-- Identify an adjoint map as an isomorphism by comparing the two quotient maps.
private theorem adjoint_iso (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    {V : ModuleCat.{1} R} {W : ModuleCat.{1} B}
    (p : V ⟶ (ModuleCat.restrictScalars.{1, 1, 1} q).obj W)
    (hp : Function.Exact (fun x : V ↦ t • x) p) (hp' : Function.Surjective p) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q).homEquiv V W).symm p) := by
  let a := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q
  let g := (a.homEquiv V W).symm p
  have e : a.unit.app V ≫ (ModuleCat.restrictScalars.{1, 1, 1} q).map g = p :=
    (a.homEquiv_unit V W g).symm.trans ((a.homEquiv V W).apply_symm_apply p)
  have he (x : V) : g (a.unit.app V x) = p x := ConcreteCategory.congr_hom e x
  obtain ⟨hex, hsur⟩ := unit_exact q t hs hk V
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    obtain ⟨v, rfl⟩ := hsur x
    obtain ⟨w, rfl⟩ := hsur y
    have hz : p (v - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (he v).symm.trans (h.trans (he w))
    have hu := (hex (v - w)).mpr ((hp _).mp hz)
    rwa [map_sub, sub_eq_zero] at hu
  · intro y
    obtain ⟨x, rfl⟩ := hp' y
    exact ⟨a.unit.app V x, he x⟩

private theorem reducedMap_iso (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (hf : ∀ j n, Function.Surjective (G.map ((s n).app j)))
    (ht : ∀ j n (x : G.obj ((A (n + 1)).obj j)), t • x = 0 → G.map ((s n).app j) x = 0) :
    IsIso (reducedMap q A s G) := by
  have hi (n : ℕ) : IsIso ((reducedMap q A s G).f n) := by
    refine adjoint_iso q t hs hk (reduceDegree q A s G n) ?_ ?_
    · intro x
      constructor
      · intro hx
        have hσ (σ : Fin (n + 1) ⥤ J) : reduce q A s G _ (x σ) = 0 :=
          congrFun hx σ
        choose y hy using fun σ ↦ (reduce_exact q t A s G hs hk _ (ht _) _).mp (hσ σ)
        exact ⟨y, funext hy⟩
      · rintro ⟨y, rfl⟩
        exact funext fun σ ↦ (reduce_exact q t A s G hs hk _ (ht _) _).mpr ⟨y σ, rfl⟩
    · intro z
      choose x hx using fun σ : Fin (n + 1) ⥤ J ↦
        reduce_onto q t A s G hs hk (σ.obj (Fin.last n)) (hf _) (z σ)
      exact ⟨x, funext hx⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable {C : Type*} [Category* C] (F : C ⥤ (I ⥤ ModuleCat.{1} R))

/-- The Roos complex of compatible families on the tower, placed in nonnegative degrees. -/
@[expose] def model : C ⥤ DerivedCategory (ModuleCat.{1} R) :=
  F ⋙ complex A s ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Apply reduction separately to every finite level of a presheaf of coefficients. -/
@[expose] def reduced : C ⥤ (I ⥤ ModuleCat.{1} B) :=
  F ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars.{1, 1, 1} q)

private theorem ordinary_iso (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (hf : ∀ c j n, Function.Surjective ((F.obj c).map ((s n).app j)))
    (ht : ∀ c j n (x : (F.obj c).obj ((A (n + 1)).obj j)),
      t • x = 0 → (F.obj c).map ((s n).app j) x = 0) :
    Nonempty (F ⋙ complex A s ⋙ (ModuleCat.extendScalars.{1, 1, 1} q).mapHomologicalComplex
      (.up ℕ) ≅ reduced q F ⋙ complex A s) := by
  have hi (c : C) : IsIso (reducedMap q A s (F.obj c)) :=
    reducedMap_iso q t A s _ hs hk (hf c) (ht c)
  exact ⟨NatIso.ofComponents (fun c ↦ @asIso _ _ _ _ (reducedMap q A s (F.obj c)) (hi c))
    (fun φ ↦ reducedMap_naturality q A s (F.map φ))⟩

/-- Paper: Complete Theorem III.4.3.5.1, pp. 334–335, derived reduction step. For a surjective
tower with zero transition on the kernel of multiplication by a regular parameter, the derived
reduction of the Roos complex of the limit is the Roos complex of the limit of the reductions. -/
theorem derived_iso (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})
    (hr : IsRegular t)
    (hf : ∀ c j n, Function.Surjective ((F.obj c).map ((s n).app j)))
    (ht : ∀ c j n (x : (F.obj c).obj ((A (n + 1)).obj j)),
      t • x = 0 → (F.obj c).map ((s n).app j) x = 0) :
    Nonempty (model A s F ⋙ (derivedExtensionScalarsGeneral.{1, 1, 1} q).functor ≅
      model A s (reduced q F)) := by
  let D := derivedExtensionScalarsGeneral.{1, 1, 1} q
  let K := F ⋙ complex A s
  let emb := ComplexShape.embeddingUpNat
  let a := Functor.whiskerLeft (K ⋙ emb.extendFunctor _) D.comparison
  have ha (c : C) : IsIso (a.app c) :=
    comparison_iso q t hs hk hr _ (complex_regular t A s (F.obj c) (ht c))
  have ia : IsIso a := NatIso.isIso_of_isIso_app a
  let E := ModuleCat.extendScalars.{1, 1, 1} q
  let b : K ⋙ emb.extendFunctor _ ⋙ E.mapHomologicalComplex (.up ℤ) ≅
      K ⋙ E.mapHomologicalComplex (.up ℕ) ⋙ emb.extendFunctor _ :=
    NatIso.ofComponents (fun c ↦ (mapHomologicalComplexExtendIso E (K.obj c) emb).symm)
      fun φ ↦ mapHomologicalComplexExtendIso_inv_naturality E _ (K.map φ) emb
  obtain ⟨e⟩ := ordinary_iso q t A s F hs hk hf ht
  exact ⟨@asIso _ _ _ _ a ia ≪≫ Functor.isoWhiskerRight b DerivedCategory.Q ≪≫
    Functor.isoWhiskerRight e (emb.extendFunctor _ ⋙ DerivedCategory.Q)⟩

end Families

end Reduction

open CategoryTheory Opposite NumberField IsDedekindDomain AlgebraicGeometry
open scoped Simplicial TensorProduct
open Masullo.ADIV (chartPullback chartPullback_one_tmul)

section Charts

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (X : (smoothBSchemes H).FullSubcategory)
local notation "S" => PowerSeries (𝓞 H)

/-- A presentation and a simplex, in the direction of ring maps. -/
structure Index where
  P : Presentation X
  a : SimplexCategory

variable {X}

/-- The ring diagram has the opposite variance to the diagram of whole charts. -/
instance instCategoryIndex : Category.{1} (Index X) where
  Hom i j := ULift.{1} ((j.P.index 1).chart j.a ⟶ (i.P.index 1).chart i.a)
  id _ := ULift.up (𝟙 _)
  comp f k := ULift.up (k.down ≫ f.down)
  id_comp f := congrArg ULift.up (Category.comp_id f.down)
  comp_id f := congrArg ULift.up (Category.id_comp f.down)
  assoc f g h := congrArg ULift.up (Category.assoc h.down g.down f.down).symm

variable (X)

/-- Charts at order n + 1, with all simplex and change-of-presentation maps. -/
@[expose] def level (n : ℕ) : Index X ⥤ (DeformationChart X)ᵒᵖ where
  obj i := op ((i.P.index n.succPNat).chart i.a)
  map f := Quiver.Hom.op (DeformationChartHom.mk f.down.y f.down.genMap f.down.θ le_rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Transition along the identity of a presentation and of its simplex. -/
@[expose] def step (n : ℕ) : level X (n + 1) ⟶ level X n where
  app i := (ConnIndex.chartHom (i.P.idHom.atLevel (PNat.lt_add_right n.succPNat 1).le)
    (𝟙 i.a)).op
  naturality i j f := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {X}

private theorem gen_onto {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (hp : Function.Surjective p) (N : ModuleCat.{0} A) :
    Function.Surjective (fun x : N ↦ ((ModuleCat.extendRestrictScalarsAdj p).unit.app N x :
      (ModuleCat.extendScalars p).obj N)) := by
  let := p.toAlgebra
  intro z
  suffices ∃ x : N, (1 : B) ⊗ₜ[A] x = z by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, (ModuleCat.extendRestrictScalarsAdj_unit_app_apply p N x).trans hx⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, TensorProduct.tmul_add _ _ _⟩
  | tmul b x =>
    obtain ⟨a, rfl⟩ := hp b
    refine ⟨a • x, (TensorProduct.smul_tmul a (1 : B) x).symm.trans ?_⟩
    rw [Algebra.smul_def, mul_one]
    rfl

private theorem restriction_onto {C : Type 1} [Category.{0} C]
    (R : Cᵒᵖ ⥤ CommRingCat.{0}) (N : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))
    {i j : Cᵒᵖ} (g : i ⟶ j) [IsIso (chartPullback R N g)] (hp : Function.Surjective (R.map g).hom) :
    ∀ y : N.obj j, ∃ x : N.obj i, N.map g x = y := by
  intro y
  obtain ⟨z, hz⟩ := (asIso (chartPullback R N g)).toLinearEquiv.surjective y
  obtain ⟨x, hx⟩ := gen_onto _ hp (N.obj i) z
  exact ⟨x, (chartPullback_one_tmul R N g x).symm.trans
    ((congrArg (chartPullback R N g) hx).trans hz)⟩

-- Express the ring assertion without a choice of quotient isomorphism.
private theorem quotient_torsion {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (m r : ℕ+) :
    let K := RingHom.ker (presentationMap H u)
    let E := adamsEnvelope M K
    let G := hFactorialFiltration M K (presentationMap_ker_mem_h (H := H) u)
    ∀ z : E, algebraMap S E (PowerSeries.X ^ m.val) * z ∈ G (r + m : ℕ+) → z ∈ G r := by
  intro K E G z hz
  let q := Ideal.Quotient.mk (G (r + m : ℕ+))
  have ht : (PowerSeries.X ^ m.val : S) • q z = 0 :=
    (map_smul (Ideal.Quotient.mkₐ S (G (r + m : ℕ+))) (PowerSeries.X ^ m.val : S) z).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [Algebra.smul_def]; exact hz))
  have h := finiteQuot_hTorsion_transition_zero M hR u hu m r m.pos r.pos (q z) ht
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

private theorem toRing_alg (P : Presentation X) (a : ℕ) (r : ℕ+) (s : S) :
    P.toRing M a r (algebraMap S _ s) = algebraMap S (ringAt M (P.index r) a) s := by
  rw [Presentation.toRing_def]
  exact (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).commutes s

private theorem chart_torsion (P : Presentation X) (a : ℕ)
    (hP : Algebra.Smooth (𝓞 H) P.ring)
    (hu : Function.Surjective (presentationMap H (fun p : Fin (a + 1) × P.U ↦ P.coord p.2))) (m r : ℕ+)
    (x : ringAt M (P.index (r + m)) a)
    (hx : algebraMap S _ (PowerSeries.X ^ m.val) * x = 0) :
    ringMap M (P.idHom.atLevel (PNat.lt_add_right r m).le) (𝟙 ⦋a⦌) x = 0 := by
  obtain ⟨z, rfl⟩ := (P.toRing_surjective_ker M a (r + m)).1 x
  rw [← toRing_alg, ← map_mul, ← RingHom.mem_ker, (P.toRing_surjective_ker M a (r + m)).2] at hx
  rw [Presentation.toRing_compatible, ← RingHom.mem_ker, (P.toRing_surjective_ker M a r).2]
  exact quotient_torsion M hP _ hu m r z hx

private def chartEquiv (P : Presentation X) (a : ℕ) (r : ℕ+) :
    ringAt M (P.index r) a ≃+* (siteRings M X).obj (op (wholeChart ((P.index r).chart ⦋a⦌))) :=
  (Scheme.ΓSpecIso (CommRingCat.of
    (deformationChartRing M ((P.index r).chart ⦋a⦌)))).symm.commRingCatIsoToRingEquiv

private theorem chartEquiv_scalar (P : Presentation X) (a : ℕ) (r : ℕ+) (s : S) :
    chartEquiv M P a r (algebraMap S _ s) =
      deformationObjAlgMap M (wholeChart ((P.index r).chart ⦋a⦌)) s := by
  let Y := deformationChartScheme M ((P.index r).chart ⦋a⦌)
  exact (congrArg (fun k : Γ(Y, ⊤) ⟶ Γ(Y, ⊤) ↦ k.hom (chartEquiv M P a r (algebraMap S _ s)))
    (Scheme.Hom.id_appTop (X := Y))).symm

private def transition (P : Presentation X) (a : ℕ) (m r : ℕ+) :
    wholeChart (M := M) ((P.index r).chart ⦋a⦌) ⟶
      wholeChart ((P.index (r + m)).chart ⦋a⦌) :=
  wholeChartHom (ConnIndex.chartHom (P.idHom.atLevel (PNat.lt_add_right r m).le) (𝟙 ⦋a⦌))

private theorem chartEquiv_trans (P : Presentation X) (a : ℕ) (m r : ℕ+)
    (x : ringAt M (P.index (r + m)) a) :
    ((siteRings M X).map (transition M P a m r).op).hom (chartEquiv M P a (r + m) x) =
      chartEquiv M P a r (ringMap M (P.idHom.atLevel (PNat.lt_add_right r m).le) (𝟙 ⦋a⦌) x) :=
  ConcreteCategory.congr_hom ((chartRingsToSite M X).naturality
    (ConnIndex.chartHom (P.idHom.atLevel (PNat.lt_add_right r m).le) (𝟙 ⦋a⦌)).op).symm x

private theorem chartSections_torsion (P : Presentation X) (a : ℕ)
    (hP : Algebra.Smooth (𝓞 H) P.ring)
    (hu : Function.Surjective (presentationMap H (fun p : Fin (a + 1) × P.U ↦ P.coord p.2))) (m r : ℕ+)
    (x : (siteRings M X).obj (op (wholeChart ((P.index (r + m)).chart ⦋a⦌))))
    (hx : chartEquiv M P a (r + m) (algebraMap S _ (PowerSeries.X ^ m.val)) * x = 0) :
    ((siteRings M X).map (transition M P a m r).op).hom x = 0 := by
  obtain ⟨z, rfl⟩ := (chartEquiv M P a (r + m)).surjective x
  have hz : algebraMap S _ (PowerSeries.X ^ m.val) * z = 0 := by
    apply (chartEquiv M P a (r + m)).injective
    rw [map_mul, map_zero]
    exact hx
  rw [chartEquiv_trans, chart_torsion M P a hP hu m r z hz, map_zero]

private theorem projective_sum {A : Type} [CommRing A] {V : Type}
    [AddCommGroup V] [Module A V] (hp : Module.Projective A V) (x : V) :
    ∃ (s : Finset V) (f : V → V →ₗ[A] A), x = ∑ i ∈ s, f i x • i := by
  obtain ⟨l, hl⟩ := hp.out
  exact ⟨(l x).support, fun i ↦ (Finsupp.lapply i).comp l, (hl x).symm⟩

private theorem sections_torsion (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    {o o' : DeformationSiteObj M X} (f : o' ⟶ o) (ho : IsAffine o.etale.left)
    (b : (siteRings M X).obj (op o))
    (hb : ∀ t, b * t = 0 → ((siteRings M X).map f.op).hom t = 0)
    (x : A.obj.obj (op o)) (hx : b • x = 0) : A.obj.map f.op x = 0 := by
  obtain ⟨s, c, hc⟩ := projective_sum (A.property.2 o ho).2 x
  rw [hc, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrArg (c i) hx
  rw [map_smul, map_zero] at hi
  exact (A.obj.map_smul f.op (c i x) i).trans
    ((congrArg (fun u : (siteRings M X).obj (op o') ↦ u • (A.obj.map f.op i : A.obj.obj (op o')))
      (hb _ hi)).trans (zero_smul _ _))

private theorem transition_onto (P : Presentation X) (a : ℕ) (r : ℕ+) :
    Function.Surjective ((siteRings M X).map (transition M P a 1 r).op).hom := by
  intro y
  obtain ⟨z, rfl⟩ := (chartEquiv M P a r).surjective y
  obtain ⟨w, rfl⟩ := (P.toRing_surjective_ker M a r).1 z
  exact ⟨chartEquiv M P a (r + 1) (P.toRing M a (r + 1) w),
    (chartEquiv_trans M P a 1 r _).trans
      (congrArg (chartEquiv M P a r) (P.toRing_compatible M a w _))⟩

/-- Paper: Complete Theorem III.4.3.5.1, p. 334. Sections of a crystal restrict
surjectively to the preceding order on each whole chart. -/
theorem step_onto (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (i : Index X) (n : ℕ) :
    let f := (wholeChartFunctor M X).op.map ((step X n).app i)
    ∀ y : A.obj.obj ((wholeChartFunctor M X).op.obj ((level X n).obj i)),
      ∃ x, A.obj.map f x = y := by
  let f := transition M i.P i.a.len 1 n.succPNat
  have aff (r : ℕ+) : IsAffine (wholeChart (M := M) ((i.P.index r).chart i.a)).etale.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of
      (deformationChartRing M ((i.P.index r).chart i.a)))))
  have hi := A.property.1.2 f (aff _) (aff _)
  exact restriction_onto _ A.obj f.op (transition_onto M i.P i.a.len n.succPNat)

/-- Paper: Complete Theorem III.4.3.5.1, pp. 334–335. The transition on the h-torsion
of a finite projective crystal vanishes, by splitting the module off a free one. -/
theorem step_torsion (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (i : Index X) (n : ℕ) (hP : Algebra.Smooth (𝓞 H) i.P.ring)
    (hu : Function.Surjective (presentationMap H (fun p : Fin (i.a.len + 1) × i.P.U ↦ i.P.coord p.2))) :
    let o := wholeChart (M := M) ((i.P.index (n.succPNat + 1)).chart i.a)
    let f := (wholeChartFunctor M X).op.map ((step X n).app i)
    let b : (siteRings M X).obj (op o) := deformationObjAlgMap M o PowerSeries.X
    ∀ x : A.obj.obj (op o), b • x = 0 → A.obj.map f x = 0 := by
  intro o f b
  have ha : IsAffine o.etale.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (deformationChartRing M o.chart))))
  refine sections_torsion M A (transition M i.P i.a.len 1 n.succPNat) ha b ?_
  have hb := chartSections_torsion M i.P i.a.len hP hu 1 n.succPNat
  rw [chartEquiv_scalar, show (1 : ℕ+).val = 1 from rfl, pow_one] at hb
  exact hb

end Charts

end Masullo.ADIII.LTCrystals.ChartLimit
