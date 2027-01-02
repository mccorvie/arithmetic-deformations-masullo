module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Core
public import StacksFrontier.Homology.DerivedComplete
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Quotients_Imports

/-!
# Strict quotients of regular, derived complete Taylor algebras

The constructions of ordinary reduction, compatible tuples and division
adapt the private proofs in Relative/HabiroRelativeComplex.lean.
Here the moduli are powers of h. The completion map is a weak equivalence
by derived completeness, and the cone is transported through the
presentation of ℐ-algebras over Ŝ.
-/

noncomputable section
namespace Masullo.ADII.Higher.TaylorQuotients
open CategoryTheory Limits Opposite Pretriangulated CochainComplex HomologicalComplex
  Masullo.ADII.Hab Masullo.ADII.Higher IAlgebra
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### Ordinary reduction of chain algebras

The integer-graded analogue of `TaylorComparison.Reduction` serves two purposes.
For a regular complex, reduction preserves quasi-isomorphisms by the homology
sequence. For the completion unit, reduction detects invertibility of the
scalar on its mapping cone. -/

namespace Ordinary
variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

variable (r : R)

private def sub (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

private def reduce : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ sub r M)
  map {A B} f := ModuleCat.ofHom ((sub r A).mapQ (sub r B) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom r x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private instance ordinaryReduceAdditive : (reduce r).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private def q : 𝟭 (ModuleCat.{0} R) ⟶ reduce r where
  app M := ModuleCat.ofHom (sub r M).mkQ
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem q_zero (x : M) : (q r).app M x = 0 ↔ ∃ z : M, x = r • z :=
  (Submodule.Quotient.mk_eq_zero (sub r M)).trans (exists_congr fun _ => eq_comm)

private theorem q_surj (M : ModuleCat.{0} R) : Function.Surjective ((q r).app M) :=
  Submodule.Quotient.mk_surjective (sub r M)

variable {r} {f : M ⟶ N}

private theorem mod_iso (hf : Reduction r f) : IsIso ((reduce r).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h (x : M) : (reduce r).map f ((q r).app M x) = (q r).app N (f x) := rfl
  constructor
  · apply (injective_iff_map_eq_zero ((reduce r).map f).hom).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := q_surj r M x
    obtain ⟨y, hy⟩ := (q_zero r (f a)).mp hx
    exact (q_zero r a).mpr (hf.kernel a y hy)
  · intro x
    obtain ⟨y, rfl⟩ := q_surj r N x
    obtain ⟨a, z, hz⟩ := hf.lift y
    refine ⟨(q r).app M a, (sub_eq_zero.mp ?_).symm⟩
    rw [h, ← map_sub]
    exact (q_zero r _).mpr ⟨z, hz⟩

private def modSequence (r : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K)
    (show K ⟶ ((reduce r).mapHomologicalComplex _).obj K from
      ((q r).mapHomologicalComplex _).app K) (by
      ext1 n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (q_zero r (r • x)).mpr ⟨x, rfl⟩)

private theorem mod_exact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (modSequence r K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (q_surj r (K.X n))
  intro x
  exact (q_zero r (M := K.X n) x).trans (exists_congr fun _ => eq_comm)

private theorem regular_iso {M N : ModuleCat.{0} R} (e : M ≅ N)
    (hn : IsSMulRegular N r) : IsSMulRegular M r :=
  fun x y hxy => e.toLinearEquiv.injective (hn (by
    dsimp only
    rw [← map_smul, ← map_smul, show r • x = r • y from hxy]))

private theorem regular_prod {M N : ModuleCat.{0} R}
    (hm : IsSMulRegular M r) (hn : IsSMulRegular N r) :
    IsSMulRegular (ModuleCat.of R (M × N)) r :=
  fun _ _ he => Prod.ext (hm (congrArg Prod.fst he)) (hn (congrArg Prod.snd he))

/-- If reduction is an isomorphism degreewise and the terms are regular,
multiplication by r is invertible on the derived cone. -/
private theorem cone {C D : CochainComplex (ModuleCat.{0} R) ℤ} {g : C ⟶ D}
    (hg : ∀ n, Reduction r (g.f n)) :
    IsIso (r • 𝟙 (DerivedCategory.Q.obj
      (CochainComplex.mappingCone g))) := by
  let f := g
  let K := CochainComplex.mappingCone f
  let G := (reduce r).mapHomologicalComplex (.up ℤ)
  have h : IsIso (G.map f) := by
    have hm (n : ℤ) : IsIso ((G.map f).f n) := mod_iso (hg n)
    exact Hom.isIso_of_components _
  have hz : IsZero (DerivedCategory.Q.obj (G.obj K)) :=
    (Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished (G.map f))
      (DerivedCategory.Q.map_isIso (G.map f))).of_iso
        (DerivedCategory.Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f (reduce r)))
  have hK (n : ℤ) : IsSMulRegular (K.X n) r := regular_iso
    (homotopyCofiber.XIsoBiprod f n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (regular_prod ((hg _).left)
      ((hg _).right))
  have hi : IsIso (DerivedCategory.Q.map (r • 𝟙 K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished
      (mod_exact K hK))).mp hz
  rwa [Functor.map_smul, DerivedCategory.Q.map_id] at hi

section Quotient

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "red(" t ")" => Functor.mapHomologicalComplex (reduce t) (ComplexShape.up ℤ)
local notation "Cx" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Cb" => ChainAlgebra (CommRingCat.of R)

variable (t : R)

private theorem mod_quasiIso {K L : Cx} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hf : QuasiIso f) : QuasiIso (red(t).map f) := by
  let φ : modSequence t K ⟶ modSequence t L :=
    { τ₁ := f
      τ₂ := f
      τ₃ := red(t).map f
      comm₁₂ := by
        change f ≫ (t • 𝟙 L) = (t • 𝟙 K) ≫ f
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      comm₂₃ := ((q t).mapHomologicalComplex _).naturality f }
  exact HomologySequence.quasiIso_τ₃ φ (mod_exact K hK) (mod_exact L hL) hf hf

-- Lift the external product in both variables after projecting its values.
private def mulQ {P : ModuleCat.{0} R} (b : M →ₗ[R] N →ₗ[R] P) :
    (reduce t).obj M →ₗ[R] (reduce t).obj N →ₗ[R] (reduce t).obj P := by
  refine (b.compr₂ ((q t).app P).hom).liftQ₂ (sub t M) (sub t N) ?_ ?_
  · rintro _ ⟨x, rfl⟩
    apply LinearMap.ext
    intro y
    apply (q_zero t (b (t • x) y)).mpr
    exact ⟨b x y, DFunLike.congr_fun (map_smul b t x) y⟩
  · rintro _ ⟨y, rfl⟩
    apply LinearMap.ext
    intro x
    exact (q_zero t (b x (t • y))).mpr ⟨b x y, map_smul (b x) t y⟩

variable (A : ChainAlgebra (CommRingCat.of R))

private def external
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : ExternalProduct (CommRingCat.of R) where
  level I := red(t).obj (A.level I)
  rename u := red(t).map (A.rename u)
  rename_id I := (congrArg red(t).map (A.rename_id I)).trans (red(t).map_id _)
  rename_comp u v := (congrArg red(t).map (A.rename_comp u v)).trans (red(t).map_comp _ _)
  positive u hI := mod_quasiIso t _ (ha _) (ha _) (A.positive u hI)
  unit := (q t).app ((A.level (FintypeCat.of (Fin 0))).X 0) A.unit
  mul I J p l := mulQ t (A.mul I J p l)

private theorem q_heq {I : FintypeCat.{0}} {p l : ℤ} (h : p = l)
    {x : (A.level I).X p} {y : (A.level I).X l} (e : HEq x y) :
    HEq ((q t).app ((A.level I).X p) x) ((q t).app ((A.level I).X l) y) := by
  subst l
  exact heq_of_eq (congrArg _ (eq_of_heq e))

private theorem degree_q (K : Cx) {p l : ℤ} (h : p = l) (x : K.X p) :
    ((red(t).obj K).XIsoOfEq h).hom ((q t).app (K.X p) x) =
      (q t).app (K.X l) ((K.XIsoOfEq h).hom x) := by subst l; rfl

private theorem laws
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : (external t A ha).Laws where
  unit_closed := (congrArg ((q t).app ((A.level (FintypeCat.of (Fin 0))).X 1)) A.laws.unit_closed).trans (map_zero _)
  natural {I J K L} u v p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    exact congrArg ((q t).app ((A.level sumI(K,L)).X (p+l))) (A.laws.natural u v p l x y)
  left_unit I p x := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    exact q_heq t A (zero_add p) (A.laws.left_unit I p x)
  right_unit I p x := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    exact q_heq t A (add_zero p) (A.laws.right_unit I p x)
  assoc I J K p l r x y z := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    obtain ⟨z, rfl⟩ := q_surj t ((A.level K).X r) z
    exact q_heq t A (add_assoc p l r) (A.laws.assoc I J K p l r x y z)
  comm I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    have e := q_heq t A (add_comm p l) (A.laws.comm I J p l x y)
    rw [map_zsmul] at e
    exact e
  leibniz I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    have e := congrArg ((q t).app ((A.level sumI(I,J)).X (p+l+1))) (A.laws.leibniz I J p l x y)
    rw [map_add, map_zsmul, ← degree_q, ← degree_q] at e
    exact e

private def algebra
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : (Cb) := ⟨external t A ha, laws t A ha⟩

private def project
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : A ⟶ algebra t A ha where
  app I := ((q t).mapHomologicalComplex _).app (A.level I)
  natural u := ((q t).mapHomologicalComplex _).naturality (A.rename u)
  unit := rfl
  mul _ _ _ _ _ _ := rfl

private theorem project_epi
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : Epi (project t A ha) where
  left_cancellation _ _ e := by
    apply ChainAlgebra.Hom.ext
    funext I
    have : Epi ((project t A ha).app I) := HomologicalComplex.epi_of_epi_f _ fun n =>
      (ModuleCat.epi_iff_surjective _).mpr (q_surj t ((A.level I).X n))
    exact (cancel_epi ((project t A ha).app I)).mp (congrArg (fun f => f.app I) e)

private def factor {s : R} (h : s ∣ t) : reduce t ⟶ reduce s where
  app M := ModuleCat.ofHom (Submodule.factor (show sub t M ≤ sub s M by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := h
    exact ⟨z • x, (mul_smul s z x).symm.trans (congrArg (· • x) hz.symm)⟩))
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := q_surj t M x
    rfl

variable {t A} {s : R} {D : ChainAlgebra (CommRingCat.of R)}

-- The same descent handles a map of algebras and a change of precision.
private def descend
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) (h : s ∣ t) (f : A ⟶ D)
    (hb : ∀ I n, IsSMulRegular ((D.level I).X n) s) :
    algebra t A ha ⟶ algebra s D hb where
  app I := red(t).map (f.app I) ≫ ((factor t h).mapHomologicalComplex _).app (D.level I)
  natural {I J} u := by
    let v := (factor t h).mapHomologicalComplex (.up ℤ)
    change red(t).map (A.rename u) ≫ red(t).map (f.app J) ≫ v.app _ =
      (red(t).map (f.app I) ≫ v.app _) ≫ red(s).map (D.rename u)
    rw [← Category.assoc, ← Functor.map_comp, f.natural, Functor.map_comp,
      Category.assoc, Category.assoc, v.naturality]
  unit := congrArg ((q s).app ((D.level (FintypeCat.of (Fin 0))).X 0)) f.unit
  mul I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    exact congrArg ((q s).app ((D.level sumI(I,J)).X (p+l))) (f.mul I J p l x y)

private theorem project_descend
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) (h : s ∣ t) (f : A ⟶ D)
    (hb : ∀ I n, IsSMulRegular ((D.level I).X n) s) :
    project t A ha ≫ descend ha h f hb = f ≫ project s D hb := by
  apply ChainAlgebra.Hom.ext
  funext I
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

variable {J : Type*} [Category* J] (G : J ⥤ ChainAlgebra (CommRingCat.of R))
  (a : ℕ → R)

private def stage
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r)) (r : ℕ) : J ⥤ (Cb) where
  obj j := algebra (a r) (G.obj j) (hg j r)
  map {i j} f := descend (hg i r) (dvd_refl (a r)) (G.map f) (hg j r)
  map_id j := by
    have := project_epi (a r) (G.obj j) (hg j r)
    apply (cancel_epi (project (a r) (G.obj j) (hg j r))).mp
    rw [project_descend, G.map_id, Category.id_comp, Category.comp_id]
  map_comp {i j k} f g := by
    have := project_epi (a r) (G.obj i) (hg i r)
    apply (cancel_epi (project (a r) (G.obj i) (hg i r))).mp
    rw [← Category.assoc, project_descend, project_descend, G.map_comp,
      Category.assoc, Category.assoc, project_descend]

private def tower
    (hd : ∀ {n m}, n ≤ m → a n ∣ a m)
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r)) : ℕᵒᵖ ⥤ J ⥤ (Cb) where
  obj r := stage G a hg r.unop
  map {r s} u := {
    app j := descend (hg j r.unop) (hd (leOfHom u.unop)) (𝟙 _) (hg j s.unop)
    naturality i j f := by
      have := project_epi _ _ (hg i r.unop)
      apply (cancel_epi (project _ _ (hg i r.unop))).mp
      dsimp only [stage]
      rw [← Category.assoc, ← Category.assoc, project_descend, project_descend, Category.assoc,
        Category.assoc, project_descend, project_descend, Category.id_comp, Category.id_comp] }
  map_id r := by
    refine NatTrans.ext (funext fun j => ?_)
    have := project_epi _ _ (hg j r.unop)
    apply (cancel_epi (project _ _ (hg j r.unop))).mp
    dsimp only [NatTrans.id_app, stage]
    rw [project_descend, Category.id_comp, Category.comp_id]
  map_comp {r s w} u v := by
    refine NatTrans.ext (funext fun j => ?_)
    have := project_epi _ _ (hg j r.unop)
    apply (cancel_epi (project _ _ (hg j r.unop))).mp
    dsimp only [NatTrans.comp_app, stage]
    rw [← Category.assoc, project_descend, project_descend, Category.id_comp, Category.id_comp,
      project_descend, Category.id_comp]

private def projection
    (hd : ∀ {n m}, n ≤ m → a n ∣ a m)
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r)) : (Functor.const ℕᵒᵖ).obj G ⟶ tower G a hd hg where
  app r := {
    app j := project _ _ (hg j r.unop)
    naturality i j f := (project_descend (hg i r.unop) (dvd_refl _) (G.map f) (hg j r.unop)).symm }
  naturality r s u := by
    refine NatTrans.ext (funext fun j => ?_)
    exact (project_descend (hg j r.unop) (hd (leOfHom u.unop)) (𝟙 _) (hg j s.unop)).symm

private theorem projection_quotient
    (hd : ∀ {n m}, n ≤ m → a n ∣ a m)
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r))
    (r : ℕ) (j : J) (I : FintypeCat.{0}) (n : ℤ) :
    let p := ((((projection G a hd hg).app ⟨r⟩).app j).app I).f n
    Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, a r • y = x :=
  ⟨q_surj (a r) (((G.obj j).level I).X n), fun x =>
    (q_zero (a r) x).trans (exists_congr fun _ => eq_comm)⟩

end Quotient
end Ordinary

/-! ### Compatible families

The limit has pointwise operations. The Milnor comparison for the level
complexes proves positivity for each injection with nonempty source.
We assemble the cones over all parameters by the universal property. -/

namespace Compatible
open Opposite
variable {k : Type} [CommRing k] (T : ℕᵒᵖ ⥤ ChainAlgebra (CommRingCat.of k))
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "lev(" I ")" => ChainAlgebra.levelFunctor (CommRingCat.of k) I
local notation "Cx" => (CochainComplex (ModuleCat k) ℤ : Type 1)

private def tuples (I : FintypeCat.{0}) (n : ℤ) :
    Submodule k (∀ r, ((T.obj r).level I).X n) where
  carrier := { x | ∀ ⦃r s⦄ (f : r ⟶ s), ((T.map f).app I).f n (x r) = x s }
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy _ _ f := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx f) (hy f))
  smul_mem' c _ hx _ _ f := (map_smul _ _ _).trans (congrArg (c • ·) (hx f))

private def level (I : FintypeCat.{0}) : Cx where
  X n := ModuleCat.of k (tuples T I n)
  d p q := ModuleCat.ofHom (((LinearMap.piMap fun r => (((T.obj r).level I).d p q).hom).comp
    (tuples T I p).subtype).codRestrict (tuples T I q) (by
      intro x r s f
      exact (ConcreteCategory.congr_hom (((T.map f).app I).comm p q).symm (x.val r)).trans
        (congrArg (((T.obj s).level I).d p q) (x.property f))))
  shape p q h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
    ConcreteCategory.congr_hom (((T.obj r).level I).shape p q h) (x.val r)))
  d_comp_d' p q l _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
    ConcreteCategory.congr_hom (((T.obj r).level I).d_comp_d p q l) (x.val r)))

private def cone (I : FintypeCat.{0}) : Cone (T ⋙ lev(I)) where
  pt := level T I
  π := {
    app r := {
      f n := ModuleCat.ofHom ((LinearMap.proj r).comp (tuples T I n).subtype)
      comm' _ _ _ := rfl }
    naturality _ _ f := HomologicalComplex.hom_ext _ _ fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun x => (x.property f).symm) }

private def isLimit (I : FintypeCat.{0}) : IsLimit (cone T I) :=
  HomologicalComplex.isLimitOfEval _ _ fun n =>
    isLimitOfReflects (forget (ModuleCat k)) (Classical.choice (by
      apply (Types.isLimit_iff _).mpr
      intro x hx
      exact ⟨⟨x, fun _ _ f => hx f⟩, fun _ => rfl, fun y hy => Subtype.ext (funext hy)⟩))

private def rename {I J : FintypeCat.{0}} (u : I ↪ J) : level T I ⟶ level T J where
  f n := ModuleCat.ofHom (((LinearMap.piMap fun r => (((T.obj r).rename u).f n).hom).comp
    (tuples T I n).subtype).codRestrict (tuples T J n) (by
      intro x r s f
      exact (ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((T.map f).natural u))
        (x.val r)).trans (congrArg (((T.obj s).rename u).f n) (x.property f))))
  comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
    ConcreteCategory.congr_hom (((T.obj r).rename u).comm p q) (x.val r)))

private theorem positive
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I))
    {I J : FintypeCat.{0}} (u : I ↪ J) (hI : Nonempty I) :
    QuasiIso (rename T u) := by
  let f : T ⋙ lev(I) ⟶ T ⋙ lev(J) :=
    { app r := (T.obj r).rename u
      naturality _ _ g := ((T.map g).natural u).symm }
  exact IAlgebra.Precision.milnor (cone T I) (cone T J) (isLimit T I) (isLimit T J)
    (he I) (he J) f (fun n => (T.obj (op n)).positive u hI) (rename T u) (fun _ => rfl)

private def external
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : ExternalProduct (CommRingCat.of k) where
  level := level T
  rename u := rename T u
  rename_id I := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
      ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((T.obj r).rename_id I)) (x.val r)))
  rename_comp u v := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
      ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((T.obj r).rename_comp u v)) (x.val r)))
  positive u hI := positive T he u hI
  unit := ⟨fun r => (T.obj r).unit, fun _ _ f => (T.map f).unit⟩
  mul I J p q := LinearMap.mk₂ k
    (fun x y => ⟨fun r => (T.obj r).mul I J p q (x.val r) (y.val r), by
      intro r s f
      exact ((T.map f).mul I J p q (x.val r) (y.val r)).trans
        (congrArg₂ (fun a b => (T.obj s).mul I J p q a b) (x.property f) (y.property f))⟩)
    (fun x y z => Subtype.ext (funext fun r => DFunLike.congr_fun
      (map_add ((T.obj r).mul I J p q) (x.val r) (y.val r)) (z.val r)))
    (fun c x y => Subtype.ext (funext fun r => DFunLike.congr_fun
      (map_smul ((T.obj r).mul I J p q) c (x.val r)) (y.val r)))
    (fun x y z => Subtype.ext (funext fun r =>
      map_add ((T.obj r).mul I J p q (x.val r)) (y.val r) (z.val r)))
    (fun c x y => Subtype.ext (funext fun r =>
      map_smul ((T.obj r).mul I J p q (x.val r)) c (y.val r)))

private theorem heq_level (I : FintypeCat.{0}) {p q : ℤ} (e : p = q)
    {x : (level T I).X p} {y : (level T I).X q}
    (h : ∀ i, HEq (x.val i) (y.val i)) : HEq x y := by
  subst q
  exact heq_of_eq (Subtype.ext (funext fun i => eq_of_heq (h i)))

private theorem degree_level (I : FintypeCat.{0}) {p q : ℤ} (e : p = q)
    (x : (level T I).X p) (i : ℕᵒᵖ) :
    (((level T I).XIsoOfEq e).hom x).val i =
      (((T.obj i).level I).XIsoOfEq e).hom (x.val i) := by subst q; rfl

private theorem laws
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : (external T he).Laws where
  unit_closed := Subtype.ext (funext fun i => (T.obj i).laws.unit_closed)
  natural {I J K L} u v p q x y := Subtype.ext (funext fun i =>
    (T.obj i).laws.natural (I := I) (J := J) (K := K) (L := L) u v p q (x.val i) (y.val i))
  left_unit I p x := heq_level T I (zero_add p)
    (fun i => (T.obj i).laws.left_unit I p (x.val i))
  right_unit I p x := heq_level T I (add_zero p)
    (fun i => (T.obj i).laws.right_unit I p (x.val i))
  assoc I J K p q r x y z := heq_level T sumI(I,sumI(J,K)) (add_assoc p q r)
    (fun i => (T.obj i).laws.assoc I J K p q r (x.val i) (y.val i) (z.val i))
  comm I J p q x y := heq_level T sumI(J,I) (add_comm p q)
    (fun i => (T.obj i).laws.comm I J p q (x.val i) (y.val i))
  leibniz I J p q x y := by
    refine Subtype.ext (funext fun i => ?_)
    exact ((T.obj i).laws.leibniz I J p q (x.val i) (y.val i)).trans
      (congrArg₂ (· + ·)
        (degree_level T sumI(I,J) (show p+1+q = p+q+1 by omega)
          ((external T he).mul I J (p+1) q (((external T he).level I).d p (p+1) x) y) i).symm
        (congrArg ((if Even p then (1:ℤ) else -1) • ·)
          (degree_level T sumI(I,J) (show p+(q+1) = p+q+1 by omega)
            ((external T he).mul I J p (q+1) x (((external T he).level J).d q (q+1) y)) i).symm))

private def algebraCone
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : Cone T where
  pt := ⟨external T he, laws T he⟩
  π := {
    app r := {
      app I := (cone T I).π.app r
      natural _ := rfl
      unit := rfl
      mul _ _ _ _ _ _ := rfl }
    naturality _ _ f := ChainAlgebra.Hom.ext (funext fun I => (cone T I).π.naturality f) }

private def liftTerm (s : Cone T) (I : FintypeCat.{0}) (n : ℤ) :
    (s.pt.level I).X n →ₗ[k] (level T I).X n where
  toFun x := ⟨fun i => ((s.π.app i).app I).f n x, fun _ _ f =>
    ConcreteCategory.congr_hom (congrArg (fun g => (g.app I).f n) (s.w f)) x⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (((s.π.app i).app I).f n).hom x y)
  map_smul' c x := Subtype.ext (funext fun i => map_smul (((s.π.app i).app I).f n).hom c x)

private def lift
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I))
    (s : Cone T) : s.pt ⟶ (algebraCone T he).pt where
  app I := {
    f n := ModuleCat.ofHom (liftTerm T s I n)
    comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom (((s.π.app i).app I).comm p q) x)) }
  natural u := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((s.π.app i).natural u)) x))
  unit := Subtype.ext (funext fun i => (s.π.app i).unit)
  mul I J p q x y := Subtype.ext (funext fun i => (s.π.app i).mul I J p q x y)

private def limitCone
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : LimitCone T where
  cone := algebraCone T he
  isLimit := {
    lift := lift T he
    fac _ _ := ChainAlgebra.Hom.ext (funext fun _ => rfl)
    uniq _ _ hm := ChainAlgebra.Hom.ext (funext fun I => HomologicalComplex.hom_ext _ _ fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
        ConcreteCategory.congr_hom (congrArg (fun g => (g.app I).f n) (hm i)) x))) }

private theorem transition_epi {J : Type*} [Category* J] {G : J ⥤ ChainAlgebra (CommRingCat.of k)}
    {D : ℕᵒᵖ ⥤ J ⥤ ChainAlgebra (CommRingCat.of k)}
    (q : (Functor.const ℕᵒᵖ).obj G ⟶ D)
    (hq : ∀ r j I n, Function.Surjective ((((q.app r).app j).app I).f n))
    (j : J) (I : FintypeCat.{0}) (n : ℕ) :
    Epi (((D.flip.obj j).map (homOfLE (Nat.le_succ n)).op).app I) := by
  let f := (homOfLE (Nat.le_succ n)).op
  have : Epi (((q.app (op n)).app j).app I) := HomologicalComplex.epi_of_epi_f _
    fun m => (ModuleCat.epi_iff_surjective _).mpr (hq _ j I m)
  have e : q.app (op (n+1)) ≫ D.map f = q.app (op n) :=
    (q.naturality f).symm.trans (Category.id_comp _)
  exact epi_of_epi_fac (congrArg (fun g => g.app I) (congr_app e j) :
    ((q.app (op (n+1))).app j).app I ≫ ((D.map f).app j).app I = ((q.app (op n)).app j).app I)

private theorem family {J : Type*} [Category* J] {G : J ⥤ ChainAlgebra (CommRingCat.of k)}
    {D : ℕᵒᵖ ⥤ J ⥤ ChainAlgebra (CommRingCat.of k)}
    (q : (Functor.const ℕᵒᵖ).obj G ⟶ D)
    (hq : ∀ r j I n, Function.Surjective ((((q.app r).app j).app I).f n)) :
    ∃ (s : Cone D) (u : G ⟶ s.pt), (Functor.const ℕᵒᵖ).map u ≫ s.π = q ∧
      ∀ j, Nonempty (IsLimit ((((evaluation J _).obj j) ⋙
        ChainAlgebra.evaluation (CommRingCat.of k)).mapCone s)) := by
  let c := fun j => limitCone (D.flip.obj j) (transition_epi q hq j)
  let hc := combinedIsLimit D c
  refine ⟨combineCones D c, hc.lift ⟨G, q⟩, NatTrans.ext (funext fun i => hc.fac _ i), ?_⟩
  exact fun j => ⟨isLimit (D.flip.obj j) oneI⟩

end Compatible

/-! ### Reduction of a completed module

Suppose that for every r and i there is a j at which the modulus is divisible
by aᵣ aᵢ. To divide a compatible family with zero r-coordinate by aᵣ, lift its
j-coordinate to the original module and divide there. Regularity makes the
result independent of the lift modulo aᵢ. -/

section Division
open Opposite

variable {k : Type} [CommRing k] {T : ℕᵒᵖ ⥤ ModuleCat.{0} k} {M : ModuleCat.{0} k}
  (s : Cone T) (u : M ⟶ s.pt) (a : ℕ → k)
local notation "π₀(" n ")" => s.π.app (op n)

private theorem coord_eq {i j : ℕ} (h : i ≤ j) {x y : s.pt} (e : π₀(j) x = π₀(j) y) :
    π₀(i) x = π₀(i) y := by
  rw [← s.w (homOfLE h).op]
  exact congrArg (T.map (homOfLE h).op) e

private theorem divide_eq (r : ℕ) (hr : IsSMulRegular M (a r))
    (hk : ∀ n (x : M), π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    {i j : ℕ} (hd : a r * a i ∣ a j) {x y : M}
    (e : π₀(j) (u (a r • x)) = π₀(j) (u (a r • y))) :
    π₀(i) (u x) = π₀(i) (u y) := by
  obtain ⟨z, hz⟩ := (hk j (a r • x - a r • y)).mp (by rw [map_sub, map_sub, e, sub_self])
  obtain ⟨b, hb⟩ := hd
  rw [hb, mul_smul, mul_smul, ← smul_sub] at hz
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  exact (hk i _).mpr ⟨b • z, hr hz⟩

private theorem coord_ext (hs : IsLimit s) (x y : s.pt) (h : ∀ n, π₀(n) x = π₀(n) y) :
    x = y := by
  have ht := (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget (ModuleCat k)) hs⟩
  obtain ⟨_, _, uniq⟩ := ht (fun n => s.π.app n y)
    (fun f => ConcreteCategory.congr_hom (s.w f) y)
  exact (uniq x (fun n => h n.unop)).trans (uniq y (fun _ => rfl)).symm

private theorem divide_in_limit (hs : IsLimit s)
    (hg : ∀ r i, ∃ j, i ≤ j ∧ r ≤ j ∧ a r * a i ∣ a j)
    (hp : ∀ n, Function.Surjective (u ≫ π₀(n)) ∧
      ∀ x, π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    (r : ℕ) (hr : IsSMulRegular M (a r))
    (w : s.pt) (hw : π₀(r) w = 0) : ∃ v, w = a r • v := by
  have ht := (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget (ModuleCat k)) hs⟩
  choose N hN hR hd using hg r
  have lift (n : ℕ) (hn : r ≤ n) : ∃ z, π₀(n) (u (a r • z)) = π₀(n) w := by
    obtain ⟨v, hv⟩ := (hp n).1 (π₀(n) w)
    obtain ⟨z, hz⟩ := (hp r).2 v |>.mp ((coord_eq s hn (x := u v) (y := w) hv).trans hw)
    exact ⟨z, hz.symm ▸ hv⟩
  choose z hz using fun i => lift (N i) (hR i)
  have compat {i j : ℕ} (h : i ≤ j) : π₀(i) (u (z j)) = π₀(i) (u (z i)) := by
    obtain ⟨b, hb⟩ := lift (max (N i) (N j)) ((hR i).trans (le_max_left _ _))
    have aux (l : ℕ) (hl : N l ≤ max (N i) (N j)) :
        π₀(l) (u b) = π₀(l) (u (z l)) :=
      divide_eq s u a r hr (fun n => (hp n).2) (hd l) ((coord_eq s hl hb).trans (hz l).symm)
    exact (coord_eq s h (aux j (le_max_right _ _))).symm.trans (aux i (le_max_left _ _))
  obtain ⟨v, hv, _⟩ := ht (fun i => s.π.app i (u (z i.unop))) (by
    intro i j f
    exact (ConcreteCategory.congr_hom (s.w f) _).trans (compat (leOfHom f.unop)))
  refine ⟨v, coord_ext s hs w _ fun i => ?_⟩
  have ev : π₀(i) v = π₀(i) (u (z i)) := hv (op i)
  rw [map_smul, ev, ← map_smul, ← map_smul]
  exact (coord_eq s (hN i) (hz i)).symm

private theorem completion_reduction (hs : IsLimit s)
    (hg : ∀ r i, ∃ j, i ≤ j ∧ r ≤ j ∧ a r * a i ∣ a j)
    (hp : ∀ n, Function.Surjective (u ≫ π₀(n)) ∧
      ∀ x, π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    (r : ℕ) (hr : IsSMulRegular M (a r)) : Reduction (a r) u := by
  choose N hN _hR hd using hg r
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x y e
    apply coord_ext s hs
    intro i
    obtain ⟨v, hv⟩ := (hp (N i)).1 (π₀(N i) x)
    obtain ⟨w, hw⟩ := (hp (N i)).1 (π₀(N i) y)
    have eq : π₀(N i) (u v) = π₀(N i) x := hv
    have eq' : π₀(N i) (u w) = π₀(N i) y := hw
    rw [← coord_eq s (hN i) eq, ← coord_eq s (hN i) eq']
    apply divide_eq s u a r hr (fun n => (hp n).2) (hd i)
    rw [map_smul, map_smul, map_smul, map_smul, eq, eq', ← map_smul, ← map_smul]
    exact congrArg (π₀(N i)) e
  · intro y
    obtain ⟨x, hx⟩ := (hp r).1 (π₀(r) y)
    let w := y - u x
    have hw : π₀(r) w = 0 := by
      dsimp only [w]
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    obtain ⟨v, hv⟩ := divide_in_limit s u a hs hg hp r hr w hw
    exact ⟨x, v, hv⟩
  · intro x y e
    obtain ⟨v, hv⟩ := (hp r).1 (π₀(r) y)
    suffices h : π₀(r) (u x) = 0 from ((hp r).2 x |>.mp h).imp (fun _ => Eq.symm)
    have ev : π₀(r) (u v) = π₀(r) y := hv
    rw [e, map_smul, ← ev, ← map_smul, ← map_smul]
    exact ((hp r).2 _).mpr ⟨v, rfl⟩

end Division

section Derived
open CountableMilnorTower DerivedCompleteRecurrence

variable {R : Type} [CommRing R] {t : R}
local notation "Cx" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Q" => DerivedCategory.Q (C := (ModuleCat R : Type 1))

private theorem complete_ideal {K : DerivedCategory (ModuleCat.{0} R)} (hK : IsDerivedCompleteAt K t) :
    IsDerivedComplete (Ideal.span {t}) K := by
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [mul_comm]
  exact isDerivedCompleteAt_smul a hK

private theorem iso_of_reduction {K L : Cx} (f : K ⟶ L)
    (hK : IsDerivedCompleteAt ((Q).obj K) t) (hL : IsDerivedCompleteAt ((Q).obj L) t)
    (hf : ∀ i, Reduction t (f.f i)) : QuasiIso f := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  have ht : t ∈ Ideal.span {t} := Ideal.mem_span_singleton_self _
  have hc : IsDerivedCompleteAt ((Q).obj (mappingCone f)) t :=
    isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
      (isDerivedComplete_shift _ (complete_ideal hK) 1 t ht)
      (isDerivedComplete_shift _ (complete_ideal hL) 1 t ht)
  have := Ordinary.cone hf
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).mp
  change IsZero ((Q).obj (mappingCone f))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc _ (𝟙 _)
  let m := t • 𝟙 ((Q).obj (mappingCone f))
  exact Function.bijective_iff_has_inverse.mpr ⟨fun g => inv m ≫ g,
    fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩

private theorem complete_term (n : ℕ) (K : Cx) (hn : t ^ n • 𝟙 K = 0) :
    IsDerivedCompleteAt ((Q).obj K) t := by
  apply isDerivedCompleteAt_of_isNilpotent
  apply isNilpotent_smul_id_map (Q)
  refine ⟨n, CategoryTheory.End.ext ?_⟩
  rw [smul_id_pow, CategoryTheory.End.zero_asHom, hn]

private theorem tower_complete {T : ℕᵒᵖ ⥤ Cx} (s : Cone T) (hs : IsLimit s)
    (he : ∀ n, Epi (T.map (homOfLE (Nat.le_succ n)).op))
    (hz : ∀ n : ℕ, t ^ n • 𝟙 (T.obj (op n)) = 0) :
    IsDerivedCompleteAt ((Q).obj s.pt) t := by
  have h := quasiIso_augmentationMap_ofCone s hs
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 T
  refine (isDerivedCompleteAt_iff_of_iso (asIso ((Q).map
    (TowerAugmentation.ofCone s).augmentationMap)) _).mpr ?_
  exact isDerivedCompleteAt_of_distTriang hd
    (isDerivedCompleteAt_pi fun n => complete_term n _ (hz n))
    (isDerivedCompleteAt_pi fun n => complete_term n _ (hz n))

/-- Paper: Complete I.3.2.1.4, p. 85. A compatible tower of strict quotients
by powers of a scalar regular on every term computes derived completion.
This formulation does not depend on the model of the algebra structure. -/
public theorem strictCompletion {T : ℕᵒᵖ ⥤ Cx} (s : Cone T) (hs : IsLimit s)
    {K : Cx} (u : K ⟶ s.pt) (hreg : ∀ i, IsSMulRegular (K.X i) t)
    (hp : ∀ (n : ℕ) (i : ℤ), Function.Surjective ((u ≫ s.π.app (op n)).f i) ∧
      ∀ x, (u ≫ s.π.app (op n)).f i x = 0 ↔ ∃ y, t^n • y = x) :
    IsDerivedCompleteAt ((Q).obj s.pt) t ∧
      IsIso (t • 𝟙 ((Q).obj (mappingCone u))) := by
  have he (n : ℕ) : Epi (T.map (homOfLE (Nat.le_succ n)).op) := by
    have : Epi (u ≫ s.π.app (op n)) :=
      HomologicalComplex.epi_of_epi_f _ fun i =>
        (ModuleCat.epi_iff_surjective _).mpr (hp n i).1
    have eq : (u ≫ s.π.app (op (n+1))) ≫ T.map (homOfLE (Nat.le_succ n)).op =
        u ≫ s.π.app (op n) := by rw [Category.assoc, s.w]
    exact epi_of_epi_fac eq
  have hz (n : ℕ) : t ^ n • 𝟙 (T.obj (op n)) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := (hp n i).1 x
    change t^n • (u ≫ s.π.app (op n)).f i y = 0
    rw [← map_smul]
    exact ((hp n i).2 _).mpr ⟨y, rfl⟩
  refine ⟨tower_complete s hs he hz, Ordinary.cone ?_⟩
  intro i
  have red := completion_reduction _ (u.f i) (fun n => t^n)
    (isLimitOfPreserves (HomologicalComplex.eval _ _ i) hs)
    (fun r n => ⟨r+n, Nat.le_add_left _ _, Nat.le_add_right _ _, by rw [pow_add]⟩)
    (fun n => hp n i) 1 ((hreg i).pow 1)
  simpa only [pow_one] using red

end Derived

section Assembly

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t" => algebraMap S Sh h
local notation "A" => ChainAlgebra (CommRingCat.of Sh)
local notation "E" => ChainAlgebra.evaluation (CommRingCat.of Sh)
local notation "I₁" => FintypeCat.of (Fin 1)

variable {J : Type*} [Category* J]

private theorem weak_lift {Y : J ⥤ A} {D : ℕᵒᵖ ⥤ J ⥤ A}
    (hreg : ∀ j I i, IsSMulRegular (((Y.obj j).level I).X i) (t))
    (hc : ∀ j, IsDerivedCompleteAt (DerivedCategory.Q.obj ((E).obj (Y.obj j))) (t))
    (c : Cone D) (u : Y ⟶ c.pt)
    (q : (Functor.const ℕᵒᵖ).obj Y ⟶ D)
    (hu : (Functor.const ℕᵒᵖ).map u ≫ c.π = q)
    (hq : ∀ (r : ℕ) j I i, let p := (((q.app (op r)).app j).app I).f i
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, (t)^r • y = x)
    (hl : ∀ j, Nonempty (IsLimit ((((evaluation J _).obj j) ⋙ (E)).mapCone c)))
    (j : J) : QuasiIso ((E).map (u.app j)) := by
  let F := (evaluation J (A)).obj j ⋙ (E)
  have hp (r : ℕ) (n : ℤ) :
      let p := ((u.app j ≫ (c.π.app (op r)).app j).app I₁).f n
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, (t)^r • y = x := by
    have e : u.app j ≫ (c.π.app (op r)).app j = (q.app (op r)).app j :=
      NatTrans.congr_app (NatTrans.congr_app hu (op r)) j
    rw [e]
    exact hq r j I₁ n
  have hz (r : ℕ) : (t)^r • 𝟙 (F.obj (D.obj (op r))) = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (hq r j I₁ n).1 x
    change (t)^r • ((((q.app (op r)).app j).app I₁).f n y) = 0
    rw [← map_smul]
    exact ((hq r j I₁ n).2 _).mpr ⟨y, rfl⟩
  have hep (n : ℕ) : Epi (F.map (D.map (homOfLE (Nat.le_succ n)).op)) :=
    Compatible.transition_epi q (fun r j I i => (hq r.unop j I i).1) j I₁ n
  refine iso_of_reduction _ (hc j) (tower_complete (F.mapCone c) (hl j).some hep hz) ?_
  intro i
  have reg := hreg j I₁ i
  have red := completion_reduction _ (((E).map (u.app j)).f i) (fun n => (t)^n)
    (isLimitOfPreserves (HomologicalComplex.eval _ _ i) (hl j).some)
    (fun r n => ⟨r+n, Nat.le_add_left _ _, Nat.le_add_right _ _, by rw [pow_add]⟩)
    (fun n => hp n i) 1 (reg.pow 1)
  simpa only [pow_one] using red

private theorem raw_tower (Y : J ⥤ A)
    (hreg : ∀ j I i, IsSMulRegular (((Y.obj j).level I).X i) (t))
    (hc : ∀ j, IsDerivedCompleteAt (DerivedCategory.Q.obj ((E).obj (Y.obj j))) (t)) :
    ∃ (D : ℕᵒᵖ ⥤ J ⥤ A) (c : Cone D) (u : Y ⟶ c.pt),
      (∀ j, QuasiIso ((E).map (u.app j))) ∧
      (∀ j, Nonempty (IsLimit ((((evaluation J _).obj j) ⋙ (E)).mapCone c))) ∧
      ∀ (n : ℕ) j I i, let p := ((u.app j ≫ (c.π.app (op n)).app j).app I).f i
        Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, (t)^n • y = x := by
  let a (n : ℕ) := (t)^n
  have hd {n m : ℕ} (h : n ≤ m) : a n ∣ a m := pow_dvd_pow _ h
  have hr j r I i : IsSMulRegular (((Y.obj j).level I).X i) (a r) := (hreg j I i).pow r
  let q := Ordinary.projection Y a hd hr
  have hq := Ordinary.projection_quotient Y a hd hr
  obtain ⟨c, u, hu, hl⟩ := Compatible.family q (fun r j I i => (hq r.unop j I i).1)
  refine ⟨_, c, u, weak_lift hreg hc c u q hu hq hl, hl, fun n j I i => ?_⟩
  have e : u.app j ≫ (c.π.app (op n)).app j = (q.app (op n)).app j :=
    NatTrans.congr_app (NatTrans.congr_app hu (op n)) j
  rw [e]
  exact hq n j I i

private def transport {Y : J ⥤ IAlgebra} {Z : J ⥤ A}
    (u : Y ⋙ presentation.functor ⟶ Z) : Y ⟶ Z ⋙ presentation.inverse :=
  Functor.whiskerLeft Y presentation.unitIso.hom ≫ Functor.whiskerRight u presentation.inverse

private theorem transport_eq {Y : J ⥤ IAlgebra} {Z : J ⥤ A}
    (u : Y ⋙ presentation.functor ⟶ Z) (j : J) :
    presentation.functor.map ((transport u).app j) =
      u.app j ≫ presentation.counitIso.inv.app (Z.obj j) := by
  change presentation.functor.map (presentation.unitIso.hom.app (Y.obj j) ≫
    presentation.inverse.map (u.app j)) = _
  rw [Functor.map_comp]
  apply (cancel_mono (presentation.counitIso.hom.app (Z.obj j))).mp
  erw [Category.assoc, presentation.counit_naturality, ← Category.assoc,
    presentation.functor_unit_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem postIso {M N P : ModuleCat.{0} Sh} (f : M ⟶ N) (e : N ≅ P)
    {n : ℕ} (hf : Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, (t)^n • y = x) :
    Function.Surjective (f ≫ e.hom) ∧ ∀ x, (f ≫ e.hom) x = 0 ↔ ∃ y, x = (t)^n • y := by
  have he := ConcreteCategory.bijective_of_isIso e.hom
  refine ⟨he.surjective.comp hf.1, fun x => ?_⟩
  rw [ModuleCat.comp_apply, map_eq_zero_iff _ he.injective, hf.2]
  exact exists_congr fun _ => eq_comm

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. A derived h-complete
family with regular cochain groups admits an ordinary quotient tower.
The strict cone factors through a weak equivalence to the degreewise
inverse limit. The projection from the original family is the quotient
by the indicated power on every term, including at the empty index. -/
public theorem exists_tower (Y : J ⥤ IAlgebra)
    (hreg : ∀ j I i, IsSMulRegular (((presentation.functor.obj (Y.obj j)).level I).X i) (t))
    (hc : ∀ j, IsDerivedCompleteAt (DerivedCategory.Q.obj (underlying.obj (Y.obj j))) (t)) :
    ∃ (D : ℕᵒᵖ ⥤ J ⥤ IAlgebra) (c : Cone D) (u : Y ⟶ c.pt),
      diagramEquivalences weakEquivalences _ u ∧
      (∀ j, Nonempty (IsLimit ((((evaluation J IAlgebra).obj j) ⋙ underlying).mapCone c))) ∧
      ∀ (n : ℕ) j I i,
        let p := ((presentation.functor.map (u.app j ≫ (c.π.app (op n)).app j)).app I).f i
        Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, x = (t)^n • y := by
  obtain ⟨D, c, u, hu, hl, hq⟩ := raw_tower (Y ⋙ presentation.functor) hreg hc
  let U := (Functor.whiskeringRight J _ _).obj presentation.inverse
  refine ⟨_, U.mapCone c, transport u, ?_, ?_, ?_⟩
  · intro j
    change QuasiIso ((E).map (presentation.functor.map ((transport u).app j)))
    rw [transport_eq, Functor.map_comp, quasiIso_iff_comp_right]
    exact hu j
  · intro j
    let e : (E) ≅ presentation.inverse ⋙ underlying :=
      (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight presentation.counitIso.symm (E)
    exact ⟨IsLimit.mapConeEquiv e (c := ((evaluation J (A)).obj j).mapCone c) (hl j).some⟩
  · intro n j I i
    let v := (c.π.app (op n)).app j
    have eq : presentation.functor.map ((transport u).app j ≫ presentation.inverse.map v) =
        (u.app j ≫ v) ≫ presentation.counitIso.inv.app _ := by
      rw [Functor.map_comp, transport_eq, Category.assoc, Category.assoc]
      exact congrArg (u.app j ≫ ·) (presentation.counitIso.inv.naturality v).symm
    change let p := ((presentation.functor.map ((transport u).app j ≫
      presentation.inverse.map v)).app I).f i
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, x = (t)^n • y
    rw [eq]
    let eval := ChainAlgebra.levelFunctor (CommRingCat.of Sh) I ⋙ HomologicalComplex.eval _ _ i
    exact postIso _ (eval.mapIso (presentation.counitIso.symm.app _)) (hq n j I i)

end Assembly

section Completion

variable {k : Type} [CommRing k] {J : Type*} [Category* J]
local notation "A" => ChainAlgebra (CommRingCat.of k)
local notation "E" => ChainAlgebra.evaluation (CommRingCat.of k)
local notation "I₁" => FintypeCat.of (Fin 1)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. A regular diagram admits a
strict completion map. The target is derived complete and multiplication
by the modulus is invertible on the cone of the underlying map. -/
public theorem completion (t : k) (Y : J ⥤ A)
    (hreg : ∀ j I i, IsSMulRegular (((Y.obj j).level I).X i) t) :
    ∃ (Z : J ⥤ A) (u : Y ⟶ Z), ∀ j,
      IsDerivedCompleteAt (DerivedCategory.Q.obj ((E).obj (Z.obj j))) t ∧
      IsIso (t • 𝟙 (DerivedCategory.Q.obj (mappingCone ((E).map (u.app j))))) := by
  let a (n : ℕ) := t^n
  have hd {n m : ℕ} (h : n ≤ m) : a n ∣ a m := pow_dvd_pow _ h
  have hr j r I i : IsSMulRegular (((Y.obj j).level I).X i) (a r) := (hreg j I i).pow r
  let q := Ordinary.projection Y a hd hr
  have hq := Ordinary.projection_quotient Y a hd hr
  obtain ⟨c, u, hu, hl⟩ := Compatible.family q (fun r j I i => (hq r.unop j I i).1)
  refine ⟨c.pt, u, fun j => ?_⟩
  let F := (evaluation J (A)).obj j ⋙ (E)
  have hp (r : ℕ) (n : ℤ) :
      let p := ((u.app j ≫ (c.π.app (op r)).app j).app I₁).f n
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, (t)^r • y = x := by
    have e : u.app j ≫ (c.π.app (op r)).app j = (q.app (op r)).app j :=
      NatTrans.congr_app (NatTrans.congr_app hu (op r)) j
    rw [e]
    exact hq r j I₁ n
  have hz (r : ℕ) : (t)^r • 𝟙 (F.obj ((Ordinary.tower Y a hd hr).obj (op r))) = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (hq r j I₁ n).1 x
    change (t)^r • ((((q.app (op r)).app j).app I₁).f n y) = 0
    rw [← map_smul]
    exact ((hq r j I₁ n).2 _).mpr ⟨y, rfl⟩
  have hep (n : ℕ) : Epi (F.map ((Ordinary.tower Y a hd hr).map (homOfLE (Nat.le_succ n)).op)) :=
    Compatible.transition_epi q (fun r j I i => (hq r.unop j I i).1) j I₁ n
  refine ⟨tower_complete (F.mapCone c) (hl j).some hep hz, Ordinary.cone ?_⟩
  intro i
  have reg := hreg j I₁ i
  have red := completion_reduction _ (((E).map (u.app j)).f i) (fun n => (t)^n)
    (isLimitOfPreserves (HomologicalComplex.eval _ _ i) (hl j).some)
    (fun r n => ⟨r+n, Nat.le_add_left _ _, Nat.le_add_right _ _, by rw [pow_add]⟩)
    (fun n => hp n i) 1 (reg.pow 1)
  simpa only [pow_one] using red

end Completion

end Masullo.ADII.Higher.TaylorQuotients
