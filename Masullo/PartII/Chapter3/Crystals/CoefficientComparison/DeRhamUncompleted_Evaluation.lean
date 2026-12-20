module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Presentation
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Residue
import StacksFrontier.LinearAlgebra.ExteriorPower.ScalarTower
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import StacksFrontier.Algebra.Homology.QuasiIsoOfAcyclicKernel

/-!
# Evaluation of the first-vertex complex on the closed fibre

A horizontal map of coefficient modules on a presentation induces a chain
map on forms. The formula on words ensures compatibility with restrictions
of charts and morphisms of crystals.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Limits Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory Crystalline DividedPowers
open scoped Classical Simplicial TensorProduct
attribute [local instance] dpMorphismRingHomClass
universe u

section
open exteriorPower
variable {R M P ι B L T : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing B] [Algebra R B] [AddCommGroup L] [Module B L] [AddCommGroup T] [Module R T]
    [AddCommGroup P] [Module B P]

private theorem substitute (t : M →+ P) (ht : ∀ r x, t (r • x) = algebraMap R B r • t x)
    (v : ι → L) (p : ℕ)
    (a : (P ⊗[B] (⋀[B]^p L)) ≃+ T)
    (ha : ∀ r w, a (algebraMap R B r • w) = r • a w) :
    ∃ u : M ⊗[R] (⋀[R]^p (ι →₀ R)) →ₗ[R] T,
      ∀ (x : M) (w : Fin p → ι), u (x ⊗ₜ[R] ιMulti R p (fun k => Finsupp.single (w k) 1)) =
        a (t x ⊗ₜ[B] ιMulti B p (v ∘ w)) := by
  let : Module R L := Module.compHom L (algebraMap R B)
  let : IsScalarTower R B L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f := (towerMap R B L p).comp (exteriorPower.map p (Finsupp.linearCombination R v))
  let g : M →ₗ[R] (⋀[R]^p (ι →₀ R)) →ₗ[R] T :=
    { toFun := fun x =>
        { toFun := fun w => a (t x ⊗ₜ[B] f w)
          map_add' := by intros; rw [map_add, TensorProduct.tmul_add, map_add]
          map_smul' := fun r w => by
            rw [map_smul, ← IsScalarTower.algebraMap_smul B, TensorProduct.tmul_smul,
              ha]
            rfl }
      map_add' := fun x y => by
        apply LinearMap.ext
        intro w
        exact (congrArg a (congrArg (fun z => z ⊗ₜ[B] f w) (map_add t x y))).trans
          ((congrArg a (TensorProduct.add_tmul _ _ _)).trans (map_add a _ _))
      map_smul' := fun r x => by
        apply LinearMap.ext
        intro w
        change a (t (r • x) ⊗ₜ[B] f w) = r • a (t x ⊗ₜ[B] f w)
        rw [ht, ← TensorProduct.smul_tmul', ha] }
  refine ⟨TensorProduct.lift g, fun x w => ?_⟩
  change a (t x ⊗ₜ[B] f (ιMulti R p _)) = _
  have he : Finsupp.linearCombination R v ∘ (fun k => Finsupp.single (w k) 1) = v ∘ w := by
    funext k
    rw [Function.comp_apply, Finsupp.linearCombination_single, one_smul]
    rfl
  rw [LinearMap.comp_apply, map_apply_ιMulti, he, towerMap_ιMulti]

end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
local notation "R₀" => A ⧸ G.I

variable (T : EtaleStratified N f) (C : Chart f) (E : EtaleMIC f)

local notation "Env" => diagonalPD (etaleKernel f (C,⦋0⦌))

public theorem residue_exists :
    letI := (chartScalars f C.U).toAlgebra
    let P := Env
    let F := pdSystem P.object.dividedPowers
    ∃ ε : etalePDRing f (C,⦋0⦌) →+* C.U.left.unop,
      (∀ r, ε (completedPDScalars f (C,⦋0⦌) r) = chartScalars f C.U r) ∧
      (∀ x z, (show F.limit from x).val 1 = Ideal.Quotient.mk (F.level 1)
        (P.algebraMap.toRingHom z) →
        ε x = MvPolynomial.eval₂Hom (chartScalars f C.U) (fun i => i.2.val) z) ∧
      RingHom.ker ε = completedPDIdeal P.object.dividedPowers ∧
      ∀ x, KaehlerDifferential.D R₀ C.U.left.unop (ε x) =
        ∑ i : C.V, ε (deriv f C 0 i x) • KaehlerDifferential.D R₀ C.U.left.unop i.val := by
  let := (chartScalars f C.U).toAlgebra
  intro P F
  let π : MvPolynomial (Fin (0+1) × C.V) R₀ →ₐ[R₀] C.U.left.unop := MvPolynomial.aeval fun i => i.2.val
  have hπ : Function.Surjective π := by
    intro b
    obtain ⟨z,hz⟩ := C.generates b
    exact ⟨MvPolynomial.rename (fun v : C.V => (0,v)) z,
      (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz⟩
  let d := KaehlerDifferential.D R₀ C.U.left.unop
  obtain ⟨ε,ha,he,hk,hd⟩ := PDCoordinate.residue π P hπ (KaehlerDifferential R₀ C.U.left.unop)
    d.toLinearMap.toAddMonoidHom d.leibniz d.map_algebraMap
  refine ⟨ε,ha,he,hk,fun x => (hd x).trans ?_⟩
  let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (default : Fin (0+1)) = 0 from Subsingleton.elim _ _, MvPolynomial.aeval_X]
  rfl

/-- The order-one quotient of a presentation evaluated on the closed fibre. -/
@[expose] public def residue : etalePDRing f (C,⦋0⦌) →+* C.U.left.unop :=
  (residue_exists f C).choose

public theorem residue_scalar (r : R₀) :
    residue f C (completedPDScalars f (C,⦋0⦌) r) = chartScalars f C.U r :=
  (residue_exists f C).choose_spec.1 r

public theorem residue_d :
    letI := (chartScalars f C.U).toAlgebra
    ∀ x, KaehlerDifferential.D R₀ C.U.left.unop (residue f C x) =
        ∑ i : C.V, residue f C (deriv f C 0 i x) • KaehlerDifferential.D R₀ C.U.left.unop i.val :=
  (residue_exists f C).choose_spec.2.2.2

/-- A horizontal identification of a coefficient module after base change
along the order-one quotient. -/
public structure Fibre where
  r : terms f N T C →+ fiber E.M C.U
  baseChange :
    letI := (residue f C).toAlgebra
    let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
    ∃ e : C.U.left.unop ⊗[etalePDRing f (C,⦋0⦌)] P ≃ₗ[C.U.left.unop] fiber E.M C.U,
      ∀ s x, e (s ⊗ₜ[etalePDRing f (C,⦋0⦌)] x) = s • r x
  horizontal :
    letI := (chartScalars f C.U).toAlgebra
    ∀ x, E.D C.U (r x) =
      ∑ i : C.V, r (connection f N T C i x) ⊗ₜ[C.U.left.unop]
        KaehlerDifferential.D R₀ C.U.left.unop i.val

namespace Fibre
variable {f N T C E} (q : Fibre f N T C E) (S : EtaleDR f E)

public theorem scalar (r : R₀) (x : terms f N T C) :
    q.r (r • x) = chartScalars f C.U r • q.r x := by
  let := (residue f C).toAlgebra
  let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
  obtain ⟨e,he⟩ := q.baseChange
  let s := completedPDScalars f (C,⦋0⦌) r
  have h := congrArg e (TensorProduct.smul_tmul (R := etalePDRing f (C,⦋0⦌)) s (1 : C.U.left.unop) (show P from x))
  rw [he, he, one_smul, Algebra.smul_def, mul_one] at h
  exact h.symm.trans (congrArg (fun a : C.U.left.unop => a • q.r x) (residue_scalar f C r))


public theorem lift_exists (p : ℕ) :
    ∃ u : (((source f N).obj T).X p).obj C ⟶ (S.K.X p).obj.obj (op C.U),
      ∀ x v, u (word f N T C p x v) =
        (S.s C.U p).symm (monoForm f E C.U (q.r x) (fun i => (v i).val)) := by
  let := (chartScalars f C.U).toAlgebra
  let v : C.V → KaehlerDifferential R₀ C.U.left.unop :=
    fun i => KaehlerDifferential.D R₀ C.U.left.unop i.val
  have h (r : R₀) (w) : (S.s C.U p).symm (algebraMap R₀ C.U.left.unop r • w) =
      r • (S.s C.U p).symm w := by
    apply (S.s C.U p).injective
    rw [AddEquiv.apply_symm_apply, S.scalar, AddEquiv.apply_symm_apply]
    rfl
  obtain ⟨u,hu⟩ := substitute (R := R₀) (M := terms f N T C) q.r q.scalar v p (S.s C.U p).symm h
  cases p with
  | zero =>
    let w : ⋀[R₀]^0 (C.V →₀ R₀) := exteriorPower.ιMulti R₀ 0 Fin.elim0
    let b := u.comp ((TensorProduct.mk R₀ (terms f N T C) _).flip w)
    refine ⟨ModuleCat.ofHom (X := terms f N T C) (Y := (S.K.X 0).obj.obj (op C.U)) b, fun x g => ?_⟩
    have he : (fun k => Finsupp.single (g k) (1 : R₀)) = Fin.elim0 := funext fun k => k.elim0
    have H := hu x g
    rw [he] at H
    exact H
  | succ p => exact ⟨ModuleCat.ofHom (Y := (S.K.X (p+1)).obj.obj (op C.U)) u, hu⟩

/-- Evaluate a coefficient and each factor of the wedge. -/
@[expose] public def component (p : ℕ) :
    (((source f N).obj T).X p).obj C ⟶ (S.K.X p).obj.obj (op C.U) :=
  (q.lift_exists S p).choose

public theorem component_word (p : ℕ) (x v) :
    q.component S p (word f N T C p x v) =
      (S.s C.U p).symm (monoForm f E C.U (q.r x) (fun i => (v i).val)) :=
  (q.lift_exists S p).choose_spec x v

public theorem comm (p : ℕ) :
    q.component S p ≫ (S.K.d p (p+1)).hom.app (op C.U) =
      (((source f N).obj T).d p (p+1)).app C ≫ q.component S (p+1) := by
  let := (chartScalars f C.U).toAlgebra
  apply word_ext f N T C p
  intro x v
  let t := fun i => (v i).val
  obtain ⟨w,hw,hd⟩ := S.differential C.U p t
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, component_word, word_d, map_sum, hd,
    q.horizontal, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [component_word, AddEquiv.eq_symm_apply, hw]
  have he : Fin.cons (α := fun _ => C.U.left.unop) i.val t =
      fun k => (Fin.cons (α := fun _ => ↥C.V) i v k).val := by
    funext k
    cases k using Fin.cases <;> simp only [t, Fin.cons_zero, Fin.cons_succ]
  rw [he]


attribute [local instance] Descent.additive

/-- Evaluation on a single affine étale presentation. -/
@[expose] public def chain :
    (((evaluation (Chart f) (ModuleCat.{u} R₀)).obj C).mapHomologicalComplex (.up ℕ)).obj ((source f N).obj T) ⟶
      (((evaluation (Chart f) (ModuleCat.{u} R₀)).obj C).mapHomologicalComplex (.up ℕ)).obj (((Descent.sections f).mapHomologicalComplex (.up ℕ)).obj S.K) where
  f p := q.component S p
  comm' := by
    intro p j h
    change p+1 = j at h
    subst j
    exact q.comm S p


/-- Compatibility of the maps of coefficient modules with chart changes. -/
@[expose] public def Compatible (Q : ∀ C : Chart f, Fibre f N T C E) : Prop :=
  ∀ {C D : Chart f} (g : C ⟶ D) (x : terms f N T C),
    (Q D).r (((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) =
      E.M.map g.base.op ((Q C).r x)

/-- The chain maps on the presentations form a chain map of diagrams. -/
@[expose] public def glue (Q : ∀ C : Chart f, Fibre f N T C E) (hQ : Compatible Q) :
    (source f N).obj T ⟶ ((Descent.sections f).mapHomologicalComplex (.up ℕ)).obj S.K where
  f p :=
    { app := fun C => (Q C).component S p
      naturality := by
        intro C D g
        apply word_ext f N T C p
        intro x v
        change (Q D).component S p ((((source f N).obj T).X p).map g (word f N T C p x v)) =
          (S.K.X p).obj.map g.base.op ((Q C).component S p (word f N T C p x v))
        erw [word_map, component_word, component_word, hQ g]
        exact ((S.s D.U p).eq_symm_apply.mpr (S.res g.base p ((Q C).r x)
          (fun i => (v i).val))).symm }
  comm' := by
    intro p j h
    change p+1 = j at h
    subst j
    exact NatTrans.ext (funext fun C => (Q C).comm S p)

public theorem quasi (Q : ∀ C : Chart f, Fibre f N T C E) (hQ : Compatible Q) (h : ∀ C, QuasiIso ((Q C).chain S)) :
    QuasiIso (glue S Q hQ) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr h

public theorem natural (Q : ∀ C : Chart f, Fibre f N T C E) (hQ : Compatible Q) {T' : EtaleStratified N f} {E' : EtaleMIC f}
    (S' : EtaleDR f E') (Q' : ∀ C : Chart f, Fibre f N T' C E') (hQ' : Compatible Q')
    (b : T ⟶ T') (m : E.M ⟶ E'.M) (a : S.K ⟶ S'.K)
    (ha : ∀ (U : X.AffineEtale) (p : ℕ) (v : fiber E.M U) (t : Fin p → U.left.unop),
      (a.f p).hom.app (op U) ((S.s U p).symm (monoForm f E U v t)) =
        (S'.s U p).symm (monoForm f E' U (m.app (op U) v) t))
    (hb : ∀ (C : Chart f) (x : terms f N T C),
      (Q' C).r (((Adic.pdDiagram f N).map b).app (C,⦋0⦌) x) =
        m.app (op C.U) ((Q C).r x)) :
    (source f N).map b ≫ glue S' Q' hQ' =
      glue S Q hQ ≫ ((Descent.sections f).mapHomologicalComplex (.up ℕ)).map a := by
  apply HomologicalComplex.hom_ext
  intro p
  apply NatTrans.ext
  funext C
  apply word_ext f N T C p
  intro x v
  change (Q' C).component S' p ((((source f N).map b).f p).app C (word f N T C p x v)) =
    (a.f p).hom.app (op C.U) ((Q C).component S p (word f N T C p x v))
  erw [word_coeff, component_word, component_word, ha, hb C]

end Fibre

section Exactness
open HomologicalComplex
private theorem byKernel {B : Type u} [CommRing B]
    {K L : CochainComplex (ModuleCat.{u} B) ℕ} (a : K ⟶ L)
    (surj : ∀ n, Function.Surjective (a.f n))
    (h : ∀ n (x : K.X n), a.f n x = 0 → K.d n (n+1) x = 0 →
      ∃ y, a.f (n-1) y = 0 ∧ K.d (n-1) n y = x) : QuasiIso a := by
  have : Epi a := epi_of_epi_f a (fun n => (ModuleCat.epi_iff_surjective _).mpr (surj n))
  have hs := Stacks.Homology.kernelSequence_shortExact a
  have hse := (shortExact_iff_degreewise_shortExact _).mp hs
  let b := kernel.ι a
  have ac (n : ℕ) : (kernel a).ExactAt n := by
    have hb (p : ℕ) : Function.Injective (b.f p) :=
      (ModuleCat.mono_iff_injective _).mp (hse p).mono_f
    have hz (p : ℕ) (z : (kernel a).X p) : a.f p (b.f p z) = 0 :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (kernel.condition a) p) z
    rw [(kernel a).exactAt_iff' (n-1) n (n+1) (by cases n <;> simp) (by simp)]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    have hdx : K.d n (n+1) (b.f n x) = 0 := by
      change (kernel a).d n (n+1) x = 0 at hx
      exact (ConcreteCategory.congr_hom (b.comm n (n+1)) x).trans
        ((congrArg (b.f (n+1)) hx).trans (map_zero _))
    obtain ⟨y,hy,hdy⟩ := h n _ (hz n x) hdx
    obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hse (n-1)).exact y hy
    refine ⟨z,hb n ?_⟩
    change b.f (n-1) z = y at hz
    exact (ConcreteCategory.congr_hom (b.comm (n-1) n).symm z).trans
      ((congrArg (K.d (n-1) n) hz).trans hdy)
  refine (quasiIso_iff a).mpr fun n => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap a n) :=
    (hs.homology_exact₂ n).mono_g ((ac n).isZero_homology.eq_zero_of_src _)
  have : Epi (HomologicalComplex.homologyMap a n) :=
    (hs.homology_exact₃ n (n+1) (by simp)).epi_f ((ac (n+1)).isZero_homology.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

private theorem tensor_span {B M V ι : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup V] [Module B V] (v : ι → V) (hv : Submodule.span B (Set.range v) = ⊤)
    (p : ℕ) (P : (M ⊗[B] (⋀[B]^p V)) → Prop)
    (hw : ∀ (x : M) (w : Fin p → ι), P (x ⊗ₜ[B] exteriorPower.ιMulti B p (v ∘ w)))
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y)) : ∀ z, P z := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact ha x y hx hy
  | tmul m w =>
    have h : w ∈ Submodule.span B (exteriorPower.ιMulti B p ''
        (Set.ofPred fun l : Fin p → V => Set.range l ⊆ Set.range v)) := by
      erw [exteriorPower.ιMulti_span_of_span B p _ hv]
      exact Submodule.mem_top
    induction h using Submodule.span_induction generalizing m with
    | mem w hw' =>
      obtain ⟨l,hl,rfl⟩ := hw'
      choose i hi using fun j => hl (Set.mem_range_self (f := l) j)
      exact (show v ∘ i = l from funext hi) ▸ hw m i
    | zero => rw [TensorProduct.tmul_zero]; exact hz
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact ha _ _ (hx m) (hy m)
    | smul a x _ hx => rw [← TensorProduct.smul_tmul]; exact hx _

public theorem residue_surjective : Function.Surjective (residue f C) := by
  intro b
  obtain ⟨z,hz⟩ := C.generates b
  let w := MvPolynomial.rename (fun v : C.V => ((0,v) : Fin (0+1) × C.V)) z
  let P := diagonalPD (etaleKernel f (C,⦋0⦌))
  let F := pdSystem P.object.dividedPowers
  let x := F.of (P.algebraMap.toRingHom w)
  exact ⟨x, ((residue_exists f C).choose_spec.2.1 x w rfl).trans
    ((MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz)⟩

private theorem span :
    letI := (chartScalars f C.U).toAlgebra
    Submodule.span C.U.left.unop (Set.range fun i : C.V =>
      KaehlerDifferential.D R₀ C.U.left.unop i.val) = ⊤ := by
  let := (chartScalars f C.U).toAlgebra
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation R₀ C.U.left.unop, Submodule.span_le]
  rintro _ ⟨b,rfl⟩
  obtain ⟨x,rfl⟩ := residue_surjective f C b
  rw [residue_d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

namespace Fibre
variable {f N T C E} (q : Fibre f N T C E) (S : EtaleDR f E)

public theorem onto : Function.Surjective q.r := by
  let := (residue f C).toAlgebra
  let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
  obtain ⟨e,he⟩ := q.baseChange
  intro z
  obtain ⟨w,rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v+w, by rw [map_add, hv, hw, map_add]⟩
  | tmul s x =>
    obtain ⟨t,rfl⟩ := residue_surjective f C s
    refine ⟨t • (show P from x), ?_⟩
    have h := congrArg e (TensorProduct.smul_tmul (R := etalePDRing f (C,⦋0⦌))
      t (1 : C.U.left.unop) (show P from x))
    rw [Algebra.smul_def, mul_one, he 1, one_smul] at h
    exact h.symm

public theorem component_onto (p : ℕ) : Function.Surjective (q.component S p) := by
  let := (chartScalars f C.U).toAlgebra
  intro z
  obtain ⟨y,rfl⟩ := (S.s C.U p).symm.surjective z
  apply tensor_span (M := fiber E.M C.U) _ (span f C) p
    (fun x => ∃ u, q.component S p u = (S.s C.U p).symm x) _ _ _ y
  · intro x v
    obtain ⟨t,rfl⟩ := q.onto x
    exact ⟨word f N T C p t v, q.component_word S p t v⟩
  · exact ⟨0, by rw [map_zero, map_zero]⟩
  · rintro x y ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b+c, by rw [map_add, hb, hc, map_add]⟩
end Fibre

/-- Base change of the coefficient module from the completed PD envelope
to its order-one quotient. -/
@[expose] public def reduced : ModuleCat.{u} C.U.left.unop :=
  letI := (residue f C).toAlgebra
  let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
  ModuleCat.of _ (C.U.left.unop ⊗[etalePDRing f (C,⦋0⦌)] P)

/-- The universal reduction of a coefficient. -/
@[expose] public def reduce : terms f N T C →+ reduced f N T C := by
  let := (residue f C).toAlgebra
  let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
  exact ((TensorProduct.mk (etalePDRing f (C,⦋0⦌)) C.U.left.unop P) 1).toAddMonoidHom

private theorem reduce_scalar (r : R₀) (x : terms f N T C) :
    reduce f N T C (r • x) = chartScalars f C.U r • reduce f N T C x := by
  let := (residue f C).toAlgebra
  let P : ModuleCat.{u} (etalePDRing f (C,⦋0⦌)) := T.obj.obj (op (op (C,⦋0⦌)))
  let s := completedPDScalars f (C,⦋0⦌) r
  have h := TensorProduct.smul_tmul (R := etalePDRing f (C,⦋0⦌)) s
    (1 : C.U.left.unop) (show P from x)
  rw [Algebra.smul_def, mul_one] at h
  rw [← residue_scalar f C r]
  exact h.symm.trans (by
    change (residue f C s) ⊗ₜ[etalePDRing f (C,⦋0⦌)] (show P from x) =
      residue f C s • (1 : C.U.left.unop) ⊗ₜ[etalePDRing f (C,⦋0⦌)] (show P from x)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])

/-- Differential forms on the quotient, with the reduced coefficients.
Only their graded module is needed to test membership in the kernel. -/
@[expose] public def quotientForms (p : ℕ) : ModuleCat.{u} R₀ :=
  letI := (chartScalars f C.U).toAlgebra
  let L := (reduced f N T C) ⊗[C.U.left.unop]
    (⋀[C.U.left.unop]^p (KaehlerDifferential R₀ C.U.left.unop))
  letI : Module R₀ L := Module.compHom L (chartScalars f C.U)
  ModuleCat.of R₀ L

@[expose] public def quotientWord (p : ℕ) (x : terms f N T C) (v : Fin p → C.V) :
    quotientForms f N T C p :=
  letI := (chartScalars f C.U).toAlgebra
  reduce f N T C x ⊗ₜ[C.U.left.unop] exteriorPower.ιMulti C.U.left.unop p
    (fun i => KaehlerDifferential.D R₀ C.U.left.unop (v i).val)

public theorem projection_exists (p : ℕ) :
    ∃ u : (((source f N).obj T).X p).obj C ⟶ quotientForms f N T C p,
      ∀ x v, u (word f N T C p x v) = quotientWord f N T C p x v := by
  let := (chartScalars f C.U).toAlgebra
  let v : C.V → KaehlerDifferential R₀ C.U.left.unop :=
    fun i => KaehlerDifferential.D R₀ C.U.left.unop i.val
  let L := (reduced f N T C) ⊗[C.U.left.unop]
    (⋀[C.U.left.unop]^p (KaehlerDifferential R₀ C.U.left.unop))
  let a : L ≃+ quotientForms f N T C p := AddEquiv.refl _
  obtain ⟨u,hu⟩ := substitute (R := R₀) (M := terms f N T C) (P := reduced f N T C)
    (T := quotientForms f N T C p) (reduce f N T C) (reduce_scalar f N T C) v p a (fun _ _ => rfl)
  cases p with
  | zero =>
    let w : ⋀[R₀]^0 (C.V →₀ R₀) := exteriorPower.ιMulti R₀ 0 Fin.elim0
    let b := u.comp ((TensorProduct.mk R₀ (terms f N T C) _).flip w)
    refine ⟨ModuleCat.ofHom (X := terms f N T C) (Y := quotientForms f N T C 0) b, fun x g => ?_⟩
    have he : (fun k => Finsupp.single (g k) (1 : R₀)) = Fin.elim0 := funext fun k => k.elim0
    have H := hu x g
    rw [he] at H
    exact H
  | succ p => exact ⟨ModuleCat.ofHom (Y := quotientForms f N T C (p+1)) u, hu⟩

/-- The map on graded modules, independent of a choice of a Taylor bundle,
an étale realization or a model of its de Rham complex. -/
@[expose] public def projection (p : ℕ) :
    (((source f N).obj T).X p).obj C ⟶ quotientForms f N T C p :=
  (projection_exists f N T C p).choose

public theorem projection_word (p : ℕ) (x v) :
    projection f N T C p (word f N T C p x v) = quotientWord f N T C p x v :=
  (projection_exists f N T C p).choose_spec x v

namespace Fibre
variable {f N T C E} (q : Fibre f N T C E) (S : EtaleDR f E)

private theorem compare (p : ℕ) :
    ∃ b : quotientForms f N T C p ⟶ (S.K.X p).obj.obj (op C.U),
      Function.Injective b ∧ projection f N T C p ≫ b = q.component S p := by
  let := (chartScalars f C.U).toAlgebra
  let := (residue f C).toAlgebra
  obtain ⟨e,he⟩ := q.baseChange
  let a : reduced f N T C ≃ₗ[C.U.left.unop] fiber E.M C.U := e
  have h (x : terms f N T C) : a (reduce f N T C x) = q.r x :=
    (he 1 x).trans (one_smul _ _)
  let L := ⋀[C.U.left.unop]^p (KaehlerDifferential R₀ C.U.left.unop)
  let k := TensorProduct.congr a (LinearEquiv.refl C.U.left.unop L)
  let t : quotientForms f N T C p ≃+ (S.K.X p).obj.obj (op C.U) :=
    k.toAddEquiv.trans (S.s C.U p).symm
  let b : quotientForms f N T C p →ₗ[R₀] (S.K.X p).obj.obj (op C.U) :=
    { t with
      map_smul' := fun r x => by
        apply (S.s C.U p).injective
        change S.s C.U p ((S.s C.U p).symm (k (chartScalars f C.U r • (show reduced f N T C ⊗[C.U.left.unop] L from x)))) =
          S.s C.U p (r • (S.s C.U p).symm (k x))
        rw [AddEquiv.apply_symm_apply, S.scalar, AddEquiv.apply_symm_apply, map_smul] }
  refine ⟨ModuleCat.ofHom (X := quotientForms f N T C p) (Y := (S.K.X p).obj.obj (op C.U)) b, t.injective, ?_⟩
  apply word_ext f N T C p
  intro x w
  change b (projection f N T C p (word f N T C p x w)) = _
  rw [projection_word, component_word]
  let ω := exteriorPower.ιMulti C.U.left.unop p
    (fun i => KaehlerDifferential.D R₀ C.U.left.unop (w i).val)
  exact congrArg (fun z => (S.s C.U p).symm (z ⊗ₜ[C.U.left.unop] ω)) (h x)

public theorem kernel_iff (p : ℕ) (x) :
    q.component S p x = 0 ↔ projection f N T C p x = 0 := by
  obtain ⟨b,hb,h⟩ := q.compare S p
  rw [← h, ModuleCat.comp_apply, map_eq_zero_iff _ hb]

/-- Only exactness of the kernel of the graded projection is needed. -/
public theorem quasi_of_kernel
    (h : ∀ p (x : (((source f N).obj T).X p).obj C),
      projection f N T C p x = 0 → ((((source f N).obj T).d p (p+1)).app C) x = 0 →
      ∃ y, projection f N T C (p-1) y = 0 ∧ ((((source f N).obj T).d (p-1) p).app C) y = x) :
    QuasiIso (q.chain S) := by
  apply byKernel _ (q.component_onto S)
  intro p x hx hd
  obtain ⟨y,hy,he⟩ := h p x ((q.kernel_iff S p x).mp hx) hd
  exact ⟨y,(q.kernel_iff S (p-1) y).mpr hy,he⟩

end Fibre
end Exactness

end Masullo.ADIV.UncompletedCoefficientComparison.First
