module

public import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithmExact_Imports

/-! Complete, Part I, Chapter 3.

Complete Lemma I.3.4.1.1 (Finite logarithm), p. 91 (TeX lines 6956–6970): the clause that the
monoidal equivalence is symmetric. The statements are `precLogEquivalence_symmetric` and, for
finite projective modules, `precLogFiniteProjective_symmetric`.

* The base is `B_m = A_m[1/(m+1)!]`, `A_m = R[h]/h^m` (`existsUnique_precRingEquiv` identifies the
  Lean model of `FiniteLogarithm.lean` with the printed ring), for `R` with an étale frame
  `F : ZFrame d R`.
* `(precQTheory F m).Obj` is the category of `B_m`-modules with a `q`-connection
  (`PrecQConnection`), `(precTheory F m).Obj` the category of `B_m`-modules with an ordinary
  integrable connection in the parameters `x` (`PrecConnection`). Morphisms are the `B_m`-linear
  horizontal maps.
* Both are symmetric monoidal for the tensor product of `B_m`-modules. On the left the operators
  on `M ⊗ N` are (I.3.4.1.5), on the right the ordinary tensor product connection. In both cases
  the symmetry is `v ⊗ w ↦ w ⊗ v`.
* `precLogEquivalence` is given by the two printed formulas (I.3.4.1.3) and (I.3.4.1.4), the
  modules and the linear maps being unchanged.

As in the printed proof (p. 92), the modules are arbitrary modules over `B_m`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "Rm(" R "," m ")" => Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ m}

/-! ### Modules with operators

The category theory is the same for `q`-connections and for ordinary connections, and does not
depend on the ring. We record the common structure once. -/

/-- Paper: Complete Lemma I.3.4.1.1 and §I.3.4.1, p. 91. Horizontal maps: the linear maps
commuting with two given families of operators. -/
@[ext] structure HorizontalMap (B : Type) [CommRing B] {I M N : Type} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (D : I → M →+ M) (E : I → N →+ N) where
  /-- The underlying linear map. -/
  f : M →ₗ[B] N
  /-- The map commutes with the operators. -/
  horizontal : ∀ i v, f (D i v) = E i (f v)

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. A notion of connection on modules over a
commutative ring `B`, in directions `I`, with a unit and a tensor product for which the
structure maps of `B`-modules are horizontal. The two instances used here are
`precQTheory` (`q`-connections) and `precTheory` (ordinary integrable connections). -/
structure OperatorTheory (B : Type) [CommRing B] (I : Type) where
  /-- The connections on a module. -/
  Conn : ∀ (M : Type) [AddCommGroup M] [Module B M], Type
  /-- The operators of a connection. -/
  op : ∀ {M : Type} [AddCommGroup M] [Module B M], Conn M → I → M →+ M
  /-- The unit connection. -/
  unit : Conn B
  /-- The tensor product of two connections. -/
  tensor : ∀ {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N],
    Conn M → Conn N → Conn (M ⊗[B] N)
  /-- The tensor product of horizontal maps is horizontal. -/
  map_horizontal : ∀ {M N M' N' : Type} [AddCommGroup M] [Module B M] [AddCommGroup N]
    [Module B N] [AddCommGroup M'] [Module B M'] [AddCommGroup N'] [Module B N']
    (CM : Conn M) (CN : Conn N) (CM' : Conn M') (CN' : Conn N') (f : M →ₗ[B] M')
    (g : N →ₗ[B] N'), (∀ i v, f (op CM i v) = op CM' i (f v)) →
    (∀ i w, g (op CN i w) = op CN' i (g w)) → ∀ i x,
      TensorProduct.map f g (op (tensor CM CN) i x) =
        op (tensor CM' CN') i (TensorProduct.map f g x)
  /-- The symmetry is horizontal. -/
  comm_horizontal : ∀ {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (CM : Conn M) (CN : Conn N) (i : I) (x : M ⊗[B] N),
      TensorProduct.comm B M N (op (tensor CM CN) i x) =
        op (tensor CN CM) i (TensorProduct.comm B M N x)
  /-- The associator is horizontal. -/
  assoc_horizontal : ∀ {M N P : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    [AddCommGroup P] [Module B P] (CM : Conn M) (CN : Conn N) (CP : Conn P) (i : I)
    (x : (M ⊗[B] N) ⊗[B] P),
      TensorProduct.assoc B M N P (op (tensor (tensor CM CN) CP) i x) =
        op (tensor CM (tensor CN CP)) i (TensorProduct.assoc B M N P x)
  /-- The left unitor is horizontal. -/
  lid_horizontal : ∀ {M : Type} [AddCommGroup M] [Module B M] (C : Conn M) (i : I) (x : B ⊗[B] M),
    TensorProduct.lid B M (op (tensor unit C) i x) = op C i (TensorProduct.lid B M x)
  /-- The right unitor is horizontal. -/
  rid_horizontal : ∀ {M : Type} [AddCommGroup M] [Module B M] (C : Conn M) (i : I) (x : M ⊗[B] B),
    TensorProduct.rid B M (op (tensor C unit) i x) = op C i (TensorProduct.rid B M x)

section Restrict

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (P : ObjectProperty C) [P.IsMonoidal] (Q : ObjectProperty D) [Q.IsMonoidal]

open Functor.LaxMonoidal

/-- A braided functor restricted to full monoidal subcategories, with the same comparison
maps. -/
@[expose, instance_reducible] def restrictBraided (G : C ⥤ D) [G.Braided]
    (hG : ∀ X : P.FullSubcategory, Q (G.obj X.obj)) : (Q.lift (P.ι ⋙ G) hG).Braided where
  __ := Functor.CoreMonoidal.toMonoidal (F := Q.lift (P.ι ⋙ G) hG)
    { εIso := Q.isoMk (Functor.Monoidal.εIso G)
      μIso := fun X Y => Q.isoMk (Functor.Monoidal.μIso G X.obj Y.obj)
      μIso_hom_natural_left := fun f X' => Q.hom_ext (μ_natural_left G f.hom X'.obj)
      μIso_hom_natural_right := fun X' f => Q.hom_ext (μ_natural_right G X'.obj f.hom)
      associativity := fun X Y Z => Q.hom_ext (associativity G X.obj Y.obj Z.obj)
      left_unitality := fun X => Q.hom_ext (left_unitality G X.obj)
      right_unitality := fun X => Q.hom_ext (right_unitality G X.obj) }
  braided X Y := Q.hom_ext (Functor.LaxBraided.braided X.obj Y.obj)

/-- A symmetric monoidal equivalence restricts to full monoidal subcategories. -/
theorem restrictBraided_isMonoidal (e : C ≌ D) [e.functor.Braided] [e.inverse.Braided]
    [e.IsMonoidal] [Q.IsClosedUnderIsomorphisms] (h : Q.inverseImage e.functor = P) :
    letI : (e.congrFullSubcategory h).functor.Braided := restrictBraided P Q e.functor _
    letI : (e.congrFullSubcategory h).inverse.Braided := restrictBraided Q P e.inverse _
    (e.congrFullSubcategory h).IsMonoidal := by
  let : (e.congrFullSubcategory h).functor.Braided := restrictBraided P Q e.functor _
  let : (e.congrFullSubcategory h).inverse.Braided := restrictBraided Q P e.inverse _
  constructor
  · exact P.hom_ext (Adjunction.IsMonoidal.leftAdjoint_ε (adj := e.toAdjunction))
  · intro X Y
    exact P.hom_ext (Adjunction.IsMonoidal.leftAdjoint_μ (adj := e.toAdjunction) X.obj Y.obj)

end Restrict

namespace OperatorTheory

variable {B I : Type} [CommRing B]

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. A `B`-module with a connection. -/
structure Obj (T : OperatorTheory B I) where
  /-- The underlying module. -/
  M : ModuleCat.{0} B
  /-- The connection. -/
  conn : T.Conn M

variable {T : OperatorTheory B I}

/-- Morphisms are the `B`-linear horizontal maps. -/
instance instCategoryObj : Category T.Obj where
  Hom X Y := HorizontalMap B (T.op X.conn) (T.op Y.conn)
  id X := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp u w := ⟨w.f ∘ₗ u.f, fun i v => by
    rw [LinearMap.comp_apply, u.horizontal, w.horizontal, LinearMap.comp_apply]⟩

namespace Obj

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Morphisms are determined by their linear maps. -/
@[ext] theorem hom_ext {X Y : T.Obj} {u w : X ⟶ Y} (huw : u.f = w.f) : u = w :=
  HorizontalMap.ext huw

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The linear map of an identity. -/
theorem id_f (X : T.Obj) : HorizontalMap.f (𝟙 X) = LinearMap.id := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The linear map of a composite. -/
theorem comp_f {X Y Z : T.Obj} (u : X ⟶ Y) (w : Y ⟶ Z) :
    HorizontalMap.f (u ≫ w) = w.f ∘ₗ u.f := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. A horizontal linear isomorphism is an isomorphism. -/
@[expose] def isoMk {X Y : T.Obj} (e : X.M ≃ₗ[B] Y.M)
    (he : ∀ i v, e (T.op X.conn i v) = T.op Y.conn i (e v)) : X ≅ Y where
  hom := ⟨e.toLinearMap, he⟩
  inv := ⟨e.symm.toLinearMap, fun i v => e.injective (by
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, he])⟩
  hom_inv_id := hom_ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v => e.apply_symm_apply v)

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The tensor product of two objects: the tensor
product of `B`-modules with the tensor connection. -/
@[expose] def tensor (X Y : T.Obj) : T.Obj :=
  ⟨ModuleCat.of B (X.M ⊗[B] Y.M), T.tensor X.conn Y.conn⟩

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The tensor product of horizontal maps. -/
@[expose] def tensorHom {X₁ Y₁ X₂ Y₂ : T.Obj} (u : X₁ ⟶ Y₁) (w : X₂ ⟶ Y₂) :
    X₁.tensor X₂ ⟶ Y₁.tensor Y₂ :=
  ⟨TensorProduct.map u.f w.f, T.map_horizontal X₁.conn X₂.conn Y₁.conn Y₂.conn u.f w.f
    u.horizontal w.horizontal⟩

instance instMonoidalCategoryStruct : MonoidalCategoryStruct T.Obj where
  tensorObj := tensor
  whiskerLeft X _ _ u := tensorHom (𝟙 X) u
  whiskerRight u Y := tensorHom u (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := ⟨ModuleCat.of B B, T.unit⟩
  associator X Y Z := isoMk (TensorProduct.assoc B X.M Y.M Z.M)
    (T.assoc_horizontal X.conn Y.conn Z.conn)
  leftUnitor X := isoMk (TensorProduct.lid B X.M) (T.lid_horizontal X.conn)
  rightUnitor X := isoMk (TensorProduct.rid B X.M) (T.rid_horizontal X.conn)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The functor to `B`-modules forgetting the
operators. -/
@[expose] def forget (T : OperatorTheory B I) : T.Obj ⥤ ModuleCat.{0} B where
  obj X := X.M
  map u := ModuleCat.ofHom u.f

instance instFaithfulForget : (forget T).Faithful where
  map_injective huw := hom_ext (congrArg ModuleCat.Hom.hom huw)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Forgetting the operators preserves the monoidal
data on the nose. -/
@[expose] def inducingData (T : OperatorTheory B I) : Monoidal.InducingFunctorData (forget T) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ {_ _} _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance instMonoidalCategory : MonoidalCategory T.Obj :=
  Monoidal.induced (forget T) (inducingData T)

instance instMonoidalForget : (forget T).Monoidal :=
  Monoidal.fromInducedMonoidal (forget T) (inducingData T)

instance instBraidedCategory : BraidedCategory T.Obj :=
  BraidedCategory.ofFaithful (forget T)
    (fun X Y => isoMk (TensorProduct.comm B X.M Y.M) (T.comm_horizontal X.conn Y.conn))
    (fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => by rfl))

instance instBraidedForget : (forget T).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => by rfl)

instance instSymmetricCategory : SymmetricCategory T.Obj :=
  SymmetricCategory.ofFaithful (forget T)

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The module underlying a tensor product. -/
theorem tensorObj_M (X Y : T.Obj) : (X ⊗ Y).M = ModuleCat.of B (X.M ⊗[B] Y.M) := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The connection on a tensor product. -/
theorem tensorObj_conn (X Y : T.Obj) : (X ⊗ Y).conn = T.tensor X.conn Y.conn := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The module underlying the unit object. -/
theorem tensorUnit_M : (𝟙_ T.Obj).M = ModuleCat.of B B := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The connection on the unit object. -/
theorem tensorUnit_conn : (𝟙_ T.Obj).conn = T.unit := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The symmetry `M ⊗ N ≅ N ⊗ M` is
`v ⊗ w ↦ w ⊗ v`. -/
theorem braiding_tmul (X Y : T.Obj) (v : X.M) (w : Y.M) :
    (β_ X Y).hom.f (v ⊗ₜ[B] w) = w ⊗ₜ[B] v := by rfl

/-- Paper: Complete §I.3.4.1, p. 91. The connections on finite projective modules. -/
@[expose] def finiteProjective (T : OperatorTheory B I) : ObjectProperty T.Obj :=
  fun X => Module.Finite B X.M ∧ Module.Projective B X.M

instance instIsMonoidalFiniteProjective : (finiteProjective T).IsMonoidal where
  prop_unit := ⟨Module.Finite.self B, Module.Projective.of_free⟩
  prop_tensor X Y hX hY := by
    obtain ⟨_, _⟩ := hX
    obtain ⟨_, _⟩ := hY
    exact ⟨inferInstanceAs (Module.Finite B (X.M ⊗[B] Y.M)),
      inferInstanceAs (Module.Projective B (X.M ⊗[B] Y.M))⟩

instance instIsClosedFiniteProjective : (finiteProjective T).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨_, _⟩ : Module.Finite B X.M ∧ Module.Projective B X.M := hX
    let l : X.M ≃ₗ[B] Y.M := ((forget T).mapIso e).toLinearEquiv
    exact ⟨Module.Finite.equiv l, Module.Projective.of_equiv l⟩

end Obj

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. A passage between two notions of connection on
the same modules, compatible with horizontal maps, units and tensor products. -/
structure Passage (T T' : OperatorTheory B I) where
  /-- The new connection on the same module. -/
  conn : ∀ {M : Type} [AddCommGroup M] [Module B M], T.Conn M → T'.Conn M
  /-- Horizontal maps remain horizontal. -/
  horizontal : ∀ {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (CM : T.Conn M) (CN : T.Conn N) (f : M →ₗ[B] N),
    (∀ i v, f (T.op CM i v) = T.op CN i (f v)) →
      ∀ i v, f (T'.op (conn CM) i v) = T'.op (conn CN) i (f v)
  /-- The unit goes to the unit. -/
  conn_unit : conn T.unit = T'.unit
  /-- Tensor products go to tensor products. -/
  conn_tensor : ∀ {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (CM : T.Conn M) (CN : T.Conn N),
    conn (T.tensor CM CN) = T'.tensor (conn CM) (conn CN)

namespace Passage

variable {T' : OperatorTheory B I}

/-- Equal connections have the same operators. -/
theorem op_congr {M : Type} [AddCommGroup M] [Module B M] {C C' : T.Conn M} (hC : C = C') (i : I)
    (v : M) : LinearEquiv.refl B M (T.op C i v) = T.op C' i (LinearEquiv.refl B M v) := by
  subst hC
  rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The functor of a passage: the module and the linear
maps are unchanged. -/
@[expose] def functor (p : Passage T T') : T.Obj ⥤ T'.Obj where
  obj X := ⟨X.M, p.conn X.conn⟩
  map {X Y} u := ⟨u.f, p.horizontal X.conn Y.conn u.f u.horizontal⟩

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The monoidal structure of the functor of a
passage: the comparison maps are the identity of `B` and of `M ⊗ N`. -/
@[expose] def coreMonoidal (p : Passage T T') : p.functor.CoreMonoidal where
  εIso := Obj.isoMk (LinearEquiv.refl B B) (op_congr p.conn_unit.symm)
  μIso X Y := Obj.isoMk (LinearEquiv.refl B (X.M ⊗[B] Y.M))
    (op_congr (p.conn_tensor X.conn Y.conn).symm)
  μIso_hom_natural_left _ _ := Obj.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ := Obj.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ := Obj.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := Obj.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := Obj.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance instMonoidalFunctor (p : Passage T T') : p.functor.Monoidal := p.coreMonoidal.toMonoidal

instance instBraidedFunctor (p : Passage T T') : p.functor.Braided where
  braided _ _ := Obj.hom_ext (TensorProduct.ext' fun _ _ => rfl)

open Functor.LaxMonoidal

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The comparison of tensor products is the identity
of `M ⊗ N`. -/
theorem μ_tmul (p : Passage T T') (X Y : T.Obj) (v : X.M) (w : Y.M) :
    (μ p.functor X Y).f (v ⊗ₜ[B] w) = v ⊗ₜ[B] w := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The comparison of units is the identity
of `B`. -/
theorem ε_apply (p : Passage T T') (a : B) : (ε p.functor).f a = a := by rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Two passages in opposite directions are inverse to
each other on connections. -/
structure Inverse (p : Passage T T') (p' : Passage T' T) : Prop where
  /-- Going there and back is the identity. -/
  left : ∀ {M : Type} [AddCommGroup M] [Module B M] (C : T.Conn M), p'.conn (p.conn C) = C
  /-- Going back and there is the identity. -/
  right : ∀ {M : Type} [AddCommGroup M] [Module B M] (C : T'.Conn M), p.conn (p'.conn C) = C

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Two inverse passages give an equivalence of
categories. The unit and the counit are the identity on underlying modules. -/
@[expose] def equivalence (p : Passage T T') (p' : Passage T' T) (h : p.Inverse p') :
    T.Obj ≌ T'.Obj where
  functor := p.functor
  inverse := p'.functor
  unitIso := NatIso.ofComponents
    (fun X => Obj.isoMk (LinearEquiv.refl B X.M) (op_congr (h.left X.conn).symm))
    (fun _ => Obj.hom_ext rfl)
  counitIso := NatIso.ofComponents
    (fun X => Obj.isoMk (LinearEquiv.refl B X.M) (op_congr (h.right X.conn)))
    (fun _ => Obj.hom_ext rfl)
  functor_unitIso_comp _ := Obj.hom_ext rfl

instance instBraidedEquivalenceFunctor (p : Passage T T') (p' : Passage T' T)
    (h : p.Inverse p') : (p.equivalence p' h).functor.Braided :=
  p.instBraidedFunctor

instance instBraidedEquivalenceInverse (p : Passage T T') (p' : Passage T' T)
    (h : p.Inverse p') : (p.equivalence p' h).inverse.Braided :=
  p'.instBraidedFunctor

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The equivalence of two inverse passages is
monoidal. -/
theorem equivalence_isMonoidal (p : Passage T T') (p' : Passage T' T) (h : p.Inverse p') :
    (p.equivalence p' h).IsMonoidal where
  leftAdjoint_ε := Obj.hom_ext rfl
  leftAdjoint_μ _ _ := Obj.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Paper: Complete Lemma I.3.4.1.1 and §I.3.4.1, p. 91. The equivalence of two inverse passages
restricted to finite projective modules. -/
@[expose] def finiteProjectiveEquivalence (p : Passage T T') (p' : Passage T' T)
    (h : p.Inverse p') :
    (Obj.finiteProjective T).FullSubcategory ≌ (Obj.finiteProjective T').FullSubcategory :=
  (p.equivalence p' h).congrFullSubcategory rfl

instance instBraidedFiniteProjectiveFunctor (p : Passage T T') (p' : Passage T' T)
    (h : p.Inverse p') : (p.finiteProjectiveEquivalence p' h).functor.Braided :=
  restrictBraided _ _ (p.equivalence p' h).functor _

instance instBraidedFiniteProjectiveInverse (p : Passage T T') (p' : Passage T' T)
    (h : p.Inverse p') : (p.finiteProjectiveEquivalence p' h).inverse.Braided :=
  restrictBraided _ _ (p.equivalence p' h).inverse _

/-- Paper: Complete Lemma I.3.4.1.1 and §I.3.4.1, p. 91. The restricted equivalence is
monoidal. -/
theorem finiteProjectiveEquivalence_isMonoidal (p : Passage T T') (p' : Passage T' T)
    (h : p.Inverse p') : (p.finiteProjectiveEquivalence p' h).IsMonoidal :=
  have := p.equivalence_isMonoidal p' h
  restrictBraided_isMonoidal (Obj.finiteProjective T) (Obj.finiteProjective T')
    (p.equivalence p' h) rfl

end Passage

end OperatorTheory

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### Private helpers -/

section Sw327Tensor

variable {B : Type} [CommRing B] {M N P M' N' : Type}
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P]
  [AddCommGroup M'] [Module B M'] [AddCommGroup N'] [Module B N']

/-- The tensor product of two maps intertwining the factors intertwines the tensor operators. -/
private theorem sw327_37_map (c : B) {D : M →+ M} {E : N →+ N} {D' : M' →+ M'} {E' : N' →+ N'}
    {T : M ⊗[B] N →+ M ⊗[B] N} {T' : M' ⊗[B] N' →+ M' ⊗[B] N'}
    (hT : ∀ v w, T (v ⊗ₜ w) = D v ⊗ₜ w + v ⊗ₜ E w + c • (D v ⊗ₜ E w))
    (hT' : ∀ v w, T' (v ⊗ₜ w) = D' v ⊗ₜ w + v ⊗ₜ E' w + c • (D' v ⊗ₜ E' w))
    (f : M →ₗ[B] M') (g : N →ₗ[B] N') (hf : ∀ v, f (D v) = D' (f v))
    (hg : ∀ w, g (E w) = E' (g w)) (x : M ⊗[B] N) :
    TensorProduct.map f g (T x) = T' (TensorProduct.map f g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [hT, map_add, map_add, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, hT', hf, hg]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The flip of the factors intertwines the two tensor operators. -/
private theorem sw327_37_comm (c : B) {D : M →+ M} {E : N →+ N}
    {T : M ⊗[B] N →+ M ⊗[B] N} {T' : N ⊗[B] M →+ N ⊗[B] M}
    (hT : ∀ v w, T (v ⊗ₜ w) = D v ⊗ₜ w + v ⊗ₜ E w + c • (D v ⊗ₜ E w))
    (hT' : ∀ w v, T' (w ⊗ₜ v) = E w ⊗ₜ v + w ⊗ₜ D v + c • (E w ⊗ₜ D v)) (x : M ⊗[B] N) :
    TensorProduct.comm B M N (T x) = T' (TensorProduct.comm B M N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [hT, map_add, map_add, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul, hT', add_comm (w ⊗ₜ[B] D v)]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The associator intertwines the two threefold tensor operators. -/
private theorem sw327_37_assoc (c : B) {D : M →+ M} {E : N →+ N} {G : P →+ P}
    {T : M ⊗[B] N →+ M ⊗[B] N} {U : N ⊗[B] P →+ N ⊗[B] P}
    {T' : (M ⊗[B] N) ⊗[B] P →+ (M ⊗[B] N) ⊗[B] P}
    {U' : M ⊗[B] (N ⊗[B] P) →+ M ⊗[B] (N ⊗[B] P)}
    (hT : ∀ v w, T (v ⊗ₜ w) = D v ⊗ₜ w + v ⊗ₜ E w + c • (D v ⊗ₜ E w))
    (hU : ∀ v w, U (v ⊗ₜ w) = E v ⊗ₜ w + v ⊗ₜ G w + c • (E v ⊗ₜ G w))
    (hT' : ∀ v w, T' (v ⊗ₜ w) = T v ⊗ₜ w + v ⊗ₜ G w + c • (T v ⊗ₜ G w))
    (hU' : ∀ v w, U' (v ⊗ₜ w) = D v ⊗ₜ w + v ⊗ₜ U w + c • (D v ⊗ₜ U w))
    (x : (M ⊗[B] N) ⊗[B] P) :
    TensorProduct.assoc B M N P (T' x) = U' (TensorProduct.assoc B M N P x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y p =>
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
      rw [hT', hT, TensorProduct.assoc_tmul, hU', hU]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, TensorProduct.assoc_tmul, smul_add]
      abel
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Additive operators on a tensor product agree if they agree on simple tensors. -/
private theorem sw327_37_tensor_ext {T U : M ⊗[B] N →+ M ⊗[B] N}
    (hT : ∀ v w, T (v ⊗ₜ w) = U (v ⊗ₜ w)) : T = U := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul v w => exact hT v w
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Sw327Tensor

section Sw327Local

variable {A B : Type} [CommRing A] [CommRing B]

/-- Two additive endomorphisms of a ring generated by the image of `p` and the inverse of an
integer agree as soon as they agree on the image of `p`. -/
private theorem sw327_37_ext (p : A →+* B) (n : ℕ) (u : B) (hu : (n : B) * u = 1)
    (hs : ∀ y : B, ∃ (a : A) (k : ℕ), y = p a * u ^ k) (E₁ E₂ : B →+ B)
    (hE : ∀ a, E₁ (p a) = E₂ (p a)) : E₁ = E₂ := by
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨a, k, rfl⟩ := hs y
  have key : ∀ (E : B →+ B) (z : B), E z = u ^ k * E ((n ^ k : ℕ) • z) := fun E z => by
    rw [map_nsmul, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, ← mul_pow, mul_comm u, hu, one_pow,
      one_mul]
  have hz : (n ^ k : ℕ) • (p a * u ^ k) = p a := by
    rw [nsmul_eq_mul, Nat.cast_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]
  rw [key E₁, key E₂, hz, hE]

/-- Transfer of a twisted Leibniz rule along `p`. -/
private theorem sw327_37_leibniz (p : A →+* B) (n : ℕ) (u : B) (hu : (n : B) * u = 1)
    (hs : ∀ y : B, ∃ (a : A) (k : ℕ), y = p a * u ^ k) (σ : B →+* B) (δ : B →+ B)
    (σA δA : A → A) (hσ : ∀ a, σ (p a) = p (σA a)) (hδ : ∀ a, δ (p a) = p (δA a))
    (hL : ∀ a b, δA (a * b) = δA a * b + σA a * δA b) (f g : B) :
    δ (f * g) = δ f * g + σ f * δ g := by
  have step1 : ∀ (f : B) (b : A), δ (f * p b) = δ f * p b + σ f * p (δA b) := fun f b =>
    DFunLike.congr_fun (sw327_37_ext p n u hu hs
      (δ.comp (AddMonoidHom.mulRight (p b)))
      ((AddMonoidHom.mulRight (p b)).comp δ +
        (AddMonoidHom.mulRight (p (δA b))).comp σ.toAddMonoidHom)
      (fun a => by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.mulRight_apply,
          RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
        rw [← map_mul, hδ, hδ, hσ, hL, map_add, map_mul, map_mul])) f
  exact DFunLike.congr_fun (sw327_37_ext p n u hu hs
      (δ.comp (AddMonoidHom.mulLeft f))
      (AddMonoidHom.mulLeft (δ f) + (AddMonoidHom.mulLeft (σ f)).comp δ)
      (fun b => by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.coe_mulLeft]
        rw [step1, hδ])) g

/-- Transfer of a commutation relation along `p`. -/
private theorem sw327_37_commute (p : A →+* B) (n : ℕ) (u : B) (hu : (n : B) * u = 1)
    (hs : ∀ y : B, ∃ (a : A) (k : ℕ), y = p a * u ^ k) (E₁ E₂ : B →+ B) (EA₁ EA₂ : A → A)
    (h₁ : ∀ a, E₁ (p a) = p (EA₁ a)) (h₂ : ∀ a, E₂ (p a) = p (EA₂ a))
    (hc : ∀ a, EA₁ (EA₂ a) = EA₂ (EA₁ a)) (y : B) : E₁ (E₂ y) = E₂ (E₁ y) :=
  DFunLike.congr_fun (sw327_37_ext p n u hu hs (E₁.comp E₂) (E₂.comp E₁) (fun a => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h₂, h₁, h₁, h₂, hc])) y

/-- `(m+1)!` times its inverse is `1` in the precision ring. -/
private theorem sw327_37_inv (R : Type) [CommRing R] (m : ℕ) :
    ((((m + 1).factorial : ℕ)) : Bm(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 := by
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rwa [map_natCast] at h1

/-- Every element of the precision ring is `precMap a * ((m+1)!)⁻ᵏ`. -/
private theorem sw327_37_surj (R : Type) [CommRing R] (m : ℕ) (y : Bm(R, m)) :
    ∃ (a : Ah(R)) (k : ℕ), y = precMap R m a *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k := by
  obtain ⟨n, a', ha'⟩ := IsLocalization.Away.surj ((((m + 1).factorial : ℕ)) : Am(R, m)) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  refine ⟨a, n, ?_⟩
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [precMap, RingHom.comp_apply, ← ha', mul_assoc, ← mul_pow, h1, one_pow, mul_one]

end Sw327Local

section Sw327Ext

variable {F : ZFrame d R} {m : ℕ} {M : Type} [AddCommGroup M] [Module Bm(R, m) M]

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. A `q`-connection is determined by its operators. -/
theorem PrecQConnection.ext {C C' : PrecQConnection F m M} (hD : C.D = C'.D) : C = C' := by
  cases C
  cases C'
  cases hD
  rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. An integrable connection is determined by its
operators. -/
theorem PrecConnection.ext {L L' : PrecConnection F m M} (hN : L.N = L'.N) : L = L' := by
  cases L
  cases L'
  cases hN
  rfl

end Sw327Ext

section Sw327Ring

variable {A R : Type} [CommRing A] [CommRing R]

/-- Truncated polynomials and truncated power series agree. -/
private theorem sw327_37_trunc (R : Type) [CommRing R] (m : ℕ) :
    ∃ e : (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)} ^ m) ≃+*
        (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ m}),
      ∀ p : Polynomial R, e (Ideal.Quotient.mk _ (p : PowerSeries R)) = Ideal.Quotient.mk _ p := by
  let φ : Polynomial R →+* (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)} ^ m) :=
    (Ideal.Quotient.mk _).comp Polynomial.coeToPowerSeries.ringHom
  have hker : RingHom.ker φ = Ideal.span {(Polynomial.X : Polynomial R) ^ m} := by
    ext p
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨PowerSeries.trunc m f, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, ite_eq_left hn, sub_self]
  refine ⟨((Ideal.quotEquivOfEq hker).symm.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)).symm, fun p => ?_⟩
  rw [RingEquiv.symm_apply_eq]
  rfl

/-- The localization of `A/(t)^m` at an integer, for a ring `A` identified with `R⟦h⟧`. -/
private theorem sw327_37_ringEquiv (e : A ≃+* PowerSeries R) (t : A) (ht : e t = PowerSeries.X)
    (ι : R → A) (hι : ∀ r, e (ι r) = PowerSeries.C r) (m n : ℕ) :
    ∃! E : Localization.Away ((n : ℕ) : A ⧸ Ideal.span {t} ^ m) ≃+*
        Localization.Away ((n : ℕ) : Rm(R, m)),
      E (algebraMap (A ⧸ Ideal.span {t} ^ m) _ (Ideal.Quotient.mk _ t)) =
          algebraMap Rm(R, m) _ (Ideal.Quotient.mk _ Polynomial.X) ∧
        ∀ r : R, E (algebraMap (A ⧸ Ideal.span {t} ^ m) _ (Ideal.Quotient.mk _ (ι r))) =
          algebraMap Rm(R, m) _ (Ideal.Quotient.mk _ (Polynomial.C r)) := by
  obtain ⟨e₂, he₂⟩ := sw327_37_trunc R m
  have hI : Ideal.span {(PowerSeries.X : PowerSeries R)} ^ m =
      (Ideal.span {t} ^ m).map (e : A →+* PowerSeries R) := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, ht]
  let e₁ := (Ideal.quotientEquiv _ _ e hI).trans e₂
  have h₁ : ∀ (a : A) (p : Polynomial R), e a = p → e₁ (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ p := fun a p hp => by
    rw [RingEquiv.trans_apply, Ideal.quotientEquiv_mk, hp, he₂]
  have hM : (Submonoid.powers ((n : ℕ) : A ⧸ Ideal.span {t} ^ m)).map e₁.toMonoidHom =
      Submonoid.powers
        ((n : ℕ) : Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ m}) := by
    rw [Submonoid.map_powers]
    exact congrArg _ (map_natCast e₁ n)
  let E := IsLocalization.ringEquivOfRingEquiv
    (Localization.Away ((n : ℕ) : A ⧸ Ideal.span {t} ^ m))
    (Localization.Away ((n : ℕ) : Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ m}))
    e₁ hM
  have hE : ∀ a, E (algebraMap (A ⧸ Ideal.span {t} ^ m) _ a) =
      algebraMap Rm(R, m) _ (e₁ a) := fun a =>
    IsLocalization.ringEquivOfRingEquiv_eq hM a
  have hEt := (hE _).trans (congrArg _ (h₁ t Polynomial.X (ht.trans Polynomial.coe_X.symm)))
  have hEr := fun r => (hE _).trans
    (congrArg _ (h₁ (ι r) (Polynomial.C r) ((hι r).trans (Polynomial.coe_C r).symm)))
  refine ⟨E, ⟨hEt, hEr⟩, fun E' hE' => ?_⟩
  have hs : E'.symm.toRingHom = E.symm.toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers ((n : ℕ) : Polynomial R ⧸
      Ideal.span {(Polynomial.X : Polynomial R) ^ m})) (Ideal.Quotient.ringHom_ext
        (Polynomial.ringHom_ext (fun r => ?_) ?_))
    · exact (E'.symm_apply_eq.mpr (hE'.2 r).symm).trans (E.symm_apply_eq.mpr (hEr r).symm).symm
    · exact (E'.symm_apply_eq.mpr hE'.1.symm).trans (E.symm_apply_eq.mpr hEt.symm).symm
  exact RingEquiv.symm_bijective.injective (RingEquiv.ext fun x => DFunLike.congr_fun hs x)

end Sw327Ring

/-! ### The precision ring -/

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The precision ring `B_m` is the printed ring
`A_m[1/(m+1)!]`, `A_m = R[h]/h^m`: there is exactly one ring isomorphism sending `h` to `h` and
fixing the constants `r ∈ R`. -/
theorem existsUnique_precRingEquiv (R : Type) [CommRing R] (m : ℕ) :
    ∃! e : Bm(R, m) ≃+* Localization.Away (((m + 1).factorial : ℕ) : Rm(R, m)),
      e (precH R m) = algebraMap Rm(R, m) _ (Ideal.Quotient.mk _ Polynomial.X) ∧
        ∀ r : R, e (precMap R m (algebraMap (S ⊗[ℤ] R) Ah(R) (1 ⊗ₜ r))) =
          algebraMap Rm(R, m) _ (Ideal.Quotient.mk _ (Polynomial.C r)) :=
  sw327_37_ringEquiv (constLiftEquiv R) (algebraMap S Ah(R) h) (constLiftEquiv_spec R).1
    (fun r => algebraMap (S ⊗[ℤ] R) Ah(R) (1 ⊗ₜ r)) (constLiftEquiv_spec R).2 m (m + 1).factorial

/-! ### Unit connections -/

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The twisted Leibniz rule
`∂_{q,i}(fg) = ∂_{q,i}(f)g + γᵢ(f)∂_{q,i}(g)` on the precision ring. -/
theorem precJackson_smul (F : ZFrame d R) (m : ℕ) (i : Fin d) (f g : Bm(R, m)) :
    precJackson F m i (f • g) =
      precJackson F m i f • g + precShift F m i f • precJackson F m i g :=
  sw327_37_leibniz (precMap R m) _ _ (sw327_37_inv R m) (sw327_37_surj R m)
    (precShift F m i) (precJackson F m i) (F.lift.shift i) (F.lift.partialOp i)
    (precShift_precMap F m i) (precJackson_precMap F m i) (fun a b => unit_leibniz F i a b) f g

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The Jackson derivatives commute on the precision
ring. -/
theorem precJackson_comm (F : ZFrame d R) (m : ℕ) (i j : Fin d) (f : Bm(R, m)) :
    precJackson F m i (precJackson F m j f) = precJackson F m j (precJackson F m i f) :=
  sw327_37_commute (precMap R m) _ _ (sw327_37_inv R m) (sw327_37_surj R m)
    (precJackson F m i) (precJackson F m j) (F.lift.partialOp i) (F.lift.partialOp j)
    (precJackson_precMap F m i) (precJackson_precMap F m j)
    (fun a => F.lift.partial_commute i j a) f

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The unit `q`-connection on the precision ring,
`Dᵢ = ∂_{q,i}`. -/
@[expose] def PrecQConnection.unit (F : ZFrame d R) (m : ℕ) : PrecQConnection F m Bm(R, m) where
  D := precJackson F m
  comm := precJackson_comm F m
  leibniz := precJackson_smul F m

/-! ### The two passages on objects -/

section Passage

variable {F : ZFrame d R} {m : ℕ} {M : Type} [AddCommGroup M] [Module Bm(R, m) M]

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.3), p. 91. The integrable connection
`∇ᵢ = (h/λ) ∑_{j=1}^{m} (-1)^{j-1} h^{j-1}/j · Dᵢ(xᵢDᵢ)^{j-1}` of a `q`-connection. -/
@[expose] def PrecQConnection.log (C : PrecQConnection F m M) : PrecConnection F m M where
  N i := logOp F m i (C.D i)
  comm i j v := by
    obtain ⟨L, hL⟩ := logOp_connection F m C
    rw [← hL, ← hL]
    exact L.comm i j v
  leibniz i f v := by
    obtain ⟨L, hL⟩ := logOp_connection F m C
    rw [← hL]
    exact L.leibniz i f v

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.4), p. 91. The `q`-connection
`Dᵢ = (λ/h) ∑_{j=1}^{m} λ^{j-1}/j! · ∇ᵢ(xᵢ∇ᵢ)^{j-1}` of an integrable connection. -/
@[expose] def PrecConnection.exp (L : PrecConnection F m M) : PrecQConnection F m M where
  D i := expOp F m i (L.N i)
  comm i j v := by
    obtain ⟨C, hC⟩ := expOp_qConnection F m L
    rw [← hC, ← hC]
    exact C.comm i j v
  leibniz i f v := by
    obtain ⟨C, hC⟩ := expOp_qConnection F m L
    rw [← hC]
    exact C.leibniz i f v

end Passage

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The unit integrable connection on the precision
ring, `∇ᵢ = ∂ᵢ`. -/
@[expose] def PrecConnection.unit (F : ZFrame d R) (m : ℕ) : PrecConnection F m Bm(R, m) where
  N i := (precPartial F m i).toLinearMap.toAddMonoidHom
  comm i j v := by
    rw [← logOp_unit, ← logOp_unit]
    exact (PrecQConnection.unit F m).log.comm i j v
  leibniz i f v := by
    rw [← logOp_unit]
    exact (PrecQConnection.unit F m).log.leibniz i f v

/-! ### Tensor products -/

section Tensor

variable {F : ZFrame d R} {m : ℕ} {M N : Type} [AddCommGroup M] [Module Bm(R, m) M]
  [AddCommGroup N] [Module Bm(R, m) N]

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.5), pp. 91–92. The tensor product of two
`q`-connections over the precision ring. -/
def PrecQConnection.tensor (CM : PrecQConnection F m M) (CN : PrecQConnection F m N) :
    PrecQConnection F m (M ⊗[Bm(R, m)] N) :=
  (exists_precTensor F m CM CN).exists.choose

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.5), pp. 91–92. Characterizing lemma:
`Dᵢ(v ⊗ w) = Dᵢ(v) ⊗ w + v ⊗ Dᵢ(w) + h xᵢ Dᵢ(v) ⊗ Dᵢ(w)`. -/
theorem PrecQConnection.tensor_tmul (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (i : Fin d) (v : M) (w : N) :
    (CM.tensor CN).D i (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
      (precH R m * precMap R m (F.lift.t i)) • (CM.D i v ⊗ₜ CN.D i w) :=
  (exists_precTensor F m CM CN).exists.choose_spec i v w

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The ordinary tensor product of two integrable
connections: there is exactly one integrable connection on `M ⊗ N` with
`∇ᵢ(v ⊗ w) = ∇ᵢ(v) ⊗ w + v ⊗ ∇ᵢ(w)`. -/
theorem exists_precConnectionTensor (LM : PrecConnection F m M) (LN : PrecConnection F m N) :
    ∃! L : PrecConnection F m (M ⊗[Bm(R, m)] N), ∀ i (v : M) (w : N),
      L.N i (v ⊗ₜ w) = LM.N i v ⊗ₜ w + v ⊗ₜ LN.N i w := by
  refine ⟨(LM.exp.tensor LN.exp).log, fun i v w => ?_, ?_⟩
  · have h1 := logOp_tensor F m LM.exp LN.exp i _ (LM.exp.tensor_tmul LN.exp i) v w
    have hM : logOp F m i (LM.exp.D i) = LM.N i := logOp_expOp F m LM i
    have hN : logOp F m i (LN.exp.D i) = LN.N i := logOp_expOp F m LN i
    rw [hM, hN] at h1
    exact h1
  · intro L hL
    have hN : L.N = (LM.exp.tensor LN.exp).log.N := funext fun i =>
      sw327_37_tensor_ext fun v w => by
        have h1 := logOp_tensor F m LM.exp LN.exp i _ (LM.exp.tensor_tmul LN.exp i) v w
        rw [show logOp F m i (LM.exp.D i) = LM.N i from logOp_expOp F m LM i,
          show logOp F m i (LN.exp.D i) = LN.N i from logOp_expOp F m LN i] at h1
        exact (hL i v w).trans h1.symm
    exact PrecConnection.ext hN

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The ordinary tensor product of two integrable
connections over the precision ring. -/
def PrecConnection.tensor (LM : PrecConnection F m M) (LN : PrecConnection F m N) :
    PrecConnection F m (M ⊗[Bm(R, m)] N) :=
  (exists_precConnectionTensor LM LN).exists.choose

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Characterizing lemma:
`∇ᵢ(v ⊗ w) = ∇ᵢ(v) ⊗ w + v ⊗ ∇ᵢ(w)`. -/
theorem PrecConnection.tensor_tmul (LM : PrecConnection F m M) (LN : PrecConnection F m N)
    (i : Fin d) (v : M) (w : N) :
    (LM.tensor LN).N i (v ⊗ₜ w) = LM.N i v ⊗ₜ w + v ⊗ₜ LN.N i w :=
  (exists_precConnectionTensor LM LN).exists.choose_spec i v w

end Tensor

/-! ### Horizontality of the structure maps -/

section Structure

variable {F : ZFrame d R} {m : ℕ} {M N P M' N' : Type} [AddCommGroup M] [Module Bm(R, m) M]
  [AddCommGroup N] [Module Bm(R, m) N] [AddCommGroup P] [Module Bm(R, m) P]
  [AddCommGroup M'] [Module Bm(R, m) M'] [AddCommGroup N'] [Module Bm(R, m) N']

/-- The ordinary tensor rule in the form with a (zero) mixed term. -/
private theorem sw327_37_tmul_zero (LM : PrecConnection F m M) (LN : PrecConnection F m N)
    (i : Fin d) (v : M) (w : N) :
    (LM.tensor LN).N i (v ⊗ₜ w) = LM.N i v ⊗ₜ w + v ⊗ₜ LN.N i w +
      (0 : Bm(R, m)) • (LM.N i v ⊗ₜ LN.N i w) := by
  rw [LM.tensor_tmul, zero_smul, add_zero]

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The left unitor is
horizontal for the ordinary tensor connection. -/
theorem PrecConnection.lid_horizontal (L : PrecConnection F m M) (i : Fin d)
    (x : Bm(R, m) ⊗[Bm(R, m)] M) :
    TensorProduct.lid Bm(R, m) M (((PrecConnection.unit F m).tensor L).N i x) =
      L.N i (TensorProduct.lid Bm(R, m) M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f v =>
    rw [PrecConnection.tensor_tmul, map_add, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, L.leibniz]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The right unitor is
horizontal for the ordinary tensor connection. -/
theorem PrecConnection.rid_horizontal (L : PrecConnection F m M) (i : Fin d)
    (x : M ⊗[Bm(R, m)] Bm(R, m)) :
    TensorProduct.rid Bm(R, m) M ((L.tensor (PrecConnection.unit F m)).N i x) =
      L.N i (TensorProduct.rid Bm(R, m) M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v f =>
    rw [PrecConnection.tensor_tmul, map_add, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, L.leibniz, add_comm]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The logarithm of the tensor `q`-connection is the ordinary tensor connection of the
logarithms, as operators. -/
private theorem sw327_37_log_tensor (CM : PrecQConnection F m M) (CN : PrecQConnection F m N) :
    (CM.tensor CN).log = CM.log.tensor CN.log :=
  PrecConnection.ext (funext fun i => sw327_37_tensor_ext fun v w =>
    (logOp_tensor F m CM CN i _ (CM.tensor_tmul CN i) v w).trans
      (CM.log.tensor_tmul CN.log i v w).symm)

/-- The logarithm of the unit `q`-connection is the unit connection. -/
private theorem sw327_37_log_unit (F : ZFrame d R) (m : ℕ) :
    (PrecQConnection.unit F m).log = PrecConnection.unit F m :=
  PrecConnection.ext (funext fun i => logOp_unit F m i)

/-- Horizontality for the logarithms implies horizontality for the `q`-connections. -/
private theorem sw327_37_of_log (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (f : M →ₗ[Bm(R, m)] N) (i : Fin d) (hf : ∀ v, f (CM.log.N i v) = CN.log.N i (f v)) (v : M) :
    f (CM.D i v) = CN.D i (f v) :=
  (logOp_horizontal_iff F m CM CN f i).mpr hf v

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The left unitor is
horizontal for the tensor `q`-connection. -/
theorem PrecQConnection.lid_horizontal (C : PrecQConnection F m M) (i : Fin d)
    (x : Bm(R, m) ⊗[Bm(R, m)] M) :
    TensorProduct.lid Bm(R, m) M (((PrecQConnection.unit F m).tensor C).D i x) =
      C.D i (TensorProduct.lid Bm(R, m) M x) :=
  sw327_37_of_log _ _ (TensorProduct.lid Bm(R, m) M).toLinearMap i (fun y => by
    rw [sw327_37_log_tensor, sw327_37_log_unit]
    exact PrecConnection.lid_horizontal C.log i y) x

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The right unitor is
horizontal for the tensor `q`-connection. -/
theorem PrecQConnection.rid_horizontal (C : PrecQConnection F m M) (i : Fin d)
    (x : M ⊗[Bm(R, m)] Bm(R, m)) :
    TensorProduct.rid Bm(R, m) M ((C.tensor (PrecQConnection.unit F m)).D i x) =
      C.D i (TensorProduct.rid Bm(R, m) M x) :=
  sw327_37_of_log _ _ (TensorProduct.rid Bm(R, m) M).toLinearMap i (fun y => by
    rw [sw327_37_log_tensor, sw327_37_log_unit]
    exact PrecConnection.rid_horizontal C.log i y) x

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The tensor product of two horizontal maps is
horizontal for the tensor `q`-connections. -/
theorem PrecQConnection.map_horizontal (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (CM' : PrecQConnection F m M') (CN' : PrecQConnection F m N') (f : M →ₗ[Bm(R, m)] M')
    (g : N →ₗ[Bm(R, m)] N') (hf : ∀ i v, f (CM.D i v) = CM'.D i (f v))
    (hg : ∀ i w, g (CN.D i w) = CN'.D i (g w)) (i : Fin d) (x : M ⊗[Bm(R, m)] N) :
    TensorProduct.map f g ((CM.tensor CN).D i x) =
      (CM'.tensor CN').D i (TensorProduct.map f g x) :=
  sw327_37_map _ (PrecQConnection.tensor_tmul CM CN i) (PrecQConnection.tensor_tmul CM' CN' i) f g
    (hf i) (hg i) x

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The symmetry `M ⊗ N ≅ N ⊗ M` is horizontal for
the tensor `q`-connections. -/
theorem PrecQConnection.comm_horizontal (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (i : Fin d) (x : M ⊗[Bm(R, m)] N) :
    TensorProduct.comm Bm(R, m) M N ((CM.tensor CN).D i x) =
      (CN.tensor CM).D i (TensorProduct.comm Bm(R, m) M N x) :=
  sw327_37_comm _ (PrecQConnection.tensor_tmul CM CN i) (PrecQConnection.tensor_tmul CN CM i) x

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The associator is horizontal for
the tensor `q`-connections. -/
theorem PrecQConnection.assoc_horizontal (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (CP : PrecQConnection F m P) (i : Fin d) (x : (M ⊗[Bm(R, m)] N) ⊗[Bm(R, m)] P) :
    TensorProduct.assoc Bm(R, m) M N P (((CM.tensor CN).tensor CP).D i x) =
      (CM.tensor (CN.tensor CP)).D i (TensorProduct.assoc Bm(R, m) M N P x) :=
  sw327_37_assoc _ (PrecQConnection.tensor_tmul CM CN i) (PrecQConnection.tensor_tmul CN CP i)
    (PrecQConnection.tensor_tmul (CM.tensor CN) CP i)
    (PrecQConnection.tensor_tmul CM (CN.tensor CP) i) x

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The tensor product of two horizontal maps is
horizontal for the ordinary tensor product connections. -/
theorem PrecConnection.map_horizontal (CM : PrecConnection F m M) (CN : PrecConnection F m N)
    (CM' : PrecConnection F m M') (CN' : PrecConnection F m N') (f : M →ₗ[Bm(R, m)] M')
    (g : N →ₗ[Bm(R, m)] N') (hf : ∀ i v, f (CM.N i v) = CM'.N i (f v))
    (hg : ∀ i w, g (CN.N i w) = CN'.N i (g w)) (i : Fin d) (x : M ⊗[Bm(R, m)] N) :
    TensorProduct.map f g ((CM.tensor CN).N i x) =
      (CM'.tensor CN').N i (TensorProduct.map f g x) :=
  sw327_37_map _ (sw327_37_tmul_zero CM CN i) (sw327_37_tmul_zero CM' CN' i) f g (hf i) (hg i) x

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The symmetry `M ⊗ N ≅ N ⊗ M` is horizontal for
the ordinary tensor product connections. -/
theorem PrecConnection.comm_horizontal (CM : PrecConnection F m M) (CN : PrecConnection F m N)
    (i : Fin d) (x : M ⊗[Bm(R, m)] N) :
    TensorProduct.comm Bm(R, m) M N ((CM.tensor CN).N i x) =
      (CN.tensor CM).N i (TensorProduct.comm Bm(R, m) M N x) :=
  sw327_37_comm _ (sw327_37_tmul_zero CM CN i) (sw327_37_tmul_zero CN CM i) x

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The associator is horizontal for
the ordinary tensor product connections. -/
theorem PrecConnection.assoc_horizontal (CM : PrecConnection F m M) (CN : PrecConnection F m N)
    (CP : PrecConnection F m P) (i : Fin d) (x : (M ⊗[Bm(R, m)] N) ⊗[Bm(R, m)] P) :
    TensorProduct.assoc Bm(R, m) M N P (((CM.tensor CN).tensor CP).N i x) =
      (CM.tensor (CN.tensor CP)).N i (TensorProduct.assoc Bm(R, m) M N P x) :=
  sw327_37_assoc _ (sw327_37_tmul_zero CM CN i) (sw327_37_tmul_zero CN CP i)
    (sw327_37_tmul_zero (CM.tensor CN) CP i) (sw327_37_tmul_zero CM (CN.tensor CP) i) x

end Structure

/-! ### The two passages are inverse, and compatible with units and tensor products -/

section Equivalence

variable {F : ZFrame d R} {m : ℕ} {M N : Type} [AddCommGroup M] [Module Bm(R, m) M]
  [AddCommGroup N] [Module Bm(R, m) N]

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The logarithm preserves horizontal maps. -/
theorem PrecQConnection.log_horizontal (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (f : M →ₗ[Bm(R, m)] N) (hf : ∀ i v, f (CM.D i v) = CN.D i (f v)) (i : Fin d) (v : M) :
    f (CM.log.N i v) = CN.log.N i (f v) :=
  (logOp_horizontal_iff F m CM CN f i).mp (hf i) v

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Exponential after logarithm is the identity. -/
theorem PrecQConnection.exp_log (C : PrecQConnection F m M) : C.log.exp = C :=
  PrecQConnection.ext (funext fun i => expOp_logOp F m C i)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Logarithm after exponential is the identity. -/
theorem PrecConnection.log_exp (L : PrecConnection F m M) : L.exp.log = L :=
  PrecConnection.ext (funext fun i => logOp_expOp F m L i)

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The exponential preserves horizontal maps. -/
theorem PrecConnection.exp_horizontal (LM : PrecConnection F m M) (LN : PrecConnection F m N)
    (f : M →ₗ[Bm(R, m)] N) (hf : ∀ i v, f (LM.N i v) = LN.N i (f v)) (i : Fin d) (v : M) :
    f (LM.exp.D i v) = LN.exp.D i (f v) :=
  sw327_37_of_log LM.exp LN.exp f i (fun w => by
    rw [PrecConnection.log_exp, PrecConnection.log_exp]
    exact hf i w) v

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The logarithm carries the unit `q`-connection
`∂_{q,i}` to the unit connection `∂ᵢ`. -/
theorem PrecQConnection.log_unit (F : ZFrame d R) (m : ℕ) :
    (PrecQConnection.unit F m).log = PrecConnection.unit F m :=
  sw327_37_log_unit F m

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The logarithm carries the tensor
`q`-connection (I.3.4.1.5) to the ordinary tensor product of the logarithms. -/
theorem PrecQConnection.log_tensor (CM : PrecQConnection F m M) (CN : PrecQConnection F m N) :
    (CM.tensor CN).log = CM.log.tensor CN.log :=
  sw327_37_log_tensor CM CN

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The exponential carries the unit connection to the
unit `q`-connection. -/
theorem PrecConnection.exp_unit (F : ZFrame d R) (m : ℕ) :
    (PrecConnection.unit F m).exp = PrecQConnection.unit F m := by
  rw [← PrecQConnection.log_unit, PrecQConnection.exp_log]

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The exponential carries the ordinary tensor
product to the tensor `q`-connection (I.3.4.1.5) of the exponentials. -/
theorem PrecConnection.exp_tensor (LM : PrecConnection F m M) (LN : PrecConnection F m N) :
    (LM.tensor LN).exp = LM.exp.tensor LN.exp := by
  rw [← PrecQConnection.exp_log (LM.exp.tensor LN.exp), PrecQConnection.log_tensor,
    PrecConnection.log_exp, PrecConnection.log_exp]

end Equivalence

/-! ### The two symmetric monoidal categories -/

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The `q`-connections in the parameters `x` on modules
over `B_m = A_m[1/(m+1)!]`, with the tensor product (I.3.4.1.5). The symmetric monoidal category
of modules with a `q`-connection is `(precQTheory F m).Obj`. -/
@[expose] def precQTheory (F : ZFrame d R) (m : ℕ) : OperatorTheory Bm(R, m) (Fin d) where
  Conn M := PrecQConnection F m M
  op C := C.D
  unit := PrecQConnection.unit F m
  tensor CM CN := PrecQConnection.tensor CM CN
  map_horizontal := PrecQConnection.map_horizontal
  comm_horizontal := PrecQConnection.comm_horizontal
  assoc_horizontal := PrecQConnection.assoc_horizontal
  lid_horizontal := PrecQConnection.lid_horizontal
  rid_horizontal := PrecQConnection.rid_horizontal

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The ordinary integrable connections in the parameters
`x` on modules over `B_m = A_m[1/(m+1)!]`, with the ordinary tensor product of connections. The
symmetric monoidal category of modules with an integrable connection is
`(precTheory F m).Obj`. -/
@[expose] def precTheory (F : ZFrame d R) (m : ℕ) : OperatorTheory Bm(R, m) (Fin d) where
  Conn M := PrecConnection F m M
  op L := L.N
  unit := PrecConnection.unit F m
  tensor LM LN := PrecConnection.tensor LM LN
  map_horizontal := PrecConnection.map_horizontal
  comm_horizontal := PrecConnection.comm_horizontal
  assoc_horizontal := PrecConnection.assoc_horizontal
  lid_horizontal := PrecConnection.lid_horizontal
  rid_horizontal := PrecConnection.rid_horizontal

/-! ### The equivalence -/

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.3), p. 91. The logarithm
`∇ᵢ = (h/λ) ∑_{j=1}^{m} (-1)^{j-1} h^{j-1}/j · Dᵢ(xᵢDᵢ)^{j-1}`, as a passage from `q`-connections
to integrable connections. -/
@[expose] def precLogPassage (F : ZFrame d R) (m : ℕ) :
    (precQTheory F m).Passage (precTheory F m) where
  conn C := PrecQConnection.log C
  horizontal := PrecQConnection.log_horizontal
  conn_unit := PrecQConnection.log_unit F m
  conn_tensor := PrecQConnection.log_tensor

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.4), p. 91. The exponential
`Dᵢ = (λ/h) ∑_{j=1}^{m} λ^{j-1}/j! · ∇ᵢ(xᵢ∇ᵢ)^{j-1}`, as a passage from integrable connections to
`q`-connections. -/
@[expose] def precExpPassage (F : ZFrame d R) (m : ℕ) :
    (precTheory F m).Passage (precQTheory F m) where
  conn L := PrecConnection.exp L
  horizontal := PrecConnection.exp_horizontal
  conn_unit := PrecConnection.exp_unit F m
  conn_tensor := PrecConnection.exp_tensor

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The logarithm and the exponential are inverse to each
other (`expOp_logOp`, `logOp_expOp`). -/
theorem precLogPassage_inverse (F : ZFrame d R) (m : ℕ) :
    (precLogPassage F m).Inverse (precExpPassage F m) :=
  ⟨PrecQConnection.exp_log, PrecConnection.log_exp⟩

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The passage between `q`-connections and ordinary
integrable connections over `B_m = A_m[1/(m+1)!]`, as an equivalence of categories: the functor is
the logarithm (I.3.4.1.3), the inverse is the exponential (I.3.4.1.4), and both leave the
modules and the linear maps unchanged. -/
@[expose] def precLogEquivalence (F : ZFrame d R) (m : ℕ) :
    (precQTheory F m).Obj ≌ (precTheory F m).Obj :=
  (precLogPassage F m).equivalence (precExpPassage F m) (precLogPassage_inverse F m)

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The logarithm is a symmetric monoidal functor,
with the identities of `B_m` and `M ⊗ N` as comparison maps. -/
instance instBraidedPrecLogEquivalenceFunctor (F : ZFrame d R) (m : ℕ) :
    (precLogEquivalence F m).functor.Braided :=
  (precLogPassage F m).instBraidedFunctor

/-- Paper: Complete Lemma I.3.4.1.1, pp. 91–92. The exponential is a symmetric monoidal functor,
with the identities of `B_m` and `M ⊗ N` as comparison maps. -/
instance instBraidedPrecLogEquivalenceInverse (F : ZFrame d R) (m : ℕ) :
    (precLogEquivalence F m).inverse.Braided :=
  (precExpPassage F m).instBraidedFunctor

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.3), p. 91. The functor of `precLogEquivalence` on
objects: the same module, with `∇ᵢ = logOp (Dᵢ)`. -/
theorem precLogEquivalence_functor_obj (F : ZFrame d R) (m : ℕ) (X : (precQTheory F m).Obj) :
    ((precLogEquivalence F m).functor.obj X).M = X.M ∧
      ∀ i, (precTheory F m).op ((precLogEquivalence F m).functor.obj X).conn i =
        logOp F m i ((precQTheory F m).op X.conn i) :=
  ⟨rfl, fun _ => rfl⟩

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.4), p. 91. The inverse of `precLogEquivalence` on
objects: the same module, with `Dᵢ = expOp (∇ᵢ)`. -/
theorem precLogEquivalence_inverse_obj (F : ZFrame d R) (m : ℕ) (X : (precTheory F m).Obj) :
    ((precLogEquivalence F m).inverse.obj X).M = X.M ∧
      ∀ i, (precQTheory F m).op ((precLogEquivalence F m).inverse.obj X).conn i =
        expOp F m i ((precTheory F m).op X.conn i) :=
  ⟨rfl, fun _ => rfl⟩

open Functor.LaxMonoidal

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Clause "symmetric": the monoidal equivalence between
modules with a `q`-connection and modules with an ordinary integrable connection over
`B_m = A_m[1/(m+1)!]`, given by (I.3.4.1.3) and (I.3.4.1.4), is compatible with the symmetries
`M ⊗ N ≅ N ⊗ M`, in both directions:
1. the logarithm and the exponential, with their monoidal structures, form a monoidal
   equivalence;
2. the logarithm carries the symmetry of the tensor `q`-connection (I.3.4.1.5) to the symmetry
   of the ordinary tensor product connection;
3. the exponential carries the latter to the former;
4. all the comparison maps are identities: under `log M ⊗ log N ≅ log (M ⊗ N)`, which fixes
   `v ⊗ w`, the logarithm of the symmetry is `v ⊗ w ↦ w ⊗ v`. -/
theorem precLogEquivalence_symmetric (F : ZFrame d R) (m : ℕ) :
    (precLogEquivalence F m).IsMonoidal ∧
    (∀ X Y : (precQTheory F m).Obj,
      μ (precLogEquivalence F m).functor X Y ≫
          (precLogEquivalence F m).functor.map (β_ X Y).hom =
        (β_ ((precLogEquivalence F m).functor.obj X)
            ((precLogEquivalence F m).functor.obj Y)).hom ≫
          μ (precLogEquivalence F m).functor Y X) ∧
    (∀ X Y : (precTheory F m).Obj,
      μ (precLogEquivalence F m).inverse X Y ≫
          (precLogEquivalence F m).inverse.map (β_ X Y).hom =
        (β_ ((precLogEquivalence F m).inverse.obj X)
            ((precLogEquivalence F m).inverse.obj Y)).hom ≫
          μ (precLogEquivalence F m).inverse Y X) ∧
    ∀ (X Y : (precQTheory F m).Obj) (v : X.M) (w : Y.M),
      (μ (precLogEquivalence F m).functor X Y).f (v ⊗ₜ[Bm(R, m)] w) = v ⊗ₜ[Bm(R, m)] w ∧
        ((precLogEquivalence F m).functor.map (β_ X Y).hom).f (v ⊗ₜ[Bm(R, m)] w) =
          w ⊗ₜ[Bm(R, m)] v :=
  ⟨(precLogPassage F m).equivalence_isMonoidal (precExpPassage F m) (precLogPassage_inverse F m),
    fun X Y => Functor.LaxBraided.braided X Y, fun X Y => Functor.LaxBraided.braided X Y,
    fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-! ### Finite projective modules -/

/-- Paper: Complete Lemma I.3.4.1.1 and §I.3.4.1, p. 91. The equivalence `precLogEquivalence`
restricted to finite projective `B_m`-modules, the modules on which §I.3.4.1 defines
`q`-connections. -/
@[expose] def precLogFiniteProjective (F : ZFrame d R) (m : ℕ) :
    (OperatorTheory.Obj.finiteProjective (precQTheory F m)).FullSubcategory ≌
      (OperatorTheory.Obj.finiteProjective (precTheory F m)).FullSubcategory :=
  (precLogPassage F m).finiteProjectiveEquivalence (precExpPassage F m)
    (precLogPassage_inverse F m)

instance instBraidedPrecLogFiniteProjectiveFunctor (F : ZFrame d R) (m : ℕ) :
    (precLogFiniteProjective F m).functor.Braided :=
  (precLogPassage F m).instBraidedFiniteProjectiveFunctor (precExpPassage F m)
    (precLogPassage_inverse F m)

instance instBraidedPrecLogFiniteProjectiveInverse (F : ZFrame d R) (m : ℕ) :
    (precLogFiniteProjective F m).inverse.Braided :=
  (precLogPassage F m).instBraidedFiniteProjectiveInverse (precExpPassage F m)
    (precLogPassage_inverse F m)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Clause "symmetric" for the finite projective modules
of §I.3.4.1. The restriction of `precLogEquivalence` to finite projective `B_m`-modules is a
monoidal equivalence, given on objects by the same logarithm, and it is compatible with the
symmetries `M ⊗ N ≅ N ⊗ M` in both directions. -/
theorem precLogFiniteProjective_symmetric (F : ZFrame d R) (m : ℕ) :
    (precLogFiniteProjective F m).IsMonoidal ∧
    (∀ X, ((precLogFiniteProjective F m).functor.obj X).obj =
      (precLogEquivalence F m).functor.obj X.obj) ∧
    (∀ X Y, μ (precLogFiniteProjective F m).functor X Y ≫
        (precLogFiniteProjective F m).functor.map (β_ X Y).hom =
      (β_ ((precLogFiniteProjective F m).functor.obj X)
          ((precLogFiniteProjective F m).functor.obj Y)).hom ≫
        μ (precLogFiniteProjective F m).functor Y X) ∧
    ∀ X Y, μ (precLogFiniteProjective F m).inverse X Y ≫
        (precLogFiniteProjective F m).inverse.map (β_ X Y).hom =
      (β_ ((precLogFiniteProjective F m).inverse.obj X)
          ((precLogFiniteProjective F m).inverse.obj Y)).hom ≫
        μ (precLogFiniteProjective F m).inverse Y X :=
  ⟨(precLogPassage F m).finiteProjectiveEquivalence_isMonoidal (precExpPassage F m)
      (precLogPassage_inverse F m),
    fun _ => rfl, fun X Y => Functor.LaxBraided.braided X Y,
    fun X Y => Functor.LaxBraided.braided X Y⟩

/-! ### Non-degenerate instance -/

section Sw327Witness

/-- The flip is not the identity on the square of `M ⊕ M`, if `M` has a vector on which a linear
form takes the value one. -/
private theorem sw327_37_flip_ne {B M : Type} [CommRing B] [Nontrivial B] [AddCommGroup M]
    [Module B M] (l : M →ₗ[B] B) (a : M) (ha : l a = 1) :
    ((0, a) : M × M) ⊗ₜ[B] ((a, 0) : M × M) ≠ ((a, 0) : M × M) ⊗ₜ[B] ((0, a) : M × M) := by
  intro h0
  have h1 := congrArg (fun x => TensorProduct.lid B B (TensorProduct.map
    (l ∘ₗ LinearMap.fst B M M) (l ∘ₗ LinearMap.snd B M M) x)) h0
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, TensorProduct.lid_tmul, smul_eq_mul, ha, map_zero, mul_one,
    mul_zero] at h1
  exact zero_ne_one h1

private theorem sw327_37_double_fp (B : Type) [CommRing B] :
    Module.Finite B (B × B) ∧ Module.Projective B (B × B) :=
  ⟨inferInstance, inferInstance⟩

variable {F : ZFrame d R} {m : ℕ}

/-- The direct sum of a module with a `q`-connection with itself. -/
private def sw327_37_double (X : (precQTheory F m).Obj) : (precQTheory F m).Obj where
  M := ModuleCat.of Bm(R, m) (X.M × X.M)
  conn :=
    { D := fun i => (PrecQConnection.D X.conn i).prodMap (PrecQConnection.D X.conn i)
      comm := fun i j v => Prod.ext (PrecQConnection.comm X.conn i j v.1)
        (PrecQConnection.comm X.conn i j v.2)
      leibniz := fun i f v => Prod.ext (PrecQConnection.leibniz X.conn i f v.1)
        (PrecQConnection.leibniz X.conn i f v.2) }

/-- The first projection from the direct sum is horizontal. -/
private def sw327_37_fst (X : (precQTheory F m).Obj) : sw327_37_double X ⟶ X :=
  ⟨LinearMap.fst Bm(R, m) X.M X.M, fun _ _ => rfl⟩

private theorem sw327_37_double_braiding [Nontrivial Bm(R, m)] (X : (precQTheory F m).Obj)
    (l : X.M →ₗ[Bm(R, m)] Bm(R, m)) (a : X.M) (ha : l a = 1) :
    (β_ (sw327_37_double X) (sw327_37_double X)).hom ≠
      𝟙 (sw327_37_double X ⊗ sw327_37_double X) := fun h0 =>
  sw327_37_flip_ne l a ha
    ((OperatorTheory.Obj.braiding_tmul (sw327_37_double X) (sw327_37_double X) (a, 0)
      (0, a)).symm.trans (congrArg (fun u : sw327_37_double X ⊗ sw327_37_double X ⟶
        sw327_37_double X ⊗ sw327_37_double X => u.f ((a, 0) ⊗ₜ[Bm(R, m)] (0, a))) h0))

/-- If the logarithm of the direct sum has the same operator, so has the logarithm of `X`. -/
private theorem sw327_37_double_log (X : (precQTheory F m).Obj) (i : Fin d)
    (h0 : (precTheory F m).op ((precLogEquivalence F m).functor.obj (sw327_37_double X)).conn i =
      (precQTheory F m).op (sw327_37_double X).conn i) (a : X.M) :
    (precTheory F m).op ((precLogEquivalence F m).functor.obj X).conn i a =
      (precQTheory F m).op X.conn i a :=
  (((precLogEquivalence F m).functor.map (sw327_37_fst X)).horizontal i (a, 0)).symm.trans
    (congrArg Prod.fst (DFunLike.congr_fun h0 (a, 0)))

end Sw327Witness

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Non-degenerate instance of
`precLogEquivalence_symmetric` and `precLogFiniteProjective_symmetric`: for any nonzero `R` with
one étale coordinate, at precision `h²`, there is a finite projective module `X` with a
`q`-connection such that

* the logarithm changes the operator, `∇ ≠ D`;
* the symmetry of `X ⊗ X` is not the identity, and neither is its logarithm.

It is the direct sum of two copies of the unit object. -/
theorem precLogEquivalence_symmetric_witness [Nontrivial R] (F : ZFrame 1 R) :
    ∃ X : (precQTheory F 2).Obj, OperatorTheory.Obj.finiteProjective (precQTheory F 2) X ∧
      (precTheory F 2).op ((precLogEquivalence F 2).functor.obj X).conn 0 ≠
        (precQTheory F 2).op X.conn 0 ∧
      (β_ X X).hom ≠ 𝟙 (X ⊗ X) ∧
        (precLogEquivalence F 2).functor.map (β_ X X).hom ≠
          𝟙 ((precLogEquivalence F 2).functor.obj (X ⊗ X)) := by
  obtain ⟨C, L, hC, hL, hLC, -, -, -, hne⟩ := prec_operator_witness F
  have hB : Nontrivial Bm(R, 2) := ⟨⟨_, _, hne⟩⟩
  let U : (precQTheory F 2).Obj := ⟨ModuleCat.of Bm(R, 2) Bm(R, 2), PrecQConnection.unit F 2⟩
  have hβ := sw327_37_double_braiding U (LinearMap.id : Bm(R, 2) →ₗ[Bm(R, 2)] Bm(R, 2))
    (1 : Bm(R, 2)) rfl
  refine ⟨sw327_37_double U, sw327_37_double_fp Bm(R, 2), fun h0 => hne ?_, hβ,
    fun h0 => hβ (OperatorTheory.Obj.hom_ext (congrArg (fun u => u.f) h0))⟩
  have h1 := sw327_37_double_log U 0 h0 (precMap R 2 (F.lift.t 0) ^ 2)
  rw [hLC, hC]
  exact h1.symm

end Masullo.ADII.Scholze
