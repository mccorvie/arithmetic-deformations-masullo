module

public import Masullo.PartIV.Chapter1.LocalCompletionPoints
public import Masullo.PartIV.Chapter1.LargeGenericCovers
public import Masullo.PartIV.Chapter1.ScalarGlobalCFTLocal
import Masullo.PartIV.Chapter1.LocalGlobalDescent_Imports

/-! Complete §IV.1.7 (2026-12-13), completion and continuous descent, p. 394. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

-- Finite regular coefficient actions, extending the product argument of Gluing.lean
-- to the full subcategory whose action extends continuously to the local group.
section

open Opposite ProfiniteGrp.ProfiniteCompletion ScalarGlobalCFT

section
universe u
variable {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]

-- A point of a finite product of algebras factors through one summand.
private theorem local_pi_factor {A I : Type*} [CommRing A] [Algebra R A] [Fintype I]
    (φ : (I → A) →ₐ[R] Ω) :
    ∃ i, φ = (φ.comp (AlgHom.pi fun _ : I ↦ AlgHom.id R A)).comp (Pi.evalAlgHom R _ i) := by
  classical
  let e (i : I) : I → A := Function.update 0 i 1
  have e_mul (i j : I) (hij : i ≠ j) : e i * e j = 0 := by
    funext k
    by_cases h : k = i
    · subst k
      simp only [e, Pi.mul_apply, Function.update_self, Function.update_of_ne hij,
        Pi.zero_apply, mul_zero]
    · simp only [e, Pi.mul_apply, Function.update_of_ne h, Pi.zero_apply, zero_mul]
  have e_sum (x : I → A) : ∑ i, e i * Function.const I (x i) = x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [e, Pi.mul_apply, Function.update_self, Function.const_apply, one_mul]
    · intro j _ h
      simp only [e, Pi.mul_apply, Function.update_of_ne h.symm, Pi.zero_apply, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ k)).elim
  have hex : ∃ i, φ (e i) ≠ 0 := by
    by_contra! h
    have ha := congrArg φ (e_sum 1)
    simp only [map_sum, map_mul, h, zero_mul, Finset.sum_const_zero, map_one] at ha
    exact zero_ne_one ha
  obtain ⟨i, hi⟩ := hex
  have hz (j : I) (hji : j ≠ i) : φ (e j) = 0 := by
    have h := congrArg φ (e_mul j i hji)
    rw [map_mul, map_zero, mul_eq_zero] at h
    exact h.resolve_right hi
  have ho : φ (e i) = 1 := by
    have h := congrArg φ (e_sum 1)
    rw [map_sum, Finset.sum_eq_single i, map_one] at h
    · simpa only [map_mul, Pi.one_apply, Function.const_one, map_one, mul_one] using h
    · intro j _ hji
      rw [map_mul, hz j hji, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  refine ⟨i, AlgHom.ext fun x ↦ ?_⟩
  have h := congrArg φ (e_sum x)
  rw [map_sum, Finset.sum_eq_single i] at h
  · exact h.symm.trans (by rw [map_mul, ho, one_mul]; rfl)
  · intro j _ hji
    rw [map_mul, hz j hji, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

end

section
universe u

variable (R : Type u) [CommRing R] {Ω : Type u} [Field Ω] [Algebra R Ω]
variable {D : Type u} [Group D]
variable {K J : Type u} [Group K] [Fintype K] [Group J] [Fintype J]

-- By contravariance, reindexing by left translation acts on the sheets by left translation.
private def local_regular (q : D →* K) (A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ) :
    Action (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D where
  V := op (CommAlgCat.FiniteEtale.of R (K → A.unop.obj))
  ρ :=
    { toFun a := End.of (CommAlgCat.FiniteEtale.ofHom
        (AlgHom.pi fun k ↦ Pi.evalAlgHom R _ (q a * k))).op
      map_one' := by
        apply End.ext
        apply Quiver.Hom.unop_inj
        ext x k
        change x (q 1 * k) = x k
        rw [map_one, one_mul]
      map_mul' a b := by
        apply End.ext
        apply Quiver.Hom.unop_inj
        ext x k
        change x (q (a * b) * k) = x (q a * (q b * k))
        rw [map_mul, mul_assoc] }

private def local_regular_map {q : D →* K} {r : D →* J} {A B : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ}
    (f : K → J) (hf : ∀ a k, f (q a * k) = r a * f k)
    (g : B.unop.obj →ₐ[R] A.unop.obj) :
    local_regular R q A ⟶ local_regular R r B where
  hom := (CommAlgCat.FiniteEtale.ofHom
    (AlgHom.pi fun k ↦ g.comp (Pi.evalAlgHom R _ (f k)))).op
  comm a := by
    apply Quiver.Hom.unop_inj
    ext x
    funext k
    change g (x (f (q a * k))) = g (x (r a * f k))
    rw [hf]

private def local_regular_point {q : D →* K} {A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ}
    (k : K) (x : (CommAlgCat.FiniteEtale.fiber.{u} R Ω).obj A) :
    (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω).obj (local_regular R q A) :=
  x.comp (Pi.evalAlgHom R _ k)

private theorem local_regular_point_ext {q : D →* K} {A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ}
    (x y : (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω).obj (local_regular R q A))
    (hi : x.comp (AlgHom.pi fun _ : K ↦ AlgHom.id R A.unop.obj) =
      y.comp (AlgHom.pi fun _ : K ↦ AlgHom.id R A.unop.obj))
    (hj : x.comp (AlgHom.pi fun i : K ↦ (Algebra.ofId R A.unop.obj).comp (Pi.evalAlgHom R _ i)) =
      y.comp (AlgHom.pi fun i : K ↦ (Algebra.ofId R A.unop.obj).comp (Pi.evalAlgHom R _ i))) : x = y := by
  let x' : (K → A.unop.obj) →ₐ[R] Ω := x
  let y' : (K → A.unop.obj) →ₐ[R] Ω := y
  change x' = y'
  obtain ⟨i, hxi⟩ := local_pi_factor x'
  obtain ⟨j, hyj⟩ := local_pi_factor y'
  have hij : i = j := by
    classical
    by_contra h
    change x'.comp _ = y'.comp _ at hj
    have he := AlgHom.congr_fun hj (Function.update 0 i 1)
    conv_lhs at he => rw [hxi]
    conv_rhs at he => rw [hyj]
    apply one_ne_zero (α := Ω)
    simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, AlgHom.pi_apply,
      Function.update_self, Function.update_of_ne (Ne.symm h), Pi.zero_apply, map_one, map_zero] using he
  change x'.comp _ = y'.comp _ at hi
  exact hxi.trans (by rw [hi, hij]; exact hyj.symm)

local notation "B₀" => (op (CommAlgCat.FiniteEtale.of R R))

private def local_split_points (r : D →* K) :
    K ≃ (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω).obj (local_regular R r B₀) := by
  refine Equiv.ofBijective (fun k ↦ local_regular_point R k (Algebra.ofId R Ω)) ⟨?_, ?_⟩
  · classical
    intro i j h
    by_contra hij
    have he := AlgHom.congr_fun h (Function.update 0 i 1)
    change algebraMap R Ω (Function.update (0 : K → R) i 1 i) =
      algebraMap R Ω (Function.update (0 : K → R) i 1 j) at he
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hij), Pi.zero_apply,
      map_one, map_zero] at he
    exact one_ne_zero he
  · intro x
    let x' : (K → R) →ₐ[R] Ω := x
    obtain ⟨k, hk⟩ := local_pi_factor x'
    have h : x'.comp (AlgHom.pi fun _ : K ↦ AlgHom.id R R) = Algebra.ofId R Ω :=
      AlgHom.ext fun s ↦ (x'.commutes s)
    rw [h] at hk
    exact ⟨k, hk.symm⟩

private def local_trivial (D : Type u) [Group D] :
    (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ ⥤ Action (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D where
  obj := Action.trivial D
  map f := ⟨f, fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm⟩


variable {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  (i : D →* L)

local notation "Index" => {N : OpenNormalSubgroup L // N.toSubgroup.FiniteIndex}
local notation "Q" N => L ⧸ OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup (Subtype.val N))
local notation "qN" N => MonoidHom.comp (QuotientGroup.mk' (OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup (Subtype.val N)))) i
local notation "S" => CommAlgCat.FiniteEtale.fiber R Ω
local notation "T" => Action.forget (CommAlgCat.FiniteEtale R)ᵒᵖ D ⋙ S
local notation "Dhat" => completion (GrpCat.of D)
local notation "η" => etaFn (GrpCat.of D)

private local instance localQuotientFintype (N : Index) : Fintype (Q N) :=
  letI : N.val.toSubgroup.FiniteIndex := N.property
  Fintype.ofFinite _

-- A coefficient action belongs to the local category if its finite action extends.
private def extendsAction (R : Type u) [CommRing R] (i : D →* L) :
    ObjectProperty (Action (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D) :=
  fun P ↦ ∃ t : L →* Aut P.V, @Continuous L _ _ ⊥ t ∧ ∀ a, t (i a) = P.ρAut a

local notation "C" => ObjectProperty.FullSubcategory (extendsAction R i)
local notation "U" => ObjectProperty.ι (extendsAction R i) ⋙ T

private theorem regular_extends (N : Index) (A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ) :
    extendsAction R i (local_regular R (qN N) A) := by
  let t := (local_regular R (MonoidHom.id (Q N)) A).ρAut
  let _ : DiscreteTopology (Q N) := QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'
  refine ⟨t.comp (QuotientGroup.mk' N.val.toSubgroup), ?_, ?_⟩
  · let _ : TopologicalSpace (Aut (local_regular R (MonoidHom.id (Q N)) A).V) := ⊥
    exact (continuous_of_discreteTopology (f := t)).comp
      (show Continuous (QuotientGroup.mk' N.val.toSubgroup) from QuotientGroup.continuous_mk)
  · intro a
    apply Aut.ext
    apply Iso.ext
    rfl

private def localRegular (N : Index) (A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ) : C :=
  ⟨local_regular R (qN N) A, regular_extends R i N A⟩

private def trivialLift : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ ⥤ C :=
  (extendsAction R i).lift (local_trivial R D) fun A ↦
    ⟨1, by
      let _ : TopologicalSpace (Aut ((local_trivial R D).obj A).V) := ⊥
      exact continuous_const, fun _ ↦ rfl⟩

private def restrictBase (β : Aut U) : Aut S :=
  ((Functor.whiskeringLeft _ _ _).obj (trivialLift R i)).mapAut U β

private def splitPoints (N : Index) : (Q N) ≃ (U).obj (localRegular R i N B₀) :=
  local_split_points R (qN N)

private def scalarValue (β : Aut U) (N : Index) : Q N :=
  (splitPoints R i N).symm
    (β.asIso.hom.app (localRegular R i N B₀) (splitPoints R i N 1))

private theorem scalarValue_spec (β : Aut U) (N : Index) :
    splitPoints R i N (scalarValue R i β N) =
    β.asIso.hom.app (localRegular R i N B₀) (splitPoints R i N 1) :=
  (splitPoints R i N).apply_symm_apply _

-- Naturality on maps of regular covers gives compatible local quotient residues.
private def restrictScalars (β : Aut U) : Hat L := by
  refine ⟨scalarValue R i β, (mem_hat_iff L _).mpr ?_⟩
  intro N M h
  let t := QuotientGroup.map N.val.toSubgroup M.val.toSubgroup (MonoidHom.id L) h
  let w : localRegular R i N B₀ ⟶ localRegular R i M B₀ :=
    (extendsAction R i).homMk
      (local_regular_map R t (fun a k ↦ map_mul t ((qN N) a) k) (AlgHom.id R R))
  have hw (k : Q N) : (U).map w (splitPoints R i N k) = splitPoints R i M (t k) := rfl
  change t (scalarValue R i β N) = scalarValue R i β M
  apply (splitPoints (Ω := Ω) R i M).injective
  rw [← hw, scalarValue_spec, ← FintypeCat.comp_apply, ← β.asIso.hom.naturality w,
    FintypeCat.comp_apply, hw, map_one, ← scalarValue_spec]

-- The trivial coefficient covers and split regular covers determine every component.
private theorem restrict_jointly_injective [Functor.Faithful (CommAlgCat.FiniteEtale.fiber.{u} R Ω)]
    (β β' : Aut U) (h₁ : restrictBase R i β = restrictBase R i β')
    (h₂ : restrictScalars R i β = restrictScalars R i β') : β = β' := by
  classical
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext P
  refine FintypeCat.hom_ext _ _ fun x ↦ ?_
  let xAlg : P.obj.V.unop.obj →ₐ[R] Ω := x
  obtain ⟨r, hr, ha⟩ := P.property
  have : Finite (Aut P.obj.V) := Finite.of_injective ((CommAlgCat.FiniteEtale.fiber.{u} R Ω).mapAut P.obj.V) fun a b h ↦
    Aut.ext (Iso.ext ((CommAlgCat.FiniteEtale.fiber.{u} R Ω).map_injective (congrArg (fun f ↦ f.asIso.hom) h)))
  let _ : TopologicalSpace (Aut P.obj.V) := ⊥
  let _ : DiscreteTopology (Aut P.obj.V) := ⟨rfl⟩
  let N : Index := ⟨⟨⟨r.ker, (MonoidHom.continuous_iff_isOpen_ker r).mp hr⟩, inferInstance⟩,
    Subgroup.finiteIndex_ker r⟩
  let _ : Fintype (Q N) := localQuotientFintype N
  let B : C := localRegular R i N P.obj.V
  let p : B ⟶ (trivialLift R i).obj P.obj.V :=
    (extendsAction R i).homMk
      ⟨(ObjectProperty.homMk (CommAlgCat.ofHom
        (AlgHom.pi fun _ : Q N ↦ AlgHom.id R P.obj.V.unop.obj)) :
        P.obj.V.unop ⟶ B.obj.V.unop).op,
        fun _ ↦ Quiver.Hom.unop_inj (by ext; rfl)⟩
  let f : B ⟶ localRegular R i N B₀ :=
    (extendsAction R i).homMk
      (local_regular_map R (A := P.obj.V) (B := B₀) id (fun _ _ ↦ rfl) (Algebra.ofId R P.obj.V.unop.obj))
  let w : B ⟶ P :=
    (extendsAction R i).homMk
      ⟨(ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.pi fun k : Q N ↦
        ((QuotientGroup.kerLift r k).asIso.hom.unop).hom.hom)) :
        P.obj.V.unop ⟶ B.obj.V.unop).op, fun a ↦ by
        apply Quiver.Hom.unop_inj
        ext s
        funext k
        change ((QuotientGroup.kerLift r ((qN N) a * k)).asIso.hom.unop).hom.hom s =
          ((QuotientGroup.kerLift r k).asIso.hom.unop).hom.hom ((P.obj.ρ a).asHom.unop.hom.hom s)
        rw [map_mul, show QuotientGroup.kerLift r ((qN N) a) = P.obj.ρAut a from ha a,
          Aut.mul_asIso]
        rfl⟩
  let y : (U).obj B := local_regular_point (q := qN N) R 1 x
  have hf : (U).map f y = splitPoints R i N 1 :=
    AlgHom.ext fun s ↦ (show xAlg (algebraMap R P.obj.V.unop.obj (s 1)) = _ from AlgHom.commutes _ _)
  have hw : (U).map w y = x := by
    apply AlgHom.ext
    intro s
    change xAlg (((QuotientGroup.kerLift r (1 : Q N)).asIso.hom.unop).hom.hom s) = _
    rw [map_one]
    rfl
  have hs : β.asIso.hom.app (localRegular R i N B₀) (splitPoints R i N 1) =
      β'.asIso.hom.app (localRegular R i N B₀) (splitPoints R i N 1) := by
    rw [← scalarValue_spec, ← scalarValue_spec]
    exact congrArg (splitPoints R i N) (congrArg (fun z : Hat L ↦ z.val N) h₂)
  have hy : β.asIso.hom.app B y = β'.asIso.hom.app B y := by
    apply local_regular_point_ext R (q := qN N)
    · exact (ConcreteCategory.congr_hom (β.asIso.hom.naturality p) y).symm.trans
        ((congrArg (fun γ : Aut S ↦ γ.asIso.hom.app P.obj.V ((U).map p y)) h₁).trans
          (ConcreteCategory.congr_hom (β'.asIso.hom.naturality p) y))
    · exact (ConcreteCategory.congr_hom (β.asIso.hom.naturality f) y).symm.trans
          ((congrArg (β.asIso.hom.app _) hf).trans (hs.trans
            (((congrArg (β'.asIso.hom.app _) hf).symm).trans
            (ConcreteCategory.congr_hom (β'.asIso.hom.naturality f) y))))
  rw [← hw]
  exact (ConcreteCategory.congr_hom (β.asIso.hom.naturality w) y).trans
    ((congrArg ((U).map w) hy).trans
      (ConcreteCategory.congr_hom (β'.asIso.hom.naturality w) y).symm)

private theorem local_base_split (r : D →* K) (k : K) (γ : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω)) :
    γ.asIso.hom.app (local_regular R r B₀).V (local_split_points R r k) =
      local_split_points R r k := by
  let f : B₀ ⟶ (local_regular R r B₀).V :=
    (CommAlgCat.FiniteEtale.ofHom (Pi.evalAlgHom R _ k)).op
  have h := ConcreteCategory.congr_hom (γ.asIso.hom.naturality f) (Algebra.ofId R Ω)
  have h₀ : γ.asIso.hom.app B₀ (Algebra.ofId R Ω) = Algebra.ofId R Ω :=
    AlgHom.ext fun _ ↦ AlgHom.commutes _ _
  change γ.asIso.hom.app (local_regular R r B₀).V (local_split_points R r k) =
    (CommAlgCat.FiniteEtale.fiber R Ω).map f (γ.asIso.hom.app B₀ (Algebra.ofId R Ω)) at h
  rw [h₀] at h
  exact h


private def restrictAction : Aut T →* Aut U :=
  ((Functor.whiskeringLeft _ _ _).obj (extendsAction R i).ι).mapAut T

private theorem restrictBase_map
    (m : Aut S × Dhat ≃ₜ* Aut T)
    (hm : ∀ b a P, (m (b, η a)).asIso.hom.app P =
      b.asIso.hom.app P.V ≫ (S).map (P.ρ a).asHom)
    (b : Aut S) (d : Dhat) :
    restrictBase R i (restrictAction R i (m (b, d))) = b := by
  apply (denseRange (GrpCat.of D)).induction_on
    (p := fun z ↦ restrictBase R i (restrictAction R i (m (b, z))) = b) d
  · apply isClosed_eq _ continuous_const
    apply continuous_induced_rng.mpr
    exact continuous_pi fun A ↦ (continuous_apply (Action.trivial D A)).comp
      ((continuous_induced_dom : Continuous (PreGaloisCategory.autEmbedding T)).comp
        (m.continuous.comp (continuous_const.prodMk continuous_id)))
  · intro a
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext A
    change (m (b, η a)).asIso.hom.app (Action.trivial D A) = _
    rw [hm, show (S).map ((Action.trivial D A).ρ a).asHom = 𝟙 _ from (S).map_id A,
      Category.comp_id]
    rfl

private theorem restrictScalars_map
    (ell : Dhat →ₜ* Hat L) (hell : ∀ a, ell (η a) = eta L (i a))
    (m : Aut S × Dhat ≃ₜ* Aut T)
    (hm : ∀ b a P, (m (b, η a)).asIso.hom.app P =
      b.asIso.hom.app P.V ≫ (S).map (P.ρ a).asHom)
    (b : Aut S) (d : Dhat) :
    restrictScalars R i (restrictAction R i (m (b, d))) = ell d := by
  apply Subtype.ext
  funext N
  apply (splitPoints (Ω := Ω) R i N).injective
  change splitPoints R i N (scalarValue R i (restrictAction R i (m (b, d))) N) =
    splitPoints R i N ((ell d).val N)
  rw [scalarValue_spec]
  let B := local_regular R (qN N) B₀
  let x := local_split_points (Ω := Ω) R (qN N) 1
  let _ : DiscreteTopology (Q N) := QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'
  change (m (b, d)).asIso.hom.app B x = local_split_points R (qN N) ((ell d).val N)
  apply (denseRange (GrpCat.of D)).induction_on
    (p := fun z ↦ (m (b, z)).asIso.hom.app B x =
      local_split_points R (qN N) ((ell z).val N)) d
  · apply isClosed_eq
    · exact (continuous_id.smul continuous_const).comp
        (m.continuous.comp (continuous_const.prodMk continuous_id))
    · exact (continuous_of_discreteTopology (f := local_split_points R (qN N))).comp
        ((continuous_apply N).comp (continuous_subtypeVal.comp ell.continuous))
  · intro a
    rw [hm, FintypeCat.comp_apply, local_base_split, hell]
    change (local_split_points R (qN N)) ((qN N) a * 1) = _
    rw [mul_one]
    rfl

/-- Paper: Complete (IV.1.7.1.3), p. 394. Restriction on the coefficient-action
category is surjective and its kernel is the kernel of the completed scalar map. -/
private theorem restrictAction_product
    [Functor.Faithful (CommAlgCat.FiniteEtale.fiber.{u} R Ω)]
    (ell : Dhat →ₜ* Hat L) (hell : ∀ a, ell (η a) = eta L (i a))
    (hs : Function.Surjective ell)
    (m : Aut S × Dhat ≃ₜ* Aut T)
    (hm : ∀ b a P, (m (b, η a)).asIso.hom.app P =
      b.asIso.hom.app P.V ≫ (S).map (P.ρ a).asHom) :
    Function.Surjective (restrictAction (Ω := Ω) R i) ∧
      ∀ b d, restrictAction R i (m (b, d)) = 1 ↔ b = 1 ∧ ell d = 1 := by
  have hb := restrictBase_map R i m hm
  have hd := restrictScalars_map R i ell hell m hm
  have hunit : restrictAction R i (m (1, 1)) = 1 := by
    change restrictAction R i (m 1) = 1
    rw [map_one, map_one]
  constructor
  · intro β
    obtain ⟨d, hd'⟩ := hs (restrictScalars R i β)
    refine ⟨m (restrictBase R i β, d), restrict_jointly_injective R i _ _ (hb _ _) ?_⟩
    exact (hd _ _).trans hd'
  · intro b d
    constructor
    · intro h
      rw [← hunit] at h
      exact ⟨(hb b d).symm.trans ((congrArg (restrictBase R i) h).trans (hb 1 1)),
        (hd b d).symm.trans ((congrArg (restrictScalars R i) h).trans ((hd 1 1).trans (map_one ell)))⟩
    · rintro ⟨rfl, hd'⟩
      rw [← hunit]
      exact restrict_jointly_injective R i _ _ ((hb 1 d).trans (hb 1 1).symm)
        ((hd 1 d).trans (hd'.trans ((map_one ell).symm.trans (hd 1 1).symm)))

end

end

section

variable {A B C : Type*} [Group A] [Group B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [CompactSpace A] [T2Space B] [T2Space C]

private theorem compareQuotients (q : A →ₜ* B) (f : A →ₜ* C)
    (hq : Function.Surjective q) (hf : Function.Surjective f)
    (hk : q.toMonoidHom.ker = f.toMonoidHom.ker) :
    ∃! e : B ≃ₜ* C, ∀ a, e (q a) = f a := by
  let E := (QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf))
  have hE (a : A) : E (q a) = f a := by
    change E (QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq
      (QuotientGroup.mk a)) = _
    simp only [E, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hquot := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  have hc : Continuous E := hquot.continuous_iff.mpr
    ((show (E : B → C) ∘ q = f from funext hE).symm ▸ f.continuous)
  have : CompactSpace B := hq.compactSpace q.continuous
  let e := ContinuousMulEquiv.ofBijectiveOfCompact E.toMonoidHom hc E.bijective
  have he (a : A) : e (q a) = f a :=
    (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) (q a)).trans (hE a)
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  ext b
  obtain ⟨a, rfl⟩ := hq b
  exact (he' a).trans (he a).symm

end

section

variable {A B P : Type*} [Group A] [Group B] [Group P]
  [UniformSpace A] [UniformSpace B] [UniformSpace P]
  [IsUniformGroup A] [IsUniformGroup B] [IsUniformGroup P]
  [CompleteSpace P] [T2Space P]

private theorem extendDenseHom (i : A →* B) (hi : IsUniformInducing i)
    (hd : DenseRange i) (r : A →* P) (hr : Continuous r) :
    ∃ l : B →ₜ* P, ∀ a, l (i a) = r a := by
  let d := hi.isDenseInducing hd
  let l := d.extend r
  have hc : Continuous l :=
    (uniformContinuous_uniformly_extend hi hd
      (uniformContinuous_monoidHom_of_continuous hr)).continuous
  have he (a : A) : l (i a) = r a := d.extend_eq hr a
  refine ⟨⟨{ toFun := l, map_one' := ?_, map_mul' := ?_ }, hc⟩, he⟩
  · rw [← map_one i, he, map_one]
  · intro x y
    have h := (hd.prodMap hd).equalizer
      (hc.comp (continuous_fst.mul continuous_snd))
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
      (funext fun p : A × A ↦ by
        change l (i p.1 * i p.2) = l (i p.1) * l (i p.2)
        rw [← map_mul, he, he, he, map_mul])
    exact congrFun h (x, y)

end


variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

open ScalarGlobalCFT

/-- Paper: Complete (IV.1.7.1.1) (iv:map1), p. 394. The continuous completion
of the local group receives the completion of the discrete scalars, onto
by density and compactness. We use the same λ as in (IV.1.9.3.1). -/
theorem lambdaV_surjective (v : HeightOneSpectrum (𝓞 F)) :
    Function.Surjective (lambdaV F v) := by
  classical
  intro y
  let t (w : HeightOneSpectrum (𝓞 F)) : Hat (w.adicCompletion F)ˣ :=
    if h : v = w then h ▸ y else 1
  obtain ⟨d, hd⟩ := lambdaAll_surjective F t
  refine ⟨d, ?_⟩
  rw [← lambdaAll_apply, hd]
  simp only [t, dite_true]

section Span

variable {B : Base D} {U W : X M B}

section

private theorem translated_point (d : Fˣ) (W : X M B) :
    (translate D (Units.map (algebraMap F E).toMonoidHom d) W.toIntegralLocalTest).pt =
      d • W.pt := by
  have hpt {S T : IntegralLocalTest M D.w.w} (e : S = T) : HEq S.pt T.pt :=
    e ▸ HEq.rfl
  have hp := hpt (translate_global D d W.toIntegralLocalTest)
  exact eq_of_heq hp

end

/-- Paper: Complete (IV.1.7.1.2) (iv:span), p. 394. Arrows of the middle
action groupoid on the local tests. The label is in discrete Fˣ. -/
structure DiscreteArrow (U W : X M B) where
  d : Fˣ
  φ : U.test ⟶ W.test
  coeff : φ.toRingHom.comp U.coeff = W.coeff
  point : U.pt.map φ = d • W.pt

/-- Paper: Complete (IV.1.7.1.2), p. 394. Left arrow, retaining the global
scalar label and forgetting the extra coefficients. -/
@[expose] def DiscreteArrow.left (f : DiscreteArrow U W) :
    U.toTestOverX ⟶ (scalarEndo M f.d).obj W.toTestOverX :=
  ⟨f.φ, f.point⟩

/-- Paper: Complete (IV.1.7.1.2), p. 394. The two scalar actions agree
on the point in the target of a discrete arrow. -/
theorem DiscreteArrow.translate_point (f : DiscreteArrow U W) :
    U.pt.map f.φ = (translate D (Units.map (algebraMap F E).toMonoidHom f.d)
      W.toIntegralLocalTest).pt := by
  exact f.point.trans (translated_point f.d W).symm

/-- Paper: Complete (IV.1.7.1.2), p. 394. The right arrow on the same
test uses the scalar inclusion, without a continuity condition on the source. -/
@[expose] def DiscreteArrow.right (f : DiscreteArrow U W) :
    LocalCompletion.Arrow ⟨B, ⊤⟩ U W :=
  ⟨Units.map (algebraMap F E).toMonoidHom f.d, Subgroup.mem_top _, f.φ, f.coeff,
    f.translate_point⟩

/-- Paper: Complete (IV.1.7.1.2), p. 394. Identities in the middle
presentation are carried to identity arrows on both sides. -/
theorem DiscreteArrow.identity (U : X M B) :
    ∃ f : DiscreteArrow U U, f.d = 1 ∧ f.left.hom = 𝟙 U.test ∧
      f.right.a = 1 ∧ f.right.φ = 𝟙 U.test := by
  refine ⟨⟨1, 𝟙 U.test, RingHom.id_comp _, ?_⟩, rfl, rfl, map_one _, rfl⟩
  rw [PuncturedTowerPoint.map_id, one_smul]

/-- Paper: Complete (IV.1.7.1.2), p. 394. Compatibility with composition
on both legs, including the scalar labels in the two acting groups. -/
theorem DiscreteArrow.composition {T : X M B} (f : DiscreteArrow U W) (h : DiscreteArrow W T) :
    ∃ j : DiscreteArrow U T, j.d = f.d * h.d ∧ j.left.hom = f.left.hom ≫ h.left.hom ∧
      j.right.a = f.right.a * h.right.a ∧ j.right.φ = f.right.φ ≫ h.right.φ := by
  refine ⟨⟨f.d * h.d, f.φ ≫ h.φ, ?_, ?_⟩, rfl, rfl, map_mul _ _ _, rfl⟩
  · calc
      (h.φ.toRingHom.comp f.φ.toRingHom).comp U.coeff =
          h.φ.toRingHom.comp W.coeff := by rw [RingHom.comp_assoc, f.coeff]
      _ = T.coeff := h.coeff
  · rw [PuncturedTowerPoint.map_comp, f.point, scalarAct_map M, h.point, mul_smul]

section

private theorem localArrow_ext {Q : Presentation D} {U W : X M Q.base}
    {f h : LocalCompletion.Arrow Q U W} (ha : f.a = h.a) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases ha
  cases hφ
  rfl

private theorem discreteArrow_ext {f h : DiscreteArrow U W}
    (hd : f.d = h.d) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases hd
  cases hφ
  rfl

end

/-- The global scalar label of an arrow in the dense subgroup exists uniquely. -/
theorem discreteArrow_unique (f : LocalCompletion.Arrow (Zv B) U W) :
    ∃! h : DiscreteArrow U W, h.right = (denseMap B).onArrow f := by
  obtain ⟨d, hd⟩ := (show f.a ∈ D.denseScalars from f.allowed)
  have hpoint := translated_point d W
  rw [hd] at hpoint
  let h : DiscreteArrow U W := ⟨d, f.φ, f.coeff, f.point.trans hpoint⟩
  have hh : h.right = (denseMap B).onArrow f := localArrow_ext hd rfl
  refine ⟨h, hh, fun j hj ↦ discreteArrow_ext ?_ ?_⟩
  · apply Units.map_injective (RingHom.injective (algebraMap F E))
    exact congrArg LocalCompletion.Arrow.a (hj.trans hh.symm)
  · exact congrArg LocalCompletion.Arrow.φ (hj.trans hh.symm)

/-- Paper: Complete (IV.1.7.1.2), p. 394. Both local generic fibres
factor through the large locus. The plus ring bounds B and need not bound H. -/
theorem generic_inverts (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) (b : 𝓞 H) (hb : b ≠ 0) : IsUnit (U.test.algebraMapB b) := by
  let bV := algebraMap (𝓞 H) (D.w.w.adicCompletionIntegers H) b
  have hbK : (bV : D.w.w.adicCompletion H) ≠ 0 := by
    intro hz
    exact hb (FaithfulSMul.algebraMap_injective _ _ (Subtype.ext hz))
  have hcoeff : U.coeff (B.ι bV) = U.test.algebraMapB b :=
    (RingHom.congr_fun U.comm bV).trans (RingHom.congr_fun U.commutes b)
  rw [← hcoeff]
  rcases h with rfl | ⟨A, rfl⟩
  · exact hbK.isUnit.map U.coeff
  · exact (hbK.isUnit.map A.inc).map U.coeff

/-- Paper: Complete (IV.1.7.1.2), p. 394. Factorization on objects with
exactly the original test, point and integral structure. -/
@[expose] def toLarge (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) : LargeGenericTest M :=
  ⟨U.toTestOverX, generic_inverts h U⟩

/-- Paper: Complete (IV.1.7.1.2), p. 394. Factorization on the action groupoid with the same scalar and ring map. -/
@[expose] def DiscreteArrow.large (f : DiscreteArrow U W)
    (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    (toLarge h U).toTestOverX ⟶ ((toLarge h W).scalar f.d).toTestOverX := f.left

/-- Paper: Complete IV.1.7.1, p. 394. The section algebras pulled back
by the left leg, before imposing continuity on the dense group. -/
@[expose] def completedFamily (B : Base D) (Y : EquivariantFiniteEtaleCover M) :
    Family M (Zv B) where
  alg U := Y.cover.alg U.toTestOverX
  pull {_U W} f :=
    let h := (discreteArrow_unique f).exists.choose
    (Y.act h.d W.toTestOverX).toAlgHom.toRingHom.comp (Y.cover.pullbackMap h.left)

/-- Paper: Complete IV.1.7.1, p. 394. The pullback uses the original descent
isomorphisms on each discrete arrow. -/
theorem completedFamily_pull (Y : EquivariantFiniteEtaleCover M)
    (f : LocalCompletion.Arrow (Zv B) U W) (h : DiscreteArrow U W)
    (hf : h.right = (denseMap B).onArrow f) (z : (Y.cover.alg U.toTestOverX).obj) :
    (completedFamily B Y).pull f z =
      Y.act h.d W.toTestOverX (Y.cover.pullbackMap h.left z) := by
  let hu := discreteArrow_unique f
  have e : hu.exists.choose = h := hu.unique hu.exists.choose_spec hf
  change Y.act hu.exists.choose.d W.toTestOverX
    (Y.cover.pullbackMap hu.exists.choose.left z) = _
  rw [e]

end Span

/-- Paper: Complete (IV.1.7.1.3) (iv:vv), p. 394. Take the full subcategory
of global covers with continuous descent on the completed tower. The test
is continuity on the section algebras in their finite module topologies. -/
@[expose] def continuousAtPlace (M : IntegralModel c) (D : Place g) :
    ObjectProperty (EquivariantFiniteEtaleCover M) :=
  fun Y ↦ (completedFamily (integral D) Y).ContinuousAction

section

variable {R A L : Type*} [CommRing R] [IsDomain R] [CommRing A] [Nontrivial A]
  [Algebra R A] [CommRing L] [Algebra R L] [Module.Finite R L] [Algebra.Etale R L]

-- The summand cut out by e has constant rank over the domain R. Its rank can
-- therefore be read at any prime of any nonzero test algebra A.
private theorem splitIdempotent_detected {e : L} (he : IsIdempotentElem e)
    (hz : (1 ⊗ₜ[R] e : A ⊗[R] L) = 0) : e = 0 := by
  let I : Ideal L := Ideal.span {1 - e}
  let Q := L ⧸ I
  have : IsLocalization.Away e Q := IsLocalization.away_of_isIdempotentElem he
    Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale L Q := Algebra.Etale.of_isLocalizationAway e
  have : Algebra.Etale R Q := Algebra.Etale.comp R L Q
  let q : L →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  have : Module.Finite R Q := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective R I)
  have : Module.FinitePresentation R Q := .of_finite_of_finitePresentation R Q
  have hq : q e = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (1 - e))
    exact (sub_eq_zero.mp ((map_sub q 1 e).symm.trans h)).symm.trans (map_one q)
  have h1 := congrArg (Algebra.TensorProduct.map (AlgHom.id R A) q) hz
  rw [Algebra.TensorProduct.map_tmul, map_one, hq, ← Algebra.TensorProduct.one_def, map_zero] at h1
  have : Subsingleton (A ⊗[R] Q) := subsingleton_of_zero_eq_one h1.symm
  let p : PrimeSpectrum A := Classical.choice inferInstance
  have hrank := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := A)
    (M := A ⊗[R] Q)) p
  rw [Module.rankAtStalk_baseChange, Pi.zero_apply] at hrank
  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : Module.rankAtStalk Q η = 0 :=
    (Module.rankAtStalk_eq_of_le_of_finite_of_flat Q
      (show η ≤ p.comap (algebraMap R A) from bot_le)).trans hrank
  have : Subsingleton Q := (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := Q)).mp
    (funext fun x ↦ (Module.rankAtStalk_eq_of_le_of_finite_of_flat Q
      (show η ≤ x from bot_le)).symm.trans hη)
  have hh : 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _ : q 1 = 0)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hh
  have hm := congrArg (e * ·) ha
  rw [mul_one, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul] at hm
  exact hm

-- Apply the rank argument to the complement of the equalizer of two sheet maps.
private theorem constants_detect_maps [Algebra.FormallyUnramified R L] {f g : L →ₐ[R] L}
    (h : ∀ z, (1 ⊗ₜ[R] f z : A ⊗[R] L) = 1 ⊗ₜ[R] g z) : f = g := by
  let ι : L →ₐ[R] A ⊗[R] L := Algebra.TensorProduct.includeRight
  have hfg : ι.comp f = ι.comp g := AlgHom.ext h
  let e := Algebra.FormallyUnramified.equalizerIdempotent f g
  have he : IsIdempotentElem (1 - e) :=
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent f g).one_sub
  have hι : ι e = 1 := by
    rw [show e = Algebra.FormallyUnramified.equalizerIdempotent f g from rfl,
      Algebra.FormallyUnramified.map_equalizerIdempotent, hfg,
      Algebra.FormallyUnramified.equalizerIdempotent_self]
  have hzero : (1 ⊗ₜ[R] (1 - e) : A ⊗[R] L) = 0 :=
    show ι (1 - e) = 0 by rw [map_sub, map_one, hι, sub_self]
  exact Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mp
    (sub_eq_zero.mp (splitIdempotent_detected he hzero)).symm

end

section

variable {B : Base D} {U W : X M B}
  (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)

private theorem action_pull_tmul (a : LocalCompletion.Arrow (Zv B) U W)
    (h : DiscreteArrow U W) (hh : h.right = (denseMap B).onArrow a)
    (b : U.test.carrier) (z : P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    (completedFamily B ((pullbackToQuotient M).obj P)).pull a (b ⊗ₜ[𝓞 H] z) =
      a.φ.toRingHom b ⊗ₜ[𝓞 H] (P.ρ h.d).asHom.unop.hom.hom z := by
  let _ := U.test.algebraMapB.toAlgebra
  let _ := W.test.algebraMapB.toAlgebra
  have hφ : h.φ = a.φ := congrArg LocalCompletion.Arrow.φ hh
  refine (completedFamily_pull ((pullbackToQuotient M).obj P) a h hh _).trans ?_
  rw [← hφ]
  rfl

private theorem base_faithful (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField H) Ω] : (baseFiberFunctor H Ω).Faithful := by
  let _ : Algebra (𝓞 H) Ω := ((algebraMap (HorizontalField H) Ω).comp
    ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  let L := CommAlgCat.FiniteEtale.baseChange.{0} (𝓞 H) Ω
  have hinj : Function.Injective (algebraMap (𝓞 H) Ω) :=
    (algebraMap (HorizontalField H) Ω).injective.comp
      ((algebraMap H (HorizontalField H)).injective.comp (IsFractionRing.injective (𝓞 H) H))
  have : L.Faithful := ⟨fun {A B} f g e ↦ by
    ext x
    have he := congrArg (fun k : L.obj A ⟶ L.obj B ↦
      k.hom.hom ((1 : Ω) ⊗ₜ[𝓞 H] x)) e
    change (Algebra.TensorProduct.map (AlgHom.id Ω Ω) f.hom.hom) (1 ⊗ₜ[𝓞 H] x) =
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) g.hom.hom) (1 ⊗ₜ[𝓞 H] x) at he
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at he
    exact Algebra.TensorProduct.includeRight_injective hinj he⟩
  exact Functor.Faithful.of_iso (CommAlgCat.FiniteEtale.fiberIsoBaseChangeFiber (𝓞 H) Ω Ω).symm

private def scalarRange (D : Place g) : Fˣ ≃* D.denseScalars :=
  MonoidHom.ofInjective (Units.map_injective (algebraMap F (D.v.adicCompletion F)).injective)

private theorem stable_pull_tmul {U : X M (integral D)} (S : Stable (Zv (integral D)) U)
    (s : S.group) (b : U.test.carrier) (z : P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    (completedFamily (integral D) ((pullbackToQuotient M).obj P)).pull (S.act s)
        (b ⊗ₜ[𝓞 H] z) =
      (S.act s).φ.toRingHom b ⊗ₜ[𝓞 H]
        (P.ρ ((scalarRange D).symm s.val)).asHom.unop.hom.hom z := by
  let _ := U.test.algebraMapB.toAlgebra
  obtain ⟨h, hh⟩ := (discreteArrow_unique (S.act s)).exists
  have he : scalarRange D h.d = s.val := by
    apply Subtype.ext
    exact (congrArg LocalCompletion.Arrow.a hh).trans (S.scalar s)
  have hd := (scalarRange D).eq_symm_apply.mpr he
  rw [action_pull_tmul P (S.act s) h hh b z, hd]

private theorem analytic_of_aut_continuous
    [TopologicalSpace Fˣ] [TopologicalSpace (Aut P.V)] [DiscreteTopology (Aut P.V)]
    (ce : Continuous (scalarRange D).symm) (h : Continuous P.ρAut) :
    continuousAtPlace M D ((pullbackToQuotient M).obj P) := by
  intro U S x
  let _ := U.test.algebraMapB.toAlgebra
  let _ : TopologicalSpace (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) :=
    moduleTopology U.test.carrier (U.test.carrier ⊗[𝓞 H] P.V.unop.obj)
  let _ := ModuleTopology.continuousAdd U.test.carrier (U.test.carrier ⊗[𝓞 H] P.V.unop.obj)
  let _ := ModuleTopology.continuousSMul U.test.carrier (U.test.carrier ⊗[𝓞 H] P.V.unop.obj)
  let pull (s : S.group) : (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) →+*
      (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) :=
    (completedFamily (integral D) ((pullbackToQuotient M).obj P)).pull (S.act s)
  change Continuous (fun s ↦ pull s x)
  induction x using TensorProduct.inductionOn with
  | tmul b z =>
    have cs : Continuous (fun s : S.group ↦ (scalarRange D).symm s.val) :=
      ce.comp (continuous_subtypeVal (p := fun x ↦ x ∈ S.group))
    have hc := (continuous_of_discreteTopology (f := fun t : Aut P.V ↦
      (1 : U.test.carrier) ⊗ₜ[𝓞 H] t.asIso.hom.unop.hom.hom z)).comp
        (h.comp cs)
    refine ((S.continuous b).smul hc).congr fun s ↦ ?_
    have hsmul (r : U.test.carrier) (w : P.V.unop.obj) :
        r • ((1 : U.test.carrier) ⊗ₜ[𝓞 H] w) = r ⊗ₜ[𝓞 H] w := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (hsmul ((S.act s).φ.toRingHom b)
      ((P.ρ ((scalarRange D).symm s.val)).asHom.unop.hom.hom z)).trans
        (stable_pull_tmul P S s b z).symm
  | add x y hx hy =>
    exact (hx.add hy).congr fun s ↦ (map_add ((completedFamily (integral D)
      ((pullbackToQuotient M).obj P)).pull (S.act s)) x y).symm

-- A nonzero stable test on the special fibre also tests integral descent.
private theorem nonzeroStableIntegral (M : IntegralModel c) (D : Place g) :
    ∃ U : X M (integral D), Nontrivial U.test.carrier ∧ Nonempty (Stable (Zv (integral D)) U) := by
  obtain ⟨A⟩ := closureData_nonempty D
  obtain ⟨U, S, a, n, _, _, _, _, hm, _⟩ := (closed_examples M A).1
  let W := (sToV D).onTest U
  let i : (Zv (integral D)).scalars →* (Zs D).scalars := Subgroup.inclusion le_top
  let j : S.group.comap i →* S.group :=
    { toFun := fun a ↦ ⟨i a.val, a.property⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b ↦ Subtype.ext (map_mul i a.val b.val) }
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hj : Continuous j := (hi.comp continuous_subtypeVal).subtype_mk _
  let T : Stable (Zv (integral D)) W :=
    { group := S.group.comap i
      isOpen := S.isOpen.preimage hi
      act := fun a ↦
        let f := (sToV D).onArrow (S.act (j a))
        { a := f.a
          allowed := S.scalar (j a) ▸ a.val.property
          φ := f.φ
          coeff := f.coeff
          point := f.point }
      scalar := fun a ↦ S.scalar (j a)
      one := by
        show (S.act (j 1)).φ = _
        rw [map_one, S.one]
        rfl
      mul := fun a b ↦ by
        show (S.act (j (a * b))).φ = (S.act (j a)).φ ≫ (S.act (j b)).φ
        rw [map_mul, S.mul]
      continuous := fun b ↦ (S.continuous b).comp hj }
  exact ⟨W, nontrivial_of_ne _ _ hm, ⟨T⟩⟩

-- On one nonzero stable test the images of 1 ⊗ z separate the finite group
-- of coefficient automorphisms. The test stabilizer is open in the dense scalars.
private theorem aut_continuous_of_analytic
    [TopologicalSpace Fˣ] [IsTopologicalGroup Fˣ] [Finite (Aut P.V)]
    [TopologicalSpace (Aut P.V)] [DiscreteTopology (Aut P.V)]
    (e : Fˣ ≃ₜ D.denseScalars) (he : e.toEquiv = (scalarRange D).toEquiv)
    (h : continuousAtPlace M D ((pullbackToQuotient M).obj P)) : Continuous P.ρAut := by
  obtain ⟨U, hU, ⟨S⟩⟩ := nonzeroStableIntegral M D
  let _ : Nontrivial U.test.carrier := hU
  let _ := U.test.algebraMapB.toAlgebra
  let A := U.test.carrier
  let T := A ⊗[𝓞 H] P.V.unop.obj
  let _ : TopologicalSpace T := moduleTopology A T
  have : Module.FinitePresentation A T := .of_finite_of_finitePresentation A T
  have : Module.Projective A T := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _, j, _, hj, _⟩ := Module.Finite.exists_comp_eq_id_of_projective A T
  have : T2Space T := .of_injective_continuous hj (IsModuleTopology.continuous_of_linearMap j)
  have hinj : Function.Injective (fun t : Aut P.V ↦ fun z : P.V.unop.obj ↦
      (1 : A) ⊗ₜ[𝓞 H] t.asIso.hom.unop.hom.hom z) := by
    intro t u htu
    apply Aut.ext
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    ext1
    ext1
    exact constants_detect_maps (fun z ↦ congrFun htu z)
  have hEmb := (continuous_of_discreteTopology (f := fun t : Aut P.V ↦ fun z : P.V.unop.obj ↦
    (1 : A) ⊗ₜ[𝓞 H] t.asIso.hom.unop.hom.hom z)).isClosedEmbedding hinj
  have hc : Continuous (fun s : S.group ↦ P.ρAut ((scalarRange D).symm s.val)) := by
    apply hEmb.isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro z
    have hz : @Continuous S.group T _ (moduleTopology A T) (fun s : S.group ↦
        ((completedFamily (integral D) ((pullbackToQuotient M).obj P)).pull (S.act s)
          ((1 : A) ⊗ₜ[𝓞 H] z) : T)) := h U S _
    refine Continuous.congr (Y := T) hz fun s ↦ ?_
    exact (stable_pull_tmul P S s 1 z).trans
      (congrArg (fun b : A ↦ b ⊗ₜ[𝓞 H] (P.ρ ((scalarRange D).symm s.val)).asHom.unop.hom.hom z)
        (map_one (S.act s).φ.toRingHom))
  let jS : S.group → Fˣ := e.symm ∘ Subtype.val
  have hjS : Topology.IsOpenEmbedding jS :=
    e.symm.isOpenEmbedding.comp S.isOpen.isOpenEmbedding_subtypeVal
  have hj1 : jS 1 = 1 := by
    have hj' (s : S.group) : jS s = (scalarRange D).symm s.val := by
      exact congrArg (fun k : Fˣ ≃ D.denseScalars ↦ k.symm s.val) he
    rw [hj']
    exact map_one (scalarRange D).symm
  have hc' : Continuous (P.ρAut ∘ jS) := hc.congr fun s ↦
    congrArg (fun k : Fˣ ≃ D.denseScalars ↦ P.ρAut (k.symm s.val)) he.symm
  apply continuous_of_tendsto_nhds_one P.ρAut
  rw [← hj1, ← hjS.map_nhds_eq, Filter.tendsto_map'_iff]
  simpa only [Function.comp_apply, hj1, map_one] using hc'.tendsto 1

private theorem sheets_detect_aut [TopologicalSpace Fˣ]
    [TopologicalSpace (Aut P.V)] [DiscreteTopology (Aut P.V)]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField H) Ω] :
    Finite (Aut P.V) ∧ (Continuous P.ρAut ↔
      ∀ x : (baseFiberFunctor H Ω).obj P.V,
        @Continuous Fˣ _ _ ⊥ (fun a ↦ (baseFiberFunctor H Ω).map (P.ρ a).asHom x)) := by
  let J := baseFiberFunctor H Ω
  have : J.Faithful := base_faithful Ω
  let _ : TopologicalSpace (J.obj P.V) := ⊥
  have := discreteTopology_bot (J.obj P.V)
  let eval (t : Aut P.V) (x : J.obj P.V) := J.map t.asIso.hom x
  have hinj : Function.Injective eval := by
    intro t u h
    apply Aut.ext
    apply Iso.ext
    apply J.map_injective
    ext x
    exact congrFun h x
  have : Finite (Aut P.V) := Finite.of_injective eval hinj
  have he := (continuous_of_discreteTopology (f := eval)).isClosedEmbedding hinj
  refine ⟨inferInstance, ?_⟩
  rw [he.isEmbedding.continuous_iff, continuous_pi_iff]
  rfl

end

/-- Paper: Complete IV.1.7.1, p. 394. Continuity on the tower is equivalent
to continuity of each orbit of a sheet, with the induced v-adic topology
on Fˣ and the discrete topology on the finite fibre. -/
theorem continuous_iff_sheets (M : IntegralModel c) (D : Place g)
    (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField H) Ω]
    (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) :
    continuousAtPlace M D ((pullbackToQuotient M).obj P) ↔
      ∀ x : (baseFiberFunctor H Ω).obj P.V,
        @Continuous Fˣ _ (TopologicalSpace.induced
          (Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom) inferInstance) ⊥
          (fun a ↦ (baseFiberFunctor H Ω).map (P.ρ a).asHom x) := by
  let m := Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom
  let _ : TopologicalSpace Fˣ := .induced m inferInstance
  have := isTopologicalGroup_induced m
  let _ : TopologicalSpace (Aut P.V) := ⊥
  have := discreteTopology_bot (Aut P.V)
  obtain ⟨hf, hs⟩ := sheets_detect_aut P Ω
  have hi : Topology.IsInducing (scalarRange D) :=
    Topology.IsInducing.subtypeVal.of_comp_iff.mp ⟨rfl⟩
  let e := (scalarRange D).toEquiv.toHomeomorphOfIsInducing hi
  exact (Iff.intro (aut_continuous_of_analytic P e rfl)
    (analytic_of_aut_continuous P e.continuous_invFun)).trans hs

section

private theorem baseChangeHom_one_tmul {U V : TestOverX M} (φ : U ⟶ V)
    {R : CommAlgCat.FiniteEtale.{0} U.test.carrier}
    {S : CommAlgCat.FiniteEtale.{0} V.test.carrier} (ψ : R.obj →+* S.obj)
    (hψ : ψ.comp (algebraMap U.test.carrier R.obj) =
      (algebraMap V.test.carrier S.obj).comp φ.hom.toRingHom) (z : R.obj) :
    letI := φ.hom.toRingHom.toAlgebra
    baseChangeHom M φ ψ hψ (1 ⊗ₜ[U.test.carrier] z) = ψ z := by
  let _ := φ.hom.toRingHom.toAlgebra
  let _ := ((algebraMap V.test.carrier S.obj).comp φ.hom.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq
    (R := U.test.carrier) (S := V.test.carrier) (A := S.obj) (fun _ ↦ rfl)
  have h : baseChangeHom M φ ψ hψ (1 ⊗ₜ[U.test.carrier] z) =
      algebraMap V.test.carrier S.obj 1 * ψ z :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  rw [h, map_one, one_mul]

variable {B : Base D} {U W T : X M B} (Y : EquivariantFiniteEtaleCover M)

private theorem completed_cartesian (f : LocalCompletion.Arrow (Zv B) U W) :
    Cartesian (R := (completedFamily B Y).alg U) (S := (completedFamily B Y).alg W)
      f ((completedFamily B Y).pull f) := by
  obtain ⟨h, hh⟩ := (discreteArrow_unique f).exists
  -- Translating the point leaves the test ring for base change unchanged.
  let φ : U.toTestOverX ⟶ (⟨W.test, h.d • W.pt⟩ : TestOverX M) := h.left
  let ψ := Y.cover.pullbackMap φ
  have hc : Cartesian (R := Y.cover.alg U.toTestOverX) (S := Y.cover.alg W.toTestOverX)
      h.right ((Y.act h.d W.toTestOverX).toAlgHom.toRingHom.comp ψ) := by
    let e := AlgEquiv.ofBijective (baseChangeHom M φ ψ (Y.cover.pullbackMap_algebraMap φ))
      (Y.cover.isBaseChange φ)
    refine ⟨e.trans (Y.act h.d W.toTestOverX), fun z ↦ ?_⟩
    exact congrArg (Y.act h.d W.toTestOverX)
      (baseChangeHom_one_tmul φ ψ (Y.cover.pullbackMap_algebraMap φ) z)
  rw [hh] at hc
  obtain ⟨e', he'⟩ := hc
  exact ⟨e', fun z ↦ (he' z).trans (completedFamily_pull Y f h hh z).symm⟩

private theorem completed_identity (f : LocalCompletion.Arrow (Zv B) U U)
    (ha : f.a = 1) (hφ : f.φ = 𝟙 U.test) :
    (completedFamily B Y).pull f = RingHom.id _ := by
  let h : DiscreteArrow U U :=
    ⟨1, 𝟙 U.test, RingHom.id_comp _, by rw [PuncturedTowerPoint.map_id, one_smul]⟩
  have hh : h.right = (denseMap B).onArrow f :=
    localArrow_ext ((map_one _).trans ha.symm) hφ.symm
  have hid : h.left ≫ (scalarEndoOneIso M U.toTestOverX).hom = 𝟙 _ :=
    TestOverX.Hom.ext (Category.id_comp _)
  apply RingHom.ext
  intro z
  change (Y.cover.alg U.toTestOverX).obj at z
  have he := DFunLike.congr_fun (Y.cover.pullbackMap_comp h.left
    (scalarEndoOneIso M U.toTestOverX).hom) z
  rw [hid, Y.cover.pullbackMap_id] at he
  exact (completedFamily_pull Y f h hh z).trans
    ((Y.act_one U.toTestOverX (Y.cover.pullbackMap h.left z)).trans he.symm)

private theorem completed_composition (f : LocalCompletion.Arrow (Zv B) U W)
    (h : LocalCompletion.Arrow (Zv B) W T) (j : LocalCompletion.Arrow (Zv B) U T)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    (completedFamily B Y).pull j =
      ((completedFamily B Y).pull h).comp ((completedFamily B Y).pull f) := by
  obtain ⟨f', hf'⟩ := (discreteArrow_unique f).exists
  obtain ⟨h', hh'⟩ := (discreteArrow_unique h).exists
  obtain ⟨⟨d, φ, coeff, point⟩, hd, hleft, hright, hcomp⟩ :=
    DiscreteArrow.composition f' h'
  change d = f'.d * h'.d at hd
  subst d
  let j' : DiscreteArrow U T := ⟨f'.d * h'.d, φ, coeff, point⟩
  have hj' : j'.right = (denseMap B).onArrow j := by
    apply localArrow_ext
    · exact hright.trans ((congrArg₂ (· * ·) (congrArg LocalCompletion.Arrow.a hf')
        (congrArg LocalCompletion.Arrow.a hh')).trans ha.symm)
    · exact hcomp.trans ((congrArg₂ (· ≫ ·) (congrArg LocalCompletion.Arrow.φ hf')
        (congrArg LocalCompletion.Arrow.φ hh')).trans hφ.symm)
  have hjcomp : j'.left ≫ (scalarEndoMulIso M f'.d h'.d T.toTestOverX).hom =
      f'.left ≫ scalarEndoMap M f'.d h'.left := by
    apply TestOverX.Hom.ext
    change j'.φ ≫ 𝟙 T.test = f'.φ ≫ h'.φ
    exact (Category.comp_id _).trans hleft
  apply RingHom.ext
  intro z
  change (Y.cover.alg U.toTestOverX).obj at z
  have hp₁ := DFunLike.congr_fun (Y.cover.pullbackMap_comp j'.left
    (scalarEndoMulIso M f'.d h'.d T.toTestOverX).hom) z
  have hp₂ := DFunLike.congr_fun (Y.cover.pullbackMap_comp f'.left
    (scalarEndoMap M f'.d h'.left)) z
  have hp := hp₁.symm.trans ((congrArg (fun k ↦ Y.cover.pullbackMap k z) hjcomp).trans hp₂)
  have hact := congrArg (Y.act h'.d T.toTestOverX)
    ((congrArg (Y.act f'.d ((scalarEndo M h'.d).obj T.toTestOverX)) hp).trans
      (Y.act_natural f'.d h'.left (Y.cover.pullbackMap f'.left z)))
  have hmul := Y.act_mul f'.d h'.d T.toTestOverX (Y.cover.pullbackMap j'.left z)
  have hfz := congrArg (fun x ↦ Y.act h'.d T.toTestOverX (Y.cover.pullbackMap h'.left x))
    (completedFamily_pull Y f f' hf' z).symm
  exact (completedFamily_pull Y j j' hj' z).trans
    (hmul.trans (hact.trans (hfz.trans
      (completedFamily_pull Y h h' hh' ((completedFamily B Y).pull f z)).symm)))

end

/-- Paper: Complete IV.1.7.1, p. 394. On the full subcategory the discrete pullback satisfies continuous descent. -/
theorem completed_descent (Y : (continuousAtPlace M D).FullSubcategory) :
    (completedFamily (integral D) Y.obj).Descent :=
  ⟨completed_cartesian Y.obj, completed_identity Y.obj, completed_composition Y.obj, Y.property⟩

/-- Pullback of morphisms intertwines all the dense scalar arrows. -/
theorem completed_natural {Y Y' : (continuousAtPlace M D).FullSubcategory}
    (f : Y ⟶ Y') {U W : X M (integral D)} (a : LocalCompletion.Arrow (Zv (integral D)) U W)
    (z : (Y'.obj.cover.alg U.toTestOverX).obj) :
    f.hom.toCoverHom.app W.toTestOverX ((completedFamily (integral D) Y'.obj).pull a z) =
      (completedFamily (integral D) Y.obj).pull a (f.hom.toCoverHom.app U.toTestOverX z) := by
  obtain ⟨h, hh⟩ := (discreteArrow_unique a).exists
  exact (congrArg (f.hom.toCoverHom.app W.toTestOverX)
    (completedFamily_pull Y'.obj a h hh z)).trans
    ((f.hom.comm h.d W.toTestOverX (Y'.obj.cover.pullbackMap h.left z)).symm.trans
      ((congrArg (Y.obj.act h.d W.toTestOverX) (f.hom.toCoverHom.naturality h.left z)).trans
        (completedFamily_pull Y.obj a h hh (f.hom.toCoverHom.app U.toTestOverX z)).symm))

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The left leg on the
continuous subcategory, before extension from the dense subgroup. -/
@[expose] def completeCovers (M : IntegralModel c) (D : Place g) :
    (continuousAtPlace M D).FullSubcategory ⥤ Cover M (Zv (integral D)) where
  obj Y := ⟨completedFamily (integral D) Y.obj, completed_descent Y⟩
  map f := ⟨fun U ↦ f.hom.toCoverHom.app U.toTestOverX, completed_natural f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. Extend along the right
leg using the equivalence of Proposition IV.1.6.2.1. -/
def extendCovers (M : IntegralModel c) (D : Place g) :
    (continuousAtPlace M D).FullSubcategory ⥤ Cover M (Z D) :=
  letI := dense M (B := integral D) (Or.inl rfl)
  completeCovers M D ⋙ ((denseMap (integral D)).restrict M).inv

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The extended functor recovers the completed descent data naturally. -/
theorem extendCovers_spec (M : IntegralModel c) (D : Place g) :
    Nonempty (extendCovers M D ⋙ (denseMap (integral D)).restrict M ≅ completeCovers M D) := by
  let R := (denseMap (integral D)).restrict M
  let _ : R.IsEquivalence := dense M (B := integral D) (Or.inl rfl)
  exact ⟨Functor.associator (completeCovers M D) R.inv R ≪≫
    Functor.isoWhiskerLeft (completeCovers M D) R.asEquivalence.counitIso ≪≫
    (completeCovers M D).rightUnitor⟩

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. Exactness on finite covers. -/
theorem extendCovers_exact (M : IntegralModel c) (D : Place g) :
    Limits.PreservesFiniteLimits (extendCovers M D) ∧
    Limits.PreservesFiniteColimits (extendCovers M D) := by sorry

section

private theorem continuous_of_iso {Y Z : EquivariantFiniteEtaleCover M}
    (e : Y ≅ Z) (h : continuousAtPlace M D Z) : continuousAtPlace M D Y := by
  intro U S z
  let T := U.toTestOverX
  let _ := moduleTopology T.test.carrier (Y.cover.alg T).obj
  let _ := moduleTopology T.test.carrier (Z.cover.alg T).obj
  let _ := ModuleTopology.continuousAdd T.test.carrier (Y.cover.alg T).obj
  let _ := ModuleTopology.continuousSMul T.test.carrier (Y.cover.alg T).obj
  let f := e.hom.toCoverHom.app T
  let w := e.inv.toCoverHom.app T z
  have hw : f w = z := congrArg (fun k : Y ⟶ Y ↦ k.toCoverHom.app T z) e.hom_inv_id
  have hc := IsModuleTopology.continuous_of_linearMap f.toLinearMap
  have hz : Continuous (fun a : S.group ↦ f ((completedFamily (integral D) Z).pull (S.act a) w)) :=
    hc.comp (h U S w)
  refine hz.congr fun a ↦ ?_
  obtain ⟨j, hj⟩ := (discreteArrow_unique (S.act a)).exists
  exact (congrArg f (completedFamily_pull Z _ j hj w)).trans
    ((e.hom.comm j.d T (Z.cover.pullbackMap j.left w)).symm.trans
      ((congrArg (Y.act j.d T) (e.hom.toCoverHom.naturality j.left w)).trans
        ((completedFamily_pull Y _ j hj (f w)).symm.trans
          (congrArg ((completedFamily (integral D) Y).pull (S.act a)) hw))))

end

section Global

variable (M : IntegralModel c) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete IV.1.7.1, p. 394. Use the horizontal geometric point
of the integral comparison of Corollary IV.1.2.5.1. -/
@[expose] def globalFiber : EquivariantFiniteEtaleCover M ⥤ FintypeCat.{0} :=
  letI := (horizontalRingHomFromGeneric c Ω).toAlgebra
  horizontalFiberFunctor M Ω

/-- Paper: Complete IV.1.7.1, p. 394. The existing coordinates on the
global group, with unramified coefficient extension and discrete scalars. -/
@[expose] def globalCoordinates : Aut (globalFiber M Ω) →ₜ* ΠB × Dhat :=
  integralPiToProd M Ω

/-- Paper: Complete (IV.1.7.1.3), p. 394. The restricted fibre functor. -/
@[expose] def vFiber (D : Place g) := (continuousAtPlace M D).ι ⋙ globalFiber M Ω

/-- Paper: Complete (IV.1.7.1.3), p. 394. The quotient homomorphism
induced by the inclusion of the full category of continuous covers. -/
@[expose] def quotient (D : Place g) : Aut (globalFiber M Ω) →ₜ* Aut (vFiber M Ω D) :=
  induced (continuousAtPlace M D).ι (Iso.refl (vFiber M Ω D))


section

private theorem extends_iff_continuous (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] (D : Place g)
    (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) :
    extendsAction (𝓞 H) (Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom) P ↔
      continuousAtPlace M D ((pullbackToQuotient M).obj P) := by
  let _ := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let i := Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom
  let _ : TopologicalSpace Fˣ := .induced i inferInstance
  let _ : TopologicalSpace (Aut P.V) := ⊥
  let _ : DiscreteTopology (Aut P.V) := ⟨rfl⟩
  obtain ⟨hfinite, hsheet⟩ := sheets_detect_aut P Ω
  rw [continuous_iff_sheets M D Ω P, ← hsheet]
  constructor
  · rintro ⟨t, ht, he⟩
    exact (ht.comp continuous_induced_dom).congr he
  · intro h
    let _ : UniformSpace (D.v.adicCompletion F)ˣ := IsTopologicalGroup.rightUniformSpace (D.v.adicCompletion F)ˣ
    let _ : IsUniformGroup (D.v.adicCompletion F)ˣ := isUniformGroup_of_commGroup
    let _ : UniformSpace Fˣ := UniformSpace.comap i ‹UniformSpace (D.v.adicCompletion F)ˣ›
    have hi : IsUniformInducing i := ⟨rfl⟩
    let _ : IsUniformGroup Fˣ := IsUniformInducing.isUniformGroup i hi
    let _ : UniformSpace (Aut P.V) := ⊥
    let _ : IsUniformGroup (Aut P.V) := ⟨DiscreteUniformity.uniformContinuous _ _⟩
    let _ : CompactSpace (Aut P.V) := Finite.compactSpace
    obtain ⟨t, ht⟩ := extendDenseHom i hi D.density.1 P.ρAut h
    exact ⟨t.toMonoidHom, t.continuous, ht⟩

end

/-- Paper: Complete (IV.1.2.5.1), p. 383. The integral product coordinates agree
with the coefficient-action presentation, transporting along its fibre path.
Reconstruction: this exports the existing dense-coordinate calculation in
GeometricGenericFibre.lean. The additive upstream proof is verified in the task report. -/
private theorem integralPiToProd_gluing_bridge :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    ∃ (e : pullbackToQuotient M ⋙ horizontalFiberFunctor M Ω ≅
          Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω)
      (f : Aut (horizontalFiberFunctor M Ω) ≃ₜ* Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω))
      (p : Aut (baseFiberFunctor H Ω) × Dhat ≃ₜ* Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω))
      (q : Aut (baseFiberFunctor H Ω) ≃ₜ* Gal((maximalUnramifiedExtension H) / H)),
      (∀ γ P, (f γ).asIso.hom.app P = e.inv.app P ≫
        γ.asIso.hom.app ((pullbackToQuotient M).obj P) ≫ e.hom.app P) ∧
      (∀ β a P, (p (β, ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) a)).asIso.hom.app P =
        β.asIso.hom.app P.V ≫ (baseFiberFunctor H Ω).map (P.ρ a).asHom) ∧
      ∀ γ, integralPiToProd M Ω γ =
        q.prodCongr (ContinuousMulEquiv.refl Dhat) (p.symm (f γ)) :=
  integralPiToProd_gluing M Ω


section

open scoped CategoryTheory.PreGaloisCategory

private theorem quotient_apply_app (D : Place g) (γ : Aut (globalFiber M Ω))
    (Y : (continuousAtPlace M D).FullSubcategory) :
    (quotient M Ω D γ).asIso.hom.app Y = γ.asIso.hom.app Y.obj := by
  have h := induced_apply (continuousAtPlace M D).ι
    (Iso.refl ((continuousAtPlace M D).ι ⋙ globalFiber M Ω)) γ
  rw [Iso.refl_symm, Iso.refl_trans, Iso.trans_refl] at h
  exact congrArg (fun β : Aut (vFiber M Ω D) ↦ β.asIso.hom.app Y) h

/-- Paper: Complete (IV.1.7.1.3), p. 394. Transport the continuous
coefficient-action product along the geometric fibre comparison. -/
private theorem coordinates_from_gluing (D : Place g)
    (hgluing :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    ∃ (e : pullbackToQuotient M ⋙ horizontalFiberFunctor M Ω ≅
          Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω)
      (f : Aut (horizontalFiberFunctor M Ω) ≃ₜ* Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω))
      (p : Aut (baseFiberFunctor H Ω) × Dhat ≃ₜ* Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω))
      (q : Aut (baseFiberFunctor H Ω) ≃ₜ* ΠB),
      (∀ γ P, (f γ).asIso.hom.app P = e.inv.app P ≫
        γ.asIso.hom.app ((pullbackToQuotient M).obj P) ≫ e.hom.app P) ∧
      (∀ β a P, (p (β, ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) a)).asIso.hom.app P =
        β.asIso.hom.app P.V ≫ (baseFiberFunctor H Ω).map (P.ρ a).asHom) ∧
      ∀ γ, integralPiToProd M Ω γ =
        q.prodCongr (ContinuousMulEquiv.refl Dhat) (p.symm (f γ))) :
    ∃! e : Aut (vFiber M Ω D) ≃ₜ* ΠB × Hat (D.v.adicCompletion F)ˣ, ∀ γ,
      e (quotient M Ω D γ) =
        ((globalCoordinates M Ω γ).1, lambdaV F D.v (globalCoordinates M Ω γ).2) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ : Algebra (𝓞 H) Ω := ((algebraMap (HorizontalField H) Ω).comp
      ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  let i := Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom
  let S := baseFiberFunctor H Ω
  let T := Action.forget _ Fˣ ⋙ S
  let Q := extendsAction (𝓞 H) i
  let U := Q.ι ⋙ T
  let V := continuousAtPlace M D
  let L := pullbackToQuotient M
  have hL : L.IsEquivalence := gluing_integralQuotient_pullback_isEquivalence M
  have hS : (CommAlgCat.FiniteEtale.fiber.{0} (𝓞 H) Ω).Faithful := base_faithful Ω
  obtain ⟨e, f, p, q, hf, hp, hc⟩ := hgluing
  let J : Q.FullSubcategory ⥤ V.FullSubcategory :=
    V.lift (Q.ι ⋙ L) fun P ↦ (extends_iff_continuous M Ω D P.obj).mp P.property
  let α : J ⋙ vFiber M Ω D ≅ U := Functor.isoWhiskerLeft Q.ι e
  let r : Aut (vFiber M Ω D) →* Aut U :=
    (Aut.autMulEquivOfIso α).toMonoidHom.comp
      (((Functor.whiskeringLeft _ _ _).obj J).mapAut (vFiber M Ω D))
  have hr (β : Aut (vFiber M Ω D)) (P : Q.FullSubcategory) :
      (r β).asIso.hom.app P =
        α.inv.app P ≫ β.asIso.hom.app (J.obj P) ≫ α.hom.app P := rfl
  have hinj : Function.Injective r := by
    intro β β' hh
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    let j := L.objObjPreimageIso Y.obj
    let P : Q.FullSubcategory :=
      ⟨L.objPreimage Y.obj, (extends_iff_continuous M Ω D _).mpr (continuous_of_iso j Y.property)⟩
    let w : J.obj P ≅ Y := V.isoMk j
    have he : β.asIso.hom.app (J.obj P) = β'.asIso.hom.app (J.obj P) := by
      have hh' := congrArg (fun z : Aut U ↦ z.asIso.hom.app P) hh
      rw [hr, hr] at hh'
      apply (cancel_mono (α.hom.app P)).mp
      exact (cancel_epi (α.inv.app P)).mp hh'
    apply (cancel_epi ((vFiber M Ω D).map w.hom)).mp
    rw [β.asIso.hom.naturality, β'.asIso.hom.naturality, he]
  have hcomm (γ : Aut (globalFiber M Ω)) :
      r (quotient M Ω D γ) = restrictAction (𝓞 H) i (f γ) := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext P
    change (r (quotient M Ω D γ)).asIso.hom.app P = (f γ).asIso.hom.app P.obj
    rw [hr]
    exact (congrArg (fun z ↦ α.inv.app P ≫ z ≫ α.hom.app P)
      (quotient_apply_app M Ω D γ (J.obj P))).trans (hf γ P.obj).symm
  obtain ⟨hs, hk⟩ := restrictAction_product (𝓞 H) i (lambdaV F D.v) (lambdaV_apply F D.v)
    (lambdaV_surjective D.v) p hp
  have hsurj : Function.Surjective (quotient M Ω D) := by
    intro β
    obtain ⟨δ, hδ⟩ := hs (r β)
    let δ' : Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω) := δ
    refine ⟨f.symm δ', hinj ((hcomm _).trans ?_)⟩
    exact (congrArg (restrictAction (Ω := Ω) (𝓞 H) i) (f.apply_symm_apply δ')).trans hδ
  let desired := ((ContinuousMonoidHom.id ΠB).prodMap (lambdaV F D.v)).comp (globalCoordinates M Ω)
  have hdesired : Function.Surjective desired := by
    intro x
    obtain ⟨d, hd⟩ := lambdaV_surjective D.v x.2
    obtain ⟨γ, hγ⟩ := (integralPiToProd_spec M Ω).1.surjective (x.1, d)
    refine ⟨γ, ?_⟩
    change ((globalCoordinates M Ω γ).1, lambdaV F D.v (globalCoordinates M Ω γ).2) = x
    rw [show globalCoordinates M Ω γ = (x.1, d) from hγ, hd]
  have hker : (quotient M Ω D).toMonoidHom.ker = desired.toMonoidHom.ker := by
    apply Subgroup.ext
    intro γ
    change quotient M Ω D γ = 1 ↔
      ((globalCoordinates M Ω γ).1, lambdaV F D.v (globalCoordinates M Ω γ).2) = 1
    rw [← hinj.eq_iff, map_one, hcomm]
    let x := p.symm (f γ)
    have hx : p (x.1, x.2) = f γ := p.apply_symm_apply _
    have he : globalCoordinates M Ω γ = (q x.1, x.2) :=
      (hc γ).trans ((ContinuousMulEquiv.prodCongr_apply _ _ _).trans
        (Prod.ext rfl (ContinuousMulEquiv.refl_apply _ _)))
    rw [he, Prod.mk_eq_one]
    have hq : x.1 = 1 ↔ q x.1 = 1 :=
      ⟨fun h ↦ h ▸ map_one q, fun h ↦ q.injective (h.trans (map_one q).symm)⟩
    have ht : restrictAction (Ω := Ω) (𝓞 H) i (f γ) = 1 ↔
        x.1 = 1 ∧ lambdaV F D.v x.2 = 1 :=
      (Iff.of_eq (congrArg (fun δ ↦ restrictAction (Ω := Ω) (𝓞 H) i δ = 1) hx.symm)).trans
        (hk x.1 x.2)
    exact ht.trans (and_congr_left' hq)
  let _ : T2Space ΠB := krullTopology_t2
  exact compareQuotients (quotient M Ω D) desired hsurj hdesired hker

end

/-- Paper: Complete (IV.1.7.1.3), p. 394. The quotient has uniquely
specified coordinates, acting by λ_v on the scalar factor alone. -/
theorem existsUnique_vCoordinates (D : Place g) :
    ∃! e : Aut (vFiber M Ω D) ≃ₜ* ΠB × Hat (D.v.adicCompletion F)ˣ, ∀ γ,
      e (quotient M Ω D γ) =
        ((globalCoordinates M Ω γ).1, lambdaV F D.v (globalCoordinates M Ω γ).2) :=
  coordinates_from_gluing M Ω D (integralPiToProd_gluing_bridge M Ω)

/-- Paper: Complete (IV.1.7.1.3), p. 394. Restriction is surjective. -/
theorem quotient_surjective (D : Place g) : Function.Surjective (quotient M Ω D) := by
  obtain ⟨e, he, _⟩ := existsUnique_vCoordinates M Ω D
  intro β
  obtain ⟨d, hd⟩ := lambdaV_surjective D.v (e β).2
  have hs : Function.Surjective (globalCoordinates M Ω) := (integralPiToProd_spec M Ω).1.surjective
  obtain ⟨γ, hγ⟩ := hs ((e β).1, d)
  refine ⟨γ, e.injective ?_⟩
  rw [he, hγ, hd]

/-- Paper: Complete (IV.1.7.1.3), p. 394. Π⁽ᵛ⁾ in product coordinates. -/
def vCoordinates (D : Place g) : Aut (vFiber M Ω D) ≃ₜ* ΠB × Hat (D.v.adicCompletion F)ˣ :=
  (existsUnique_vCoordinates M Ω D).exists.choose

/-- Paper: Complete (IV.1.7.1.3), p. 394. The completed product formula on the actual global group. -/
theorem vCoordinates_apply (D : Place g) (γ : Aut (globalFiber M Ω)) :
    vCoordinates M Ω D (quotient M Ω D γ) =
      ((globalCoordinates M Ω γ).1, lambdaV F D.v (globalCoordinates M Ω γ).2) :=
  (existsUnique_vCoordinates M Ω D).exists.choose_spec γ

end Global

end Masullo.PartIV.Chapter1.LocalGlobalComparison
