module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.LinearAlgebra.Span.Defs
import Masullo.PartIV.Chapter2.StrataGrassmannian_Grass_Imports

/-! Complete IV.2.4.1, pp. 418–419. Descent of summands and the graph charts of the Grassmannian. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.SmithAux

open CategoryTheory AlgebraicGeometry

universe u

namespace Grass

variable {ι : Type} [Fintype ι] {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation "Mat" R:max => Matrix ι ι R

local notation "Spl" R:max => {W : Submodule R (ι → R) // ∃ V, IsCompl W V}

private def extend (f : R →+* S) (W : Submodule R (ι → R)) :=
  Submodule.span S ((fun x i => f (x i)) '' (W : Set (ι → R)))

private theorem extend_range {α : Type} [Fintype α] (f : R →+* S) (P : Matrix ι α R) :
    extend f (LinearMap.range P.mulVecLin) = LinearMap.range (P.map f).mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨f ∘ v, funext fun i => (f.map_mulVec P v i).symm⟩
  · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨P.col j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩

private theorem projector (W : Spl R) :
    ∃ P : Mat R, P * P = P ∧ LinearMap.range P.mulVecLin = W.val := by
  classical
  obtain ⟨J,hJ⟩ := W.property
  let p := W.val.projectionOnto J hJ
  let P := Matrix.toLin'.symm (W.val.subtype.comp p)
  have hp : Matrix.toLin' P = W.val.subtype.comp p := Matrix.toLin'.apply_symm_apply _
  refine ⟨P,Matrix.toLin'.injective ?_,?_⟩
  · change P.mulVecLin = _ at hp
    change (P * P).mulVecLin = P.mulVecLin
    rw [Matrix.mulVecLin_mul,hp,LinearMap.comp_assoc, ← LinearMap.comp_assoc p,
      Submodule.projectionOnto_comp_subtype hJ, LinearMap.id_comp]
  · change LinearMap.range (Matrix.toLin' P) = _
    rw [hp,LinearMap.range_comp, LinearMap.range_eq_top.mpr
      (Submodule.projectionOnto_surjective hJ),Submodule.map_top,W.val.range_subtype]

private theorem split_range {P : Mat R} (h : P * P = P) :
    ∃ V, IsCompl (LinearMap.range P.mulVecLin) V := by
  refine ⟨_,LinearMap.isCompl_of_proj (f := P.mulVecLin.rangeRestrict) ?_⟩
  rintro ⟨_,v,rfl⟩
  apply Subtype.ext
  change P.mulVecLin (P.mulVecLin v) = P.mulVecLin v
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,h]

private theorem proj_le {P Q : Mat R} (h : P * P = P) :
    LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin ↔ P * Q = Q := by
  classical
  constructor
  · intro he
    apply Matrix.toLin'.injective
    change (P * Q).mulVecLin = Q.mulVecLin
    rw [Matrix.mulVecLin_mul]
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := he (LinearMap.mem_range_self Q.mulVecLin x)
    change P.mulVecLin (Q.mulVecLin x) = Q.mulVecLin x
    rw [← hy, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,h]
  · intro he
    rintro _ ⟨x,rfl⟩
    exact ⟨Q.mulVecLin x,by rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,he]⟩

private theorem proj_eq {P Q : Mat R} (h : P * P = P) (g : Q * Q = Q) :
    LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin ↔ P * Q = Q ∧ Q * P = P := by
  rw [le_antisymm_iff,proj_le h,proj_le g,and_comm]

private def push (f : R →+* S) (x : Spl R) : Spl S :=
  ⟨extend f x.val,by
    classical
    obtain ⟨P,h,hP⟩ := projector x
    rw [← hP,extend_range]
    apply split_range
    rw [← Matrix.map_mul,h]⟩

private theorem push_id (x : Spl R) : push (RingHom.id R) x = x := by
  apply Subtype.ext
  change extend _ x.val = x.val
  obtain ⟨P,_,hP⟩ := projector x
  rw [← hP,extend_range]
  rfl

private theorem push_comp (f : R →+* S) (g : S →+* T) (x : Spl R) :
    push (g.comp f) x = push g (push f x) := by
  apply Subtype.ext
  change extend _ x.val = extend _ (extend _ x.val)
  obtain ⟨P,_,hP⟩ := projector x
  rw [← hP,extend_range,extend_range,extend_range]
  rfl

private theorem matrix_smul (f : R →+* S) (r : R) (P : Mat R) :
    (r • P).map f = f r • P.map f := by
  ext
  exact map_mul f _ _

private theorem matrix_ext (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    {P Q : Mat R} (h : ∀ i : s, P.map (algebraMap R (Localization.Away i.val)) =
      Q.map (algebraMap R (Localization.Away i.val))) : P = Q := by
  ext a b
  apply Localization.algebraMap_injective_of_span_eq_top _ hs
  exact funext fun i => congrArg (fun M => M a b) (h i)

private theorem matrix_clear (r : R) {P Q : Mat R}
    (h : P.map (algebraMap R (Localization.Away r)) =
      Q.map (algebraMap R (Localization.Away r))) :
    ∃ n : ℕ, ∀ m ≥ n, r^m • P = r^m • Q := by
  have he (z : ι × ι) : ∃ n : ℕ, r^n * P z.1 z.2 = r^n * Q z.1 z.2 := by
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.eq_iff_exists (.powers r) (Localization.Away r)).mp
      (show algebraMap R (Localization.Away r) (P z.1 z.2) = _ from
        congrArg (fun M => M z.1 z.2) h)
    exact ⟨n,hn⟩
  choose n hn using he
  obtain ⟨N,hN⟩ := Finite.exists_le n
  refine ⟨N,fun m hm => ?_⟩
  ext a b
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ((hN (a,b)).trans hm)
  change r^m * _ = r^m * _
  rw [hd,add_comm,pow_add,mul_assoc,mul_assoc]
  exact congrArg (r^d * ·) (hn (a,b))

private theorem matrix_lift (r : R) (P : Mat (Localization.Away r)) :
    ∃ (n : ℕ) (A : Mat R), A.map (algebraMap R (Localization.Away r)) =
      (algebraMap R (Localization.Away r) (r^n)) • P := by
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := IsLocalization.exist_integer_multiples_of_finite
    (.powers r) (fun z : ι × ι => P z.1 z.2)
  choose a ha using (show ∀ z : ι × ι, ∃ a : R, algebraMap R (Localization.Away r) a =
    r^n • P z.1 z.2 from hn)
  refine ⟨n,Matrix.of fun i j => a (i,j),?_⟩
  ext i j
  exact (ha (i,j)).trans (Algebra.smul_def _ _)

private theorem scaled_clear (x r : R) (Q A : Mat R)
    (h : let g := algebraMap R (Localization.Away x)
      Q.map g * A.map g = A.map g ∧ A.map g * Q.map g = (g r) • Q.map g) :
    ∃ n : ℕ, ∀ m ≥ n, Q * (x^m • A) = x^m • A ∧ (x^m • A) * Q = (x^m * r) • Q := by
  obtain ⟨n,hn⟩ := matrix_clear x (P := Q * A) (Q := A) (by rw [Matrix.map_mul]; exact h.1)
  obtain ⟨l,hl⟩ := matrix_clear x (P := A * Q) (Q := r • Q) (by
    rw [Matrix.map_mul,matrix_smul]; exact h.2)
  refine ⟨max n l,fun m hm => ?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_smul]
  exact ⟨hn m (le_of_max_le_left hm),hl m (le_of_max_le_right hm)⟩

private theorem overlap_eq {B : Type u} [CommRing B] (a : R →+* S) (b : R →+* T)
    (f : S →+* B) (g : T →+* B) (e : f.comp a = g.comp b)
    (P : Mat S) (Q : Mat T) (r : R) (A : Mat R) (hA : A.map a = a r • P)
    (h : P.map f * Q.map g = Q.map g ∧ Q.map g * P.map f = P.map f) :
    Q.map g * (A.map b).map g = (A.map b).map g ∧
      (A.map b).map g * Q.map g = g (b r) • Q.map g := by
  have ha : (A.map b).map g = g (b r) • P.map f := by
    change A.map (g.comp b) = (g.comp b) r • _
    rw [← e]
    change (A.map a).map f = f (a r) • _
    rw [hA,matrix_smul]
  rw [ha,Matrix.mul_smul,h.2,Matrix.smul_mul,h.1]
  exact ⟨rfl,rfl⟩

-- After localizing at x the two projections have the same image. Clear the
-- denominators in both identities while retaining the scalar on the right.
private theorem clear_overlap (x y : R)
    (P : Mat (Localization.Away x)) (Q : Mat (Localization.Away y))
    (h : ∀ (T : Type u) [CommRing T] (f : Localization.Away x →+* T)
      (g : Localization.Away y →+* T),
      f.comp (algebraMap R _) = g.comp (algebraMap R _) →
      P.map f * Q.map g = Q.map g ∧ Q.map g * P.map f = P.map f)
    (r : R) (A : Mat R) (hA : A.map (algebraMap R (Localization.Away x)) =
      (algebraMap R (Localization.Away x) r) • P) :
    ∃ n : ℕ, ∀ m ≥ n, let e := algebraMap R (Localization.Away y)
      Q * (x^m • A).map e = (x^m • A).map e ∧
      (x^m • A).map e * Q = e (x^m * r) • Q := by
  let a := algebraMap R (Localization.Away x)
  let b := algebraMap R (Localization.Away y)
  let g := algebraMap (Localization.Away y) (Localization.Away (b x))
  have hu : IsUnit ((g.comp b) x) := IsLocalization.Away.algebraMap_isUnit (b x)
  let f : Localization.Away x →+* _ := IsLocalization.Away.lift x hu
  have e : f.comp a = g.comp b := RingHom.ext fun z => IsLocalization.Away.lift_eq (S := Localization.Away x) x hu z
  obtain ⟨n,hn⟩ := scaled_clear (b x) (b r) Q (A.map b) (overlap_eq a b f g e P Q r A hA (h _ f g e))
  refine ⟨n,fun m hm => ?_⟩
  dsimp only
  rw [matrix_smul,map_mul,map_pow]
  exact hn m hm
-- The scalars for which a scaled projector exists form an ideal. Its radical
-- contains the cover, so the scalar one admits a projector.
private theorem glue_projectors (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (P : ∀ i : s, Mat (Localization.Away i.val))
    (h : ∀ (i j : s) (T : Type u) [CommRing T] (f : Localization.Away i.val →+* T)
      (g : Localization.Away j.val →+* T),
      f.comp (algebraMap R _) = g.comp (algebraMap R _) →
      (P i).map f * (P j).map g = (P j).map g ∧ (P j).map g * (P i).map f = (P i).map f) :
    ∃ A : Mat R, A * A = A ∧ ∀ i : s, let e := algebraMap R (Localization.Away i.val)
      A.map e * P i = P i ∧ P i * A.map e = A.map e := by
  let e (i : s) := algebraMap R (Localization.Away i.val)
  let I : Ideal R :=
    { carrier := {r | ∃ A : Mat R, ∀ i : s, P i * A.map (e i) = A.map (e i) ∧
        A.map (e i) * P i = e i r • P i}
      zero_mem' := by
        refine ⟨0,fun i => ?_⟩
        simp only [Matrix.map_zero (e i) (map_zero _), mul_zero, zero_mul, map_zero, zero_smul, and_self]
      add_mem' := by
        rintro r t ⟨A,hA⟩ ⟨B,hB⟩
        refine ⟨A+B,fun i => ?_⟩
        rw [Matrix.map_add (e i) (map_add _),mul_add,add_mul,(hA i).1,(hB i).1,(hA i).2,(hB i).2,map_add,add_smul]
        exact ⟨rfl,rfl⟩
      smul_mem' := by
        rintro r t ⟨A,hA⟩
        refine ⟨r • A,fun i => ?_⟩
        rw [matrix_smul,Matrix.mul_smul,Matrix.smul_mul,(hA i).1,(hA i).2,smul_eq_mul,
          map_mul,mul_smul]
        exact ⟨rfl,rfl⟩ }
  have hi : I = ⊤ := by
    apply Ideal.radical_eq_top.mp
    apply top_unique
    rw [← hs, Ideal.span_le]
    intro x hx
    let i : s := ⟨x,hx⟩
    obtain ⟨n,A,hA⟩ := matrix_lift x (P i)
    choose m hm using fun j : s => clear_overlap x j.val (P i) (P j) (h i j) _ A hA
    obtain ⟨N,hN⟩ := Finite.exists_le m
    exact ⟨N+n,by rw [pow_add]; exact ⟨x^N • A,fun j => hm j N (hN j)⟩⟩
  obtain ⟨A,hA⟩ := (show ∃ A : Mat R, ∀ i : s, P i * A.map (e i) = A.map (e i) ∧
      A.map (e i) * P i = e i 1 • P i from (Ideal.eq_top_iff_one I).mp hi)
  simp only [map_one,one_smul] at hA
  refine ⟨A,matrix_ext s hs ?_,fun i => (hA i).symm⟩
  intro i
  change (A * A).map (e i) = A.map (e i)
  rw [Matrix.map_mul]
  calc
    _ = A.map (e i) * (P i * A.map (e i)) := by rw [(hA i).1]
    _ = _ := by rw [← mul_assoc,(hA i).2,(hA i).1]

private theorem push_sep (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (x y : Spl R) (h : ∀ i : s, push (algebraMap R (Localization.Away i.val)) x =
      push (algebraMap R (Localization.Away i.val)) y) : x = y := by
  obtain ⟨P,hp,hP⟩ := projector x
  obtain ⟨Q,hq,hQ⟩ := projector y
  apply Subtype.ext
  rw [← hP,← hQ,proj_eq hp hq]
  have he (i : s) : let e := algebraMap R (Localization.Away i.val)
      (P * Q).map e = Q.map e ∧ (Q * P).map e = P.map e := by
    let e := algebraMap R (Localization.Away i.val)
    have hi : extend e x.val = extend e y.val := congrArg Subtype.val (h i)
    rw [← hP,← hQ,extend_range,extend_range] at hi
    dsimp only
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (proj_eq (by rw [← Matrix.map_mul,hp]) (by rw [← Matrix.map_mul,hq])).mp hi
  exact ⟨matrix_ext s hs (fun i => (he i).1),matrix_ext s hs (fun i => (he i).2)⟩

private theorem push_glue (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (W : ∀ i : s, Spl (Localization.Away i.val))
    (h : ∀ (i j : s) (T : Type u) [CommRing T] (f : Localization.Away i.val →+* T)
      (g : Localization.Away j.val →+* T),
      f.comp (algebraMap R _) = g.comp (algebraMap R _) → push f (W i) = push g (W j)) :
    ∃ x : Spl R, ∀ i : s, push (algebraMap R (Localization.Away i.val)) x = W i := by
  choose P hp hP using fun i => projector (W i)
  obtain ⟨A,ha,hA⟩ := glue_projectors s hs P (by
    intro i j T _ f g he
    have hi : extend f (W i).val = extend g (W j).val := congrArg Subtype.val (h i j T f g he)
    rw [← hP,← hP,extend_range,extend_range] at hi
    exact (proj_eq (by rw [← Matrix.map_mul,hp]) (by rw [← Matrix.map_mul,hp])).mp hi)
  refine ⟨⟨LinearMap.range A.mulVecLin,split_range ha⟩,fun i => Subtype.ext ?_⟩
  change extend _ (LinearMap.range A.mulVecLin) = (W i).val
  rw [extend_range, ← hP]
  exact (proj_eq (by rw [← Matrix.map_mul,ha]) (hp i)).mpr (hA i)

private def tests (k : CommRingCat.{u}) (α : Type) [Fintype α] : Tests.{u} where
  obj R := (Spec R ⟶ Spec k) × {W : Submodule R (α → R) // ∃ V, IsCompl W V}
  map f x := (f ≫ x.1,push (Spec.preimage f).hom x.2)
  ident x := by
    rw [Category.id_comp,Spec.preimage_id]
    exact Prod.ext rfl (push_id x.2)
  comp f g x := by
    rw [Category.assoc,Spec.preimage_comp,CommRingCat.hom_comp,push_comp]

private theorem descent (k : CommRingCat.{u}) (ι : Type) [Fintype ι] :
    (tests k ι).Descent where
  sep s hs x y h := Prod.ext (Charts.basic_ext s hs fun t => congrArg Prod.fst (h t))
    (push_sep s hs x.2 y.2 fun t => by
      have he := congrArg Prod.snd (h t)
      dsimp only [tests,basicMap] at he
      rwa [Spec.preimage_map,CommRingCat.hom_ofHom] at he)
  glue s hs x h := by
    obtain ⟨a,ha⟩ := Charts.basic_glue s hs (fun t => (x t).1)
      (fun i j S f g he => congrArg Prod.fst (h i j S f g he))
    obtain ⟨W,hW⟩ := push_glue s hs (fun t => (x t).2) (by
      intro i j T _ f g he
      have e := congrArg Prod.snd (h i j (.of T) (Spec.map (CommRingCat.ofHom f))
        (Spec.map (CommRingCat.ofHom g)) (by
          rw [basicMap, basicMap, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp,he]))
      dsimp only [tests] at e
      rwa [Spec.preimage_map,Spec.preimage_map,CommRingCat.hom_ofHom,CommRingCat.hom_ofHom] at e)
    refine ⟨(a,W),fun i => Prod.ext (ha i) ?_⟩
    dsimp only [tests,basicMap]
    rw [Spec.preimage_map,CommRingCat.hom_ofHom,hW]
private def proj (s : Finset ι) (W : Submodule R (ι → R)) :=
  (LinearMap.funLeft R R (fun i : s => i.val)).domRestrict W

private theorem proj_range (s : Finset ι) (P : Mat R) :
    LinearMap.range (proj s (LinearMap.range P.mulVecLin)) =
      LinearMap.range (P.submatrix (fun i : s => i.val) id).mulVecLin := by
  rw [proj,LinearMap.range_domRestrict,← LinearMap.range_comp]
  rfl

private theorem field_cover (K : Type u) [Field K] (W : Spl K) :
    ∃ s : Finset ι, Function.Bijective (proj s W.val) := by
  classical
  obtain ⟨P,_,hP⟩ := projector W
  obtain ⟨κ,a,ha,hs,hl⟩ := exists_linearIndependent' K P.row
  let := Fintype.ofInjective a ha
  let s := Finset.univ.image a
  let e : κ ≃ s := Equiv.ofBijective (fun i => ⟨a i,Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,rfl⟩⟩) ⟨fun i j h => ha (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,rfl⟩⟩
  let A := P.submatrix (fun i : s => i.val) id
  have he : LinearIndependent K A.row := by
    have eq : A.row = (P.row ∘ a) ∘ e.symm := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Function.comp_apply,Equiv.symm_apply_apply]
      rfl
    rw [eq]
    exact hl.comp _ e.symm.injective
  have hr : Module.finrank K W.val = Module.finrank K (s → K) := by
    rw [← hP,Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,← hs,
      Module.finrank_pi,← Fintype.card_congr e]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hl).symm
  have ht : Function.Surjective (proj s W.val) := by
    rw [← LinearMap.range_eq_top,← hP,proj_range]
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,Module.finrank_pi]
    exact (linearIndependent_iff_card_eq_finrank_span.mp he).symm
  exact ⟨s,⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr ht,ht⟩⟩

-- The split tensor calculation also used for windows, here for arbitrary summands.
section ScalarExtension
open scoped TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {α : Type*} [Fintype α] [DecidableEq α]

private theorem baseChange_range (W : Submodule A (α → A)) :
    (W.baseChange B).map (TensorProduct.piScalarRight A B B α).toLinearMap =
      Submodule.span B ((fun x i => algebraMap A B (x i)) '' (W : Set (α → A))) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  have he (x : α → A) : (TensorProduct.piScalarRight A B B α).toLinearMap
      (TensorProduct.mk A B (α → A) 1 x) = fun i => algebraMap A B (x i) := by
    change TensorProduct.piScalarRight A B B α (1 ⊗ₜ[A] x) = _
    simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def, mul_one]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (he x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, he x⟩

private theorem split_baseChange_rank (W : Submodule A (α → A))
    (hW : ∃ J, IsCompl W J) (p : PrimeSpectrum B) :
    Module.rankAtStalk (R := B)
      (Submodule.span B ((fun x i => algebraMap A B (x i)) '' (W : Set (α → A)))) p =
    Module.rankAtStalk (R := A) W (p.comap (algebraMap A B)) := by
  obtain ⟨J, hJ⟩ := hW
  let g := W.subtype.baseChange B
  let h := (W.projectionOnto J hJ).baseChange B
  have hh : h.comp g = LinearMap.id := by
    dsimp only [h, g]
    rw [← LinearMap.baseChange_comp, Submodule.projectionOnto_comp_subtype,
      LinearMap.baseChange_id]
  have hinj : Function.Injective g := by
    intro a b e
    have eq := congrArg h e
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hh, LinearMap.id_apply,
      LinearMap.id_apply] at eq
  have : Module.Projective A W := Module.Projective.of_split W.subtype
    (W.projectionOnto J hJ) (Submodule.projectionOnto_comp_subtype hJ)
  have : Module.Finite A W := Module.Finite.of_surjective (W.projectionOnto J hJ)
    (W.projectionOnto_surjective hJ)
  let e : B ⊗[A] W ≃ₗ[B] W.baseChange B := LinearEquiv.ofInjective g hinj
  let e' := (TensorProduct.piScalarRight A B B α).ofSubmodules _ _
    (baseChange_range W)
  rw [← Module.rankAtStalk_eq_of_equiv (e.trans e'), Module.rankAtStalk_baseChange]

end ScalarExtension

private theorem proj_iff (s : Finset ι) (W : Spl R) :
    Function.Bijective (proj s W.val) ↔
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) W.val p = Fintype.card s) ∧
      LinearMap.range (proj s W.val) = ⊤ := by
  obtain ⟨J,hJ⟩ := W.property
  have : Module.Projective R W.val := Module.Projective.of_split W.val.subtype
    (W.val.projectionOnto J hJ) (Submodule.projectionOnto_comp_subtype hJ)
  have : Module.Finite R W.val := Module.Finite.of_surjective (W.val.projectionOnto J hJ)
    (W.val.projectionOnto_surjective hJ)
  have ht (p : PrimeSpectrum R) : Module.rankAtStalk (R := R) (s → R) p = Fintype.card s := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact isEmptyElim p
    rw [Module.rankAtStalk_eq_finrank_of_free,Module.finrank_pi]
    rfl
  rw [LinearMap.range_eq_top]
  constructor
  · intro h
    exact ⟨fun p => by rw [Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofBijective _ h),ht],h.2⟩
  · exact fun h => Module.bijective_of_surjective_of_rankAtStalk_eq h.2 fun p _ =>
      (h.1 _).trans (ht _).symm

private theorem proj_ideal (s : Finset ι) (W : Spl R) :
    ∃ I : Ideal R, ∀ (S : Type u) [CommRing S] (f : R →+* S),
      I.map f = ⊤ ↔ LinearMap.range (proj s (push f W).val) = ⊤ := by
  obtain ⟨P,_,hP⟩ := projector W
  let A := P.submatrix (fun i : s => i.val) id
  obtain ⟨I,hI⟩ := full_range_ideal (LinearMap.range A.mulVecLin)
  refine ⟨I,fun S _ f => ?_⟩
  have he : extend f (LinearMap.range A.mulVecLin) = LinearMap.range (proj s (push f W).val) := by
    change _ = LinearMap.range (proj s (extend f W.val))
    rw [← hP,extend_range,extend_range,proj_range]
    rfl
  have hf : (extend f (LinearMap.range A.mulVecLin)).FG := by
    rw [extend_range]
    exact Module.Finite.iff_fg.mp inferInstance
  rw [← he]
  exact hI S f hf

-- Surjectivity is open by maximal minors. The extra rank equality is open
-- because the source is projective, and turns surjectivity into bijectivity.
private theorem proj_open (s : Finset ι) (W : Spl R) :
    ∃ U : TopologicalSpace.Opens (PrimeSpectrum R), ∀ (S : Type u) [CommRing S] (f : R →+* S),
      Set.range (PrimeSpectrum.comap f) ⊆ U ↔ Function.Bijective (proj s (push f W).val) := by
  classical
  obtain ⟨I,hI⟩ := proj_ideal s W
  obtain ⟨J,hJ⟩ := W.property
  have : Module.Projective R W.val := Module.Projective.of_split W.val.subtype
    (W.val.projectionOnto J hJ) (Submodule.projectionOnto_comp_subtype hJ)
  have : Module.Finite R W.val := Module.Finite.of_surjective (W.val.projectionOnto J hJ)
    (W.val.projectionOnto_surjective hJ)
  have := Module.finitePresentation_of_projective R W.val
  let V := {p : PrimeSpectrum R | Module.rankAtStalk (R := R) W.val p = Fintype.card s}
  have hv : IsOpen V := Module.isLocallyConstant_rankAtStalk.isOpen_fiber _
  refine ⟨⟨V ∩ (PrimeSpectrum.zeroLocus I)ᶜ,hv.inter
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩,fun S _ f => ?_⟩
  let : Algebra R S := f.toAlgebra
  change Set.range _ ⊆ V ∩ (PrimeSpectrum.zeroLocus I)ᶜ ↔ _
  rw [Set.subset_inter_iff,proj_iff,← hI,← PrimeSpectrum.zeroLocus_empty_iff_eq_top,
    Ideal.map,PrimeSpectrum.zeroLocus_span,← PrimeSpectrum.preimage_comap_zeroLocus]
  apply and_congr
  · rw [Set.range_subset_iff]
    exact forall_congr' fun p => (congrArg (· = Fintype.card s)
      (split_baseChange_rank (B := S) W.val W.property p)).symm.to_iff
  · rw [Set.range_subset_iff,Set.eq_empty_iff_forall_notMem]
    rfl

section Graphs

variable (s : Finset ι)

local notation "Idx" s:max => {i : ι // i ∉ s} × ↥s

open scoped Classical in
private def graph (v : Idx s → R) : Matrix ι s R :=
  Matrix.of fun i j => if hi : i ∈ s then (1 : Matrix s s R) ⟨i,hi⟩ j else v (⟨i,hi⟩,j)

private theorem graph_restrict (v : Idx s → R) (x : s → R) (i : s) :
    (graph s v).mulVecLin x i.val = x i := by
  classical
  change (fun j => graph s v i.val j) ⬝ᵥ x = _
  have e : (fun j => graph s v i.val j) = (1 : Matrix s s R) i := by
    funext j
    rw [graph,Matrix.of_apply,dite_eq_left i.property]
  rw [e]
  exact congrFun (Matrix.one_mulVec x) i

private theorem graph_bij (v : Idx s → R) :
    Function.Bijective (proj s (LinearMap.range (graph s v).mulVecLin)) := by
  constructor
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ h
    have e : a = b := funext fun i =>
      (graph_restrict s v a i).symm.trans ((congrFun h i).trans (graph_restrict s v b i))
    subst b
    rfl
  · exact fun a => ⟨⟨_,a,rfl⟩,funext (graph_restrict s v a)⟩

private def chart (v : Idx s → R) : Spl R :=
  ⟨LinearMap.range (graph s v).mulVecLin,by
    let e := LinearEquiv.ofBijective _ (graph_bij s v)
    refine ⟨_,LinearMap.isCompl_of_proj (f := e.symm.toLinearMap.comp
      (LinearMap.funLeft R R (fun i : s => i.val))) ?_⟩
    exact fun x => e.symm_apply_apply x⟩

private theorem chart_map (v : Idx s → R) (f : R →+* S) :
    push f (chart s v) = chart s (f ∘ v) := by
  classical
  have he : (graph s v).map f = graph s (f ∘ v) := by
    ext i j
    by_cases hi : i ∈ s
    · simp only [Matrix.map_apply,graph,Matrix.of_apply,dite_eq_left hi,Matrix.one_apply,apply_ite f,
        map_one,map_zero]
    · simp only [Matrix.map_apply,graph,Matrix.of_apply,dite_eq_right hi,Function.comp_apply]
  apply Subtype.ext
  change extend _ (LinearMap.range (graph s v).mulVecLin) = _
  rw [extend_range,he]
  rfl

private theorem chart_inj : Function.Injective (chart (R := R) s) := by
  classical
  intro v w h
  have he : LinearMap.range (graph s v).mulVecLin = LinearMap.range (graph s w).mulVecLin :=
    congrArg Subtype.val h
  have hm : graph s v = graph s w := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := he.le (LinearMap.mem_range_self _ x)
    have e : y = x := funext fun i =>
      (graph_restrict s w y i).symm.trans ((congrFun hy i.val).trans (graph_restrict s v x i))
    subst y
    exact hy.symm
  funext ⟨i,j⟩
  simpa only [graph,Matrix.of_apply,dite_eq_right i.property] using
    congrArg (fun A => A i.val j) hm

private theorem in_chart (W : Spl R) (h : Function.Bijective (proj s W.val)) :
    ∃ v, chart s v = W := by
  classical
  let e := LinearEquiv.ofBijective _ h
  let l := W.val.subtype.comp e.symm.toLinearMap
  let A := Matrix.toLin'.symm l
  have ha : A.mulVecLin = l := Matrix.toLin'.apply_symm_apply _
  let v : Idx s → R := fun z => A z.1.val z.2
  have he : graph s v = A := by
    ext i j
    rw [graph,Matrix.of_apply]
    split
    · rename_i hi
      let u : s := ⟨i,hi⟩
      have hu : (1 : Matrix s s R).col j = fun k : s => A.col j k.val := by
        rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one,Matrix.one_mulVec]
        change _ = fun k : s => A.mulVecLin (Pi.single j 1) k.val
        rw [ha]
        exact (e.apply_symm_apply _).symm
      exact congrFun hu u
    · rfl
  refine ⟨v,Subtype.ext ?_⟩
  change LinearMap.range (graph s v).mulVecLin = _
  rw [he,ha,LinearMap.range_comp,LinearMap.range_eq_top.mpr e.symm.surjective,
    Submodule.map_top,W.val.range_subtype]

end Graphs
section Atlas

variable (k : CommRingCat.{u}) (s : Finset ι)

local notation "Vars" s:max => {i : ι // i ∉ s} × ↥s
local notation "Poly" s:max => MvPolynomial (Vars s) k

private def q (R : CommRingCat.{u}) (a : Spec R ⟶ Spec (.of (Poly s))) :
    (Spec R ⟶ Spec k) × (Spl R) :=
  (a ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Poly s))),
    chart s (fun i => (Spec.preimage a).hom (MvPolynomial.X i)))

private theorem q_inj (R : CommRingCat.{u}) : Function.Injective (q k s R) := by
  intro a b h
  have hc := congrArg Prod.fst h
  have hx := chart_inj s (congrArg Prod.snd h)
  change a ≫ _ = b ≫ _ at hc
  have he := congrArg Spec.preimage hc
  rw [Spec.preimage_comp,Spec.preimage_comp,Spec.preimage_map] at he
  have e : (Spec.preimage a).hom = (Spec.preimage b).hom :=
    MvPolynomial.ringHom_ext (fun r => congrArg (fun g => CommRingCat.Hom.hom g r) he)
      (congrFun hx)
  rw [← Spec.map_preimage a,← Spec.map_preimage b,CommRingCat.hom_ext e]

private theorem q_exists (R : CommRingCat.{u}) (x : (Spec R ⟶ Spec k) × (Spl R)) :
    (∃ a, q k s R a = x) ↔ Function.Bijective (proj s x.2.val) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact graph_bij s _
  · rintro h
    obtain ⟨v,hv⟩ := in_chart s x.2 h
    let f := MvPolynomial.eval₂Hom (Spec.preimage x.1).hom v
    refine ⟨Spec.map (CommRingCat.ofHom f),Prod.ext ?_ ?_⟩
    · dsimp only [q]
      rw [← Spec.map_comp, ← Spec.map_preimage x.1]
      congr 1
      ext r
      exact MvPolynomial.eval₂Hom_C _ _ _
    · dsimp only [q]
      rw [Spec.preimage_map,CommRingCat.hom_ofHom,← hv]
      exact congrArg (chart s) (funext (MvPolynomial.eval₂Hom_X' _ _))

private theorem chart_ft :
    LocallyOfFiniteType (q k s _ (𝟙 _)).1 := by
  classical
  dsimp only [q]
  rw [Category.id_comp,HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
    CommRingCat.hom_ofHom,RingHom.finiteType_algebraMap]
  infer_instance

end Atlas

private def atlas (k : CommRingCat.{u}) (ι : Type) [Fintype ι] :
    Charts (tests k ι) k (ULift.{u} (Finset ι)) where
  B s := .of (MvPolynomial ({i : ι // i ∉ s.down} × ↥s.down) k)
  q s := q k s.down
  inj s := q_inj k s.down
  natural s _ _ a f := by
    dsimp only [q,tests]
    rw [Spec.preimage_comp,CommRingCat.hom_comp,chart_map,Category.assoc]
    rfl
  domain s R x := by
    obtain ⟨U,hU⟩ := proj_open s.down x.2
    refine ⟨U,fun S f => ?_⟩
    refine Iff.trans ?_ (q_exists k s.down S ((tests k ι).map f x)).symm
    obtain ⟨g,rfl⟩ := Spec.map_surjective f
    exact (hU S g.hom).trans (congrArg (fun p : R ⟶ S =>
      Function.Bijective (proj s.down (push p.hom x.2).val)) (Spec.preimage_map g).symm).to_iff
  cover K _ x := by
    obtain ⟨s,h⟩ := field_cover K x.2
    exact ⟨⟨s⟩,(q_exists k s _ x).mpr h⟩
  base _ x := x.1
  base_map _ _ := rfl
  ft s := chart_ft k s.down

/-- Paper: Complete IV.2.4.1, p. 418. The finite type scheme of all direct summands
of the coordinate space, with its base-change formula on affine tests. -/
theorem represent (k : Type u) [Field k] (ι : Type) [Fintype ι] :
    ∃ (X : Scheme.{u}) (π : X ⟶ Spec (.of k))
      (pt : ∀ (R : Type u) [CommRing R] [Algebra k R],
        {W : Submodule R (ι → R) // ∃ V, IsCompl W V} ≃
        {a : Spec (.of R) ⟶ X // a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R))}),
      LocallyOfFiniteType π ∧ QuasiCompact π ∧
      ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
        (f : R →ₐ[k] S) x y,
        (pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (pt R x).val ↔
          y.val = Submodule.span S ((fun z i => f (z i)) '' (x.val : Set (ι → R))) := by
  obtain ⟨X,π,e,hft,hqc,he,hn⟩ := (atlas (.of k) ι).represent (descent _ _)
  let b (R : Type u) [CommRing R] [Algebra k R] := Spec.map (CommRingCat.ofHom (algebraMap k R))
  let p (R : Type u) [CommRing R] [Algebra k R]
      (x : {W : Submodule R (ι → R) // ∃ V, IsCompl W V}) :
      {a : Spec (.of R) ⟶ X // a ≫ π = b R} := ⟨e _ (b R,x),he _ _⟩
  have hp (R : Type u) [CommRing R] [Algebra k R] : Function.Bijective (p R) := by
    refine ⟨fun x y h => congrArg Prod.snd ((e _).injective (congrArg Subtype.val h)),?_⟩
    rintro ⟨a,ha⟩
    obtain ⟨z,rfl⟩ := (e _).surjective a
    have hz : z.1 = b R := (he _ z).symm.trans ha
    exact ⟨z.2,Subtype.ext (congrArg (e _) (Prod.ext hz.symm rfl))⟩
  refine ⟨X,π,fun R _ _ => Equiv.ofBijective _ (hp R),hft,hqc,?_⟩
  intro R S _ _ _ _ f x y
  let g := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hg : g ≫ b R = b S := by
    dsimp only [g,b]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,show f.toRingHom.comp (algebraMap k R) =
      algebraMap k S from RingHom.ext f.commutes]
  have hm : (tests (.of k) ι).map g (b R,x) = (b S,push f.toRingHom x) := by
    apply Prod.ext hg
    dsimp only [tests,g]
    rw [Spec.preimage_map,CommRingCat.hom_ofHom]
  change e (.of S) (b S,y) = g ≫ e (.of R) (b R,x) ↔ _
  have hv := (congrArg (e (.of S)) hm).symm.trans (hn _ _ g (b R,x))
  constructor
  · intro h
    have := (e _).injective (h.trans hv.symm)
    exact congrArg Subtype.val (congrArg Prod.snd this)
  · intro h
    have hy : y = push f.toRingHom x := Subtype.ext h
    subst y
    exact hv

/-- The graph charts before fixing a structure map. They work over any base
ring and allow the rank to vary on an affine test. -/
theorem representAll (k : CommRingCat.{u}) (ι : Type) [Fintype ι] :
    ∃ (X : Scheme.{u}) (π : X ⟶ Spec k)
      (e : ∀ R : CommRingCat.{u}, ((Spec R ⟶ Spec k) ×
        {W : Submodule R (ι → R) // ∃ V, IsCompl W V}) ≃ (Spec R ⟶ X)),
      LocallyOfFiniteType π ∧ QuasiCompact π ∧ (∀ R x, e R x ≫ π = x.1) ∧
      ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) x,
        ((e S).symm (Spec.map f ≫ e R x)).2.val =
          Submodule.span S ((fun z i => f.hom (z i)) '' (x.2.val : Set (ι → R))) := by
  obtain ⟨X,π,e,ht,hq,hπ,hn⟩ := (atlas k ι).represent (descent _ _)
  refine ⟨X,π,e,ht,hq,hπ,fun R S f x => ?_⟩
  have h := (congrArg (e S).symm (hn R S (Spec.map f) x)).symm.trans ((e S).symm_apply_apply _)
  refine Eq.trans (congrArg (fun y : (Spec S ⟶ Spec k) ×
    {W : Submodule S (ι → S) // ∃ V, IsCompl W V} => y.2.val) h) ?_
  dsimp only [tests]
  rw [Spec.preimage_map]
  rfl

end Grass

end Masullo.PartIV.Shtukas.SmithAux
