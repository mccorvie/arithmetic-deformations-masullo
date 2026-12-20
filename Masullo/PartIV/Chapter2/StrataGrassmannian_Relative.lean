module

public import Masullo.PartIV.Chapter2.StrataGrassmannian_Glue
public import Mathlib.Topology.KrullDimension
public import Mathlib.Algebra.MvPolynomial.Eval
import Masullo.PartIV.Chapter2.StrataGrassmannian_Relative_Imports

/-! Complete IV.2.4.1, pp. 418–419. Affine charts for relative principal opens. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.SmithAux

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

/-- A functor on affine schemes over a fixed base scheme. -/
structure Family (F : Tests.{u}) (Y : Scheme.{u}) where
  base (R : CommRingCat.{u}) : F.obj R → (Spec R ⟶ Y)
  natural {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (x : F.obj R) :
    base S (F.map f x) = f ≫ base R x

namespace Family

variable {F : Tests.{u}} {Y : Scheme.{u}} {A : CommRingCat.{u}} {ι : Type}

/-- Coordinates after pullback to one affine base. The single polynomial D
describes the open subset, with the same coordinates over each algebra. -/
structure Chart (p : Family F Y) (a : Spec A ⟶ Y) (ι : Type) where
  D : MvPolynomial ι A
  make (S : CommRingCat.{u}) (f : A ⟶ S) (x : ι → S) :
    IsUnit (eval₂Hom f.hom x D) → F.obj S
  over (S : CommRingCat.{u}) (f : A ⟶ S) x h :
    p.base S (make S f x h) = Spec.map f ≫ a
  inj (S : CommRingCat.{u}) (f : A ⟶ S) x y h g : make S f x h = make S f y g → x = y
  surj (S : CommRingCat.{u}) (f : A ⟶ S) (z : F.obj S) (h : p.base S z = Spec.map f ≫ a) :
    ∃ x h, make S f x h = z
  natural (S T : CommRingCat.{u}) (f : A ⟶ S) (g : S ⟶ T) x h h' :
    make T (f ≫ g) (g.hom ∘ x) h' = F.map (Spec.map g) (make S f x h)

namespace Chart

variable {p : Family F Y} {a : Spec A ⟶ Y} (C : Chart p a ι)

local notation "B" => CommRingCat.of (Localization.Away C.D)

private def t : A ⟶ B :=
  CommRingCat.ofHom ((algebraMap (MvPolynomial ι A) (Localization.Away C.D)).comp MvPolynomial.C)

private def z (i : ι) : B := algebraMap (MvPolynomial ι A) _ (X i)

private theorem unit : IsUnit (eval₂Hom C.t.hom C.z C.D) := by
  have e : eval₂Hom C.t.hom C.z = algebraMap (MvPolynomial ι A) (Localization.Away C.D) :=
    MvPolynomial.ringHom_ext (eval₂Hom_C _ _) (eval₂Hom_X' _ _)
  rw [e]
  exact IsLocalization.Away.algebraMap_isUnit _

private def univ : F.obj B := C.make _ C.t C.z C.unit

private theorem push {S T : CommRingCat.{u}} (f : A ⟶ S) (g : S ⟶ T) x
    (h : IsUnit (eval₂Hom f.hom x C.D)) :
    IsUnit (eval₂Hom (f ≫ g).hom (g.hom ∘ x) C.D) := by
  rw [CommRingCat.hom_comp,Function.comp_def, ← comp_eval₂Hom]
  exact h.map g.hom

private theorem equal [Mono a] {S : CommRingCat.{u}} (f g : A ⟶ S) x y hx hy :
    C.make S f x hx = C.make S g y hy ↔ f = g ∧ x = y := by
  constructor
  · intro h
    have e := congrArg (p.base S) h
    rw [C.over,C.over,cancel_mono,Spec.map_inj] at e
    subst g
    exact ⟨rfl,C.inj S f x y hx hy h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem injective [Mono a] (S : CommRingCat.{u}) :
    Function.Injective (fun f : Spec S ⟶ Spec B => F.map f C.univ) := by
  intro b c
  obtain ⟨f,rfl⟩ := Spec.map_surjective b
  obtain ⟨g,rfl⟩ := Spec.map_surjective c
  dsimp only [univ]
  rw [← C.natural _ _ _ f _ _ (C.push _ _ _ C.unit), ← C.natural _ _ _ g _ _ (C.push _ _ _ C.unit),
    C.equal]
  rintro ⟨ht,hz⟩
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (.powers C.D)
  exact MvPolynomial.ringHom_ext (fun r => congrArg (fun l => CommRingCat.Hom.hom l r) ht)
    (congrFun hz)

private theorem range_iff (S : CommRingCat.{u}) (x : F.obj S) :
    (∃ b : Spec S ⟶ Spec B, F.map b C.univ = x) ↔
      ∃ f : Spec S ⟶ Spec A, p.base S x = f ≫ a := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b ≫ Spec.map C.t,by rw [p.natural,univ,C.over,Category.assoc]⟩
  · rintro ⟨f,hf⟩
    obtain ⟨f,rfl⟩ := Spec.map_surjective f
    obtain ⟨v,hv,hx⟩ := C.surj _ f x hf
    let g : B ⟶ S := CommRingCat.ofHom (IsLocalization.Away.lift C.D hv)
    have hg (q : MvPolynomial ι A) :
        g.hom (algebraMap (MvPolynomial ι A) (Localization.Away C.D) q) = eval₂Hom f.hom v q :=
      IsLocalization.Away.lift_eq _ hv _
    have ht : C.t ≫ g = f := by
      ext r
      exact (hg (MvPolynomial.C r)).trans (eval₂Hom_C _ _ _)
    have hz : g.hom ∘ C.z = v := funext fun i => (hg (X i)).trans (eval₂Hom_X' _ _ _)
    refine ⟨Spec.map g,?_⟩
    rw [univ,← C.natural _ _ _ g _ _ (C.push _ _ _ C.unit)]
    simpa only [ht,hz] using hx

private theorem ft [Fintype ι] : LocallyOfFiniteType (Spec.map C.t) := by
  rw [t,CommRingCat.ofHom_comp,Spec.map_comp]
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : A →+* MvPolynomial ι A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),CommRingCat.hom_ofHom]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  infer_instance

end Chart

variable (p : Family F Y) {k : Type u} [Field k] (ρ : Y ⟶ Spec (.of k))

private def atlas [LocallyOfFiniteType ρ] [Fintype ι]
    {J : Type u} (A : J → CommRingCat.{u}) (a : ∀ i, Spec (A i) ⟶ Y)
    [∀ i, IsOpenImmersion (a i)] (h : ∀ y : Y, ∃ i, y ∈ Set.range (a i))
    (C : ∀ i, p.Chart (a i) ι) : Charts F (.of k) J where
  B i := .of (Localization.Away (C i).D)
  q i _ b := F.map b (C i).univ
  inj i := (C i).injective
  natural _ _ _ b f := F.comp b f _
  domain i R x := by
    refine ⟨p.base R x ⁻¹ᵁ (a i).opensRange,fun S f => ?_⟩
    rw [(C i).range_iff,p.natural]
    constructor
    · intro h
      have e : Set.range (f ≫ p.base R x) ⊆ Set.range (a i) := by
        rintro _ ⟨t,rfl⟩
        exact h ⟨t,rfl⟩
      exact ⟨_,(IsOpenImmersion.lift_fac _ _ e).symm⟩
    · rintro ⟨b,hb⟩ _ ⟨z,rfl⟩
      exact ⟨b z,congrArg (fun l : Spec S ⟶ Y => l z) hb.symm⟩
  cover K _ x := by
    let b := p.base (.of K) x
    obtain ⟨i,hi⟩ := h (b (IsLocalRing.closedPoint K))
    have he : Set.range b ⊆ Set.range (a i) := by
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact hi
    exact ⟨i,((C i).range_iff _ x).mpr ⟨_,(IsOpenImmersion.lift_fac _ _ he).symm⟩⟩
  base R x := p.base R x ≫ ρ
  base_map f x := by rw [p.natural,Category.assoc]
  ft i := by
    have := (C i).ft
    rw [F.ident,Chart.univ,Chart.over]
    infer_instance

private theorem finite_atlas [LocallyOfFiniteType ρ] [QuasiCompact ρ] [Fintype ι]
    (h : ∀ y : Y, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ Y),
      IsOpenImmersion a ∧ y ∈ Set.range a ∧ Nonempty (p.Chart a ι)) :
    ∃ (J : Type u) (_ : Finite J) (C : Charts F (.of k) J),
      ∀ R x, C.base R x = p.base R x ≫ ρ := by
  choose A a ho ha hc using h
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (a y))
    (fun i => IsOpenImmersion.isOpen_range _) (fun y _ => Set.mem_iUnion.mpr ⟨y,ha y⟩)
  have : ∀ i : s, IsOpenImmersion (a i.val) := fun i => ho i.val
  have he (y : Y) : ∃ i : s, y ∈ Set.range (a i.val) := by
    obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact ⟨⟨z,hz⟩,hy⟩
  exact ⟨s,inferInstance,p.atlas ρ (fun i => A i.val) (fun i => a i.val) he
    (fun i => (hc i.val).some),fun _ _ => rfl⟩

private theorem fibres {Z : Scheme.{u}} (e : ∀ R, F.obj R ≃ (Spec R ⟶ Z))
    (hn : ∀ (R S : CommRingCat.{u}) (f : Spec S ⟶ Spec R) x, e S (F.map f x) = f ≫ e R x)
    (hc : ∀ (K : Type u) [Field K] (a : Spec (.of K) ⟶ Y),
      Nonempty (p.Chart a ι) ∧ ∃ x, p.base _ x = a) :
    PrincipalFibres ι (fun L _ a => p.base (.of L) ((e _).symm a)) := by
  intro K _ b hm
  obtain ⟨⟨C⟩,x,hx⟩ := hc K b
  obtain ⟨w,hw,_⟩ := C.surj (.of K) (𝟙 _) x (by rw [Spec.map_id,Category.id_comp,hx])
  have hD : C.D ≠ 0 := fun h => by rw [h,map_zero] at hw; exact not_isUnit_zero hw
  refine ⟨C.D,hD,?_⟩
  intro L _ _
  let i := CommRingCat.ofHom (algebraMap K L)
  let q (v : {v : ι → L // IsUnit (aeval v C.D)}) :
      {a : Spec (.of L) ⟶ Z // p.base _ ((e _).symm a) = Spec.map i ≫ b} :=
    ⟨e _ (C.make _ i v.val v.property),by rw [Equiv.symm_apply_apply]; exact C.over _ _ _ _⟩
  have hq : Function.Bijective q := by
    constructor
    · intro v w h
      exact Subtype.ext (C.inj _ i _ _ v.property w.property
        ((e _).injective (congrArg Subtype.val h)))
    · rintro ⟨a,ha⟩
      obtain ⟨v,hv,h⟩ := C.surj _ i _ ha
      exact ⟨⟨v,hv⟩,Subtype.ext ((congrArg (e _) h).trans ((e _).apply_symm_apply a))⟩
  refine ⟨Equiv.ofBijective _ hq,?_⟩
  intro v R _ f g
  let l := CommRingCat.ofHom f
  let r := CommRingCat.ofHom g
  have hv : IsUnit (eval₂Hom i.hom v.val C.D) := v.property
  change Spec.map l ≫ e _ (C.make _ i v.val hv) =
    Spec.map r ≫ e _ (C.make _ i v.val hv) ↔ _
  rw [← hn,← hn,(e _).injective.eq_iff,
    ← C.natural _ _ i l _ _ (C.push _ _ _ hv),← C.natural _ _ i r _ _ (C.push _ _ _ hv),C.equal]
  exact and_congr ⟨fun h => congrArg CommRingCat.Hom.hom h, fun h => CommRingCat.hom_ext h⟩
    funext_iff

/-- A relative family with principal affine charts and nonempty field fibres
is represented by a finite type scheme of the predicted dimension. -/
theorem represent [LocallyOfFiniteType ρ] [QuasiCompact ρ] (d : ℕ)
    (hd : topologicalKrullDim Y = d) (ι : Type) [Fintype ι] (D : F.Descent)
    (h : ∀ y : Y, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ Y),
      IsOpenImmersion a ∧ y ∈ Set.range a ∧ Nonempty (p.Chart a ι))
    (hc : ∀ (K : Type u) [Field K] (a : Spec (.of K) ⟶ Y),
      Nonempty (p.Chart a ι) ∧ ∃ x, p.base _ x = a) :
    ∃ (Z : Scheme.{u}) (π : Z ⟶ Spec (.of k)) (e : ∀ R, F.obj R ≃ (Spec R ⟶ Z)),
      LocallyOfFiniteType π ∧ QuasiCompact π ∧
      topologicalKrullDim Z = ((d + Fintype.card ι : ℕ) : WithBot ℕ∞) ∧
      (∀ R x, e R x ≫ π = p.base R x ≫ ρ) ∧
      ∀ (R S : CommRingCat.{u}) (f : Spec S ⟶ Spec R) x, e S (F.map f x) = f ≫ e R x := by
  obtain ⟨J,_,C,hC⟩ := p.finite_atlas ρ h
  obtain ⟨Z,π,e,hft,hqc,he,hn⟩ := C.represent D
  have hb (R) (x : F.obj R) := (he R x).trans (hC R x)
  refine ⟨Z,π,e,hft,hqc,?_,hb,hn⟩
  exact dimension_of_principal_fibres π ρ d hd ι _ (fun L _ a => by
    rw [← hb,Equiv.apply_symm_apply]) (p.fibres e hn hc)

end Family

end Masullo.PartIV.Shtukas.SmithAux
