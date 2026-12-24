module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedStratificationNerve
import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Linear_Imports

/-! Principal reductions of finite projectives. All identifications are characterized
on tensor generators so they work for arbitrary maps of coefficient rings. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals

namespace Step
open scoped TensorProduct

section
variable {R T U V : Type} [CommRing R] [CommRing T] [CommRing U] [CommRing V]
  {P Q L : ModuleCat.{0} R} {X Y Z : ModuleCat.{0} T}
  {p : R →+* T}

/-- Finite projectivity of the underlying module. -/
@[expose] def FP (P : ModuleCat.{0} R) := Module.Finite R P ∧ Module.Projective R P

theorem FP.ext (p : R →+* T) (h : FP P) : FP ((extendScalars p).obj P) := by
  let := p.toAlgebra
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstanceAs (Module.Finite T (TensorProduct R T P)),
    inferInstanceAs (Module.Projective T (TensorProduct R T P))⟩

theorem gen_ext (p : R →+* T) {g h : (extendScalars p).obj P ⟶ X}
    (w : ∀ x : P, g (gen p x) = h (gen p x)) : g = h := by
  apply ((extendRestrictScalarsAdj p).homEquiv P X).injective
  exact ModuleCat.hom_ext (LinearMap.ext w)

theorem map_gen (p : R →+* T) (g : P ⟶ Q) (x : P) :
    (extendScalars p).map g (gen p x) = gen p (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj p).unit.naturality g).symm

theorem gen_add (p : R →+* T) (x y : P) :
    gen p (x+y) = gen p x + gen p y :=
  ((extendRestrictScalarsAdj p).unit.app P).hom.map_add x y

theorem gen_smul (p : R →+* T) (r : R) (x : P) :
    gen p (r • x) = p r • gen p x :=
  ((extendRestrictScalarsAdj p).unit.app P).hom.map_smul r x

theorem gen_onto (hp : Function.Surjective p) (P : ModuleCat.{0} R) :
    Function.Surjective (gen p (M := P)) := by
  let := p.toAlgebra
  intro y
  change TensorProduct R T P at y
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, gen_add p a b⟩
  | tmul b x =>
    obtain ⟨a, rfl⟩ := hp b
    refine ⟨a • x, (gen_smul p a x).trans ?_⟩
    rw [gen, extendRestrictScalarsAdj_unit_app_apply]
    exact (TensorProduct.smul_tmul' (p a) (1 : T) x).trans (by rw [smul_eq_mul, mul_one])

/-- Scalar extension in specified coordinates on the two modules. -/
@[expose] def act (p : R →+* T) (a : (extendScalars p).obj P ≅ X) (b : (extendScalars p).obj Q ≅ Y) :
    (P ⟶ Q) →+ (X ⟶ Y) where
  toFun f := a.inv ≫ (extendScalars p).map f ≫ b.hom
  map_zero' := by simp
  map_add' f g := by
    have h : (extendScalars p).map (f + g) = (extendScalars p).map f + (extendScalars p).map g := by
      apply gen_ext p
      intro x
      rw [map_gen]
      change gen p (f x + g x) = (extendScalars p).map f (gen p x) + (extendScalars p).map g (gen p x)
      rw [gen_add, map_gen, map_gen]
    rw [h, Preadditive.add_comp, Preadditive.comp_add]

variable (a : (extendScalars p).obj P ≅ X) (b : (extendScalars p).obj Q ≅ Y)
  (c : (extendScalars p).obj L ≅ Z)

theorem act_gen (f : P ⟶ Q) (x : P) :
    act p a b f (a.hom (gen p x)) = b.hom (gen p (f x)) := by
  have e : a.hom ≫ act p a b f = (extendScalars p).map f ≫ b.hom := a.hom_inv_id_assoc _
  exact (CategoryTheory.congr_fun e (gen p x)).trans (congrArg b.hom (map_gen p f x))

theorem ext_gen {f g : X ⟶ Y} (h : ∀ x : P, f (a.hom (gen p x)) = g (a.hom (gen p x))) :
    f = g := (cancel_epi a.hom).mp (gen_ext p h)

theorem act_id : act p a a (𝟙 P) = 𝟙 X := by
  exact ext_gen a (fun x => act_gen a a _ x)

theorem act_comp (f : P ⟶ Q) (g : Q ⟶ L) :
    act p a c (f ≫ g) = act p a b f ≫ act p b c g := by
  apply ext_gen a
  intro x
  rw [act_gen, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, act_gen, act_gen]

theorem act_smul (r : R) (f : P ⟶ Q) : act p a b (r • f) = p r • act p a b f := by
  apply ext_gen a
  intro x
  rw [act_gen]
  change b.hom (gen p (r • f x)) = p r • act p a b f (a.hom (gen p x))
  rw [gen_smul, map_smul, act_gen]

theorem act_iso (f : P ⟶ Q) (hf : IsIso f) : IsIso (act p a b f) := by
  exact show IsIso (a.inv ≫ (extendScalars p).map f ≫ b.hom) from inferInstance

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Projectivity lifts any specified reduced map. -/
theorem act_onto (hp : Function.Surjective p) (hP : FP P) : Function.Surjective (act p a b) := by
  intro g
  let η := (extendRestrictScalarsAdj p).unit
  let u := η.app P ≫ (restrictScalars p).map (a.hom ≫ g ≫ b.inv)
  have := hP.2
  obtain ⟨f,hf⟩ := Module.projective_lifting_property (η.app Q).hom u.hom (gen_onto hp Q)
  refine ⟨ofHom f, ext_gen a fun x => ?_⟩
  rw [act_gen]
  exact (congrArg b.hom (LinearMap.congr_fun hf x)).trans
    (CategoryTheory.congr_fun b.inv_hom_id (g (a.hom (gen p x))))

/-- A principal quotient with a specified generator of its kernel. -/
structure Quot (p : R →+* T) (r : R) : Prop where
  onto : Function.Surjective p
  ker (x : R) : p x = 0 ↔ r ∣ x

theorem Quot.zero {r : R} (h : Quot p r) : p r = 0 := (h.ker r).mpr dvd_rfl

private theorem dual (p : R →+* T) (s : P →ₗ[R] R) :
    ∃ l : (extendScalars p).obj P →ₗ[T] T, ∀ x, l (gen p x) = p (s x) := by
  let b : P ⟶ (restrictScalars p).obj (ModuleCat.of T T) :=
    ofHom (X := P) (Y := (restrictScalars p).obj (ModuleCat.of T T)) {
      toFun x := p (s x)
      map_add' x y := by rw [map_add, map_add]; rfl
      map_smul' r x := by rw [map_smul, smul_eq_mul, map_mul]; rfl }
  let l := ((extendRestrictScalarsAdj p).homEquiv _ _).symm b
  exact ⟨l.hom, fun x => congrArg (fun a => a x)
    (((extendRestrictScalarsAdj p).homEquiv P (ModuleCat.of T T)).apply_symm_apply b)⟩

theorem map_injective (hp : Function.Injective p) (hQ : FP Q) :
    Function.Injective ((extendScalars p).map (X := P) (Y := Q)) := by
  intro f g h
  obtain ⟨_,_⟩ := hQ
  obtain ⟨d, _, b, _, hb, _⟩ := Module.Finite.exists_comp_eq_id_of_projective R Q
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => hb (funext fun i => hp ?_)
  obtain ⟨l,hl⟩ := dual p ((LinearMap.proj i).comp b)
  have he := (map_gen p f x).symm.trans
    ((CategoryTheory.congr_fun h (gen p x)).trans (map_gen p g x))
  exact (hl _).symm.trans ((congrArg l he).trans (hl _))

private theorem gen_ker {r : R} (hp : Quot p r) (hP : FP P) (x : P) (hx : gen p x = 0) :
    ∃ y : P, r • y = x := by
  obtain ⟨_, _⟩ := hP
  obtain ⟨d, f, g, _, _, e⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  have hh (i : Fin d) : r ∣ g x i := by
    obtain ⟨l, hl⟩ := dual p ((LinearMap.proj i).comp g)
    exact (hp.ker _).mp ((hl x).symm.trans (by rw [hx, map_zero]))
  choose y hy using hh
  refine ⟨f y, ?_⟩
  rw [← map_smul, show r • y = g x from funext (fun i => (hy i).symm)]
  exact LinearMap.congr_fun e x

theorem divides {r : R} (hP : FP P) (f : P ⟶ Q) (h : ∀ x, ∃ y : Q, r • y = f x) :
    ∃ g : P ⟶ Q, r • g = f := by
  have := hP.2
  let m := r • (LinearMap.id : Q →ₗ[R] Q)
  let z := f.hom.codRestrict m.range (fun x => h x)
  obtain ⟨g,hg⟩ := Module.projective_lifting_property m.rangeRestrict z m.surjective_rangeRestrict
  exact ⟨ofHom g, ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hg x))⟩

theorem act_ker {r : R} (hp : Quot p r) (hP : FP P) (hQ : FP Q) (f : P ⟶ Q) :
    act p a b f = 0 ↔ ∃ g : P ⟶ Q, r • g = f := by
  constructor
  · intro hf
    apply divides hP
    intro x
    apply gen_ker hp hQ
    apply b.toLinearEquiv.injective
    change b.hom _ = b.hom _
    rw [← act_gen a b, hf, map_zero]
    rfl
  · rintro ⟨g, rfl⟩
    rw [act_smul, hp.zero, zero_smul]

theorem cancel {r t : R} (hr : ∀ x : R, r * x = 0 → t ∣ x)
    (hP : FP P) (hQ : FP Q) (f : P ⟶ Q) (hf : r • f = 0) :
    ∃ g : P ⟶ Q, t • g = f := by
  apply divides hP
  obtain ⟨_, _⟩ := hQ
  obtain ⟨d, a', b', _, _, e⟩ := Module.Finite.exists_comp_eq_id_of_projective R Q
  intro x
  have hz : r • f x = 0 := CategoryTheory.congr_fun hf x
  have hh (i : Fin d) : t ∣ b' (f x) i := hr _ (congrFun
    ((b'.map_smul r (f x)).symm.trans (by rw [hz, map_zero])) i)
  choose y hy using hh
  refine ⟨a' y, ?_⟩
  rw [← map_smul, show t • y = b' (f x) from funext (fun i => (hy i).symm)]
  exact LinearMap.congr_fun e _

theorem regular {r : R} (hr : Function.Injective (r * ·)) (hQ : FP Q) :
    Function.Injective (fun f : P ⟶ Q => r • f) := by
  obtain ⟨_, _⟩ := hQ
  obtain ⟨_, _, g, _, hg, _⟩ := Module.Finite.exists_comp_eq_id_of_projective R Q
  intro f l h
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => hg (funext fun i => hr ?_)
  have ht : r • f x = r • l x := CategoryTheory.congr_fun h x
  exact congrFun ((g.map_smul r _).symm.trans ((congrArg g ht).trans (g.map_smul r _))) i

end

section
variable {R T U : Type} [CommRing R] [CommRing T] [CommRing U]
  {P Q L : ModuleCat.{0} R} {X Y : ModuleCat.{0} T} {p : R →+* T} {r : R}
  (a : (extendScalars p).obj P ≅ X) (b : (extendScalars p).obj Q ≅ Y)

private theorem surj (hp : Quot p r) (hj : Ideal.span {r} ≤ Ring.jacobson R)
    (hQ : FP Q) (f : P ⟶ Q) (hf : IsIso (act p a b f)) : Function.Surjective f := by
  have := hQ.1
  apply LinearMap.surjective_of_surjective_comp_mkQ f.hom _ hj
  intro z
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hf).2 (b.hom (gen p x))
  obtain ⟨w, rfl⟩ := a.toLinearEquiv.surjective y
  obtain ⟨v, rfl⟩ := gen_onto hp.onto P w
  have he : gen p (f v) = gen p x :=
    b.toLinearEquiv.injective ((act_gen a b f v).symm.trans hy)
  have hz : gen p (f v - x) = 0 :=
    (((extendRestrictScalarsAdj p).unit.app Q).hom.map_sub _ _).trans (sub_eq_zero.mpr he)
  obtain ⟨l, hl⟩ := gen_ker hp hQ _ hz
  refine ⟨v, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [← hl]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

/-- A map inducing an isomorphism modulo a principal Jacobson ideal is invertible. -/
theorem reflect (hp : Quot p r) (hj : Ideal.span {r} ≤ Ring.jacobson R)
    (hP : FP P) (hQ : FP Q) (f : P ⟶ Q) (hf : IsIso (act p a b f)) : IsIso f := by
  obtain ⟨g, hg⟩ := act_onto b a hp.onto hQ (inv (act p a b f))
  have u := surj a b hp hj hQ f hf
  have v := surj b a hp hj hP g (by rw [hg]; infer_instance)
  have := hP.1
  have i := OrzechProperty.injective_of_surjective_endomorphism (f ≫ g).hom (v.comp u)
  exact (ConcreteCategory.isIso_iff_bijective f).mpr ⟨fun _ _ h => i (congrArg g h), u⟩

/-- The coefficient of an infinitesimal arrow is independent of the lift used.
Here `p` is reduction modulo `r` and multiplication by `w` has kernel `(r)`. -/
theorem kernel_iff {w : R} (hp : Quot p r) (hw : ∀ x, w * x = 0 ↔ r ∣ x)
    (hP : FP P) (hQ : FP Q) (f g : P ⟶ Q) :
    w • f = w • g ↔ act p a b f = act p a b g := by
  rw [← sub_eq_zero, ← smul_sub, ← sub_eq_zero (a := act p a b f), ← map_sub,
    act_ker a b hp hP hQ]
  refine ⟨cancel (fun x => (hw x).mp) hP hQ _, ?_⟩
  rintro ⟨l, hl⟩
  rw [← hl, smul_smul, (hw r).mpr dvd_rfl, zero_smul]

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The order-one Hom group identifies
canonically with the kernel at a single step. The equation specifies this
identification on every lift of every residue class. -/
theorem kernel_equiv {w : R} {q : R →+* U} (hp : Quot p r) (hq : Quot q w)
    (hw : ∀ x, w * x = 0 ↔ r ∣ x) (hP : FP P) (hQ : FP Q) :
    ∃ e : (X ⟶ Y) ≃+ (act q (Iso.refl ((extendScalars q).obj P))
      (Iso.refl ((extendScalars q).obj Q))).ker, ∀ f : P ⟶ Q, (e (act p a b f)).val = w • f := by
  let k := act q (Iso.refl ((extendScalars q).obj P)) (Iso.refl ((extendScalars q).obj Q))
  let l : (P ⟶ Q) →+ k.ker := {
    toFun f := ⟨w • f, (act_ker _ _ hq hP hQ _).mpr ⟨f, rfl⟩⟩
    map_zero' := Subtype.ext (smul_zero _)
    map_add' f g := Subtype.ext (smul_add _ _ _) }
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨f, hf⟩ := (act_ker _ _ hq hP hQ y.val).mp y.property
    exact ⟨f, Subtype.ext hf⟩
  have he (f g) : l f = l g ↔ act p a b f = act p a b g :=
    Subtype.ext_iff.trans (kernel_iff a b hp hw hP hQ f g)
  choose t ht using act_onto a b hp.onto hP
  let u : (X ⟶ Y) →+ k.ker := {
    toFun x := l (t x)
    map_zero' := (he _ 0).mpr (by rw [ht, map_zero]) |>.trans (map_zero l)
    map_add' x y := ((he _ (t x + t y)).mpr (by rw [ht, map_add, ht, ht])).trans (map_add l _ _) }
  have hu (f) : u (act p a b f) = l f := (he _ _).mpr (ht _)
  have hi : Function.Injective u := fun x y h =>
    (ht x).symm.trans (((he _ _).mp h).trans (ht y))
  have hs : Function.Surjective u := fun y => by
    obtain ⟨f, rfl⟩ := hl y
    exact ⟨_, hu f⟩
  exact ⟨AddEquiv.ofBijective u ⟨hi, hs⟩, fun f => congrArg Subtype.val (hu f)⟩

theorem square_zero {w : R} (hw : w * w = 0) (f : P ⟶ Q) (g : Q ⟶ L) :
    (w • f) ≫ (w • g) = 0 := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hw, zero_smul]

/-- Any two composable arrows killed by a principal square-zero reduction
have zero composite, also when the three projectives are different. -/
theorem kernel_comp {Z : ModuleCat.{0} T} (c : (extendScalars p).obj L ≅ Z)
    (hp : Quot p r) (hr : r * r = 0) (hP : FP P) (hQ : FP Q) (hL : FP L)
    (f : P ⟶ Q) (g : Q ⟶ L) (hf : act p a b f = 0) (hg : act p b c g = 0) :
    f ≫ g = 0 := by
  obtain ⟨f', rfl⟩ := (act_ker a b hp hP hQ f).mp hf
  obtain ⟨g', rfl⟩ := (act_ker b c hp hQ hL g).mp hg
  exact square_zero hr f' g'

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Lift a specified invertible edge. -/
theorem lift_edge (hp : Quot p r) (hr : r * r = 0) (hP : FP P) (hQ : FP Q) (e : X ≅ Y) :
    ∃ f : P ≅ Q, act p a b f.hom = e.hom := by
  obtain ⟨f,hf⟩ := act_onto a b hp.onto hP e.hom
  have hj : Ideal.span {r} ≤ Ring.jacobson R := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact nilradical_le_jacobson R (show r ∈ nilradical R from
      mem_nilradical.mpr ⟨2, by rw [pow_two, hr]⟩)
  have := reflect a b hp hj hP hQ f (by rw [hf]; infer_instance)
  exact ⟨asIso f, hf⟩
end

end Step
end Masullo.ADII.Site.Lifting
