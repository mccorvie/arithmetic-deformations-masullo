module

public import Masullo.PartI.Chapter3.HodgeTate.SpecialFibreNaturality
import Masullo.PartI.Chapter3.HodgeTate.SpecialFibreSmallSite_Imports

/-! # Pullback on the small crystalline site at one

Complete Theorem I.3.1.1.1, pp. 73–74, with GB §6.1 as the classical endpoint.

We restrict the **same** resolution on thickenings to all the affine charts of
each small site. The pointwise separation of this resolution makes each term a
retract of a product of skyscrapers at principal germs. Their restrictions are
still injective and have the same limits. This strengthens the existence of an
objectwise isomorphism in `crystallineCohomology_site`.

On the small sites the chain map is characterized on all compatible pairs of
charts. This works even when the image of an affine open is not open.

* `crystallineComparison_small_natural` states the three squares and all
  the identity and composition laws for a simultaneous choice of models.
* `pd_small_square` and `cris_small_square` identify the pullbacks.
* `small_model_squares` uses the Zariski and small crystalline models of
  `crystallineComparison_values`. Its second comparison has the restriction
  formula `etaleZarIso_chart`.
* `geometric_small_outer` gives the composite for both raw and Taylor-linear
  sections via the small étale and small crystalline cochains.
-/

noncomputable section
namespace Masullo.Complete.SpecialFibreNaturality

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation Masullo.Complete.CrystallineSite
  PairedSite RawSitePullback Masullo.Complete.UncompletedCrystalline

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModOne" => (ModuleCat ℤ : Type 2)
local notation "upN" => ComplexShape.up ℕ
local notation "extQ" => (ComplexShape.embeddingUpNat.extendFunctor ModOne ⋙ DerivedCategory.Q)
local notation "pts(" X ")" => crystallinePoints.obj X
local notation "small(" X ")" => GlobalCris.Object (integralSituation (ObjectProperty.FullSubcategory.obj X))
local notation "inc" => DerivedCategory.Plus.ι

section Projection

variable {B : Type 1} [Category.{0} B] (P : B ⥤ Type) (F : P.Elements ⥤ ModOne)

@[implicit_reducible] private def fibres (b : B) (x : P.obj b) := F.obj (P.elementsMk b x)

private def sumMap {b c : B} (f : b ⟶ c) : ∐ fibres P F b ⟶ ∐ fibres P F c :=
  Sigma.desc fun x => F.map (show P.elementsMk b x ⟶ P.elementsMk c (P.map f x) from
    ⟨f, rfl⟩) ≫ Sigma.ι (fibres P F c) (P.map f x)

@[reassoc] private theorem sumMap_ι {p q : P.Elements} (u : p ⟶ q) :
    Sigma.ι (fibres P F p.obj) p.val ≫ sumMap P F u.hom =
    F.map u ≫ Sigma.ι (fibres P F q.obj) q.val := by
  rcases p with @⟨b,x⟩
  rcases q with @⟨c,y⟩
  obtain ⟨f,h⟩ := u
  change b ⟶ c at f
  change P.map f x = y at h
  subst y
  exact Sigma.ι_comp_desc _ _

/-- The left adjoint to restriction to a category of elements sums over each fibre. -/
@[implicit_reducible] private def fibreSum : B ⥤ ModOne where
  obj b := ∐ fibres P F b
  map f := sumMap P F f
  map_id b := by
    apply Sigma.hom_ext
    intro x
    have h := sumMap_ι P F (𝟙 (P.elementsMk b x))
    rw [F.map_id, Category.id_comp] at h
    exact h.trans (Category.comp_id _).symm
  map_comp {b c d} f g := by
    apply Sigma.hom_ext
    intro x
    let u : P.elementsMk b x ⟶ P.elementsMk c (P.map f x) := ⟨f,rfl⟩
    let v : P.elementsMk c (P.map f x) ⟶ P.elementsMk d (P.map g (P.map f x)) := ⟨g,rfl⟩
    refine (sumMap_ι P F (u ≫ v)).trans ?_
    rw [F.map_comp, Category.assoc]
    exact (congrArg (F.map u ≫ ·) (sumMap_ι P F v).symm).trans (sumMap_ι_assoc P F u _).symm

private def fibreIn : F ⟶ Functor.Elements.π P ⋙ fibreSum P F where
  app p := Sigma.ι (fibres P F p.obj) p.val
  naturality _ _ f := (sumMap_ι P F f).symm

private theorem projection_injective (I : B ⥤ ModOne) [Injective I] :
    Injective (Functor.Elements.π P ⋙ I) where
  factors {A D} t f hf := by
    let π := Functor.Elements.π P
    let v : fibreSum P A ⟶ fibreSum P D := {
      app b := Limits.Sigma.map (g := fibres P A b) (f := fibres P D b) fun x => f.app (P.elementsMk b x)
      naturality b c k := by
        apply Sigma.hom_ext
        intro x
        let u : P.elementsMk b x ⟶ P.elementsMk c (P.map k x) := ⟨k, rfl⟩
        refine (sumMap_ι_assoc P A u _).trans ?_
        rw [Sigma.ι_map, ← Category.assoc, f.naturality, Category.assoc,
          ← sumMap_ι P D u, Sigma.ι_map_assoc]
        rfl }
    have mv : Mono v := by
      apply (NatTrans.mono_iff_mono_app _).mpr
      intro b
      have : AB5 ModOne := ⟨fun J _ _ =>
        HasExactColimitsOfShape.domain_of_functor J (forget₂ ModOne AddCommGrpCat.{1})⟩
      have : AB4 ModOne := AB4.of_AB5 _
      let a := Discrete.natTrans (F := Discrete.functor (fibres P A b))
        (G := Discrete.functor (fibres P D b)) fun x => f.app (P.elementsMk b x.as)
      have : Mono a := (NatTrans.mono_iff_mono_app _).mpr fun _ =>
        (NatTrans.mono_iff_mono_app _).mp hf _
      exact colim.map_mono a
    let w : fibreSum P A ⟶ I := {
      app b := Sigma.desc fun x => t.app (P.elementsMk b x)
      naturality b c k := by
        apply Sigma.hom_ext
        intro x
        let u : P.elementsMk b x ⟶ P.elementsMk c (P.map k x) := ⟨k, rfl⟩
        refine (sumMap_ι_assoc P A u _).trans ?_
        rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        exact t.naturality u }
    let l := Injective.factorThru w v
    refine ⟨fibreIn P D ≫ Functor.whiskerLeft π l, NatTrans.ext (funext fun p => ?_)⟩
    have h := NatTrans.congr_app (Injective.comp_factorThru w v) p.obj
    have e : Sigma.ι (fibres P A p.obj) p.val ≫ v.app p.obj =
        f.app p ≫ Sigma.ι (fibres P D p.obj) p.val :=
      Sigma.ι_map (g := fibres P A p.obj) (f := fibres P D p.obj)
        (fun x => f.app (P.elementsMk p.obj x)) p.val
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l.app p.obj) e.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (Sigma.ι _ p.val ≫ ·) h).trans (Sigma.ι_comp_desc _ _))))

end Projection

/-! ## Restricting a given separated injective

The principal germ argument and the PD fibre product below adapt the private
constructions of `Crystalline_Descent` and `Crystalline`. Here the injective is
prescribed in advance. The retraction will preserve the actual restriction map.
-/

section
variable {B S : Type 1} [Category.{0} B] [Category.{0} S]
  {K : Type 1} (P : K → Bᵒᵖ ⥤ Type 1) (M : K → ModOne)

/-- At `b`, the skyscraper for a point has one factor for each element of
that point above `b`. We take the product over the whole family of points. -/
private def skyscrapers : B ⥤ ModOne where
  obj b := ModuleCat.of ℤ (∀ k, (P k).obj (op b) → M k)
  map f := ModuleCat.ofHom
    { toFun := fun x k p => x k ((P k).map f.op p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id b := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => funext fun p => ?_)
    exact congrArg (x k) (ConcreteCategory.congr_hom ((P k).map_id _) p)
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => funext fun p => ?_)
    exact congrArg (x k) (ConcreteCategory.congr_hom ((P k).map_comp g.op f.op) p)

private def germs (p : Bᵒᵖ ⥤ Type 1) : p.Elementsᵒᵖ ⥤ B :=
  (Functor.Elements.π p).leftOp

private def germ (p : Bᵒᵖ ⥤ Type 1) (F : B ⥤ ModOne) (b : B) (x : p.obj (op b)) :
    F.obj b ⟶ colimit (germs p ⋙ F) :=
  colimit.ι (germs p ⋙ F) (op (p.elementsMk (op b) x))

attribute [-instance] AddCommGroup.toIntModule in
private def intModuleHom {A B : ModOne} (f : A →+ B) : A ⟶ B := ModuleCat.ofHom
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n x => by simpa using map_intCast_smul f ℤ ℤ n x }

private def toSky {F : B ⥤ ModOne}
    (u : ∀ k, colimit (germs (P k) ⋙ F) ⟶ M k) : F ⟶ skyscrapers P M where
  app b := intModuleHom
    { toFun := fun z k x => (germ (P k) F b x ≫ u k) z
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      map_zero' := funext fun _ => funext fun _ => map_zero _ }
  naturality b c f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun k => funext fun x => ?_)
    let a : (P k).elementsMk (op c) x ⟶ (P k).elementsMk (op b) ((P k).map f.op x) :=
      ⟨f.op, rfl⟩
    exact ConcreteCategory.congr_hom (colimit.w_assoc (germs (P k) ⋙ F) a.op (u k)) z

private def skyCone {F : B ⥤ ModOne} (t : F ⟶ skyscrapers P M) (k : K) :
    Cocone (germs (P k) ⋙ F) where
  pt := M k
  ι :=
    { app := fun x => intModuleHom
        { toFun := fun z => t.app x.unop.obj.unop z k x.unop.val
          map_add' := fun a b => congrArg (fun v => v k x.unop.val) (map_add (t.app x.unop.obj.unop).hom a b)
          map_zero' := congrArg (fun v => v k x.unop.val) (map_zero (t.app x.unop.obj.unop).hom) }
      naturality := by
        intro x y f
        refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
        exact (congrFun (congrFun (t.naturality_apply f.unop.hom.unop z) k) y.unop.val).trans
          (congrArg (t.app _ z k) f.unop.map_val) }

private theorem ab5Int : AB5 (ModuleCat.{1} ℤ) := ⟨fun J _ _ =>
  HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})⟩

/-- The stalk functor preserves monomorphisms by exactness of filtered colimits.
Extend a map out of the stalk to obtain the lift into each skyscraper. -/
private theorem skyInjective (hp : ∀ k, IsCofiltered (P k).Elements)
    (hm : ∀ k, Injective (M k)) : Injective (skyscrapers P M) where
  factors {F G} t f hf := by
    let g (k : K) := Functor.whiskerLeft (germs (P k)) f
    have mon (k : K) : Mono (colim.map (g k)) := by
      have : IsCofiltered (P k).Elements := hp k
      have : AB5 (ModuleCat.{1} ℤ) := ab5Int
      have : FinallySmall.{1} (P k).Elementsᵒᵖ :=
        finallySmall_of_essentiallySmall _
      have : HasExactColimitsOfShape (P k).Elementsᵒᵖ ModOne :=
        hasExactColimitsOfShape_of_final ModOne (FinallySmall.fromFilteredFinalModel.{1} (P k).Elementsᵒᵖ)
      have : Mono (g k) := (NatTrans.mono_iff_mono_app _).mpr fun j =>
        (NatTrans.mono_iff_mono_app f).mp hf _
      infer_instance
    let u (k : K) : colimit (germs (P k) ⋙ F) ⟶ M k := colimit.desc _ (skyCone P M t k)
    refine ⟨toSky P M (fun k => Injective.factorThru (u k) (colim.map (g k))), ?_⟩
    refine NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun z =>
      funext fun k => funext fun x => ?_))
    let j := op ((P k).elementsMk (op b) x)
    have e := ((colimit.ι_map_assoc (g k) j (Injective.factorThru (u k) (colim.map (g k)))).symm)
    rw [Injective.comp_factorThru] at e
    exact ConcreteCategory.congr_hom (e.trans (colimit.ι_desc (skyCone P M t k) j)) z

private def skySections : Cone (skyscrapers P M) where
  pt := ModuleCat.of ℤ (∀ k, M k)
  π :=
    { app := fun _ => intModuleHom
        { toFun := fun z k _ => z k
          map_add' := fun _ _ => rfl
          map_zero' := rfl }
      naturality := fun _ _ _ => rfl }

/-- Connectedness of each category of elements makes a compatible section
constant on the elements of that point. -/
private def skyLimit (hp : ∀ k, IsCofiltered (P k).Elements) :
    IsLimit (skySections P M) := by
  let j (k : K) := (hp k).nonempty.some
  let read (s : Cone (skyscrapers P M)) (k : K) (p : (P k).Elements) (x : s.pt) :=
    s.π.app p.obj.unop x k p.val
  have same (s : Cone (skyscrapers P M)) (k : K) {p q : (P k).Elements} (f : p ⟶ q)
      (x : s.pt) : read s k p x = read s k q x := by
    have e := ConcreteCategory.congr_hom (s.w f.hom.unop) x
    exact (congrFun (congrFun e k) p.val).symm.trans
      (congrArg (s.π.app _ x k) f.map_val)
  refine
    { lift := fun s => intModuleHom
        { toFun := fun x k => read s k (j k) x
          map_add' := fun x y => funext fun k => congrArg (fun v => v k (j k).val)
            (map_add (s.π.app (j k).obj.unop).hom x y)
          map_zero' := funext fun k => congrArg (fun v => v k (j k).val)
            (map_zero (s.π.app (j k).obj.unop).hom) }
      fac := ?_
      uniq := ?_ }
  · intro s b
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => funext fun p => ?_)
    have := hp k
    obtain ⟨z, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs (j k) ((P k).elementsMk (op b) p)
    exact (same s k f x).symm.trans (same s k g x)
  · intro s u hu
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => ?_)
    exact congrFun (congrFun (ConcreteCategory.congr_hom (hu (j k).obj.unop) x) k) (j k).val

private theorem skyPre (i : S ⥤ B) (hp : ∀ k, IsCofiltered (P k).Elements)
    (hq : ∀ k, IsCofiltered (i.op ⋙ P k).Elements) :
    IsIso (limit.pre (skyscrapers P M) i) := by
  let C : LimitCone (skyscrapers P M) := ⟨_, skyLimit P M hp⟩
  let D : LimitCone (i ⋙ skyscrapers P M) := ⟨_, skyLimit (fun k => i.op ⋙ P k) M hq⟩
  rw [limit.pre_eq (E := i) D C]
  have e : D.isLimit.lift (C.cone.whisker i) = 𝟙 C.cone.pt := by
    exact D.isLimit.hom_ext (fun s => (D.isLimit.fac _ s).trans (Category.id_comp _).symm)
  rw [e]
  erw [Category.id_comp]
  exact (limit.isoLimitCone C ≪≫ (limit.isoLimitCone D).symm).isIso_hom
end
section
variable {B : Type 1} [Category.{0} B]
variable {A : B ⥤ CommRingCat.{0}} (L : PrincipalOpens A)

private theorem PrincipalOpens.unit (b : B) (a : A.obj b) : IsUnit (A.map (L.res b a) a) := by
  let := (A.map (L.res b a)).hom.toAlgebra
  have := L.away b a
  exact IsLocalization.Away.algebraMap_isUnit a

private def PrincipalOpens.refine {b : B} {a c : A.obj b} (h : a ∣ c) : L.obj b a ⟶ L.obj b c :=
  (L.factor (L.res b c) a (isUnit_of_dvd_unit (map_dvd (A.map (L.res b c)).hom h)
    (PrincipalOpens.unit L b c))).choose

@[reassoc] private theorem PrincipalOpens.fac {b : B} {a c : A.obj b} (h : a ∣ c) :
    L.res b a ≫ PrincipalOpens.refine L h = L.res b c :=
  (L.factor (L.res b c) a (isUnit_of_dvd_unit (map_dvd (A.map (L.res b c)).hom h)
    (PrincipalOpens.unit L b c))).choose_spec

/-- Neighbourhoods of a prime are ordered by reverse divisibility, so the
product of two denominators gives a common refinement. -/
private structure Neigh {R : CommRingCat.{0}} (p : PrimeSpectrum R) where
  val : R
  ok : val ∉ p.asIdeal

variable {R : CommRingCat.{0}} {p : PrimeSpectrum R}
private instance neighOrder : Preorder (Neigh p) where
  le x y := y.val ∣ x.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ h h' := dvd_trans h' h

private instance neighFiltered : IsCofiltered (Neigh p) where
  nonempty := ⟨⟨1, p.isPrime.one_notMem⟩⟩
  cone_objs x y := ⟨⟨x.val * y.val, p.isPrime.mul_notMem x.ok y.ok⟩,
    homOfLE (dvd_mul_right _ _), homOfLE (dvd_mul_left _ _), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

private instance neighSmall : InitiallySmall.{1} (Neigh p) := initiallySmall_of_essentiallySmall _

private def PrincipalOpens.neigh (b : B) (q : PrimeSpectrum (A.obj b)) : Neigh q ⥤ Bᵒᵖ where
  obj a := op (L.obj b a.val)
  map f := (PrincipalOpens.refine L (leOfHom f)).op
  map_id a := by
    have := L.epi b a.val
    apply Quiver.Hom.unop_inj
    apply (cancel_epi (L.res b a.val)).mp
    exact (PrincipalOpens.fac L (b := b) (dvd_refl a.val)).trans (Category.comp_id _).symm
  map_comp {a c d} f g := by
    have := L.epi b d.val
    apply Quiver.Hom.unop_inj
    apply (cancel_epi (L.res b d.val)).mp
    exact (PrincipalOpens.fac L (b := b) (leOfHom (f ≫ g) : d.val ∣ a.val)).trans
      ((PrincipalOpens.fac L (b := b) (leOfHom f : c.val ∣ a.val)).symm.trans
        (PrincipalOpens.fac_assoc L (b := b) (leOfHom g : d.val ∣ c.val) (PrincipalOpens.refine L (leOfHom f))).symm)

open GrothendieckTopology.Point.ofIsCofiltered

private def PrincipalOpens.point (b : B) (q : PrimeSpectrum (A.obj b)) : Bᵒᵖ ⥤ Type 1 :=
  fiber.{1} (PrincipalOpens.neigh L b q)

private theorem PrincipalOpens.flat (b : B) (q : PrimeSpectrum (A.obj b)) :
    IsCofiltered (PrincipalOpens.point L b q).Elements :=
  inferInstanceAs (IsCofiltered (fiber.{1} (PrincipalOpens.neigh L b q)).Elements)

private theorem PrincipalOpens.comapPoint (b : B) (q : PrimeSpectrum (A.obj b)) (a : Neigh q) :
    ∃ r, PrimeSpectrum.comap (A.map (L.res b a.val)).hom r = q := by
  let := (A.map (L.res b a.val)).hom.toAlgebra
  have := L.away b a.val
  change q ∈ Set.range (PrimeSpectrum.comap (algebraMap (A.obj b) (A.obj (L.obj b a.val))))
  rw [PrimeSpectrum.localization_away_comap_range _ a.val]
  exact a.ok

private theorem PrincipalOpens.further {b : B} {q : PrimeSpectrum (A.obj b)} (a : Neigh q)
    (r : PrimeSpectrum (A.obj (L.obj b a.val)))
    (hr : PrimeSpectrum.comap (A.map (L.res b a.val)).hom r = q)
    (u : A.obj (L.obj b a.val)) (hu : u ∉ r.asIdeal) :
    ∃ c : Neigh q, ∃ f : c ⟶ a, IsUnit (A.map ((PrincipalOpens.neigh L b q).map f).unop u) := by
  let := (A.map (L.res b a.val)).hom.toAlgebra
  have := L.away b a.val
  obtain ⟨n, d, hd⟩ := IsLocalization.Away.surj a.val u
  have hd' : d ∉ q.asIdeal := by
    rw [← hr]
    change algebraMap _ _ d ∉ r.asIdeal
    rw [← hd]
    apply r.isPrime.mul_notMem hu
    intro e
    have mem : a.val ∈ (PrimeSpectrum.comap (A.map (L.res b a.val)).hom r).asIdeal :=
      r.isPrime.mem_of_pow_mem n e
    rw [hr] at mem
    exact a.ok mem
  let c : Neigh q := ⟨a.val * d, q.isPrime.mul_notMem a.ok hd'⟩
  let f : c ⟶ a := homOfLE (dvd_mul_right _ _)
  let g : L.obj b a.val ⟶ L.obj b c.val := ((PrincipalOpens.neigh L b q).map f).unop
  refine ⟨c, f, ?_⟩
  have hg : L.res b a.val ≫ g = L.res b c.val := PrincipalOpens.fac L (dvd_mul_right _ _)
  have hd'' : IsUnit (A.map g (algebraMap _ _ d)) := by
    have e := (A.map_comp (L.res b a.val) g).symm.trans (congrArg A.map hg)
    rw [show A.map g (algebraMap _ _ d) = A.map (L.res b c.val) d from
      ConcreteCategory.congr_hom e d]
    exact isUnit_of_dvd_unit (map_dvd (A.map (L.res b c.val)).hom (dvd_mul_left d a.val))
      (PrincipalOpens.unit L b c.val)
  rw [← hd, map_mul] at hd''
  exact (IsUnit.mul_iff.mp hd'').1

/-- Every element above `t` lifts to all principal neighbourhoods of some
prime of the ring at `t`. -/
private def Local (p : Bᵒᵖ ⥤ Type 1) : Prop :=
  ∀ (t : B) (x : p.obj (op t)), ∃ r : PrimeSpectrum (A.obj t),
    ∀ u, u ∉ r.asIdeal → ∃ y, p.map (L.res t u).op y = x

private theorem PrincipalOpens.localPoint (b : B) (q : PrimeSpectrum (A.obj b)) :
    Local L (PrincipalOpens.point L b q) := by
  intro t x
  obtain ⟨a, f, rfl⟩ := fiberMk_jointly_surjective.{1} (p := PrincipalOpens.neigh L b q) x
  obtain ⟨r, hr⟩ := PrincipalOpens.comapPoint L b q a
  refine ⟨PrimeSpectrum.comap (A.map f.unop).hom r, ?_⟩
  intro u hu
  obtain ⟨c, g, hg⟩ := PrincipalOpens.further L a r hr (A.map f.unop u) hu
  have e : IsUnit (A.map ((PrincipalOpens.neigh L b q).map g ≫ f).unop u) := by
    rw [unop_comp, A.map_comp]
    exact hg
  obtain ⟨h, hh⟩ := L.factor _ _ e
  refine ⟨fiberMk.{1} (p := PrincipalOpens.neigh L b q) (U := c) h.op, ?_⟩
  exact (fiber_map_fiberMk.{1} (p := PrincipalOpens.neigh L b q) (U := c) h.op (L.res t u).op).trans
    ((congrArg (fiberMk.{1} (p := PrincipalOpens.neigh L b q) (U := c)) (congrArg Quiver.Hom.op hh)).trans
      (fiberMk_map_comp.{1} (PrincipalOpens.neigh L b q) g f))
end

section
variable {B : Type 1} [Category.{0} B] (p : Bᵒᵖ ⥤ Type 1) [IsCofiltered p.Elements]

private theorem together {b c : B} (x : p.obj (op b)) (y : p.obj (op c)) :
    ∃ (t : B) (z : p.obj (op t)) (f : b ⟶ t) (g : c ⟶ t),
      p.map f.op z = x ∧ p.map g.op z = y := by
  obtain ⟨t, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs (p.elementsMk (op b) x)
    (p.elementsMk (op c) y)
  exact ⟨_, t.val, f.hom.unop, g.hom.unop, f.map_val, g.map_val⟩

private theorem equalize {b c : B} (x : p.obj (op b)) (f g : c ⟶ b)
    (h : p.map f.op x = p.map g.op x) :
    ∃ (t : B) (z : p.obj (op t)) (l : b ⟶ t), p.map l.op z = x ∧ f ≫ l = g ≫ l := by
  let A := p.elementsMk (op b) x
  let D := p.elementsMk (op c) (p.map g.op x)
  obtain ⟨t, l, hl⟩ := IsCofilteredOrEmpty.cone_maps (show A ⟶ D from ⟨f.op, h⟩)
    (show A ⟶ D from ⟨g.op, rfl⟩)
  exact ⟨_, t.val, l.hom.unop, l.map_val,
    congrArg (fun v : t ⟶ D => v.hom.unop) hl⟩

private theorem pullGerm {b c : B} (f : b ⟶ c) {d : B} (g : c ⟶ d) (x : p.obj (op d)) :
    p.map (f ≫ g).op x = p.map f.op (p.map g.op x) :=
  ConcreteCategory.congr_hom (p.map_comp g.op f.op) x

end

section
open GrothendieckTopology.Point.ofIsCofiltered
variable {B : Type 1} [Category.{0} B] {A : B ⥤ CommRingCat.{0}} (L : PrincipalOpens A)

/-- Vanishing of a germ gives vanishing on a principal neighbourhood. -/
private theorem PrincipalOpens.zero_local {b : B} (q : PrimeSpectrum (A.obj b)) (F : B ⥤ ModOne)
    (x : F.obj b) (h : ∀ y, germ (PrincipalOpens.point L b q) F b y x = 0) :
    ∃ a : Neigh q, F.map (L.res b a.val) x = 0 := by
  let P := PrincipalOpens.point L b q
  have : IsCofiltered P.Elements := PrincipalOpens.flat L b q
  have : PreservesColimitsOfShape P.Elementsᵒᵖ (forget ModOne) :=
    have : FinallySmall.{1} P.Elementsᵒᵖ := finallySmall_of_essentiallySmall _
    have : PreservesColimitsOfShape (FinallySmall.FilteredFinalModel.{1} P.Elementsᵒᵖ) (forget ModOne) :=
      comp_preservesColimitsOfShape (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}) (forget AddCommGrpCat.{1})
    Functor.Final.preservesColimitsOfShape_of_final
      (FinallySmall.fromFilteredFinalModel.{1} P.Elementsᵒᵖ) (forget ModOne)
  let a : Neigh q := ⟨1, q.isPrime.one_notMem⟩
  let N := PrincipalOpens.neigh L b q
  let y := fiberMk.{1} (p := N) (U := a) (L.res b a.val).op
  let j := op (P.elementsMk (op b) y)
  obtain ⟨k, f, hf⟩ := (IsColimit.eq_iff' (i := j) (colimit.isColimit (germs P ⋙ F)) x 0).mp
    ((h y).trans (map_zero (germ P F b y).hom).symm)
  let g : b ⟶ k.unop.obj.unop := f.unop.hom.unop
  have hg : F.map g x = 0 := hf.trans (map_zero (F.map g).hom)
  obtain ⟨c, v, hv⟩ := fiberMk_jointly_surjective.{1} (p := N) k.unop.val
  let i : c ⟶ a := homOfLE (one_dvd _)
  have he : fiberMk.{1} (p := N) (U := c) (v ≫ g.op) =
      fiberMk.{1} (p := N) (U := c) (N.map i ≫ (L.res b a.val).op) := by
    erw [fiberMk_map_comp.{1} N i, ← fiber_map_fiberMk.{1} N v, hv]
    exact f.unop.map_val
  obtain ⟨d, u, hu⟩ := exists_of_fiberMk_eq_fiberMk.{1} he
  have he' : g ≫ v.unop ≫ (N.map u).unop = L.res b d.val := by
    have e : g ≫ v.unop ≫ (N.map u).unop =
        (L.res b a.val ≫ (N.map i).unop) ≫ (N.map u).unop := by
      rw [← Category.assoc]
      exact congrArg Quiver.Hom.unop hu
    exact e.trans ((congrArg (· ≫ (N.map u).unop)
      (PrincipalOpens.fac L (b := b) (one_dvd c.val))).trans (PrincipalOpens.fac L (leOfHom u)))
  exact ⟨d, by erw [← he', F.map_comp g, ConcreteCategory.comp_apply, hg, map_zero]⟩

end

section
variable {B S : Type 1} [Category.{0} B] [Category.{0} S]
  {A : B ⥤ CommRingCat.{0}} (L : PrincipalOpens A) (i : S ⥤ B)

/-- First find a cone or an equalizer before restriction. Local lifting then
puts the cone on a chart and detects the required equality there. -/
private theorem restrictFlat (lift : L.Lifts i) (p : Bᵒᵖ ⥤ Type 1)
    [IsCofiltered p.Elements] (hl : Local L p) :
    IsCofiltered (i.op ⋙ p).Elements where
  nonempty := by
    obtain ⟨x⟩ := IsCofiltered.nonempty (C := p.Elements)
    obtain ⟨q, hq⟩ := hl x.obj.unop x.val
    obtain ⟨a, ha, t, w, _⟩ := lift _ q Empty Empty.elim (fun j => j.elim)
    obtain ⟨y, _⟩ := hq a ha
    exact ⟨(i.op ⋙ p).elementsMk (op t) (p.map w.op y)⟩
  cone_objs x y := by
    obtain ⟨b, z, f, g, hf, hg⟩ := together p (b := i.obj x.obj.unop)
      (c := i.obj y.obj.unop) x.val y.val
    obtain ⟨q, hq⟩ := hl b z
    let s : Bool → S := fun j => cond j x.obj.unop y.obj.unop
    let v : ∀ j, i.obj (s j) ⟶ b := fun j => by cases j; exact g; exact f
    obtain ⟨a, ha, t, w, hw, _⟩ := lift _ q _ s v
    obtain ⟨u, hu⟩ := hq a ha
    obtain ⟨k, hk⟩ := hw true
    obtain ⟨l, hll⟩ := hw false
    refine ⟨(i.op ⋙ p).elementsMk (op t) (p.map w.op u), ⟨k.op, ?_⟩, ⟨l.op, ?_⟩, trivial⟩
    · change p.map (i.map k).op (p.map w.op u) = _
      rw [← pullGerm, hk, pullGerm, hu]
      exact hf
    · change p.map (i.map l).op (p.map w.op u) = _
      rw [← pullGerm, hll, pullGerm, hu]
      exact hg
  cone_maps x y f g := by
    obtain ⟨b, z, l, hl', he⟩ := equalize p x.val (i.map f.hom.unop)
      (i.map g.hom.unop) (f.map_val.trans g.map_val.symm)
    obtain ⟨q, hq⟩ := hl b z
    obtain ⟨a, ha, t, w, hw, hm⟩ := lift _ q Unit (fun _ => x.obj.unop) (fun _ => l)
    obtain ⟨u, hu⟩ := hq a ha
    obtain ⟨k, hk⟩ := hw ()
    refine ⟨(i.op ⋙ p).elementsMk (op t) (p.map w.op u), ⟨k.op, ?_⟩, ?_⟩
    · change p.map (i.map k).op (p.map w.op u) = _
      rw [← pullGerm, hk, pullGerm, hu]
      exact hl'
    · apply Functor.Elements.Hom.ext
      apply Quiver.Hom.unop_inj
      change f.hom.unop ≫ k = g.hom.unop ≫ k
      apply hm
      rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, hk,
        ← Category.assoc, he, Category.assoc]

end

section Restriction

variable {B S : Type 1} [Category.{0} B] [Category.{0} S]
  {A : B ⥤ CommRingCat.{0}} (L : PrincipalOpens A) (i : S ⥤ B)

private theorem retract_pre {F G : B ⥤ ModOne} (r : Retract F G)
    [IsIso (limit.pre G i)] : IsIso (limit.pre F i) := by
  let W := (Functor.whiskeringLeft S B ModOne).obj i
  let a := r.map lim
  let b := r.map (W ⋙ lim)
  have h : a.i ≫ limit.pre G i = limit.pre F i ≫ b.i := limit.map_pre r.i i
  have k : a.r ≫ limit.pre F i = limit.pre G i ≫ b.r := limit.map_pre r.r i
  refine ⟨b.i ≫ inv (limit.pre G i) ≫ a.r, ?_, ?_⟩
  · rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id_assoc, a.retract]
    rfl
  · rw [Category.assoc, Category.assoc, k, IsIso.inv_hom_id_assoc, b.retract]
    rfl

private theorem separatedRestriction (lift : L.Lifts i) (F : B ⥤ ModOne) [Injective F]
    (sep : ∀ (b : B) (x : F.obj b), (∀ q : PrimeSpectrum (A.obj b),
      ∃ a, a ∉ q.asIdeal ∧ F.map (L.res b a) x = 0) → x = 0) :
    Injective (i ⋙ F) ∧ IsIso (limit.pre F i) := by
  let P (k : Σ b, PrimeSpectrum (A.obj b)) := PrincipalOpens.point L k.1 k.2
  have hp (k) : IsCofiltered (P k).Elements := PrincipalOpens.flat L _ _
  have hq (k) : IsCofiltered (i.op ⋙ P k).Elements := by
    have := hp k
    exact restrictFlat L i lift _ (PrincipalOpens.localPoint L _ _)
  let M (k) := Injective.under (colimit (germs (P k) ⋙ F))
  let t : F ⟶ skyscrapers P M := toSky P M fun k => Injective.ι _
  have mt : Mono t := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro b
    apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply sep b x
    intro q
    obtain ⟨a, ha⟩ := PrincipalOpens.zero_local L q F x (fun y => by
      apply (ModuleCat.mono_iff_injective (Injective.ι (colimit (germs (P ⟨b,q⟩) ⋙ F)))).mp
        inferInstance
      rw [map_zero]
      exact congrFun (congrFun hx ⟨b,q⟩) y)
    exact ⟨a.val, a.ok, ha⟩
  let r : Retract F (skyscrapers P M) :=
    ⟨t, Injective.factorThru (𝟙 F) t, Injective.comp_factorThru _ _⟩
  have hI : Injective (i ⋙ skyscrapers P M) :=
    skyInjective (fun k => i.op ⋙ P k) M hq (fun _ => Injective.injective_under _)
  have := skyPre P M i hp hq
  exact ⟨@Retract.injective _ _ _ _ (r.map ((Functor.whiskeringLeft S B ModOne).obj i)) hI,
    retract_pre i r⟩

end Restriction

/-! ## Affine crystalline charts

Over a given affine open use the fibre product of its coordinate ring with
the ambient PD ring over the closed ring. This simultaneously factors the
given arrows and supplies small charts for testing pullback along a scheme map.
-/

section AffineCharts
open scoped Pointwise
local notation "Zpd" => Crystalline.botDPRing ℤ

section
/-- For a zero base ideal the given divided powers themselves witness compatibility. -/
public theorem botCompatible {A B : DividedPowerRing.{0}} (f : A →+* B) (h : A.ideal = ⊥) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have he : B.ideal + A.ideal.map f = B.ideal := by rw [h, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  unfold Crystalline.DividedPowerRing.IsCompatible
  generalize hx : B.ideal + A.ideal.map f = I at he ⊢
  clear hx
  subst I
  exact ⟨B.dividedPowers, DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim),
    (DividedPowers.DPMorphism.id B.dividedPowers).isDPMorphism⟩

end

section
variable {P B C : Type} [CommRing P] [CommRing B] [CommRing C]
  {I : Ideal B} (δ : DividedPowers I) (j : P →+* B) (π : P →+* C)

/-- A pair of ring maps jointly detecting equality transports the divided powers
when the first projection identifies the kernel of the second with the PD ideal. -/
private theorem pairPD
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hj : ∀ x, π x = 0 → j x ∈ I)
    (hs : ∀ b ∈ I, ∃ x, j x = b ∧ π x = 0) :
    ∃ ε : DividedPowers (RingHom.ker π), ε.IsDPMorphism δ j := by
  classical
  let κ := dividedPowersBot C
  have ex (n : ℕ) (x : P) (hx : x ∈ RingHom.ker π) :
      ∃ y, j y = δ.dpow n (j x) ∧ π y = κ.dpow n (π x) := by
    have h : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
    by_cases hn : n = 0
    · subst n
      exact ⟨1, (map_one _).trans (δ.dpow_zero (hj x hx)).symm,
        (map_one _).trans (κ.dpow_zero h).symm⟩
    rw [Ideal.mem_bot.mp (κ.dpow_mem hn h)]
    exact hs _ (δ.dpow_mem hn (hj x hx))
  let d (n : ℕ) (x : P) := if hx : x ∈ RingHom.ker π then (ex n x hx).choose else 0
  have dj (n) {x} (hx : x ∈ RingHom.ker π) : j (d n x) = δ.dpow n (j x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.1
  have dp (n) {x} (hx : x ∈ RingHom.ker π) : π (d n x) = κ.dpow n (π x) := by
    rw [show d n x = _ from dite_eq_left hx]
    exact (ex n x hx).choose_spec.2
  have hp (x) (hx : x ∈ RingHom.ker π) : π x ∈ (⊥ : Ideal C) := RingHom.mem_ker.mp hx
  have hd {n x} (hn : n ≠ 0) (hx : x ∈ RingHom.ker π) : d n x ∈ RingHom.ker π :=
    RingHom.mem_ker.mpr ((dp _ hx).trans (Ideal.mem_bot.mp (κ.dpow_mem hn (hp x hx))))
  refine ⟨{ dpow := d
            dpow_null := fun h => dite_eq_right h
            dpow_zero := ?_
            dpow_one := ?_
            dpow_mem := hd
            dpow_add := ?_
            dpow_mul := ?_
            mul_dpow := ?_
            dpow_comp := ?_ }, ?_⟩
  · intro x hx
    apply he <;> rw [map_one]
    · rw [dj _ hx, δ.dpow_zero (hj x hx)]
    · rw [dp _ hx, κ.dpow_zero (hp x hx)]
  · intro x hx
    exact he _ _ ((dj _ hx).trans (δ.dpow_one (hj x hx)))
      ((dp _ hx).trans (κ.dpow_one (hp x hx)))
  · intro n x y hx hy
    apply he
    · simp only [dj _ (Ideal.add_mem _ hx hy), map_add, δ.dpow_add (hj x hx) (hj y hy),
        map_sum, map_mul, dj _ hx, dj _ hy]
    · simp only [dp _ (Ideal.add_mem _ hx hy), map_add, κ.dpow_add (hp x hx) (hp y hy),
        map_sum, map_mul, dp _ hx, dp _ hy]
  · intro n a x hx
    apply he
    · rw [dj _ (Ideal.mul_mem_left _ a hx), map_mul, δ.dpow_mul (hj x hx), map_mul, map_pow, dj _ hx]
    · rw [dp _ (Ideal.mul_mem_left _ a hx), map_mul, κ.dpow_mul (hp x hx), map_mul, map_pow, dp _ hx]
  · intro m n x hx
    apply he
    · rw [map_mul, dj _ hx, dj _ hx, δ.mul_dpow (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [map_mul, dp _ hx, dp _ hx, κ.mul_dpow (hp x hx), map_mul, map_natCast, dp _ hx]
  · intro m n x hn hx
    apply he
    · rw [dj _ (hd hn hx), dj _ hx, δ.dpow_comp hn (hj x hx), map_mul, map_natCast, dj _ hx]
    · rw [dp _ (hd hn hx), dp _ hx, κ.dpow_comp hn (hp x hx), map_mul, map_natCast, dp _ hx]
  · rw [DividedPowers.isDPMorphism_iff]
    exact ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => hj x hx), fun n _ x hx => (dj n hx).symm⟩

private theorem pairBound (ε : DividedPowers (RingHom.ker π))
    (he : ∀ x y, j x = j y → π x = π y → x = y)
    (hd : ε.IsDPMorphism δ j) (m n : ℕ+) (hb : ((m : ℕ) : B) • δ.pdFiltration n = ⊥) :
    ((m : ℕ) : P) • ε.pdFiltration n = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  apply Ideal.mem_bot.mpr
  apply he
  · rw [smul_eq_mul, map_mul, map_natCast, map_zero]
    apply Ideal.mem_bot.mp
    rw [← hb]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨j y, hd.map_pdFiltration_le n (Ideal.mem_map_of_mem _ hy), rfl⟩
  · rw [smul_eq_mul, map_mul, RingHom.mem_ker.mp (ε.pdFiltration_le_self n.ne_zero hy),
      mul_zero, map_zero]
end

section
variable {A : DividedPowerRing.{0}} (S : CrisBase A) (T : Thickening) (v : S.R →+* T.R)

/-- The pullback ring of the augmentation and the map on closed parts
gives a bounded thickening with the same divided power kernel. -/
private theorem changeClosed (hA : A.ideal = ⊥) (u : A →+* T.D.B)
    (hu : T.D.augmentation.toRingHom.comp u = v.comp (algebraMap A S.R)) :
    ∃ (D : Cris S) (i : D.B →+* T.D.B),
      D.B.dividedPowers.IsDPMorphism T.D.B.dividedPowers i ∧
      T.D.augmentation.toRingHom.comp i = v.comp D.augmentation.toRingHom ∧
      (∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y) ∧
      ∀ (C : Type) [CommRing C] (f : C →+* T.D.B) (g : C →+* S.R),
        T.D.augmentation.toRingHom.comp f = v.comp g →
        ∃ l : C →+* D.B, i.comp l = f ∧ D.augmentation.toRingHom.comp l = g := by
  let B := T.D.B
  let w := T.D.augmentation.toRingHom
  let P := (w.comp (RingHom.fst B S.R)).eqLocus (v.comp (RingHom.snd B S.R))
  let a := (u.prod (algebraMap A S.R)).codRestrict P (RingHom.congr_fun hu)
  let : Algebra A P := a.toAlgebra
  let j := (RingHom.fst B S.R).comp P.subtype
  let π : P →ₐ[A] S.R := { __ := (RingHom.snd B S.R).comp P.subtype, commutes' := fun _ => rfl }
  have hπ : Function.Surjective π := fun x => by
    obtain ⟨b, hb⟩ := T.D.surjective (v x)
    exact ⟨⟨(b, x), hb⟩, rfl⟩
  have he (x y : P) (hj : j x = j y) (hp : π x = π y) : x = y := Subtype.ext (Prod.ext hj hp)
  have hj (x : P) (hx : π x = 0) : j x ∈ B.ideal := by
    rw [show B.ideal = RingHom.ker w from T.D.ker_eq.symm]
    exact RingHom.mem_ker.mpr (x.property.trans ((congrArg v hx).trans (map_zero v)))
  have hs (b : B) (hb : b ∈ B.ideal) : ∃ x : P, j x = b ∧ π x = 0 := by
    have hw : w b = 0 := RingHom.mem_ker.mp (T.D.ker_eq.symm ▸ hb)
    exact ⟨⟨(b, 0), hw.trans (map_zero v).symm⟩, rfl, rfl⟩
  obtain ⟨δ, hd⟩ := pairPD B.dividedPowers j π.toRingHom he hj hs
  obtain ⟨m, n, hb⟩ := T.D.bounded
  let D : Cris S := {
    B := .of P _ δ
    compatible := botCompatible _ hA
    augmentation := π
    surjective := hπ
    ker_eq := rfl
    bounded := ⟨m, n, pairBound B.dividedPowers j π.toRingHom δ he hd m n hb⟩ }
  exact ⟨D, j, hd, RingHom.ext fun x => x.property, he, fun _ _ f g h =>
    ⟨(f.prod g).codRestrict P (RingHom.congr_fun h), rfl, rfl⟩⟩

private theorem pairMap {D : Cris S} {C : DividedPowerRing.{0}} (i : D.B →+* T.D.B)
    (hi : D.B.dividedPowers.IsDPMorphism T.D.B.dividedPowers i)
    (he : ∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y)
    (l : C →+* D.B) (hl : ∀ x ∈ C.ideal, D.augmentation (l x) = 0)
    (hd : C.dividedPowers.IsDPMorphism T.D.B.dividedPowers (i.comp l)) :
    C.dividedPowers.IsDPMorphism D.B.dividedPowers l := by
  have h (x : C) (hx : x ∈ C.ideal) : l x ∈ D.B.ideal :=
    D.ker_eq ▸ RingHom.mem_ker.mpr (hl x hx)
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x => h x), fun n hn x hx => he _ _ ?_ ?_⟩
  · exact (hi.dpow_comp _ (h x hx)).symm.trans (hd.dpow_comp _ hx)
  · exact (RingHom.mem_ker.mp (D.ker_eq.symm ▸ D.B.dividedPowers.dpow_mem hn (h x hx))).trans
      (hl _ (C.dividedPowers.dpow_mem hn hx)).symm
end

section
/-- A ring map of integral thickenings automatically preserves the base scalars. -/
@[expose] public def integralAlgHom {R S : Type} [CommRing R] [CommRing S] [Algebra Zpd R] [Algebra Zpd S]
    (f : R →+* S) : R →ₐ[Zpd] S where
  __ := f
  commutes' n := by
    have hh : f.comp (algebraMap Zpd R) = algebraMap Zpd S :=
      @Subsingleton.elim (ℤ →+* S) _ _ _
    exact RingHom.congr_fun hh n

/-- Localize the ambient ring at `b` and the closed ring at its augmentation.
The localized divided powers retain the same filtration bound. -/
private def loc (T : Thickening) (b : T.D.B) : Thickening := by
  let B := T.D.B
  let L := Localization.Away b
  let l := algebraMap B L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  let a := T.D.augmentation
  let aL : L →ₐ[Zpd] Localization.Away (a b) := IsLocalization.Away.mapₐ _ _ a b
  refine ⟨CommRingCat.of (Localization.Away (a b)), {
    B := .of L _ δ
    alg := inferInstanceAs (Algebra Zpd (Localization.Away b))
    compatible := botCompatible _ rfl
    augmentation := @integralAlgHom L _ _ _ (inferInstanceAs (Algebra Zpd (Localization.Away b)))
      (integralCrisBase (CommRingCat.of (Localization.Away (a b)))).alg aL.toRingHom
    surjective := ?_
    ker_eq := ?_
    bounded := ?_ }⟩
  · have hh : Function.Surjective aL := IsLocalization.Away.mapₐ_surjective_of_surjective (Aₚ := L)
      (Bₚ := Localization.Away (a b)) b T.D.surjective
    exact hh
  · have he := IsLocalization.ker_map (S := L) (Localization.Away (a b)) a.toRingHom
      (Submonoid.map_powers a.toRingHom b)
    exact he.trans (congrArg (Ideal.map l) T.D.ker_eq)
  · obtain ⟨m, n, hb⟩ := T.D.bounded
    have hd := B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
    refine ⟨m, n, ?_⟩
    have he := hd.map_pdFiltration_eq rfl n
    rw [← he, ← map_natCast l, ← Ideal.map_pointwise_smul, hb, Ideal.map_bot]

private def locMap (T : Thickening) (b : T.D.B) : Thickening.Hom T (loc T b) where
  base := CommRingCat.ofHom (algebraMap (integralCrisBase T.R).R (Localization.Away (T.D.augmentation b)))
  ring := integralAlgHom (algebraMap T.D.B (Localization.Away b))
  pd := T.D.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  aug x := by
    let a := T.D.augmentation
    exact IsLocalization.map_eq (S := Localization.Away b)
      (Q := Localization.Away (a b)) (g := a.toRingHom)
      (M := .powers b) (T := .powers (a b))
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, (map_pow a.toRingHom b n).symm⟩) x

/-- The ambient ring map determines the closed map by surjectivity of the augmentation. -/
public theorem thickening_hom_ext {T U : Thickening} {f g : Thickening.Hom T U}
    (e : ∀ x, f.ring x = g.ring x) : f = g := by
  refine Thickening.Hom.ext ?_ (AlgHom.ext e)
  ext y
  obtain ⟨x, rfl⟩ := T.D.surjective y
  exact (f.aug x).symm.trans ((congrArg U.D.augmentation (e x)).trans (g.aug x))

private theorem locEpi (T : Thickening) (b : T.D.B) : Epi (show T ⟶ loc T b from locMap T b) where
  left_cancellation {U} f g h := by
    apply thickening_hom_ext
    have he : (Thickening.Hom.ring f).toRingHom = (Thickening.Hom.ring g).toRingHom := by
      apply IsLocalization.ringHom_ext (.powers b) (S := Localization.Away b)
      exact congrArg (fun k : Thickening.Hom T U => k.ring.toRingHom) h
    exact RingHom.congr_fun he

private theorem locFactor {T U : Thickening} (f : Thickening.Hom T U)
    (b : T.D.B) (h : IsUnit (f.ring b)) : ∃ g : loc T b ⟶ U, (show T ⟶ _ from locMap T b) ≫ g = f := by
  let a := T.D.augmentation
  let l := algebraMap T.D.B (Localization.Away b)
  let r : Localization.Away b →+* U.D.B :=
    IsLocalization.Away.lift b (g := f.ring.toRingHom) h
  have hr : r.comp l = f.ring.toRingHom :=
    RingHom.ext (IsLocalization.Away.lift_eq b (g := f.ring.toRingHom) h)
  have hu : IsUnit (f.base.hom (a b)) := f.aug b ▸ h.map U.D.augmentation
  let v : Localization.Away (a b) →+* U.R :=
    IsLocalization.Away.lift (a b) (g := f.base.hom) hu
  have hd : (loc T b).D.B.dividedPowers.IsDPMorphism U.D.B.dividedPowers r := by
    apply (DividedPowers.isDPMorphism_mapOfIsLocalization_iff T.D.B.dividedPowers
      (.powers b) (Localization.Away b) _ r).mpr
    exact hr.symm ▸ f.pd
  have hc : U.D.augmentation.toRingHom.comp r =
      v.comp (loc T b).D.augmentation.toRingHom := by
    apply IsLocalization.ringHom_ext (.powers b)
    ext x
    exact (congrArg U.D.augmentation (RingHom.congr_fun hr x)).trans ((f.aug x).trans
      ((IsLocalization.Away.lift_eq (S := Localization.Away (a b)) (g := f.base.hom)
        (a b) hu (a x)).symm.trans (congrArg v ((locMap T b).aug x).symm)))
  exact ⟨(show Thickening.Hom (loc T b) U from ⟨CommRingCat.ofHom v, integralAlgHom r, hd,
    RingHom.congr_fun hc⟩), thickening_hom_ext (RingHom.congr_fun hr)⟩

variable (X : SmSch)
local notation "Pts" => Functor.Elements (crystallinePoints.obj X)
local notation "Sml" => GlobalCris.Object (integralSituation X.obj)

private def pointRings : Pts ⥤ CommRingCat.{0} where
  obj t := CommRingCat.of t.obj.D.B
  map f := CommRingCat.ofHom f.hom.ring.toRingHom

private def locPt (t : Pts) (a : t.obj.D.B) : Pts :=
  (crystallinePoints.obj X).elementsMk (loc t.obj a) (Spec.map (locMap t.obj a).base ≫ t.val)

private def locPtMap (t : Pts) (a : t.obj.D.B) : t ⟶ locPt X t a :=
  ⟨locMap t.obj a, rfl⟩

private def principalPoints : PrincipalOpens (pointRings X) where
  obj := locPt X
  res := locPtMap X
  away t a := by
    let b : t.obj.D.B := a
    change @IsLocalization.Away t.obj.D.B _ b (Localization.Away b) _
      (algebraMap t.obj.D.B (Localization.Away b)).toAlgebra
    rw [toAlgebra_algebraMap]
    infer_instance
  epi t a := by
    constructor
    intro c f g h
    apply Functor.Elements.Hom.ext
    have := locEpi t.obj a
    exact (cancel_epi (show t.obj ⟶ _ from locMap t.obj a)).mp
      (congrArg (fun k : t ⟶ c => k.hom) h)
  factor {t u} f a h := by
    obtain ⟨g, hg⟩ := locFactor f.hom a h
    refine ⟨⟨g, ?_⟩, Functor.Elements.Hom.ext hg⟩
    exact (ConcreteCategory.congr_hom ((crystallinePoints.obj X).map_comp
      (show t.obj ⟶ _ from locMap t.obj a) g).symm t.val).trans
        ((congrArg (fun k => (crystallinePoints.obj X).map k t.val) hg).trans f.map_val)

/-- Forget the base open of a GB chart, retaining its PD thickening over the integers. -/
@[expose] public def chartThickening (t : Sml) : Thickening where
  R := CommRingCat.of t.chart.base.R
  D := {
    B := t.D.B
    alg := inferInstanceAs (Algebra ℤ t.D.B)
    compatible := botCompatible _ rfl
    augmentation := @integralAlgHom _ _ _ _ (inferInstanceAs (Algebra ℤ t.D.B))
      (integralCrisBase (CommRingCat.of t.chart.base.R)).alg t.D.augmentation.toRingHom
    surjective := t.D.surjective
    ker_eq := t.D.ker_eq
    bounded := t.D.bounded }

/-- A chart gives a point of `X` on its closed affine scheme. Restricting
the base scalars to the integers leaves the ambient ring unchanged. -/
@[expose] public def smallPoints : (Sml)ᵒᵖ ⥤ Pts where
  obj t := (crystallinePoints.obj X).elementsMk (chartThickening X t.unop) t.unop.chart.U.2.fromSpec
  map {s t} f := ⟨(show Thickening.Hom (chartThickening X s.unop) (chartThickening X t.unop) from
    ⟨X.obj.presheaf.map (homOfLE f.unop.openLE).op, integralAlgHom f.unop.ring, f.unop.pd, f.unop.aug_comm⟩),
      s.unop.chart.U.2.map_fromSpec t.unop.chart.U.2 _⟩
  map_id _ := Functor.Elements.Hom.ext (thickening_hom_ext fun _ => rfl)
  map_comp _ _ := Functor.Elements.Hom.ext (thickening_hom_ext fun _ => rfl)

/-- A prime contains the augmentation ideal. Indeed, a sufficiently high
factorial kills the divided power of each element of that ideal. -/
private theorem closedSurjective (T : Thickening) :
    Function.Surjective (PrimeSpectrum.comap T.D.augmentation.toRingHom) := by
  intro q
  change q ∈ Set.range _
  rw [range_comap_of_surjective _ _ T.D.surjective]
  intro x hx
  have hx' : x ∈ T.D.B.ideal := T.D.ker_eq ▸ hx
  obtain ⟨m, n, h⟩ := T.D.bounded
  let r := max (m : ℕ) (n : ℕ)
  have hd : T.D.B.dividedPowers.dpow r x ∈ T.D.B.dividedPowers.pdFiltration n :=
    T.D.B.dividedPowers.pdFiltration_antitone (show n.val ≤ r from le_max_right _ _)
      (T.D.B.dividedPowers.dpow_mem_pdFiltration hx')
  obtain ⟨d, he⟩ := Nat.dvd_factorial m.pos (show (m : ℕ) ≤ r from le_max_left _ _)
  have hz : ((m : ℕ) : T.D.B) * T.D.B.dividedPowers.dpow r x = 0 := by
    apply Ideal.mem_bot.mp
    rw [← h]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hd, rfl⟩
  apply q.isPrime.mem_of_pow_mem r
  rw [← T.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx', he, Nat.cast_mul,
    mul_comm _ (d : T.D.B), mul_assoc, hz, mul_zero]
  exact q.asIdeal.zero_mem

private theorem refineCharts {H : GlobalCris.Situation.{0}} {J : Type} [Finite J]
    (s : J → GlobalCris.Object H) (x : H.X) (hx : ∀ j, x ∈ (s j).chart.U.1) :
    ∃ c : GlobalCris.Chart H, x ∈ c.U.1 ∧ ∀ j, c.U.1 ≤ (s j).chart.U.1 ∧
      c.V.1 ≤ (s j).chart.V.1 := by
  let V := ⋂ j, ((s j).chart.V.1 : Set H.S.scheme)
  have hV : IsOpen V := isOpen_iInter_of_finite fun j => (s j).chart.V.1.isOpen
  have hv : H.f x ∈ V := Set.mem_iInter.mpr fun j => (s j).chart.over (hx j)
  obtain ⟨_, ⟨W, hw, rfl⟩, hxw, hwv⟩ := H.S.scheme.isBasis_affineOpens.exists_subset_of_mem_open hv hV
  let U := ⋂ j, ((s j).chart.U.1 : Set H.X)
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => (s j).chart.U.1.isOpen
  have hu : x ∈ U ∩ (H.f ⁻¹ᵁ W : Set H.X) := ⟨Set.mem_iInter.mpr hx, hxw⟩
  obtain ⟨_, ⟨Y, hy, rfl⟩, hxy, hyu⟩ := H.X.isBasis_affineOpens.exists_subset_of_mem_open
    hu (hU.inter (H.f ⁻¹ᵁ W).isOpen)
  exact ⟨⟨⟨W, hw⟩, ⟨Y, hy⟩, fun _ h => (hyu h).2⟩, hxy, fun j =>
    ⟨fun _ h => Set.mem_iInter.mp (hyu h).1 j, fun _ h => Set.mem_iInter.mp (hwv h) j⟩⟩

private theorem liftToOpen {Y : Scheme.{0}} (U : Y.affineOpens) (R : CommRingCat.{0})
    (f : Spec R ⟶ Y) (hf : ∀ x, f x ∈ U.1) :
    ∃ g : Γ(Y, U.1) ⟶ R, Spec.map g ≫ U.2.fromSpec = f := by
  have h : Set.range f ⊆ Set.range U.2.fromSpec := by
    rw [U.2.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact hf x
  have := U.2.isOpenImmersion_fromSpec
  obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ h)
  exact ⟨g, (congrArg (· ≫ U.2.fromSpec) hg).trans (IsOpenImmersion.lift_fac _ _ h)⟩

private theorem baseUnique (c : GlobalCris.Chart (integralSituation X.obj))
    {R : Type} [CommRing R] (f g : c.A →+* R) : f = g := by
  have := c.V.2.isOpenImmersion_fromSpec
  have he : CommRingCat.ofHom f = CommRingCat.ofHom g := by
    apply Spec.map_injective
    apply (cancel_mono c.V.2.fromSpec).mp
    exact specZIsTerminal.hom_ext _ _
  exact congrArg CommRingCat.Hom.hom he

private theorem pointRange {b : Pts} {T : Sml} (f : (smallPoints X).obj (op T) ⟶ b)
    (q : Spec b.obj.R) : (show Spec b.obj.R ⟶ X.obj from b.val) q ∈ T.chart.U.1 := by
  have he : Spec.map f.hom.base ≫ T.chart.U.2.fromSpec = b.val := f.map_val
  rw [← he]
  change T.chart.U.2.fromSpec _ ∈ (T.chart.U.1 : Set (integralSituation X.obj).X)
  rw [← T.chart.U.2.range_fromSpec]
  exact Set.mem_range_self _

/-- On a principal neighbourhood of the chosen prime, the closed point map
lands in an affine open refining all the given charts. -/
private theorem shrinkPoint (b : Pts) (q : PrimeSpectrum b.obj.D.B)
    (J : Type) [Finite J] (s : J → (Sml)ᵒᵖ) (f : ∀ j, (smallPoints X).obj (s j) ⟶ b) :
    ∃ a : b.obj.D.B, a ∉ q.asIdeal ∧
      ∃ c : GlobalCris.Chart (integralSituation X.obj),
        (∀ j, c.U.1 ≤ (s j).unop.chart.U.1 ∧ c.V.1 ≤ (s j).unop.chart.V.1) ∧
        ∀ x, (show Spec (loc b.obj a).R ⟶ X.obj from (locPt X b a).val) x ∈ c.U.1 := by
  obtain ⟨p, rfl⟩ := closedSurjective b.obj q
  let g : Spec b.obj.R ⟶ X.obj := b.val
  obtain ⟨c, hc, hs⟩ := refineCharts (H := integralSituation X.obj)
    (fun j => (s j).unop) (g p) (fun j => pointRange X (f j) p)
  let V := g ⁻¹ᵁ c.U.1
  have hv : p ∈ (V : Set (Spec b.obj.R)) := hc
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, hrV⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := b.obj.R)).exists_subset_of_mem_open hv V.isOpen
  obtain ⟨a, rfl⟩ := b.obj.D.surjective r
  refine ⟨a, hr, c, hs, fun x => hrV ?_⟩
  let w := b.obj.D.augmentation a
  change PrimeSpectrum.comap (algebraMap _ (Localization.Away w)) x ∈
    (PrimeSpectrum.basicOpen w : Set (PrimeSpectrum (integralCrisBase b.obj.R).R))
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away w) w]
  exact Set.mem_range_self _

/-- The ambient spectrum maps into the base open because the closed
spectrum maps there and covers all its points. -/
private theorem baseMap (b : Pts) (c : GlobalCris.Chart (integralSituation X.obj))
    (hc : ∀ x, (show Spec b.obj.R ⟶ X.obj from b.val) x ∈ c.U.1) :
    Nonempty (c.A →+* b.obj.D.B) := by
  let g := specZIsTerminal.from (Spec (CommRingCat.of b.obj.D.B))
  have hv : ∀ x, g x ∈ c.V.1 := by
    intro x
    obtain ⟨p, rfl⟩ := closedSurjective b.obj x
    have he : Spec.map (CommRingCat.ofHom b.obj.D.augmentation.toRingHom) ≫ g =
        (show Spec b.obj.R ⟶ X.obj from b.val) ≫ (integralSituation X.obj).f :=
      specZIsTerminal.hom_ext _ _
    have hx := congrArg (fun l : Spec b.obj.R ⟶ _ => l p) he
    exact (congrArg (fun y => y ∈ c.V.1) hx).mpr (c.over (hc p))
  obtain ⟨u, _⟩ := liftToOpen c.V _ g hv
  exact ⟨u.hom⟩

private theorem chartRestriction {c : GlobalCris.Chart (integralSituation X.obj)}
    {t : Sml} (h : c.U.1 ≤ t.chart.U.1)
    (b : Pts) (v : Γ((integralSituation X.obj).X, c.U.1) ⟶ b.obj.R)
    (hv : Spec.map v ≫ c.U.2.fromSpec = b.val)
    (f : (smallPoints X).obj (op t) ⟶ b) :
    (integralSituation X.obj).X.presheaf.map (homOfLE h).op ≫ v = f.hom.base := by
  have := t.chart.U.2.isOpenImmersion_fromSpec
  apply Spec.map_injective
  apply (cancel_mono t.chart.U.2.fromSpec).mp
  erw [Spec.map_comp, Category.assoc]
  exact (congrArg (Spec.map v ≫ ·) (t.chart.U.2.map_fromSpec c.U.2 _)).trans
    (hv.trans f.map_val.symm)

/-- Map to the ring of pairs using the given ambient map and the ordinary
restriction of sections on the closed part. -/
private theorem chartFactor {c : GlobalCris.Chart (integralSituation X.obj)}
    {t : Sml} (h : c.U.1 ≤ t.chart.U.1) (k : c.V.1 ≤ t.chart.V.1)
    (b : Pts) (v : Γ((integralSituation X.obj).X, c.U.1) ⟶ b.obj.R)
    (hv : Spec.map v ≫ c.U.2.fromSpec = b.val)
    (D : Cris c.base) (i : D.B →+* b.obj.D.B)
    (hi : D.B.dividedPowers.IsDPMorphism b.obj.D.B.dividedPowers i)
    (he : ∀ x y, i x = i y → D.augmentation x = D.augmentation y → x = y)
    (lift : ∀ (C : Type) [CommRing C] (f : C →+* b.obj.D.B) (g : C →+* c.base.R),
        b.obj.D.augmentation.toRingHom.comp f = v.hom.comp g →
        ∃ l : C →+* D.B, i.comp l = f ∧ D.augmentation.toRingHom.comp l = g)
    (f : (smallPoints X).obj (op t) ⟶ b) :
    ∃ l : GlobalCris.Hom (GlobalCris.Object.mk c D) t, i.comp l.ring = f.hom.ring.toRingHom := by
  let u := (integralSituation X.obj).X.presheaf.map (homOfLE h).op
  let g := u.hom.comp t.D.augmentation.toRingHom
  have hg : b.obj.D.augmentation.toRingHom.comp f.hom.ring.toRingHom = v.hom.comp g := by
    apply RingHom.ext
    intro x
    exact (f.hom.aug x).trans
      (ConcreteCategory.congr_hom (chartRestriction X h b v hv f).symm (t.D.augmentation x))
  obtain ⟨l, hl, hl'⟩ := lift t.D.B f.hom.ring.toRingHom g hg
  have hd : t.D.B.dividedPowers.IsDPMorphism D.B.dividedPowers l := by
    apply pairMap c.base b.obj (D := D) i hi he l
    · intro x hx
      have hz : t.D.augmentation x = 0 := RingHom.mem_ker.mp (t.D.ker_eq.symm ▸ hx)
      exact (RingHom.congr_fun hl' x).trans ((congrArg u.hom hz).trans (map_zero _))
    · rw [hl]
      exact f.hom.pd
  let r := (integralSituation X.obj).S.scheme.presheaf.map (homOfLE k).op
  have hr := baseUnique X t.chart (l.comp (algebraMap t.chart.A t.D.B))
    ((algebraMap c.A D.B).comp r.hom)
  exact ⟨⟨k, h, l, hd, RingHom.congr_fun hr, RingHom.congr_fun hl'⟩, hl⟩

private theorem chartMono {T : Sml} {b : Pts} (w : (smallPoints X).obj (op T) ⟶ b)
    (he : ∀ x y, w.hom.ring x = w.hom.ring y → T.D.augmentation x = T.D.augmentation y → x = y)
    (u : (Sml)ᵒᵖ) (g h : u ⟶ op T)
    (hh : (smallPoints X).map g ≫ w = (smallPoints X).map h ≫ w) : g = h := by
  apply Quiver.Hom.unop_inj
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  apply he
  · exact congrArg (fun l : (smallPoints X).obj u ⟶ b => l.hom.ring x) hh
  · exact (g.unop.aug_comm x).trans (h.unop.aug_comm x).symm

private theorem overChart (p : Pts) (c : GlobalCris.Chart (integralSituation X.obj))
    (hr : ∀ x, (show Spec p.obj.R ⟶ X.obj from p.val) x ∈ c.U.1) :
    ∃ (t : (Sml)ᵒᵖ) (w : (smallPoints X).obj t ⟶ p),
      t.unop.chart.U.1 = c.U.1 ∧
      (∀ (s : (Sml)ᵒᵖ), c.U.1 ≤ s.unop.chart.U.1 → c.V.1 ≤ s.unop.chart.V.1 →
        ∀ f : (smallPoints X).obj s ⟶ p, ∃ g : s ⟶ t, (smallPoints X).map g ≫ w = f) ∧
      ∀ (u : (Sml)ᵒᵖ) (g h : u ⟶ t),
        (smallPoints X).map g ≫ w = (smallPoints X).map h ≫ w → g = h := by
  obtain ⟨v, hv⟩ := liftToOpen c.U p.obj.R p.val hr
  obtain ⟨u⟩ := baseMap X p c hr
  have hA : c.A.ideal = ⊥ := SheafOfModules.Submodule.bot_obj _ _
  obtain ⟨D, i, hi, hw, he, hl⟩ := changeClosed c.base p.obj v.hom hA u
    (baseUnique X c _ _)
  let T := GlobalCris.Object.mk c D
  let w : (smallPoints X).obj (op T) ⟶ p := ⟨(show Thickening.Hom (chartThickening X T) p.obj from
    ⟨v, integralAlgHom i, hi, RingHom.congr_fun hw⟩), hv⟩

  refine ⟨op T, w, rfl, ?_, chartMono X w he⟩
  intro s h k f
  obtain ⟨l, h⟩ := chartFactor X h k p v hv D i hi he hl f
  exact ⟨Quiver.Hom.op (show T ⟶ s.unop from l),
    Functor.Elements.Hom.ext (thickening_hom_ext (RingHom.congr_fun h))⟩

private theorem liftsPoints : (principalPoints X).Lifts (smallPoints X) := by
  intro b q J _ s f
  obtain ⟨a, ha, c, hc, hr⟩ := shrinkPoint X b q J s f
  obtain ⟨t, w, -, hw, hm⟩ := overChart X (locPt X b a) c hr
  exact ⟨a, ha, t, w, fun j => hw _ (hc j).1 (hc j).2 (f j ≫ locPtMap X b a), hm⟩

end
end AffineCharts

/-! ## Separation at principal germs from separation on smooth targets -/

section Detection

private def smoothOpen (X : SmSch) (U : X.obj.Opens) : SmSch :=
  ⟨U, by
    have hX : Smooth (specZIsTerminal.from X.obj) := X.property
    change Smooth (specZIsTerminal.from _)
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (U.ι ≫ specZIsTerminal.from X.obj)]
    infer_instance⟩

private theorem unit_of_closed_range {T : Thickening} (a : T.D.B)
    (h : ∀ p : PrimeSpectrum T.R, T.D.augmentation a ∉ p.asIdeal) : IsUnit a := by
  by_contra hn
  obtain ⟨m,hm,ha⟩ := exists_max_ideal_of_mem_nonunits hn
  obtain ⟨p,hp⟩ := closedSurjective T ⟨m,hm.isPrime⟩
  exact h p (show a ∈ (PrimeSpectrum.comap T.D.augmentation.toRingHom p).asIdeal by rw [hp]; exact ha)

private theorem empty_zero (I : Thickening ⥤ ModOne) (hd : SeparatedResolution.Detects I)
    (T : Thickening) (he : (0 : T.D.B) = 1) (x : I.obj T) : x = 0 := by
  let U : integralPoint.obj.Opens := ⊥
  have h0 : (0 : T.R) = 1 := (map_zero T.D.augmentation).symm.trans
    ((congrArg T.D.augmentation he).trans (map_one _))
  have : IsEmpty (Spec T.R) :=
    (PrimeSpectrum.isEmpty_iff_subsingleton (R := T.R)).mpr (subsingleton_of_zero_eq_one h0)
  let g : Spec T.R ⟶ integralPoint.obj := specZIsTerminal.from _
  let r := IsOpenImmersion.lift U.ι g (by rintro _ ⟨p, rfl⟩; exact isEmptyElim p)
  exact hd T (smoothOpen integralPoint U) r x (fun p => False.elim (show False from p.2))

/-- A two-open cover is pulled back from the cover of the smooth line by
`D(t)` and `D(1-t)`. The PD ideal lies in every prime. -/
private theorem pair_zero (I : Thickening ⥤ ModOne) (hd : SeparatedResolution.Detects I)
    (T : Thickening) (a b : T.D.B) (hab : IsCoprime a b) (x : I.obj T)
    (hz : ∀ (S : Thickening) (f : T ⟶ S),
      IsUnit (f.ring a) ∨ IsUnit (f.ring b) → I.map f x = 0) : x = 0 := by
  obtain ⟨u,v,h⟩ := hab
  let A := CommRingCat.of (Polynomial ℤ)
  have hs : Descent.smoothSchemes (Spec A) := by
    change Smooth (specZIsTerminal.from _)
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from (Spec A))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))),
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℤ (Polynomial ℤ) from ⟨inferInstance,
      inferInstance⟩)
  let X : SmSch := ⟨Spec A,hs⟩
  let t := Polynomial.X (R := ℤ)
  let e : A ⟶ T.R := CommRingCat.ofHom (Polynomial.aeval (T.D.augmentation (u*a))).toRingHom
  have et : e.hom t = T.D.augmentation (u*a) :=
    Polynomial.aeval_X (T.D.augmentation (u*a))
  have es : e.hom (1 - t) = T.D.augmentation (v*b) := by
    rw [map_sub, map_one, et, ← sub_eq_iff_eq_add'.mpr h.symm, map_sub, map_one]
    rfl
  apply hd T X (Spec.map e) x
  intro p
  have hp : ∃ z : A, z ∉ (show PrimeSpectrum A from p).asIdeal ∧
      (e.hom z = T.D.augmentation (u*a) ∨ e.hom z = T.D.augmentation (v*b)) := by
    by_cases ht : t ∈ (show PrimeSpectrum A from p).asIdeal
    · refine ⟨1-t, fun he => ?_, Or.inr es⟩
      exact p.isPrime.one_notMem (by simpa only [sub_add_cancel] using p.asIdeal.add_mem he ht)
    · exact ⟨t,ht,Or.inl et⟩
  obtain ⟨z,hz',he⟩ := hp
  let U : X.obj.Opens := PrimeSpectrum.basicOpen z
  refine ⟨smoothOpen X U, ObjectProperty.homMk U.ι, inferInstanceAs (IsOpenImmersion U.ι),
    (U.range_ι.symm ▸ (show p ∈ (U : Set X.obj) from hz')), ?_⟩
  intro S f r hr
  apply hz
  have aux (w : T.D.B) (hw : e.hom z = T.D.augmentation w) : IsUnit (f.ring w) := by
    apply unit_of_closed_range
    intro q
    rw [f.aug, ← hw]
    have hm : (Spec.map f.base ≫ Spec.map e) q ∈ (U : Set X.obj) := by
      rw [← hr, ← U.range_ι]
      exact Set.mem_range_self _
    exact hm
  rcases he with he | he
  · exact Or.inl (isUnit_of_dvd_unit (map_dvd f.ring (dvd_mul_left a u)) (aux _ he))
  · exact Or.inr (isUnit_of_dvd_unit (map_dvd f.ring (dvd_mul_left b v)) (aux _ he))

private theorem detect_principal (I : Thickening ⥤ ModOne) (hd : SeparatedResolution.Detects I)
    (T : Thickening) (x : I.obj T) (h : ∀ q : PrimeSpectrum T.D.B,
      ∃ a, a ∉ q.asIdeal ∧ I.map (show T ⟶ loc T a from locMap T a) x = 0) : x = 0 := by
  let good (a : T.D.B) := ∀ (S : Thickening) (f : T ⟶ S), IsUnit (f.ring a) → I.map f x = 0
  let J : Ideal T.D.B :=
    { carrier := {a | good a}
      zero_mem' := by
        intro S f e
        rw [map_zero, isUnit_zero_iff] at e
        exact empty_zero I hd S e _
      add_mem' := by
        intro a b ha hb S f e
        rw [map_add] at e
        have hcop : IsCoprime (f.ring a) (f.ring b) := by
          obtain ⟨u, hu⟩ := e
          exact ⟨↑u⁻¹, ↑u⁻¹, by rw [← mul_add, ← hu, u.inv_mul]⟩
        apply pair_zero I hd S _ _ hcop
        intro U g hg
        rw [← ConcreteCategory.comp_apply, ← I.map_comp]
        exact hg.elim (ha U (f ≫ g)) (hb U (f ≫ g))
      smul_mem' := by
        intro c a ha S f e
        rw [smul_eq_mul, map_mul] at e
        exact ha S f (IsUnit.mul_iff.mp e).2 }
  have ht : J = ⊤ := by
    by_contra hj
    obtain ⟨m,hm,hjm⟩ := Ideal.exists_le_maximal J hj
    obtain ⟨a,ha,he⟩ := h ⟨m,hm.isPrime⟩
    apply ha
    apply hjm
    intro S f e
    obtain ⟨g,rfl⟩ := locFactor f a e
    rw [I.map_comp, ConcreteCategory.comp_apply, he, map_zero]
  have hone : (1 : T.D.B) ∈ J := ht ▸ Submodule.mem_top
  have hx := hone T (𝟙 _) (by rw [map_one]; exact isUnit_one)
  rw [I.map_id] at hx
  exact hx

end Detection

open PointResolution

/-- One separated resolution for all small sites. -/
public def sharedResolution : InjectiveResolution (Thickening.structureModules ⋙ liftModules) :=
  SeparatedResolution.exists_resolution.choose

/-- Sections of each term can be tested over any open cover of a smooth target. -/
public theorem sharedResolution_detects (n : ℕ) :
    SeparatedResolution.Detects (sharedResolution.cocomplex.X n) :=
  SeparatedResolution.exists_resolution.choose_spec n

/-- Compatible families on all thickenings with values in the shared resolution. -/
@[expose] public def sharedComplex : SmSchᵒᵖ ⥤ CochainComplex ModOne ℕ :=
  crystallinePoints.op ⋙ diagram sharedResolution.cocomplex

/-- The descent of the identity between injective resolutions on thickenings
commutes with postcomposition on points, before passing to the derived category. -/
public def compareBig : pdComplex ⟶ sharedComplex where
  app x := ((values (crystallinePoints.op.obj x).unop).mapHomologicalComplex upN).map
    (pdResolution.homotopyEquiv sharedResolution).hom
  naturality _ _ f := ((NatTrans.mapHomologicalComplex
    (pull _ (crystallinePoints.op.map f).unop) upN).naturality
      (pdResolution.homotopyEquiv sharedResolution).hom).symm

local notation "term(" n ")" => sharedResolution.cocomplex.X n

section CommonResolution

variable (X : SmSch)

/-- On each scheme the change of resolution is a homotopy equivalence. -/
public theorem compareBig_quasiIso : QuasiIso (compareBig.app (op X)) :=
  ((values pts(X)).mapHomotopyEquiv (pdResolution.homotopyEquiv sharedResolution)).quasiIso_hom

local notation "big(" X ")" => Functor.Elements.π pts(X)

/-- The terms of the same resolution restrict to injectives on the GB charts.
The comparison on their limits is restriction itself. -/
public theorem small_restriction (n : ℕ) :
    Injective (smallPoints X ⋙ big(X) ⋙ term(n)) ∧
    IsIso (limit.pre (big(X) ⋙ term(n)) (smallPoints X)) := by
  have : Injective (term(n)) := sharedResolution.injective n
  have := projection_injective pts(X) term(n)
  apply separatedRestriction (principalPoints X) _ (liftsPoints X)
  intro b x h
  exact detect_principal term(n) (sharedResolution_detects n) b.obj x h

/-- The common resolution on the affine basis of the small crystalline site.
Its augmentation is the restriction of the augmentation on thickenings. -/
@[expose] public def smallResolution : InjectiveResolution (crystallinePresheaf X.obj) := by
  let W := (Functor.whiskeringLeft _ _ ModOne).obj (smallPoints X ⋙ big(X))
  exact (show InjectiveResolution (W.obj (Thickening.structureModules ⋙ liftModules)) from
    { cocomplex := (W.mapHomologicalComplex upN).obj sharedResolution.cocomplex
      injective := fun n => (small_restriction X n).1
      ι := (HomologicalComplex.singleMapHomologicalComplex W upN 0).inv.app _ ≫
        (W.mapHomologicalComplex upN).map sharedResolution.ι })

/-- The complex of compatible families on the small charts. -/
@[expose] public def smallComplex : CochainComplex ModOne ℕ :=
  (lim.mapHomologicalComplex upN).obj (smallResolution X).cocomplex

/-- Restrict a compatible family to the affine opens, degree by degree. -/
public def restrictSmall : sharedComplex.obj (op X) ≅ smallComplex X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => @asIso _ _ _ _ _ (small_restriction X n).2)
    (fun n m _ => (limit.map_pre
      (Functor.whiskerLeft big(X) (sharedResolution.cocomplex.d n m)) (smallPoints X)).symm)

/-- Evaluation on one small chart of the chosen resolution. -/
@[expose] public def smallEval (n : ℕ) (s : small(X)) :
    (smallComplex X).X n ⟶ (term(n)).obj (chartThickening X s) :=
  limit.π (smallPoints X ⋙ big(X) ⋙ term(n)) (op s)

/-- Restriction on the common resolution is the literal evaluation at the
thickening of the open, with the given inclusion of its closed part. -/
public theorem restrictSmall_eval (n : ℕ) (s : small(X)) :
    (restrictSmall X).hom.f n ≫ smallEval X n s =
      PointResolution.ev pts(X) term(n) (chartThickening X s) s.chart.U.2.fromSpec :=
  limit.pre_π (big(X) ⋙ term(n)) (smallPoints X) (op s)

end CommonResolution

/-! On the site of affine charts, evaluation of the resolution of a crystal is
exact by GB §6. Consequently its underlying presheaf resolution computes the
same derived limit. -/

section
attribute [local instance] hasSheafify_crystalline enoughInjectives_crystalline
variable (X : Scheme.{0})
private theorem evalResolution (I : InjectiveResolution (crystallineSheaf X)) :
    let G := sheafToPresheaf (GlobalCris.zariski (integralSituation X)) ModOne
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
  intro G
  let H := integralSituation X
  let F := GlobalCris.structureCrystal H
  have e : ∃ e : ∀ T, (crystallineSheaf X).obj.obj (op T) ≃+
      ((GlobalCris.coefficients H).obj F).obj (op T),
      ∀ T T' (f : T ⟶ T') m,
        e T ((crystallineSheaf X).obj.map f.op m) =
          ((GlobalCris.coefficients H).obj F).map f.op (e T' m) := by
    rw [GlobalCris.coefficients_structureCrystal]
    exact ⟨fun _ => AddEquiv.ulift, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ := e
  exact (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun t =>
    GlobalCris.crystal_resolution_sections F (crystallineSheaf X) e he I t.unop

/-- After taking the limit, changing resolutions is a homotopy equivalence. -/
private def changeResolution {B : Type 1} [Category.{0} B] {G : B ⥤ ModOne}
    (I J : InjectiveResolution G) :
    (extQ).obj ((lim.mapHomologicalComplex upN).obj I.cocomplex) ≅
      (extQ).obj ((lim.mapHomologicalComplex upN).obj J.cocomplex) := by
  let k := (lim : (B ⥤ ModOne) ⥤ ModOne).mapHomotopyEquiv (I.homotopyEquiv J)
  have : IsIso ((extQ).map k.hom) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff k.hom _).mpr k.quasiIso_hom)
  exact asIso ((extQ).map k.hom)

/-- Compute the small-site derived sections by comparing two resolutions of
the very same presheaf, via the descent of its identity. -/
private def sheafComparison (R : InjectiveResolution (crystallinePresheaf X)) :
    (extQ).obj ((lim.mapHomologicalComplex upN).obj R.cocomplex) ≅
      (inc).obj (crystallineModules X) := by
  let J := GlobalCris.zariski (integralSituation X)
  let G := sheafToPresheaf J ModOne
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction J ModOne)
  let I := InjectiveResolution.of (crystallineSheaf X)
  have : QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := evalResolution X I
  let K : InjectiveResolution (G.obj (crystallineSheaf X)) :=
    { cocomplex := (G.mapHomologicalComplex upN).obj I.cocomplex
      injective := fun n => G.injective_obj_of_injective (I.injective n)
      ι := (HomologicalComplex.singleMapHomologicalComplex G upN 0).inv.app (crystallineSheaf X) ≫
        (G.mapHomologicalComplex upN).map I.ι }

  exact changeResolution R K ≪≫ DerivedCategory.Q.mapIso
    (HomologicalComplex.mapExtendIso (G ⋙ lim) I.cocomplex ComplexShape.embeddingUpNat).symm ≪≫
      I.toRightDerivedIso (G ⋙ lim)

end

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The small-site model computes
derived sections of the structure sheaf for the topology of GB §6.1. -/
public def smallSiteIso (X : SmSch) :
    (extQ).obj (smallComplex X) ≅ (inc).obj (crystallineModules X.obj) :=
  sheafComparison X.obj (smallResolution X)

/-! ## Pullback determined on pairs of small charts -/

section ChartPullback
variable {X Y : SmSch} (f : X ⟶ Y)

private theorem overOpen (X : SmSch) (U : X.obj.affineOpens) (T : Thickening)
    (x : Spec T.R ⟶ X.obj) (h : ∀ p, x p ∈ U.1) :
    ∃ (s : small(X)) (k : chartThickening X s ⟶ T),
      Spec.map k.base ≫ s.chart.U.2.fromSpec = x ∧ s.chart.U.1 = U.1 := by
  let c : GlobalCris.Chart (integralSituation X.obj) :=
    ⟨⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℤ))⟩, U, fun _ _ => trivial⟩
  obtain ⟨s,w,hs,_⟩ := overChart X (pts(X).elementsMk T x) c h
  exact ⟨s.unop, w.hom, w.map_val, hs⟩

/-- The equation defining geometric pullback uses only small charts, their PD
maps and the induced map on closed parts. -/
@[expose] public def OnSmallCharts (a : smallComplex Y ⟶ smallComplex X) : Prop :=
  ∀ (n : ℕ) (s : small(X)) (t : small(Y)) (k : chartThickening Y t ⟶ chartThickening X s),
    Spec.map k.base ≫ t.chart.U.2.fromSpec = s.chart.U.2.fromSpec ≫ f.hom →
    a.f n ≫ smallEval X n s = smallEval Y n t ≫ (term(n)).map k

private theorem chart_ext (n : ℕ) (z w : (values pts(X)).obj term(n))
    (h : ∀ (s : small(X)) (t : small(Y)) (k : chartThickening Y t ⟶ chartThickening X s),
      Spec.map k.base ≫ t.chart.U.2.fromSpec = s.chart.U.2.fromSpec ≫ f.hom →
      ev pts(X) term(n) (chartThickening X s) s.chart.U.2.fromSpec z =
      ev pts(X) term(n) (chartThickening X s) s.chart.U.2.fromSpec w) : z = w := by
  let I := term(n)
  apply PointResolution.ext pts(X) I
  intro T x
  apply sub_eq_zero.mp
  have hd : SeparatedResolution.Detects I := sharedResolution_detects n
  apply hd T X x
  intro p
  obtain ⟨_, ⟨V,hV,rfl⟩, hp, _⟩ := Y.obj.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f.hom p)) isOpen_univ
  obtain ⟨_, ⟨U,hU,rfl⟩, hu, huv⟩ := X.obj.isBasis_affineOpens.exists_subset_of_mem_open
    (show p ∈ (f.hom ⁻¹ᵁ V : Set X.obj) from hp) (f.hom ⁻¹ᵁ V).isOpen
  let W : X.obj.Opens := U
  refine ⟨smoothOpen X W, ObjectProperty.homMk W.ι, inferInstanceAs (IsOpenImmersion W.ι),
    (W.range_ι.symm ▸ (show p ∈ (U : Set X.obj) from hu)), ?_⟩
  intro S j r hr
  obtain ⟨s,i,hi,hs⟩ := overOpen X ⟨U,hU⟩ S (Spec.map j.base ≫ x) (fun q => by
    rw [← hr]; exact (r q).2)
  obtain ⟨t,k,hk,-⟩ := overOpen Y ⟨V,hV⟩ (chartThickening X s)
    (s.chart.U.2.fromSpec ≫ f.hom) (fun q => by
      apply huv
      change s.chart.U.1 = U at hs
      erw [← hs, ← s.chart.U.2.range_fromSpec]
      exact Set.mem_range_self _)
  have hv (w : (values pts(X)).obj I) :
      I.map j (ev pts(X) I T x w) =
        I.map i (ev pts(X) I (chartThickening X s) s.chart.U.2.fromSpec w) :=
    (ConcreteCategory.congr_hom (ev_res pts(X) I j x) w).trans
      ((congrArg (fun q => ev pts(X) I S q w) hi.symm).trans
        (ConcreteCategory.congr_hom (ev_res pts(X) I i s.chart.U.2.fromSpec) w).symm)
  rw [map_sub, hv, hv, sub_eq_zero]
  apply congrArg (I.map i)
  exact h s t k hk

private theorem pull_eval_pair (n : ℕ) (s : small(X)) (t : small(Y))
    (k : chartThickening Y t ⟶ chartThickening X s)
    (hk : Spec.map k.base ≫ t.chart.U.2.fromSpec = s.chart.U.2.fromSpec ≫ f.hom) :
    (sharedComplex.map f.op).f n ≫ ev pts(X) term(n) (chartThickening X s) s.chart.U.2.fromSpec =
      (restrictSmall Y).hom.f n ≫ smallEval Y n t ≫ (term(n)).map k := by
  rw [← Category.assoc, restrictSmall_eval]
  exact (pull_ev pts(Y) (crystallinePoints.map f) term(n) (chartThickening X s)
    s.chart.U.2.fromSpec).trans ((congrArg (ev pts(Y) term(n) (chartThickening X s)) hk.symm).trans
      (ev_res pts(Y) term(n) k t.chart.U.2.fromSpec).symm)

private theorem restrict_square_iff (a : smallComplex Y ⟶ smallComplex X) :
    OnSmallCharts f a ↔
      (restrictSmall Y).hom ≫ a = sharedComplex.map f.op ≫ (restrictSmall X).hom := by
  constructor
  · intro h
    apply (cancel_mono (restrictSmall X).inv).mp
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine HomologicalComplex.hom_ext _ _ fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    apply chart_ext f n
    intro s t k hk
    have ha := congrArg ((restrictSmall Y).hom.f n ≫ ·) (h n s t k hk)
    have e := ha.trans (pull_eval_pair f n s t k hk).symm
    have e' : ((restrictSmall Y).hom ≫ a ≫ (restrictSmall X).inv).f n ≫
        ev pts(X) term(n) (chartThickening X s) s.chart.U.2.fromSpec =
        (sharedComplex.map f.op).f n ≫
          ev pts(X) term(n) (chartThickening X s) s.chart.U.2.fromSpec := by
      refine Eq.trans ?_ e
      rw [← restrictSmall_eval, ← Category.assoc, ← HomologicalComplex.comp_f,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        HomologicalComplex.comp_f, Category.assoc]
    exact ConcreteCategory.congr_hom e' z
  · intro h n s t k hk
    have h' := congrArg (fun b => HomologicalComplex.Hom.f b n ≫ smallEval X n s) h
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      restrictSmall_eval] at h'
    apply (cancel_epi ((HomologicalComplex.eval ModOne upN n).map (restrictSmall Y).hom)).mp
    exact h'.trans (pull_eval_pair f n s t k hk)

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The formula on small
thickenings defines a unique map of complexes for every scheme map. -/
public theorem existsUnique_smallPull : ∃! a, OnSmallCharts f a := by
  refine ⟨(restrictSmall Y).inv ≫ sharedComplex.map f.op ≫ (restrictSmall X).hom,
    (restrict_square_iff f _).mpr (Iso.hom_inv_id_assoc _ _), ?_⟩
  intro a ha
  rw [← (restrict_square_iff f a).mp ha, Iso.inv_hom_id_assoc]

/-- Pullback specified entirely on the small crystalline charts. -/
public def smallChainPull : smallComplex Y ⟶ smallComplex X :=
  (existsUnique_smallPull f).exists.choose

/-- Pullback on each pair is induced by its given PD ring map. -/
public theorem smallChainPull_charts : OnSmallCharts f (smallChainPull f) :=
  (existsUnique_smallPull f).exists.choose_spec

/-- The chain-level square with restriction of families. -/
public theorem smallChain_square :
    CommSq (sharedComplex.map f.op) (restrictSmall Y).hom (restrictSmall X).hom (smallChainPull f) :=
  ⟨((restrict_square_iff f _).mp (smallChainPull_charts f)).symm⟩

end ChartPullback

public section

section SmallSite

variable {X Y Z : SmSch}

/-- Identities on small charts act by the identity on cochains. -/
theorem smallChainPull_id (X : SmSch) : smallChainPull (𝟙 X) = 𝟙 _ := by
  apply (cancel_epi (restrictSmall X).hom).mp
  rw [← (smallChain_square _).w, op_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- Small-chart pullbacks already compose before localization. -/
theorem smallChainPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallChainPull (f ≫ g) = smallChainPull g ≫ smallChainPull f := by
  apply (cancel_epi (restrictSmall Z).hom).mp
  rw [← (smallChain_square _).w, op_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    (smallChain_square _).w, ← Category.assoc, (smallChain_square _).w, Category.assoc]

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Geometric pullback on the
derived sections of the small crystalline structure sheaf. -/
@[expose] def smallPull (f : X ⟶ Y) :
    (inc).obj (crystallineModules Y.obj) ⟶ (inc).obj (crystallineModules X.obj) :=
  (smallSiteIso Y).inv ≫ (extQ).map (smallChainPull f) ≫ (smallSiteIso X).hom

/-- The small crystalline pullback preserves identities. -/
theorem smallPull_id (X : SmSch) : smallPull (𝟙 X) = 𝟙 _ := by
  rw [smallPull, smallChainPull_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- The small crystalline pullback reverses composition. -/
theorem smallPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallPull (f ≫ g) = smallPull g ≫ smallPull f := by
  simp only [smallPull, smallChainPull_comp, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The map from G7's cochains to the common resolution, followed by
restriction to the affine basis of GB §6.1. -/
def pdSmallIso (X : SmSch) :
    pdSections.obj (op X) ≅ (inc).obj (crystallineModules X.obj) :=
  have h : IsIso ((extQ).map (compareBig.app (op X))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (compareBig_quasiIso X))
  @asIso _ _ _ _ _ h ≪≫
    (extQ).mapIso (restrictSmall X) ≪≫ smallSiteIso X

/-- The comparison is induced by change of resolution and literal restriction. -/
theorem pdSmallIso_hom (X : SmSch) :
    (pdSmallIso X).hom = (extQ).map (compareBig.app (op X)) ≫
      (extQ).map (restrictSmall X).hom ≫ (smallSiteIso X).hom := by
  rw [pdSmallIso, Iso.trans_hom]
  rfl

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Postcomposition on all
thickenings agrees with the pullback determined by pairs of small charts. -/
theorem pd_small_square (f : X ⟶ Y) :
    CommSq (pdPull f) (pdSmallIso Y).hom (pdSmallIso X).hom (smallPull f) := by
  have s : CommSq (pdComplex.map f.op) (compareBig.app (op Y)) (compareBig.app (op X))
      (sharedComplex.map f.op) := ⟨compareBig.naturality f.op⟩
  have t : CommSq ((extQ).map (smallChainPull f)) (smallSiteIso Y).hom (smallSiteIso X).hom
      (smallPull f) := ⟨(Iso.hom_inv_id_assoc _ _).symm⟩
  exact ((extQ).map_commSq s).vert_comp (((extQ).map_commSq (smallChain_square f)).vert_comp t)

/-- The natural comparison to the small site from the crystalline bar model. -/
@[expose] def crisSmallIso (X : SmSch) :
    crystallineCohomology.obj (op X) ≅ (inc).obj (crystallineModules X.obj) :=
  pdSiteIso.app (op X) ≪≫ pdSmallIso X

/-- The square with the bar pullback, for arbitrary morphisms of smooth schemes. -/
theorem cris_small_square (f : X ⟶ Y) :
    CommSq (crystallineCohomology.map f.op) (crisSmallIso Y).hom (crisSmallIso X).hom
      (smallPull f) :=
  (pd_site_square f).vert_comp (pd_small_square f)

/-- Small crystalline cohomology of smooth schemes over ℤ with its geometric maps. -/
@[expose] def smallCohomology : SmSchᵒᵖ ⥤ DerivedCategory ModOne where
  obj X := (inc).obj (crystallineModules X.unop.obj)
  map f := smallPull f.unop
  map_id X := smallPull_id X.unop
  map_comp f g := smallPull_comp g.unop f.unop

/-- A functorial refinement of `crystallineCohomology_site`. -/
@[expose] def smallComparison : crystallineCohomology ≅ smallCohomology :=
  NatIso.ofComponents (fun X => crisSmallIso X.unop) (fun f => (cris_small_square f.unop).w)

end SmallSite

/-! ## The comparisons in (I.3.1.1.1) -/

section Comparisons

open Masullo.Foundations Masullo.ADII.Hab.TaylorNatural
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable (N : NaturalComparison) (M : HabiroModel) {X Y : SmSch}

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The third comparison,
with the actual structure sheaf of the small crystalline site as target. -/
@[expose] def formsSmallIso : deRhamCohomology ≅ smallCohomology :=
  formsCrisIso ≪≫ smallComparison

/-- The comparison retains the projection to functions specified in
`deRham_crystalline_natural`, via restriction to trivial thickenings. -/
theorem formsSmallIso_functions :
    formsSmallIso.hom ≫ smallComparison.inv ≫ crystallineToFunctions = deRhamToFunctions := by
  rw [formsSmallIso, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc,
    formsCrisIso_functions]

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The three consecutive
naturality squares for the raw site, the étale model, forms and the small
crystalline site. The first square also holds after Taylor completion. -/
theorem small_squares (f : X ⟶ Y) :
    CommSq (fibreAtOne.map ((inc).map (rawPB f))) (siteEtaleIso N M Y).hom
        (siteEtaleIso N M X).hom (fibreAtOne.map (M.pullback f)) ∧
    CommSq (lift.map (fibreAtOne.map (M.pullback f))) (etaleFormsIso M Y).hom
        (etaleFormsIso M X).hom (deRhamCohomology.map f.op) ∧
    CommSq (deRhamCohomology.map f.op) (formsSmallIso.hom.app (op Y))
        (formsSmallIso.hom.app (op X)) (smallPull f) ∧
    CommSq (derivedAtOne.map (taylorPullback f)) (completedEtaleIso N M Y).hom
        (completedEtaleIso N M X).hom (fibreAtOne.map (M.pullback f)) :=
  ⟨site_etale_square N M f, etale_forms_square M f,
    (forms_cris_square f).vert_comp (cris_small_square f), completed_etale_square N M f⟩

/-- Naturality of the full comparison from the uncompleted site. -/
theorem raw_small_square (f : X ⟶ Y) :
    CommSq (lift.map (fibreAtOne.map ((inc).map (rawPB f))))
      ((rawFormsIso N M Y).hom ≫ formsSmallIso.hom.app (op Y))
      ((rawFormsIso N M X).hom ≫ formsSmallIso.hom.app (op X)) (smallPull f) := by
  have h := (raw_cris_square N M f).vert_comp (cris_small_square f)
  rw [Category.assoc, Category.assoc] at h
  exact h

/-- Naturality of the full comparison from the Taylor-linear site. -/
theorem completed_small_square (f : X ⟶ Y) :
    CommSq (lift.map (derivedAtOne.map (taylorPullback f)))
      ((completedFormsIso N M Y).hom ≫ formsSmallIso.hom.app (op Y))
      ((completedFormsIso N M X).hom ≫ formsSmallIso.hom.app (op X)) (smallPull f) := by
  have h := (completed_cris_square N M f).vert_comp (cris_small_square f)
  rw [Category.assoc, Category.assoc] at h
  exact h

/-- The same comparisons with the small étale cochains of differential forms. -/
@[expose] def drSmallIso (X : SmSch) :
    drSections X ≅ (inc).obj (crystallineModules X.obj) :=
  drPdIso X ≪≫ pdSmallIso X

/-- The two outer squares using the pullback on the small étale basis
and the pullback on the small crystalline basis. -/
theorem geometric_small_outer (f : X ⟶ Y) :
    CommSq (drPull f) (drSmallIso Y).hom (drSmallIso X).hom (smallPull f) ∧
    CommSq (lift.map (fibreAtOne.map ((inc).map (rawPB f))))
      (((rawFormsIso N M Y).hom ≫ (drSiteIso Y).hom) ≫ (drSmallIso Y).hom)
      (((rawFormsIso N M X).hom ≫ (drSiteIso X).hom) ≫ (drSmallIso X).hom) (smallPull f) ∧
    CommSq (lift.map (derivedAtOne.map (taylorPullback f)))
      (((completedFormsIso N M Y).hom ≫ (drSiteIso Y).hom) ≫ (drSmallIso Y).hom)
      (((completedFormsIso N M X).hom ≫ (drSiteIso X).hom) ≫ (drSmallIso X).hom) (smallPull f) := by
  obtain ⟨a,b⟩ := geometric_outer N M f
  have c := pd_small_square f
  refine ⟨(geometric_squares N M f).2.2.vert_comp c, ?_, ?_⟩
  · have h := a.vert_comp c
    rw [Category.assoc _ (drPdIso Y).hom, Category.assoc _ (drPdIso X).hom] at h
    exact h
  · have h := b.vert_comp c
    rw [Category.assoc _ (drPdIso Y).hom, Category.assoc _ (drPdIso X).hom] at h
    exact h

end Comparisons

/-! ## The Zariski models of `crystallineComparison_values`

Use the specified restriction to each affine open to compare with the
étale cochains of forms. As in `UncompletedCrystalline`, full faithfulness
into a bounded below complex gives the maps in the original universe.
-/

section LiftComparison

open DerivedCategory

private theorem bijective_congr {α β : Sort*} {f g : α → β}
    (h : Function.Bijective f) (e : ∀ a, f a = g a) : Function.Bijective g :=
  funext e ▸ h

private theorem map_transport {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) {X Y X' Y' : C} (a : X' ≅ X) (b : Y' ≅ Y)
    (h : Function.Bijective (F.map : (X' ⟶ Y') → _)) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  rw [← Function.Bijective.of_comp_iff _ (a.homCongr b).bijective]
  exact bijective_congr (((F.mapIso a).homCongr (F.mapIso b)).bijective.comp h)
    (fun f => (F.map_homCongr a b f).symm)

private theorem map_injective_complex {C B : Type*} [Category* C] [Category* B]
    [Abelian C] [Abelian B] [HasDerivedCategory C] [HasDerivedCategory B]
    (F : C ⥤ B) [F.Full] [F.Faithful] [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.PreservesInjectiveObjects]
    (X : HomotopyCategory C (.up ℤ)) (L : CochainComplex C ℤ)
    (n : ℤ) [L.IsStrictlyGE n] [∀ i, Injective (L.X i)] :
    Function.Bijective (F.mapDerivedCategory.map :
      (Qh.obj X ⟶ Qh.obj ((HomotopyCategory.quotient _ _).obj L)) → _) := by
  let G := F.mapHomotopyCategory (.up ℤ)
  let Y := (HomotopyCategory.quotient _ _).obj L
  let L' : CochainComplex B ℤ := (F.mapHomologicalComplex (.up ℤ)).obj L
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L n
  have : L'.IsStrictlyGE n := (L.isStrictlyGE_mapHomologicalComplex_obj_iff F n).mpr inferInstance
  have (i : ℤ) : Injective (L'.X i) := F.injective_obj (L.X i)
  have : L'.IsKInjective := CochainComplex.isKInjective_of_injective L' n
  have h : Function.Bijective (G.map : (X ⟶ Y) → _) := ⟨G.map_injective, G.map_surjective⟩
  let e := F.mapDerivedCategoryFactorsh
  rw [← Function.Bijective.of_comp_iff _ (CochainComplex.IsKInjective.Qh_map_bijective X L),
    ← Function.Bijective.of_comp_iff' ((e.app X).homCongr (e.app Y)).bijective]
  exact bijective_congr ((CochainComplex.IsKInjective.Qh_map_bijective (G.obj X) L').comp h)
    (fun f => (NatIso.naturality_1 e f).symm)

local notation "IntCx" => (CochainComplex (ModuleCat ℤ) ℤ : Type 1)
local notation "IntD" => (DerivedCategory (ModuleCat ℤ) : Type 1)

/-- Universe lift is fully faithful on maps into a bounded below complex. -/
private theorem lift_bijective (X : IntD) (K : IntCx) (n : ℤ)
    (hn : K.IsStrictlyGE n) :
    Function.Bijective (lift.map : (X ⟶ Q.obj K) → _) := by
  obtain ⟨L, i, _, _, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
  exact map_transport lift (Qh.objObjPreimageIso X)
    ((quotientCompQhIso _).app L ≪≫ (asIso (Q.map i)).symm)
    (map_injective_complex (ModuleCat.uliftFunctor.{1, 0} ℤ) _ L n)

private theorem bounded_limit {C : Type*} [Category* C] [HasLimitsOfShape C IntCx]
    [HasLimitsOfShape C (ModuleCat.{0} ℤ)] (F : C ⥤ IntCx) (m : ℤ)
    (h : ∀ n < m, ∀ U, IsZero ((F.obj U).X n)) : (limit F).IsStrictlyGE m := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  exact (isLimitOfPreserves (HomologicalComplex.eval _ _ n) (limit.isLimit F)).isZero_pt
    (Functor.isZero _ (h n hn))

private theorem reflect {X : IntD} {K : IntCx} (f : X ⟶ Q.obj K)
    (hf : IsIso (lift.map f)) : IsIso f := by
  let e := Q.objObjPreimageIso X
  have h : IsIso (lift.map (e.hom ≫ f)) := by rw [Functor.map_comp]; infer_instance
  apply (isIso_comp_left_iff e.hom f).mp
  obtain ⟨L, s, _, g, hg⟩ := DerivedCategory.right_fac (e.hom ≫ f)
  rw [hg, Functor.map_comp, isIso_comp_left_iff] at h
  rw [hg, isIso_comp_left_iff, isIso_Q_map_iff_quasiIso]
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology g
    (ModuleCat.uliftFunctor.{1, 0} ℤ)).mp
  exact (isIso_Q_map_iff_quasiIso _ _).mp
    ((NatIso.isIso_map_iff liftModules.mapDerivedCategoryFactors g).mp h)

local notation "ZM(" X ")" => IntegralModel (zariski X) (zariskiForms X)

variable {X Y Z : SmSch}

/-- The restriction-compatible comparison of the étale cochains of forms
with an injective Zariski model. -/
@[expose] def zarIso (R : ZM(X)) : drSections X ≅ lift.obj R.sections :=
  (drSiteIso X).symm ≪≫ (deRhamCohomology_zariski R).choose

/-- Comparison with restriction on every affine open of the scheme. -/
theorem zarIso_chart (R : ZM(X)) (U : AffOpens X) :
    (zarIso R).hom ≫ lift.map (R.restrict U) =
      drChart X ((openChart X).obj U) ≫ lift.map (Q.map (R.unit.app (op U))) := by
  apply (cancel_epi (drSiteIso X).hom).mp
  rw [← Category.assoc, ← Category.assoc _ (drChart X _), drChart_restrict, Category.assoc]
  dsimp only [zarIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc (drSiteIso X).inv, Iso.hom_inv_id_assoc, Category.assoc]
  exact (deRhamCohomology_zariski R).choose_spec U

private theorem zar_bijective (R : ZM(X)) (A : IntD) :
    Function.Bijective (lift.map : (A ⟶ R.sections) → _) := by
  obtain ⟨m,hm⟩ := R.bounded
  exact lift_bijective A _ m (bounded_limit R.val m hm)

/-- Pullback on Zariski hypercohomology, induced by geometric restriction
of the entire diagram of forms. -/
def zarPull (f : X ⟶ Y) (R : ZM(X)) (S : ZM(Y)) : S.sections ⟶ R.sections :=
  ((zar_bijective R S.sections).surjective
    ((zarIso S).inv ≫ drPull f ≫ (zarIso R).hom)).choose

/-- The pullback in the Zariski model lifts to the small étale pullback. -/
theorem zar_square (f : X ⟶ Y) (R : ZM(X)) (S : ZM(Y)) :
    CommSq (drPull f) (zarIso S).hom (zarIso R).hom (lift.map (zarPull f R S)) := by
  constructor
  rw [zarPull, ((zar_bijective R S.sections).surjective _).choose_spec, Iso.hom_inv_id_assoc]

/-- Restriction in a Zariski model followed by affine acyclicity. -/
@[expose] def zarChart (R : ZM(X)) (U : AffOpens X) :
    R.sections ⟶ Q.obj ((zariskiForms X).obj (op U)) :=
  R.restrict U ≫ (@asIso _ _ _ _ _ (isIso_zariskiForms_unit R (op U))).inv

private theorem zarChart_eq (R : ZM(X)) (U : AffOpens X) :
    (zarIso R).hom ≫ lift.map (zarChart R U) = drChart X ((openChart X).obj U) := by
  let e := @asIso _ _ _ _ _ (isIso_zariskiForms_unit R (op U))
  apply (cancel_mono (lift.map e.hom)).mp
  rw [Category.assoc, ← lift.map_comp, zarChart, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact zarIso_chart R U

/-- On a pair of affine opens over the scheme map, Zariski pullback
acts by the ordinary map on forms of the specified ring homomorphism. -/
theorem zarPull_chart (f : X ⟶ Y) (R : ZM(X)) (S : ZM(Y)) (U : AffOpens Y) (V : AffOpens X)
    (u : (Descent.chartRings Y).obj (op ((openChart Y).obj U)) ⟶
      (Descent.chartRings X).obj (op ((openChart X).obj V)))
    (h : Spec.map u.hom ≫ ((openChart Y).obj U).hom = ((openChart X).obj V).hom ≫ f.hom) :
    CommSq (zarPull f R S) (zarChart S U) (zarChart R V) (Q.map (forms.map u)) := by
  obtain ⟨m,hm⟩ := R.bounded
  have b := lift_bijective S.sections (R.val.obj (op V)) m
    ((CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => hm n hn _)
  let e := @asIso _ _ _ _ _ (isIso_zariskiForms_unit R (op V))
  constructor
  apply (map_transport lift (Iso.refl S.sections) e.symm b).injective
  apply (cancel_epi (zarIso S).hom).mp
  erw [lift.map_comp (zarPull f R S) (zarChart R V), lift.map_comp (zarChart S U),
    ← Category.assoc, ← (zar_square f R S).w, Category.assoc, zarChart_eq,
    ← Category.assoc, zarChart_eq]
  exact drPull_chart f _ _ u h

/-- On a fixed Zariski model the identity acts by the identity. -/
theorem zarPull_id (R : ZM(X)) : zarPull (𝟙 X) R R = 𝟙 _ := by
  apply (zar_bijective R _).injective
  apply (cancel_epi (zarIso R).hom).mp
  rw [← (zar_square _ _ _).w, (geometric_id X).1, lift.map_id, Category.id_comp, Category.comp_id]

/-- The composite is independent of the intermediate Zariski model. -/
theorem zarPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (R : ZM(X)) (S : ZM(Y)) (T : ZM(Z)) :
    zarPull (f ≫ g) R T = zarPull g S T ≫ zarPull f R S := by
  apply (zar_bijective R _).injective
  apply (cancel_epi (zarIso T).hom).mp
  rw [← (zar_square _ _ _).w, (geometric_comp f g).1, lift.map_comp, Category.assoc,
    (zar_square f R S).w, ← Category.assoc, (zar_square g S T).w, Category.assoc]

variable (M : HabiroModel)

/-- The second comparison descends to the original module universe. -/
private theorem etaleZar_exists (R : ZM(X)) :
    ∃ e : fibreAtOne.obj (M.sections X) ≅ R.sections,
      lift.map e.hom = (etaleDrIso M X).hom ≫ (zarIso R).hom := by
  let d := etaleDrIso M X ≪≫ zarIso R
  obtain ⟨f,hf⟩ := (zar_bijective R _).surjective d.hom
  have hf' : IsIso (lift.map f) := by rw [hf]; exact d.isIso_hom
  have hi := reflect f hf'
  exact ⟨@asIso _ _ _ _ _ hi, hf⟩

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Comparison in the Zariski model. -/
def etaleZarIso (R : ZM(X)) : fibreAtOne.obj (M.sections X) ≅ R.sections :=
  (etaleZar_exists M R).choose

/-- Paper: Complete (I.3.1.1.2), p. 74. This is a witness of
`etale_deRham`, with its prescribed map on every affine open. -/
theorem etaleZarIso_chart (R : ZM(X)) (U : AffOpens X) :
    (etaleZarIso M R).hom ≫ R.restrict U =
      restrictToForms (M.model X) ((openChart X).obj U) ≫ Q.map (R.unit.app (op U)) := by
  obtain ⟨m,hm⟩ := R.bounded
  apply (lift_bijective _ (R.val.obj (op U)) m
    ((CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => hm n hn _)).injective
  erw [lift.map_comp, lift.map_comp, etaleZarIso, (etaleZar_exists M R).choose_spec,
    Category.assoc, zarIso_chart, ← Category.assoc, etaleDrIso_chart]
  rfl

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The third arrow
between the two site models of `crystallineComparison_values`. -/
@[expose] def zarSmallIso (R : ZM(X)) :
    lift.obj R.sections ≅ (inc).obj (crystallineModules X.obj) :=
  (deRhamCohomology_zariski R).choose.symm ≪≫ formsCrisIso.app (op X) ≪≫ crisSmallIso X

/-- The same map is obtained through the geometric étale and PD cochains. -/
theorem zarSmallIso_agrees (R : ZM(X)) :
    (zarIso R).hom ≫ (zarSmallIso R).hom = (drSmallIso X).hom := by
  simp only [zarIso, zarSmallIso, drSmallIso, drPdIso, crisSmallIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.app_hom]

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The three squares
in the original universes for any Zariski models on the two schemes. -/
theorem small_model_squares (N : NaturalComparison) (f : X ⟶ Y) (R : ZM(X)) (S : ZM(Y)) :
    CommSq (fibreAtOne.map ((inc).map (rawPB f))) (siteEtaleIso N M Y).hom
        (siteEtaleIso N M X).hom (fibreAtOne.map (M.pullback f)) ∧
    CommSq (fibreAtOne.map (M.pullback f)) (etaleZarIso M S).hom
        (etaleZarIso M R).hom (zarPull f R S) ∧
    CommSq (lift.map (zarPull f R S)) (zarSmallIso S).hom (zarSmallIso R).hom (smallPull f) := by
  refine ⟨site_etale_square N M f, ⟨(zar_bijective R _).injective ?_⟩, ⟨?_⟩⟩
  · rw [lift.map_comp, lift.map_comp, etaleZarIso, etaleZarIso,
      (etaleZar_exists M R).choose_spec, (etaleZar_exists M S).choose_spec]
    exact ((geometric_squares N M f).2.1.vert_comp (zar_square f R S)).w
  · apply (cancel_epi (zarIso S).hom).mp
    rw [← Category.assoc, ← (zar_square f R S).w, Category.assoc, zarSmallIso_agrees,
      ← Category.assoc, zarSmallIso_agrees]
    exact (geometric_small_outer N M f).1.w

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74, equation (I.3.1.1.1).
There is a simultaneous choice of models for all smooth schemes over ℤ.
The three comparisons commute with every pullback, and the four pullbacks
preserve identities and reverse composition. -/
theorem crystallineComparison_small_natural :
    ∃ (N : NaturalComparison) (P : HabiroModel) (R : ∀ X : SmSch, ZM(X)),
      (∀ {X Y : SmSch} (f : X ⟶ Y),
        CommSq (fibreAtOne.map ((inc).map (rawPB f))) (siteEtaleIso N P Y).hom
          (siteEtaleIso N P X).hom (fibreAtOne.map (P.pullback f)) ∧
        CommSq (fibreAtOne.map (P.pullback f)) (etaleZarIso P (R Y)).hom
          (etaleZarIso P (R X)).hom (zarPull f (R X) (R Y)) ∧
        CommSq (lift.map (zarPull f (R X) (R Y))) (zarSmallIso (R Y)).hom
          (zarSmallIso (R X)).hom (smallPull f)) ∧
      (∀ X : SmSch,
        fibreAtOne.map ((inc).map (rawPB (𝟙 X))) = 𝟙 _ ∧
        fibreAtOne.map (P.pullback (𝟙 X)) = 𝟙 _ ∧
        zarPull (𝟙 X) (R X) (R X) = 𝟙 _ ∧ smallPull (𝟙 X) = 𝟙 _) ∧
      (∀ {X Y Z : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z),
        fibreAtOne.map ((inc).map (rawPB (f ≫ g))) =
          fibreAtOne.map ((inc).map (rawPB g)) ≫ fibreAtOne.map ((inc).map (rawPB f)) ∧
        fibreAtOne.map (P.pullback (f ≫ g)) =
          fibreAtOne.map (P.pullback g) ≫ fibreAtOne.map (P.pullback f) ∧
        zarPull (f ≫ g) (R X) (R Z) = zarPull g (R Y) (R Z) ≫ zarPull f (R X) (R Y) ∧
        smallPull (f ≫ g) = smallPull g ≫ smallPull f) := by
  obtain ⟨N⟩ := nonempty_naturalComparison
  obtain ⟨P⟩ := nonempty_habiroModel
  let R (X : SmSch) := Classical.choice (exists_zariskiForms_model X)
  refine ⟨N, P, R, fun f => small_model_squares P N f _ _, ?_, ?_⟩
  · intro X
    obtain ⟨a, -, -, b, -⟩ := special_id P X
    exact ⟨a, b, zarPull_id (R X), smallPull_id X⟩
  · intro X Y Z f g
    obtain ⟨a, -, -, b, -⟩ := special_comp P f g
    exact ⟨a, b, zarPull_comp f g (R X) (R Y) (R Z), smallPull_comp f g⟩

end LiftComparison

end

end Masullo.Complete.SpecialFibreNaturality
