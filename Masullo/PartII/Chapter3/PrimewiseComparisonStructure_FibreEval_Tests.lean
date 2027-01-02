module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Prismatic
public import Masullo.Foundations.PrismaticSite.Basic
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Cech

/-!
# Amalgamation of prism tests

A prism test consists of a bounded prism over the completed base and an étale label for its
residue point. Given a family of tests under a fixed test and a common target of the underlying
prisms, we build the test whose label is the fibre product of the given labels.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open PrimeComparison CompletedSupplements Masullo.Foundations.PrismaticSite

universe u

section Labels

variable {X : Scheme.{u}}

/-- The étale label `P` with the legs `v` is the fibre product of the labels `U'` over `U`,
tested on maps from arbitrary schemes. -/
structure Represents {n : ℕ} {U : X.Etale} {U' : Fin (n+1) → X.Etale} (f : ∀ i, U' i ⟶ U)
    (P : X.Etale) (v : ∀ i, P ⟶ U' i) : Prop where
  base (i j : Fin (n+1)) : v i ≫ f i = v j ≫ f j
  lift (Z : Scheme.{u}) (z : ∀ i, Z ⟶ (U' i).left)
    (hz : ∀ i j, z i ≫ (f i).left = z j ≫ (f j).left) :
    ∃ w : Z ⟶ P.left, ∀ i, w ≫ (v i).left = z i
  hom_ext (Z : Scheme.{u}) (w w' : Z ⟶ P.left) (h : ∀ i, w ≫ (v i).left = w' ≫ (v i).left) :
    w = w'

private theorem label_pullback {U V W : X.Etale} (f : V ⟶ U) (g : W ⟶ U) :
    ∃ (P : X.Etale) (a : P ⟶ V) (b : P ⟶ W), IsPullback a.left b.left f.left g.left := by
  let F := Scheme.Etale.forget X ⋙ Over.forget X
  have : PreservesLimitsOfShape WalkingCospan F := inferInstance
  exact ⟨pullback f g, pullback.fst f g, pullback.snd f g,
    (IsPullback.of_hasPullback f g).map F⟩

theorem exists_represents {n : ℕ} {U : X.Etale} {U' : Fin (n+1) → X.Etale}
    (f : ∀ i, U' i ⟶ U) : ∃ (P : X.Etale) (v : ∀ i, P ⟶ U' i), Represents f P v := by
  induction n with
  | zero =>
    refine ⟨U' 0, fun i => eqToHom (congrArg U' (Subsingleton.elim (α := Fin 1) 0 i)), ?_, ?_, ?_⟩
    · intro i j
      obtain rfl := Subsingleton.elim (α := Fin 1) i j
      rfl
    · intro Z z _
      refine ⟨z 0, fun i => ?_⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) 0 i
      exact Category.comp_id _
    · intro Z w w' h
      exact (Category.comp_id _).symm.trans ((h 0).trans (Category.comp_id _))
  | succ n ih =>
    obtain ⟨P, v, hv⟩ := ih fun i => f i.succ
    obtain ⟨Q, a, b, h⟩ := label_pullback (f 0) (v 0 ≫ f (Fin.succ 0))
    have e : a ≫ f 0 = b ≫ v 0 ≫ f (Fin.succ 0) := MorphismProperty.Over.Hom.ext h.w
    have hb (i : Fin (n+2)) : (Fin.cases (motive := fun i => Q ⟶ U' i) a
        (fun i => b ≫ v i) i) ≫ f i = a ≫ f 0 := by
      refine Fin.cases rfl (fun i => ?_) i
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (hv.base i 0)).trans e.symm)
    refine ⟨Q, Fin.cases a fun i => b ≫ v i, fun i j => (hb i).trans (hb j).symm, ?_, ?_⟩
    · intro Z z hz
      obtain ⟨w, hw⟩ := hv.lift Z (fun i => z i.succ) (fun i j => hz _ _)
      refine ⟨h.lift (z 0) w ?_, Fin.cases (h.lift_fst _ _ _) fun i => ?_⟩
      · exact (hz 0 (Fin.succ 0)).trans ((congrArg (· ≫ (f (Fin.succ 0)).left) (hw 0).symm).trans
          (Category.assoc _ _ _))
      · exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (v i).left) (h.lift_snd _ _ _)).trans (hw i))
    · intro Z w w' e
      refine h.hom_ext (e 0) (hv.hom_ext Z _ _ fun i => ?_)
      exact (Category.assoc _ _ _).trans ((e i.succ).trans (Category.assoc _ _ _).symm)

end Labels

section Amalgamation

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

local notation "𝐁" => CompletedBase G p
local notation "T" => PrismTest f N p

/-- The prime of the tests. -/
local instance instPrimeFibreTests : Fact p.val.Prime := ⟨p.property⟩

/-- The bounded prism underlying a test. -/
@[expose] def bare (S : T) : BP.{u} p.val :=
  letI := S.delta
  ⟨PrismCat.of S.prism, S.bounded⟩

/-- The map of bounded prisms underlying a map of tests. -/
@[expose] def bareMap {S S' : T} (g : S ⟶ S') : bare S ⟶ bare S' :=
  letI := S.delta
  letI := S'.delta
  ObjectProperty.homMk (show Prism.Hom S.prism S'.prism from
    { toRingHom := (PrismTest.Hom.ring g).hom.toRingHom
      isDeltaMap := ⟨PrismTest.Hom.delta g⟩
      map_ideal_le := by
        rw [S.ideal_eq, S'.ideal_eq, cartierIdeal, cartierIdeal, Ideal.map_map]
        exact le_of_eq (congrArg (fun h => Ideal.map h _)
          (PrismTest.Hom.ring g).hom.comp_algebraMap) })

theorem bareMap_apply {S S' : T} (g : S ⟶ S') (x : S.ring) :
    (bareMap g).hom.toRingHom x = (PrismTest.Hom.ring g).hom x := rfl

theorem bare_ext {P Q : BP.{u} p.val} {g h : P ⟶ Q}
    (e : ∀ x : P.obj.carrier, g.hom.toRingHom x = h.hom.toRingHom x) : g = h :=
  ObjectProperty.hom_ext _ (Prism.Hom.ext (RingHom.ext e))

theorem bareMap_comp {S S' S'' : T} (g : S ⟶ S') (h : S' ⟶ S'') :
    bareMap (g ≫ h) = bareMap g ≫ bareMap h := by
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (PrismCat.comp_toRingHom (bareMap g).hom (bareMap h).hom).symm

theorem bareMap_id (S : T) : bareMap (𝟙 S) = 𝟙 (bare S) := by
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (PrismCat.id_toRingHom (bare S).obj).symm

theorem test_ext {S S' : T} {g h : S ⟶ S'} (e : bareMap g = bareMap h)
    (e' : (PrismTest.Hom.space g).left = (PrismTest.Hom.space h).left) : g = h := by
  refine PrismTest.Hom.ext (MorphismProperty.Over.Hom.ext e') (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  exact congrArg (fun k : bare S ⟶ bare S' => k.hom.toRingHom x) e

section Extend

variable (S : PrismTest f N p) {C : BP.{u} p.val} (a : bare S ⟶ C)

/-- The map of rings underlying a map from the prism of a test. -/
@[expose] def extHom : RingHom S.ring C.obj.carrier := a.hom.toRingHom

/-- The algebra underlying an extension of a test. -/
@[expose] def extRing : CommAlgCat.{u} 𝐁 :=
  letI : Algebra 𝐁 C.obj.carrier := ((extHom S a).comp (algebraMap 𝐁 S.ring)).toAlgebra
  CommAlgCat.of 𝐁 C.obj.carrier

/-- The structure map of an extension. -/
@[expose] def extMap : S.ring ⟶ extRing S a :=
  letI : Algebra 𝐁 C.obj.carrier := ((extHom S a).comp (algebraMap 𝐁 S.ring)).toAlgebra
  let g : S.ring →ₐ[𝐁] C.obj.carrier := { extHom S a with commutes' := fun _ => rfl }
  CommAlgCat.ofHom g

theorem extMap_apply (x : S.ring) : (extMap S a).hom x = a.hom.toRingHom x := rfl

/-- Pull back a point along an extension of prisms. -/
@[expose] def extSpec (n : ℕ) :
    Spec (CommRingCat.of (extRing S a ⧸ residueIdeal p (extRing S a) n)) ⟶
      Spec (CommRingCat.of (S.ring ⧸ residueIdeal p S.ring n)) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (extMap S a).hom.toRingHom
    (residueIdeal_le_comap p (extMap S a) n)))

/-- The restriction maps between the finite stages of the point of a test. -/
@[expose] def stageMap (R : CommAlgCat.{u} 𝐁) (n : ℕ) :
    Spec (CommRingCat.of (R ⧸ residueIdeal p R n)) ⟶
      Spec (CommRingCat.of (R ⧸ residueIdeal p R (n+1))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (residueIdeal_succ_le p R n)))

theorem stageMap_naturality {R R' : CommAlgCat.{u} 𝐁} (g : R ⟶ R') (n : ℕ) :
    stageMap R' n ≫ Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ g.hom.toRingHom
      (residueIdeal_le_comap p g (n+1)))) =
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ g.hom.toRingHom
      (residueIdeal_le_comap p g n))) ≫ stageMap R n := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

private theorem ext_scalars (n : ℕ) (x : A ⧸ G.I) :
    Ideal.quotientMap _ (extMap S a).hom.toRingHom (residueIdeal_le_comap p (extMap S a) n)
      (residueScalars p S.ring n x) = residueScalars p (extRing S a) n x := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (completedResidue G p x)
  rw [residueScalars, residueScalars, RingHom.comp_apply, RingHom.comp_apply, ← hz]
  rfl

/-- Extend a test along a map of prisms and lift its point to an étale label. -/
@[expose] def extend (Y : X.Etale) (e : Y ⟶ S.space)
    (y : ∀ n, Spec (CommRingCat.of (extRing S a ⧸ residueIdeal p (extRing S a) n)) ⟶ Y.left)
    (hy : ∀ n, y n ≫ e.left = extSpec S a n ≫ S.point n)
    (hc : ∀ n, stageMap (extRing S a) n ≫ y (n+1) = y n) : T where
  space := Y
  ring := extRing S a
  delta := C.obj.deltaRing
  prism := C.obj.prism
  bounded := C.property
  ideal_eq := by
    refine a.hom.map_ideal_eq.symm.trans ?_
    refine (congrArg (Ideal.map a.hom.toRingHom) S.ideal_eq).trans ?_
    exact Ideal.map_map _ _
  base_delta b := (a.hom.isDeltaMap.map_delta _).symm.trans
    (congrArg a.hom.toRingHom (S.base_delta b))
  point := y
  point_compatible := hc
  «over» n := by
    have h : Y.hom = e.left ≫ S.space.hom := (MorphismProperty.Over.w e).symm
    rw [h, Category.assoc, ← Category.assoc, hy, Category.assoc, S.over]
    refine (Spec.map_comp _ _).symm.trans ?_
    refine congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (RingHom.ext fun x => ?_)
    exact ext_scalars S a n x

variable {S a} {Y : X.Etale} {e : Y ⟶ S.space}
    {y : ∀ n, Spec (CommRingCat.of (extRing S a ⧸ residueIdeal p (extRing S a) n)) ⟶ Y.left}

variable (S a e y) in
/-- The inclusion of a test in its extension. -/
@[expose] def toExtend
    (hy : ∀ n, y n ≫ e.left = extSpec S a n ≫ S.point n)
    (hc : ∀ n, stageMap (extRing S a) n ≫ y (n+1) = y n) :
    S ⟶ extend S a Y e y hy hc where
  space := e
  ring := extMap S a
  delta s := by
    let := S.delta
    exact a.hom.isDeltaMap.map_delta s
  point n := hy n

theorem bareMap_toExtend
    {hy : ∀ n, y n ≫ e.left = extSpec S a n ≫ S.point n}
    {hc : ∀ n, stageMap (extRing S a) n ≫ y (n+1) = y n} :
    bareMap (toExtend S a e y hy hc) = a := bare_ext fun _ => rfl

section Desc

variable {R : PrismTest f N p}

theorem extDesc_scalars (h : S ⟶ R) (g : C ⟶ bare R)
    (hg : a ≫ g = bareMap h) (x : S.ring) :
    g.hom.toRingHom (a.hom.toRingHom x) = (PrismTest.Hom.ring h).hom x := by
  have e : (g.hom.toRingHom).comp a.hom.toRingHom = (bareMap h).hom.toRingHom :=
    (PrismCat.comp_toRingHom a.hom g.hom).symm.trans
      (congrArg (fun k => Prism.Hom.toRingHom (InducedCategory.Hom.hom k)) hg)
  exact RingHom.congr_fun e x

/-- The map of algebras out of an extension induced by a map of prisms. -/
@[expose] def extDesc (h : S ⟶ R) (g : C ⟶ bare R)
    (hg : a ≫ g = bareMap h) : extRing S a ⟶ R.ring :=
  letI : Algebra 𝐁 C.obj.carrier := ((extHom S a).comp (algebraMap 𝐁 S.ring)).toAlgebra
  let g' : C.obj.carrier →ₐ[𝐁] R.ring :=
    { (show RingHom C.obj.carrier R.ring from g.hom.toRingHom) with
      commutes' := fun b => (extDesc_scalars h g hg _).trans ((PrismTest.Hom.ring h).hom.commutes b) }
  CommAlgCat.ofHom g'

theorem extDesc_apply (h : S ⟶ R) (g : C ⟶ bare R)
    (hg : a ≫ g = bareMap h) (x : C.obj.carrier) :
    (extDesc h g hg).hom x = g.hom.toRingHom x := rfl

variable (e y) in
/-- A map from an extended test is a map of prisms together with a compatible map of labels. -/
@[expose] def fromExtend
    (hy : ∀ n, y n ≫ e.left = extSpec S a n ≫ S.point n)
    (hc : ∀ n, stageMap (extRing S a) n ≫ y (n+1) = y n)
    (h : S ⟶ R) (g : C ⟶ bare R)
    (hg : a ≫ g = bareMap h) (r : R.space ⟶ Y)
    (hr : ∀ n, R.point n ≫ r.left = Spec.map (CommRingCat.ofHom (Ideal.quotientMap _
      (extDesc h g hg).hom.toRingHom (residueIdeal_le_comap p (extDesc h g hg) n))) ≫ y n) :
    extend S a Y e y hy hc ⟶ R where
  space := r
  ring := extDesc h g hg
  delta s := by
    let := R.delta
    exact g.hom.isDeltaMap.map_delta s
  point n := hr n

theorem bareMap_fromExtend
    {hy : ∀ n, y n ≫ e.left = extSpec S a n ≫ S.point n}
    {hc : ∀ n, stageMap (extRing S a) n ≫ y (n+1) = y n}
    (h : S ⟶ R) (g : C ⟶ bare R)
    (hg : a ≫ g = bareMap h) (r : R.space ⟶ Y)
    (hr : ∀ n, R.point n ≫ r.left = Spec.map (CommRingCat.ofHom (Ideal.quotientMap _
      (extDesc h g hg).hom.toRingHom (residueIdeal_le_comap p (extDesc h g hg) n))) ≫ y n) :
    bareMap (fromExtend e y hy hc h g hg r hr) = g := bare_ext fun _ => rfl

end Desc

end Extend

/-- The spectrum of the reduction of a map of algebras, at a finite stage. -/
@[expose] def stageSpec {R R' : CommAlgCat.{u} 𝐁} (g : R ⟶ R') (n : ℕ) :
    Spec (CommRingCat.of (R' ⧸ residueIdeal p R' n)) ⟶
      Spec (CommRingCat.of (R ⧸ residueIdeal p R n)) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ g.hom.toRingHom (residueIdeal_le_comap p g n)))

theorem stageSpec_comp {R R' R'' : CommAlgCat.{u} 𝐁} (g : R ⟶ R') (g' : R' ⟶ R'') (n : ℕ) :
    stageSpec g' n ≫ stageSpec g n = stageSpec (g ≫ g') n := by
  refine (Spec.map_comp _ _).symm.trans ?_
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (PrismTest.quotientMap_comp g g' n).symm

theorem stageSpec_id (R : CommAlgCat.{u} 𝐁) (n : ℕ) : stageSpec (𝟙 R) n = 𝟙 _ := by
  refine (congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (PrismTest.quotientMap_id R n)).trans ?_
  exact Spec.map_id _

/-- A map of rings compatible with the structure maps from the completed base. -/
@[expose] def linearHom {R R' : CommAlgCat.{u} 𝐁} (g : RingHom R R')
    (hg : ∀ b : 𝐁, g (algebraMap 𝐁 R b) = algebraMap 𝐁 R' b) : R ⟶ R' :=
  CommAlgCat.ofHom { g with commutes' := hg }

theorem linearHom_apply {R R' : CommAlgCat.{u} 𝐁} (g : RingHom R R')
    (hg : ∀ b : 𝐁, g (algebraMap 𝐁 R b) = algebraMap 𝐁 R' b) (x : R) :
    (linearHom g hg).hom x = g x := rfl

section Family

variable {n : ℕ} (t : PrismTest f N p) (s : Fin (n+1) → PrismTest f N p)

/-- A test whose prism is `C` and whose label is the fibre product of the labels of the `s i`. -/
structure Amalgam (φ : ∀ i, t ⟶ s i) (C : BP.{u} p.val) (c : ∀ i, bare (s i) ⟶ C) where
  test : PrismTest f N p
  iso : C ≅ bare test
  leg (i : Fin (n+1)) : s i ⟶ test
  bare_leg (i : Fin (n+1)) : bareMap (leg i) = c i ≫ iso.hom
  base (i j : Fin (n+1)) : φ i ≫ leg i = φ j ≫ leg j
  desc (r : PrismTest f N p) (g : ∀ i, s i ⟶ r) (γ : C ⟶ bare r)
    (hg : ∀ i j, φ i ≫ g i = φ j ≫ g j) (hγ : ∀ i, c i ≫ γ = bareMap (g i)) :
    ∃ w : test ⟶ r, (∀ i, leg i ≫ w = g i) ∧ iso.hom ≫ bareMap w = γ
  hom_ext (r : PrismTest f N p) (w w' : test ⟶ r) (e : ∀ i, leg i ≫ w = leg i ≫ w')
    (e' : iso.hom ≫ bareMap w = iso.hom ≫ bareMap w') : w = w'

theorem toRing_comp {P Q R : BP.{u} p.val} (g : P ⟶ Q) (g' : Q ⟶ R) (x : P.obj.carrier) :
    (g ≫ g').hom.toRingHom x = g'.hom.toRingHom (g.hom.toRingHom x) :=
  RingHom.congr_fun (PrismCat.comp_toRingHom g.hom g'.hom) x

theorem amalgam_nonempty (φ : ∀ i, t ⟶ s i) {C : BP.{u} p.val}
    {c : ∀ i, bare (s i) ⟶ C} (hc : ∀ i j, bareMap (φ i) ≫ c i = bareMap (φ j) ≫ c j) :
    Nonempty (Amalgam t s φ C c) := by
  obtain ⟨P, v, hP⟩ := exists_represents fun i => PrismTest.Hom.space (φ i)
  let R := extRing (s 0) (c 0)
  have hl (i) (b : 𝐁) : (c i).hom.toRingHom (algebraMap 𝐁 (s i).ring b) = algebraMap 𝐁 R b := by
    have e (j) : (c j).hom.toRingHom (algebraMap 𝐁 (s j).ring b) =
        (bareMap (φ j) ≫ c j).hom.toRingHom (algebraMap 𝐁 t.ring b) :=
      (congrArg (c j).hom.toRingHom ((PrismTest.Hom.ring (φ j)).hom.commutes b).symm).trans
        (toRing_comp (bareMap (φ j)) (c j) (algebraMap 𝐁 t.ring b)).symm
    exact (e i).trans ((congrArg (fun k : bare t ⟶ C => k.hom.toRingHom (algebraMap 𝐁 t.ring b))
      (hc i 0)).trans (e 0).symm)
  let l (i) : (s i).ring ⟶ R := linearHom (c i).hom.toRingHom (hl i)
  have hw (i j) : PrismTest.Hom.ring (φ i) ≫ l i = PrismTest.Hom.ring (φ j) ≫ l j := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    exact (toRing_comp (bareMap (φ i)) (c i) x).symm.trans
      ((congrArg (fun k : bare t ⟶ C => k.hom.toRingHom x) (hc i j)).trans
        (toRing_comp (bareMap (φ j)) (c j) x))
  have hz (m : ℕ) (i j) : (stageSpec (l i) m ≫ (s i).point m) ≫ (PrismTest.Hom.space (φ i)).left =
      (stageSpec (l j) m ≫ (s j).point m) ≫ (PrismTest.Hom.space (φ j)).left := by
    have e (i) : (stageSpec (l i) m ≫ (s i).point m) ≫ (PrismTest.Hom.space (φ i)).left =
        stageSpec (PrismTest.Hom.ring (φ i) ≫ l i) m ≫ t.point m :=
      (Category.assoc _ _ _).trans ((congrArg (stageSpec (l i) m ≫ ·)
        (PrismTest.Hom.point (φ i) m)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t.point m) (stageSpec_comp _ _ m))))
    exact (e i).trans ((congrArg (stageSpec · m ≫ t.point m) (hw i j)).trans (e j).symm)
  choose y hy using fun m => hP.lift _ (fun i => stageSpec (l i) m ≫ (s i).point m) (hz m)
  have hs (m : ℕ) : stageMap R m ≫ y (m+1) = y m := by
    refine hP.hom_ext _ _ _ fun i => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (stageMap R m ≫ ·) (hy (m+1) i)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (s i).point (m+1))
      (stageMap_naturality (l i) m)).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (stageSpec (l i) m ≫ ·) ((s i).point_compatible m)).trans (hy m i).symm
  let u := extend (s 0) (c 0) P (v 0) y (fun m => hy m 0) hs
  let κ (i) : s i ⟶ u :=
    { space := v i
      ring := l i
      delta := fun x => by
        let := (s i).delta
        exact (c i).hom.isDeltaMap.map_delta x
      point := fun m => hy m i }
  have hκ (i) : bareMap (κ i) = c i := bare_ext fun _ => rfl
  refine ⟨⟨u, Iso.refl C, κ, fun i => (hκ i).trans (Category.comp_id _).symm, ?_, ?_, ?_⟩⟩
  · intro i j
    refine test_ext ?_ (congrArg (fun k => k.left) (hP.base i j))
    exact (bareMap_comp _ _).trans ((congrArg (bareMap (φ i) ≫ ·) (hκ i)).trans ((hc i j).trans
      ((congrArg (bareMap (φ j) ≫ ·) (hκ j)).symm.trans (bareMap_comp _ _).symm)))
  · intro r g γ hg hγ
    obtain ⟨w, hw⟩ := hP.lift r.space.left (fun i => (PrismTest.Hom.space (g i)).left)
      fun i j => congrArg (fun k => (PrismTest.Hom.space k).left) (hg i j)
    let w' : r.space ⟶ P := MorphismProperty.Over.homMk w (by
      have e : P.hom = (v 0).left ≫ (s 0).space.hom := (MorphismProperty.Over.w (v 0)).symm
      rw [e, ← Category.assoc, hw 0]
      exact MorphismProperty.Over.w (PrismTest.Hom.space (g 0)))
    let γ' := extDesc (S := s 0) (g 0) γ (hγ 0)
    have hl' (i) : l i ≫ γ' = PrismTest.Hom.ring (g i) := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
      exact (toRing_comp (c i) γ x).symm.trans
        (congrArg (fun k : bare (s i) ⟶ bare r => k.hom.toRingHom x) (hγ i))
    have hr (m : ℕ) : r.point m ≫ w'.left = stageSpec γ' m ≫ y m := by
      refine hP.hom_ext _ _ _ fun i => ?_
      refine (Category.assoc _ _ _).trans ((congrArg (r.point m ≫ ·) (hw i)).trans
        ((PrismTest.Hom.point (g i) m).trans ?_))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (stageSpec γ' m ≫ ·) (hy m i)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ (s i).point m) ((congrArg (stageSpec · m) (hl' i)).symm.trans
        (stageSpec_comp _ _ m).symm)
    let W : u ⟶ r := fromExtend (v 0) y (fun m => hy m 0) hs (g 0) γ (hγ 0) w' hr
    refine ⟨W, fun i => test_ext ?_ (hw i), Category.id_comp _⟩
    exact (bareMap_comp _ _).trans ((congrArg (· ≫ γ) (hκ i)).trans (hγ i))
  · intro r w w' e e'
    refine test_ext ((Category.id_comp _).symm.trans (e'.trans (Category.id_comp _)))
      (hP.hom_ext _ _ _ fun i => ?_)
    exact congrArg (fun k => (PrismTest.Hom.space k).left) (e i)

end Family

end Amalgamation

end Masullo.ADIV.FibreEval
