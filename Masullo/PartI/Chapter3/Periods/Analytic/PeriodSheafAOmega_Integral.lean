module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Direct
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.RingTheory.WittVector.Teichmuller.Basic

/-!
# Integral coefficients on the analytic pro-étale site

Paper: Complete Theorem I.3.5.3.1, p. 102, BMS Definition 5.4.
The pro-extension takes the filtered colimit of integral functions. The
inverse limits defining the completed and tilted sheaves are taken *after*
sheafifying the finite reductions. This distinction matters away from the
affinoid perfectoid basis. The rings of sections can include the zero ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

section Integral

/-- Integral functions on the whole adic space, with pullback along adic maps. -/
@[expose] def adicPlus : AdicSpace.{0}ᵒᵖ ⥤ CommRingCat.{0} where
  obj X := CommRingCat.of (X.unop.obj.plusSubring ⊤)
  map f := CommRingCat.ofHom
    (((PreAdicSpace.toRingPresheafedSpaceHom f.unop.hom.toHom).c.app (op ⊤)).hom.restrict
      _ _ fun _ hx => f.unop.hom.plusSubring_le_comap ⊤ hx)
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)

local notation "D" => ObjectProperty.FullSubcategory (objects S)

variable (Γ : Cᵒᵖ ⥤ CommRingCat.{0})

/-- Paper: BMS §5.2. Extension of integral functions to inverse systems. -/
@[expose] def integralPresheaf : Dᵒᵖ ⥤ CommRingCat.{0} :=
  (objects S).ι.op ⋙ (Pro.extend Γ.rightOp).leftOp

/-- Evaluate on any admissible presentation, independently of representatives. -/
def integralOnTower {I : Type} [SmallCategory I] [IsCofiltered I] (U : I ⥤ C)
    (h : ∀ {i j} (f : i ⟶ j), S.transition (U.map f)) :
    (integralPresheaf S Γ).obj (op (ofTower S U h)) ≅ colimit (U.op ⋙ Γ) :=
  ((Pro.extendIso Γ.rightOp U ≪≫ limitRightOpIsoOpColimit (U.op ⋙ Γ)).unop).symm

/-- Restriction of the pro-extension to constant towers. -/
def integralOnConstant (X : C) :
    (integralPresheaf S Γ).obj (op ((ν S).obj X)) ≅ Γ.obj (op X) :=
  ((Pro.extendConst Γ.rightOp).app X).unop.symm

/-- The p-adic completion functor on integral section rings. -/
@[expose] def completeRing (p : ℕ) : CommRingCat.{0} ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of (AdicCompletion (Ideal.span {(p : R)}) R)
  map f := CommRingCat.ofHom (KummerTorus.extend p f.hom.toIntAlgHom).toRingHom
  map_id R := CommRingCat.hom_ext (RingHom.ext fun x =>
    KummerTorus.extend_id p (R := ℤ) (S := R) x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x =>
    (KummerTorus.extend_comp p g.hom.toIntAlgHom f.hom.toIntAlgHom x).symm)

/-- The presheaf of completed colimits on pro-objects. -/
@[expose] def completedColimit (p : ℕ) : Dᵒᵖ ⥤ CommRingCat.{0} :=
  integralPresheaf S Γ ⋙ completeRing p

/-- The completed colimit computation before imposing descent. -/
def completedOnTower (p : ℕ) {I : Type} [SmallCategory I] [IsCofiltered I] (U : I ⥤ C)
    (h : ∀ {i j} (f : i ⟶ j), S.transition (U.map f)) :
    (completedColimit S Γ p).obj (op (ofTower S U h)) ≅
      (completeRing p).obj (colimit (U.op ⋙ Γ)) :=
  (completeRing p).mapIso (integralOnTower S Γ U h)

/-- Change universe before sheafification on the large site. -/
@[expose] def liftRing : CommRingCat.{0} ⥤ CommRingCat.{1} where
  obj R := CommRingCat.of (ULift.{1} R)
  map f := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    (f.hom.comp ULift.ringEquiv.toRingHom))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

/-- Paper: BMS Definition 5.4(i). Integral structure sheaf. For adic charts
with forgetful functor F take Γ = F.op ⋙ adicPlus. -/
@[expose] def integralSheaf : Sheaf (ProEtaleSite S) CommRingCat.{1} :=
  (presheafToSheaf _ _).obj (integralPresheaf S Γ ⋙ liftRing)

/-- Reduction on rings, including rings in which the integer is invertible. -/
@[expose] def reduction (m : ℕ) : CommRingCat.{0} ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of (ModP R m)
  map f := CommRingCat.ofHom (ModP.map m f.hom)
  map_id _ := CommRingCat.hom_ext (ModP.map_id m)
  map_comp f g := CommRingCat.hom_ext (ModP.map_comp m g.hom f.hom)

section

private theorem precision_le (R : CommRingCat.{0}) (p n : ℕ) :
    Ideal.span {((p ^ (n+1) : ℕ) : R)} ≤ Ideal.span {((p ^ n : ℕ) : R)} := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, Nat.cast_pow, Nat.cast_pow]
  exact pow_dvd_pow _ n.le_succ

end

/-- Reduction from precision n+1 to precision n. -/
def precision (p n : ℕ) : reduction (p ^ (n + 1)) ⟶ reduction (p ^ n) where
  app R := CommRingCat.ofHom (Ideal.Quotient.factor (precision_le R p n))
  naturality R T f := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_))
    exact (congrArg (Ideal.Quotient.factor (precision_le T p n))
      (ModP.map_mk (p ^ (n+1)) f.hom x)).trans (ModP.map_mk (p ^ n) f.hom x).symm

/-- Sheafification of a construction on section rings. -/
@[expose] def onSections : (CommRingCat.{0} ⥤ CommRingCat.{0}) ⥤
    Sheaf (ProEtaleSite S) CommRingCat.{1} :=
  (Functor.whiskeringLeft _ _ _).obj (integralPresheaf S Γ) ⋙
    (Functor.whiskeringRight _ _ _).obj liftRing ⋙ presheafToSheaf _ _

/-- Paper: BMS Definition 5.4(iii). Completed integral structure sheaf. -/
@[expose] def completedSheaf (p : ℕ) : Sheaf (ProEtaleSite S) CommRingCat.{1} :=
  limit (Functor.ofOpSequence (X := fun n => reduction (p ^ n)) (precision p) ⋙
    onSections S Γ)

/-- Frobenius on the special fibre, allowing the empty open. -/
def specialFrob (p : ℕ) [hp : Fact p.Prime] : reduction p ⟶ reduction p where
  app R := CommRingCat.ofHom (R := ModP R p) (S := ModP R p)
    { toFun := fun x => x ^ p
      map_zero' := zero_pow hp.out.ne_zero
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_add' := fun x y => by
        by_cases h : IsUnit (p : R)
        · have : Subsingleton (ModP R p) :=
            Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr h)
          exact Subsingleton.elim _ _
        · let : Fact (¬IsUnit (p : R)) := ⟨h⟩
          exact add_pow_char x y p }
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x =>
    (map_pow (ModP.map p f.hom) x p).symm)

/-- Frobenius tower of the mod p sheaf. -/
@[expose] def tiltTower (p : ℕ) [Fact p.Prime] :
    ℕᵒᵖ ⥤ Sheaf (ProEtaleSite S) CommRingCat.{1} :=
  Functor.ofOpSequence (X := fun _ => (onSections S Γ).obj (reduction p))
    (fun _ => (onSections S Γ).map (specialFrob p))

/-- Paper: BMS Definition 5.4(v). Inverse Frobenius limit of integral functions mod p. -/
@[expose] def tiltedSheaf (p : ℕ) [Fact p.Prime] : Sheaf (ProEtaleSite S) CommRingCat.{1} :=
  limit (tiltTower S Γ p)

end Integral

section Scalars

variable (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => PreTilt O p.val

section

private def fromTerminal {B : Type 1} [Category.{0} B] {X : B} (t : IsTerminal X)
    (F : Bᵒᵖ ⥤ CommRingCat.{0}) {A : CommRingCat.{0}} (a : A ⟶ F.obj (op X)) :
    (Functor.const Bᵒᵖ).obj A ⟶ F where
  app Y := a ≫ F.map (t.from Y.unop).op
  naturality Y Z f := by
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, ← F.map_comp]
    exact congrArg (fun g : Z.unop ⟶ X => a ≫ F.map g.op)
      (t.hom_ext (t.from Z.unop) (f.unop ≫ t.from Y.unop))

end

/-- Structure map from the integral base, pulled back from the final object. -/
def integralBase : (Functor.const Dᵒᵖ).obj (CommRingCat.of O) ⟶ integralPresheaf S Γ :=
  fromTerminal (IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C)))
    (integralPresheaf S Γ) (CommRingCat.ofHom b ≫ (integralOnConstant S Γ (⊤_ C)).inv)

/-- The nth component of the tilted structure map before sheafification. -/
def tiltComponent (n : ℕ) :
    (Functor.const Dᵒᵖ).obj (CommRingCat.of T) ⟶ integralPresheaf S Γ ⋙ reduction p.val :=
  { app := fun X => CommRingCat.ofHom ((ModP.map p.val
      ((integralBase S Γ c b).app X).hom).comp (PreTilt.coeff n))
    naturality := by
      intro X Y f
      erw [Functor.const_obj_map, Category.id_comp]
      let a := integralBase S Γ c b
      have h := a.naturality f
      erw [Functor.const_obj_map, Category.id_comp] at h
      apply CommRingCat.hom_ext
      let r : T →+* ModP O p.val := PreTilt.coeff n
      change (ModP.map p.val (a.app Y).hom).comp r =
        (ModP.map p.val ((integralPresheaf S Γ).map f).hom).comp
          ((ModP.map p.val (a.app X).hom).comp r)
      rw [h, ← RingHom.comp_assoc, ← ModP.map_comp]
      rfl }

theorem tiltComponent_frob (n : ℕ) :
    tiltComponent S Γ c b (n+1) ≫ Functor.whiskerLeft (integralPresheaf S Γ)
      (specialFrob p.val) = tiltComponent S Γ c b n := by
  apply NatTrans.ext
  funext X
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  let f : ModP O p.val →+* ModP ((integralPresheaf S Γ).obj X) p.val :=
    ModP.map p.val ((integralBase S Γ c b).app X).hom
  let z : T := x
  change f (PreTilt.coeff (n + 1) z) ^ p.val = f (PreTilt.coeff n z)
  exact (map_pow f _ p.val).symm.trans (congrArg f (PreTilt.coeff_pow_p (x : T) n))

/-- The compatible reductions of the coefficients give a cone over the sheaf tower. -/
def baseCone : Cone (tiltTower S Γ p.val) where
  pt := (presheafToSheaf _ _).obj ((Functor.const Dᵒᵖ).obj (CommRingCat.of T) ⋙ liftRing)
  π := NatTrans.ofOpSequence (G := tiltTower S Γ p.val) (fun n => (presheafToSheaf _ _).map
    (Functor.whiskerRight (tiltComponent S Γ c b n) liftRing)) (by
      intro n
      simp only [tiltTower, Functor.ofOpSequence_map_homOfLE_succ]
      change 𝟙 _ ≫ _ = _ ≫ (presheafToSheaf _ _).map
        (Functor.whiskerRight (Functor.whiskerLeft (integralPresheaf S Γ)
          (specialFrob p.val)) liftRing)
      rw [Category.id_comp, ← Functor.map_comp, ← Functor.whiskerRight_comp,
        tiltComponent_frob])

/-- The natural map from the constant presheaf of tilted base integers. -/
def tiltBase : (Functor.const Dᵒᵖ).obj (liftRing.obj (CommRingCat.of T)) ⟶
    (tiltedSheaf S Γ p.val).obj :=
  toSheafify (ProEtaleSite S) ((Functor.const Dᵒᵖ).obj (CommRingCat.of T) ⋙ liftRing) ≫
    (limit.lift _ (baseCone S Γ c b)).hom

end Scalars

section Witt

variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}

/-- Functorial Witt vectors on arbitrary section rings. -/
@[expose] def witt (p : ℕ) [Fact p.Prime] : CommRingCat.{1} ⥤ CommRingCat.{1} where
  obj R := CommRingCat.of (WittVector p R)
  map f := CommRingCat.ofHom (WittVector.map f.hom)
  map_id R := CommRingCat.hom_ext (WittVector.map_id R)
  map_comp f g := CommRingCat.hom_ext (WittVector.map_comp f.hom g.hom)

section

private def wittCoordinates (p : ℕ) [Fact p.Prime] :
    witt p ⋙ forget CommRingCat ≅
      forget CommRingCat ⋙ coyoneda.obj (op (ULift.{1} ℕ : Type 1)) :=
  NatIso.ofComponents (fun R =>
    (show WittVector p R ≃ (ULift.{1} ℕ ⟶ (R : Type 1)) from
      { toFun := fun x => ↾fun i => x.coeff i.down
        invFun := fun f => WittVector.mk p fun i => f ⟨i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).toIso) (by intros; rfl)

end

/-- Witt vectors are already a sheaf. Descent holds coordinate by coordinate. -/
@[expose] def wittSheaf (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1}) :
    Sheaf J CommRingCat.{1} where
  obj := F.obj ⋙ witt p
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).mpr
    apply (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft F.obj
      (wittCoordinates p))).mpr
    exact Presheaf.isSheaf_comp_of_isSheaf _ (F.obj ⋙ forget CommRingCat)
      (coyoneda.obj (op (ULift.{1} ℕ : Type 1)))
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ _).mp F.property)

variable {A : Type 1} [CommRing A] (F : Sheaf J CommRingCat.{1})
    (a : (Functor.const Bᵒᵖ).obj (CommRingCat.of A) ⟶ F.obj)

/-- A compatible family of structure homomorphisms gives a sheaf of algebras. -/
@[expose] def algebraPresheaf : Bᵒᵖ ⥤ CommAlgCat.{1} A where
  obj X :=
    letI : Algebra A (F.obj.obj X) := (a.app X).hom.toAlgebra
    CommAlgCat.of A (F.obj.obj X)
  map {X Y} f := by
    letI : Algebra A (F.obj.obj X) := (a.app X).hom.toAlgebra
    letI : Algebra A (F.obj.obj Y) := (a.app Y).hom.toAlgebra
    refine CommAlgCat.ofHom (R := A) (X := F.obj.obj X) (Y := F.obj.obj Y)
      { (F.obj.map f).hom with commutes' := fun x => ?_ }
    have e := a.naturality f
    erw [Functor.const_obj_map, Category.id_comp] at e
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e.symm) x
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (F.obj.map_id X)) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (F.obj.map_comp f g)) x

/-- Bundling the algebra structure preserves the sheaf condition. -/
@[expose] def algebraSheaf : Sheaf J (CommAlgCat.{1} A) where
  obj := algebraPresheaf F a
  property := by
    let : PreservesLimits (forget (CommAlgCat.{1} A)) :=
      inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
        Under.forget _ ⋙ forget CommRingCat))
    apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget (CommAlgCat A))).mpr
    exact (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).mp F.property

end Witt

section Period

variable (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "T" => PreTilt 𝒪[Cyclo.C c] p.val

/-- Witt vectors of the tilted structure map, on all pro-étale objects at once. -/
def wittBase :
    (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} (Ainf c))) ⟶
      (wittSheaf p.val (tiltedSheaf S Γ p.val)).obj := by
  let u : (ULift.{1} (Ainf c)) →+* WittVector p.val (ULift.{1} T) :=
    (WittVector.map (ULift.ringEquiv (R := T)).symm.toRingHom).comp
      (ULift.ringEquiv (R := Ainf c)).toRingHom
  let a := tiltBase S Γ c b
  refine { app := fun X => CommRingCat.ofHom u ≫ (witt p.val).map (a.app X)
           naturality := ?_ }
  intro X Y f
  have e := a.naturality f
  erw [Functor.const_obj_map, Category.id_comp] at e
  erw [Functor.const_obj_map, Category.id_comp, e, Functor.map_comp, Category.assoc]
  rfl

/-- Paper: BMS Definition 5.4(vi). The Witt sheaf as an algebra over the period base,
before derived completion. -/
@[expose] def periodAlgebra : Sheaf (ProEtaleSite S) (CommAlgCat.{1} (ULift.{1} (Ainf c))) :=
  algebraSheaf (wittSheaf p.val (tiltedSheaf S Γ p.val)) (wittBase S Γ c b)

/-- Its underlying sheaf of modules, with the same restriction maps. -/
@[expose] def periodModule : Sheaf (ProEtaleSite S) (ModuleCat.{1} (ULift.{1} (Ainf c))) where
  obj := (periodAlgebra S Γ c b).obj ⋙
    forget₂ (CommAlgCat (ULift.{1} (Ainf c))) (AlgCat (ULift.{1} (Ainf c))) ⋙
    forget₂ (AlgCat (ULift.{1} (Ainf c))) (ModuleCat (ULift.{1} (Ainf c)))
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat (ULift.{1} (Ainf c))))).mpr
    exact (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mp
      (wittSheaf p.val (tiltedSheaf S Γ p.val)).property

end Period

section Regularity

open Ideal
open scoped nonZeroDivisors

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)

section Local

private theorem nat {P Q : Bᵒᵖ ⥤ CommRingCat.{1}} (α : P ⟶ Q) {X Y : Bᵒᵖ}
    (f : X ⟶ Y) (x : P.obj X) :
    (Q.map f).hom ((α.app X).hom x) = (α.app Y).hom ((P.map f).hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (α.naturality f).symm) x

private theorem descendAnnihilator (P : Bᵒᵖ ⥤ CommRingCat.{1})
    (F : P ⟶ P) (a : ∀ X, P.obj X)
    (ha : ∀ {X Y} (f : X ⟶ Y), (P.map f).hom (a X) = a Y)
    (h : ∀ X (x : P.obj X), a X * x = 0 → (F.app X).hom x = 0)
    (X : Bᵒᵖ) (x : (sheafify J P).obj X)
    (hx : ((toSheafify J P).app X).hom (a X) * x = 0) :
    ((sheafifyMap J F).app X).hom x = 0 := by
  let u := toSheafify J P
  let Q := sheafify J P
  let : Presheaf.IsLocallySurjective J u := Presheaf.isLocallySurjective_toSheafify' J P
  let : Presheaf.IsLocallyInjective J u := Presheaf.isLocallyInjective_toSheafify' J P
  have hQ := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mp
    ((presheafToSheaf J _).obj P).property
  have sep := (isSheaf_iff_isSheaf_of_type _ _).mp hQ
  apply (sep.isSeparated _ (Presheaf.imageSieve_mem J u x)).ext
  rintro Y f ⟨y, hy⟩
  change (u.app (op Y)).hom y = (Q.map f.op).hom x at hy
  have hn := (nat u f.op (a X)).symm
  rw [ha] at hn
  have e : (u.app (op Y)).hom (a (op Y) * y) = (u.app (op Y)).hom 0 := by
    rw [map_mul, hn, hy, ← map_mul, hx, map_zero, map_zero]
  change (Q.map f.op).hom (((sheafifyMap J F).app X).hom x) = (Q.map f.op).hom 0
  have ee := NatTrans.congr_app (toSheafify_naturality J F) (op Y)
  have en : ((sheafifyMap J F).app (op Y)).hom ((u.app (op Y)).hom y) =
      (u.app (op Y)).hom ((F.app (op Y)).hom y) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ee.symm) y
  rw [nat (sheafifyMap J F), ← hy, map_zero, en]
  apply (sep.isSeparated _ (Presheaf.equalizerSieve_mem J u _ _ e)).ext
  intro Z g hg
  change (P.map g.op).hom (a (op Y) * y) = (P.map g.op).hom 0 at hg
  rw [map_mul, ha, map_zero] at hg
  change (Q.map g.op).hom ((u.app (op Y)).hom ((F.app (op Y)).hom y)) = (Q.map g.op).hom 0
  rw [nat u, nat F, h _ _ hg, map_zero, map_zero]

end Local

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]

section Valuation

private theorem coeff_eventually (z : PreTilt O q) (hz : z ≠ 0) :
    ∃ m, ∀ n ≥ m, PreTilt.coeff n z ≠ 0 := by
  obtain ⟨m,hm⟩ : ∃ n, PreTilt.coeff n z ≠ 0 := by
    by_contra! e
    exact hz (PreTilt.ext fun n => (e n).trans (map_zero _).symm)
  refine ⟨m, fun n hn => ?_⟩
  induction hn with
  | refl => exact hm
  | step h ih =>
    intro he
    apply ih
    rw [← PreTilt.coeff_pow_p, he, zero_pow hp.out.ne_zero]

private theorem ann_frob {R : Type} [CommRing R] (hr : (q : R) ∈ R⁰)
    (f : O →+* R) (z : PreTilt O q) (n : ℕ) (hn : PreTilt.coeff n z ≠ 0)
    (x : ModP R q) (h : ModP.map q f (PreTilt.coeff (n+1) z) * x = 0) : x ^ q = 0 := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff (n+1) z)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hdiv : a ^ q ∣ (q : O) := by
    refine (ValuationRing.dvd_total _ _).resolve_right fun h' => hn ?_
    rw [← PreTilt.coeff_pow_p, ← ha, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact h'
  have h2 := map_dvd f ((pow_dvd_pow a hp.out.two_le).trans hdiv)
  rw [map_pow, map_natCast, sq] at h2
  obtain ⟨b,hb⟩ := h2
  rw [← ha, ModP.map_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨d,hd⟩ := h
  rw [hb] at hd hr
  have hy : y = f a * b * d := by
    apply (mul_cancel_left_mem_nonZeroDivisors (mul_mem_nonZeroDivisors.mp
      (mul_mem_nonZeroDivisors.mp hr).1).1).mp
    rw [hd, mul_assoc, mul_assoc, mul_assoc]
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hb]
  refine Dvd.dvd.trans ?_ (pow_dvd_pow y hp.out.two_le)
  rw [sq, hy]
  exact ⟨b * (d * d), by ac_rfl⟩

end Valuation

section Colimit

private theorem colimit_regular {I : Type} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ CommRingCat.{0}) (l : ℕ) (h : ∀ i, (l : F.obj i) ∈ (F.obj i)⁰) :
    (l : ↥(colimit F)) ∈ (↥(colimit F))⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  obtain ⟨i,y,rfl⟩ := Concrete.colimit_exists_rep F x
  have e : (colimit.ι F i).hom (l * y) = (colimit.ι F i).hom 0 := by
    rw [map_mul, map_natCast, map_zero]
    exact hx
  obtain ⟨k,f,g,hfg⟩ := Concrete.colimit_exists_of_rep_eq F (i := i) (j := i) _ _ e
  change (F.map f).hom (l * y) = (F.map g).hom 0 at hfg
  rw [map_mul, map_natCast, map_zero, mul_left_mem_nonZeroDivisors_eq_zero_iff (h k)] at hfg
  change (colimit.ι F i).hom y = 0
  rw [← colimit.w F f, CommRingCat.hom_comp, RingHom.comp_apply, hfg, map_zero]

end Colimit

variable (Γ : Cᵒᵖ ⥤ CommRingCat.{0})
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "D" => ObjectProperty.FullSubcategory (objects S)

theorem integral_regular (l : ℕ) (h : ∀ i, (l : Γ.obj i) ∈ (Γ.obj i)⁰) (X : Dᵒᵖ) :
    (l : (integralPresheaf S Γ).obj X) ∈ ((integralPresheaf S Γ).obj X)⁰ := by
  obtain ⟨I, _, _, U, hu, ⟨e⟩⟩ := X.unop.property
  let i : X.unop ≅ ofTower S U hu := ObjectProperty.isoMk _ e
  let t := ((integralPresheaf S Γ).mapIso i.op).symm ≪≫ integralOnTower S Γ U hu
  apply mem_nonZeroDivisors_of_injective t.commRingCatIsoToRingEquiv.injective
  rw [map_natCast]
  exact colimit_regular (U.op ⋙ Γ) l (fun i => h _)

local notation "T" => PreTilt O q
local notation "P" => (integralPresheaf S Γ ⋙ reduction q) ⋙ liftRing
local notation "L" => tiltTower S Γ q

private def coeffMap (n : ℕ) (X : Dᵒᵖ) :
    (tiltedSheaf S Γ q).obj.obj X →+* (sheafify (ProEtaleSite S) P).obj X :=
  ((limit.π L (op n)).hom.app X).hom

private theorem coeffMap_base (z : T) (n : ℕ) (X : Dᵒᵖ) :
    coeffMap (p := p) S Γ n X (((tiltBase S Γ c b).app X).hom (ULift.up z)) =
      ((toSheafify (ProEtaleSite S) P).app X).hom
        (ULift.up (((tiltComponent S Γ c b n).app X).hom z)) := by
  let a := Functor.whiskerRight (tiltComponent S Γ c b n) liftRing
  have e := congrArg (fun t => t.hom.app X)
    (limit.lift_π (baseCone S Γ c b) (op n))
  have he := NatTrans.congr_app (toSheafify_naturality (ProEtaleSite S) a) X
  let u := (toSheafify (ProEtaleSite S)
    ((Functor.const Dᵒᵖ).obj (CommRingCat.of T) ⋙ liftRing)).app X
  have h := congrArg (fun t => u ≫ t) e
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h.trans he.symm)) (ULift.up z)

private theorem coeffMap_frob (x : Dᵒᵖ) (y : (tiltedSheaf S Γ q).obj.obj x) (n : ℕ) :
    ((sheafifyMap (ProEtaleSite S) (Functor.whiskerRight
      (Functor.whiskerLeft (integralPresheaf S Γ) (specialFrob q)) liftRing)).app x).hom
      (coeffMap (p := p) S Γ (n+1) x y) = coeffMap (p := p) S Γ n x y := by
  have e := limit.w L (homOfLE n.le_succ).op
  rw [tiltTower, Functor.ofOpSequence_map_homOfLE_succ] at e
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun t => t.hom.app x) e)) y

/-- Nonzero tilted scalars act injectively on the inverse Frobenius
limit, assuming only p-torsion-freeness at finite levels. -/
theorem tilted_regular (h : ∀ i, (q : Γ.obj i) ∈ (Γ.obj i)⁰)
    (z : T) (hz : z ≠ 0) (X : Dᵒᵖ) :
    ((tiltBase S Γ c b).app X).hom (ULift.up z) ∈ ((tiltedSheaf S Γ q).obj.obj X)⁰ := by
  obtain ⟨m, hm⟩ := coeff_eventually c z hz
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  let F := Functor.whiskerRight
    (Functor.whiskerLeft (integralPresheaf S Γ) (specialFrob q)) liftRing
  have hhigh : ∀ n ≥ m, coeffMap (p := p) S Γ n X x = 0 := by
    intro n hn
    let a := Functor.whiskerRight (tiltComponent S Γ c b (n+1)) liftRing
    rw [← coeffMap_frob (p := p) S Γ X x n]
    refine descendAnnihilator (ProEtaleSite S) P F (fun Y => (a.app Y).hom (ULift.up z))
      (fun f => ?_) (fun Y y hy => ?_) X _ ?_
    · exact nat a f (ULift.up z)
    · exact congrArg ULift.up (ann_frob c (integral_regular S Γ q h Y)
        ((integralBase S Γ c b).app Y).hom z n (hm n hn) y.down (congrArg ULift.down hy))
    · have ex := congrArg (coeffMap (p := p) S Γ (n+1) X) hx
      rw [map_mul, coeffMap_base, map_zero] at ex
      exact ex
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X) (limit.isLimit L))
  rintro ⟨n⟩
  change coeffMap (p := p) S Γ n X x = coeffMap (p := p) S Γ n X 0
  rw [map_zero]
  have hl : ∀ k, coeffMap (p := p) S Γ (n+k) X x = 0 → coeffMap (p := p) S Γ n X x = 0 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro e
      apply ih
      rw [← Nat.add_assoc] at e
      rw [← coeffMap_frob (p := p) S Γ X x, e, map_zero]
  exact hl m (hhigh _ (Nat.le_add_left m n))

/-- Multiplication by a Teichmüller difference is injective if it is
injective on the special fibre. -/
theorem regularTeichSubOne (l : ℕ) [Fact l.Prime] {R : Type*} [CommRing R] [CharP R l]
    (a : R) (h : a - 1 ∈ R⁰) :
    WittVector.teichmuller l a - 1 ∈ (WittVector l R)⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  rw [sub_mul, one_mul, sub_eq_zero] at hx
  apply WittVector.ext
  intro i
  rw [WittVector.zero_coeff]
  apply (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem h (l ^ i))).mp
  rw [sub_pow_char_pow, one_pow, sub_mul, one_mul,
    ← WittVector.teichmuller_mul_coeff, hx, sub_self]

private theorem witt_regular {A B : Type*} [CommRing A] [CommRing B] (l : ℕ)
    [hl : Fact l.Prime] [CharP A l] (f : A →+* B)
    (e : A) (h : f (e - 1) ∈ B⁰) :
    WittVector.map f (WittVector.teichmuller l e - 1) ∈ (WittVector l B)⁰ := by
  rcases subsingleton_or_nontrivial B with hb|hb
  · exact mem_nonZeroDivisors_iff_left.mpr fun x _ =>
      WittVector.ext fun _ => Subsingleton.elim _ _
  let : CharP B l := (CharP.charP_iff_prime_eq_zero hl.out).mpr (by
    rw [← map_natCast f, CharP.cast_eq_zero A l, map_zero])
  rw [map_sub, WittVector.map_teichmuller, map_one]
  rw [map_sub, map_one] at h
  exact regularTeichSubOne l _ h

/-- Paper: BMS Definition 5.4(vi), p. 46. The Witt sheaf is μ-torsion-free
on every pro-object if the integral functions on the original site are
p-torsion-free. This also covers the zero ring on the empty open. -/
theorem sheafMu_regular (h : ∀ i, (q : Γ.obj i) ∈ (Γ.obj i)⁰) (X : Dᵒᵖ) :
    ((wittBase S Γ c b).app X).hom (ULift.up
      ((QBase.period c).q - (1 : (QBase.period c).P.obj.carrier))) ∈
      ((wittSheaf q (tiltedSheaf S Γ q)).obj.obj X)⁰ := by
  let f : T →+* (tiltedSheaf S Γ q).obj.obj X := ((tiltBase S Γ c b).app X).hom.comp
    (ULift.ringEquiv (R := T)).symm.toRingHom
  have hz : c.ε - 1 ≠ 0 := by
    intro he
    exact c.roots.2 (by rw [sub_eq_zero.mp he, map_one, map_one])
  have e := witt_regular q f c.ε (tilted_regular S c Γ b h _ hz X)
  exact e

/-- Multiplication by μ is injective on all sections of the module sheaf. -/
theorem periodModule_mu_injective (h : ∀ i, (q : Γ.obj i) ∈ (Γ.obj i)⁰) (X : Dᵒᵖ) :
    Function.Injective (fun x : (periodModule S Γ c b).obj.obj X =>
      (ULift.up ((QBase.period c).q - (1 : (QBase.period c).P.obj.carrier)) :
        ULift.{1} (Ainf c)) • x) :=
  fun _ _ e => (mul_cancel_left_mem_nonZeroDivisors (sheafMu_regular S c Γ b h X)).mp e

private theorem subring_regular {A : Type} [CommRing A] (l : ℕ) (B : Subring A)
    (h : IsUnit (l : A)) : (l : B) ∈ B⁰ := by
  apply mem_nonZeroDivisors_of_injective (f := B.subtype) (fun _ _ e => Subtype.ext e)
  rw [map_natCast]
  exact h.mem_nonZeroDivisors

/-- On analytic charts over a p-adic field one can check regularity in
the ambient ring of analytic functions, where p is a unit. -/
theorem adicPlus_regular (l : ℕ) (X : AdicSpace.{0}ᵒᵖ)
    (h : IsUnit (l : X.unop.obj.toRingPresheafedSpace.presheaf.obj (op ⊤))) :
    (l : adicPlus.obj X) ∈ (adicPlus.obj X)⁰ :=
  subring_regular l (X.unop.obj.plusSubring ⊤) h

section Evaluation

variable (X : (ObjectProperty.FullSubcategory (objects S))ᵒᵖ) {B : Type} [CommRing B] [Fact ¬IsUnit (p.val : B)]
    (e : ModP B p.val ≃+* ModP ((integralPresheaf S Γ).obj X) p.val)

/-- Reduction at a pro-object followed by sheafification, before taking the tilt. -/
def specialMap : ModP B q →+* (sheafify (ProEtaleSite S) P).obj X :=
  ((toSheafify (ProEtaleSite S) P).app X).hom.comp
    (ULift.ringEquiv.symm.toRingHom.comp e.toRingHom)

private theorem specialMap_frob (x : ModP B q) :
    ((sheafifyMap (ProEtaleSite S) (Functor.whiskerRight
      (Functor.whiskerLeft (integralPresheaf S Γ) (specialFrob q)) liftRing)).app X).hom
        (specialMap (p := p) S Γ X e x) = specialMap (p := p) S Γ X e (x ^ q) := by
  let F := Functor.whiskerRight
    (Functor.whiskerLeft (integralPresheaf S Γ) (specialFrob q)) liftRing
  have he := NatTrans.congr_app (toSheafify_naturality (ProEtaleSite S) F) X
  have r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he.symm) (ULift.up (e x))
  rw [map_pow]
  exact r.trans (map_pow ((toSheafify (ProEtaleSite S) P).app X).hom (ULift.up (e x)) q)

private def evaluationCone : Cone (L ⋙
     (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)) where
  pt := CommRingCat.of (ULift.{1} (PreTilt B q))
  π := NatTrans.ofOpSequence (G := L ⋙
       (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X))
    (fun n => CommRingCat.ofHom
      ((specialMap (p := p) S Γ X e).comp ((PreTilt.coeff n).comp ULift.ringEquiv.toRingHom)))
    (by
      intro n
      simp only [Functor.const_obj_map, Functor.comp_map, tiltTower,
        Functor.ofOpSequence_map_homOfLE_succ]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact ((specialMap_frob (p := p) S Γ X e (PreTilt.coeff (n+1) x.down)).trans
        (congrArg (specialMap (p := p) S Γ X e) (PreTilt.coeff_pow_p x.down n))).symm)

/-- Canonical map from the tilt of a completed colimit into the tilted
sheaf. Only the mod p comparison of the two *rings* is needed to define it. -/
def tiltEvaluation : PreTilt B q →+* (tiltedSheaf S Γ q).obj.obj X :=
  ((isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)
      (limit.isLimit L)).lift
    (evaluationCone (p := p) S Γ X e)).hom.comp ULift.ringEquiv.symm.toRingHom

private theorem coeff_eval (x : PreTilt B q) (n : ℕ) :
    coeffMap (p := p) S Γ n X (tiltEvaluation (p := p) S Γ X e x) =
      specialMap (p := p) S Γ X e (PreTilt.coeff n x) := by
  have he := (isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)
      (limit.isLimit L)).fac
    (evaluationCone (p := p) S Γ X e) (op n)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) (ULift.up x)

/-- Projection of the evaluation on the tilt at a specified Frobenius level. -/
theorem tiltEvaluation_coeff (x : PreTilt B q) (n : ℕ) :
    ((limit.π L (op n)).hom.app X).hom (tiltEvaluation (p := p) S Γ X e x) =
      ((toSheafify (ProEtaleSite S) P).app X).hom (ULift.up (e (PreTilt.coeff n x))) :=
  coeff_eval (p := p) S Γ X e x n

/-- Evaluation on Witt vectors, with the actual sheaf of Witt vectors as target. -/
def wittEvaluation : WittVector q (PreTilt B q) →+*
    (wittSheaf q (tiltedSheaf S Γ q)).obj.obj X :=
  WittVector.map (tiltEvaluation (p := p) S Γ X e)

/-- A sufficient finite-level criterion for the Witt evaluation isomorphism.
For the cokernel of the mod p comparison, it suffices that one Frobenius
kills it. No surjectivity of that comparison is required. -/
theorem wittEvaluation_bijective
    (hi : Function.Injective (specialMap (p := p) S Γ X e))
    (hf : ∀ y, ∃ x, specialMap (p := p) S Γ X e x =
      ((sheafifyMap (ProEtaleSite S) (Functor.whiskerRight
        (Functor.whiskerLeft (integralPresheaf S Γ) (specialFrob q)) liftRing)).app X).hom y) :
    Function.Bijective (wittEvaluation (p := p) S Γ X e) := by
  refine ⟨WittVector.map_injective _ ?_, WittVector.map_surjective _ ?_⟩
  · intro x y he
    apply PreTilt.ext
    intro n
    apply hi
    rw [← coeff_eval, ← coeff_eval, he]
  · intro y
    have hl (n : ℕ) : ∃ x, specialMap (p := p) S Γ X e x = coeffMap (p := p) S Γ n X y := by
      rw [← coeffMap_frob (p := p) S Γ X y n]
      exact hf _
    choose a ha using hl
    have hpw (n : ℕ) : a (n+1) ^ q = a n := by
      apply hi
      rw [← specialMap_frob, ha, coeffMap_frob, ha]
    let z : PreTilt B q := ⟨a, hpw⟩
    refine ⟨z, ?_⟩
    apply Concrete.isLimit_ext _ (isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X) (limit.isLimit L))
    rintro ⟨n⟩
    exact (coeff_eval (p := p) S Γ X e z n).trans (ha n)

/-- Compatibility of the evaluation map with the chosen integral base map. -/
theorem wittEvaluation_base (f : O →+* B)
    (hf : ∀ x, e (ModP.map q f x) = ModP.map q ((integralBase S Γ c b).app X).hom x)
    (w : Ainf c) :
    wittEvaluation (p := p) S Γ X e (WittVector.map (PreTilt.map q f) w) =
      ((wittBase S Γ c b).app X).hom (ULift.up w) := by
  have h (z : T) : tiltEvaluation (p := p) S Γ X e (PreTilt.map q f z) =
      ((tiltBase S Γ c b).app X).hom (ULift.up z) := by
    apply Concrete.isLimit_ext _ (isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X) (limit.isLimit L))
    rintro ⟨n⟩
    refine (coeff_eval (p := p) S Γ X e _ n).trans (Eq.trans ?_ (coeffMap_base S c Γ b z n X).symm)
    rw [PreTilt.coeff_map]
    exact congrArg (fun a => ((toSheafify (ProEtaleSite S) P).app X).hom (ULift.up a))
      (hf (PreTilt.coeff n z))
  exact WittVector.ext fun n => h (WittVector.coeff w n)

/-- The Witt comparison is induced by the comparison on the tilt. -/
theorem wittEvaluation_eq :
    wittEvaluation (p := p) S Γ X e =
      WittVector.map (tiltEvaluation (p := p) S Γ X e) := by rfl

/-- Naturality of the tilted evaluation under restriction along a morphism of pro-objects. -/
theorem tiltEvaluation_natural {Y : Dᵒᵖ} (r : X ⟶ Y)
    {B' : Type} [CommRing B'] [Fact ¬IsUnit (p.val : B')]
    (e' : ModP B' q ≃+* ModP ((integralPresheaf S Γ).obj Y) q) (f : B →+* B')
    (hf : ∀ z, e' (ModP.map q f z) =
      ModP.map q ((integralPresheaf S Γ).map r).hom (e z)) (x : PreTilt B q) :
    ((tiltedSheaf S Γ q).obj.map r).hom (tiltEvaluation (p := p) S Γ X e x) =
      tiltEvaluation (p := p) S Γ Y e' (PreTilt.map q f x) := by
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj Y) (limit.isLimit L))
  rintro ⟨n⟩
  let z := tiltEvaluation (p := p) S Γ X e x
  have hn := ConcreteCategory.congr_hom ((limit.π L (op n)).hom.naturality r) z
  change coeffMap (p := p) S Γ n Y (((tiltedSheaf S Γ q).obj.map r).hom z) =
    ((sheafify (ProEtaleSite S) P).map r).hom (coeffMap (p := p) S Γ n X z) at hn
  refine hn.trans (Eq.trans ?_ (coeff_eval (p := p) S Γ Y e' _ n).symm)
  dsimp only [z]
  rw [coeff_eval, PreTilt.coeff_map]
  have h := ConcreteCategory.congr_hom ((toSheafify (ProEtaleSite S) P).naturality r)
    (ULift.up (e (PreTilt.coeff n x)))
  exact h.symm.trans (congrArg (fun w => ((toSheafify (ProEtaleSite S) P).app Y).hom (ULift.up w))
    (hf (PreTilt.coeff n x)).symm)

/-- Values of the reduction map at a pro-object followed by sheafification. -/
theorem specialMap_apply (x : ModP B q) :
    specialMap (p := p) S Γ X e x =
      ((toSheafify (ProEtaleSite S) P).app X).hom (ULift.up (e x)) := by rfl

end Evaluation

end Regularity

section ScalarEquations
variable (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
local notation "D" => ObjectProperty.FullSubcategory (objects S)

/-- Compute the integral scalar map on a pro-object. -/
theorem integralBase_app (X : Dᵒᵖ) :
    (integralBase S Γ c b).app X =
      (CommRingCat.ofHom b ≫ (Pro.atConstant Γ.rightOp (⊤_ C)).unop) ≫
        (integralPresheaf S Γ).map
          ((IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))).from X.unop).op :=
  by rfl

/-- Witt coordinates of the constant scalar map. -/
theorem wittBase_coeff (X : Dᵒᵖ) (w : Ainf c) (i : ℕ) :
    WittVector.coeff (((wittBase S Γ c b).app X).hom (ULift.up w) :
      WittVector p.val ((tiltedSheaf S Γ p.val).obj.obj X)) i =
    ((tiltBase S Γ c b).app X).hom (ULift.up (WittVector.coeff w i)) := by rfl

/-- Project the tilted scalar map onto a single Frobenius level. -/
theorem tiltBase_proj (X : Dᵒᵖ) (z : PreTilt 𝒪[c.C] p.val) (n : ℕ) :
    ((limit.π (tiltTower S Γ p.val) (op n)).hom.app X).hom
        (((tiltBase S Γ c b).app X).hom (ULift.up z)) =
      ((toSheafify (ProEtaleSite S)
        ((integralPresheaf S Γ ⋙ reduction p.val) ⋙ liftRing)).app X).hom
        (ULift.up (ModP.map p.val ((integralBase S Γ c b).app X).hom
          (PreTilt.coeff (O := 𝒪[c.C]) (p := p.val) n z))) :=
  coeffMap_base S c Γ b z n X

end ScalarEquations

end Masullo.Foundations.PrismaticSite.AOmega
