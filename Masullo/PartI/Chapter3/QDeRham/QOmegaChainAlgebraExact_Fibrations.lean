module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Spans
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Fibrations_Imports

/-!
# Pullbacks of surjective weak equivalences of positive ℐ-algebras

Surjectivity is needed only at nonempty finite sets. At each such set
the pullback projection has the same acyclic kernel as the input map.
This proves positivity of the pullback before checking the algebra laws.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Spans

open CategoryTheory Limits Pretriangulated Masullo.ADII Masullo.ADII.Hab
  Masullo.ADII.Scholze Masullo.ADII.Higher IAlgebra
attribute [local instance] HasDerivedCategory.standard

local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Cx" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "FI" => (FintypeCat : Type 1)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

section
variable {A B C : Cx} (f : A ⟶ C) (g : B ⟶ C)

private def pairs (n : ℤ) : Submodule Habiro (A.X n × B.X n) where
  carrier := {x | f.f n x.1 = g.f n x.2}
  add_mem' := fun {x y} hx hy =>
    (map_add (f.f n).hom x.1 y.1).trans ((congrArg₂ (· + ·) hx hy).trans (map_add (g.f n).hom _ _).symm)
  zero_mem' := (map_zero (f.f n).hom).trans (map_zero (g.f n).hom).symm
  smul_mem' := fun a x hx =>
    (map_smul (f.f n).hom a x.1).trans ((congrArg (a • ·) hx).trans (map_smul (g.f n).hom _ _).symm)

private def level : Cx where
  X n := ModuleCat.of Habiro (pairs f g n)
  d n m := ModuleCat.ofHom {
    toFun := fun x => ⟨(A.d n m x.val.1, B.d n m x.val.2), by
      exact (ConcreteCategory.congr_hom (f.comm n m) x.val.1).symm.trans
        ((congrArg (C.d n m) x.property).trans (ConcreteCategory.congr_hom (g.comm n m) x.val.2))⟩
    map_add' x y := Subtype.ext (Prod.ext (map_add (A.d n m).hom _ _) (map_add (B.d n m).hom _ _))
    map_smul' a x := Subtype.ext (Prod.ext (map_smul (A.d n m).hom _ _) (map_smul (B.d n m).hom _ _)) }
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (A.shape i j h) x.val.1)
    (ConcreteCategory.congr_hom (B.shape i j h) x.val.2)))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (A.d_comp_d i j k) x.val.1)
    (ConcreteCategory.congr_hom (B.d_comp_d i j k) x.val.2)))

private def fst : level f g ⟶ A where
  f n := ModuleCat.ofHom ((LinearMap.fst Habiro _ _).comp (pairs f g n).subtype)
  comm' _ _ _ := rfl

private def snd : level f g ⟶ B where
  f n := ModuleCat.ofHom ((LinearMap.snd Habiro _ _).comp (pairs f g n).subtype)
  comm' _ _ _ := rfl

private def pair {D : Cx} (u : D ⟶ A) (v : D ⟶ B) (e : u ≫ f = v ≫ g) : D ⟶ level f g where
  f n := ModuleCat.ofHom (((u.f n).hom.prod (v.f n).hom).codRestrict (pairs f g n)
    (fun x => ConcreteCategory.congr_hom (congrArg (fun k : D ⟶ C => k.f n) e) x))
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (Prod.ext (ConcreteCategory.congr_hom (u.comm i j) x) (ConcreteCategory.congr_hom (v.comm i j) x)))

private theorem ext {D : Cx} {s t : D ⟶ level f g}
    (h : s ≫ fst f g = t ≫ fst f g) (k : s ≫ snd f g = t ≫ snd f g) : s = t := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (congrArg (fun z => z.f n) h) x)
    (ConcreteCategory.congr_hom (congrArg (fun z => z.f n) k) x)))

private theorem square : IsPullback (fst f g) (snd f g) f g := by
  have e : fst f g ≫ f = snd f g ≫ g := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => x.property)
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ e)
  exact PullbackCone.IsLimit.mk _ (fun s => pair f g s.fst s.snd s.condition)
    (fun _ => rfl) (fun _ => rfl) (fun s _ h k => ext f g h k)

private theorem iso_iff (u : A ⟶ C) [Epi u] :
    QuasiIso u ↔ IsZero (DerivedCategory.Q.obj (kernel u)) := by
  have se : (ShortComplex.mk _ _ (kernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel u) }
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (Triangle.isZero₁_iff_isIso₂ _ (DerivedCategory.triangleOfSES_distinguished se)).symm

private theorem fst_weak (hg : QuasiIso g) (he : ∀ n, Function.Surjective (g.f n)) :
    QuasiIso (fst f g) := by
  have : Epi g := HomologicalComplex.epi_of_epi_f _ fun n => (ModuleCat.epi_iff_surjective _).mpr (he n)
  have : Epi (fst f g) := Abelian.epi_fst_of_isLimit f g (square f g).isLimit
  have hi := isIso_kernel_map_of_isPullback (square f g)
  exact (iso_iff _).mpr (((iso_iff _).mp hg).of_iso (DerivedCategory.Q.mapIso (asIso (kernel.map _ _ _ _ (square f g).w))))

end

/-- A weak equivalence surjective degreewise at each positive level. -/
@[expose] public def Trivial {A B : CA} (u : A ⟶ B) : Prop :=
  ∀ (I : FI), Nonempty I → QuasiIso (u.app I) ∧ ∀ n, Function.Surjective ((u.app I).f n)

section
variable {A B C : CA} (f : A ⟶ C) (g : B ⟶ C)
local notation "P(" I ")" => level (f.app I) (g.app I)
local notation "l(" I ")" => fst (f.app I) (g.app I)
local notation "r(" I ")" => snd (f.app I) (g.app I)

private def rename {I J : FI} (u : I ↪ J) : P(I) ⟶ P(J) :=
  pair _ _ (l(I) ≫ A.rename u) (r(I) ≫ B.rename u) (by
    rw [Category.assoc, f.natural, ← Category.assoc, (square _ _).w, Category.assoc, Category.assoc,
      g.natural])

private theorem positive (hg : Trivial g) {I J : FI} (u : I ↪ J) (hi : Nonempty I) :
    QuasiIso (rename f g u) := by
  have hj : Nonempty J := hi.map u
  have := fst_weak (f.app J) (g.app J) (hg J hj).1 (hg J hj).2
  rw [← quasiIso_iff_comp_right _ l(J)]
  exact quasiIso_comp l(I) (A.rename u)
    (hφ := fst_weak _ _ (hg I hi).1 (hg I hi).2) (hφ' := A.positive u hi)

private def ops (hg : Trivial g) : ExternalProduct (CommRingCat.of Habiro) where
  level I := P(I)
  rename u := rename f g u
  rename_id I := by
    apply ext
    · change l(I) ≫ A.rename _ = 𝟙 _ ≫ _
      rw [A.rename_id, Category.comp_id, Category.id_comp]
    · change r(I) ≫ B.rename _ = 𝟙 _ ≫ _
      rw [B.rename_id, Category.comp_id, Category.id_comp]
  rename_comp {I J K} u v := by
    apply ext
    · rw [Category.assoc]
      change l(I) ≫ A.rename (u.trans v) = rename f g u ≫ l(J) ≫ A.rename v
      rw [A.rename_comp, ← Category.assoc, ← Category.assoc]
      rfl
    · rw [Category.assoc]
      change r(I) ≫ B.rename (u.trans v) = rename f g u ≫ r(J) ≫ B.rename v
      rw [B.rename_comp, ← Category.assoc, ← Category.assoc]
      rfl
  positive u hi := positive f g hg u hi
  unit := ⟨(A.unit, B.unit), f.unit.trans g.unit.symm⟩
  mul I J p q := LinearMap.mk₂ Habiro
    (fun x y => ⟨(A.mul I J p q x.val.1 y.val.1, B.mul I J p q x.val.2 y.val.2),
      (f.mul _ _ _ _ _ _).trans ((congrArg₂ (fun a b => C.mul I J p q a b)
        x.property y.property).trans (g.mul _ _ _ _ _ _).symm)⟩)
    (fun x y z => Subtype.ext (Prod.ext
      (LinearMap.congr_fun (map_add (A.mul I J p q) _ _) _)
      (LinearMap.congr_fun (map_add (B.mul I J p q) _ _) _)))
    (fun c x y => Subtype.ext (Prod.ext
      (LinearMap.congr_fun (map_smul (A.mul I J p q) c _) _)
      (LinearMap.congr_fun (map_smul (B.mul I J p q) c _) _)))
    (fun x y z => Subtype.ext (Prod.ext
      (map_add (A.mul I J p q x.val.1) _ _) (map_add (B.mul I J p q x.val.2) _ _)))
    (fun c x y => Subtype.ext (Prod.ext
      (map_smul (A.mul I J p q x.val.1) c _) (map_smul (B.mul I J p q x.val.2) c _)))

private theorem heq (I : FI) {p q : ℤ} (e : p = q) {x : (P(I)).X p} {y : (P(I)).X q}
    (ha : HEq x.val.1 y.val.1) (hb : HEq x.val.2 y.val.2) : HEq x y := by
  subst q
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq ha) (eq_of_heq hb)))

private theorem cast (I : FI) {p q : ℤ} (e : p = q) (x : (P(I)).X p) :
    (((P(I)).XIsoOfEq e).hom x).val =
      (((A.level I).XIsoOfEq e).hom x.val.1, ((B.level I).XIsoOfEq e).hom x.val.2) := by
  subst q
  rfl

private theorem laws (hg : Trivial g) : (ops f g hg).Laws where
  unit_closed := Subtype.ext (Prod.ext A.laws.unit_closed B.laws.unit_closed)
  natural u v p q x y := Subtype.ext (Prod.ext
    (A.laws.natural u v p q x.val.1 y.val.1) (B.laws.natural u v p q x.val.2 y.val.2))
  left_unit I p x := heq f g I (zero_add p)
    (A.laws.left_unit I p x.val.1) (B.laws.left_unit I p x.val.2)
  right_unit I p x := heq f g I (add_zero p)
    (A.laws.right_unit I p x.val.1) (B.laws.right_unit I p x.val.2)
  assoc I J K p q r x y z := heq f g sumI(I,sumI(J,K)) (add_assoc p q r)
    (A.laws.assoc I J K p q r x.val.1 y.val.1 z.val.1)
    (B.laws.assoc I J K p q r x.val.2 y.val.2 z.val.2)
  comm I J p q x y := heq f g sumI(J,I) (add_comm p q)
    (A.laws.comm I J p q x.val.1 y.val.1) (B.laws.comm I J p q x.val.2 y.val.2)
  leibniz I J p q x y := by
    apply Subtype.ext
    erw [Submodule.coe_add, Submodule.coe_smul_of_tower, cast, cast]
    exact Prod.ext (A.laws.leibniz I J p q x.val.1 y.val.1)
      (B.laws.leibniz I J p q x.val.2 y.val.2)

private def pb (hg : Trivial g) : CA where
  toExternalProduct := ops f g hg
  laws := laws f g hg

private def left (hg : Trivial g) : pb f g hg ⟶ A where
  app I := l(I)
  natural _ := rfl
  unit := rfl
  mul _ _ _ _ _ _ := rfl

private def right (hg : Trivial g) : pb f g hg ⟶ B where
  app I := r(I)
  natural _ := rfl
  unit := rfl
  mul _ _ _ _ _ _ := rfl

private theorem relation (hg : Trivial g) : left f g hg ≫ f = right f g hg ≫ g :=
  ChainAlgebra.Hom.ext (funext fun I => (square (f.app I) (g.app I)).w)

private def lift (hg : Trivial g) {T : CA} (a : T ⟶ A) (b : T ⟶ B) (e : a ≫ f = b ≫ g) : T ⟶ pb f g hg where
  app I := pair _ _ (a.app I) (b.app I) (congrArg (fun t => t.app I) e)
  natural {I J} u := by
    apply ext
    · exact a.natural u
    · exact b.natural u
  unit := Subtype.ext (Prod.ext a.unit b.unit)
  mul I J p q x y := Subtype.ext (Prod.ext (a.mul I J p q x y) (b.mul I J p q x y))

private theorem joint (hg : Trivial g) {T : CA} {a b : T ⟶ pb f g hg}
    (ha : a ≫ left f g hg = b ≫ left f g hg) (hb : a ≫ right f g hg = b ≫ right f g hg) :
    a = b :=
  ChainAlgebra.Hom.ext (funext fun I => ext _ _
    (congrArg (fun k => k.app I) ha) (congrArg (fun k => k.app I) hb))

end

section
variable {J : Type 1} [Category.{0} J] {A B C : J ⥤ CA}
  (f : A ⟶ C) (g : B ⟶ C)

private def diagram (hg : ∀ j, Trivial (g.app j)) : J ⥤ CA where
  obj j := pb (f.app j) (g.app j) (hg j)
  map {i j} k := lift _ _ (hg j) (left _ _ (hg i) ≫ A.map k)
    (right _ _ (hg i) ≫ B.map k) (by
      rw [Category.assoc, Category.assoc, f.naturality, g.naturality, ← Category.assoc, relation,
        Category.assoc])
  map_id i := by
    apply joint
    · change left (f.app i) _ (hg i) ≫ A.map _ = 𝟙 _ ≫ _
      rw [A.map_id, Category.id_comp, Category.comp_id]
    · change right (f.app i) _ (hg i) ≫ B.map _ = 𝟙 _ ≫ _
      rw [B.map_id, Category.id_comp, Category.comp_id]
  map_comp {i j k} a b := by
    apply joint
    · rw [Category.assoc _ _ (left (f.app k) _ (hg k))]
      change left (f.app i) _ (hg i) ≫ A.map _ =
        _ ≫ left (f.app j) _ (hg j) ≫ A.map b
      rw [A.map_comp, ← Category.assoc _ _ (A.map b), ← Category.assoc _ _ (A.map b)]
      rfl
    · rw [Category.assoc _ _ (right (f.app k) _ (hg k))]
      change right (f.app i) _ (hg i) ≫ B.map _ =
        _ ≫ right (f.app j) _ (hg j) ≫ B.map b
      rw [B.map_comp, ← Category.assoc _ _ (B.map b), ← Category.assoc _ _ (B.map b)]
      rfl

/-- The pullback projection is surjective and a weak equivalence at each
positive level. Compatible pairs admit lifts degree by degree. -/
public theorem pull (hg : ∀ j, Trivial (g.app j)) :
    ∃ (P : J ⥤ CA) (l : P ⟶ A) (r : P ⟶ B), l ≫ f = r ≫ g ∧ (∀ j, Trivial (l.app j)) ∧
      (∀ {S : J ⥤ CA} (a : S ⟶ A) (b : S ⟶ B), a ≫ f = b ≫ g →
        ∃ c : S ⟶ P, c ≫ l = a ∧ c ≫ r = b) ∧
      ∀ j (I : FI) n (x : ((A.obj j).level I).X n) (y : ((B.obj j).level I).X n),
        ((f.app j).app I).f n x = ((g.app j).app I).f n y →
        ∃ z : ((P.obj j).level I).X n, ((l.app j).app I).f n z = x ∧ ((r.app j).app I).f n z = y := by
  refine ⟨diagram f g hg, ⟨fun j => left _ _ (hg j), fun _ _ _ => rfl⟩,
    ⟨fun j => right _ _ (hg j), fun _ _ _ => rfl⟩,
    NatTrans.ext (funext fun j => relation _ _ (hg j)), ?_, ?_, ?_⟩
  · intro j I hI
    obtain ⟨h, he⟩ := hg j I hI
    refine ⟨fst_weak _ _ h he, fun n x => ?_⟩
    obtain ⟨y, hy⟩ := he n (((f.app j).app I).f n x)
    exact ⟨⟨(x,y), hy.symm⟩, rfl⟩
  · intro S a b e
    let c : S ⟶ diagram f g hg := {
      app j := lift _ _ (hg j) (a.app j) (b.app j) (congr_app e j)
      naturality i j u := by
        apply joint
        · erw [Category.assoc, Category.assoc]
          exact a.naturality u
        · erw [Category.assoc, Category.assoc]
          exact b.naturality u }
    exact ⟨c, NatTrans.ext (funext fun _ => rfl), NatTrans.ext (funext fun _ => rfl)⟩
  · exact fun j I n x y h => ⟨⟨(x,y), h⟩, rfl, rfl⟩

end
end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Spans
