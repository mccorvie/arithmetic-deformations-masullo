module

public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Finite Laurent coefficients

In the cone of multiplication by pʳ one may invert all elements that become
units after inverting the equation modulo p. These denominators are stable
under Frobenius. This avoids extending Frobenius to A[1/d] in characteristic
zero. The larger multiplicative set works simultaneously in every chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits TauCeti

universe u

variable {p : ℕ} [Fact p.Prime]

section Denominators

variable {A : Type u} [CommRing A] [DeltaRing p A] (I : Prism p A)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Simultaneous denominators for
the finite localizations. In any p-nilpotent algebra, inverting a generator
inverts every element in this set. -/
@[expose] def finiteDenoms : Submonoid A where
  carrier := {x | ∀ (B : Type u) [CommRing B] (f : A →+* B), IsNilpotent (p : B) →
    ∀ o : I.Orientation, IsUnit (f o.gen) → IsUnit (f x)}
  one_mem' := fun B _ f _ _ _ => (map_one f).symm ▸ isUnit_one
  mul_mem' := by
    intro a b ha hb B _ f hp o ho
    rw [map_mul]
    exact (ha B f hp o ho).mul (hb B f hp o ho)

theorem gen_mem_finiteDenoms (o : I.Orientation) : o.gen ∈ finiteDenoms I := by
  intro B _ f _ t ht
  obtain ⟨v, hv⟩ := t.exists_unit_mul_eq o
  rw [← hv, map_mul]
  exact (v.isUnit.map f).mul ht

/-- The universal property at finite level, including rings with p-torsion. -/
theorem inverts_finiteDenoms_iff {B : Type u} [CommRing B] (f : A →+* B)
    (hp : IsNilpotent (p : B)) (o : I.Orientation) :
    (∀ x ∈ finiteDenoms I, IsUnit (f x)) ↔ IsUnit (f o.gen) :=
  ⟨fun h => h _ (gen_mem_finiteDenoms I o), fun h _ hx => hx B f hp o h⟩

theorem frob_mem_finiteDenoms {x : A} (hx : x ∈ finiteDenoms I) :
    DeltaRing.frobenius p A x ∈ finiteDenoms I := by
  intro B _ f hp o ho
  have h := hx B f hp o ho
  rw [sub_eq_iff_eq_add.mp (DeltaRing.frobenius_sub_pow (p := p) x),
    map_add, map_mul, map_natCast, map_pow, add_comm]
  have hn : IsNilpotent ((p : B) * f (DeltaRing.delta p x)) := by
    obtain ⟨n, hn⟩ := hp
    exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩
  exact hn.isUnit_add_left_of_commute (h.pow p) (Commute.all _ _)

/-- An oriented fraction, with ambient localization independent of the generator. -/
@[expose] def orientedFraction {M : Type*} [AddCommGroup M] [Module A M]
    (o : I.Orientation) (x : M) (n : ℕ) : LocalizedModule (finiteDenoms I) M :=
  LocalizedModule.mk x (⟨o.gen, gen_mem_finiteDenoms I o⟩ ^ n)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. If d′ = v d, the same fraction
has numerator vⁿ x in the d′ chart. -/
theorem generatorChange {M : Type*} [AddCommGroup M] [Module A M]
    (o o' : I.Orientation) (v : Aˣ) (hv : o'.gen = v.val * o.gen) (x : M) (n : ℕ) :
    orientedFraction I o x n = orientedFraction I o' (v.val ^ n • x) n := by
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  rw [one_smul, one_smul]
  change o'.gen ^ n • x = o.gen ^ n • v.val ^ n • x
  rw [hv, mul_pow, mul_comm, mul_smul]

end Denominators

section Fractions

open LocalizedModule

variable {A : Type u} [CommRing A] (S : Submonoid A)

/-- Localization of modules, retaining the underlying additive group. -/
@[expose] def additiveLocalization : ModuleCat.{u} A ⥤ AddCommGrpCat.{u} where
  obj M := AddCommGrpCat.of (LocalizedModule S M)
  map {M N} f := AddCommGrpCat.ofHom
    (IsLocalizedModule.map S (mkLinearMap S M) (mkLinearMap S N) f.hom).toAddMonoidHom
  map_id M := by
    apply AddCommGrpCat.ext
    intro x
    refine induction_on (fun m s => ?_) x
    exact IsLocalizedModule.map_LocalizedModules S (LinearMap.id (R := A) (M := M)) m s
  map_comp {M N Q} f g := by
    apply AddCommGrpCat.ext
    intro x
    refine induction_on (fun m s => ?_) x
    exact (IsLocalizedModule.map_LocalizedModules S (g.hom.comp f.hom) m s).trans
      ((congrArg (IsLocalizedModule.map S (mkLinearMap S N) (mkLinearMap S Q) g.hom)
        (IsLocalizedModule.map_LocalizedModules S f.hom m s)).trans
          (IsLocalizedModule.map_LocalizedModules S g.hom _ s)).symm

instance instAdditiveLocalization : (additiveLocalization S).Additive where
  map_add {M N} f g := by
    apply AddCommGrpCat.ext
    intro x
    exact LinearMap.congr_fun (map_add
      (IsLocalizedModule.map S (mkLinearMap S M) (mkLinearMap S N)) f.hom g.hom) x

theorem additiveLocalization_mk {M N : ModuleCat.{u} A} (f : M ⟶ N) (m : M) (s : S) :
    (additiveLocalization S).map f (mk m s) = mk (f m) s :=
  IsLocalizedModule.map_LocalizedModules S f.hom m s

variable (σ : A →+* A)

/-- Apply the scalar twist to denominators. The numerator already lives
in the restricted module, so this is additive. -/
@[expose] def untwistFraction (h : ∀ x ∈ S, σ x ∈ S) (M : ModuleCat.{u} A) :
    (additiveLocalization S).obj ((ModuleCat.restrictScalars σ).obj M) ⟶
      (additiveLocalization S).obj M :=
  let t : S → S := fun s => ⟨σ s, h _ s.property⟩
  let F : ((ModuleCat.restrictScalars σ).obj M) × S → LocalizedModule S M :=
    fun a => mk a.1 (t a.2)
  have wd : ∀ a b, a ≈ b → F a = F b := by
    intro a b hab
    apply mk_eq.mpr
    obtain ⟨s, hs⟩ := hab
    exact ⟨t s, hs⟩
  AddCommGrpCat.ofHom {
    toFun := fun x => liftOn x F wd
    map_zero' := by
      rw [← zero_mk (1 : S), liftOn_mk]
      exact zero_mk _
    map_add' := by
      intro x y
      refine induction_on (fun m s => ?_) x
      refine induction_on (fun n v => ?_) y
      rw [mk_add_mk, liftOn_mk, liftOn_mk, liftOn_mk]
      dsimp only [F]
      erw [mk_add_mk, show t (s * v) = t s * t v from Subtype.ext (map_mul σ _ _)]
      rfl }

/-- Localization transports a semilinear morphism by m/s ↦ φ(m)/σ(s). -/
@[expose] def untwistLocalization (h : ∀ x ∈ S, σ x ∈ S) :
    ModuleCat.restrictScalars.{u} σ ⋙ additiveLocalization S ⟶ additiveLocalization S where
  app := untwistFraction S σ h
  naturality {M N} f := by
    apply AddCommGrpCat.ext
    intro x
    refine induction_on (fun m s => ?_) x
    change untwistFraction S σ h N ((additiveLocalization S).map
      ((ModuleCat.restrictScalars σ).map f) (mk m s)) =
        (additiveLocalization S).map f (untwistFraction S σ h M (mk m s))
    rw [additiveLocalization_mk]
    exact (additiveLocalization_mk S f m ⟨σ s, h _ s.property⟩).symm

end Fractions

end Masullo.Foundations.PrismaticSite
