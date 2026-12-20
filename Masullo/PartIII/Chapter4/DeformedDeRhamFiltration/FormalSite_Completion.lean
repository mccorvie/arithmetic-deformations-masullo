module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.Models
import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FormalSite_Completion_Imports

/-! The Milnor completion calculation used in Complete §III.4.2.4.3, p. 324.
The two cone directions can be exchanged, including the product and transition maps.
Restriction to the coefficient ring is along the constant-series map. -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory CategoryTheory.Limits CochainComplex
open CategoryTheory.Preadditive CochainComplex.mappingCone
open DerivedCategory Pretriangulated Opposite AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

-- The component calculation for exchanging cone directions follows
-- Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Descent.
section
variable {C : Type*} [Category* C] [Abelian C]
variable {K L M N : CochainComplex C ℤ} (f : K ⟶ L) (g : M ⟶ N)
  (a : K ⟶ M) (b : L ⟶ N)

private def coneLeft (i : ℤ) : K.X (i+1) ⟶ (mappingCone f).X i :=
  (inl f).v (i+1) i (by omega)
private def coneRight (i : ℤ) : L.X i ⟶ (mappingCone f).X i := (inr f).f i

private theorem coneComponentExt (i : ℤ) {Z : C} {u v : (mappingCone f).X i ⟶ Z}
    (hl : coneLeft f i ≫ u = coneLeft f i ≫ v) (hr : coneRight f i ≫ u = coneRight f i ≫ v) : u = v :=
  ext_from f (i+1) i rfl hl hr

private def coneComponentDesc (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    (mappingCone f).X i ⟶ Z :=
  (fst f).val.v i (i+1) rfl ≫ u + (snd f).v i i (add_zero _) ≫ v

@[reassoc] private theorem coneLeft_desc (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    coneLeft f i ≫ coneComponentDesc f i u v = u := by
  simp [coneLeft, coneComponentDesc]

@[reassoc] private theorem coneRight_desc (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    coneRight f i ≫ coneComponentDesc f i u v = v := by
  simp [coneRight, coneComponentDesc]

@[reassoc] private theorem coneLeft_diff (i : ℤ) :
    coneLeft f i ≫ (mappingCone f).d i (i+1) =
      f.f (i+1) ≫ coneRight f (i+1) - K.d (i+1) (i+1+1) ≫ coneLeft f (i+1) :=
  inl_v_d f (i+1) i (i+1+1) (by omega) (by omega)

@[reassoc] private theorem coneRight_diff (i : ℤ) :
    coneRight f i ≫ (mappingCone f).d i (i+1) = L.d i (i+1) ≫ coneRight f (i+1) := inr_f_d f _ _

@[reassoc] private theorem coneLeft_map (h : f ≫ b = a ≫ g) (i : ℤ) :
    coneLeft f i ≫ ((mappingCone.map f g a b h)).f i = a.f (i+1) ≫ coneLeft g i := by
  simp [coneLeft, mappingCone.map]

@[reassoc] private theorem coneRight_map (h : f ≫ b = a ≫ g) (i : ℤ) :
    coneRight f i ≫ ((mappingCone.map f g a b h)).f i = b.f i ≫ coneRight g i := by
  simp [coneRight, mappingCone.map]

/-- Exchange the two cone directions. The doubly shifted summand changes sign. -/
private def swapX (h : f ≫ b = a ≫ g) (i : ℤ) : (mappingCone (mappingCone.map f g a b h)).X i ⟶ (mappingCone (mappingCone.map a b f g h.symm)).X i :=
  coneComponentDesc (mappingCone.map f g a b h) i
    (coneComponentDesc f (i+1) (-(coneLeft a (i+1) ≫ coneLeft (mappingCone.map a b f g h.symm) i)) (coneLeft b i ≫ coneRight (mappingCone.map a b f g h.symm) i))
    (coneComponentDesc g i (coneRight a (i+1) ≫ coneLeft (mappingCone.map a b f g h.symm) i) (coneRight b i ≫ coneRight (mappingCone.map a b f g h.symm) i))

private theorem swap_comm (h : f ≫ b = a ≫ g) (i : ℤ) :
    swapX f g a b h i ≫ (mappingCone (mappingCone.map a b f g h.symm)).d i (i+1) =
    (mappingCone (mappingCone.map f g a b h)).d i (i+1) ≫ swapX f g a b h (i+1) := by
  apply coneComponentExt
  · apply coneComponentExt
    all_goals
      simp only [swapX, coneLeft_desc_assoc, coneRight_desc_assoc, coneLeft_desc, coneRight_desc,
        coneLeft_diff_assoc, coneRight_diff_assoc, coneLeft_diff, coneRight_diff, coneLeft_map_assoc, coneRight_map_assoc,
        sub_comp, comp_sub, neg_comp, comp_neg, Category.assoc]
    abel
  · apply coneComponentExt
    all_goals
      simp only [swapX, coneLeft_desc_assoc, coneRight_desc_assoc, coneLeft_desc, coneRight_desc,
        coneLeft_diff_assoc, coneRight_diff_assoc, coneLeft_diff, coneRight_diff, coneRight_map_assoc,
        sub_comp, comp_sub, Category.assoc]

private theorem swap_square (h : f ≫ b = a ≫ g) (i : ℤ) :
    swapX f g a b h i ≫ swapX a b f g h.symm i = 𝟙 _ := by
  apply coneComponentExt <;> apply coneComponentExt <;>
    simp only [swapX, coneLeft_desc_assoc, coneRight_desc_assoc, coneLeft_desc, coneRight_desc,
      Category.comp_id, neg_comp, Category.assoc, neg_neg]

private def swap (h : f ≫ b = a ≫ g) : mappingCone (mappingCone.map f g a b h) ≅ mappingCone (mappingCone.map a b f g h.symm) where
  hom := { f := swapX f g a b h
           comm' := fun i j hij => by
             obtain rfl : i + 1 = j := hij
             exact swap_comm f g a b h i }
  inv := { f := swapX a b f g h.symm
           comm' := fun i j hij => by
             obtain rfl : i + 1 = j := hij
             exact swap_comm a b f g h.symm i }
  hom_inv_id := HomologicalComplex.Hom.ext (funext fun i => swap_square f g a b h i)
  inv_hom_id := HomologicalComplex.Hom.ext (funext fun i => swap_square a b f g h.symm i)

end

section
variable {C : Type*} [Category* C] [Abelian C] [HasProductsOfShape ℕ C]
variable {K L : ℕ → CochainComplex C ℤ}

private def productConeMap (f : ∀ n, K n ⟶ L n) : mappingCone (Limits.Pi.map f) ⟶ ∏ᶜ (fun n => mappingCone (f n)) :=
  Pi.lift fun n => mappingCone.map _ _ (Pi.π K n) (Pi.π L n) (Pi.map_π f n)

private def evalProductIso (A : ℕ → CochainComplex C ℤ) (i : ℤ) :
    (∏ᶜ A).X i ≅ ∏ᶜ (fun n => (A n).X i) :=
  PreservesProduct.iso (HomologicalComplex.eval C (.up ℤ) i) A

private theorem evalProductIso_π (A : ℕ → CochainComplex C ℤ) (i : ℤ) (n : ℕ) :
    (evalProductIso A i).hom ≫ Pi.π (fun n => (A n).X i) n = (Pi.π A n).f i :=
  piComparison_comp_π (HomologicalComplex.eval C (.up ℤ) i) A n

@[reassoc] private theorem productConeMap_f_π (f : ∀ n, K n ⟶ L n) (i : ℤ) (n : ℕ) :
    (productConeMap f).f i ≫ (Pi.π (fun n => mappingCone (f n)) n).f i =
      (mappingCone.map (Limits.Pi.map f) (f n) (Pi.π K n) (Pi.π L n) (Pi.map_π f n)).f i := by
  change (productConeMap f ≫ Pi.π (fun n => mappingCone (f n)) n).f i = _
  rw [productConeMap, Pi.lift_comp_π]

private def productConeInvX (f : ∀ n, K n ⟶ L n) (i : ℤ) : (∏ᶜ (fun n => mappingCone (f n))).X i ⟶
    (mappingCone (Limits.Pi.map f)).X i :=
  Pi.lift (fun n => (Pi.π (fun n => mappingCone (f n)) n).f i ≫ (fst (f n)).val.v i (i+1) rfl) ≫
      (evalProductIso K (i+1)).inv ≫ coneLeft (Limits.Pi.map f) i +
    Pi.lift (fun n => (Pi.π (fun n => mappingCone (f n)) n).f i ≫ (snd (f n)).v i i (add_zero i)) ≫
      (evalProductIso L i).inv ≫ coneRight (Limits.Pi.map f) i

private theorem productCone_hom_inv (f : ∀ n, K n ⟶ L n) (i : ℤ) : (productConeMap f).f i ≫ productConeInvX f i = 𝟙 _ := by
  apply coneComponentExt
  · simp only [productConeInvX, comp_add]
    have h₁ : coneLeft (Limits.Pi.map f) i ≫ (productConeMap f).f i ≫ Pi.lift
        (fun n => (Pi.π (fun n => mappingCone (f n)) n).f i ≫ (fst (f n)).val.v i (i+1) rfl) =
        (evalProductIso K (i+1)).hom := by
      apply Pi.hom_ext
      intro n
      simp only [evalProductIso_π, Category.assoc, Pi.lift_comp_π, productConeMap_f_π_assoc, coneLeft_map_assoc]
      simp [coneLeft]
    have h₂ : coneLeft (Limits.Pi.map f) i ≫ (productConeMap f).f i ≫ Pi.lift
        (fun n => (Pi.π (fun n => mappingCone (f n)) n).f i ≫ (snd (f n)).v i i (add_zero i)) = 0 := by
      apply Pi.hom_ext
      intro n
      simp only [zero_comp, Category.assoc, Pi.lift_comp_π, productConeMap_f_π_assoc, coneLeft_map_assoc]
      simp [coneLeft]
    simp only [reassoc_of% h₁, reassoc_of% h₂, Iso.hom_inv_id_assoc, zero_comp, add_zero, Category.comp_id]
  · simp only [productConeInvX, comp_add]
    have h₁ : coneRight (Limits.Pi.map f) i ≫ (productConeMap f).f i ≫ Pi.lift
        (fun n => (Pi.π (fun n => mappingCone (f n)) n).f i ≫ (fst (f n)).val.v i (i+1) rfl) = 0 := by
      apply Pi.hom_ext
      intro n
      simp only [zero_comp, Category.assoc, Pi.lift_comp_π, productConeMap_f_π_assoc, coneRight_map_assoc]
      simp [coneRight]
    have h₂ : coneRight (Limits.Pi.map f) i ≫ (productConeMap f).f i ≫ Pi.lift
        (fun n => (Pi.π (fun n => mappingCone (f n)) n).f i ≫ (snd (f n)).v i i (add_zero i)) =
        (evalProductIso L i).hom := by
      apply Pi.hom_ext
      intro n
      simp only [evalProductIso_π, Category.assoc, Pi.lift_comp_π, productConeMap_f_π_assoc, coneRight_map_assoc]
      simp [coneRight]
    simp only [reassoc_of% h₁, reassoc_of% h₂, Iso.hom_inv_id_assoc, zero_comp, zero_add, Category.comp_id]

private theorem productCone_inv_hom (f : ∀ n, K n ⟶ L n) (i : ℤ) : productConeInvX f i ≫ (productConeMap f).f i = 𝟙 _ := by
  apply (cancel_mono (evalProductIso (fun n => mappingCone (f n)) i).hom).mp
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, evalProductIso_π, Category.id_comp, productConeMap_f_π]
  simp only [productConeInvX, add_comp, Category.assoc, coneLeft_map, coneRight_map]
  rw [← evalProductIso_π, ← evalProductIso_π]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π_assoc]
  rw [← comp_add]
  simp [coneLeft, coneRight, mappingCone.id_X]

private def productConeIso (f : ∀ n, K n ⟶ L n) : mappingCone (Limits.Pi.map f) ≅ ∏ᶜ (fun n => mappingCone (f n)) := by
  have : ∀ i, IsIso ((productConeMap f).f i) := fun i =>
    ⟨productConeInvX f i, productCone_hom_inv f i, productCone_inv_hom f i⟩
  have := HomologicalComplex.Hom.isIso_of_components (productConeMap f)
  exact asIso (productConeMap f)

end
section
variable {C : Type*} [Category* C] [Abelian C]

private theorem map_sub {K L K' L' : CochainComplex C ℤ}
    {f : K ⟶ L} {f' : K' ⟶ L'} {a a' : K ⟶ K'} {b b' : L ⟶ L'}
    (h : f ≫ b = a ≫ f') (h' : f ≫ b' = a' ≫ f') :
    mappingCone.map f f' a b h - mappingCone.map f f' a' b' h' =
      mappingCone.map f f' (a - a') (b - b')
        (by rw [Preadditive.comp_sub, Preadditive.sub_comp, h, h']) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.sub_f_apply, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomologicalComplex.comp_f, Preadditive.sub_comp, Preadditive.comp_sub]
  abel

private def coneIso {K L K' L' : CochainComplex C ℤ} {f : K ⟶ L} {g : K' ⟶ L'}
    (e : K ≅ K') (e' : L ≅ L') (h : f ≫ e'.hom = e.hom ≫ g) : mappingCone f ≅ mappingCone g where
  hom := mappingCone.map f g e.hom e'.hom h
  inv := mappingCone.map g f e.inv e'.inv (by
    rw [← cancel_mono e'.hom, Category.assoc, e'.inv_hom_id, Category.comp_id,
      Category.assoc, h, e.inv_hom_id_assoc])
  hom_inv_id := by rw [← mappingCone.map_comp]; simp only [e.hom_inv_id, e'.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by rw [← mappingCone.map_comp]; simp only [e.inv_hom_id, e'.inv_hom_id, mappingCone.map_id]

end

section
variable {C : Type*} [Category* C] [Abelian C] [HasProductsOfShape ℕ C]

private def difference {A : ℕ → CochainComplex C ℤ} (step : ∀ n, A (n+1) ⟶ A n) : (∏ᶜ A) ⟶ (∏ᶜ A) :=
  Pi.lift fun n => Pi.π A n - Pi.π A (n+1) ≫ step n

@[reassoc] private theorem difference_π {A : ℕ → CochainComplex C ℤ} (step : ∀ n, A (n+1) ⟶ A n) (n : ℕ) :
    difference step ≫ Pi.π A n = Pi.π A n - Pi.π A (n+1) ≫ step n := Pi.lift_comp_π _ _

variable {A B : ℕ → CochainComplex C ℤ}

private theorem difference_square (a : ∀ n, A (n+1) ⟶ A n)
    (b : ∀ n, B (n+1) ⟶ B n) (f : ∀ n, A n ⟶ B n) (h : ∀ n, a n ≫ f n = f (n+1) ≫ b n) : difference a ≫ Limits.Pi.map f = Limits.Pi.map f ≫ difference b := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.map_π, ← Category.assoc, difference_π, Preadditive.sub_comp,
    Category.assoc (Limits.Pi.map f), difference_π, Preadditive.comp_sub, Pi.map_π, Pi.map_π_assoc,
    Category.assoc, h]

private def milnorMap (a : ∀ n, A (n+1) ⟶ A n)
    (b : ∀ n, B (n+1) ⟶ B n) (f : ∀ n, A n ⟶ B n) (h : ∀ n, a n ≫ f n = f (n+1) ≫ b n) : mappingCocone (difference a) ⟶ mappingCocone (difference b) :=
  (mappingCone.map _ _ (Limits.Pi.map f) (Limits.Pi.map f) (difference_square a b f h))⟦(-1 : ℤ)⟧'

private def coneStep (a : ∀ n, A (n+1) ⟶ A n)
    (b : ∀ n, B (n+1) ⟶ B n) (f : ∀ n, A n ⟶ B n) (h : ∀ n, a n ≫ f n = f (n+1) ≫ b n) (n : ℕ) : mappingCone (f (n+1)) ⟶ mappingCone (f n) :=
  mappingCone.map _ _ (a n) (b n) (h n).symm

private theorem productConeSquare (a : ∀ n, A (n+1) ⟶ A n)
    (b : ∀ n, B (n+1) ⟶ B n) (f : ∀ n, A n ⟶ B n) (h : ∀ n, a n ≫ f n = f (n+1) ≫ b n) :
    mappingCone.map (Limits.Pi.map f) (Limits.Pi.map f) (difference a) (difference b)
      (difference_square a b f h).symm ≫ (productConeIso f).hom =
      (productConeIso f).hom ≫ difference (A := fun n => mappingCone (f n)) (coneStep a b f h) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc]
  change _ ≫ productConeMap f ≫ Pi.π _ n = productConeMap f ≫ difference _ ≫ Pi.π _ n
  rw [difference_π, Preadditive.comp_sub]
  simp only [productConeMap, Pi.lift_comp_π, Pi.lift_comp_π_assoc, coneStep,
    ← mappingCone.map_comp, difference_π, map_sub]

/-- The strict Milnor complex of a tower of cones is a cone of the induced Milnor map. -/
private def milnorConeIso (a : ∀ n, A (n+1) ⟶ A n)
    (b : ∀ n, B (n+1) ⟶ B n) (f : ∀ n, A n ⟶ B n) (h : ∀ n, a n ≫ f n = f (n+1) ≫ b n) : mappingCone (milnorMap a b f h) ≅ mappingCocone (difference (A := fun n => mappingCone (f n)) (coneStep a b f h)) :=
  (mappingCone.shiftIso (mappingCone.map (difference a) (difference b) (Limits.Pi.map f)
      (Limits.Pi.map f) (difference_square a b f h)) (-1 : ℤ)).symm ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (swap (difference a) (difference b) (Limits.Pi.map f)
      (Limits.Pi.map f) (difference_square a b f h) ≪≫
      coneIso (productConeIso f) (productConeIso f) (productConeSquare a b f h))

end
section
variable {C : Type*} [Category* C] [Abelian C]
variable {K L M N K' L' M' N' : CochainComplex C ℤ}
private theorem swap_naturality
    (f : K ⟶ L) (g : M ⟶ N) (a : K ⟶ M) (b : L ⟶ N) (h : f ≫ b = a ≫ g)
    (f' : K' ⟶ L') (g' : M' ⟶ N') (a' : K' ⟶ M') (b' : L' ⟶ N') (h' : f' ≫ b' = a' ≫ g')
    (u : K ⟶ K') (v : L ⟶ L') (x : M ⟶ M') (y : N ⟶ N')
    (h₁ : f ≫ v = u ≫ f') (h₂ : g ≫ y = x ≫ g') (h₃ : a ≫ x = u ≫ a') (h₄ : b ≫ y = v ≫ b')
    (hhor : mappingCone.map f g a b h ≫ mappingCone.map g g' x y h₂ =
      mappingCone.map f f' u v h₁ ≫ mappingCone.map f' g' a' b' h')
    (hver : mappingCone.map a b f g h.symm ≫ mappingCone.map b b' v y h₄ =
      mappingCone.map a a' u x h₃ ≫ mappingCone.map a' b' f' g' h'.symm) :
    mappingCone.map (mappingCone.map f g a b h) (mappingCone.map f' g' a' b' h')
      (mappingCone.map f f' u v h₁) (mappingCone.map g g' x y h₂) hhor ≫ (swap f' g' a' b' h').hom =
      (swap f g a b h).hom ≫ mappingCone.map (mappingCone.map a b f g h.symm)
        (mappingCone.map a' b' f' g' h'.symm) (mappingCone.map a a' u x h₃)
        (mappingCone.map b b' v y h₄) hver := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f]
  apply coneComponentExt <;> apply coneComponentExt <;>
    simp only [swap, swapX, coneLeft_desc_assoc, coneRight_desc_assoc, coneLeft_desc, coneRight_desc, coneLeft_map_assoc, coneRight_map_assoc,
      neg_comp, comp_neg, Category.assoc, coneLeft_map, coneRight_map]

end
section
variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [CommRing Λ] [Linear Λ C]
variable {K L K' L' : CochainComplex C ℤ}

private theorem scalar_comm (t : Λ) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (t • 𝟙 K) ≫ f = f ≫ (t • 𝟙 L) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private theorem cone_map_smul {f : K ⟶ L} {g : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'}
    (h : f ≫ b = a ≫ g) (t : Λ) :
    t • mappingCone.map f g a b h = mappingCone.map f g (t • a) (t • b)
      (by rw [Linear.comp_smul, Linear.smul_comp, h]) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.smul_f_apply, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f, Linear.smul_comp, Linear.comp_smul, smul_add]

private theorem cone_map_scalar (t : Λ) (f : K ⟶ L) :
    mappingCone.map f f (t • 𝟙 K) (t • 𝟙 L) (scalar_comm t f).symm = t • 𝟙 (mappingCone f) := by
  rw [← cone_map_smul (by rw [Category.comp_id, Category.id_comp]), mappingCone.map_id]

private def scalarCone (t : Λ) (K : CochainComplex C ℤ) := mappingCone (t • 𝟙 K)

private def scalarMap (t : Λ) (f : K ⟶ L) : scalarCone t K ⟶ scalarCone t L :=
  mappingCone.map _ _ f f (scalar_comm t f)

private theorem scalarMap_id (t : Λ) (K : CochainComplex C ℤ) : scalarMap t (𝟙 K) = 𝟙 _ :=
  mappingCone.map_id _

private theorem scalarMap_sub (t : Λ) (f g : K ⟶ L) : scalarMap t (f-g) = scalarMap t f - scalarMap t g :=
  (map_sub _ _).symm

private theorem scalarMap_smul (s t : Λ) (f : K ⟶ L) : scalarMap s (t • f) = t • scalarMap s f :=
  (cone_map_smul _ _).symm

private def scalarSwap (t : Λ) (f : K ⟶ L) : mappingCone (scalarMap t f) ≅ scalarCone t (mappingCone f) :=
  swap (t • 𝟙 K) (t • 𝟙 L) f f (scalar_comm t f) ≪≫
    eqToIso (congrArg (fun d : mappingCone f ⟶ mappingCone f => mappingCone d) (cone_map_scalar t f))

-- A scalar acts nilpotently on its own derived reduction, by exactness of the triangle.
private theorem scalarSquare_zero (t : Λ) (K : CochainComplex C ℤ) :
    (t*t) • 𝟙 (Q.obj (scalarCone t K)) = 0 := by
  let T := Q.mapTriangle.obj (mappingCone.triangle (t • 𝟙 K))
  have hT := mappingCone_triangle_distinguished (t • 𝟙 K)
  have h₁ : T.mor₁ = t • 𝟙 T.obj₁ := by
    change Q.map (t • 𝟙 K) = t • 𝟙 (Q.obj K)
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  have h₃ : t • T.mor₃ = 0 := by
    have h₀ := comp_distTriang_mor_zero₃₁ _ hT
    have hshift : T.mor₁⟦(1 : ℤ)⟧' = t • 𝟙 _ := by
      rw [h₁, Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
    rw [hshift, Linear.comp_smul, Category.comp_id] at h₀
    exact h₀
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ T hT (t • 𝟙 T.obj₃) (by
    rw [Linear.smul_comp, Category.id_comp, h₃])
  have h₂ := comp_distTriang_mor_zero₁₂ _ hT
  rw [h₁, Linear.smul_comp, Category.id_comp] at h₂
  change (t*t) • 𝟙 T.obj₃ = 0
  rw [mul_smul, hs, ← Linear.comp_smul, h₂, comp_zero]

private theorem scalarDifference_red_quasiIso (t : Λ) (K : CochainComplex C ℤ) (u : K ⟶ K) :
    QuasiIso (scalarMap t (𝟙 K - t • u)) := by
  rw [← isIso_Q_map_iff_quasiIso, scalarMap_sub, scalarMap_smul, scalarMap_id,
    Functor.map_sub, CategoryTheory.Functor.map_id, Functor.Linear.map_smul]
  let x : End (Q.obj (scalarCone t K)) := End.of (t • Q.map (scalarMap t u))
  have hx : x * x = 0 := by
    apply End.ext
    change (t • Q.map (scalarMap t u)) ≫ (t • Q.map (scalarMap t u)) = 0
    rw [Linear.smul_comp, Linear.comp_smul, ← mul_smul, ← Category.id_comp (Q.map (scalarMap t u) ≫ Q.map (scalarMap t u)),
      ← Linear.smul_comp, scalarSquare_zero, zero_comp]
  have h₀ : IsUnit (1 - x) := IsNilpotent.isUnit_one_sub ⟨2, by simpa only [pow_two] using hx⟩
  exact (isUnit_iff_isIso (1 - x)).mp h₀

end
section
variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [CommRing Λ] [Linear Λ C]
variable [HasProductsOfShape ℕ C]

private theorem scalarMilnor_quasiIso (t : Λ) {A : ℕ → CochainComplex C ℤ}
    (step : ∀ n, A (n+1) ⟶ A n) :
    QuasiIso (t • 𝟙 (mappingCocone (difference (fun n => t • step n)))) := by
  let P := ∏ᶜ A
  let u : P ⟶ P := Pi.lift fun n => Pi.π A (n+1) ≫ step n
  have hd : difference (fun n => t • step n) = 𝟙 P - t • u := by
    apply Pi.hom_ext
    intro n
    rw [difference_π, Preadditive.sub_comp, Category.id_comp, Linear.smul_comp, Pi.lift_comp_π,
      Linear.comp_smul]
  rw [hd]
  let d := 𝟙 P - t • u
  have hqi := scalarDifference_red_quasiIso t P u
  have hz := (Triangle.isZero₃_iff_isIso₁ _ (mappingCone_triangle_distinguished (scalarMap t d))).mpr
    ((isIso_Q_map_iff_quasiIso _ _).mpr hqi)
  have hz' : IsZero (Q.obj (scalarCone t (mappingCone d))) := hz.of_iso (Q.mapIso (scalarSwap t d)).symm
  have hqi' : QuasiIso (t • 𝟙 (mappingCone d)) :=
    (isIso_Q_map_iff_quasiIso _ _).mp ((Triangle.isZero₃_iff_isIso₁ _
      (mappingCone_triangle_distinguished (t • 𝟙 (mappingCone d)))).mp hz')
  change QuasiIso (t • 𝟙 ((mappingCone d)⟦(-1 : ℤ)⟧))
  have hshift : (t • 𝟙 (mappingCone d))⟦(-1 : ℤ)⟧' =
      t • 𝟙 ((mappingCone d)⟦(-1 : ℤ)⟧) := by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  rw [← hshift, CochainComplex.quasiIso_shift_iff]
  exact hqi'

private theorem pair_red_elem (s t : Λ) (K : CochainComplex C ℤ) :
    Nonempty (Q.obj (scalarCone t (derivedElemCompletion s K)) ≅
      Q.obj (scalarCone t (derivedPairCompletion s t K))) := by
  let A := derivedElemStage s K
  let b := derivedElemStep s K
  let a (n : ℕ) := t • b n
  let f (n : ℕ) : A n ⟶ A n := t ^ (n+1) • 𝟙 _
  have h (n : ℕ) : a n ≫ f n = f (n+1) ≫ b n := by
    simp only [a, f, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, pow_succ' t (n+1)]
    rw [Category.comp_id, mul_comm (t ^ (n+1)) t]
  let g := milnorMap a b f h
  have he : difference b = derivedElemOneMinusShift s K := by
    apply Pi.hom_ext
    intro n
    rw [difference_π, derivedElemOneMinusShift_π]
  have hp : difference (A := fun n => mappingCone (f n)) (coneStep a b f h) = derivedPairOneMinusShift s t K := by
    apply Pi.hom_ext
    intro n
    have hs : coneStep a b f h n = derivedPairStep s t K n := by
      rw [derivedPairStep_def]
      rfl
    exact (difference_π (A := fun j => mappingCone (f j)) (coneStep a b f h) n).trans
      ((congrArg (fun u : mappingCone (f (n+1)) ⟶ mappingCone (f n) =>
        Pi.π (fun j => mappingCone (f j)) n - Pi.π (fun j => mappingCone (f j)) (n+1) ≫ u) hs).trans
        (derivedPairOneMinusShift_π s t K n).symm)
  let z : mappingCone g ≅ derivedPairCompletion s t K := milnorConeIso a b f h ≪≫
    eqToIso (congrArg (fun d : (∏ᶜ derivedPairStage s t K) ⟶ (∏ᶜ derivedPairStage s t K) => mappingCocone d) hp)
  have hz : IsZero (Q.obj (scalarCone t (mappingCocone (difference a)))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (mappingCone_triangle_distinguished _)).mpr
      ((isIso_Q_map_iff_quasiIso _ _).mpr (scalarMilnor_quasiIso t b))
  have hi : IsIso (Q.map (mappingCone.inr (scalarMap t g))) :=
    (Triangle.isZero₁_iff_isIso₂ _ (mappingCone_triangle_distinguished (scalarMap t g))).mp hz
  let e : mappingCocone (difference b) ≅ derivedElemCompletion s K :=
    eqToIso (congrArg (fun d : (∏ᶜ A) ⟶ (∏ᶜ A) => mappingCocone d) he)
  exact ⟨Q.mapIso (coneIso e.symm e.symm (scalar_comm t e.inv)) ≪≫
    @asIso _ _ _ _ _ hi ≪≫ Q.mapIso (scalarSwap t g) ≪≫
    Q.mapIso (coneIso z z (scalar_comm t z.hom))⟩

end
section
variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [CommRing Λ] [Linear Λ C]
variable {K L K' L' : CochainComplex C ℤ}

private theorem cone_transport {f f' : K ⟶ L} {g g' : K' ⟶ L'} {a a' : K ⟶ K'} {b b' : L ⟶ L'}
    (w : f ≫ b = a ≫ g) (w' : f' ≫ b' = a' ≫ g')
    (hf : f = f') (hg : g = g') (ha : a = a') (hb : b = b') :
    mappingCone.map f g a b w ≫ eqToHom (congrArg (fun u : K' ⟶ L' => mappingCone u) hg) =
      eqToHom (congrArg (fun u : K ⟶ L => mappingCone u) hf) ≫ mappingCone.map f' g' a' b' w' := by
  subst f' g' a' b'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem cone_transport_inv {f f' : K ⟶ L} {g g' : K' ⟶ L'} {a a' : K ⟶ K'} {b b' : L ⟶ L'}
    (w : f ≫ b = a ≫ g) (w' : f' ≫ b' = a' ≫ g')
    (hf : f = f') (hg : g = g') (ha : a = a') (hb : b = b') :
    mappingCone.map f' g' a' b' w' ≫ (eqToIso (congrArg (fun u : K' ⟶ L' => mappingCone u) hg)).inv =
      (eqToIso (congrArg (fun u : K ⟶ L => mappingCone u) hf)).inv ≫ mappingCone.map f g a b w := by
  subst f' g' a' b'
  simp only [eqToIso_refl, Iso.refl_inv, Category.comp_id, Category.id_comp]

private theorem scalarSwap_nat (t : Λ) (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (w : f ≫ b = a ≫ g) (w' : scalarMap t f ≫ scalarMap t b = scalarMap t a ≫ scalarMap t g) :
    mappingCone.map (scalarMap t f) (scalarMap t g) (scalarMap t a) (scalarMap t b) w' ≫ (scalarSwap t g).hom =
      (scalarSwap t f).hom ≫ scalarMap t (mappingCone.map f g a b w) := by
  let d := mappingCone.map f g a b w
  have hw : mappingCone.map f f (t • 𝟙 K) (t • 𝟙 L) (scalar_comm t f).symm ≫ d =
      d ≫ mappingCone.map g g (t • 𝟙 K') (t • 𝟙 L') (scalar_comm t g).symm := by
    rw [cone_map_scalar, cone_map_scalar, scalar_comm]
  have e := swap_naturality (t • 𝟙 K) (t • 𝟙 L) f f (scalar_comm t f)
    (t • 𝟙 K') (t • 𝟙 L') g g (scalar_comm t g)
    a a b b (scalar_comm t a) (scalar_comm t b) w w w' hw
  dsimp only [scalarSwap, Iso.trans, scalarMap, scalarCone]
  rw [← Category.assoc, e, Category.assoc, Category.assoc]
  apply congrArg (fun u => (swap (t • 𝟙 K) (t • 𝟙 L) f f (scalar_comm t f)).hom ≫ u)
  exact cone_transport hw (scalar_comm t d) (cone_map_scalar t f) (cone_map_scalar t g) rfl rfl

variable [HasProductsOfShape ℕ C]

private def elemSwap (s t : Λ) (K : CochainComplex C ℤ) (n : ℕ) :
    derivedElemStage s (scalarCone t K) n ≅ scalarCone t (derivedElemStage s K n) :=
  (eqToIso (congrArg (fun u : scalarCone t K ⟶ scalarCone t K => mappingCone u)
    ((scalarMap_smul t (s ^ (n+1)) (𝟙 K)).trans (congrArg _ (scalarMap_id t K))))).symm ≪≫
    scalarSwap t ((s ^ (n+1)) • 𝟙 K)

private theorem elemSwap_nat (s t : Λ) (K : CochainComplex C ℤ) (n : ℕ) :
    derivedElemStep s (scalarCone t K) n ≫ (elemSwap s t K n).hom =
      (elemSwap s t K (n+1)).hom ≫ scalarMap t (derivedElemStep s K n) := by
  let f := (s ^ (n+2)) • 𝟙 K
  let g := (s ^ (n+1)) • 𝟙 K
  let a := s • 𝟙 K
  have w : f ≫ 𝟙 K = a ≫ g := by
    simp only [f, g, a, Linear.comp_smul, Category.comp_id, smul_smul, pow_succ s (n+1)]
  have w' : scalarMap t f ≫ scalarMap t (𝟙 K) = scalarMap t a ≫ scalarMap t g := by
    simp only [f, g, a, scalarMap_smul, scalarMap_id, Linear.comp_smul, Category.comp_id,
      smul_smul, pow_succ s (n+1)]
  have e := scalarSwap_nat t f g a (𝟙 K) w w'
  rw [derivedElemStep_def, derivedElemStep_def]
  dsimp only [elemSwap, Iso.trans, Iso.symm]
  have e' := cone_transport_inv w' (show ((s ^ (n+2)) • 𝟙 (scalarCone t K)) ≫ 𝟙 _ =
      (s • 𝟙 _) ≫ ((s ^ (n+1)) • 𝟙 (scalarCone t K)) by
        simp only [Linear.comp_smul, Category.comp_id, smul_smul, pow_succ s (n+1)])
      ((scalarMap_smul t (s ^ (n+2)) (𝟙 K)).trans (congrArg _ (scalarMap_id t K)))
      ((scalarMap_smul t (s ^ (n+1)) (𝟙 K)).trans (congrArg _ (scalarMap_id t K)))
      ((scalarMap_smul t s (𝟙 K)).trans (congrArg _ (scalarMap_id t K))) (scalarMap_id t K)
  -- Transport both sides of the cone-natural square along the equations for scalar maps.
  dsimp only [derivedElemStage, f, g, a] at e e' ⊢
  simp only [Category.assoc, reassoc_of% e', e]

end
section
variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [CommRing Λ] [Linear Λ C]
variable [HasProductsOfShape ℕ C]

private def milnorCongr {A B : ℕ → CochainComplex C ℤ} (a : ∀ n, A (n+1) ⟶ A n)
    (b : ∀ n, B (n+1) ⟶ B n) (e : ∀ n, A n ≅ B n)
    (h : ∀ n, a n ≫ (e n).hom = (e (n+1)).hom ≫ b n) :
    mappingCocone (difference a) ≅ mappingCocone (difference b) :=
  (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (coneIso (Pi.mapIso e) (Pi.mapIso e)
    (difference_square a b (fun n => (e n).hom) h))

private theorem milnorMap_scalar (t : Λ) {A : ℕ → CochainComplex C ℤ} (b : ∀ n, A (n+1) ⟶ A n) :
    milnorMap b b (fun n => t • 𝟙 (A n)) (fun n => (scalar_comm t (b n)).symm) =
      t • 𝟙 (mappingCocone (difference b)) := by
  have hp : Limits.Pi.map (fun n => t • 𝟙 (A n)) = t • 𝟙 (∏ᶜ A) := by
    apply Pi.hom_ext
    intro n
    rw [Pi.map_π, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have he (p : (∏ᶜ A) ⟶ (∏ᶜ A)) (h : difference b ≫ p = p ≫ difference b) (hp : p = t • 𝟙 _) :
      mappingCone.map (difference b) (difference b) p p h = t • 𝟙 (mappingCone (difference b)) := by
    subst p
    exact cone_map_scalar t _
  simp only [milnorMap, he _ _ hp, Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  rfl

private def elem_completion_cone (s t : Λ) (K : CochainComplex C ℤ) :
    scalarCone t (derivedElemCompletion s K) ≅ derivedElemCompletion s (scalarCone t K) := by
  let A := derivedElemStage s K
  let b := derivedElemStep s K
  let f (n : ℕ) : A n ⟶ A n := t • 𝟙 _
  have h (n : ℕ) : b n ≫ f n = f (n+1) ≫ b n := (scalar_comm t (b n)).symm
  let B := fun n => scalarCone t (A n)
  let u (n : ℕ) : B (n+1) ⟶ B n := scalarMap t (b n)
  have he : difference b = derivedElemOneMinusShift s K := by
    apply Pi.hom_ext
    intro n
    rw [difference_π, derivedElemOneMinusShift_π]
  let e : mappingCocone (difference b) ≅ derivedElemCompletion s K :=
    eqToIso (congrArg (fun d : (∏ᶜ A) ⟶ (∏ᶜ A) => mappingCocone d) he)
  have he' : difference (derivedElemStep s (scalarCone t K)) =
      derivedElemOneMinusShift s (scalarCone t K) := by
    apply Pi.hom_ext
    intro n
    rw [difference_π, derivedElemOneMinusShift_π]
  let e' : mappingCocone (difference (derivedElemStep s (scalarCone t K))) ≅
      derivedElemCompletion s (scalarCone t K) :=
    eqToIso (congrArg (fun d : (∏ᶜ derivedElemStage s (scalarCone t K)) ⟶ _ => mappingCocone d) he')
  let e'' : mappingCone (milnorMap b b f h) ≅ scalarCone t (mappingCocone (difference b)) :=
    eqToIso (congrArg (fun u : mappingCocone (difference b) ⟶ mappingCocone (difference b) => mappingCone u)
      (milnorMap_scalar t b))
  exact coneIso e.symm e.symm (scalar_comm t e.inv) ≪≫ e''.symm ≪≫ milnorConeIso b b f h ≪≫
    (milnorCongr (derivedElemStep s (scalarCone t K)) u (elemSwap s t K) (elemSwap_nat s t K)).symm ≪≫ e'

end

section
variable {C : Type*} [Category* C] [Abelian C]

private theorem coneKInjective {K L : CochainComplex C ℤ} [K.IsKInjective] [L.IsKInjective]
    (f : K ⟶ L) : (mappingCone f).IsKInjective := by
  apply (isKInjective_iff_rightOrthogonal _).mpr
  exact (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.ext_of_isTriangulatedClosed₃
    _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
    (IsKInjective.rightOrthogonal K) (IsKInjective.rightOrthogonal L)

private theorem coneMap_quasiIso {K L K' L' : CochainComplex C ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (w : f ≫ b = a ≫ g) [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.map f g a b w) := by
  rw [← isIso_Q_map_iff_quasiIso]
  exact isIso₃_of_isIso₁₂ (Q.mapTriangle.map (mappingCone.triangleMap f g a b w))
    (mappingCone_triangle_distinguished f) (mappingCone_triangle_distinguished g)
    (inferInstanceAs (IsIso (Q.map a))) (inferInstanceAs (IsIso (Q.map b)))

private theorem productMap_quasiIso [HasProductsOfShape ℕ C]
    (A B : ℕ → CochainComplex C ℤ) (f : ∀ n, A n ⟶ B n)
    (hA : ∀ n, (A n).IsKInjective) (hB : ∀ n, (B n).IsKInjective)
    (hf : ∀ n, QuasiIso (f n)) : QuasiIso (Limits.Pi.map f) := by
  rw [← isIso_Q_map_iff_quasiIso]
  apply isIso_of_yoneda_map_bijective
  intro Z
  let K := Q.objPreimage Z
  let e := Q.objObjPreimageIso Z
  have h₁ := Stacks.Injectives.KInjectiveProduct.product_repr_derived A hA K
  have h₂ := Stacks.Injectives.KInjectiveProduct.product_repr_derived B hB K
  -- Use the product universal property at Q(K), where every component of Q(f) is invertible.
  constructor
  · intro u v huv
    apply (cancel_epi e.hom).mp
    apply h₁.injective
    funext n
    have hn : IsIso (Q.map (f n)) := inferInstanceAs (IsIso (Q.map (f n)))
    apply (cancel_mono (Q.map (f n))).mp
    change ((e.hom ≫ u) ≫ Q.map (Pi.π A n)) ≫ Q.map (f n) =
      ((e.hom ≫ v) ≫ Q.map (Pi.π A n)) ≫ Q.map (f n)
    have hπ : Q.map (Limits.Pi.map f) ≫ Q.map (Pi.π B n) =
        Q.map (Pi.π A n) ≫ Q.map (f n) := by
      rw [← Q.map_comp, Pi.map_π, Q.map_comp]
    simp only [Category.assoc, ← hπ]
    simpa only [Category.assoc] using congrArg (fun k => e.hom ≫ k ≫ Q.map (Pi.π B n)) huv
  · intro v
    have hn (n : ℕ) : IsIso (Q.map (f n)) := inferInstanceAs (IsIso (Q.map (f n)))
    obtain ⟨u, hu⟩ := h₁.surjective (fun n => e.hom ≫ v ≫ Q.map (Pi.π B n) ≫ inv (Q.map (f n)))
    refine ⟨e.inv ≫ u, ?_⟩
    apply (cancel_epi e.hom).mp
    apply h₂.injective
    funext n
    have hπ : Q.map (Limits.Pi.map f) ≫ Q.map (Pi.π B n) =
        Q.map (Pi.π A n) ≫ Q.map (f n) := by
      rw [← Q.map_comp, Pi.map_π, Q.map_comp]
    have hu' := congrFun hu n
    change u ≫ Q.map (Pi.π A n) = _ at hu'
    change (e.hom ≫ ((e.inv ≫ u) ≫ Q.map (Limits.Pi.map f))) ≫ Q.map (Pi.π B n) =
      (e.hom ≫ v) ≫ Q.map (Pi.π B n)
    simp only [Category.assoc, e.hom_inv_id_assoc, hπ]
    rw [← Category.assoc u, hu']
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable {Λ : Type*} [CommRing Λ] [Linear Λ C] [HasProductsOfShape ℕ C]

private theorem elemCompletion_congr (t : Λ) {K L : CochainComplex C ℤ}
    [K.IsKInjective] [L.IsKInjective] (e : Q.obj K ≅ Q.obj L) :
    Nonempty (Q.obj (derivedElemCompletion t K) ≅ Q.obj (derivedElemCompletion t L)) := by
  obtain ⟨f, hf, _⟩ := exists_quasiIso_of_isKInjective_of_iso K L e
  let g (n : ℕ) : derivedElemStage t K n ⟶ derivedElemStage t L n :=
    mappingCone.map _ _ f f (by simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  have hK (n : ℕ) : (derivedElemStage t K n).IsKInjective := coneKInjective _
  have hL (n : ℕ) : (derivedElemStage t L n).IsKInjective := coneKInjective _
  have hg (n : ℕ) : QuasiIso (g n) := coneMap_quasiIso _ _ _ _ _
  have hp : QuasiIso (Limits.Pi.map g) := productMap_quasiIso _ _ _ hK hL hg
  have hc : QuasiIso (derivedElemCompletionMapF t f) := by
    rw [derivedElemCompletionMapF_def]
    have hi : QuasiIso (Limits.Pi.map (fun n => mappingCone.map (t ^ (n + 1) • 𝟙 K)
        (t ^ (n + 1) • 𝟙 L) f f (by simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]))) := hp
    apply (CochainComplex.quasiIso_shift_iff _ _).mpr
    exact coneMap_quasiIso _ _ _ _ _
  exact ⟨asIso (Q.map (derivedElemCompletionMapF t f))⟩

end

section
variable {V : Type} [CommRing V] (Z : Scheme.{0})
local notation "resV" => sheafRestrictScalars (X := Z) (PowerSeries.C (R := V))
local notation "extV" => sheafExtendScalars (X := Z) (PowerSeries.C (R := V))

private def restrictAdj : extV ⊣ resV := by
  rw [sheafExtendScalars_def, sheafRestrictScalars_def]
  let J := Z.smallEtaleTopology
  let f := uliftRingHom (PowerSeries.C (R := V))
  let A := ModuleCat.{1} (ULift.{1} V)
  let B := ModuleCat.{1} (ULift.{1} (PowerSeries V))
  let G := ModuleCat.extendScalars.{1, 1, 1} f
  let U := ModuleCat.restrictScalars.{1, 1, 1} f
  exact (((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} f).whiskerRight
    Z.Etaleᵒᵖ).comp (sheafificationAdjunction J B)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J A) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

private theorem restrictExact : PreservesFiniteLimits resV ∧ PreservesFiniteColimits resV := by
  have : (resV).IsRightAdjoint := (restrictAdj (V := V) Z).isRightAdjoint
  refine ⟨inferInstance, ?_⟩
  rw [sheafRestrictScalars_def]
  let J := Z.smallEtaleTopology
  let F := ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom (PowerSeries.C (R := V)))
  let hco := ModuleCat.restrictCoextendScalarsAdj.{1, 1, 1} (uliftRingHom (PowerSeries.C (R := V)))
  have : F.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} _).isRightAdjoint
  have := hco.isRightAdjoint
  have : F.IsLeftAdjoint := hco.isLeftAdjoint
  have : (Sheaf.composeAndSheafify J F).IsLeftAdjoint := (Sheaf.adjunction J hco).isLeftAdjoint
  let e : sheafCompose J F ≅ Sheaf.composeAndSheafify J F := Functor.isoWhiskerLeft
    (sheafCompose J F) (sheafificationNatIso J _) ≪≫ Iso.refl _
  exact preservesFiniteColimits_of_natIso e.symm

private theorem restrictProducts : PreservesLimitsOfShape (Discrete ℕ) resV := by
  have : (resV).IsRightAdjoint := (restrictAdj (V := V) Z).isRightAdjoint
  infer_instance

private theorem restrictKInjective (hf : (PowerSeries.C (R := V)).Flat)
    (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ)
    [K.IsKInjective] : CochainComplex.IsKInjective (((resV).mapHomologicalComplex (.up ℤ)).obj K) := by
  have : (extV).IsLeftAdjoint := (restrictAdj (V := V) Z).isLeftAdjoint
  have : PreservesFiniteLimits extV := by
    rw [sheafExtendScalars_def]
    have h : (uliftRingHom (PowerSeries.C (R := V))).Flat := RingHom.Flat.ulift_iff.{1, 1}.mpr hf
    have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat h
    constructor
    intro J _ _
    infer_instance
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact resV extV (restrictAdj Z) K

private theorem restrictScalar (r : V)
    (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) :
    ((resV).mapHomologicalComplex (.up ℤ)).map (ULift.up (PowerSeries.C r) • 𝟙 K) =
      ULift.up r • 𝟙 (((resV).mapHomologicalComplex (.up ℤ)).obj K) := by
  apply HomologicalComplex.hom_ext
  intro i
  change (resV).map (ULift.up (PowerSeries.C r) • 𝟙 (K.X i)) = ULift.up r • 𝟙 ((resV).obj (K.X i))
  rw [sheafRestrictScalars_def]
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  rfl

local notation "resCx" => (Functor.mapHomologicalComplex (resV) (ComplexShape.up ℤ))

private theorem restrictScalarPow (r : V) (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) (n : ℕ) :
    (resCx).map ((ULift.up (PowerSeries.C r)) ^ n • 𝟙 K) =
      (ULift.up r) ^ n • 𝟙 ((resCx).obj K) := by
  have h : (ULift.up (PowerSeries.C r) : ULift.{1} (PowerSeries V)) ^ n =
      ULift.up (PowerSeries.C (r ^ n)) := by
    apply ULift.ext
    exact (map_pow PowerSeries.C r n).symm
  rw [h, restrictScalar]
  rfl

private theorem map_cone_square {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive]
    {K : CochainComplex C ℤ} (s t x y : K ⟶ K)
    (w : s ≫ y = x ≫ t)
    (v : (G.mapHomologicalComplex (.up ℤ)).map s ≫ (G.mapHomologicalComplex (.up ℤ)).map y =
      (G.mapHomologicalComplex (.up ℤ)).map x ≫ (G.mapHomologicalComplex (.up ℤ)).map t) :
    mappingCone.map _ _ _ _ v ≫ (mappingCone.mapHomologicalComplexIso t G).inv =
      (mappingCone.mapHomologicalComplexIso s G).inv ≫
        (G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map s t x y w) := by
  ext i
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq t G i (i + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq s G i (i + 1) rfl,
    mappingCone.ext_from_iff _ (i + 1) i rfl]
  constructor <;> simp [mappingCone.map] <;> rw [← G.map_comp, ← G.map_comp] <;> congr 1 <;> simp

private def restrictionStageIso (r : V) (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) (n : ℕ) :
    derivedElemStage (ULift.up r) ((resCx).obj K) n ≅
      (resCx).obj (derivedElemStage (ULift.up (PowerSeries.C r)) K n) :=
  eqToIso (congrArg (fun f : (resCx).obj K ⟶ (resCx).obj K => mappingCone f)
    (restrictScalarPow Z r K (n+1)).symm) ≪≫
    (mappingCone.mapHomologicalComplexIso ((ULift.up (PowerSeries.C r)) ^ (n+1) • 𝟙 K) resV).symm

private theorem restrictionStageIso_nat (r : V) (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) (n : ℕ) :
    derivedElemStep (ULift.up r) ((resCx).obj K) n ≫ (restrictionStageIso Z r K n).hom =
      (restrictionStageIso Z r K (n+1)).hom ≫ (resCx).map (derivedElemStep (ULift.up (PowerSeries.C r)) K n) := by
  rw [derivedElemStep_def, derivedElemStep_def]
  let t := ULift.up.{1} (PowerSeries.C r)
  have w : (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
    simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n+1)]
  have v := congrArg (resCx).map w
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at v
  simp only [restrictionStageIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, derivedElemStage]
  rw [← Category.assoc, cone_transport _ v (restrictScalarPow Z r K (n+2)).symm
    (restrictScalarPow Z r K (n+1)).symm (restrictScalar Z r K).symm ((resCx).map_id K).symm,
    Category.assoc, map_cone_square resV _ _ _ _ w v, Category.assoc]

private def restrictionProductIso (r : V) (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) :
    (∏ᶜ derivedElemStage (ULift.up r) ((resCx).obj K)) ≅
      (resCx).obj (∏ᶜ derivedElemStage (ULift.up (PowerSeries.C r)) K) := by
  have := restrictProducts (V := V) Z
  exact Pi.mapIso (restrictionStageIso Z r K) ≪≫
    (PreservesProduct.iso resCx (derivedElemStage (ULift.up (PowerSeries.C r)) K)).symm

private theorem restrictionProductIso_π (r : V) (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) (n : ℕ) :
    (restrictionProductIso Z r K).hom ≫ (resCx).map (Pi.π (derivedElemStage (ULift.up (PowerSeries.C r)) K) n) =
      Pi.π (derivedElemStage (ULift.up r) ((resCx).obj K)) n ≫ (restrictionStageIso Z r K n).hom := by
  have := restrictProducts (V := V) Z
  simp only [restrictionProductIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← piComparison_comp_π resCx (derivedElemStage (ULift.up (PowerSeries.C r)) K) n, ← PreservesProduct.iso_hom,
    Iso.inv_hom_id_assoc]
  exact Pi.mapIso_hom_π _ _

private theorem restrictionMilnorSquare (r : V) (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) :
    derivedElemOneMinusShift (ULift.up r) ((resCx).obj K) ≫ (restrictionProductIso Z r K).hom =
      (restrictionProductIso Z r K).hom ≫ (resCx).map (derivedElemOneMinusShift (ULift.up (PowerSeries.C r)) K) := by
  have := restrictProducts (V := V) Z
  apply (cancel_mono (PreservesProduct.iso resCx (derivedElemStage (ULift.up (PowerSeries.C r)) K)).hom).mp
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π, restrictionProductIso_π]
  rw [← (resCx).map_comp, derivedElemOneMinusShift_π, (resCx).map_sub, (resCx).map_comp,
    Preadditive.comp_sub, restrictionProductIso_π, ← Category.assoc,
    ← Category.assoc ((restrictionProductIso Z r K).hom), restrictionProductIso_π,
    derivedElemOneMinusShift_π, Preadditive.sub_comp, Category.assoc, restrictionStageIso_nat]
  simp only [Category.assoc]

private def restrictionCompletionIso (r : V) (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) :
    (resCx).obj (derivedElemCompletion (ULift.up (PowerSeries.C r)) K) ≅
      derivedElemCompletion (ULift.up r) ((resCx).obj K) := by
  simp only [derivedElemCompletion, CochainComplex.mappingCocone]
  exact ((resCx).commShiftIso (-1 : ℤ)).app (mappingCone (derivedElemOneMinusShift (ULift.up (PowerSeries.C r)) K)) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
      (mappingCone.mapHomologicalComplexIso (derivedElemOneMinusShift (ULift.up (PowerSeries.C r)) K) resV ≪≫
        (coneIso (restrictionProductIso Z r K) (restrictionProductIso Z r K) (restrictionMilnorSquare Z r K)).symm)

end

section
variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [CommRing Λ] [Linear Λ C]

private def zeroStageIso [HasProductsOfShape ℕ C] (t : Λ) (K : CochainComplex C ℤ) :
    derivedElemStage t K 0 ≅ scalarCone t K :=
  eqToIso (congrArg (fun f : K ⟶ K => mappingCone f) (by simp only [Nat.zero_add, pow_one]))

end

section
variable {V : Type} [CommRing V] (Z : Scheme.{0})
local notation "resV" => sheafRestrictScalars (X := Z) (PowerSeries.C (R := V))
local notation "resCx" => Functor.mapHomologicalComplex (resV) (ComplexShape.up ℤ)
local notation "h" => (ULift.up (PowerSeries.X : PowerSeries V))

/-- Derived reduction modulo the power-series variable, followed by restriction to the
coefficient ring, respects isomorphisms in the derived category. -/
theorem formalSiteReduction_congr
    {K L : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ}
    (e : Q.obj K ≅ Q.obj L) :
    Nonempty (Q.obj ((resCx).obj (derivedElemStage h K 0)) ≅
      Q.obj ((resCx).obj (derivedElemStage h L 0))) := by
  obtain ⟨hl, hc⟩ := restrictExact (V := V) Z
  let t := h ^ (0 + 1 : ℕ)
  have hK : Q.map (t • 𝟙 K) = t • 𝟙 (Q.obj K) := by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  have hL : Q.map (t • 𝟙 L) = t • 𝟙 (Q.obj L) := by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  have w : Q.map (t • 𝟙 K) ≫ e.hom = e.hom ≫ Q.map (t • 𝟙 L) := by
    rw [hK, hL, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let d : Q.obj (derivedElemStage h K 0) ≅ Q.obj (derivedElemStage h L 0) :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (mappingCone_triangle_distinguished (t • 𝟙 K))
      (mappingCone_triangle_distinguished (t • 𝟙 L)) e e w)
  exact ⟨((resV).mapDerivedCategoryFactors.app _).symm ≪≫
    (resV).mapDerivedCategory.mapIso d ≪≫ (resV).mapDerivedCategoryFactors.app _⟩

private theorem principalCompletion_reduction (r : V)
    (P : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ) :
    Nonempty (Q.obj (derivedElemCompletion (ULift.up r) ((resCx).obj (scalarCone h P))) ≅
      Q.obj ((resCx).obj (derivedElemStage h
        (derivedPairCompletion (ULift.up (PowerSeries.C r)) h P) 0))) := by
  obtain ⟨hl, hc⟩ := restrictExact (V := V) Z
  obtain ⟨e⟩ := pair_red_elem (ULift.up (PowerSeries.C r)) h P
  exact ⟨(Q.mapIso (restrictionCompletionIso Z r (scalarCone h P))).symm ≪≫
    Q.mapIso ((resCx).mapIso (elem_completion_cone (ULift.up (PowerSeries.C r)) h P).symm) ≪≫
    ((resV).mapDerivedCategoryFactors.app _).symm ≪≫ (resV).mapDerivedCategory.mapIso e ≪≫
    (resV).mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso ((resCx).mapIso (zeroStageIso h (derivedPairCompletion (ULift.up (PowerSeries.C r)) h P)).symm)⟩

/-- Paper: Complete §III.4.2.4.3, p. 324. For the specified Milnor complexes, reduction modulo
`h` of `(r,h)`-completion agrees with `r`-completion of the reduction on the coefficient site.
The comparison may be supplied before the chosen K-injective replacements. -/
theorem formalSiteCompletion_of_specialFibre (r : V) (hf : (PowerSeries.C (R := V)).Flat)
    (I : KResolutions (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))))
    (J : KResolutions (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))))
    (P : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (PowerSeries V)))) ℤ)
    (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))) ℤ)
    (e : Q.obj K ≅ Q.obj ((resCx).obj (derivedElemStage h P 0))) :
    Nonempty (Q.obj (derivedElemCompletion (ULift.up r) (J.J.obj K)) ≅
      Q.obj ((resCx).obj (derivedElemStage h
        (derivedPairCompletion (ULift.up (PowerSeries.C r)) h (I.J.obj P)) 0))) := by
  have := I.qi P
  have := J.qi K
  have := I.inj P
  have := J.inj K
  let P' := I.J.obj P
  let K' := J.J.obj K
  obtain ⟨d⟩ := formalSiteReduction_congr Z (asIso (Q.map (I.ι.app P)))
  let e' : Q.obj K' ≅ Q.obj ((resCx).obj (scalarCone h P')) :=
    (asIso (Q.map (J.ι.app K))).symm ≪≫ e ≪≫ d ≪≫
      Q.mapIso ((resCx).mapIso (zeroStageIso h P'))
  have hI : P'.IsKInjective := I.inj P
  have hJ : K'.IsKInjective := J.inj K
  have : (scalarCone h P').IsKInjective := coneKInjective _
  have : CochainComplex.IsKInjective ((resCx).obj (scalarCone h P')) := restrictKInjective Z hf _
  obtain ⟨c⟩ := elemCompletion_congr (ULift.up r) e'
  obtain ⟨b⟩ := principalCompletion_reduction Z r P'
  exact ⟨c ≪≫ b⟩

end
end Masullo.ADIII
