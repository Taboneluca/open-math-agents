import OMAStatements.S_mo_424794

namespace OMA.MO424794
open CategoryTheory MonoidalCategory Opposite

inductive Ob : Type
  | o : Ob
  | i : Ob

def Ob.t : Ob → Ob → Ob
  | Ob.o, x => x
  | Ob.i, Ob.o => Ob.i
  | Ob.i, Ob.i => Ob.o

def Ob.v : Ob → ZMod 2
  | Ob.o => 0
  | Ob.i => 1

structure HM (X Y : Ob) : Type where
  p : X = Y
  val : ZMod 2

theorem hext {X Y : Ob} {f g : HM X Y} (h : HM.val f = HM.val g) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance catOb : Category.{0} Ob where
  Hom := HM
  id _ := HM.mk rfl 0
  comp f g := HM.mk ((HM.p f).trans (HM.p g)) (HM.val f + HM.val g)
  id_comp f := hext (zero_add (HM.val f))
  comp_id f := hext (add_zero (HM.val f))
  assoc f g h := hext (add_assoc (HM.val f) (HM.val g) (HM.val h))

theorem comp_val {X Y Z : Ob} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HM.val (f ≫ g) = HM.val f + HM.val g := rfl

theorem id_val (X : Ob) : HM.val (𝟙 X) = 0 := rfl

theorem eqToHom_eq {X Y : Ob} (h : X = Y) : eqToHom h = (HM.mk h 0 : X ⟶ Y) := by
  subst h
  rfl

theorem eqToHom_val {X Y : Ob} (h : X = Y) : HM.val (eqToHom h) = 0 := by
  subst h
  rfl

theorem t_assoc (X Y Z : Ob) : Ob.t (Ob.t X Y) Z = Ob.t X (Ob.t Y Z) := by
  cases X <;> cases Y <;> cases Z <;> rfl

theorem t_o (X : Ob) : Ob.t X Ob.o = X := by
  cases X <;> rfl

theorem o_t (X : Ob) : Ob.t Ob.o X = X := rfl

theorem t_shift {X Y Z : Ob} (h : Ob.t X Y = Z) : X = Ob.t Y Z := by
  subst h
  cases X <;> cases Y <;> rfl

theorem t_unshift {X Y Z : Ob} (h : X = Ob.t Y Z) : Ob.t X Y = Z := by
  subst h
  cases Y <;> cases Z <;> rfl

instance mstruct : MonoidalCategoryStruct Ob where
  tensorObj := Ob.t
  whiskerLeft X _ _ f := HM.mk (congrArg (Ob.t X) (HM.p f)) (HM.val f)
  whiskerRight f Y := HM.mk (congrArg (fun Z => Ob.t Z Y) (HM.p f)) (HM.val f)
  tensorHom f g := HM.mk (congrArg₂ Ob.t (HM.p f) (HM.p g)) (HM.val f + HM.val g)
  tensorUnit := Ob.o
  associator X Y Z := ⟨HM.mk (t_assoc X Y Z) 0, HM.mk (t_assoc X Y Z).symm 0,
    hext (add_zero (0 : ZMod 2)), hext (add_zero (0 : ZMod 2))⟩
  leftUnitor X := ⟨HM.mk (o_t X) 0, HM.mk (o_t X).symm 0,
    hext (add_zero (0 : ZMod 2)), hext (add_zero (0 : ZMod 2))⟩
  rightUnitor X := ⟨HM.mk (t_o X) 0, HM.mk (t_o X).symm 0,
    hext (add_zero (0 : ZMod 2)), hext (add_zero (0 : ZMod 2))⟩

theorem wl_val (X : Ob) {Y Z : Ob} (f : Y ⟶ Z) : HM.val (X ◁ f) = HM.val f := rfl
theorem wr_val {X Y : Ob} (f : X ⟶ Y) (Z : Ob) : HM.val (f ▷ Z) = HM.val f := rfl
theorem th_val {X Y X' Y' : Ob} (f : X ⟶ Y) (g : X' ⟶ Y') :
    HM.val (f ⊗ₘ g) = HM.val f + HM.val g := rfl
theorem ah_val (X Y Z : Ob) : HM.val (α_ X Y Z).hom = 0 := rfl
theorem ai_val (X Y Z : Ob) : HM.val (α_ X Y Z).inv = 0 := rfl
theorem lh_val (X : Ob) : HM.val (λ_ X).hom = 0 := rfl
theorem li_val (X : Ob) : HM.val (λ_ X).inv = 0 := rfl
theorem rh_val (X : Ob) : HM.val (ρ_ X).hom = 0 := rfl
theorem ri_val (X : Ob) : HM.val (ρ_ X).inv = 0 := rfl

theorem ax_def {X₁ Y₁ X₂ Y₂ : Ob} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = (f ▷ X₂) ≫ (Y₁ ◁ g) := by
  apply hext
  simp only [th_val, comp_val, wl_val, wr_val] <;> ring

theorem ax_idid (X₁ X₂ : Ob) : 𝟙 X₁ ⊗ₘ 𝟙 X₂ = 𝟙 (X₁ ⊗ X₂) := by
  apply hext
  simp only [th_val, id_val] <;> ring

theorem ax_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Ob} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁)
    (g₂ : Y₂ ⟶ Z₂) : (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  apply hext
  simp only [th_val, comp_val] <;> ring

theorem ax_wl (X Y : Ob) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  apply hext
  simp only [wl_val, id_val]

theorem ax_wr (X Y : Ob) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by
  apply hext
  simp only [wr_val, id_val]

theorem ax_an {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ob} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  apply hext
  simp only [th_val, comp_val, ah_val] <;> ring

theorem ax_ln {X Y : Ob} (f : X ⟶ Y) : 𝟙_ Ob ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  apply hext
  simp only [wl_val, comp_val, lh_val] <;> ring

theorem ax_rn {X Y : Ob} (f : X ⟶ Y) : f ▷ 𝟙_ Ob ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  apply hext
  simp only [wr_val, comp_val, rh_val] <;> ring

theorem ax_pent (W X Y Z : Ob) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  apply hext
  simp only [wr_val, wl_val, comp_val, ah_val] <;> ring

theorem ax_tri (X Y : Ob) : (α_ X (𝟙_ Ob) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  apply hext
  simp only [wr_val, wl_val, comp_val, ah_val, lh_val, rh_val] <;> ring

instance mcat : MonoidalCategory Ob where
  toMonoidalCategoryStruct := mstruct
  tensorHom_def := ax_def
  id_tensorHom_id := ax_idid
  tensorHom_comp_tensorHom := ax_comp
  whiskerLeft_id := ax_wl
  id_whiskerRight := ax_wr
  associator_naturality := ax_an
  leftUnitor_naturality := ax_ln
  rightUnitor_naturality := ax_rn
  pentagon := ax_pent
  triangle := ax_tri

def Sf : Obᵒᵖ ⥤ Ob where
  obj X := unop X
  map f := HM.mk (HM.p (Quiver.Hom.unop f)).symm (HM.val (Quiver.Hom.unop f))
  map_id _ := rfl
  map_comp f g := hext (add_comm (HM.val (Quiver.Hom.unop g)) (HM.val (Quiver.Hom.unop f)))

def S'f : Ob ⥤ Obᵒᵖ where
  obj X := op X
  map {X Y} f := Quiver.Hom.op (HM.mk (HM.p f).symm (HM.val f) : Y ⟶ X)
  map_id _ := rfl
  map_comp f g := Quiver.Hom.unop_inj (hext (add_comm (HM.val f) (HM.val g)))

theorem Sf_map_val {A B : Obᵒᵖ} (g : A ⟶ B) :
    HM.val (Sf.map g) = HM.val (Quiver.Hom.unop g) := rfl

theorem S'f_map_val {X Y : Ob} (f : X ⟶ Y) :
    HM.val (Quiver.Hom.unop (S'f.map f)) = HM.val f := rfl

theorem h1 : S'f ⋙ Sf = 𝟭 Ob := rfl

theorem h2 : Sf ⋙ S'f = 𝟭 Obᵒᵖ := rfl

def phi (X Y Z : Ob) : (X ⊗ Y ⟶ Sf.obj (op Z)) ≃ (X ⟶ Sf.obj (op (Y ⊗ Z))) where
  toFun f := HM.mk (t_shift (X := X) (Y := Y) (Z := Z) (HM.p f)) (HM.val f + Ob.v X)
  invFun g := HM.mk (t_unshift (X := X) (Y := Y) (Z := Z) (HM.p g)) (HM.val g - Ob.v X)
  left_inv f := hext (add_sub_cancel_right (HM.val f) (Ob.v X))
  right_inv g := hext (sub_add_cancel (HM.val g) (Ob.v X))

theorem phi_val (X Y Z : Ob) (f : X ⊗ Y ⟶ Sf.obj (op Z)) :
    HM.val (phi X Y Z f) = HM.val f + Ob.v X := rfl

theorem hα : ∀ X Y Z : Ob, ∃ h : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom h :=
  fun X Y Z => ⟨t_assoc X Y Z, (eqToHom_eq (t_assoc X Y Z)).symm⟩

theorem n1 : ∀ (X X' Y Z : Ob) (x : X' ⟶ X) (f : X ⊗ Y ⟶ Sf.obj (op Z)),
    phi X' Y Z ((x ▷ Y) ≫ f) = x ≫ phi X Y Z f := by
  intro X X' Y Z x f
  have hX : X' = X := HM.p x
  subst hX
  apply hext
  simp only [phi_val, comp_val, wr_val] <;> ring

theorem n2 : ∀ (X Y Y' Z : Ob) (y : Y' ⟶ Y) (f : X ⊗ Y ⟶ Sf.obj (op Z)),
    phi X Y' Z ((X ◁ y) ≫ f) = phi X Y Z f ≫ Sf.map (y ▷ Z).op := by
  intro X Y Y' Z y f
  apply hext
  simp only [phi_val, comp_val, wl_val, Sf_map_val, Quiver.Hom.unop_op, wr_val] <;> ring

theorem n3 : ∀ (X Y Z Z' : Ob) (z : Z' ⟶ Z) (f : X ⊗ Y ⟶ Sf.obj (op Z)),
    phi X Y Z' (f ≫ Sf.map z.op) = phi X Y Z f ≫ Sf.map (Y ◁ z).op := by
  intro X Y Z Z' z f
  apply hext
  simp only [phi_val, comp_val, wl_val, Sf_map_val, Quiver.Hom.unop_op] <;> ring

end OMA.MO424794

open OMA.MO424794

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424794.main) := by
  intro H
  obtain ⟨h, hh⟩ := H Ob Sf S'f h1 h2 hα phi n1 n2 n3 Ob.i Ob.o
  have hv := congrArg HM.val hh
  simp only [comp_val, eqToHom_val, phi_val, Sf_map_val, Quiver.Hom.unop_op, th_val,
    S'f_map_val, rh_val, id_val] at hv
  exact absurd hv (by decide)
