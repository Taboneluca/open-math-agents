import OMAStatements.S_mo_175804

section LemG
open Polynomial

theorem OMA_mo175804_lemG {A : Type*} [CommRing A] [IsDomain A] (u1 u2 u3 v : A)
    (M1 M2 M3 F : A[X])
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (d1 : M1.natDegree ≤ 2) (d2 : M2.natDegree ≤ 2) (d3 : M3.natDegree ≤ 2)
    (e1 : F = (X ^ 2 - C u1) * (X ^ 2 - C v) * M1)
    (e2 : F = (X ^ 2 - C u2) * (X ^ 2 - C v) * M2)
    (e3 : F = (X ^ 2 - C u3) * (X ^ 2 - C v) * M3) : M1 = 0 := by
  have hv : (X ^ 2 - C v : A[X]) ≠ 0 := (monic_X_pow_sub_C v (by norm_num)).ne_zero
  have E2 : (X ^ 2 - C v) * ((X ^ 2 - C u1) * M1) = (X ^ 2 - C v) * ((X ^ 2 - C u2) * M2) := by
    linear_combination e2 - e1
  have E3 : (X ^ 2 - C v) * ((X ^ 2 - C u1) * M1) = (X ^ 2 - C v) * ((X ^ 2 - C u3) * M3) := by
    linear_combination e3 - e1
  replace E2 := mul_left_cancel₀ hv E2
  replace E3 := mul_left_cancel₀ hv E3
  have key : ∀ (u w : A) (M N : A[X]), u ≠ w → M.natDegree ≤ 2 → N.natDegree ≤ 2 →
      (X ^ 2 - C u) * M = (X ^ 2 - C w) * N →
      M.coeff 1 = 0 ∧ M.coeff 0 + w * M.coeff 2 = 0 := by
    intro u w M N huw hM hN h
    have hM3 : M.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hM4 : M.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hN3 : N.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hN4 : N.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have q : ∀ k, ((X ^ 2 - C u) * M).coeff k = ((X ^ 2 - C w) * N).coeff k :=
      fun k => by rw [h]
    have q4 := q 4
    have q3 := q 3
    have q2 := q 2
    have q1 := q 1
    have q0 := q 0
    simp only [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul, Nat.reduceLeDiff,
      Nat.reduceSub, ↓reduceIte] at q4 q3 q2 q1 q0
    have hsub : u - w ≠ 0 := sub_ne_zero.mpr huw
    have hA : (u - w) * M.coeff 1 = 0 := by
      linear_combination -q1 - w * q3 - w * u * hM3 + w ^ 2 * hN3
    have hB : (u - w) * (M.coeff 0 + w * M.coeff 2) = 0 := by
      linear_combination -q0 - w * q2 - w ^ 2 * q4 - u * w ^ 2 * hM4 + w ^ 3 * hN4
    exact ⟨(mul_eq_zero.mp hA).resolve_left hsub, (mul_eq_zero.mp hB).resolve_left hsub⟩
  obtain ⟨hm1, k2⟩ := key u1 u2 M1 M2 h12 d1 d2 E2
  obtain ⟨-, k3⟩ := key u1 u3 M1 M3 h13 d1 d3 E3
  have h2' : (u2 - u3) * M1.coeff 2 = 0 := by linear_combination k2 - k3
  have hm2 : M1.coeff 2 = 0 := (mul_eq_zero.mp h2').resolve_left (sub_ne_zero.mpr h23)
  have hm0 : M1.coeff 0 = 0 := by linear_combination k2 - u2 * hm2
  ext n
  rw [coeff_zero]
  rcases n with _ | _ | _ | n
  · exact hm0
  · exact hm1
  · exact hm2
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end LemG

namespace OMA.S_mo_175804

open MvPolynomial

/-! ## basic renaming facts -/

theorem permVar_inl (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    permVar σ (Sum.inl i) = Sum.inl (σ i) := rfl

theorem permVar_inr_some (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    permVar σ (Sum.inr (some i)) = Sum.inr (some (σ i)) := rfl

theorem permVar_inr_none (σ : Equiv.Perm (Fin 4)) :
    permVar σ (Sum.inr none) = Sum.inr none := rfl

theorem permVar_one : permVar 1 = id := by
  funext v
  rcases v with k | (_ | k) <;> rfl

theorem rename_one (f : Poly) : rename (permVar 1) f = f := by
  rw [permVar_one]; exact rename_id_apply f

theorem permVar_inj (σ : Equiv.Perm (Fin 4)) : Function.Injective (permVar σ) := by
  intro a b h
  rcases a with a | (_ | a) <;> rcases b with b | (_ | b) <;> simp_all [permVar]

theorem rename_D (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (D i) = D (σ i) := by
  simp only [D, rename_X, permVar_inl]

theorem rename_S (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (S i) = S (σ i) := by
  simp only [S, rename_X, permVar_inr_some]

theorem rename_R (σ : Equiv.Perm (Fin 4)) : rename (permVar σ) R = R := by
  simp only [R, rename_X, permVar_inr_none]

theorem rename_c (σ : Equiv.Perm (Fin 4)) : rename (permVar σ) cTerm = cTerm := by
  simp only [cTerm, map_sub, map_sum, rename_S, rename_R]
  rw [Equiv.sum_comp σ S]

theorem rename_b (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (bTerm i) = bTerm (σ i) := by
  simp only [bTerm, map_sub, map_add, map_sum, map_mul, map_ofNat, rename_S, rename_R]
  rw [Equiv.sum_comp σ S]

theorem rename_a (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    rename (permVar σ) (aTerm i j) = aTerm (σ i) (σ j) := by
  simp only [aTerm, map_add, map_mul, map_ofNat, rename_S, rename_c]

theorem rename_Q (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    rename (permVar σ) (pairQuartic i j) = pairQuartic (σ i) (σ j) := by
  simp only [pairQuartic, map_add, map_sub, map_mul, map_pow, map_ofNat, rename_D, rename_a,
    rename_b, rename_c]

noncomputable def term (i j : Fin 4) : Poly := if i = j then 0 else D i * D j * pairQuartic i j

theorem particular_eq : particular = C (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, term i j := rfl

theorem rename_term (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    rename (permVar σ) (term i j) = term (σ i) (σ j) := by
  unfold term
  by_cases h : i = j
  · subst h; simp
  · have h' : σ i ≠ σ j := fun e => h (σ.injective e)
    rw [if_neg h, if_neg h', map_mul, map_mul, rename_D, rename_D, rename_Q]

theorem particular_inv : Invariant particular := by
  intro σ
  rw [particular_eq, map_mul, rename_C, map_sum]
  congr 1
  simp only [map_sum, rename_term]
  calc ∑ i, ∑ j, term (σ i) (σ j) = ∑ i, ∑ j, term (σ i) j :=
        Finset.sum_congr rfl (fun i _ => Equiv.sum_comp σ (term (σ i)))
    _ = ∑ i, ∑ j, term i j := Equiv.sum_comp σ (fun i => ∑ j, term i j)

/-! ## homogeneity -/

theorem hom_mul {f g : Poly} {a b c : ℕ} (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b)
    (h : a + b = c) : (f * g).IsHomogeneous c := h ▸ hf.mul hg

theorem hom_two : (2 : Poly).IsHomogeneous 0 := by
  rw [show (2 : Poly) = C 2 from (map_ofNat C 2).symm]
  exact isHomogeneous_C Var 2

theorem hD (i : Fin 4) : (D i).IsHomogeneous 1 := isHomogeneous_X ℝ _
theorem hS (i : Fin 4) : (S i).IsHomogeneous 1 := isHomogeneous_X ℝ _
theorem hR : R.IsHomogeneous 1 := isHomogeneous_X ℝ _

theorem hsumS : (∑ i, S i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ => hS i)

theorem hc : cTerm.IsHomogeneous 1 := hR.sub hsumS

theorem hb (i : Fin 4) : (bTerm i).IsHomogeneous 1 :=
  (hR.add hsumS).sub (hom_mul hom_two (hS i) (by norm_num))

theorem ha (i j : Fin 4) : (aTerm i j).IsHomogeneous 1 :=
  (hc.add (hom_mul hom_two (hS i) (by norm_num))).add (hom_mul hom_two (hS j) (by norm_num))

theorem hsq (i : Fin 4) : (D i ^ 2).IsHomogeneous 2 := by
  simpa using (hD i).pow 2

theorem hQ (i j : Fin 4) : (pairQuartic i j).IsHomogeneous 4 := by
  have h1 : (D i ^ 2 - aTerm i j * bTerm j).IsHomogeneous 2 :=
    (hsq i).sub (hom_mul (ha i j) (hb j) rfl)
  have h2 : (D i ^ 2 - cTerm * bTerm i).IsHomogeneous 2 :=
    (hsq i).sub (hom_mul hc (hb i) rfl)
  have h3 : (D j ^ 2 - cTerm * bTerm j).IsHomogeneous 2 :=
    (hsq j).sub (hom_mul hc (hb j) rfl)
  have h4 : (D j ^ 2 - aTerm i j * bTerm i).IsHomogeneous 2 :=
    (hsq j).sub (hom_mul (ha i j) (hb i) rfl)
  have h5 : (2 * D i ^ 2 * D j ^ 2).IsHomogeneous 4 :=
    hom_mul (hom_mul hom_two (hsq i) rfl) (hsq j) rfl
  have h6 : (aTerm i j * bTerm j * cTerm * bTerm i).IsHomogeneous 4 :=
    hom_mul (hom_mul (hom_mul (ha i j) (hb j) rfl) hc rfl) (hb i) rfl
  exact (((hom_mul h1 h2 rfl).add (hom_mul h3 h4 rfl)).add h5).sub h6

theorem particular_hom : particular.IsHomogeneous 6 := by
  rw [particular_eq]
  refine hom_mul (b := 6) (isHomogeneous_C Var _) ?_ rfl
  refine IsHomogeneous.sum _ _ _ (fun i _ => IsHomogeneous.sum _ _ _ (fun j _ => ?_))
  unfold term
  split_ifs
  · exact isHomogeneous_zero Var ℝ 6
  · exact hom_mul (hom_mul (hD i) (hD j) rfl) (hQ i j) rfl

/-! ## projection -/

theorem project_X_inl (k : Fin 4) :
    project (X (Sum.inl k)) = if k.val < 2 then X (Sum.inl k) else 0 := by
  rw [project]; exact aeval_X _ _

theorem project_X_inr (o : Option (Fin 4)) : project (X (Sum.inr o)) = X (Sum.inr o) := by
  rw [project]; exact aeval_X _ _

theorem project_C (a : ℝ) : project (C a) = C a := by
  rw [project, aeval_C, algebraMap_eq]

theorem pD0 : project (D 0) = D 0 := by
  rw [D, project_X_inl, if_pos (show (0 : Fin 4).val < 2 by decide)]
theorem pD1 : project (D 1) = D 1 := by
  rw [D, project_X_inl, if_pos (show (1 : Fin 4).val < 2 by decide)]
theorem pD2 : project (D 2) = 0 := by
  rw [D, project_X_inl, if_neg (show ¬ (2 : Fin 4).val < 2 by decide)]
theorem pD3 : project (D 3) = 0 := by
  rw [D, project_X_inl, if_neg (show ¬ (3 : Fin 4).val < 2 by decide)]
theorem pS (i : Fin 4) : project (S i) = S i := project_X_inr _
theorem pR : project R = R := project_X_inr _

theorem pc : project cTerm = cTerm := by
  simp only [cTerm, map_sub, map_sum, pS, pR]
theorem pb (i : Fin 4) : project (bTerm i) = bTerm i := by
  simp only [bTerm, map_sub, map_add, map_sum, map_mul, map_ofNat, pS, pR]
theorem pa (i j : Fin 4) : project (aTerm i j) = aTerm i j := by
  simp only [aTerm, map_add, map_mul, map_ofNat, pS, pc]

theorem pQ01 : project (pairQuartic 0 1) = pairQuartic 0 1 := by
  simp only [pairQuartic, map_add, map_sub, map_mul, map_pow, map_ofNat, pD0, pD1, pa, pb, pc]

theorem Q10 : pairQuartic 1 0 = pairQuartic 0 1 := by
  have : aTerm 1 0 = aTerm 0 1 := by unfold aTerm; ring
  unfold pairQuartic
  rw [this]
  ring

theorem pQ10 : project (pairQuartic 1 0) = pairQuartic 0 1 := by rw [Q10, pQ01]

theorem project_comp : project.comp project = project := by
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with k | o
  · rw [AlgHom.comp_apply, project_X_inl]
    split_ifs with h
    · rw [project_X_inl, if_pos h]
    · rw [map_zero]
  · rw [AlgHom.comp_apply, project_X_inr, project_X_inr]

theorem project_project (f : Poly) : project (project f) = project f :=
  AlgHom.congr_fun project_comp f

theorem project_term (i j : Fin 4) : project (term i j) =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then D i * D j * pairQuartic 0 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [term, map_mul, pD0, pD1, pD2, pD3, pQ01, pQ10]

theorem project_particular : project particular = D 0 * D 1 * pairQuartic 0 1 := by
  have hs : ∑ i : Fin 4, ∑ j : Fin 4, project (term i j) = 2 * (D 0 * D 1 * pairQuartic 0 1) := by
    simp [project_term, Fin.sum_univ_four]
    ring
  have h2 : (C (1 / 2 : ℝ) : Poly) * 2 = 1 := by
    rw [show (2 : Poly) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  rw [particular_eq, map_mul, project_C, map_sum]
  simp only [map_sum]
  rw [hs]
  linear_combination (D 0 * D 1 * pairQuartic 0 1) * h2

theorem project_X_hom (v : Var) : (project (X v)).IsHomogeneous 1 := by
  rcases v with k | o
  · rw [project_X_inl]
    split_ifs
    · exact isHomogeneous_X ℝ _
    · exact isHomogeneous_zero Var ℝ 1
  · rw [project_X_inr]; exact isHomogeneous_X ℝ _

theorem project_hom {f : Poly} {n : ℕ} (h : f.IsHomogeneous n) : (project f).IsHomogeneous n := by
  rw [aeval_unique project]
  have h' := h.aeval (fun v => project (X v)) project_X_hom
  rw [one_mul] at h'
  exact h'

/-! ## a nonvanishing check -/

noncomputable def ptV : Var → ℝ :=
  Sum.elim ![1, 1, 0, 0] (fun o => Option.elim o 7 ![1, 2, 3, 5])

theorem Q01_ne : pairQuartic 0 1 ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ptV) h
  norm_num [pairQuartic, aTerm, bTerm, cTerm, D, S, R, ptV, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this

theorem DDQ_ne : D 0 * D 1 * pairQuartic 0 1 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) Q01_ne

end OMA.S_mo_175804

namespace OMA.S_mo_175804

open MvPolynomial

/-! ## specialisation to one-variable polynomials over the S,R ring -/

abbrev BB := MvPolynomial (Option (Fin 4)) ℝ

noncomputable def Tm (i : Fin 4) : Poly →ₐ[ℝ] Polynomial BB :=
  aeval (Sum.elim (fun k => if k = i then (Polynomial.X : Polynomial BB) else 0)
    (fun o => Polynomial.C (X o)))

noncomputable def cB : BB := X none - ∑ k, X (some k)
noncomputable def bB (k : Fin 4) : BB := X none + ∑ j, X (some j) - 2 * X (some k)
noncomputable def aB (k l : Fin 4) : BB := cB + 2 * X (some k) + 2 * X (some l)

theorem Tm_D (i k : Fin 4) : Tm i (D k) = if k = i then Polynomial.X else 0 := by
  rw [Tm, D, aeval_X, Sum.elim_inl]

theorem Tm_D_ne (i k : Fin 4) (h : k ≠ i) : Tm i (D k) = 0 := by
  rw [Tm_D, if_neg h]

theorem Tm_D_self (i : Fin 4) : Tm i (D i) = Polynomial.X := by
  rw [Tm_D, if_pos rfl]

theorem Tm_S (i k : Fin 4) : Tm i (S k) = Polynomial.C (X (some k)) := by
  rw [Tm, S, aeval_X, Sum.elim_inr]

theorem Tm_R (i : Fin 4) : Tm i R = Polynomial.C (X none) := by
  rw [Tm, R, aeval_X, Sum.elim_inr]

theorem Tm_c (i : Fin 4) : Tm i cTerm = Polynomial.C cB := by
  simp only [cTerm, cB, map_sub, map_sum, Tm_S, Tm_R]

theorem Tm_b (i k : Fin 4) : Tm i (bTerm k) = Polynomial.C (bB k) := by
  simp only [bTerm, bB, map_sub, map_add, map_sum, map_mul, map_ofNat, Tm_S, Tm_R]

theorem Tm_a (i k l : Fin 4) : Tm i (aTerm k l) = Polynomial.C (aB k l) := by
  simp only [aTerm, aB, map_add, map_mul, map_ofNat, Tm_S, Tm_c]

theorem Tm_Q_left (i j : Fin 4) (h : j ≠ i) :
    Tm i (pairQuartic i j) = (Polynomial.X ^ 2 - Polynomial.C (aB i j * bB j)) *
      (Polynomial.X ^ 2 - Polynomial.C (cB * bB i)) := by
  simp only [pairQuartic, map_add, map_sub, map_mul, map_pow, map_ofNat, Tm_D_self,
    Tm_D_ne i j h, Tm_a, Tm_b, Tm_c]
  ring

theorem Tm_Q_right (i j : Fin 4) (h : i ≠ j) :
    Tm j (pairQuartic i j) = (Polynomial.X ^ 2 - Polynomial.C (aB i j * bB i)) *
      (Polynomial.X ^ 2 - Polynomial.C (cB * bB j)) := by
  simp only [pairQuartic, map_add, map_sub, map_mul, map_pow, map_ofNat, Tm_D_self,
    Tm_D_ne j i h, Tm_a, Tm_b, Tm_c]
  ring

theorem Tm_natDegree (i : Fin 4) (f : Poly) : (Tm i f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [Tm, aeval_monomial, Polynomial.algebraMap_apply]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro v _
  refine Polynomial.natDegree_pow_le.trans ?_
  have hv : (Sum.elim (fun k => if k = i then (Polynomial.X : Polynomial BB) else 0)
      (fun o => Polynomial.C (X o)) v).natDegree ≤ 1 := by
    rcases v with k | o
    · rw [Sum.elim_inl]
      split_ifs
      · exact Polynomial.natDegree_X_le
      · rw [Polynomial.natDegree_zero]; exact zero_le_one
    · rw [Sum.elim_inr, Polynomial.natDegree_C]; exact zero_le_one
  calc m v * _ ≤ m v * 1 := Nat.mul_le_mul_left _ hv
    _ = m v := mul_one _

/-! ## the transport identity -/

theorem keyId {A : Type*} [CommRing A] [Algebra ℝ A] (Φ : Poly →ₐ[ℝ] A)
    (σ : Equiv.Perm (Fin 4)) {p L : Poly}
    (hinv : Invariant p) (hL : project p = pairQuartic 0 1 * L)
    (h2 : Φ (D (σ 2)) = 0) (h3 : Φ (D (σ 3)) = 0) :
    Φ p = Φ (pairQuartic (σ 0) (σ 1)) * Φ (rename (permVar σ) L) := by
  have hcomp : (Φ.comp (rename (permVar σ))).comp project = Φ.comp (rename (permVar σ)) := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with k | o
    · rw [AlgHom.comp_apply, project_X_inl]
      split_ifs with hk
      · rfl
      · rw [map_zero, AlgHom.comp_apply, rename_X, permVar_inl]
        have hk' : k = 2 ∨ k = 3 := by revert hk; revert k; decide
        rcases hk' with rfl | rfl
        · exact h2.symm
        · exact h3.symm
    · rw [AlgHom.comp_apply, project_X_inr]
  calc Φ p = Φ (rename (permVar σ) p) := by rw [hinv σ]
    _ = Φ (rename (permVar σ) (project p)) := (AlgHom.congr_fun hcomp p).symm
    _ = _ := by rw [hL, map_mul, map_mul, rename_Q]

noncomputable def ptB : Option (Fin 4) → ℝ := fun o => Option.elim o 7 ![1, 2, 3, 5]

theorem ne_of_eval {x y : BB} (h : eval ptB x ≠ eval ptB y) : x ≠ y := fun e => h (by rw [e])

theorem step0 {p L : Poly} (hinv : Invariant p) (hL : project p = pairQuartic 0 1 * L)
    (hdeg : L.totalDegree ≤ 2) : Tm 0 L = 0 := by
  have hd : ∀ σ, (Tm 0 (rename (permVar σ) L)).natDegree ≤ 2 := fun σ =>
    (Tm_natDegree 0 _).trans ((totalDegree_rename_le _ _).trans hdeg)
  have e1 := keyId (Tm 0) 1 hinv hL (Tm_D_ne 0 _ (by decide)) (Tm_D_ne 0 _ (by decide))
  have e2 := keyId (Tm 0) (Equiv.swap 1 2) hinv hL (Tm_D_ne 0 _ (by decide))
    (Tm_D_ne 0 _ (by decide))
  have e3 := keyId (Tm 0) (Equiv.swap 1 3) hinv hL (Tm_D_ne 0 _ (by decide))
    (Tm_D_ne 0 _ (by decide))
  have d1 := hd 1
  rw [rename_one] at e1 d1
  rw [show (1 : Equiv.Perm (Fin 4)) 0 = 0 by decide, show (1 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
    Tm_Q_left 0 1 (by decide)] at e1
  rw [show (Equiv.swap (1 : Fin 4) 2) 0 = 0 by decide, show (Equiv.swap (1 : Fin 4) 2) 1 = 2 by decide,
    Tm_Q_left 0 2 (by decide)] at e2
  rw [show (Equiv.swap (1 : Fin 4) 3) 0 = 0 by decide, show (Equiv.swap (1 : Fin 4) 3) 1 = 3 by decide,
    Tm_Q_left 0 3 (by decide)] at e3
  exact OMA_mo175804_lemG _ _ _ _ _ _ _ _
    (ne_of_eval (by norm_num [aB, bB, cB, ptB, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]))
    (ne_of_eval (by norm_num [aB, bB, cB, ptB, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]))
    (ne_of_eval (by norm_num [aB, bB, cB, ptB, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]))
    d1 (hd _) (hd _) e1 e2 e3

theorem step1 {p L : Poly} (hinv : Invariant p) (hL : project p = pairQuartic 0 1 * L)
    (hdeg : L.totalDegree ≤ 2) : Tm 1 L = 0 := by
  have hd : ∀ σ, (Tm 1 (rename (permVar σ) L)).natDegree ≤ 2 := fun σ =>
    (Tm_natDegree 1 _).trans ((totalDegree_rename_le _ _).trans hdeg)
  have e1 := keyId (Tm 1) 1 hinv hL (Tm_D_ne 1 _ (by decide)) (Tm_D_ne 1 _ (by decide))
  have e2 := keyId (Tm 1) (Equiv.swap 0 2) hinv hL (Tm_D_ne 1 _ (by decide))
    (Tm_D_ne 1 _ (by decide))
  have e3 := keyId (Tm 1) (Equiv.swap 0 3) hinv hL (Tm_D_ne 1 _ (by decide))
    (Tm_D_ne 1 _ (by decide))
  have d1 := hd 1
  rw [rename_one] at e1 d1
  rw [show (1 : Equiv.Perm (Fin 4)) 0 = 0 by decide, show (1 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
    Tm_Q_right 0 1 (by decide)] at e1
  rw [show (Equiv.swap (0 : Fin 4) 2) 0 = 2 by decide, show (Equiv.swap (0 : Fin 4) 2) 1 = 1 by decide,
    Tm_Q_right 2 1 (by decide)] at e2
  rw [show (Equiv.swap (0 : Fin 4) 3) 0 = 3 by decide, show (Equiv.swap (0 : Fin 4) 3) 1 = 1 by decide,
    Tm_Q_right 3 1 (by decide)] at e3
  exact OMA_mo175804_lemG _ _ _ _ _ _ _ _
    (ne_of_eval (by norm_num [aB, bB, cB, ptB, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]))
    (ne_of_eval (by norm_num [aB, bB, cB, ptB, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]))
    (ne_of_eval (by norm_num [aB, bB, cB, ptB, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]))
    d1 (hd _) (hd _) e1 e2 e3

/-! ## pulling back to divisibility by variables -/

theorem X_dvd_sub (w : Var) (f : Poly) : X w ∣ f - aeval (Function.update (X : Var → Poly) w 0) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, sub_self]; exact dvd_zero _
  | add f g hf hg => rw [map_add, add_sub_add_comm]; exact dvd_add hf hg
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    have e : f * X v - aeval (Function.update (X : Var → Poly) w 0) f * Function.update (X : Var → Poly) w 0 v =
        (f - aeval (Function.update (X : Var → Poly) w 0) f) * X v +
          aeval (Function.update (X : Var → Poly) w 0) f * (X v - Function.update (X : Var → Poly) w 0 v) := by ring
    rw [e]
    refine dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right ?_ _)
    by_cases h : v = w
    · subst h; rw [Function.update_self, sub_zero]
    · rw [Function.update_of_ne h, sub_self]; exact dvd_zero _

theorem X_dvd_of (w : Var) (f : Poly) (h : aeval (Function.update (X : Var → Poly) w 0) f = 0) :
    ∃ g, f = X w * g := by
  have := X_dvd_sub w f
  rw [h, sub_zero] at this
  exact this

theorem K_project (i j : Fin 4) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) (f : Poly) :
    aeval (Function.update (X : Var → Poly) (Sum.inl j) 0) (project f) =
      Polynomial.eval₂ (rename (Sum.inr : Option (Fin 4) → Var)).toRingHom (D i) (Tm i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [project_C, aeval_C, Tm, aeval_C, Polynomial.algebraMap_apply, Polynomial.eval₂_C]
    simp
  | add f g hf hg => rw [map_add, map_add, map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f v hf =>
    rw [map_mul, map_mul, map_mul, Polynomial.eval₂_mul, hf]
    congr 1
    rcases v with k | o
    · rw [Tm, aeval_X, Sum.elim_inl, project_X_inl]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp [D, Function.update_apply]
    · rw [Tm, aeval_X, Sum.elim_inr, project_X_inr, aeval_X, Polynomial.eval₂_C]
      simp [Function.update_apply]

/-! ## the hard direction -/

theorem hard {n : ℕ} {p : Poly} (hp : Admissible n p) (hn : n ≤ 6) :
    n = 6 ∧ ∃ β : ℝ, β ≠ 0 ∧ project p = C β * (D 0 * D 1 * pairQuartic 0 1) := by
  obtain ⟨hhom, hinv, hne, L, hL⟩ := hp
  have hL0 : L ≠ 0 := by rintro rfl; exact hne (by rw [hL, mul_zero])
  have hdegP : (project p).totalDegree = n := (project_hom hhom).totalDegree hne
  have hdegQ : (pairQuartic 0 1).totalDegree = 4 := (hQ 0 1).totalDegree Q01_ne
  have hdegL : L.totalDegree + 4 = n := by
    rw [← hdegP, hL, totalDegree_mul_of_isDomain Q01_ne hL0, hdegQ, add_comm]
  have hLle : L.totalDegree ≤ 2 := by omega
  have h0 := step0 hinv hL hLle
  have h1 := step1 hinv hL hLle
  have hLp : project L = L := by
    apply mul_left_cancel₀ Q01_ne
    rw [← hL, ← pQ01, ← map_mul project, ← hL, project_project]
  have hK1 : aeval (Function.update (X : Var → Poly) (Sum.inl 1) 0) L = 0 := by
    rw [← hLp, K_project 0 1 (Or.inl ⟨rfl, rfl⟩), h0, Polynomial.eval₂_zero]
  have hK0 : aeval (Function.update (X : Var → Poly) (Sum.inl 0) 0) L = 0 := by
    rw [← hLp, K_project 1 0 (Or.inr ⟨rfl, rfl⟩), h1, Polynomial.eval₂_zero]
  obtain ⟨L1, hL1⟩ := X_dvd_of (Sum.inl 1) L hK1
  have hK0' : aeval (Function.update (X : Var → Poly) (Sum.inl 0) 0) L1 = 0 := by
    rw [hL1, map_mul, aeval_X,
      Function.update_of_ne (show (Sum.inl 1 : Var) ≠ Sum.inl 0 by simp)] at hK0
    exact (mul_eq_zero.mp hK0).resolve_left (X_ne_zero _)
  obtain ⟨L2, hL2⟩ := X_dvd_of (Sum.inl 0) L1 hK0'
  have hL10 : L1 ≠ 0 := by rintro rfl; exact hL0 (by rw [hL1, mul_zero])
  have hL20 : L2 ≠ 0 := by rintro rfl; exact hL10 (by rw [hL2, mul_zero])
  have hdL : L.totalDegree = 1 + (1 + L2.totalDegree) := by
    rw [hL1, totalDegree_mul_of_isDomain (X_ne_zero _) hL10, hL2,
      totalDegree_mul_of_isDomain (X_ne_zero _) hL20, totalDegree_X, totalDegree_X]
  have hL2d : L2.totalDegree = 0 := by omega
  refine ⟨by omega, L2.coeff 0, ?_, ?_⟩
  · intro h0'
    apply hL20
    rw [totalDegree_eq_zero_iff_eq_C.mp hL2d, h0', C_0]
  · have hc := totalDegree_eq_zero_iff_eq_C.mp hL2d
    conv_lhs => rw [hL, hL1, hL2, hc]
    simp only [D]
    ring

/-! ## monomial bookkeeping -/

theorem tsub_single_apply (m : Var →₀ ℕ) (v w : Var) (h : v ≠ w) :
    (m - Finsupp.single v (1 : ℕ) : Var →₀ ℕ) w = m w := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg h, tsub_zero]

theorem coeff_project (f : Poly) : ∀ m : Var →₀ ℕ, coeff m (project f) =
    if m (Sum.inl 2) = 0 ∧ m (Sum.inl 3) = 0 then coeff m f else 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro m
    rw [project_C]
    by_cases hm : (0 : Var →₀ ℕ) = m
    · subst hm; simp
    · simp [coeff_C, hm]
  | add f g hf hg =>
    intro m
    rw [map_add, coeff_add, coeff_add, hf, hg]
    split_ifs <;> simp
  | mul_X f v hf =>
    intro m
    rw [map_mul, coeff_mul_X']
    by_cases hv : v = Sum.inl 2 ∨ v = Sum.inl 3
    · have h0 : project (X v) = 0 := by
        rcases hv with rfl | rfl
        · rw [project_X_inl, if_neg (show ¬ (2 : Fin 4).val < 2 by decide)]
        · rw [project_X_inl, if_neg (show ¬ (3 : Fin 4).val < 2 by decide)]
      rw [h0, mul_zero, coeff_zero]
      split_ifs with hc hs <;> try rfl
      exfalso
      rw [Finsupp.mem_support_iff] at hs
      rcases hv with rfl | rfl
      · exact hs hc.1
      · exact hs hc.2
    · push Not at hv
      have h1 : project (X v) = X v := by
        rcases v with k | o
        · have hk : k ≠ 2 ∧ k ≠ 3 := ⟨fun h => hv.1 (by rw [h]), fun h => hv.2 (by rw [h])⟩
          rw [project_X_inl, if_pos ((by decide : ∀ k : Fin 4, k ≠ 2 ∧ k ≠ 3 → k.val < 2) k hk)]
        · exact project_X_inr o
      rw [h1, coeff_mul_X', hf, tsub_single_apply m v _ hv.1, tsub_single_apply m v _ hv.2]
      split_ifs <;> first | rfl | simp_all

theorem exists_perm (x y : Fin 4) (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin 4), σ x = 2 ∧ σ y = 3 := by
  refine ⟨Equiv.swap (Equiv.swap x 2 y) 3 * Equiv.swap x 2, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact hxy (by simpa using congrArg (Equiv.swap x 2) h)
    · decide
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem three_of_proj {k : Poly} (hinv : Invariant k) (hk : project k = 0) :
    ThreeIndexTerms k := by
  intro m hm
  by_contra hlt
  push Not at hlt
  have h2 : 1 < (Finset.univ.filter fun i : Fin 4 => ¬ 0 < m (Sum.inl i)).card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
      (fun i => 0 < m (Sum.inl i))
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hx hy
  obtain ⟨σ, hσx, hσy⟩ := exists_perm x y hxy
  have hm2 : (m.mapDomain (permVar σ)) (Sum.inl 2) = 0 := by
    rw [← hσx, ← permVar_inl, Finsupp.mapDomain_apply (permVar_inj σ)]; exact hx
  have hm3 : (m.mapDomain (permVar σ)) (Sum.inl 3) = 0 := by
    rw [← hσy, ← permVar_inl, Finsupp.mapDomain_apply (permVar_inj σ)]; exact hy
  have hc : coeff (m.mapDomain (permVar σ)) (project k) = coeff m k := by
    rw [coeff_project, if_pos ⟨hm2, hm3⟩,
      ← coeff_rename_mapDomain (permVar σ) (permVar_inj σ) k m, hinv σ]
  rw [hk, coeff_zero] at hc
  exact (mem_support_iff.mp hm) hc.symm

theorem proj_of_three {k : Poly} (hk : ThreeIndexTerms k) : project k = 0 := by
  ext m
  rw [coeff_project, coeff_zero]
  split_ifs with hc
  · by_contra hne
    have h3 := hk m (mem_support_iff.mpr hne)
    have hsub : (Finset.univ.filter fun i : Fin 4 => 0 < m (Sum.inl i)) ⊆ {0, 1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi2 : i ≠ 2 := fun h => by subst h; omega
      have hi3 : i ≠ 3 := fun h => by subst h; omega
      exact (by decide : ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → i ∈ ({0, 1} : Finset (Fin 4))) i hi2 hi3
    have h4 := Finset.card_le_card hsub
    have h5 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    omega
  · rfl

/-! ## assembly -/

theorem backward (p : Poly) : (∃ (a : ℝ) (k : Poly), a ≠ 0 ∧ k.IsHomogeneous 6 ∧ Invariant k ∧
    ThreeIndexTerms k ∧ p = C a * particular + k) → Admissible 6 p := by
  rintro ⟨a, k, ha, hkh, hki, hk3, rfl⟩
  have hpr : project (C a * particular + k) = C a * (D 0 * D 1 * pairQuartic 0 1) := by
    rw [map_add, map_mul, project_C, project_particular, proj_of_three hk3, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hom_mul (isHomogeneous_C Var a) particular_hom (by norm_num)).add hkh
  · intro σ
    rw [map_add, map_mul, rename_C, particular_inv σ, hki σ]
  · rw [hpr]
    exact mul_ne_zero (by rw [Ne, C_eq_zero]; exact ha) DDQ_ne
  · rw [hpr]
    exact ⟨C a * D 0 * D 1, by ring⟩

theorem forward (p : Poly) (hp : Admissible 6 p) : ∃ (a : ℝ) (k : Poly), a ≠ 0 ∧
    k.IsHomogeneous 6 ∧ Invariant k ∧ ThreeIndexTerms k ∧ p = C a * particular + k := by
  obtain ⟨-, β, hβ, hproj⟩ := hard hp le_rfl
  obtain ⟨hhom, hinv, -, -⟩ := hp
  have hki : Invariant (p - C β * particular) := by
    intro σ
    rw [map_sub, map_mul, rename_C, particular_inv σ, hinv σ]
  refine ⟨β, p - C β * particular, hβ,
    hhom.sub (hom_mul (isHomogeneous_C Var β) particular_hom (by norm_num)), hki, ?_, by ring⟩
  apply three_of_proj hki
  rw [map_sub, map_mul, project_C, project_particular, hproj, sub_self]

theorem three_zero : ThreeIndexTerms 0 := fun m hm => by simp at hm

theorem main_proof : IsLeast {n : ℕ | ∃ p, Admissible n p} 6 ∧
    ∀ p : Poly, Admissible 6 p ↔
      ∃ (a : ℝ) (k : Poly), a ≠ 0 ∧ k.IsHomogeneous 6 ∧ Invariant k ∧
        ThreeIndexTerms k ∧ p = C a * particular + k := by
  refine ⟨⟨⟨particular, backward _ ⟨1, 0, one_ne_zero, isHomogeneous_zero Var ℝ 6,
    fun _ => map_zero _, three_zero, by simp⟩⟩, ?_⟩, fun p => ⟨forward p, backward p⟩⟩
  rintro n ⟨p, hp⟩
  by_contra h
  push Not at h
  have := (hard hp h.le).1
  omega

end OMA.S_mo_175804

theorem OMA.solution : type_of% @OMA.S_mo_175804.main := OMA.S_mo_175804.main_proof
