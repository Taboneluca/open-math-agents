import OMAStatements.S_mo_412727
import Mathlib

namespace OMA.S_mo_412727.Pf

open OMA.S_mo_412727

variable {C : Type}

/-! ## Objects: a leaderless prefix followed by a list of cycles (with colours) -/

abbrev Obj (n : ℕ) (C : Type) := List (Fin n) × List (Cycle n × C)

def wordOf {n : ℕ} (o : Obj n C) : List (Fin n) := o.1 ++ word (o.2.map Prod.fst)

abbrev LeadOK {n : ℕ} (cs : List (Cycle n × C)) : Prop :=
  (∀ c ∈ cs, ∀ x ∈ c.1.2, c.1.1 < x) ∧ cs.Pairwise (fun c d => c.1.1 < d.1.1)

abbrev Good {n : ℕ} (o : Obj n C) : Prop :=
  (wordOf o).Nodup ∧ (∀ a, a ∈ wordOf o) ∧ LeadOK o.2

abbrev K (n : ℕ) (C : Type) := {o : Obj n C // Good o}

def relab {n m : ℕ} (f : Fin n → Fin m) (c : Cycle n × C) : Cycle m × C :=
  ((f c.1.1, c.1.2.map f), c.2)

def prep {n : ℕ} (x : Fin (n+1)) (o : Obj n C) : Obj (n+1) C :=
  (x :: o.1.map x.succAbove, o.2.map (relab x.succAbove))

def lead {n : ℕ} (o : Obj n C) (c : C) : Obj (n+1) C :=
  ([], ((0, o.1.map Fin.succ), c) :: o.2.map (relab Fin.succ))

theorem word_cons {n : ℕ} (c : Cycle n) (cs : List (Cycle n)) :
    word (c :: cs) = c.1 :: (c.2 ++ word cs) := by
  simp [word, List.flatMap_cons]

theorem word_map_relab {n m : ℕ} (f : Fin n → Fin m) (cs : List (Cycle n × C)) :
    word ((cs.map (relab f)).map Prod.fst) = (word (cs.map Prod.fst)).map f := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, word_cons, ih, List.map_append, relab]

theorem wordOf_prep {n : ℕ} (x : Fin (n+1)) (o : Obj n C) :
    wordOf (prep x o) = x :: (wordOf o).map x.succAbove := by
  simp only [wordOf, prep, word_map_relab, List.map_append, List.cons_append]

theorem wordOf_lead {n : ℕ} (o : Obj n C) (c : C) :
    wordOf (lead o c) = (0 : Fin (n+1)) :: (wordOf o).map Fin.succ := by
  simp only [wordOf, lead, List.map_cons, word_cons, word_map_relab, List.map_append,
    List.nil_append, List.cons_append]

theorem leadOK_map {n m : ℕ} {f : Fin n → Fin m} (hf : StrictMono f) (cs : List (Cycle n × C)) :
    LeadOK (cs.map (relab f)) ↔ LeadOK cs := by
  unfold LeadOK
  rw [List.forall_mem_map, List.pairwise_map]
  simp only [relab, List.forall_mem_map, hf.lt_iff_lt]

theorem good_prep {n : ℕ} (x : Fin (n+1)) {o : Obj n C} (h : Good o) : Good (prep x o) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [wordOf_prep, List.nodup_cons]
    exact ⟨fun hx => by
      obtain ⟨a, -, ha⟩ := List.mem_map.1 hx
      exact Fin.succAbove_ne x a ha, h1.map Fin.succAbove_right_injective⟩
  · intro a
    rw [wordOf_prep]
    by_cases hax : a = x
    · subst hax; exact List.mem_cons_self
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hax
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (h2 z))
  · exact (leadOK_map (Fin.strictMono_succAbove x) o.2).2 h3

theorem good_lead {n : ℕ} {o : Obj n C} (h : Good o) (c : C) : Good (lead o c) := by
  have hp := good_prep 0 h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [wordOf_lead]; have := hp.1; rwa [wordOf_prep, Fin.succAbove_zero] at this
  · intro a; rw [wordOf_lead]; have := hp.2.1 a; rwa [wordOf_prep, Fin.succAbove_zero] at this
  · show LeadOK (((0, o.1.map Fin.succ), c) :: o.2.map (relab Fin.succ))
    obtain ⟨h4, h5⟩ := (leadOK_map (Fin.strictMono_succAbove 0 : StrictMono Fin.succ) o.2).2 h3
    refine ⟨?_, ?_⟩
    · intro d hd x hx
      rcases List.mem_cons.1 hd with rfl | hd
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact Fin.succ_pos y
      · exact h4 d hd x hx
    · refine List.pairwise_cons.2 ⟨fun d hd => ?_, h5⟩
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
      exact Fin.succ_pos _

theorem good_of_prep {n : ℕ} {x : Fin (n+1)} {o : Obj n C} (h : Good (prep x o)) : Good o := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [wordOf_prep] at h1 h2
  refine ⟨(List.nodup_cons.1 h1).2.of_map _, fun a => ?_,
    (leadOK_map (Fin.strictMono_succAbove x) o.2).1 h3⟩
  have := h2 (x.succAbove a)
  rcases List.mem_cons.1 this with h | h
  · exact absurd h (Fin.succAbove_ne x a)
  · obtain ⟨b, hb, hab⟩ := List.mem_map.1 h
    rwa [Fin.succAbove_right_injective hab] at hb

theorem good_of_lead {n : ℕ} {o : Obj n C} {c : C} (h : Good (lead o c)) : Good o := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [wordOf_lead] at h1 h2
  refine ⟨(List.nodup_cons.1 h1).2.of_map _, fun a => ?_, ?_⟩
  · have := h2 a.succ
    rcases List.mem_cons.1 this with h | h
    · exact absurd h (Fin.succ_ne_zero a)
    · obtain ⟨b, hb, hab⟩ := List.mem_map.1 h
      rwa [Fin.succ_injective _ hab] at hb
  · have h4 : LeadOK (o.2.map (relab (C := C) Fin.succ)) := by
      obtain ⟨h5, h6⟩ := h3
      exact ⟨fun d hd => h5 d (List.mem_cons_of_mem _ hd), (List.pairwise_cons.1 h6).2⟩
    exact (leadOK_map (Fin.strictMono_succAbove 0 : StrictMono Fin.succ) o.2).1 h4

theorem lift_list {α β : Type*} (f : α → β) :
    ∀ (l : List β), (∀ y ∈ l, ∃ a, f a = y) → ∃ l' : List α, l'.map f = l
  | [], _ => ⟨[], rfl⟩
  | y :: l, h => by
    obtain ⟨a, ha⟩ := h y List.mem_cons_self
    obtain ⟨l', hl'⟩ := lift_list f l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨a :: l', by simp [ha, hl']⟩

theorem mem_word_of {n : ℕ} {cs : List (Cycle n × C)} {c : Cycle n × C} (hc : c ∈ cs) {y : Fin n}
    (hy : y ∈ c.1.1 :: c.1.2) : y ∈ word (cs.map Prod.fst) := by
  unfold word
  exact List.mem_flatMap.2 ⟨c.1, List.mem_map_of_mem hc, hy⟩

theorem lift_cycles {n m : ℕ} (f : Fin n → Fin m) (cs : List (Cycle m × C))
    (h : ∀ y ∈ word (cs.map Prod.fst), ∃ a, f a = y) :
    ∃ cs' : List (Cycle n × C), cs'.map (relab f) = cs := by
  apply lift_list
  intro c hc
  obtain ⟨l0, hl0⟩ := h c.1.1 (mem_word_of hc List.mem_cons_self)
  obtain ⟨r0, hr0⟩ := lift_list f c.1.2 (fun y hy => h y (mem_word_of hc (List.mem_cons_of_mem _ hy)))
  refine ⟨((l0, r0), c.2), ?_⟩
  show ((f l0, r0.map f), c.2) = c
  rw [hl0, hr0]

theorem lt_of_mem_tail {n : ℕ} {c : Cycle n × C} {cs : List (Cycle n × C)} (h : LeadOK (c :: cs))
    {y : Fin n} (hy : y ∈ word (cs.map Prod.fst)) : c.1.1 < y := by
  obtain ⟨h1, h2⟩ := h
  unfold word at hy
  obtain ⟨d, hd, hyd⟩ := List.mem_flatMap.1 hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  have hce := List.rel_of_pairwise_cons h2 he
  rcases List.mem_cons.1 hyd with rfl | hyd
  · exact hce
  · exact lt_trans hce (h1 e (List.mem_cons_of_mem _ he) y hyd)

theorem leader_le {n : ℕ} {c : Cycle n × C} {cs : List (Cycle n × C)} (h : LeadOK (c :: cs))
    {y : Fin n} (hy : y ∈ word ((c :: cs).map Prod.fst)) : c.1.1 ≤ y := by
  rw [List.map_cons, word_cons] at hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact le_rfl
  rcases List.mem_append.1 hy with hy | hy
  · exact le_of_lt (h.1 c List.mem_cons_self y hy)
  · exact le_of_lt (lt_of_mem_tail h hy)

/-! ## The decomposition `K (n+1) ≃ K n ⊕ (Fin n × K n) ⊕ (K n × C)` -/

def up {n : ℕ} : K n C ⊕ (Fin n × K n C) ⊕ (K n C × C) → K (n+1) C
  | Sum.inl k => ⟨prep 0 k.1, good_prep 0 k.2⟩
  | Sum.inr (Sum.inl p) => ⟨prep p.1.succ p.2.1, good_prep _ p.2.2⟩
  | Sum.inr (Sum.inr p) => ⟨lead p.1.1 p.2, good_lead p.1.2 p.2⟩

theorem relab_inj {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f) :
    Function.Injective (relab (C := C) f) := by
  rintro ⟨⟨a1, r1⟩, c1⟩ ⟨⟨a2, r2⟩, c2⟩ h
  simp only [relab, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [hf h1, (List.map_inj_right (fun x y hxy => hf hxy)).1 h2, h3]

theorem prep_inj {n : ℕ} {x : Fin (n+1)} {o1 o2 : Obj n C} (h : prep x o1 = prep x o2) :
    o1 = o2 := by
  simp only [prep, Prod.mk.injEq, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext ((List.map_inj_right (fun a b hab => Fin.succAbove_right_injective hab)).1 h1)
    ((List.map_inj_right (fun a b hab => relab_inj Fin.succAbove_right_injective hab)).1 h2)

theorem lead_inj {n : ℕ} {o1 o2 : Obj n C} {c1 c2 : C} (h : lead o1 c1 = lead o2 c2) :
    o1 = o2 ∧ c1 = c2 := by
  have h' := congrArg Prod.snd h
  simp only [lead, List.cons.injEq, Prod.mk.injEq, true_and] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  exact ⟨Prod.ext ((List.map_inj_right (fun a b hab => Fin.succ_injective _ hab)).1 h1)
    ((List.map_inj_right (fun a b hab => relab_inj (Fin.succ_injective _) hab)).1 h3), h2⟩

theorem up_injective {n : ℕ} : Function.Injective (up (n := n) (C := C)) := by
  intro a b h
  have h' : (up a).1 = (up b).1 := congrArg Subtype.val h
  rcases a with k1 | ⟨i1, k1⟩ | ⟨k1, c1⟩ <;> rcases b with k2 | ⟨i2, k2⟩ | ⟨k2, c2⟩
  · change prep 0 k1.1 = prep 0 k2.1 at h'
    exact congrArg Sum.inl (Subtype.ext (prep_inj h'))
  · change prep 0 k1.1 = prep i2.succ k2.1 at h'
    have hh : (some 0 : Option (Fin (n+1))) = some i2.succ := congrArg (fun o => o.1.head?) h'
    exact absurd (Option.some.inj hh).symm (Fin.succ_ne_zero _)
  · change prep 0 k1.1 = lead k2.1 c2 at h'
    have hh : (some 0 : Option (Fin (n+1))) = none := congrArg (fun o => o.1.head?) h'
    exact absurd hh (Option.some_ne_none _)
  · change prep i1.succ k1.1 = prep 0 k2.1 at h'
    have hh : (some i1.succ : Option (Fin (n+1))) = some 0 := congrArg (fun o => o.1.head?) h'
    exact absurd (Option.some.inj hh) (Fin.succ_ne_zero _)
  · change prep i1.succ k1.1 = prep i2.succ k2.1 at h'
    have hh : (some i1.succ : Option (Fin (n+1))) = some i2.succ :=
      congrArg (fun o => o.1.head?) h'
    have hi : i1 = i2 := Fin.succ_injective _ (Option.some.inj hh)
    subst hi
    exact congrArg (fun k => Sum.inr (Sum.inl (i1, k))) (Subtype.ext (prep_inj h'))
  · change prep i1.succ k1.1 = lead k2.1 c2 at h'
    have hh : (some i1.succ : Option (Fin (n+1))) = none := congrArg (fun o => o.1.head?) h'
    exact absurd hh (Option.some_ne_none _)
  · change lead k1.1 c1 = prep 0 k2.1 at h'
    have hh : (none : Option (Fin (n+1))) = some 0 := congrArg (fun o => o.1.head?) h'
    exact absurd hh.symm (Option.some_ne_none _)
  · change lead k1.1 c1 = prep i2.succ k2.1 at h'
    have hh : (none : Option (Fin (n+1))) = some i2.succ := congrArg (fun o => o.1.head?) h'
    exact absurd hh.symm (Option.some_ne_none _)
  · change lead k1.1 c1 = lead k2.1 c2 at h'
    obtain ⟨h1, rfl⟩ := lead_inj h'
    cases Subtype.ext h1
    rfl

theorem up_surjective {n : ℕ} : Function.Surjective (up (n := n) (C := C)) := by
  rintro ⟨⟨pre, cs⟩, hg⟩
  rcases pre with _ | ⟨x, rest⟩
  · have h0 : (0 : Fin (n+1)) ∈ wordOf (([] : List (Fin (n+1))), cs) := hg.2.1 0
    rcases cs with _ | ⟨⟨⟨l, r⟩, col⟩, cs⟩
    · exact absurd h0 (by simp [wordOf, word])
    · have hlead : LeadOK ((((l, r), col) :: cs) : List (Cycle (n+1) × C)) := hg.2.2
      have hl : l = 0 :=
        le_antisymm (leader_le hlead (by simpa [wordOf] using h0)) (Fin.zero_le _)
      subst hl
      obtain ⟨r0, hr0⟩ := lift_list Fin.succ r (fun y hy =>
        Fin.exists_succ_eq.2 (hlead.1 _ List.mem_cons_self y hy).ne')
      obtain ⟨cs0, hcs0⟩ := lift_cycles Fin.succ cs (fun y hy =>
        Fin.exists_succ_eq.2 (lt_of_mem_tail hlead hy).ne')
      have hE : lead ((r0, cs0) : Obj n C) col = ([], ((0, r), col) :: cs) := by
        simp only [lead, hr0, hcs0]
      have hg0 : Good ((r0, cs0) : Obj n C) := good_of_lead (c := col) (by rw [hE]; exact hg)
      exact ⟨Sum.inr (Sum.inr (⟨(r0, cs0), hg0⟩, col)), Subtype.ext hE⟩
  · have hnd := hg.1
    rw [show wordOf ((x :: rest, cs) : Obj (n+1) C) = x :: wordOf ((rest, cs) : Obj (n+1) C)
      from rfl] at hnd
    have hx : ∀ y ∈ wordOf ((rest, cs) : Obj (n+1) C), ∃ a, x.succAbove a = y := fun y hy =>
      Fin.exists_succAbove_eq (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hy))
    obtain ⟨r0, hr0⟩ := lift_list x.succAbove rest (fun y hy => hx y (List.mem_append_left _ hy))
    obtain ⟨cs0, hcs0⟩ :=
      lift_cycles x.succAbove cs (fun y hy => hx y (List.mem_append_right _ hy))
    have hE : prep x ((r0, cs0) : Obj n C) = (x :: rest, cs) := by
      simp only [prep, hr0, hcs0]
    have hg0 : Good ((r0, cs0) : Obj n C) := good_of_prep (x := x) (by rw [hE]; exact hg)
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
    · exact ⟨Sum.inl ⟨(r0, cs0), hg0⟩, Subtype.ext hE⟩
    · exact ⟨Sum.inr (Sum.inl (i, ⟨(r0, cs0), hg0⟩)), Subtype.ext hE⟩

theorem obj0 (o : Obj 0 C) : o = ([], []) := by
  rcases o with ⟨_ | ⟨a, _⟩, _ | ⟨c, _⟩⟩
  · rfl
  · exact c.1.1.elim0
  · exact a.elim0
  · exact a.elim0

theorem finite_K [Finite C] : ∀ n, Finite (K n C)
  | 0 => by
    haveI : Subsingleton (K 0 C) :=
      ⟨fun a b => Subtype.ext ((obj0 a.1).trans (obj0 b.1).symm)⟩
    infer_instance
  | n+1 => by
    haveI := finite_K n
    exact Finite.of_surjective _ up_surjective

instance instFiniteK [Finite C] (n : ℕ) : Finite (K n C) := finite_K n

/-! ## Counting lemmas -/

theorem card_congr_iff {α : Type*} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    Nat.card {a // P a} = Nat.card {a // Q a} := Nat.card_congr (Equiv.subtypeEquivRight h)

theorem card_false {α : Type*} {P : α → Prop} (h : ∀ a, ¬ P a) : Nat.card {a // P a} = 0 := by
  haveI : IsEmpty {a // P a} := ⟨fun a => h a.1 a.2⟩
  exact Nat.card_of_isEmpty

def subSum {α β : Type*} (P : α ⊕ β → Prop) :
    {s // P s} ≃ {a // P (Sum.inl a)} ⊕ {b // P (Sum.inr b)} where
  toFun s := match s with
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  invFun t := match t with
    | Sum.inl a => ⟨Sum.inl a.1, a.2⟩
    | Sum.inr b => ⟨Sum.inr b.1, b.2⟩
  left_inv s := by rcases s with ⟨a | b, h⟩ <;> rfl
  right_inv t := by rcases t with ⟨a, h⟩ | ⟨b, h⟩ <;> rfl

theorem card_sum_split {α β : Type*} [Finite α] [Finite β] (P : α ⊕ β → Prop) :
    Nat.card {s // P s} = Nat.card {a // P (Sum.inl a)} + Nat.card {b // P (Sum.inr b)} := by
  rw [Nat.card_congr (subSum P), Nat.card_sum]

theorem card_prod_fst {α β : Type*} (P : β → Prop) :
    Nat.card {p : α × β // P p.2} = Nat.card α * Nat.card {b // P b} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }

theorem card_prod_snd {α β : Type*} (P : α → Prop) :
    Nat.card {p : α × β // P p.1} = Nat.card {a // P a} * Nat.card β := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), q.1.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }

theorem card_prod_false {α : Type*} (P : α → Prop) :
    Nat.card {p : α × Bool // P p.1 ∧ p.2 = false} = Nat.card {a // P a} :=
  Nat.card_congr
    { toFun := fun p => ⟨p.1.1, p.2.1⟩
      invFun := fun a => ⟨(a.1, false), a.2, rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm)
      right_inv := fun a => rfl }

theorem card_up {n : ℕ} [Finite C] (P : Obj (n+1) C → Prop) (P0 Q : Obj n C → Prop)
    (R : Obj n C → C → Prop)
    (h0 : ∀ k : K n C, P (prep 0 k.1) ↔ P0 k.1)
    (h1 : ∀ (i : Fin n) (k : K n C), P (prep i.succ k.1) ↔ Q k.1)
    (h2 : ∀ (k : K n C) (c : C), P (lead k.1 c) ↔ R k.1 c) :
    Nat.card {k : K (n+1) C // P k.1} = Nat.card {k : K n C // P0 k.1} +
      n * Nat.card {k : K n C // Q k.1} + Nat.card {p : K n C × C // R p.1.1 p.2} := by
  have hc : Nat.card {k : K (n+1) C // P k.1} =
      Nat.card {a : K n C ⊕ (Fin n × K n C) ⊕ (K n C × C) // P (up a).1} :=
    (Nat.card_congr (Equiv.subtypeEquiv (p := fun a => P (up a).1) (q := fun k => P k.1)
      (Equiv.ofBijective _ ⟨up_injective, up_surjective⟩) (fun a => Iff.rfl))).symm
  rw [hc, card_sum_split, card_sum_split]
  have e0 : Nat.card {a : K n C // P (up (Sum.inl a)).1} = Nat.card {k : K n C // P0 k.1} :=
    card_congr_iff (fun k => h0 k)
  have e1 : Nat.card {b : Fin n × K n C // P (up (Sum.inr (Sum.inl b))).1} =
      n * Nat.card {k : K n C // Q k.1} := by
    calc Nat.card {b : Fin n × K n C // P (up (Sum.inr (Sum.inl b))).1}
        = Nat.card {b : Fin n × K n C // Q b.2.1} := card_congr_iff (fun b => h1 b.1 b.2)
      _ = Nat.card (Fin n) * Nat.card {k : K n C // Q k.1} :=
          card_prod_fst (fun k : K n C => Q k.1)
      _ = n * Nat.card {k : K n C // Q k.1} := by simp
  have e2 : Nat.card {b : K n C × C // P (up (Sum.inr (Sum.inr b))).1} =
      Nat.card {p : K n C × C // R p.1.1 p.2} :=
    card_congr_iff (fun b => h2 b.1 b.2)
  rw [e0, e1, e2, add_assoc]

theorem card_up' {n : ℕ} [Finite C] (P : Obj (n+1) C → Prop) (P0 Q R : Obj n C → Prop)
    (h0 : ∀ k : K n C, P (prep 0 k.1) ↔ P0 k.1)
    (h1 : ∀ (i : Fin n) (k : K n C), P (prep i.succ k.1) ↔ Q k.1)
    (h2 : ∀ (k : K n C) (c : C), P (lead k.1 c) ↔ R k.1) :
    Nat.card {k : K (n+1) C // P k.1} = Nat.card {k : K n C // P0 k.1} +
      n * Nat.card {k : K n C // Q k.1} + Nat.card {k : K n C // R k.1} * Nat.card C := by
  rw [card_up P P0 Q (fun o _ => R o) h0 h1 h2]
  congr 1
  exact card_prod_snd (fun k : K n C => R k.1)

/-! ## Statistics -/

theorem oddAscents_add_two {n : ℕ} :
    ∀ (l : List (Fin n)) (r : ℕ), oddAscents (r+2) l = oddAscents r l
  | [], r => rfl
  | x :: xs, r => by
    simp only [oddAscents]
    split_ifs
    · omega
    · rw [show r + 2 + 1 = (r + 1) + 2 by omega]
      exact oddAscents_add_two xs (r+1)

theorem oddAscents_map {n m : ℕ} {f : Fin n → Fin m} (hf : StrictMono f) :
    ∀ (l : List (Fin n)) (r : ℕ), oddAscents r (l.map f) = oddAscents r l
  | [], r => rfl
  | x :: xs, r => by
    have hc : ((xs.map f).all fun y => decide (f x < y)) = (xs.all fun y => decide (x < y)) := by
      simp only [List.all_map, Function.comp_def, hf.lt_iff_lt]
    rw [List.map_cons]
    simp only [oddAscents]
    rw [hc, oddAscents_map hf xs 0, oddAscents_map hf xs (r+1)]

def sA {n : ℕ} (r : ℕ) (o : Obj n C) : ℕ := oddAscents r (wordOf o)

theorem sA_two {n : ℕ} (o : Obj n C) : sA 2 o = sA 0 o := oddAscents_add_two _ 0

theorem sA_prep_zero {n : ℕ} (r : ℕ) (o : Obj n C) : sA r (prep 0 o) = (r+1) % 2 + sA 0 o := by
  have hall : ((wordOf o).map (Fin.succAbove (0 : Fin (n+1)))).all
      (fun y => decide ((0 : Fin (n+1)) < y)) = true := by
    simp [List.all_eq_true, Fin.succ_pos]
  unfold sA
  rw [wordOf_prep]
  simp only [oddAscents]
  rw [if_pos hall, oddAscents_map (Fin.strictMono_succAbove 0)]

theorem sA_prep_succ {n : ℕ} (r : ℕ) (i : Fin n) {o : Obj n C} (h : Good o) :
    sA r (prep i.succ o) = sA (r+1) o := by
  have hall : ¬ (((wordOf o).map (Fin.succAbove i.succ)).all
      (fun y => decide (i.succ < y)) = true) := by
    intro hc
    rw [List.all_eq_true] at hc
    have := hc (i.succ.succAbove i) (List.mem_map_of_mem (h.2.1 i))
    rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at this
    exact absurd (of_decide_eq_true this) (not_lt.2 (le_of_lt Fin.castSucc_lt_succ))
  unfold sA
  rw [wordOf_prep]
  simp only [oddAscents]
  rw [if_neg hall, oddAscents_map (Fin.strictMono_succAbove _)]

theorem sA_lead {n : ℕ} (r : ℕ) (o : Obj n C) (c : C) :
    sA r (lead o c) = (r+1) % 2 + sA 0 o := by
  rw [← sA_prep_zero]
  unfold sA
  rw [wordOf_lead, wordOf_prep, Fin.succAbove_zero]

theorem sA_prep_zero0 {n : ℕ} (o : Obj n C) : sA 0 (prep 0 o) = 1 + sA 0 o := by
  have := sA_prep_zero 0 o; omega
theorem sA_prep_zero1 {n : ℕ} (o : Obj n C) : sA 1 (prep 0 o) = sA 0 o := by
  have := sA_prep_zero 1 o; omega
theorem sA_prep_succ0 {n : ℕ} (i : Fin n) {o : Obj n C} (h : Good o) :
    sA 0 (prep i.succ o) = sA 1 o := sA_prep_succ 0 i h
theorem sA_prep_succ1 {n : ℕ} (i : Fin n) {o : Obj n C} (h : Good o) :
    sA 1 (prep i.succ o) = sA 0 o := (sA_prep_succ 1 i h).trans (sA_two o)
theorem sA_lead0 {n : ℕ} (o : Obj n C) (c : C) : sA 0 (lead o c) = 1 + sA 0 o := by
  have := sA_lead 0 o c; omega
theorem sA_lead1 {n : ℕ} (o : Obj n C) (c : C) : sA 1 (lead o c) = sA 0 o := by
  have := sA_lead 1 o c; omega

def oddc {n : ℕ} (o : Obj n C) : Prop := ∀ c ∈ o.2, Odd (1 + c.1.2.length)

def headF {n : ℕ} (o : Obj n Bool) : Prop := (o.2.head?.map Prod.snd).getD false = false

theorem oddc_prep {n : ℕ} (x : Fin (n+1)) (o : Obj n C) : oddc (prep x o) ↔ oddc o := by
  unfold oddc prep
  simp only [List.forall_mem_map, relab, List.length_map]

theorem oddc_lead {n : ℕ} (o : Obj n C) (c : C) :
    oddc (lead o c) ↔ Odd (1 + o.1.length) ∧ oddc o := by
  unfold oddc lead
  simp only [List.forall_mem_cons, List.forall_mem_map, relab, List.length_map]

theorem prep_len1 {n : ℕ} (x : Fin (n+1)) (o : Obj n C) :
    (prep x o).1.length = o.1.length + 1 := by simp [prep]
theorem prep_len2 {n : ℕ} (x : Fin (n+1)) (o : Obj n C) :
    (prep x o).2.length = o.2.length := by simp [prep]
theorem lead_len1 {n : ℕ} (o : Obj n C) (c : C) : (lead o c).1.length = 0 := rfl
theorem lead_len2 {n : ℕ} (o : Obj n C) (c : C) :
    (lead o c).2.length = o.2.length + 1 := by simp [lead]

theorem odd_one_add (m : ℕ) : Odd (1 + m) ↔ Even m := by
  simp only [Nat.odd_iff, Nat.even_iff]; omega

def PA {n : ℕ} (j : ℕ) (o : Obj n Unit) : Prop := sA 0 o = j
def PB {n : ℕ} (j : ℕ) (o : Obj n Unit) : Prop := sA 1 o = j
def PE {n : ℕ} (j : ℕ) (o : Obj n Bool) : Prop := oddc o ∧ Even o.1.length ∧ o.2.length = j
def PO {n : ℕ} (j : ℕ) (o : Obj n Bool) : Prop := oddc o ∧ ¬ Even o.1.length ∧ o.2.length = j
def PL {n : ℕ} (j : ℕ) (o : Obj n Unit) : Prop := o.1 = [] ∧ sA 0 o = j
def PR {n : ℕ} (j : ℕ) (o : Obj n Bool) : Prop := (o.1 = [] ∧ oddc o ∧ headF o) ∧ o.2.length = j
def PF {n : ℕ} (_ : Obj n C) : Prop := False

theorem card_PF {n : ℕ} : Nat.card {k : K n C // PF k.1} = 0 := card_false (fun _ h => h)

theorem PE_prep {n j : ℕ} (x : Fin (n+1)) (o : Obj n Bool) : PE j (prep x o) ↔ PO j o := by
  unfold PE PO
  rw [oddc_prep, prep_len1, prep_len2, Nat.even_add_one]

theorem PO_prep {n j : ℕ} (x : Fin (n+1)) (o : Obj n Bool) : PO j (prep x o) ↔ PE j o := by
  unfold PE PO
  rw [oddc_prep, prep_len1, prep_len2, Nat.even_add_one, not_not]

theorem PE_lead {n j : ℕ} (o : Obj n Bool) (c : Bool) : PE (j+1) (lead o c) ↔ PE j o := by
  unfold PE
  rw [oddc_lead, lead_len1, lead_len2, odd_one_add]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨h2, h1, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, ⟨0, rfl⟩, by omega⟩

theorem PE_lead_zero {n : ℕ} (o : Obj n Bool) (c : Bool) : ¬ PE 0 (lead o c) := by
  unfold PE
  rw [lead_len2]
  rintro ⟨-, -, h⟩
  omega

theorem PO_lead {n j : ℕ} (o : Obj n Bool) (c : Bool) : ¬ PO j (lead o c) := by
  unfold PO
  rw [lead_len1]
  rintro ⟨-, h, -⟩
  exact h ⟨0, rfl⟩

theorem PR_lead {n j : ℕ} (o : Obj n Bool) (c : Bool) :
    PR (j+1) (lead o c) ↔ PE j o ∧ c = false := by
  unfold PR PE headF
  rw [oddc_lead, lead_len2, odd_one_add]
  constructor
  · rintro ⟨⟨-, ⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h2, h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨rfl, ⟨h2, h1⟩, h4⟩, by omega⟩

noncomputable def A (n j : ℕ) : ℕ := Nat.card {k : K n Unit // PA j k.1}
noncomputable def B (n j : ℕ) : ℕ := Nat.card {k : K n Unit // PB j k.1}
noncomputable def E (n j : ℕ) : ℕ := Nat.card {k : K n Bool // PE j k.1}
noncomputable def O (n j : ℕ) : ℕ := Nat.card {k : K n Bool // PO j k.1}

theorem recA_succ (n j : ℕ) : A (n+1) (j+1) = 2 * A n j + n * B n (j+1) := by
  have := card_up' (C := Unit) (n := n) (PA (j+1)) (PA j) (PB (j+1)) (PA j)
    (fun k => by unfold PA; rw [sA_prep_zero0]; omega)
    (fun i k => by unfold PA PB; rw [sA_prep_succ0 i k.2])
    (fun k c => by unfold PA; rw [sA_lead0]; omega)
  unfold A B
  rw [this, Nat.card_unique (α := Unit)]
  ring

theorem recA_zero (n : ℕ) : A (n+1) 0 = n * B n 0 := by
  have := card_up' (C := Unit) (n := n) (PA 0) PF (PB 0) PF
    (fun k => iff_false_intro (by unfold PA; rw [sA_prep_zero0]; omega))
    (fun i k => by unfold PA PB; rw [sA_prep_succ0 i k.2])
    (fun k c => iff_false_intro (by unfold PA; rw [sA_lead0]; omega))
  unfold A B
  rw [this]
  simp [card_PF]

theorem recB (n j : ℕ) : B (n+1) j = (n+2) * A n j := by
  have := card_up' (C := Unit) (n := n) (PB j) (PA j) (PA j) (PA j)
    (fun k => by unfold PA PB; rw [sA_prep_zero1])
    (fun i k => by unfold PA PB; rw [sA_prep_succ1 i k.2])
    (fun k c => by unfold PA PB; rw [sA_lead1])
  unfold A B
  rw [this, Nat.card_unique (α := Unit)]
  ring

theorem recE_succ (n j : ℕ) : E (n+1) (j+1) = (n+1) * O n (j+1) + 2 * E n j := by
  have := card_up' (C := Bool) (n := n) (PE (j+1)) (PO (j+1)) (PO (j+1)) (PE j)
    (fun k => PE_prep 0 k.1) (fun i k => PE_prep i.succ k.1) (fun k c => PE_lead k.1 c)
  unfold E O
  rw [this, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

theorem recE_zero (n : ℕ) : E (n+1) 0 = (n+1) * O n 0 := by
  have := card_up' (C := Bool) (n := n) (PE 0) (PO 0) (PO 0) PF
    (fun k => PE_prep 0 k.1) (fun i k => PE_prep i.succ k.1)
    (fun k c => iff_false_intro (PE_lead_zero k.1 c))
  unfold E O
  rw [this, card_PF]
  ring

theorem recO (n j : ℕ) : O (n+1) j = (n+1) * E n j := by
  have := card_up' (C := Bool) (n := n) (PO j) (PE j) (PE j) PF
    (fun k => PO_prep 0 k.1) (fun i k => PO_prep i.succ k.1)
    (fun k c => iff_false_intro (PO_lead k.1 c))
  unfold E O
  rw [this, card_PF]
  ring

theorem good0 : Good (([], []) : Obj 0 C) :=
  ⟨List.nodup_nil, fun a => a.elim0, ⟨fun c hc => absurd hc List.not_mem_nil, List.Pairwise.nil⟩⟩

theorem card_K0_pos (P : Obj 0 C → Prop) (h : P ([], [])) : Nat.card {k : K 0 C // P k.1} = 1 :=
  Nat.card_eq_one_iff_exists.2
    ⟨⟨⟨([], []), good0⟩, h⟩, fun y => Subtype.ext (Subtype.ext (obj0 y.1.1))⟩

theorem card_K0_neg (P : Obj 0 C → Prop) (h : ¬ P ([], [])) :
    Nat.card {k : K 0 C // P k.1} = 0 :=
  card_false (fun k hk => h (obj0 k.1 ▸ hk))

theorem A_zero (j : ℕ) : A 0 j = E 0 j := by
  unfold A E
  by_cases hj : j = 0
  · subst hj
    have hA : PA 0 (([], []) : Obj 0 Unit) := by unfold PA; rfl
    have hE : PE 0 (([], []) : Obj 0 Bool) := by
      unfold PE oddc; exact ⟨fun c hc => absurd hc List.not_mem_nil, ⟨0, rfl⟩, rfl⟩
    rw [card_K0_pos (PA 0) hA, card_K0_pos (PE 0) hE]
  · have hA : ¬ PA j (([], []) : Obj 0 Unit) := fun h => hj (by unfold PA at h; exact h.symm)
    have hE : ¬ PE j (([], []) : Obj 0 Bool) := fun h => hj (by unfold PE at h; exact h.2.2.symm)
    rw [card_K0_neg (PA j) hA, card_K0_neg (PE j) hE]

theorem O_zero (j : ℕ) : O 0 j = 0 := by
  unfold O
  exact card_K0_neg (PO j) (fun h => by unfold PO at h; exact h.2.1 ⟨0, rfl⟩)

theorem A_eq_E : ∀ n, (∀ j, A n j = E n j) ∧ (∀ j, A (n+1) j = E (n+1) j)
  | 0 => by
    refine ⟨A_zero, fun j => ?_⟩
    cases j with
    | zero => rw [recA_zero, recE_zero, O_zero]; simp
    | succ j => rw [recA_succ, recE_succ, O_zero, A_zero]; ring
  | n+1 => by
    obtain ⟨h1, h2⟩ := A_eq_E n
    refine ⟨h2, fun j => ?_⟩
    cases j with
    | zero => rw [recA_zero, recE_zero, recB, recO, h1]; ring
    | succ j => rw [recA_succ, recE_succ, recB, recO, h1, h2]; ring

/-! ## Linking to the statement -/

theorem perm_iff {n : ℕ} (l : List (Fin n)) :
    l.Perm (List.finRange n) ↔ l.Nodup ∧ ∀ a, a ∈ l :=
  ⟨fun h => ⟨h.nodup_iff.2 (List.nodup_finRange n), fun a => h.mem_iff.2 (List.mem_finRange a)⟩,
   fun ⟨h1, h2⟩ => (List.perm_ext_iff_of_nodup h1 (List.nodup_finRange n)).2
     (fun a => by simp [h2])⟩

theorem good_nil_iff {n : ℕ} (cs : List (Cycle n × C)) :
    Good (([], cs) : Obj n C) ↔ canonical (cs.map Prod.fst) := by
  simp only [Good, LeadOK, canonical, wordOf, List.nil_append, perm_iff, List.forall_mem_map,
    List.pairwise_map, and_assoc]

theorem map_fst_pair {α : Type*} (l : List α) : (l.map (fun c => (c, ()))).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, ih]

theorem map_pair_fst {α : Type*} (l : List (α × Unit)) :
    (l.map Prod.fst).map (fun c => (c, ())) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, ih]

def eL (n : ℕ) : Permutations n ≃ {k : K n Unit // k.1.1 = []} where
  toFun p := ⟨⟨([], p.1.map (fun c => (c, ()))),
    (good_nil_iff _).2 (by rw [map_fst_pair]; exact p.2)⟩, rfl⟩
  invFun k := ⟨k.1.1.2.map Prod.fst, (good_nil_iff _).1 (by
    have e : k.1.1 = ([], k.1.1.2) := Prod.ext k.2 rfl
    exact e ▸ k.1.2)⟩
  left_inv p := Subtype.ext (map_fst_pair p.1)
  right_inv k := Subtype.ext (Subtype.ext (Prod.ext k.2.symm (map_pair_fst _)))

def eR (n : ℕ) : OddColoured n ≃ {k : K n Bool // k.1.1 = [] ∧ oddc k.1 ∧ headF k.1} where
  toFun c := ⟨⟨([], c.1), (good_nil_iff _).2 c.2.1⟩, rfl, c.2.2.1, c.2.2.2⟩
  invFun k := ⟨k.1.1.2, (good_nil_iff _).1 (by
    have e : k.1.1 = ([], k.1.1.2) := Prod.ext k.2.1 rfl
    exact e ▸ k.1.2), k.2.2.1, k.2.2.2⟩
  left_inv c := rfl
  right_inv k := Subtype.ext (Subtype.ext (Prod.ext k.2.1.symm rfl))

instance instFinPerm (n : ℕ) : Finite (Permutations n) := Finite.of_equiv _ (eL n).symm
instance instFinOdd (n : ℕ) : Finite (OddColoured n) := Finite.of_equiv _ (eR n).symm

theorem cardL (n j : ℕ) : Nat.card {p : Permutations n // oddAscents 0 (word p.val) = j} =
    Nat.card {k : K n Unit // PL j k.1} := by
  have h1 : ∀ p : Permutations n, oddAscents 0 (word p.val) = j ↔ sA 0 (eL n p).1.1 = j := by
    intro p
    show _ ↔ oddAscents 0 ([] ++ word ((p.1.map (fun c => (c, ()))).map Prod.fst)) = j
    rw [List.nil_append, map_fst_pair]
  exact (Nat.card_congr (Equiv.subtypeEquiv (q := fun k => sA 0 k.1.1 = j) (eL n) h1)).trans
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun k : K n Unit => k.1.1 = [])
      (fun k => sA 0 k.1 = j)))

theorem cardR (n j : ℕ) : Nat.card {c : OddColoured n // c.val.length = j} =
    Nat.card {k : K n Bool // PR j k.1} :=
  (Nat.card_congr (Equiv.subtypeEquiv (q := fun k => k.1.1.2.length = j) (eR n)
    (fun c => Iff.rfl))).trans
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun k : K n Bool => k.1.1 = [] ∧ oddc k.1 ∧ headF k.1) (fun k => k.1.2.length = j)))

theorem cardL_succ (n j : ℕ) : Nat.card {k : K (n+1) Unit // PL (j+1) k.1} = A n j := by
  have := card_up' (C := Unit) (n := n) (PL (j+1)) PF PF (PA j)
    (fun k => iff_false_intro (fun h => by unfold PL at h; exact List.cons_ne_nil _ _ h.1))
    (fun i k => iff_false_intro (fun h => by unfold PL at h; exact List.cons_ne_nil _ _ h.1))
    (fun k c => by
      unfold PL PA; rw [sA_lead0]
      exact ⟨fun h => by have := h.2; omega, fun h => ⟨rfl, by omega⟩⟩)
  rw [this]
  unfold A
  simp [card_PF]

theorem cardL_zero (n : ℕ) : Nat.card {k : K (n+1) Unit // PL 0 k.1} = 0 := by
  have := card_up' (C := Unit) (n := n) (PL 0) PF PF PF
    (fun k => iff_false_intro (fun h => by unfold PL at h; exact List.cons_ne_nil _ _ h.1))
    (fun i k => iff_false_intro (fun h => by unfold PL at h; exact List.cons_ne_nil _ _ h.1))
    (fun k c => iff_false_intro (fun h => by
      unfold PL at h; rw [sA_lead0] at h; have := h.2; omega))
  rw [this]
  simp [card_PF]

theorem cardR_succ (n j : ℕ) : Nat.card {k : K (n+1) Bool // PR (j+1) k.1} = E n j := by
  have := card_up (C := Bool) (n := n) (PR (j+1)) PF PF (fun o c => PE j o ∧ c = false)
    (fun k => iff_false_intro (fun h => by unfold PR at h; exact List.cons_ne_nil _ _ h.1.1))
    (fun i k => iff_false_intro (fun h => by unfold PR at h; exact List.cons_ne_nil _ _ h.1.1))
    (fun k c => PR_lead k.1 c)
  rw [this, card_PF, card_prod_false (fun k : K n Bool => PE j k.1)]
  unfold E
  ring

theorem cardR_zero (n : ℕ) : Nat.card {k : K (n+1) Bool // PR 0 k.1} = 0 := by
  have := card_up' (C := Bool) (n := n) (PR 0) PF PF PF
    (fun k => iff_false_intro (fun h => by unfold PR at h; exact List.cons_ne_nil _ _ h.1.1))
    (fun i k => iff_false_intro (fun h => by unfold PR at h; exact List.cons_ne_nil _ _ h.1.1))
    (fun k c => iff_false_intro (fun h => by
      unfold PR at h; rw [lead_len2] at h; exact absurd h.2 (Nat.succ_ne_zero _)))
  rw [this]
  simp [card_PF]

theorem fiber_eq (n j : ℕ) :
    Nat.card {k : K n Unit // PL j k.1} = Nat.card {k : K n Bool // PR j k.1} := by
  cases n with
  | zero =>
    by_cases hj : j = 0
    · subst hj
      have hL : PL 0 (([], []) : Obj 0 Unit) := by unfold PL; exact ⟨rfl, rfl⟩
      have hR : PR 0 (([], []) : Obj 0 Bool) := by
        unfold PR headF oddc; exact ⟨⟨rfl, fun c hc => absurd hc List.not_mem_nil, rfl⟩, rfl⟩
      rw [card_K0_pos (PL 0) hL, card_K0_pos (PR 0) hR]
    · have hL : ¬ PL j (([], []) : Obj 0 Unit) := fun h => hj (by unfold PL at h; exact h.2.symm)
      have hR : ¬ PR j (([], []) : Obj 0 Bool) := fun h => hj (by unfold PR at h; exact h.2.symm)
      rw [card_K0_neg (PL j) hL, card_K0_neg (PR j) hR]
  | succ n =>
    cases j with
    | zero => rw [cardL_zero, cardR_zero]
    | succ j => rw [cardL_succ, cardR_succ, (A_eq_E n).1 j]

theorem fiber_lemma {α β : Type*} [Finite α] [Finite β] (f : α → ℕ) (g : β → ℕ)
    (h : ∀ j, Nat.card {a // f a = j} = Nat.card {b // g b = j}) :
    ∃ e : α ≃ β, ∀ a, f a = g (e a) := by
  have ej : ∀ j, {a // f a = j} ≃ {b // g b = j} := fun j => (Finite.card_eq.1 (h j)).some
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight ej).trans (Equiv.sigmaFiberEquiv g)), fun a => ?_⟩
  exact ((ej (f a)) ⟨a, rfl⟩).2.symm

end OMA.S_mo_412727.Pf

theorem OMA.solution : type_of% @OMA.S_mo_412727.main := by
  intro n
  exact OMA.S_mo_412727.Pf.fiber_lemma
    (fun p : OMA.S_mo_412727.Permutations n => OMA.S_mo_412727.oddAscents 0
      (OMA.S_mo_412727.word p.val))
    (fun c : OMA.S_mo_412727.OddColoured n => c.val.length)
    (fun j => (OMA.S_mo_412727.Pf.cardL n j).trans
      ((OMA.S_mo_412727.Pf.fiber_eq n j).trans (OMA.S_mo_412727.Pf.cardR n j).symm))

