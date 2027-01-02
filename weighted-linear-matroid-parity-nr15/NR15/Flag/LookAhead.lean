import NR15.Flag.History

/-! T1. Discrete look-ahead, including an explicit terminating test and the
connection to stored membership bits in T2. Only successive counts are
examined. No logarithm in the width parameter enters this choice. -/
set_option autoImplicit false
namespace NR15.Flag.Tail

open Finset NR53
variable {p f q R D i : ℕ} {P : ℕ → ℕ}

def stop (P : ℕ → ℕ) (f i : ℕ) : Prop := P (i+1) ≤ f * max 1 (P i)

instance (P : ℕ → ℕ) (f i : ℕ) : Decidable (stop P f i) :=
  inferInstanceAs (Decidable (P (i+1) ≤ f * max 1 (P i)))

def search (P : ℕ → ℕ) (f : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, b+1 => if stop P f i then i else search P f (i+1) b

def Failed (P : ℕ → ℕ) (f i : ℕ) : Prop := ∀ j < i, ¬ stop P f j

theorem Failed.lower (h : Failed P f i) (hf : 0 < f) : i ≤ P i ∧ f^i ≤ max 1 (P i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have k := lt_of_not_ge (h i (by omega))
    obtain ⟨a,b⟩ := ih (fun j hj => h j (by omega))
    have l := Nat.le_mul_of_pos_left (max 1 (P i)) hf
    rw [pow_succ,mul_comm]
    have t := Nat.mul_le_mul_left f b
    omega

theorem search_ok (h : Failed P f i) (hf : 0 < f) (hp : ∀ j, P j ≤ q)
    (b : ℕ) (room : q < i + b) :
    let t := search P f i b
    stop P f t ∧ Failed P f t ∧ i ≤ t ∧ t < i+b := by
  induction b generalizing i with
  | zero =>
    have r := (h.lower hf).1.trans (hp i)
    omega
  | succ b ih =>
    rw [search]
    split
    · exact ⟨by assumption,h,le_rfl,by omega⟩
    next w =>
      have k : Failed P f (i+1) := by
        intro j bj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bj) with a|a
        · exact h _ a
        · rwa [a]
      obtain ⟨s,t,l,v⟩ := ih k (by omega)
      exact ⟨s,t,by omega,by omega⟩

def pick (P : ℕ → ℕ) (f q : ℕ) := search P f 0 (q+1)

theorem pick_ok (hf : 0 < f) (hp : ∀ j, P j ≤ q) :
    stop P f (pick P f q) ∧ Failed P f (pick P f q) ∧ pick P f q ≤ q := by
  obtain ⟨s,u,_,v⟩ := search_ok (show Failed P f 0 from by simp [Failed]) hf hp (q+1) (by omega)
  exact ⟨s,u,by simpa [pick] using v⟩

theorem Failed.power (h : Failed P (R^D) i) (hr : 0 < R) (hp : P i ≤ q) :
    (R^i)^D ≤ max 1 q := by
  rw [← pow_mul,mul_comm i D,pow_mul]
  exact (h.lower (pow_pos hr D)).2.trans (max_le_max le_rfl hp)

def width (L R i : ℕ) := 8*L*R^i

theorem Failed.width (h : Failed P (R^D) i) (hr : 0 < R) (hp : P i ≤ q)
    (L : ℕ) : (R * Tail.width L R i)^D ≤ (8*L*R)^D * max 1 q := by
  rw [Tail.width,show R*(8*L*R^i) = (8*L*R)*R^i by ring,mul_pow]
  exact Nat.mul_le_mul_left _ (h.power hr hp)

/-- Total expanded width over all successive trials. -/
theorem trial_sum (hr : 2 ≤ R) (L i : ℕ) :
    (∑ j ∈ range (i+1), width L R j) ≤ 2*width L R i := by
  induction i with
  | zero => simp; omega
  | succ i ih =>
    have b := Nat.mul_le_mul_right (width L R i) hr
    have e : width L R (i+1) = R * width L R i := by unfold width; rw [pow_succ]; ring
    rw [sum_range_succ]
    omega

theorem no_second_flip (X Y W : Selection p)
    (same : W ∩ changed X Y = Y ∩ changed X Y) :
    distance X Y + distance Y W = distance X W := by
  have z : candidates X Y W = ∅ := by
    ext a
    have t := congrArg (fun s : Selection p => a ∈ s) same
    simp only [mem_inter] at t
    simp only [candidates,mem_inter,changed,mem_union,mem_sdiff,notMem_empty,iff_false] at *
    tauto
  have := toggle X Y W
  rw [z,card_empty,mul_zero,add_zero] at this
  exact this

def counts (X Z : Selection p) (Y : ℕ → Selection p) (j : ℕ) :=
  #(candidates X (Y j) Z)

/-- The look-ahead exposure can be larger than the observed part.
A bit flipped in the first part is never flipped a second time
during deeper exposure. -/
theorem guarded (X Z : Selection p) (Y : ℕ → Selection p)
    (h : stop (counts X Z Y) f i)
    (same : Y (i+1) ∩ changed X (Y i) = Y i ∩ changed X (Y i)) :
    Guard f X (Y (i+1)) Z (changed X (Y i)) := by
  unfold Guard seen
  rw [visible _ _ _ _ same,← full_candidates]
  exact h

theorem counts_le {X Z : Selection p} {Y : ℕ → Selection p}
    (x : X.card ≤ q) (y : ∀ j, (Y j).card ≤ q) : ∀ j, counts X Z Y j ≤ 2*q := by
  intro j
  apply le_trans (card_le_card (inter_subset_left (s₁ := changed X (Y j))))
  rw [changed_card]
  have := distance_le X (Y j)
  have := y j
  omega

theorem t1 {X Z : Selection p} {Y : ℕ → Selection p} (hr : 0 < R)
    (x : X.card ≤ q) (y : ∀ j, (Y j).card ≤ q)
    (same : ∀ i, Y (i+1) ∩ changed X (Y i) = Y i ∩ changed X (Y i)) (D L : ℕ) :
    let i := pick (counts X Z Y) (R^D) (2*q)
    Guard (R^D) X (Y (i+1)) Z (changed X (Y i)) ∧
    (R * width L R i)^D ≤ (8*L*R)^D * max 1 (2*q) := by
  have b := counts_le (Z:=Z) x y
  obtain ⟨s,t,_⟩ := pick_ok (pow_pos hr D) b
  exact ⟨guarded X Z Y s (same _), t.width hr (b _) L⟩

end NR15.Flag.Tail
