import NR53.ReserveGather
import NR53.PaidWhile

/-! Scan from the saved cursor until the first live test. The progress certificate belongs to the same cursor as the answer. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reserve.Head
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {i j k n : ℕ} {d : Ids} {f : ℕ → Bool}

def cont (f : ℕ → Bool) (d : Ids) (i : ℕ) := decide (i < d.1) && !f (d.2 i)

def seek (f : ℕ → Bool) (d : Ids) (i : ℕ) : ℕ :=
  if h : cont f d i then seek f d (i+1) else i
termination_by d.1-i
decreasing_by
  have l : i < d.1 := of_decide_eq_true ((Bool.and_eq_true ..).mp h).1
  omega

theorem cont_iff : cont f d i ↔ i < d.1 ∧ f (d.2 i) = false := by simp [cont]

theorem seek_step (a : cont f d i) : seek f d i = seek f d (i+1) := by
  rw [seek, dite_eq_left a]

theorem seek_end (a : cont f d i = false) : seek f d i = i := by
  rw [seek, dite_eq_right (by simp [a])]

theorem range_seek (f : ℕ → Bool) (d : Ids) (i : ℕ) :
    i ≤ seek f d i ∧ seek f d i ≤ max d.1 i ∧
    (seek f d i < d.1 → f (d.2 (seek f d i)) = true) ∧
    (∀ j, i ≤ j → j < seek f d i → f (d.2 j) = false) := by
  cases a : cont f d i
  · rw [seek_end a]
    refine ⟨le_rfl,le_max_right ..,?_,fun j l t => (l.not_gt t).elim⟩
    intro l
    simpa [cont,l] using a
  · rw [seek_step a]
    obtain ⟨l,t⟩ := cont_iff.mp a
    obtain ⟨r,s,h,m⟩ := range_seek f d (i+1)
    refine ⟨by omega,by omega,h,fun j b e => ?_⟩
    rcases b.eq_or_lt with rfl|g
    · exact t
    exact m _ g e
termination_by d.1-i

end

/-! Every entry left of the cursor names an axis whose cell has become live. Neither changes of the allowed set nor new appends invalidate a stamp. -/
section
variable {F X : Type} [Field F] {I : Type*}
  {i j k n : ℕ} {d : Ids} {f : ℕ → Bool}
open Finset Front Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {v w : Desk F H (Fin n)} {A B : Set (Fin n)} {s t : Shelf} {p : Queue F}

def Stamped (R : Hubs D H) (v : Desk F H (Fin n)) (s : Shelf) (i : ℕ) :=
  i ≤ s.1.1 ∧ ∀ j < i, ∃ a : Fin n, a.val = s.1.2 j ∧ (v.M (R.ofAxis a)).live

theorem initial (R : Hubs D H) (v : Desk F H (Fin n)) (s : Shelf) :
    Stamped R v s 0 := ⟨Nat.zero_le _,fun _ e => (Nat.not_lt_zero _ e).elim⟩

theorem Stamped.forward (h : Stamped R v s i) (m : ∀ k, (v.M k).live → (w.M k).live) :
    Stamped R w s i := by
  refine ⟨h.1,fun j l => ?_⟩
  obtain ⟨a,e,u⟩ := h.2 _ l
  exact ⟨a,e,m _ u⟩

theorem Stamped.push (h : Stamped R v s i) (k : ℕ) : Stamped R v (enter s k) i := by
  refine ⟨h.1.trans (enter_len ..).1,fun j l => ?_⟩
  have a := l.trans_le h.1
  have m : (enter s k).1.2 j = s.1.2 j := by
    unfold enter
    split
    · rfl
    exact store_other _ _ a.ne
  rw [m]
  exact h.2 _ l

theorem Stamped.more (h : Stamped R v s i) (f : ℕ → Bool) (d : Ids) :
    Stamped R v (gather f s d) i := by
  rcases d with ⟨n,y⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    change Stamped R v (if f (y n) then enter (gather f s (n,y)) (y n) else
      gather f s (n,y)) i
    split
    · exact ih.push _
    exact ih

/-! The cursor suffices for a nonemptiness test even with stale entries. Queue contents are never assumed to coincide with the sleeping set. -/
theorem settled (a : Watching R A v s) (h : Stamped R v s i)
    (m : ∀ b : Fin n, f b.val = true ↔ ¬(v.M (R.ofAxis b)).live) :
    let j := seek f s.1 i
    Stamped R v s j ∧ (j < s.1.1 ↔ 0 < #(sleeping R A v)) := by
  obtain ⟨l,r,b₁,b₂⟩ := range_seek f s.1 i
  rw [max_eq_left h.1] at r
  have u : Stamped R v s (seek f s.1 i) := by
    refine ⟨r,fun j e => ?_⟩
    by_cases y : j < i
    · exact h.2 _ y
    obtain ⟨z,_,z₀⟩ := a.inside _ ⟨j,e.trans_le r,rfl⟩
    have p := b₂ j (le_of_not_gt y) e
    rw [← z₀] at p
    exact ⟨z,z₀,by_contra fun g => Bool.noConfusion (p.symm.trans ((m z).mpr g))⟩
  refine ⟨u,?_⟩
  rw [card_pos]
  constructor
  · intro e
    obtain ⟨z,y,z₀⟩ := a.inside _ ⟨_,e,rfl⟩
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,y,(m z).mp (z₀.symm ▸ b₁ e)⟩⟩
  · rintro ⟨x,g⟩
    obtain ⟨_,y,r⟩ := mem_filter.mp g
    obtain ⟨j,g,t₀⟩ := a.required x y r
    refine lt_of_le_of_lt (le_of_not_gt fun e => ?_) g
    obtain ⟨z,e,q⟩ := u.2 j e
    exact r ((Fin.ext (e.trans t₀) : z = x) ▸ q)

end

end NR53.Reserve.Head
