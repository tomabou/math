import NR53.PaidLoop

/-! A uniform scan for the largest admissible scalar key. Equal keys
select the last admissible index. The output is zero on an empty search. -/
set_option autoImplicit false
namespace NR53
variable {n : ℕ} {g : ℕ → Bool} {w : ℕ → ℤ}

def prefer (g : ℕ → Bool) (w : ℕ → ℤ) (i j : ℕ) : ℕ :=
  if g i then (if g j then (if w j ≤ w i then i else j) else i) else j

def largest (g : ℕ → Bool) (w : ℕ → ℤ) := scan 0 (prefer g w)

theorem largest_bound (g : ℕ → Bool) (w : ℕ → ℤ) (n : ℕ) :
    largest g w n < n ∨ largest g w n = 0 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    change prefer g w n (largest g w n) < _ ∨ _
    unfold prefer
    split_ifs <;> omega

theorem largest_spec (g : ℕ → Bool) (w : ℕ → ℤ) (n : ℕ) :
    ∀ i < n, g i → g (largest g w n) ∧ w i ≤ w (largest g w n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi h
    change g (prefer g w n (largest g w n)) ∧ w i ≤ w (prefer g w n (largest g w n))
    unfold prefer
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i
      rw [ite_eq_left h]
      split_ifs <;> exact ⟨by assumption,by omega⟩
    · obtain ⟨a,b⟩ := ih _ e h
      rw [ite_eq_left a]
      split_ifs <;> exact ⟨by assumption,by omega⟩

variable {X F S : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem Fixed.payScan {n : X → ℕ} {z : X → S} {b : (X × ℕ) × S → S}
    (hn : Fixed F n) (hz : Fixed F z) (hb : Fixed F b)
    (a : I → X) (ht : Budget T) (le : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => scan (z (a i)) (fun k s => b ((a i,k),s)) (n (a i))) T := by
  let st := fun i => scan (z (a i)) (fun k s => b ((a i,k),s))
  apply Paid.loop (s := st) ht (U := fun _ => 1) (fun _ => le_rfl)
    1 (by simpa using le) (hn.paid a ht) (hz.paid a ht)
  exact hb.paid _ (fun _ => le_rfl)

theorem Fixed.argmax {n : X → ℕ} {g : X × ℕ → Bool} {w : X × ℕ → ℤ}
    (hn : Fixed F n) (hg : Fixed F g) (hw : Fixed F w)
    (a : I → X) (ht : Budget T) (le : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => largest (fun k => g (a i,k)) (fun k => w (a i,k)) (n (a i))) T := by
  have x := Fixed.var (F := F) (X := (X × ℕ) × ℕ)
  have y := x.fst.fst.pair x.snd
  have val := (x.fst.seq hg).branch ((y.seq hg).branch
    (Fixed.by_test ((y.seq hw).le (x.fst.seq hw)) x.fst.snd x.snd) x.fst.snd) x.snd
  exact hn.payScan (.num 0) val a ht le

end NR53
