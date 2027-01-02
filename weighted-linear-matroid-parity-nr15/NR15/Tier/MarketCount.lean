import NR15.Tier.Gather
/-! Inverse positions for a grouped enumeration. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Gather
open NR53
variable {F : Type} [Field F] [DecidableEq F]
variable (o : ℕ → ℕ) (f : ℕ → Bool)

def steps (n : ℕ) : Mem Ids × Mem ℕ :=
  scan (init,fun _ => 0)
    (fun i v => if f i then (add v.1 (o i) i,store v.2 i (v.1 (o i)).1) else v) n

theorem first (n : ℕ) : (steps o f n).1 = collect n o f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if f n then (add (steps o f n).1 (o n) n,_) else steps o f n).1 =
      if f n then add (collect n o f) (o n) n else collect n o f
    split <;> simp [ih]

theorem rank (n : ℕ) (i : ℕ) (l : i < n) (h : f i = true) :
    (steps o f n).2 i = (collect i o f (o i)).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (if f n then (_,store (steps o f n).2 n ((steps o f n).1 (o n)).1)
      else steps o f n).2 i = _
    by_cases e : i = n
    · subst n
      simp [h,first]
    split <;> simp [store_other _ _ e,ih (by omega)]

theorem prefix_at (n i : ℕ) (l : i < n) (h : f i = true) :
    (enumerate f i).1 < (enumerate f n).1 ∧
      (enumerate f n).2 (enumerate f i).1 = i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have s : enumerate f (n+1) = if f n then pushId n (enumerate f n) else enumerate f n := rfl
    rw [s]
    by_cases e : i = n
    · subst n; simp [h,pushId]
    obtain ⟨a,b⟩ := ih (by omega)
    split
    · exact ⟨Nat.lt_succ_of_lt a,(store_other _ _ a.ne).trans b⟩
    exact ⟨a,b⟩

theorem lookup (n k j : ℕ) (b : j < (collect n o f k).1) :
    (steps o f n).2 ((collect n o f k).2 j) = j := by
  have h := listed n o f k
  obtain ⟨l,m⟩ := h.valid j b
  obtain ⟨t,e⟩ := Bool.and_eq_true_iff.mp m
  rw [rank o f n _ l t,of_decide_eq_true e]
  apply h.inject _ _ _ b
  · simpa only [at_index] using (prefix_at (fun i => f i && decide (o i = k)) n _ l m).2
  simpa only [at_index] using (prefix_at (fun i => f i && decide (o i = k)) n _ l m).1

theorem pay_steps {X : Type} {I : Type*} {n : X → ℕ} {o : X × ℕ → ℕ} {f : X × ℕ → Bool}
    (hn : Fixed F n) (ho : Fixed F o) (hf : Fixed F f) (x : I → X)
    {T : I → ℝ} (b : Budget T) (l : ∀ i, (n (x i):ℝ) ≤ T i) :
    Paid F x (fun i => steps (fun j => o (x i,j)) (fun j => f (x i,j)) (n (x i))) T := by
  let v := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Ids × Mem ℕ)
  have k := v.fst.seq ho
  have a := v.snd.fst.get k
  have p := v.snd.fst.put k ((a.fst.inc (.num 1)).pair (a.snd.put a.fst v.fst.snd))
  exact hn.payScan ((((Fixed.num 0).pair (Fixed.num 0).empty).empty).pair (Fixed.num 0).empty)
    ((v.fst.seq hf).branch (p.pair (v.snd.snd.put v.fst.snd a.fst)) v.snd) x b l

end NR15.Tier.Gather
