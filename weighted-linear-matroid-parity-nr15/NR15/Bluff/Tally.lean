import NR15.Bluff.Def

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bluff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run NR15.Ledge
open NR53.Phys.Bands.Level (boundary depth)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b : ℕ}
  {x : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {s : Ids} {f : Mem Bool}
  {I : Type*} {X Y : Type} {a : I → X} {T U V : I → ℝ} {p : I → Cabinet F}
  {h : I → Ids} {c k e : I → ℕ} {o : I → Mem ℕ}
set_option maxHeartbeats 700000

abbrev Punch := ℕ × Mem ℕ × Mem Bool
def add (o : Mem ℕ) (f : Mem Bool) (j : ℕ) (w : Mem ℕ) :=
  if f j then store w (o j) (w (o j)+1) else w
def mark (o : Mem ℕ) (f : Mem Bool) := scan (fun _ => 0) (add o f)
def money (p : Punch) := tab 0 p.1 (fun j => 8 * mark p.2.1 p.2.2 p.1 (p.2.1 j))
theorem mark_eq (o : Mem ℕ) (f : Mem Bool) (n k : ℕ) :
    mark o f n k = ∑ j ∈ Finset.range n, if f j = true ∧ o j = k then 1 else 0 := by
  induction n with
  | zero => simp [mark,scan]
  | succ n ih =>
    rw [mark,scan,add,Finset.sum_range_succ]
    change (if f n then store (mark o f n) (o n) (mark o f n (o n)+1) else mark o f n) k = _
    by_cases y : f n = true
    · by_cases v : o n = k
      · subst k; simp [y,store,ih]
      · simp [y,v,Ne.symm v,store,ih]
    · simp [y,ih]
theorem money_eq {o : Mem ℕ} {owner : Fin n → Fin n} {μ : Fin n → Prop}
    (p₀ : ∀ i, o i.val = (owner i).val) (p₁ : ∀ i, f i.val = true ↔ μ i) (i : Fin n) :
    money (n,o,f) i.val = 8 * (univ.filter fun j => μ j ∧ owner j = owner i).card := by
  unfold money
  rw [tab_in _ _ i.isLt,mark_eq,←Fin.sum_univ_eq_sum_range,card_filter]
  simp only [p₀,p₁,Fin.val_inj]

variable {P : I → Punch}
theorem money_paid (bt : Budget T) (le : ∀ i, ((P i).1:ℝ) ≤ T i) :
    Paid F P (fun i => money (P i)) T := by
  have y : Fixed F (fun r : (Punch × ℕ) × Mem ℕ =>
      add r.1.1.2.1 r.1.1.2.2 r.1.2 r.2) := by unfold add; circuit
  have a₀ := Fixed.payScan Fixed.var.fst ((Fixed.num 0).empty) y P bt le
  apply (Paid.input.pair a₀).seq
  apply Paid.tabulate (n:=fun i => (P i).1) (base:=fun _ => 0)
    (f:=fun i j => 8 * mark (P i).2.1 (P i).2.2 (P i).1 ((P i).2.1 j))
    bt (U:=fun _ => 1) (fun _ => le_rfl) 1 (by simpa using le)
    (Fixed.var.fst.fst.paid _ bt) ((Fixed.num 0).paid _ bt)
  have a₁ : Fixed F (fun r : (Punch × Mem ℕ) × ℕ => 8 * r.1.2 (r.1.1.2.1 r.2)) := by circuit
  exact a₁.paid _ (fun _ => le_rfl)


end NR15.Bluff
