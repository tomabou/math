import ModelMachine

/-!
# A bound computed solely from program syntax

`Code.work` is independent of values, arithmetic laws and even the
interpretation of the scalar type. It counts both arms of a conditional
and budgets for the body of an empty loop. Consequently it dominates both
the number of primitive leaves in the program and the step count of every
execution. The latter still comes from the actual interpreter.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank

namespace Code
variable {K X Y : Type}

/-- Number of primitive commands in the unexpanded syntax tree. -/
def leaves : {X Y : Type} → Code K X Y → ℕ
  | _, _, .closed p => leaves p
  | _, _, .seq p q => leaves p + leaves q
  | _, _, .two p q r => leaves p + leaves q + leaves r
  | _, _, .three p q r s => leaves p + leaves q + leaves r + leaves s
  | _, _, .branch p q r => leaves p + leaves q + leaves r
  | _, _, .optCase p q r => leaves p + leaves q + leaves r
  | _, _, @Code.tab _ _ _ _ _ _ p => leaves p
  | _, _, @Code.mat _ _ _ _ _ _ _ _ _ p => leaves p
  | _, _, @Code.scan _ _ _ _ _ _ p => leaves p
  | _, _, @Code.fold _ _ _ _ _ p q r => leaves p + leaves q + leaves r
  | _, _, .loop _ p q => leaves p + leaves q
  | _, _, _ => 1

/-- Syntax bound on program size and work. Both branches are included.
The fold pays once for all three subprograms even on an empty index set. -/
def work : {X Y : Type} → Code K X Y → ℕ
  | _, _, .literal n => n+1
  | _, _, .index (n := n) _ => n+1
  | _, _, @Code.eqIndex _ ι _ix => Index.width ι + 1
  | _, _, .closed p => work p
  | _, _, .seq p q => work p + work q
  | _, _, .two p q r => work p + work q + work r
  | _, _, .three p q r s => work p + work q + work r + work s
  | _, _, .branch p q r => work p + work q + work r + 1
  | _, _, .optCase p q r => work p + work q + work r + 1
  | _, _, @Code.tab _ _ _ ι _ft _ix p => (Fintype.card ι+1)*(work p + Index.width ι + 2)
  | _, _, @Code.mat _ _ _ ι κ _ft _gt _ix _iy p =>
    (Fintype.card (ι × κ)+1)*(work p + Index.width (ι × κ) + 2)
  | _, _, @Code.scan _ _ _ ι _ft _ix p => (Fintype.card ι+1)*(work p + Index.width ι + 2)
  | _, _, @Code.fold _ _ _ ι _ix p q r => work p + work q + work r +
    (Index.enum ι).length * (work q + work r + Index.width ι + 2)
  | _, _, .loop n p q => work p + (n+1)*(work q + 2)
  | _, _, _ => 1

theorem leaves_le_work (p : Code K X Y) : p.leaves ≤ p.work := by
  induction p <;> simp only [leaves,work,Nat.succ_mul] <;> omega

end Code

namespace Outcome
variable {Y ι : Type} {a b c w : ℕ}

private theorem table_work [Index ι] [Fintype ι] {f : ι → Outcome Y}
    (h : ∀ i, (f i).steps ≤ b) :
    (table f).steps ≤ (Fintype.card ι+1)*(b+Index.width ι+2) := by
  have z : ∑ i, ((f i).steps + Index.width ι + 2) ≤ ∑ _ : ι, (b + Index.width ι + 2) :=
    Finset.sum_le_sum (fun i _ => Nat.add_le_add_right (Nat.add_le_add_right (h i) _) _)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at z
  rw [table,Nat.succ_mul]
  exact (Nat.add_le_add_left z 1).trans (by omega)

private theorem seek_work {f : ι → Outcome (Option Y)} (h : ∀ i, (f i).steps ≤ b)
    (w : ℕ) (l : List ι) : (seek f w l).steps ≤ (l.length+1)*(b+w+2) := by
  induction l with
  | nil => simp [seek,tick]
  | cons i l ih =>
    change (f i).steps + (seek f w l).steps + w + 2 ≤ _
    rw [List.length_cons,Nat.succ_mul (l.length+1)]
    have := h i
    omega

private theorem fold_work {init : Outcome Y} {f : ι → Outcome Y} {g : Y × Y → Outcome Y}
    (ha : init.steps ≤ a) (hb : ∀ i, (f i).steps ≤ b) (hc : ∀ u, (g u).steps ≤ c)
    (w : ℕ) (l : List ι) :
    (fold init f g w l).steps ≤ a+b+c+l.length*(b+c+w+2) := by
  induction l with
  | nil => simpa only [fold,List.length_nil,Nat.zero_mul,Nat.add_zero] using
      (ha.trans (show a ≤ a+b+c by omega))
  | cons i l ih =>
    rw [fold,List.length_cons,Nat.succ_mul]
    simp only [pay,follow]
    have := hb i
    have := hc ((f i).value,(fold init f g w l).value)
    omega

private theorem loop_work {init : Outcome Y} {f : Y → Outcome Y}
    (ha : init.steps ≤ a) (hb : ∀ y, (f y).steps ≤ b) (n : ℕ) :
    (loop init f n).steps ≤ a+(n+1)*(b+2) := by
  induction n with
  | zero =>
    change init.steps + 1 ≤ _
    rw [Nat.one_mul]
    omega
  | succ n ih =>
    change (loop init f n).steps + (f (loop init f n).value).steps + 2 ≤ _
    rw [Nat.succ_mul (n+1)]
    have := hb (loop init f n).value
    omega

end Outcome

namespace Code
variable {K X Y : Type} [Field K] [Height K]

/-- Each actual execution is covered by the static syntax bound. -/
theorem steps_le_work (p : Code K X Y) (x : X) : (p.run x).steps ≤ p.work := by
  induction p with
  | eqIndex =>
    exact Nat.succ_le_succ (Layout.compare_ok Index.layout x.1 x.2).2.1
  | closed p hp => exact hp ()
  | seq p q hp hq => exact Nat.add_le_add (hp x) (hq _)
  | two p q r hp hq hr => exact Nat.add_le_add (Nat.add_le_add (hp x) (hq x)) (hr _)
  | three p q r s hp hq hr hs =>
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hp x) (hq x)) (hr x)) (hs _)
  | branch p q r hp hq hr =>
    rw [run,work]
    apply Nat.succ_le_succ
    rw [Nat.add_assoc]
    apply Nat.add_le_add (hp x)
    split
    · exact (hq x).trans (Nat.le_add_right _ _)
    · exact (hr x).trans (Nat.le_add_left _ _)
  | optCase p q r hp hq hr =>
    rw [run,work]
    apply Nat.succ_le_succ
    rw [Nat.add_assoc]
    apply Nat.add_le_add (hp x)
    cases (p.run x).value with
    | none => exact (hq x).trans (Nat.le_add_right _ _)
    | some y => exact (hr (x,y)).trans (Nat.le_add_left _ _)
  | tab p hp => exact Outcome.table_work (f := fun i => p.run (x,i)) (fun _ => hp _)
  | mat p hp => exact Outcome.table_work (f := fun i => p.run (x,i)) (fun _ => hp _)
  | scan p hp =>
    rw [run,work,← Index.length_enum]
    exact Outcome.seek_work (f := fun i => p.run (x,i)) (fun _ => hp _) _ _
  | fold p q r hp hq hr =>
    exact Outcome.fold_work (f := fun i => q.run (x,i)) (g := r.run) (hp ()) (fun _ => hq _) hr _ _
  | loop n p q hp hq =>
    exact Outcome.loop_work (f := fun y => q.run (x,y)) (hp x) (fun _ => hq _) n
  | _ => exact le_rfl

end Code
end BoundedRank
