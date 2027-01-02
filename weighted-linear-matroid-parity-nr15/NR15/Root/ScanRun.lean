import NR15.Root.ScanCache

/-! Public comparison operation with explicit controller fuel. The
amortized time uses log n, the numerical fuel is deliberately loose. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {D : Slices} {s u z : Work} {x : Job F}
  {i j k v B h n : ℕ} {r q b : Index} {d : Bank}

def fuel (x : Job F) := 1 + 8*cap x*cap x + 4*(cap x+2)*limit x
def zeroWork (d : Bank) : Work := (d,(fun _ => (0,0,0)),Stack.zero)
def begin (x : Job F) (d : Bank) := (start x (zeroWork d) 1,fuel x)

def Scan : Row (Job F × Bank) Work := fun z y t =>
  1 ≤ t ∧ Stopped step test (begin z.1 z.2) (done z.1 y 1) t

theorem paid : Bill F (Scan (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  let f := fun z : Job F × Bank => begin z.1 z.2
  have g := ((show Fixed F f by unfold f; circuit).paid a (fun i => (h i).1)).seq
    (pay.paid (b:=fun i => done (a i).1 (b i) 1) fun i => (h i).2)
  exact g.snd.fst

theorem cells_le (r : Index) (U : Finset ℕ) (B : ℕ) :
    cells U B r ≤ 2*B*U.card := by
  have h (v : ℕ) (_ : v ∈ nodes B) : count U (r v) ≤ U.card :=
    card_le_card (filter_subset ..)
  exact
    le_trans (sum_le_sum h) (show (∑ _v ∈ nodes B, U.card) ≤ 2*B*U.card by
      rw [sum_const,smul_eq_mul,nodes,Nat.card_Ico]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem tick_bounds (n : ℕ) : n ≤ 2^ticks n ∧ ticks n ≤ n+2 := by
  unfold ticks logFactor
  exact ⟨(Nat.le_add_right n 2).trans (Nat.lt_pow_succ_log_self (by decide) _).le,
    Nat.log_lt_self _ (by omega)⟩

theorem Ready.run (h : Ready x A U D) (g : Certified A U D (span x) d r)
    (size : span x ≤ cap x) :
    ∃ z b k, Scan (x,d) z (clock x (1+k)) ∧
      Certified A U D (span x) z.1 b ∧
      Emits (limit x) Stack.zero z.2.2 (score x A D 1) ∧
      k + 4*cells U (span x) b ≤ 1 + 4*cells U (span x) r + 4*ticks (cap x)*z.2.2.1 := by
  obtain ⟨e,y⟩ := tick_bounds (cap x)
  obtain ⟨z,b,k,w⟩ := h.scan (s:=zeroWork d) g h.shape.root (Nat.zero_le _)
    (h:=ticks (cap x)) (by rw [one_mul]; exact size.trans e)
  have c := w.cost
  simp only [zeroWork,Stack.zero,Nat.sub_zero] at c
  refine ⟨z,b,k,⟨Engine.time_pos _ (by omega),k,_,w.walk,?_,by simp [test,done],?_⟩,
    w.bank,w.output,c⟩
  · have u := (cells_le r U (span x)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ size) h.bound)
    have v := Nat.mul_le_mul (Nat.mul_le_mul_left 4 y) w.output.cap
    have p : 4*cells U (span x) r ≤ 8*cap x*cap x :=
      (Nat.mul_le_mul_left 4 u).trans_eq (by ring)
    change k ≤ fuel x
    unfold fuel
    omega
  rw [clock_add]
  exact (add_le_add le_rfl (Engine.time_pos _ (by decide : 0 < 1))).trans_eq (add_comm _ _)

end NR15.Root.DNS.RangeCheck
