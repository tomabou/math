import NR15.Flag.WharfLoc
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

variable {I L : Type} [DecidableEq I] [DecidableEq L] 
    {n k t i j : ℕ} {d : I → Ledger F n L} {v : I → ℕ} {b : I}
    {u : Form F} {l m : I}

theorem short (x : Deck.Input) : x.1.1 ≤ Deck.length x := by
  have q : x.1.1 = ∑ _j ∈ range x.1.1, 1 := by simp
  refine q.le.trans (sum_le_sum ?_)
  intro j _
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem paid_indexMap {a : ι → Deck.Input} (t : Budget T)
    (z : ∀ i, (Deck.length (a i):ℝ) ≤ T i) :
    Paid F a (indexMap ∘ a) T :=
  (Deck.paid_index t z).seq
    (Stack.pay_spread (show Fixed F (fun z : Deck.Directory × ℕ => z.2) by circuit)
      Fixed.var.fst (Fixed.num 0).empty t
        fun i => (Nat.cast_le.mpr (Deck.index_len _)).trans (z i))

theorem paid_locator {a : ι → Deck.Input × ℕ} (t : Budget T)
    (z : ∀ i, (Deck.length (a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => locator (a i).1 (a i).2) T := by
  let Y := (Deck.Input × ℕ) × Mem ℕ
  have d : Fixed F (fun p : Y × ℕ => (Deck.row p.1.1.1 (p.1.1.1.1.2 p.2)).1.1) := by circuit
  have q : Fixed F (fun p : Y × ℕ => Zone.physical p.1.1.2 (p.1.1.1.1.2 p.2)) := by circuit
  have p := ((Fixed.var (F:=F)).paid a t).pair
    (((Fixed.var (F:=F)).fst.paid a t).seq (paid_indexMap t z))
  exact p.seq (pay_scatter Fixed.var.fst.fst.fst.fst d q Fixed.var.snd t
    fun i => (Nat.cast_le.mpr (short _)).trans (z i))

end NR15.Flag.Aux.Wharf
