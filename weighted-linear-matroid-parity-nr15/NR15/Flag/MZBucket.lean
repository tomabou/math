import NR53.Argmax
import NR15.Run.Compile

/-! Event tables for a sparse change of coordinates.  Each axis has one
membership onset and at most one off-pivot update within a pin run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate

open NR53 NR15.Run Finset
variable {F X Y : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {k l i n m : ℕ}
abbrev Bag := ℕ × Mem ℕ

namespace Bag
def empty : Bag := (0, fun _ => 0)
def push (b : Bag) (i : ℕ) : Bag := (b.1+1,store b.2 b.1 i)
def mem (b : Bag) (i : ℕ) := ∃ j < b.1, b.2 j = i
def put (r : Mem Bag) (k i : ℕ) := store r k ((r k).push i)
def gather (key val : ℕ → ℕ) :=
  scan (fun _ => empty) (fun j x => put x (key j) (val j))
def apply (b : Bag) (old : Mem X) (v : ℕ → X) : Mem X :=
  scan old (fun j x => store x (b.2 j) (v (b.2 j))) b.1

variable {b : Bag}
theorem mem_push (b : Bag) (i j : ℕ) :
    (b.push i).mem j ↔ b.mem j ∨ i = j := by
  constructor
  · rintro ⟨k,u,e⟩
    change k < b.1+1 at u
    change store b.2 b.1 i k = j at e
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with h|rfl
    · exact .inl ⟨k,h,(store_other b.2 i h.ne).symm.trans e⟩
    · exact .inr ((store_same ..).symm.trans e)
  rintro (⟨k,u,f⟩|rfl)
  · exact ⟨k,u.trans (Nat.lt_succ_self _),(store_other b.2 i u.ne).trans f⟩
  · exact ⟨b.1,Nat.lt_succ_self _,store_same ..⟩

theorem read (key val : ℕ → ℕ) (n k i : ℕ) :
    (gather key val n k).mem i ↔ ∃ j < n, key j = k ∧ val j = i := by
  induction n with
  | zero => simp [gather,scan,empty,mem]
  | succ n ih =>
    change (put (gather key val n) (key n) (val n) k).mem i ↔ _
    by_cases z : key n = k
    · rw [put,z,store_same,mem_push,ih]
      rw [Nat.exists_lt_succ_right];simp only [z,true_and]
    rw [put,store_other _ _ (Ne.symm z),ih]
    rw [Nat.exists_lt_succ_right];simp only [z,false_and,or_false]

theorem amount (key val : ℕ → ℕ) (n m : ℕ) :
    ∑ k ∈ range m, (gather key val n k).1 ≤ n := by
  induction n with
  | zero => simp [gather,scan,empty]
  | succ n ih =>
    have h (k : ℕ) : (gather key val (n+1) k).1 =
        (gather key val n k).1 + if k = key n then 1 else 0 := by
      change (put (gather key val n) (key n) (val n) k).1 = _
      by_cases a : k = key n
      · rw [put,a,store_same,ite_eq_left rfl]; rfl
      rw [put,store_other _ _ a,ite_eq_right a,add_zero]
    simp_rw [h]
    rw [sum_add_distrib]
    apply Nat.add_le_add ih
    simp
    split <;> omega

theorem formed (b : Bag) (i : ℕ) (old : Mem X) (v : ℕ → X) :
    (b.mem i → b.apply old v i = v i) ∧ (¬ b.mem i → b.apply old v i = old i) := by
  obtain ⟨n,j⟩ := b
  induction n with
  | zero => simp [mem,apply,scan]
  | succ n ih =>
    change (((∃ k < n+1, j k = i) → store (apply (n,j) old v) (j n) (v (j n)) i = v i) ∧
      (¬ (∃ k < n+1, j k = i) → store (apply (n,j) old v) (j n) (v (j n)) i = old i))
    by_cases a : i = j n
    · subst i
      have : ∃ k < n + 1, j k = j n := ⟨n,by omega,rfl⟩
      exact ⟨fun _ => store_same ..,fun u => (u this).elim⟩
    rw [store_other _ _ a]
    simpa only [Nat.exists_lt_succ_right,or_iff_left (Ne.symm a),mem] using ih

theorem pay_gather {key val : X × ℕ → ℕ} {len : X → ℕ} (a : ι → X)
    (h : Budget T) (t : ∀ i, (len (a i):ℝ) ≤ T i)
    (k : Fixed F key) (v : Fixed F val) (l : Fixed F len) :
    Paid F a (fun i => gather (fun j => key (a i,j)) (fun j => val (a i,j)) (len (a i))) T := by
  have y := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Bag)
  have f := (y.snd.pair ((y.fst.seq k).pair (y.fst.seq v))).seq
    (show Fixed F (fun x : Mem Bag × ℕ × ℕ => put x.1 x.2.1 x.2.2) by circuit)
  exact Fixed.payScan l (show Fixed F (fun _ : X => fun _ : ℕ => empty) by circuit) f a h t

theorem pay_apply {b : Y → Bag} {old : Y → Mem X} {v : Y × ℕ → X} (a : ι → Y)
    (h : Budget T) (t : ∀ i, ((b (a i)).1:ℝ) ≤ T i)
    (g : Fixed F b) (o : Fixed F old) (p : Fixed F v) :
    Paid F a (fun i => (b (a i)).apply (old (a i)) (fun j => v (a i,j))) T := by
  have y := Fixed.var (F:=F) (X:=(Y × ℕ) × Mem X)
  have f := (y.fst.fst.seq g).snd.get y.fst.snd
  exact Fixed.payScan g.fst o (y.snd.put f ((y.fst.fst.pair f).seq p)) a h t

end Bag
end NR15.Flag.Macro.Migrate
