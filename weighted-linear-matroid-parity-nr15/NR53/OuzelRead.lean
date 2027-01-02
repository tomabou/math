import NR53.SkuaKeys
import NR53.ReserveGatherCost
import NR53.TapeCharge

/-! For each opening root read the indicated bucket and retain those entries accepted by the current gate. Repeated candidate indices are merged on insertion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut Branched.Refill.Fast Branched.Refill.Fast.Frozen
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k r n m z u ℓ t : ℕ} {b : Bank F} {s : Seed F} {P : Mem (Pile F)}
open Reserve
variable {B B₀ : Mem (Mem Ids)} {old : Cabinet F}
variable {d : Ids} {f : ℕ → Bool} {pops : Mem ℕ} {a : Reserve.Shelf}

def sweepKeys (B : Basket) (pops : Mem ℕ) (f : ℕ → Bool) (a : Reserve.Shelf) (i : ℕ) :=
  Reserve.gather f a (B i (pops i))

def drain (B : Basket) (pops : Mem ℕ) (f : ℕ → Bool) :=
  NR53.Tape.fold (sweepKeys B pops f) Reserve.blank

def reads (B : Basket) (pops : Mem ℕ) (i : ℕ) := (B i (pops i)).1

theorem drain_complete (B : Basket) (pops : Mem ℕ) (f : ℕ → Bool) (d : Ids) :
    Reserve.Exact (drain B pops f d) ∧
    (drain B pops f d).1.1 ≤ NR53.Tape.expense d (reads B pops) ∧
    ∀ i, Reserve.hit (drain B pops f d) i ↔
      (∃ j, occurs d j ∧ occurs (B j (pops j)) i) ∧ f i = true := by
  rcases d with ⟨m,g⟩
  induction m with
  | zero =>
    refine ⟨blank_exact,?_⟩
    simp [drain,NR53.Tape.fold,scan,Reserve.hit,Reserve.blank,occurs,NR53.Tape.expense]
  | succ m ih =>
    obtain ⟨h,u,q⟩ := ih
    let a := drain B pops f (m,g)
    let b := B (g m) (pops (g m))
    obtain ⟨p,l,e⟩ := gather_spec f h b
    refine ⟨p,l.trans ?_,fun i => ?_⟩
    · simpa only [NR53.Tape.expense,reads,b,sum_range_succ] using
        Nat.add_le_add_right u b.1
    change Reserve.hit (Reserve.gather f a b) i ↔ _
    unfold a
    rw [e,q]
    simp only [occurs,Nat.exists_lt_succ_right]
    unfold b
    grind

def gate (n : ℕ) (pins : Mem ℕ) (mask : Mem Bool) (i : ℕ) :=
  if i < n then mask (pins i) else false

abbrev Reader := (Basket × Mem ℕ) × (ℕ × Mem ℕ × Mem Bool) × Ids

def release (a : Reader) := drain a.1.1 a.1.2 (gate a.2.1.1 a.2.1.2.1 a.2.1.2.2) a.2.2

def loadAt (a : Reader) (i : ℕ) := reads a.1.1 a.1.2 i + 1
def readTime (a : Reader) := NR53.Tape.expense a.2.2 (loadAt a) + 1

theorem readTime_eq (a : Reader) :
    readTime a = NR53.Tape.expense a.2.2 (reads a.1.1 a.1.2) + a.2.2.1 + 1 := by
  simp [readTime,NR53.Tape.expense,loadAt,sum_add_distrib]

/-! All outer and inner visits, including duplicate tests and row selection, are charged to the sum of the accessed bucket lengths plus the length of the list of roots. -/
theorem fixed_gate {n : X → ℕ} {p : X → Mem ℕ} {m : X → Mem Bool} {u : X → ℕ}
    (l : Fixed F n) (b : Fixed F p) (c : Fixed F m) (i : Fixed F u) :
    Fixed F (fun x => gate (n x) (p x) (m x) (u x)) :=
  (i.lt l).by_test (c.get (b.get i)) (.bit false)

theorem paid_release (x : I → Reader) :
    Paid F x (fun j => release (x j)) (fun j => (readTime (x j) : ℝ)) := by
  have h : Budget (fun j => (readTime (x j):ℝ)) := Budget.of_nat (fun _ => Nat.succ_pos _)
  refine NR53.Tape.amortized_fold (U:=fun j => loadAt (x j))
    (f:=fun j => sweepKeys (x j).1.1 (x j).1.2
      (gate (x j).2.1.1 (x j).2.1.2.1 (x j).2.1.2.2))
    h (fun _ _ => Nat.succ_pos _) Paid.input.snd.snd
    (fixed_blank.paid x h) (fun j => Nat.cast_le.mpr (Nat.le_succ _)) ?_
  let J := I × Reserve.Shelf × ℕ
  let y := fun j : J => (x j.1,j.2.1,j.2.2)
  have g : Budget (fun j : J => (loadAt (x j.1) j.2.2:ℝ)) :=
    Budget.of_nat (fun _ => Nat.succ_pos _)
  have a := Fixed.var (F:=F) (X:=Reader × Reserve.Shelf × ℕ)
  have r := (a.fst.fst.fst.get a.snd.snd).get (a.fst.fst.snd.get a.snd.snd)
  refine paid_gather (x:=y) (V:=fun _ => 1)
    (f:=fun j => gate (x j.1).2.1.1 (x j.1).2.1.2.1 (x j.1).2.1.2.2)
    Paid.input.snd.fst (r.paid y g) g (fun _ => le_rfl) ?_ ?_
  · intro j
    rw [mul_one]
    exact Nat.cast_le.mpr (Nat.le_succ _)
  have t := Fixed.var (F:=F) (X:=(Reader × Reserve.Shelf × ℕ) × ℕ)
  have w := t.fst.fst.snd.fst
  exact (fixed_gate w.fst w.snd.fst w.snd.snd t.snd).paid _ (fun _ => le_rfl)

end NR53.Front.Archive.Wide
