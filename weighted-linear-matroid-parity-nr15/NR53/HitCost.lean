import NR53.HitFacts
import NR53.HitOut

/-! Exit interface for the ordinary search. A negative answer needs
no path reads. A successful answer is decoded from two short lists. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.Dictionary UMP.HI.Reverse
variable {F : Type} [Field F] [DecidableEq F] {x : State F}

abbrev Notice := ℕ × Strand × Strand
def blank : Strand := (0,Tape.nil)
def failed : Notice := (0,blank,blank)

def notify (x : State F) (k : ℕ) : Notice :=
  match (pass x k).1 with
  | .done _ => failed
  | .hit t j y z =>
    (2*j+1,stored (x.1.decode x.2.1) (singles x) (t.path y),
      stored (x.1.decode x.2.1) (singles x) (t.path z))

def unpack (x : State F) (u : Notice) : ℕ × Answer :=
  if u.1 = 0 then (x.1.rows+1,x.2) else
    (u.1,patch x.1.pairs x.1.rows x.2 u.2.1 u.2.2)

theorem size_notice (h : Valid x) (k : ℕ) :
    (notify x k).2.1.2.1 + (notify x k).2.2.2.1 ≤ 2*x.1.rows := by
  unfold notify
  cases q : (pass x k).1 with
  | done t => exact Nat.zero_le _
  | hit t j y z =>
    obtain ⟨_,_,_,l,e⟩ := hit_facts (completed.mp h)
      ((UMP.Stored.unpack_pack (initial x)).trans (initial_eq h))
      (Nat.le_add_right (2*x.1.pairs) x.1.rows) q
    exact e.trans_le (Nat.mul_le_mul_left _ l)

theorem unpack_eq (h : Valid x) : unpack x (notify x (x.1.rows/2)) = answer x := by
  unfold notify answer
  cases q : (pass x (x.1.rows/2)).1 with
  | done t => rfl
  | hit t j y z =>
    obtain ⟨ay,az,d,_⟩ := hit_facts (completed.mp h)
      ((UMP.Stored.unpack_pack (initial x)).trans (initial_eq h))
      (Nat.le_add_right (2*x.1.pairs) x.1.rows) q
    simp only [unpack,Nat.succ_ne_zero,↓reduceIte,d]
    rw [patch_eq (J := x.1.decode x.2.1) (S := singles x) x.2
      (by simp [NR53.Input.decode]) (by simp [singles]) ay az]

/-! Full charge for the output arrays, including both flag tables.
Only positions of the two stored real paths are traversed. -/
section
variable {I : Type*} {T : I → ℝ}

theorem paid_patch (a : I → State F) (b : I → Notice) (h : Budget T)
    (r : ∀ i, ((a i).1.rows : ℝ) ≤ T i)
    (p : ∀ i, ((a i).1.pairs : ℝ) ≤ T i)
    (m : ∀ i, (((b i).2.1.2.1 + (b i).2.2.2.1 : ℕ) : ℝ) ≤ T i) :
    Paid F (fun i => (a i,b i)) (fun i =>
      patch (a i).1.pairs (a i).1.rows (a i).2 (b i).2.1 (b i).2.2) T := by
  have z := Paid.input (F := F) (T := T) (a := fun i => (a i,b i))
  have u := z.snd.snd.fst.seq (paid_flags _ h (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (m i)))
  have v := z.snd.snd.snd.seq (paid_flags _ h (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (m i)))
  have g := Fixed.var (F := F) (X := ((State F × Notice) × Mem Bool × Mem Bool) × ℕ)
  have old := g.fst.fst.fst.snd
  have id := g.snd
  have l := g.fst.fst.snd.snd
  have y := g.fst.snd
  have t := (old.fst.get id).xor ((y.fst.get id).either (y.snd.get id))
  have j := ((Fixed.num 2).times g.fst.fst.fst.fst.fst.snd).inc id
  have e := (old.snd.get id).both ((l.fst.fst.eq j).either (l.snd.fst.eq j)).neg
  have d := (Fixed.var (F := F) (X := (State F × Notice) × Mem Bool × Mem Bool)).fst.fst.fst.fst
  exact (z.pair (u.pair v)).seq
    ((d.snd.payTab (.bit false) t _ h p).pair (d.fst.payTab (.bit false) e _ h r))

theorem paid_answer (a : I → State F) (valid : ∀ i, Valid (a i)) (h : Budget T)
    (r : ∀ i, ((a i).1.rows : ℝ) ≤ T i)
    (p : ∀ i, ((a i).1.pairs : ℝ) ≤ T i) :
    Paid F (fun i => (a i,notify (a i) ((a i).1.rows/2))) (fun i => answer (a i)) T := by
  let b := fun i => notify (a i) ((a i).1.rows/2)
  have s : Budget (fun i => (2:ℝ)*T i) := fun i => by linarith [h i]
  have l (i) : T i ≤ 2*T i := by linarith [h i]
  have m := paid_patch a b s (fun i => (r i).trans (l i)) (fun i => (p i).trans (l i))
    (fun i => (Nat.cast_le.mpr (size_notice (valid i) _)).trans (by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (r i) (by norm_num)))
  have z := Paid.input (F := F) (T := T) (a := fun i => (a i,b i))
  have v := Fixed.var (F := F) (X := (State F × Notice) × Answer)
  have u := v.fst.fst
  have g := v.fst.snd.fst
  exact ((z.pair (m.grow 2 (by simp))).thenFixed
    (Fixed.by_test (g.eq (.num 0)) ((u.fst.fst.fst.inc (.num 1)).pair u.snd)
      (g.pair v.snd)) h).congr (fun i => unpack_eq (valid i))

end

end NR53.Ordinary.HI
