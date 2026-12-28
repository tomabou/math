import GMP.Tour.History.Append
import GMP.Outer.Scales

/-!
# Uniform bit depth and polynomial work bounds

On a reduced graph, five times the rounded logarithm of twice the
vertex count suffices for all token names and all completed directories
through n exchanges. The logarithm is found by a charged doubling loop.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

def depth (n : ℕ) := 5*Time.width n

def prepare (d : GMP.Input) (a : Array Tree.Row) :=
  Cost.bind (Outer.bits d.1) fun w =>
  Cost.bind (Cost.mul 5 w) (init d a)

theorem checkedPrepare {E F : Type} [Field F] [DecidableEq F]
    {d : E → GMP.Input} {a : E → Array Tree.Row} (hd : View F d) (ha : View F a) :
    Checked F (fun z => keep z (prepare (d z) (a z))) := by
  have work := checkedInit (E := (E × ℕ) × ℕ) (.comp (.fst (.fst .arg)) hd)
    (.comp (.fst (.fst .arg)) ha) (.snd .arg)
  have out : Move F (fun z : (E × ℕ) × ℕ => z.1.1) := by certify_cost
  have last : Checked F (fun z : E × ℕ => keep z.1
      (Cost.bind (Cost.mul 5 z.2) (init (d z.1) (a z.1)))) := by
    apply letKeep
    · certify_cost
    exact checkedKeepMove work out
  exact .pipe (Outer.checkedBits (.fst hd)) last

variable {n m Q q t : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {rows : Array Tree.Row}

theorem capacity (n : ℕ) : 32*n^5 ≤ 2^depth n := by
  have w : 2*n ≤ 2^Time.width n := Nat.le_pow_clog (by decide : 1 < 2) _
  calc
    _ = (2*n)^5 := by ring
    _ ≤ (2^Time.width n)^5 := Nat.pow_le_pow_left w 5
    _ = _ := by rw [← pow_mul,depth,Nat.mul_comm]

theorem sizes (hn : 0 < n) (hm : m ≤ n^4) :
    room n m ≤ 2^depth n ∧ n*(4*m+2*n+1) ≤ 2^depth n := by
  have p : n ≤ n^4 := Nat.le_self_pow (by decide) _
  have pp : n^4 ≤ n^5 := Nat.pow_le_pow_right hn (by decide)
  have max := capacity n
  constructor
  · rw [room_eq]
    omega
  calc
    _ ≤ n*(7*n^4) := Nat.mul_le_mul_left _ (by omega)
    _ = 7*n^5 := by ring
    _ ≤ _ := by omega

theorem fits (hn : 0 < n) (hm : m ≤ n^4) (ht : t ≤ n) (hq : Q ≤ 4*m+2*n+1) :
    t*Q ≤ 2^depth n := (Nat.mul_le_mul ht hq).trans (sizes hn hm).2

theorem travel_le (hn : 0 < n) :
    travelCost (depth n)+3 ≤ 734*Time.width n^2 := by
  have w := Time.width_pos hn
  have square : Time.width n ≤ Time.width n^2 := Nat.le_self_pow (by decide) _
  unfold travelCost depth
  ring_nf
  omega

theorem append_le (hn : 0 < n) (few : 2*q+1 ≤ Q) :
    appendCost (depth n) Q q ≤ 10300*Time.width n^2*Q := by
  have pos := Time.width_pos hn
  have nz : 0 < Q := by omega
  have small : q ≤ Q := by omega
  have w : Time.width n ≤ Time.width n^2 := Nat.le_self_pow (by decide) _
  have a := Nat.le_mul_of_pos_right (Time.width n^2) nz
  have b := Nat.le_mul_of_pos_left Q (show 0 < Time.width n^2 by omega)
  have c := Nat.mul_le_mul_left (Time.width n^2) small
  have d := Nat.mul_le_mul_right Q w
  have e := Nat.mul_le_mul_right q w
  unfold appendCost updateWork travelCost budget account rate depth
  ring_nf
  rw [Nat.mul_comm q (Time.width n),Nat.mul_comm q (Time.width n^2)]
  omega

theorem prepare_spec (chart : Tree.Chart G s rows) (hn : 0 < n) (hm : m ≤ n^4) (Q : ℕ) :
    let z := prepare (GMP.encode G) rows
    (∃ rot r, Snapshot G Q (depth n) 0 rot (chartOn rows) r z.1) ∧
      z.2 ≤ 118+183*n+232*m := by
  obtain ⟨spec,c₁⟩ := init_spec chart (sizes hn hm).1 Q
  obtain ⟨eq,c₂⟩ := Outer.bits_spec n
  change (∃ rot r, Snapshot G Q (depth n) 0 rot (chartOn rows) r
    (init (GMP.encode G) rows (5*(Outer.bits n).1)).1) ∧
    (Outer.bits n).2+(1+(init (GMP.encode G) rows (5*(Outer.bits n).1)).2+1)+1 ≤ _
  rw [eq,← depth]
  exact ⟨spec,by have := Outer.width_le n; omega⟩

end GMP.Tour.History
