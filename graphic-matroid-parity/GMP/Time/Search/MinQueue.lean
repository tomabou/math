import GMP.Time.Search.Repair

/-!
# Insertions, key changes, and erasures in a bounded comparison queue

Every queue is built by the same program, which takes its capacity as
a scalar input and computes the power-of-two envelope by doubling.
The update cost depends on the capacity and never on the key range.
-/

namespace GMP.Search.Tournament

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Queue := (ℕ × ℕ) × Data

def base (n : ℕ) := 2 ^ Time.width n

def Valid (n : ℕ) (f : Names) (q : Queue) :=
  q.1 = (Time.width n,base n) ∧ Ready (base n) f q.2

def fresh (n : ℕ) : Run Queue :=
  Cost.bind (Outer.bits n) fun h =>
  Cost.bind (Cost.Chunk.scale h) fun dim =>
  Cost.bind (Cost.mul 2 dim.2) fun count =>
  Cost.bind (Cost.extend (dim,count) count empty) fun r => ret (r.1.1,r.2)

def update (z : Queue × ℕ × ℕ) : Run Queue :=
  Cost.bind (Cost.add z.1.1.2 z.2.1) fun j =>
  Cost.bind (setItem (z.2.2,z.2.1)) fun u =>
  Cost.bind (Cost.edit ((z.1.1,j),z.1.2) j u) fun a =>
  Cost.bind (Cost.frame repair (a.1.1,(a.1.1.1,a.1.2),a.2)) fun q =>
  ret (q.1,q.2.2)

def pop (q : Queue) : Run (Queue × Cell) :=
  Cost.bind (peek q.2) fun winner =>
  Cost.bind (Cost.frame update (winner,q,winner.2,0)) fun z => ret (z.2,z.1)

theorem bits_checked : Checked Bit Outer.bits :=
  .output (Outer.checkedBits (F := Bit) (n := id) .arg) .snd

theorem fresh_checked : Checked Bit fresh := by
  unfold fresh empty
  certify_cost [bits_checked,Cost.Chunk.scale_checked (F := Bit)]

theorem update_checked : Checked Bit update := by
  unfold update
  certify_cost [setItem_expr,repair_checked]

theorem pop_checked : Checked Bit pop := by
  unfold pop
  certify_cost [peek_expr,update_checked]

theorem fits (n : ℕ) : n ≤ base n :=
  (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide : 1 < 2) (2*n))

theorem base_pos (n : ℕ) : 0 < base n := pow_pos (by decide) _

theorem base_le (n : ℕ) : base n ≤ 4*n+1 := by
  by_cases z : n = 0
  · subst n; decide
  have double : 1 < 2*n := by omega
  have p := Nat.clog_pos (by decide : 1 < 2) double
  have d := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) double
  unfold base Time.width
  rw [← Nat.succ_pred_eq_of_pos p,pow_succ]
  omega

theorem fresh_spec (n : ℕ) :
    Valid n (fun _ => 0) (fresh n).1 ∧ (fresh n).2 ≤ 20 + 37*n := by
  obtain ⟨h,price⟩ := Outer.bits_spec n
  have b := base_le n
  have w := Outer.width_le n
  unfold base at b
  simp only [fresh,Cost.bind,h,Cost.Chunk.scale_eq,Cost.mul,Cost.extend,Cost.alloc,ret]
  exact ⟨⟨rfl,blank_ready (base_pos n)⟩,by omega⟩

variable {n i : ℕ} {f : Names} {q : Queue}

theorem Valid.updateAt (h : Valid n f q) (hi : i < base n) (x : ℕ) :
    let z := update (q,i,x)
    Valid n (changeAt f i x) z.1 ∧ z.2 ≤ 9+20*Time.width n := by
  obtain ⟨ready,cost⟩ := repair_spec h.2 hi x
  simp only [update,Cost.bind,h.1,setItem_eq,Cost.add,Cost.edit,Cost.write,Cost.frame,ret]
  unfold base
  unfold replace at cost
  exact ⟨⟨rfl,ready⟩,by omega⟩

theorem Valid.insert (h : Valid n f q) (hi : i < n) (x : ℕ) :
    Valid n (changeAt f i x) (update (q,i,x)).1 ∧
    (update (q,i,x)).2 ≤ 9+20*Time.width n :=
  h.updateAt (hi.trans_le (fits n)) x

theorem Valid.pop_min (h : Valid n f q) (hi : i < n) (active : 0 < f i) :
    let z := pop q
    Minimum (base n) f z.1.2 ∧ Valid n (changeAt f z.1.2.2 0) z.1.1 ∧
    z.2 ≤ 12+20*Time.width n := by
  have top := h.2.minimum
  obtain ⟨lt,_⟩ := top.hit (hi.trans_le (fits n)) active
  obtain ⟨good,price⟩ := h.updateAt lt 0
  simp only [pop,Cost.bind,Cost.frame,ret]
  have peekCost : (peek q.2).2 = 1 := rfl
  exact ⟨top,good,by omega⟩

end GMP.Search.Tournament

