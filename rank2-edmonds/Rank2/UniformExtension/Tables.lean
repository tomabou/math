import Rank2.UniformExtension.TowerStep

/-! Materialize a prime-field multiplication matrix for a binary label.
Recursive calls consume the label from low to high by division by two.
They return the multiplication matrix of the next tower coefficient too,
so no uncharged table of constants is required. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

variable {p n k : ℕ}

def degree : ℕ → ℕ
  | 0 => 1
  | k+1 => degree k*2

theorem degree_eq (k : ℕ) : degree k = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [degree,ih,pow_succ]

theorem degree_ge (k : ℕ) : k+1 ≤ degree k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [degree]; omega

theorem degree_pos (k : ℕ) : 0 < degree k := Nat.lt_of_lt_of_le (Nat.succ_pos _) (degree_ge _)

abbrev Small (p n : ℕ) := Sq n (ZMod p)

/-- Interleaved low and high coordinates: (i,0),(i,1). -/
def entry (A B E : Small p n) (i j : Fin n × Fin 2) : ZMod p :=
  if i.2 = 0 then
    if j.2 = 0 then A i.1 j.1 else B i.1 j.1
  else
    if j.2 = 0 then E i.1 j.1
    else if p = 2 then A i.1 j.1 + B i.1 j.1 else A i.1 j.1

/-- E = B D. The charge per cell covers the two quotients and
remainders, two parity branches, test on p, two reads and modular sum. -/
def doubled (A B D : Small p n) : Meter (Small p (n*2)) :=
  let E := product B D
  let r := grid (n:=n*2) (fun i j =>
    ⟨entry A B E.val (finProdFinEquiv.symm i) (finProdFinEquiv.symm j),48⟩)
  ⟨r.val,E.work+r.work+16⟩

theorem doubled_val (A B D : Small p n) (i j : Fin n × Fin 2) :
    (doubled A B D).val (finProdFinEquiv i) (finProdFinEquiv j) =
      entry A B (B * D) i j := by
  simp only [doubled,grid_val,product_val,Equiv.symm_apply_apply]

def scalar (n : ℕ) (x : ZMod p) : Meter (Small p n) :=
  grid (fun i j => ⟨if i = j then x else 0,8⟩)

def advance (s : Salt p) (k : ℕ) (D : Small p n) : Meter (Small p (n*2)) :=
  let a := scalar n (bias s k)
  let b := if p = 2 then (⟨D,0⟩ : Meter (Small p n)) else scalar n 1
  let r := doubled a.val b.val D
  ⟨r.val,a.work+b.work+r.work+20⟩

structure Cut (p n : ℕ) where
  rest : ℕ
  label : Small p n
  next : Small p n

/-- The overhead in the recursive case includes computing degree k
by k doublings. It is needed just once per invocation. -/
def symbol (s : Salt p) : (k : ℕ) → ℕ → Meter (Cut p (degree k))
  | 0, x =>
    let m := scalar 1 ((x%2 : ℕ) : ZMod p)
    let t := scalar 1 s.D
    ⟨⟨x/2,m.val,t.val⟩,m.work+t.work+24⟩
  | k+1, x =>
    let a := symbol s k x
    let b := symbol s k a.val.rest
    let m := doubled a.val.label b.val.label a.val.next
    let t := advance s k a.val.next
    ⟨⟨b.val.rest,m.val,t.val⟩,a.work+b.work+m.work+t.work+64*(k+1)⟩

theorem rest_eq (s : Salt p) (k x : ℕ) :
    (symbol s k x).val.rest = x / (2^degree k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [symbol,ih,Nat.div_div_eq_div_mul,degree,mul_two,pow_add]

def doubledTime (n : ℕ) := productTime n+gridTime (n*2) 48+16

theorem doubled_bound (A B D : Small p n) :
    (doubled A B D).work ≤ doubledTime n :=
  by
    unfold doubled doubledTime
    dsimp only
    apply Nat.add_le_add_right
    apply Nat.add_le_add (product_bound B D)
    apply grid_bound
    exact fun _ _ => le_rfl

theorem scalar_bound (n : ℕ) (x : ZMod p) : (scalar n x).work ≤ gridTime n 8 :=
  grid_bound (fun _ _ => le_rfl)

theorem advance_bound (s : Salt p) (k : ℕ) (D : Small p n) :
    (advance s k D).work ≤ gridTime n 8 + gridTime n 8 + doubledTime n + 20 := by
  unfold advance
  dsimp only
  apply Nat.add_le_add_right
  refine Nat.add_le_add (Nat.add_le_add (scalar_bound ..) ?_) (doubled_bound ..)
  split
  · exact Nat.zero_le _
  · exact scalar_bound ..

def symbolTime (n : ℕ) := 1000*n^3

theorem symbol_bound (s : Salt p) (k x : ℕ) : (symbol s k x).work ≤ symbolTime (degree k) := by
  induction k generalizing x with
  | zero =>
    simp only [symbol,degree]
    refine (Nat.add_le_add_right (Nat.add_le_add (scalar_bound ..) (scalar_bound ..)) _).trans ?_
    decide
  | succ k ih =>
    simp only [symbol,degree]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (ih _) (ih _)) (doubled_bound ..)) (advance_bound ..)) _).trans ?_
    have hk := degree_ge k
    clear ih
    generalize degree k = n at hk ⊢
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold symbolTime doubledTime productTime gridTime
    simp only [Nat.succ_eq_add_one]
    ring_nf
    omega

end Rank2.UniformExtension
