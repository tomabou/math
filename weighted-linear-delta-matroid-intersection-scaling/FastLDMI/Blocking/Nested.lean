import FastLDMI.Blocking.HarvestRun

/-!
A nested sparse loop. The outer pass computes one table slot at a
time, the inner pass visits the selected neighbours of that slot.
The bound sums over entries actually visited by the inner pass.
-/

namespace FastLDMI.Blocking.Sparse
open MM Forest
open Step (fee)

variable {K A B C : Type} [Field K] [DecidableEq K] {n : ℕ}

abbrev Start (K : Type) [Field K] [DecidableEq K] (n : ℕ) (A B C : Type) :=
  Step K n (A × Fin n) (C × List B)
abbrev Scan (K : Type) [Field K] [DecidableEq K] (n : ℕ) (A B C : Type) :=
  Step K n ((A × Fin n) × B × C) C

def inner (p : Start K n A B C) (q : Scan K n A B C) (a : A) (i : Fin n) :=
  (p.val (a,i)).2.foldr (fun x z => q.val ((a,i),x,z)) (p.val (a,i)).1

def nested (p : Start K n A B C) (q : Scan K n A B C) (a : A) (z : C) :
    List (Fin n) → Result (Fin n → C)
  | [] => ⟨fun _ => z,2+2⟩
  | i::is =>
    let u := nested p q a z is
    let t := p.run (a,i)
    let r := pass q (a,i) t.value.1 t.value.2
    let v := edit u.value i r.value
    ⟨v.value,2+2+1+u.cost+2+t.cost+2+1+r.cost+3+v.cost⟩

theorem nested_spec (p : Start K n A B C) (q : Scan K n A B C) (a : A) (z : C)
    (L : List (Fin n)) :
    (nested p q a z L).value = (fun i => if i ∈ L then inner p q a i else z) ∧
    (nested p q a z L).cost ≤
      (1+(p.size+3)*L.length+(q.size+1)*tally L (fun i => (p.val (a,i)).2.length))*fee n := by
  have lo := fee_ge n
  induction L with
  | nil => simp [nested]; omega
  | cons i L ih =>
    obtain ⟨v,h⟩ := ih
    have b := p.cost (a,i)
    obtain ⟨w,c⟩ := pass_spec q (a,i) (p.val (a,i)).1 (p.val (a,i)).2
    simp only [nested,Step.value,v,w,List.length_cons,tally_cons]
    constructor
    · funext j
      change Function.update (fun i => if i ∈ L then inner p q a i else z) i
        (inner p q a i) j = _
      by_cases e : j = i
      · subst j; simp
      simp [e]
    have u (T : Fin n → C) (y : C) : (edit T i y).cost ≤ fee n :=
      (edit_le ..).trans (Nat.le_add_right ..)
    apply Nat.le_trans (Nat.add_le_add_left (u _ _) _)
    simp only [mul_add,add_mul,mul_assoc,one_mul,mul_one] at c h ⊢
    omega

def grid (p : Start K n A B C) (q : Scan K n A B C) (a : A) (z : C) :=
  let I := every n
  let v := nested p q a z I.value
  (⟨v.value,1+I.cost+3+v.cost⟩ : Result (Fin n → C))

theorem grid_spec (p : Start K n A B C) (q : Scan K n A B C) (a : A) (z : C) :
    (grid p q a z).value = inner p q a ∧
    (grid p q a z).cost ≤
      (3+(p.size+4)*n+(q.size+1)*(∑ i, (p.val (a,i)).2.length))*fee n := by
  obtain ⟨e,h⟩ := nested_spec p q a z (every n).value
  have i := every_bound n
  have lo := fee_ge n
  simp only [grid,e,every_mem,if_true,true_and]
  simp only [every_length,every_tally,add_mul,one_mul,mul_assoc] at i h ⊢
  omega

theorem grid_billed (p : Start K n A B C) (q : Scan K n A B C) (a : A) (z : C)
    {d : ℕ} (hp : p.size+4 ≤ d) (hq : q.size+1 ≤ d) :
    (grid p q a z).cost ≤ d*(1+n+∑ i, (p.val (a,i)).2.length)*fee n := by
  apply (grid_spec ..).2.trans
  rw [mul_add d,mul_add d,mul_one]
  have : 3 ≤ d := by omega
  gcongr

end FastLDMI.Blocking.Sparse
