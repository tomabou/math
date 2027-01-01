import FastLDMI.Blocking.Tried

/-! The even-centre row loop continues after failures and stops at its
first success. A row scan occurs only once in the enclosing loop. -/

namespace FastLDMI.Blocking.Root.Machine
open MM

variable {K : Type} [Field K] [DecidableEq K] {n M : ℕ} {s : Shape n} {g : Seed}
  {u : Machine K s}

def row (g : Seed) (x : Fin n) : List (Fin n) → Machine K s → Output K s
  | [],u => ⟨(u,none),1+1+2⟩
  | y::ys,u =>
    let z := attempt g u (x,y)
    match z.value.2 with
    | some _ => ⟨z.value,1+1+2+1+z.cost+1+1+1⟩
    | none =>
      let r := row g x ys z.value.1
      ⟨r.value,1+1+2+1+z.cost+1+1+1+1+1+r.cost⟩

structure RowOK (u : Machine K s) (x : Fin n) (ys : List (Fin n)) (z : Output K s) (M : ℕ) :
    Prop where
  safe : z.value.1.Safe
  mono : u.groups ≤ z.value.1.groups
  no : z.value.2 = none → z.value.1.board = u.board ∧ z.value.1.twice = u.twice ∧
    ∀ y ∈ ys, s.Clear K u.board x y
  yes : ∀ a, z.value.2 = some a → a.1.1 = x ∧ s.Can K u.board a ∧
    z.value.1.board = s.play K u.board a ∧ z.value.1.twice = u.twice + 2
  cost : ∀ P, 1000*(2*z.value.1.groups+3) ≤ P →
    z.cost + z.value.1.potential P + M*u.groups ≤
      u.potential P + M*z.value.1.groups + P*(2*ys.length+1)

set_option maxHeartbeats 1500000 in
theorem row_ok (h : Thin g) (fee : Enough g K s M)
    (x : Fin n) (ys : List (Fin n)) (v : u.Safe) : RowOK u x ys (row g x ys u) M := by
  induction ys generalizing u with
  | nil =>
    rw [row]
    refine ⟨v,le_rfl,by simp,by simp,?_⟩
    intro P p
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    omega
  | cons y ys ih =>
    have tr := tried h fee v (le_refl _) (x,y)
    rw [row]
    simp only
    split
    · next a good =>
      refine ⟨tr.safe,tr.mono,?_,?_,?_⟩
      · simp [good]
      · intro b eq
        obtain ⟨e,rest⟩ := tr.yes b eq
        exact ⟨congrArg Prod.fst e,rest⟩
      · intro P p
        simp only at p
        have p' : 1000*(2*u.groups+3) ≤ P := by have := tr.mono; omega
        have e := (tried h fee v p' (x,y)).cost
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
    · next miss =>
      obtain ⟨eq,ct,zero⟩ := tr.no miss
      have r := ih tr.safe
      refine ⟨r.safe,tr.mono.trans r.mono,?_,?_,?_⟩
      · intro nil
        obtain ⟨eq',ct',rest⟩ := r.no nil
        rw [eq] at rest
        exact ⟨eq'.trans eq,ct'.trans ct,List.forall_mem_cons.mpr ⟨zero,rest⟩⟩
      · intro a hit
        obtain ⟨e,en,board,count⟩ := r.yes a hit
        rw [eq] at en board
        rw [ct] at count
        exact ⟨e,en,board,count⟩
      · intro P p
        simp only at p
        have p' : 1000*(2*u.groups+3) ≤ P := by have := tr.mono.trans r.mono; omega
        have e := (tried h fee v p' (x,y)).cost
        have tail := r.cost P p
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at tail ⊢
        omega

end FastLDMI.Blocking.Root.Machine
