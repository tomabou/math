import FastLDMI.Blocking.History

/-! One row sweep. A supplied target cuts off the run immediately
after that many extensions. A target above `size` runs to exhaustion. -/

namespace FastLDMI.Blocking.Root.Machine
open MM
variable {K : Type} [Field K] [DecidableEq K] {n M : ℕ} {s : Shape n} {g : Seed}
  {u : Machine K s}

abbrev Packet (K : Type) {n : ℕ} (s : Shape n) := Result (Machine K s × List (Move s))

def sweep (g : Seed) : List (Fin n) → Machine K s → ℕ → Packet K s
  | [],u,_ => ⟨(u,[]),1+1+2⟩
  | _::_,u,0 => ⟨(u,[]),1+1+1+2⟩
  | x::xs,u,r+1 =>
    let z := row g x (List.finRange n) u
    match z.value.2 with
    | none =>
      let y := sweep g xs z.value.1 (r+1)
      ⟨y.value,1+1+1+1+1+z.cost+1+1+1+1+1+y.cost⟩
    | some a =>
      let y := sweep g xs z.value.1 r
      ⟨(y.value.1,a :: y.value.2),1+1+1+1+1+z.cost+1+1+1+1+1+1+y.cost+2+2+2⟩

structure Swept (u : Machine K s) (xs : List (Fin n)) (r : ℕ) (y : Packet K s) (M : ℕ) : Prop where
  safe : y.value.1.Safe
  mono : u.groups ≤ y.value.1.groups
  hist : Plays K s u.board y.value.2 y.value.1.board
  count : y.value.1.twice = u.twice + 2*y.value.2.length
  limit : y.value.2.length ≤ r
  done : y.value.2.length < r → ∀ x ∈ xs, Settled K s y.value.1.board x
  cost : ∀ P, 1000*(2*y.value.1.groups+3) ≤ P →
    y.cost + y.value.1.potential P + M*u.groups ≤
      u.potential P + M*y.value.1.groups + P*((2*n+2)*xs.length+1)

omit [DecidableEq K] in
private theorem combine {z : Output K s} {x : Fin n} {xs : List (Fin n)} {r : ℕ}
    {y : Packet K s} (a : RowOK u x (List.finRange n) z M)
    (b : Swept z.value.1 xs r y M) {P} (hp : 1000*(2*y.value.1.groups+3) ≤ P) :
    z.cost + 17 + y.cost + y.value.1.potential P + M*u.groups ≤
      u.potential P + M*y.value.1.groups + P*((2*n+2)*(x::xs).length+1) := by
  have q := b.cost P hp
  have p := a.cost P (by have := b.mono; omega)
  rw [List.length_finRange] at p
  rw [List.length_cons, Nat.mul_add (2*n+2) xs.length 1, Nat.mul_one]
  simp only [Nat.mul_add,Nat.mul_one] at p q ⊢
  omega

set_option maxHeartbeats 1500000 in
theorem sweep_ok (h : Thin g) (fee : Enough g K s M)
    (xs : List (Fin n)) (r : ℕ) (v : u.Safe) : Swept u xs r (sweep g xs u r) M := by
  induction xs generalizing u r with
  | nil =>
    rw [sweep]
    refine ⟨v,le_rfl,.nil _,by simp,by simp,by simp,?_⟩
    intro P hp
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    omega
  | cons x xs ih =>
    cases r with
    | zero =>
      rw [sweep]
      refine ⟨v,le_rfl,.nil _,by simp,le_rfl,by simp,?_⟩
      intro P hp
      simp only
      rw [Nat.mul_add P _ 1,Nat.mul_one]
      omega
    | succ r =>
      have a := row_ok h fee x (List.finRange n) v
      rw [sweep]
      simp only
      split
      · next miss =>
        obtain ⟨eq,ct,_⟩ := a.no miss
        have b := ih (r+1) a.safe
        refine ⟨b.safe,a.mono.trans b.mono,?_,?_,b.limit,?_,?_⟩
        · rw [← eq]
          exact b.hist
        · exact b.count.trans (by rw [ct])
        · intro small
          exact List.forall_mem_cons.mpr ⟨b.hist.keep x a.settled,b.done small⟩
        · intro P hp
          have := combine a b hp
          simp only
          omega
      · next z hit =>
        obtain ⟨_,can,eq,ct⟩ := a.yes z hit
        have b := ih r a.safe
        refine ⟨b.safe,a.mono.trans b.mono,.cons can ?_,?_,Nat.succ_le_succ b.limit,?_,?_⟩
        · rw [← eq]
          exact b.hist
        · simp only [List.length_cons,b.count,ct]
          omega
        · intro small
          exact List.forall_mem_cons.mpr ⟨b.hist.keep x a.settled,
            b.done (Nat.lt_of_succ_lt_succ small)⟩
        · intro P hp
          have := combine a b hp
          simp only
          omega

end FastLDMI.Blocking.Root.Machine
