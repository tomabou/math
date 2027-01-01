import FastLDMI.Window.Cost.Stock

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Cost

def weightOf (C : Clerk V K) (z : Trace V) (i : V) : ℕ :=
  if z.on i ∧ C.burst i then Clerk.side (C.sheets (C.past.hub i)) + 1 else 0

def spent (C : Clerk V K) (z : Trace V) := ∑ i, weightOf C z i

def Draft (C : Clerk V K) (z : Trace V) (κ : ℕ) :=
  ∀ i, z.on i → (C.issue z i).value.length ≤ 2*(Clerk.side (C.sheets (C.past.hub i))+1) ∧
    (C.issue z i).cost ≤ Clerk.charge κ (C.sheets (C.past.hub i)) ∧
    ∀ w l, C.sheets (C.past.hub i) = some (w,l) → w.length+l.length ≤ Fintype.card V

omit [Fintype V] [DecidableEq V] [Field K] [DecidableEq K] in
theorem spent_on (a : z.on i) (b : C.burst i = true) : 1 ≤ weightOf C z i := by
  rw [weightOf,if_pos ⟨a,b⟩]
  omega

omit [Fintype V] in
theorem wide (C : Clerk V K) (z : Trace V) (i : V) :
    restrict z (C.width z) i ≤ 2 + restrict z (C.opened z) i := by
  by_cases a : z.on i
  · by_cases b : C.burst i = true
    · simp [restrict,a,Clerk.opened,Clerk.width,weight,b]
    simp [restrict,a,Clerk.width,Clerk.stay i z (Bool.eq_false_iff.mpr b)]
  simp [restrict,a]

theorem widths (C : Clerk V K) (z : Trace V) :
    Fintype.card V + C.sumWidth z ≤ 3*Fintype.card V+C.sumOpen z := by
  have l := Finset.sum_le_sum (s := univ) fun i _ => wide C z i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at l
  unfold Clerk.sumWidth Clerk.sumOpen
  omega

theorem Draft.mass (a : Draft C z κ) : C.sumOpen z ≤ 2*spent C z := by
  rw [Clerk.sumOpen,spent,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [restrict,Clerk.opened,weight,weightOf]
  by_cases x : z.on i <;> by_cases b : C.burst i = true <;>
    simp only [x,b,and_self,if_true,false_and,if_false,and_false,mul_zero,le_refl,Bool.false_eq_true]
  exact (a _ x).1

private theorem tariff {n w l : ℕ} (a : w+l ≤ n) :
    toll κ w l + 21 ≤ unit κ * (1+700000000*(n+1)*(l+1)) := by
  have y := Nat.mul_le_mul_left (700000000000*(κ+1)*(l+1)) (Nat.add_le_add_right a 1)
  refine (Nat.add_le_add_right y 21).trans ?_
  rw [mul_add (unit κ) 1, mul_one]
  unfold unit
  rw [add_comm _ 21]
  apply Nat.add_le_add (by omega)
  exact le_of_eq (by ring)

theorem Draft.fee (a : Draft C z κ) (q : V → ℤ) (s : State V K) (i : V) :
    restrict z (fee C z κ q s) i ≤ unit κ * (13 + restrict z (net q s) i +
      700000010*(Fintype.card V+1)*weightOf C z i) := by
  by_cases x : z.on i
  · obtain ⟨j,r,f⟩ := a _ x
    have u := minimum κ
    simp only [restrict,x,if_true,Gliding.fee,Clerk.fare,Clerk.width,Clerk.opened,weight,
      weightOf,true_and]
    cases y : C.sheets (C.past.hub i) with
    | none =>
      rw [y] at j r
      simp only [Clerk.burst,y,Option.isSome_none,Bool.false_eq_true,if_false,mul_zero,add_zero]
      change _ ≤ 2*(0+1) at j
      change _ ≤ 19 at r
      have k := Nat.mul_le_mul_left (unit κ) j
      simp only [mul_add,mul_one,mul_left_comm (unit κ) 2,mul_comm (unit κ) 13,
        mul_comm (unit κ) 8] at k ⊢
      omega
    | some v =>
      obtain ⟨w,l⟩ := v
      rw [y] at j r
      have h := r.trans (tariff (f _ _ y))
      simp only [Clerk.burst,y,Option.isSome_some,if_true,Clerk.side]
      change _ ≤ 2*(l.length+1) at j
      refine (Nat.add_le_add_right h _).trans ?_
      rw [← mul_add]
      apply Nat.mul_le_mul_left
      generalize (C.issue z i).value.length = b at *
      have d := Nat.mul_le_mul_left (Fintype.card V+1) j
      ring_nf at d ⊢
      omega
  simp [restrict,x]

end Cost

end
end FastLDMI.Gliding
