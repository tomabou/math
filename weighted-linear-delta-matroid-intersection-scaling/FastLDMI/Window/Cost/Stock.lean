import FastLDMI.Window.Cost.Groups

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

omit [DecidableEq K] in
theorem fair (q : V → ℤ) (s t : State V K) (A B : ℕ) :
    rate q s t A B ≤ 2*(4*Fintype.card V + A*(size t-size s) +
      B*(s.groups.card-t.groups.card)) + (pairs q t).card := by
  have e : size t-size s = s.todo.card-t.todo.card := by
    have := todo s; have := todo t; omega
  rw [e,Nat.mul_sub,Nat.mul_sub,rate,stock,stock]
  have := (limits s).1
  omega

variable {X : Sheet V K}

theorem early (x : Checkpoint C z E M q c p κ s t y w g keep X) (A : ℕ) :
    let N := Fintype.card V
    rate q (Scan.initial D) s A (3*N+A) ≤
      8*N + N*(4*A+6*mergers D t) + (pairs q t).card := by
  let N := Fintype.card V
  obtain ⟨_,_,_,a⟩ := x.prior
  have f := fair q (Scan.initial D) s A (3*N+A)
  have z := reduced a.clean.valid x.final
  have p : pairs q s ⊆ pairs q t := by
    intro i m
    rw [Power.mem] at m ⊢
    exact ⟨x.final.persists.grow m.1,x.final.persists.grow m.2.1,m.2.2⟩
  have d := card_le_card p
  have l : (Scan.initial D).groups.card-s.groups.card ≤ mergers D t :=
    Nat.sub_le_sub_left z _
  have u := Nat.mul_le_mul_left (3*N) l
  have v := Nat.mul_le_mul_left A ((Nat.sub_le _ _).trans (limits (Scan.initial D)).2 :
    (Scan.initial D).groups.card-s.groups.card ≤ N)
  have b := Nat.mul_le_mul_left A (show size s-size (Scan.initial D) ≤ N from by
    unfold N; have := todo s; omega)
  unfold N at *
  simp only [add_mul,mul_add,mul_assoc,mul_left_comm _ 4,mul_left_comm _ 6,
    mul_comm A (Fintype.card V)] at f u v b ⊢
  omega

theorem late (x : Checkpoint C z E M q c p κ s t y w g keep X) :
    let N := Fintype.card V
    rate q s t N (N+N) ≤ 8*N + N*(2*(size t-size s)+4*mergers D t) +
      (pairs q t).card := by
  obtain ⟨_,_,_,a⟩ := x.prior
  have f := fair q s t (Fintype.card V) (Fintype.card V+Fintype.card V)
  have r : s.groups.card-t.groups.card ≤ mergers D t :=
    Nat.sub_le_sub_right (reduced (initial_valid a.clean.valid.facts) x.init) _
  have w := Nat.mul_le_mul_left (Fintype.card V) r
  dsimp only
  simp only [add_mul,mul_add,mul_assoc,mul_left_comm (Fintype.card V) 2,mul_left_comm (Fintype.card V) 4] at f ⊢
  omega

end Cost

end
end FastLDMI.Gliding
