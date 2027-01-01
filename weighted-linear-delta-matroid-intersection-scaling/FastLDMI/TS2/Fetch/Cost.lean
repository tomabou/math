import FastLDMI.TS2.Fetch.Weave

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}
variable {P : Script (Fin n) K} {i : Fin n} {v : Fin n × Fin n}
    {l : List (Dag.Label (Fin n) K)} {d : List (Key n)}

open TF
variable {V : Type} {U : List (Entry V K)} {E : Engine V K} {q : List V}
    {D F : List (List V)} {m b : ℕ}

variable [Fintype V] [DecidableEq V] {h : V → V} {B : Matrix V V K}
    {A : Site V K} {Y : List (Band (Fin n) V K)}
    {r : Fin n → V → K} {z : Fin n → Finset V}
    {G : Book V K l.length} {o : Order (Fin n)} {o' : AxesOrder}

private theorem limit {j g a b t D : ℕ} (m : j ≤ 14000000*(n+1)^2)
    (w : a ≤ 60*(n+1)*(g+t+1)) (u : g ≤ 16*n + 12*t)
    (q : n+t+1 ≤ 2*(n+1)) (l : b ≤ 64*(n+1)*D+3) (e : D + 1 = n) :
    j+loadCost+a+b+(2+5*D) ≤ 14100000*(n+1)^2 := by
  have y : g+t+1 ≤ 40*(n+1) := by omega
  have r := w.trans (Nat.mul_le_mul_left _ y)
  have d := l.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show D ≤ n by omega)) 3)
  rw [show loadCost = 19 from rfl]
  nlinarith only [m,r,d,e,Nat.zero_le n,Nat.zero_le (n^2)]

theorem Weave.sound (d : Axis V) (p : Pack h B c r z 0 U Y) (f : Plan h B A r z Y C T)
    (y : Solid U) (a : Weave o C T U E m) :
    m ≤ 14100000*(A.zone.card+1)^2 ∧
      (∃ j, ∃ H : Book V K j, H.Rule h B A ∧ TF.Good E H (c+150000000)) ∧
      Fast E ∧ Unique E := by
  cases a with
  | @store S j D t q u =>
    obtain ⟨v,k,G,x⟩ := retrieved d f q
    obtain ⟨l,b⟩ := listed p x v u
    refine ⟨?_,⟨_,G,x.rule,l⟩,b⟩
    have z := p.end_eq
    rw [zero_add] at z
    have e := u.time y
    rw [z,←u.length] at e
    have g := f.volume
    unfold volume at g
    have n' : n = A.zone.card := by simpa using f.dim
    rw [Fintype.card_fin] at g
    rw [←n'] at g ⊢
    have h := (f.built d (.issue q)).1
    rw [←n'] at h
    rw [emitCost_eq]
    exact limit h recover_time k g e (by rw [u.length,←v.length_eq];exact x.tally.symm)

end Fetch

end
end FastLDMI.TS2
