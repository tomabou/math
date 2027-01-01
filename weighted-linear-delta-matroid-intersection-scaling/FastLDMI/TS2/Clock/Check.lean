import FastLDMI.TS2.Clock.Part

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

variable {E : ℕ} {Q : Msg a K} {U : Edits a K} {G : Surface a K}

variable {T S : Type} {op : Machine T S a K} {view : S → Surface a K}
    {L M : Queue T a K} {x y z : S} {j : Job T a K}

variable {go : Solver T S a K}

def divideQ (δ : MM.Bank) (go : Solver T S a K) (q : Pulse (Queue T a K × Queue T a K))
    (Y : Msg a K) (x : S) := do
  let p ← q
  let A ← Pulse.fst p
  let B ← Pulse.snd p
  partition δ go A B Y x

theorem join_rule {A B : Type} {q : Pulse (A × A)} {P : B → Prop}
    (p : A → A → Pulse B) (z : q.time ≤ d)
    (w : 10+(d+1+(2+1+(2+1+(p q.val.1 q.val.2).time))) ≤ c ∧ P (p q.val.1 q.val.2).val) :
    let u := do
      let x ← q
      let a ← Pulse.fst x
      let b ← Pulse.snd x
      p a b
    P u.val ∧ 10+u.time ≤ c := by
  simp only [bind_val,bind_time,Pulse.fst,Pulse.snd]
  exact ⟨w.2,by omega⟩

theorem check {q : Pulse (Queue T a K × Queue T a K)}
    (h : Runs go op view n D E) (b : Budget δ K a D E)
    (t : Trace op view L x z c) (m : mass L ≤ D)
    (v : q.Ensures (DNS.Halves L n) (8+10*mass L)) :
    let u := divideQ δ go q (replies (view x) (raw L)) x
    changes view x z (mass L) u.val ∧ 10+u.time ≤ bill (n+1) E (mass L)+c := by
  exact join_rule (q:=q) (P:=changes view x z (mass L))
    (fun A B => partition δ go A B (replies (view x) (raw L)) x)
    v.2 (opened h b t m v.1)

end Clock

end
end FastLDMI.TS2
