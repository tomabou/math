import FastLDMI.TS2.Clock.Halves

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

def finish (p : Edits a K) (w : Result S a K) := do
  let z ← Pulse.fst w
  let q ← Pulse.snd w
  let h ← Buckets.join p q
  Pulse.join z h

theorem finish_ok {p : Edits a K} (i : view y = view x + delta p)
    (l : p.length ≤ c) {w : Result S a K} (m : changes view y z d w) :
    (finish p w).Ensures (changes view x z (c+d)) (14+c*12) := by
  classical
  have t := Buckets.join_time p w.2
  simp only [finish,bind_val,bind_time,Pulse.Ensures,Pulse.fst,Pulse.snd,Pulse.join,
    Buckets.join_val,changes,List.length_append,delta_append]
  exact ⟨⟨m.1,by rw [m.2.1,i,add_assoc],Nat.add_le_add l m.2.2⟩,by omega⟩

def resume (δ : MM.Bank) (go : Solver T S a K) (M : Queue T a K)
    (Y : Msg a K) (v : Result S a K) := do
  let y ← Pulse.fst v
  let p ← Pulse.snd v
  let Q ← one M
  let b ← advance δ p Q Y
  let z ← go M b y
  finish p z

theorem resume_ok (h : Runs go op view n D E) (b : Budget δ K a D E)
    (t : Trace op view M y z d) (j : 0 < M.length) (k : M.length ≤ 2^n)
    (m : c+mass M ≤ D) {v : Result S a K} (g : changes view x y c v) :
    (resume δ go M (replies (view x) (raw M)) v).Ensures
      (changes view x z (c+mass M))
      (2+1+(2+1+(3+mass M*12+1+(150*E*(c+mass M+1)+1+
        (bill n E (mass M)+d+1+(14+c*12)))))) := by
  have q : (raw M).length ≤ mass M := (Nat.le_add_left _ _).trans (size _)
  have l : v.2.length ≤ c := g.2.2
  have f := advance_ok b (U:=v.2) (Q:=raw M) (by omega) (by omega) (view x)
  rw [←g.2.1] at f
  obtain ⟨e,r⟩ := one_ok M
  unfold resume
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.fixed e r
  apply Pulse.fixed f.1 (f.2.trans (show _ ≤ 150*E*(c+mass M+1) by gcongr))
  change (go M _ v.1 >>= _).Ensures _ _
  rw [g.1]
  apply Pulse.Ensures.then_do (h t j k (by omega))
  exact fun _ s => finish_ok g.2.1 l s

end Clock

end
end FastLDMI.TS2
