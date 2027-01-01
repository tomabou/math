import FastLDMI.TS2.Clock.Flux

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

def left (e : Fin d → Edit a K) :=
  fill (Strip.fin a) (Strip.fin d) fun i j => do
    let p ← read e j
    let f ← Pulse.fst p
    read f i

def middle (e : Fin d → Edit a K) :=
  tab (Strip.fin d) fun i => do
    let p ← read e i
    Pulse.snd p

def right (q : Fin r → Row a K) :=
  fill (Strip.fin a) (Strip.fin r) fun i j => do
    let y ← read q j
    read y i

theorem left_val (e : Fin d → Edit a K) : (left e).val = cols e := rfl
theorem middle_val (e : Fin d → Edit a K) : Matrix.of (middle e).val = rows e := rfl
theorem right_val (q : Fin r → Row a K) : (right q).val = questions q := rfl

theorem left_time (e : Fin d → Edit a K) : (left e).time ≤ 6+a*(8+d*14) := by
  refine (fill_time _ _ (n:=10) (fun _ _ => le_rfl)).trans ?_
  simp only [Strip.fin_len];exact le_rfl

theorem middle_time (e : Fin d → Edit a K) : (middle e).time ≤ 4+d*10 := by
  refine (tab_le _ (n:=6) (fun _ => le_rfl)).trans ?_
  rw [Strip.fin_len]

theorem right_time (q : Fin r → Row a K) : (right q).time ≤ 6+a*(8+r*11) := by
  refine (fill_time _ _ (n:=7) (fun _ _ => le_rfl)).trans ?_
  simp only [Strip.fin_len];exact le_rfl

def send (P : Fin a → Fin r → K) :=
  roll (List.finRange r) (fun j => tab (Strip.fin a) (fun i => do
    let t ← read P i
    read t j)) [] Pulse.cons

theorem send_val (P : Fin a → Fin r → K) :
    (send P).val = List.ofFn (fun i => (Matrix.of P)ᵀ i) := by
  rw [send,roll_val,List.ofFn_eq_map]
  change List.foldr (fun i b => (Matrix.of P)ᵀ i :: b) [] _ = _
  rw [List.foldr_cons_eq_append,List.append_nil]

theorem send_time (P : Fin a → Fin r → K) : (send P).time ≤ 3+r*(15+a*11) := by
  refine (roll_le _ _ _ (n:=4+a*11) (m:=5) ?_ (fun _ _ => le_rfl)).trans ?_
  · intro i
    refine (tab_le _ (n:=7) (fun _ => le_rfl)).trans ?_
    rw [Strip.fin_len]
  rw [List.length_finRange]
  linarith

end Clock

end
end FastLDMI.TS2
