import FastLDMI.TS2.Write.Record

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Write

open Physical
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {a n m l : ℕ} {s : Bool} {r i j b c : Fin a}
    {z y x : State a K} {E : Clock.Edits a K}

variable {R : Fin a → Value K}

variable {d : Fin n → Fin a} {V : Fin n → Value K}

variable {p : Package a K} {t : Fin l → Fin n} {U : Fin l → Fin n → Value K} {k : Fin l}

def run (s : Bool) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (U : Fin l → Fin n → Value K) (p : Package a K) := paintAll s d t U p (List.finRange l)

theorem run_time (s : Bool) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (U : Fin l → Fin n → Value K) (p : Package a K) :
    (run s d t U p).time ≤ 3+l*(79+a*120+n*19) := by
  refine (roll_le _ _ _ (n:=1) (m:=72+a*120+n*19) (fun _ => le_rfl) ?_).trans ?_
  · intro k p'
    have b := patch_time s d (d (t k)) (U k) p'
    simp only [draw,bind_val,bind_time,Pulse.read]
    omega
  rw [List.length_finRange]
  linarith

theorem run_stamp (s : Bool) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (U : Fin l → Fin n → Value K) (b : Stamp p x m) :
    Stamp (run s d t U p).val x (m+l) := by
  suffices ∀ L, Stamp (paintAll s d t U p L).val x (m+L.length) by
    simpa only [List.length_finRange] using this (List.finRange l)
  intro L
  induction L with
  | nil => exact b
  | cons k L ih =>
    rw [cons,List.length_cons,←Nat.add_assoc]
    exact patch_stamp _ _ _ _ ih

theorem run_on (v : Function.Injective d) (w : Function.Injective t)
    (s : Bool) (U : Fin l → Fin n → Value K) (p : Package a K)
    (k : Fin l) (j : Fin n) :
    get s (run s d t U p).val.1 (d (t k)) (d j) = U k j := by
  suffices ∀ L, k ∈ L →
      get s (paintAll s d t U p L).val.1 (d (t k)) (d j) = U k j from this _ (List.mem_finRange k)
  intro L h
  induction L with
  | nil => simp at h
  | cons i L ih =>
    rw [cons]
    by_cases e : k = i
    · rw [e]
      exact patch_on v .. 
    rw [patch_off _ _ _ _ _ _ (Or.inl (v.ne (w.ne e)))]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem run_off (s : Bool) (U : Fin l → Fin n → Value K) (p : Package a K)
    (i j : Fin a) (w : (∀ k, d (t k) ≠ i) ∨ ∀ k, d k ≠ j) :
    get s (run s d t U p).val.1 i j = get s p.1 i j := by
  suffices ∀ L, get s (paintAll s d t U p L).val.1 i j = get s p.1 i j from this _
  intro L
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [cons,patch_off _ _ _ _ _ _ (w.imp_left fun u => (u k).symm)]
    exact ih

end Write

end
end FastLDMI.TS2
