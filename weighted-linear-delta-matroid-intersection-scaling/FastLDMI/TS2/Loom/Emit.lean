import FastLDMI.TS2.Loom.Count

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Loom
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Physical Small Isle Compress
open Pulse (ref read put tab collect vector bind_val bind_time ref_val ref_time tab_val tab_le
  vector_val vector_time restrict restrict_time restrict_val)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {C : Finset V} {h j : V} {a n m : ℕ} {d : Fin a → V} {γ : V → Fin a}
    {e : Fin n → V} {idx : V → Fin n} {b k : Fin n}
    {mark : Fin n → Fin a} {hub : Fin n → Fin n} {l : List (Fin n)}
    {v : Ambient.Layout V} {g : List V}

def Returned (d : Fin a → V) (C : Finset V) (x : Bed V K) (h : V)
    (r : Option (Proposal a)) := ∃ y, r = some y ∧ Verified d C x h y

def write (mark : Fin n → Fin a) (hub : Fin n → Fin n) (b k : Fin n)
    (rim : Fin m → Fin n) (i : Fin m) := do
  let _ ← ref n
  let _ ← ref m
  let e ← ref mark
  let t ← ref hub
  let j ← ref b
  let h ← ref k
  let w ← ref rim
  let z ← ref i
  let p ← ref (built e t j h w z)
  ref (some p)

def emit (mark : Fin n → Fin a) (hub : Fin n → Fin n) (b k : Fin n)
    (l : List (Fin n)) := do
  let r ← vector l
  let i ← restrict l.length 0
  Pulse.cases i (fun _ => ref none) (write mark hub b k r)

theorem emit_ok (s : Selected d e x C h mark hub b k)
    (w : Chip.Dense (labels hub) b l.get) :
    (emit mark hub b k l).Ensures (Returned d C x h) (40+7*l.length) := by
  have a := present w
  simp only [emit,Pulse.Ensures,bind_val,bind_time,vector_val,vector_time,restrict_val,
    restrict_time,dif_pos a,Pulse.cases]
  refine ⟨⟨_,rfl,s.verified w ⟨0,a⟩⟩,?_⟩
  simp only [write,bind_time,ref_time]
  omega

def finish (mark : Fin n → Fin a) (hub : Fin n → Fin n) (b k : Fin n) := do
  let l ← Chip.rim (Strip.fin n) (labels hub) b
  emit mark hub b k l

theorem finish_ok (s : Selected d e x C h mark hub b k) :
    (finish mark hub b k).Ensures (Returned d C x h) (50+60*n) := by
  have t := Chip.rim_time (Strip.fin n) (labels hub) b
  have g := emit_ok s (Chip.dense (Strip.fin n) (labels hub) b)
  unfold finish
  apply Pulse.after_le t _ g
  rw [Strip.fin_len,Chip.rim_len]
  have z := card_le_univ (Rim (labels hub) b)
  rw [Fintype.card_fin] at z
  omega

end
end FastLDMI.TS2.Loom
