import FastLDMI.Spool.Clear

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spool
open Shear Pulse Parcel
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}
variable {H : Matrix V W K} {o : V} {q' : V → ℤ} {c : W → K}
variable [DecidableEq K]

abbrev State (V W K : Type) := Matrix V W K × List (Term V W K)

abbrev Move (V K : Type) := V × (V → K)

def actual (S : State V W K) := S.1ᵀ + effects S.2

def copy {Y : Type} (v : Axis Y) (g : Y → K) := tab v (read g)

theorem copy_val {Y : Type} (v : Axis Y) (g : Y → K) : (copy v g).val = g := rfl

theorem copy_le {Y : Type} (v : Axis Y) (g : Y → K) :
    (copy v g).time ≤ 4+v.len*7 := tab_le v (p:=read g) (n:=3) fun _ => le_rfl

/-- Bring precisely the chosen column up to date. Both factors of the
new outer product have their own storage. -/
def step (v : Axis V) (w : Axis W) (r : Move V K) (S : State V W K) := do
  let o ← fst r
  let δ ← snd r
  let A ← fst S
  let L ← snd S
  let B ← applyAll w o A L
  let H ← erase o L
  let g ← read B o
  let b ← copy w g
  let d ← copy v δ
  let t ← Pulse.join b d
  let l ← Pulse.cons t H
  Pulse.join B l

theorem step_pair (v : Axis V) (w : Axis W) (r : Move V K) (S : State V W K) :
    (step v w r S).val =
      let B := (applyAll w r.1 S.1 S.2).val
      (B,(B r.1,r.2)::S.2.map (cut r.1)) := by
  simp only [step,bind_val,fst,snd,Pulse.read,Pulse.join,Pulse.cons,erase_val,copy_val]

theorem step_length (v : Axis V) (w : Axis W) (r : Move V K) (S : State V W K) :
    (step v w r S).val.2.length = S.2.length+1 := by
  rw [step_pair];simp

theorem step_val (v : Axis V) (w : Axis W) (r : Move V K) (S : State V W K) :
    actual (step v w r S).val = actual S * Shear.add r.1 r.2 := by
  ext i j
  rw [Shear.right,step_pair]
  simp only [actual,add_apply,transpose_apply,effects_cons,piece,of_apply,clear_eff,
    applyAll_val]
  by_cases g : j = r.1 <;> simp [g] <;> ring

theorem step_le {S : State V W K} (d : Spread q S.2 f)
    (v : Axis V) (w : Axis W) (r : Move V K) :
    (step v w r S).time ≤
      80+7*v.len+7*w.len+91*S.2.length+20*w.len*f (q r.1) := by
  simp only [step,bind_time,bind_val,fst,snd,Pulse.join,Pulse.read,Pulse.cons]
  have := copy_le v r.2
  have := copy_le w ((applyAll w r.1 S.1 S.2).val r.1)
  have := applyAll_le d w r.1 S.1
  have := erase_le r.1 S.2
  omega


end
end FastLDMI.Spool
