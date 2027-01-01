import FastLDMI.TS2.Output.Run

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Output

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (fill fill_val fill_time cell cell_val cell_time mask mask_val mask_le)
open Compress
variable {t : Twig V K} {s : Store V K} {v : Axis V}
    {N T w : ℕ} {u : V ≃ Fin a}

def picks (v : Axis V) (γ : V → Fin a) (B : Fin a → Fin a → Bool) :=
  tab v fun i => do
    let j ← read γ i
    let row ← read B j
    mask v fun k => do
      let m ← read γ k
      read row m

theorem picks_val (v : Axis V) (γ : V → Fin a) (B : Fin a → Fin a → Bool) (i j : V) :
    j ∈ (picks v γ B).val i ↔ B (γ i) (γ j) = true := by
  simp [picks,tab_val,mask_val,Axis.mem_bits,Pulse.read]

theorem picks_time (v : Axis V) (γ : V → Fin a) (B : Fin a → Fin a → Bool) :
    (picks v γ B).time ≤ 4+v.len*(16+v.len*11) := by
  unfold picks
  apply le_trans (tab_le v (n:=12+v.len*11) ?_)
  · linarith
  intro i
  have s := mask_le v (p:=fun k => do let m ← read γ k; read (B (γ i)) m) (n:=7)
    (fun _ => le_rfl)
  simp only [bind_time,Pulse.read] at *
  omega

def record (z : State a K) := do
  let I ← mask (Strip.fin a) fun _ => ref true
  let w ← ref z.height
  let A ← ref z.grade
  let b ← ref z.pick
  let t ← picks (Strip.fin a) id b
  let p ← Pulse.join I w
  let y ← Pulse.join A t
  let r ← Pulse.join p y
  ref (Record.mk r.1.1 r.1.2 r.2.1 r.2.2)

theorem record_ok (b : Models d X z) :
    (record z).Ensures (· = X.read d) (500*(a+1)^2) := by
  have eq : (mask (Strip.fin a) (fun _ => ref true)).val = univ := by
    ext
    simp [mask_val,Axis.mem_bits]
  have s : (picks (Strip.fin a) id z.pick).val =
      fun i => univ.filter (fun j => d j ∈ X.output (d i)) := by
    ext i j
    simp [picks_val,b.mem]
  have k := mask_le (Strip.fin a) (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have p := picks_time (Strip.fin a) id z.pick
  rw [Strip.fin_len] at k p
  simp only [record,Pulse.Ensures,bind_time,bind_val,ref_time,ref_val,Pulse.join,eq,s]
  exact ⟨by rw [b.rows,show z.height = X.height ∘ d from funext b.age]; rfl,
    by linarith [Nat.zero_le (a*a)]⟩

end Output

end
end FastLDMI.TS2
