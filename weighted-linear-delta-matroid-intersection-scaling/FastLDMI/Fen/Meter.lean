import FastLDMI.Fen.Flags

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}

open TJ
variable {d : Frame δ ι π} {q₀ : ∀ i, Q (ι i) = q i}
    {t : Finset X} {f : Fin m → X → K} {c : ℕ → ℤ}

open Wave Reef
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}

open Dag
variable [DecidableEq K] {C : Board (Fin m) K} {J U : Finset (Fin m)}
    {α : Fin m} {σ τ ω : Wave.State (Fin m)} {b : Stop X n → Bool}
    {A : Stop X n → Wave.Column (Fin m) K} {ρ : Fin m → K} {ξ : Stop X n → K}
    {v₀ : Stamp C J α β σ (A e) (b e) r τ a}

variable {d₀ : Base s q ι π δ L β f F W Q C J U b}
    {eq : W = P ++ (e,r) :: T}
    {u₀ : Log C J α β A b (Reef.init β U) P σ l}
    {t₀ : target π k p (e,r) = some i}


namespace Code
open Pulse

def marks (a : Axis V) (π : X → V) (k p : V) (W : List (Entry X K n m)) :=
  roll W (read a π k p) [] Pulse.cons

def order (a : Axis V) (π : X → V) (k p : V) (W : List (Entry X K n m)) := do
  let t ← marks a π k p W
  let r ← Pulse.join 0 (0:K)
  Resin.group a t (Resin.Tip.mk r.1 r.2)

variable {w : Axis V}
theorem marks_val : (marks w π k p W).val = drops π k p W := by
  induction W with
  | nil => rfl
  | cons y W ih =>
    unfold marks drops at *
    rw [roll,List.map_cons]
    simp only [Pulse.cons,read_val,ih]

theorem marks_le : (marks w π k p W).time ≤ 3+81*W.length := by
  refine (roll_le (n:=70) (m:=5) W [] Pulse.cons (fun _ => read_le) (fun _ _ => le_rfl)).trans ?_
  omega

theorem order_val :
    (order w π k p W).val = Resin.rods (drops π k p W) (Resin.zero K) := by
  rw [order,bind_val,marks_val,bind_val,Resin.group_val];rfl

theorem order_le :
    (order w π k p W).time ≤ 20 + 281*W.length +
      (4+w.len*5)*(Resin.rods (drops π k p W) (Resin.zero K)).length := by
  rw [order,bind_time,marks_val,bind_time]
  change _+_+((4+1)+ (Resin.group w (drops π k p W) (Resin.zero K)).time) ≤ _
  have h := Resin.group_le (d:=w) (W:=drops π k p W) (r:=Resin.zero K)
  rw [Resin.budget,show (drops π k p W).length = W.length by simp [drops]] at h
  have := marks_le (W:=W) (w:=w) (π:=π) (k:=k) (p:=p)
  omega
end Code


end
end FastLDMI.Fen
