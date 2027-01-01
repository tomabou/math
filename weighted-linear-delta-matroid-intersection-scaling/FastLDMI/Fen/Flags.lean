import FastLDMI.Fen.Run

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

def label (a : Axis V) (π : X → V) (k p : V) (e : Stop X n) :=
  Pulse.view e (fun _ => ref none) (fun z => do
    let i ← Pulse.read π z
    let j ← equal a i k
    let u ← equal a i p
    let b ← either j u
    test b (fun _ => ref none) (fun _ => ref (some i)))

def flag (a : Axis V) (π : X → V) (k p : V) (o : Entry X K n m) := do
  let r ← snd o
  let b ← ref r.regular
  test b (fun _ => do let e ← fst o;label a π k p e) (fun _ => ref none)

def read (a : Axis V) (π : X → V) (k p : V) (o : Entry X K n m) := do
  let i ← flag a π k p o
  let r ← snd o
  let j ← ref r.root
  let y ← ref r.coeff
  let g ← ref r.jump
  let u ← Pulse.join i j.val
  let v ← Pulse.join y g
  ref (Resin.Note.mk u.1 u.2 v.1 v.2)

variable {w : Axis V}
theorem label_val : (label w π k p e).val = address π k p e := by
  cases e with
  | inl => rfl
  | inr z =>
    simp only [label,Pulse.view,Sum.elim_inr,bind_val,test_val,either_val,equal,Pulse.read,
      ref_val,decide_eq_true_eq,address]

theorem label_le : (label w π k p e).time ≤ 25 := by
  cases e <;> simp only [label,Pulse.view,Sum.elim_inl,Sum.elim_inr,bind_time,test_time,
    equal,Pulse.read,either,ref_time,ite_self] <;> decide

theorem flag_val : (flag w π k p o).val = target π k p o := by
  simp only [flag,bind_val,snd,fst,ref_val,test_val,label_val,target]

theorem flag_le : (flag w π k p o).time ≤ 40 := by
  simp only [flag,bind_time,bind_val,snd,fst,ref_time,test_time]
  have := label_le (e:=o.1) (w:=w) (π:=π) (k:=k) (p:=p)
  split <;> omega

theorem read_val : (read w π k p o).val = note π k p o := by
  rw [read,bind_val,flag_val];rfl

theorem read_le : (read w π k p o).time ≤ 70 := by
  simp only [read,bind_time,ref_time,Pulse.join,snd]
  have := flag_le (o:=o) (w:=w) (π:=π) (k:=k) (p:=p)
  omega
end Code


end
end FastLDMI.Fen
