import FastLDMI.Cay.Limit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Cay
open Fen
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

variable {Z : Footer (Fin m) K}
variable {R Y : Page X K n m}

variable {d₁ : Seal s q ι π δ L β f F W Q C J U b Z}
    {pos : Reef.all true C W Z = R ++ g :: Y}
    {mark : name π k p W g = some i}
    {D : List (Jet.Rod V K)}
    {wd : Resin.Ready (data s q ι π δ L β f F W c) (drops π k p W) D}


namespace Code
open Pulse

def check (o : Resin.Note V K) (m : V → Bool) := do
  let j ← ref o.arm
  Pulse.cases j (fun _ => ref m) (fun i => Pulse.put m i true)

def mask (d : Axis V) (Z : List (Resin.Note V K)) := do
  let m ← tab d (fun _ => ref false)
  Pulse.roll Z ref m check

variable {w : Axis V}

theorem check_le (t : Resin.Note V K) (m : V → Bool) : (check t m).time ≤ 10 := by
  simp only [check,bind_time,ref_time,ref_val]
  cases t.arm <;> simp [Pulse.cases,Pulse.put]

theorem mask_val (i : V) (Z : List (Resin.Note V K)) :
    (mask w Z).val i ↔ Resin.Has Z i := by
  induction Z with
  | nil => simp [mask,roll,tab_val]
  | cons t Z ih =>
    simp only [mask,bind_val,roll,check,ref_val] at ih ⊢
    rw [Resin.at_head]
    cases h : t.arm with
    | none => simpa [Pulse.cases] using ih
    | some j =>
      by_cases a : i = j
      · subst i;simp [Pulse.cases,Pulse.put]
      simpa [Pulse.cases,Pulse.put,Function.update_of_ne a,Ne.symm a] using ih

theorem mask_le (Z : List (Resin.Note V K)) :
    (mask w Z).time ≤ 8 + 5*w.len+17*Z.length := by
  have h := tab_le (p:=fun _ => Pulse.ref false) w (n:=1) (by simp)
  rw [mask,bind_time]
  have b := Pulse.roll_le Z (p:=ref) (tab w fun _ => ref false).val check
    (n:=1) (by simp) check_le
  omega

def badge (w : Axis V) (π : X → V) (k p : V) (W : List (Entry X K n m)) := do
  let y ← Fen.Code.marks w π k p W
  mask w y

theorem badge_val : (badge w π k p W).val = busy π k p W := by
  rw [badge,bind_val,Fen.Code.marks_val]
  exact funext fun i => Bool.eq_iff_iff.mpr ((mask_val _ _).trans is_busy.symm)

theorem badge_le : (badge w π k p W).time ≤ 12 + 5*w.len + 98*W.length := by
  rw [badge,bind_time,Fen.Code.marks_val]
  have := Fen.Code.marks_le (w:=w) (W:=W) (k:=k) (p:=p) (π:=π)
  have h := mask_le (w:=w) (drops π k p W)
  rw [show (drops π k p W).length = W.length by simp [drops]] at h
  omega
end Code


end
end FastLDMI.Cay
