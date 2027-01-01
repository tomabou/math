import FastLDMI.Fen.Pass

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


namespace Base
include d₀

theorem join (k p : V) (y : W = P ++ T)
    (u : Log C J α β A b (Reef.init β U) P σ l) (w : Log C J α β A b σ T τ a) :
    Resin.Trail (data s q ι π δ L β f F W c) (pause δ π β f F P)
      (σ.rep α).val (drops π k p T) := by
  induction w generalizing P l with
  | nil => exact .nil
  | @cons σ e r τ a T ω m v w ih =>
    apply Resin.Trail.cons (d₀.link (eq:=y) (u₀:=u) (v₀:=v) k p)
    · exact ih (by simpa only [List.append_assoc,List.singleton_append] using y) (snoc u v)
    exact fun i h j t => d₀.before (eq:=y) (t₀:=h) j t

theorem trail (k p : V) (w : Log C J α β A b (Reef.init β U) W τ a) :
    Resin.Trail (data s q ι π δ L β f F W c) (pause δ π β f F [])
      α.val (drops π k p W) :=
  d₀.join k p (List.nil_append _).symm (.nil w.valid.1) w

theorem ready (k p : V) (w : Log C J α β A b (Reef.init β U) W τ a)
    (m : ∀ j, colored q (c j) (roots ι f j)) :
    Resin.Ready (data s q ι π δ L β f F W c) (drops π k p W)
      (Resin.rods (drops π k p W) (Resin.zero K)) :=
  (d₀.trail (c:=c) k p w).ready (c:=tint (d:=d₀.toFrame) m)
end Base


end
end FastLDMI.Fen
