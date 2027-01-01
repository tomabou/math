import FastLDMI.Fen.Witness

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


theorem snoc (h : Log C J α β A b ω P σ l) (v : Stamp C J α β σ (A e) (b e) r τ a) :
    Log C J α β A b ω (P ++ [(e,r)]) τ (l+a) := by
  induction h with
  | nil =>
    rw [zero_add]
    simpa using (Log.cons v (.nil v.valid))
  | cons w _ ih =>
    rw [List.cons_append,Nat.add_assoc]
    exact .cons w (ih v)

namespace Base
include d₀

include u₀ eq v₀ in
theorem link (k p : V) :
    Resin.Link (data s q ι π δ L β f F W c)
      (pause δ π β f F P) (pause δ π β f F (P ++ [(e,r)]))
      (note π k p (e,r)) (σ.rep α).val (τ.rep α).val := by
  refine ⟨congrArg Fin.val (root (v₀:=v₀)),fun x v => (pause_step.mp v).1,
    fun x v => d₀.pass (u₀:=u₀) (v₀:=v₀) v,?_⟩
  intro i h
  obtain ⟨y,z⟩ := d₀.timing (eq:=eq) (t₀:=h) c
  refine ⟨y,z,fun _ n => d₀.basic (eq:=eq) (u₀:=u₀) (v₀:=v₀) (t₀:=h) n,?_,?_⟩
  · intro j
    rw [Resin.alive,←z]
    exact d₀.live (eq:=eq) (u₀:=u₀) (v₀:=v₀) (t₀:=h) j
  intro x v
  exact d₀.shade (by rw [eq];exact List.Sublist.append (.refl _) (List.singleton_sublist.mpr (by simp))) v _
end Base


end
end FastLDMI.Fen
