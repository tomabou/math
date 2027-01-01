import FastLDMI.Fen.Rank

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


theorem pause_step :
    pause δ π β f F (P ++ [(e,r)]) x ↔
      pause δ π β f F P x ∧
        Hush (Atoll.val β f F (fill δ π x)) (record true (e,r)) := by
  simp only [pause,deck,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,hush_append]

namespace Base
include d₀
theorem shade (u : P.Sublist W) (v : pause δ π β f F P x) (z : ℤ) :
    pause δ π β f F P (Drift.shade q z x) := by
  intro y m
  obtain ⟨t,b⟩ := d₀.uniform y ((u.flatMap _).subset m)
  rw [Frame.shade (d:=d₀.toFrame) _ d₀.prices,←Atoll.dot_rows]
  exact quiet b (by rw [Atoll.dot_rows]; exact v _ m) z

include u₀

theorem issued (e : pause δ π β f F P x) :
    Printed C J β σ (TF.row f (fill δ π x)) :=
  (u₀.quiet (d₀.start x) (d₀.image.restrict _ (clean _ _ x)).2.on e).1

include v₀

theorem pass (y : pause δ π β f F (P ++ [(e,r)]) x) :
    cash δ π f x (σ.rep α).val = r.jump * cash δ π f x (τ.rep α).val := by
  obtain ⟨a,v⟩ := pause_step.mp y
  rw [cash,widen_at,widen_at]
  exact (advance (v₀:=v₀) (d₀.issued (u₀:=u₀) a)
    ((d₀.image.restrict _ (clean _ _ x)).2 e) (ξ:=Atoll.fresh F (fill δ π x)) v).2

include t₀ eq

theorem basic (y : pause δ π β f F P x) :
    pause δ π β f F (P ++ [(e,r)]) x ↔ x i = r.coeff * cash δ π f x (σ.rep α).val := by
  obtain ⟨m,_,v,_⟩ := d₀.located (eq:=eq) (t₀:=t₀)
  have t : b e := by rw [m];exact d₀.shown _
  rw [pause_step,and_iff_right y,cash,widen_at]
  have z := regular (v₀:=v₀) (ξ:=Atoll.fresh F (fill δ π x)) t v (d₀.issued (u₀:=u₀) y)
  have e' : Atoll.fresh F (fill δ π x) e = x i := by
    rw [m]; exact (Star.dot_unit _ _).trans (Frame.val (d:=d₀.toFrame) i)
  rw [e'] at z;exact z
end Base


end
end FastLDMI.Fen
