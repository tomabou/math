import FastLDMI.TS2.Program.First

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Program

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

variable {ρ : Fin n → Fin a} {k : Fin a}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (fill fill_val fill_time cell cell_val cell_time mask mask_val mask_le)
open Compress
variable {t : Twig V K} {s : Store V K} {v : Axis V}
    {N T w : ℕ} {u : V ≃ Fin a}

open Output Planner
variable {b : Ambient.Layout V}

def single (b : Ambient.Layout V) (h : V) (k : Fin a) (t : Twig V K)
    (d : Fin a → V) := do
  let γ ← Ambient.index b (Strip.fin a) d k
  first b d γ h t

theorem single_ok (l : o.Valid true a E) (p : Alt P.mat) (i : Honest P)
    (z : Real P D h q L t) (u : Span D d) (b : Ambient.Layout V) (k : Fin a) :
    (single b h k t d).Ensures (Target o true E (Star P D h q L d))
      (Volume.plan (Fintype.card V) a) := by
  unfold single
  apply Pulse.Ensures.then_le (Ambient.index_ok b (Strip.fin a) u.inj k)
    (m:=30*(Fintype.card V+1)+rate V*Volume.count a)
  · rw [Ambient.length_eq,Strip.fin_len]
    have g := Fintype.card_le_of_injective d u.inj
    rw [Fintype.card_fin] at g
    apply le_trans _ (price ..)
    unfold rate;omega
  intro γ s
  exact first_ok ⟨l,⟨u,s⟩,p,i⟩ z b

end Program

end
end FastLDMI.TS2
