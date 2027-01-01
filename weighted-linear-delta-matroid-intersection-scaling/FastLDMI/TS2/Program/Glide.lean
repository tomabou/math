import FastLDMI.TS2.Program.Driver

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

def ordinary (N : ℕ) (o : Local.Desk K) (v : Axis V) (u : V ≃ Fin a) (s : Store V K) :=
  execute o false N (roots v u s) (expand v u)

theorem ordinary_ok (p : 0 < N) (b : 0 < a) (h : a ≤ 12*N)
    (k : Rates.Budget o false N a E T) (v : Axis V) (u : V ≃ Fin a)
    (r : Alt P.mat) (i : Honest P) (z : Arbor.Forest P All s L) :
    (ordinary N o v u s).Ensures
      (fun q => ∃ X, Genuine.Open P All s.toBed L X ∧ q = (X.grade,X.output))
      (Rates.full N a a E T) := by
  unfold ordinary
  have m : Fintype.card V ≤ a := by rw [Fintype.card_congr u,Fintype.card_fin]
  apply Pulse.Ensures.mono
  · apply execute_ok p b h k (roots_ok k.local_ok r i z v u)
    intro y t
    exact ⟨⟨_,t,expand_val v u y⟩,expand_time v u y⟩
  exact (Nat.le_add_left _ 100).trans (cost_le b h k m)

def finish (P : Input V K) (D : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (d : Fin a → V) (u : Record (Fin a) K) := ∃ X, X.read d = u ∧ Glue.Done P D h q L X

def weighted (b : Ambient.Layout V) (N : ℕ) (o : Local.Desk K) (h : V) (k : Fin a)
    (t : Twig V K) (d : Fin a → V) :=
  execute o true N (single b h k t d) record

theorem weighted_ok (b : Ambient.Layout V) (p : 0 < N) (n : a ≤ N) (y : Rates.Budget o true N a E T)
    (r : Alt P.mat) (i : Honest P) (z : Real P D h q L t)
    (u : Span D d) (k : Fin a) :
    (weighted b N o h k t d).Ensures (finish P D h q L d)
      (cost N (Fintype.card V) a E T) := by
  apply execute_ok p (Fin.pos k) (by omega) y (single_ok y.local_ok r i z u _ k)
  rintro y ⟨X,f,w⟩
  exact (record_ok w).post (fun _ a₀ => ⟨X,a₀.symm,f⟩)

end Program

end
end FastLDMI.TS2
