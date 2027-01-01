import FastLDMI.TS2.Output.Expand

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

def Star (P : Input V K) (D : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (d : Fin a → V) (y : State a K) : Prop :=
  ∃ X, Glue.Done P D h q L X ∧ Models d X y

def Plain (P : Input V K) (x : Bed V K) (L : Matrix V V K)
    (u : V ≃ Fin a) (y : State a K) : Prop :=
  Genuine.Open P All x L (snap u.symm u y)

theorem empty_tail {p : Queue a K → Prop} (r : More [] p Q) : p Q := by
  obtain ⟨Y,t,v⟩ := r
  rwa [t,List.append_nil]

theorem tree (g : Grid (inside C) d γ) (e : C.card = a)
    (r : More [] (Sequence.Valid o true E d γ P C h q L) Q) :
    Target o true E (Star P (inside C) h q L d) Q := by
  have v := empty_tail r
  obtain ⟨y,_,w,t⟩ := v.run _ (pending d _)
  exact ⟨v.mass.trans (Volume.tree e),y,⟨_,w,g.model y⟩,t⟩

theorem all_axes : inside (univ : Finset V) = All := by
  funext i; simp [inside,All]

theorem forest (s : Surface P (inside univ) x L)
    (r : More [] (Sequence.Forest o false E u.symm u P univ x L (sons univ x.m)) Q) :
    Target o false E (Plain P x L u) Q := by
  have v := empty_tail r
  have e : (univ : Finset V).card = a := by
    rw [card_univ,Fintype.card_congr u,Fintype.card_fin]
  have h : Clock.mass Q ≤ Volume.count a :=
    (v.mass.trans (Nat.le_add_right _ _)).trans (Volume.charge s e)
  obtain ⟨y,_,w,t⟩ := v.whole s (pending _ _)
  rw [all_axes] at w
  exact ⟨h,y,w,t⟩

end Program

end
end FastLDMI.TS2
