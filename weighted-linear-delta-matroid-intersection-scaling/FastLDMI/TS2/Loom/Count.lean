import FastLDMI.TS2.Loom.Selection

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Loom
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Physical Small Isle Compress
open Pulse (ref read put tab collect vector bind_val bind_time ref_val ref_time tab_val tab_le
  vector_val vector_time restrict restrict_time restrict_val)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {C : Finset V} {h j : V} {a n m : ℕ} {d : Fin a → V} {γ : V → Fin a}
    {e : Fin n → V} {idx : V → Fin n} {b k : Fin n}
    {mark : Fin n → Fin a} {hub : Fin n → Fin n} {l : List (Fin n)}
    {v : Ambient.Layout V} {g : List V}

theorem Selected.card (s : Selected d e x C h mark hub b k) :
    (Rim (labels hub) b).card + (Small.part C x.m (e b)).card = C.card+1 := by
  have y : Rim (labels hub) b = insert b (univ.filter (fun i => hub i ≠ b)) := by
    ext i; simp [mem_rim,labels,or_comm]
  have t : b ∉ univ.filter (fun i => hub i ≠ b) := by simp [s.fixed]
  rw [y,card_insert_of_notMem t,←s.part,card_image_of_injective _ s.span.inj]
  have v := card_filter_add_card_filter_not (s:=univ) (fun i => hub i = b)
  rw [card_univ,Spoke.card s.span] at v
  change (univ.filter fun i => hub i = b).card + (univ.filter fun i => hub i ≠ b).card =
    C.card at v
  omega

def built (mark : Fin n → Fin a) (hub : Fin n → Fin n) (b k : Fin n)
    (rim : Fin m → Fin n) (r : Fin m) : Proposal a :=
  ⟨n,m,⟨mark,hub,b,k,rim,r⟩⟩

theorem Selected.verified (s : Selected d e x C h mark hub b k)
    (w : Chip.Dense (labels hub) b l.get) (r : Fin l.length) :
    Verified d C x h (built mark hub b k l.get r) := by
  refine ⟨e,s.span,⟨s.root,s.table,s.split,s.fixed,w⟩,s.top,?_⟩
  have t := s.card
  rw [← w.2,card_image_of_injective _ w.1,card_univ,Fintype.card_fin] at t
  exact t

theorem present (w : Chip.Dense (labels hub) b l.get) : 0 < l.length := by
  obtain ⟨j,_⟩ := w.mem.mp (mem_rim.mpr (Or.inr rfl))
  exact (Nat.zero_le j.val).trans_lt j.isLt

end
end FastLDMI.TS2.Loom
