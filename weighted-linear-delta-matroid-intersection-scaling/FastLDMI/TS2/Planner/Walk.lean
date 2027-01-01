import FastLDMI.TS2.Planner.Dispatch
import FastLDMI.TS2.Planner.Join

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Planner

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

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (collect vector restrict vector_time vector_val restrict_val restrict_time cons join)
open Compress
variable {t : Twig V K} {c : V → Twig V K} {fuel : ℕ} {v : Ambient.Layout V} {g : List V}
variable {emit : Maker V K a}

def branch (v : Ambient.Layout V) (emit : Maker V K a) (d : Fin a → V) (γ : V → Fin a)
    (C : Finset V) (h : V) (x : Bed V K) (φ : V → K)
    (c : V → Twig V K) (Q : Queue a K) := do
  let r ← Loom.code.prepare V K a v d γ C x h
  Pulse.cases r (fun _ => ref Q) (link v emit d C x h φ c Q)

theorem branch_ok (b : Good o mode E d γ D P) (t : Correct o mode E d γ D P fuel emit)
    (y : ∀ i ∈ C, D i) (a₀ : C.card ≤ fuel+1)
    (j : Arbor.Branch P (inside C) h q M l φ x L) (u : Below P C x L c)
    (v : Ambient.Layout V) (Q : Queue a K) :
    ∃ n, (branch v emit d γ C h x φ c Q).Ensures (More Q (Sequence.Valid o mode E d γ P C h q M))
      n ∧ 40 + n ≤ rate V * Ledger.cost C := by
  obtain ⟨⟨r,w,s⟩,k⟩ := Loom.valid V K a v b.grid.left
    (fun _ h => b.grid.right (y _ h)) j.low j.center
  refine ⟨_,?_,room b j s⟩
  unfold branch
  apply Pulse.fixed w k
  have m := link_ok b t y a₀ j u v Q s
  exact ⟨m.1,Nat.add_le_add_left m.2 _⟩

def walk (v : Ambient.Layout V) (emit : Maker V K a) (d : Fin a → V) (γ : V → Fin a) :
    Maker V K a := fun C h t Q =>
  dispatch t (fun _ => sprout v γ C h Q) fun x φ c => branch v emit d γ C h x φ c Q

theorem leaf_room (r : Leaf.Form P (inside C) h q L) :
    40 + (200 + 100 * Fintype.card V) ≤ rate V * Ledger.cost C := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Ledger.leaf (card_pos.mpr ⟨_,root r⟩)))
  unfold rate
  omega

set_option maxHeartbeats 55000 in
theorem walk_ok (b : Good o mode E d γ D P) (t : Correct o mode E d γ D P fuel emit)
    (y : ∀ i ∈ C, D i) (a₀ : C.card ≤ fuel+1)
    {node : Twig V K} (j : Real P (inside C) h q L node)
    (v : Ambient.Layout V) (Q : Queue a K) :
    ∃ n, (walk v emit d γ C h node Q).Ensures (More Q (Sequence.Valid o mode E d γ P C h q L)) n ∧
      10 + n ≤ rate V * Ledger.cost C := by
  cases j with
  | point r =>
    have s : Leaf.Form P (inside C) h q L := .point r
    have k := sprout_ok b y s v Q
    exact ⟨_,dispatch_point k,(by have := leaf_room s;omega)⟩
  | pair r =>
    have s : Leaf.Form P (inside C) h q L := .pair r
    have k := sprout_ok b y s v Q
    exact ⟨_,dispatch_pair k,(by have := leaf_room s;omega)⟩
  | fork r u =>
    obtain ⟨n,k,e⟩ := branch_ok b t y a₀ r u v Q
    exact ⟨_,dispatch_fork k,by omega⟩

end Planner

end
end FastLDMI.TS2
