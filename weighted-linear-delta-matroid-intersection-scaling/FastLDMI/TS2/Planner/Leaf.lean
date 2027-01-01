import FastLDMI.TS2.Planner.Guard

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

def fresh (v : Ambient.Layout V) (γ : V → Fin a) (h : V) (e : Fin n → V) (j : Fin n)
    (Q : Queue a K) := do
  let idx ← Ambient.index v (Strip.fin n) e j
  let k ← read idx h
  let f ← Spoke.gather (Strip.fin n) e γ
  let m ← ref (Move.leaf f k)
  let u ← ref ([] : List (Clock.Row a K))
  let w ← join m u
  cons w Q

theorem fresh_ok (b : Good o mode E d γ D P) (y : ∀ i ∈ C, D i)
    (r : Leaf.Form P (inside C) h q L) (w : Span (inside C) e)
    (v : Ambient.Layout V) (j : Fin n) (Q : Queue a K) :
    (fresh v γ h e j Q).Ensures (More Q (Sequence.Valid o mode E d γ P C h q L))
      (80+9*v.len+40*n) := by
  unfold fresh
  apply Pulse.Ensures.then_le (Ambient.index_ok v (Strip.fin n) w.inj j) (m:=45+11*n)
  · rw [Strip.fin_len]; omega
  intro idx c
  have t : Leaf.Place (inside C) d e (γ ∘ e) (idx h) h := by
    refine ⟨w,?_,fun i => b.grid.right (y _ (w.mem i))⟩
    obtain ⟨i,u⟩ := w.fill h (root r)
    rw [←u,c]
  have g := Spoke.gather_ok (Strip.fin n) e γ
  apply Pulse.Ensures.mono
  · apply Pulse.after_time (n:=3) le_rfl
    apply Pulse.fixed g.1 g.2
    exact ⟨⟨_,rfl,Sequence.Valid.leaf b.live b.grid t r b.alt b.honest⟩,
      (show _ ≤ 14 from le_rfl)⟩
  rw [Strip.fin_len]
  omega

def items (v : Ambient.Layout V) (γ : V → Fin a) (h : V) (g : List V) (Q : Queue a K) := do
  let e ← vector g
  let b ← restrict g.length 0
  Pulse.cases b (fun _ => ref Q) fun j => fresh v γ h e j Q

theorem items_ok (b : Good o mode E d γ D P) (y : ∀ i ∈ C, D i)
    (r : Leaf.Form P (inside C) h q L) (l : g.Nodup) (u : g.toFinset = C)
    (v : Ambient.Layout V) (Q : Queue a K) :
    (items v γ h g Q).Ensures (More Q (Sequence.Valid o mode E d γ P C h q L))
      (100+60*v.len) := by
  have a₀ : 0 < g.length := by
    rw [←List.toFinset_card_of_nodup l,u]
    exact card_pos.mpr ⟨_,root r⟩
  have w := fresh_ok b y r (Slate.span l u) v ⟨0,a₀⟩ Q
  have z := Loom.length_le v l
  simp only [items,Pulse.Ensures,bind_val,bind_time,vector_val,vector_time,restrict_val,
    restrict_time,dif_pos a₀,Pulse.cases]
  exact ⟨w.1,by have := w.2;omega⟩

def sprout (v : Ambient.Layout V) (γ : V → Fin a) (C : Finset V) (h : V) (Q : Queue a K) := do
  let g ← Ambient.collect v C
  items v γ h g Q

theorem sprout_ok (b : Good o mode E d γ D P) (y : ∀ i ∈ C, D i)
    (r : Leaf.Form P (inside C) h q L) (v : Ambient.Layout V) (Q : Queue a K) :
    (sprout v γ C h Q).Ensures (More Q (Sequence.Valid o mode E d γ P C h q L))
      (200 + 100 * Fintype.card V) := by
  exact (Ambient.collected v C).then_le (by rw [Ambient.length_eq];omega)
    (fun _ u => items_ok b y r u.1 u.2 v Q)

end Planner

end
end FastLDMI.TS2
