import FastLDMI.TS2.Planner.Child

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

theorem prepend {f : V → Queue a K → Pulse (Queue a K)}
    {F G H : Queue a K → Prop}
    (r : (roll g ref Q f).Ensures (More Q F) n)
    (s : ∀ W, (f i W).Ensures (More W G) m)
    (u : ∀ Y Z, G Y → F Z → H (Y++Z)) :
    (roll (i::g) ref Q f).Ensures (More Q H) (7+n+m) := by
  have t := s (roll g ref Q f).val
  constructor
  · obtain ⟨Z,h,b⟩ := r.1
    obtain ⟨Y,w,c⟩ := t.1
    refine ⟨_,?_,u Y Z c b⟩
    rw [roll]
    dsimp only [ref_val]
    exact w.trans (by rw [h,List.append_assoc])
  rw [roll]
  dsimp only [ref_val,ref_time]
  have := r.2
  have := t.2
  omega

theorem gather_ok (b : Good o mode E d γ D P) (t : Correct o mode E d γ D P fuel emit)
    (y : ∀ i ∈ C, D i) (u : Below P C x L c)
    (w : ∀ i, (part C x.m i).card ≤ fuel)
    (nd : g.Nodup) (a₀ : g.toFinset ⊆ sons C x.m)
    (v : Ambient.Layout V) (Q : Queue a K) :
    (roll g ref Q (visit v emit C x.m c)).Ensures
      (More Q (Sequence.Forest o mode E d γ P C x L g.toFinset))
      (3+rate V*Ledger.charge C x.m g.toFinset) := by
  induction g with
  | nil => exact ⟨⟨[],rfl,Sequence.Forest.empty⟩,Nat.le_add_right ..⟩
  | cons i g ih =>
    obtain ⟨r,f⟩ := List.nodup_cons.mp nd
    have p : i ∉ g.toFinset := by simpa
    rw [List.toFinset_cons] at a₀ ⊢
    obtain ⟨j,k⟩ := insert_subset_iff.mp a₀
    have z := prepend (ih f k) (visit_ok t y u j (w i) v)
      (fun _ _ a₁ a₂ => Sequence.Forest.merge b.grid y p a₁ a₂)
    exact z.mono (by rw [Ledger.charge_cons _ _ p,mul_add (rate V),mul_add (rate V),mul_one];unfold rate;omega)

def children (v : Ambient.Layout V) (emit : Maker V K a) (C : Finset V) (x : Bed V K)
    (c : V → Twig V K) (Q : Queue a K) := do
  let f ← ref x.m
  let g ← Ambient.children v C f
  roll g ref Q (visit v emit C f c)

theorem children_ok (b : Good o mode E d γ D P) (t : Correct o mode E d γ D P fuel emit)
    (y : ∀ i ∈ C, D i) (u : Below P C x L c)
    (w : ∀ i, (part C x.m i).card ≤ fuel) (v : Ambient.Layout V) (Q : Queue a K) :
    (children v emit C x c Q).Ensures
      (More Q (Sequence.Forest o mode E d γ P C x L (sons C x.m)))
      (100*(Fintype.card V+1)+rate V*Ledger.charge C x.m (sons C x.m)) := by
  obtain ⟨⟨nd,h⟩,j⟩ := Ambient.children_ok v C x.m
  have r := gather_ok b t y u w nd h.subset v Q
  rw [h] at r
  unfold children
  apply Pulse.Ensures.mono
  · apply Pulse.local_read
    apply Pulse.after_time j
    exact r
  rw [Ambient.length_eq]; omega

end Planner

end
end FastLDMI.TS2
