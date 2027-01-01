import FastLDMI.TS2.Sequence.Setup

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Sequence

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

theorem Forest.merge (g : Grid D d γ) (b : ∀ i ∈ C, D i) (f : i ∉ S)
    (w : Valid o mode E d γ P (part C x.m i) i x.q L Q)
    (r : Forest o mode E d γ P C x L S R) :
    Forest o mode E d γ P C x L (insert i S) (Q++R) := by
  constructor
  · rw [Clock.mass_append,Ledger.total,sum_insert f]
    exact Nat.add_le_add w.mass r.mass
  intro z u
  have a : ∀ j, inside (part C x.m i) j → across C x.m (insert i S) j := by
    intro j t
    obtain ⟨v,k⟩ := mem_part.mp t
    exact ⟨v,mem_insert.mpr (.inl k)⟩
  have c : ∀ j, across C x.m S j → across C x.m (insert i S) j :=
    fun _ t => ⟨t.1,mem_insert.mpr (.inr t.2)⟩
  have dis : ∀ j, across C x.m S j → ¬inside (part C x.m i) j :=
    fun _ t l => f ((mem_part.mp l).2 ▸ t.2)
  obtain ⟨y,k,v,t⟩ := w.run z (u.sub a)
  obtain ⟨y',k',v',t'⟩ := r.run y ((u.sub c).kept k dis)
  refine ⟨y',(k.enlarge a).trans (k'.enlarge c),?_,Moves.append t t'⟩
  intro j m
  rcases mem_insert.mp m with rfl|m
  · exact k'.solved g (fun _ p => b _ (mem_part.mp p).1) (fun j p e => dis j e p) v
  exact v' _ m

theorem Forest.whole (b : Surface P (inside C) x L)
    (w : Forest o mode E d γ P C x L (sons C x.m) Q) (u : Leaf.Pending d (inside C) z) :
    ∃ y, Kept d (inside C) z y ∧ Ready mode P (inside C) x L (snap d γ y) ∧
      Run o mode E Q z y := by
  obtain ⟨y,k,v,t⟩ := w.run z (u.sub fun _ p => p.1)
  refine ⟨y,k.enlarge (fun _ p => p.1),?_,t⟩
  intro i a
  rw [←part_def]
  exact v _ (Small.source b a)

end Sequence

end
end FastLDMI.TS2
