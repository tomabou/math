import FastLDMI.Window.Layering.Bottom

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
variable {β : MM.Bank} {hb : 0 < b} {next : Runner V K} {fee N₀ : ℕ}
  {ε α : ℝ} {u : Out V K} {ans : Result (Out V K)}
variable [DecidableEq K]

def Runs (v : Axis V) (P : Book V K) (Y : Tier.Bin V K) (E : Finset V)
    (n b d fee : ℕ) (runner : Runner V K) :=
  ∀ t refs, Input v P Y E refs n b d t → Done v P Y E refs n b d fee t (runner t refs)

def Walks (v : Axis V) (P : Book V K) (Y : Tier.Bin V K) (E : Finset V) (roots : List V)
    (n b d fee : ℕ) (runner : Runner V K) :=
  ∀ t refs, Seed v P Y E roots refs n b d t →
    Pass v P Y E roots refs n b d fee t (runner t refs)

theorem switch_ok (cfg : Batched.Batch β ε α N₀ v.len b)
    (next_ok : Runs v P Y E n b d (Queue.cost α ε N₀) next) :
    Walks v P Y E [] n b d (Queue.cost α ε N₀) (switch v β cfg.pos next) := by
  intro t refs q
  let o := shift v β cfg.pos t
  have h : Shifted false t.low.m v.len b (Queue.cost α ε N₀) t o := shift_ok cfg q.busy
  have p : Input v P Y E refs n b d o.value := by
    refine ⟨⟨?_,?_,?_,q.start.nodup,?_,?_,?_⟩,?_,?_,?_⟩
    · rw [h.low]; exact q.start.skin
    · rw [h.main]; exact q.start.alt
    · rw [h.forms]; exact q.start.vacant
    · rw [h.low]; exact q.start.enough
    · rw [h.events]; exact q.start.capacity
    · rw [h.turns]; have := q.start.turns; omega
    · rw [h.low]; exact q.todo.closed
    · rw [h.low]; simpa [levels] using q.ready
    · rw [h.low]; exact h.still
  have j := next_ok o.value refs p
  obtain ⟨A,B,e⟩ := j.path
  refine ⟨⟨A,B,?_,?_,?_,e.capsule,e.alt,e.ordered,e.count,e.turns⟩,?_,j.still.busy _,?_⟩
  · rw [← h.low]; exact e.shape
  · rw [← h.forms]; exact e.saved
  · rw [← h.events]; exact e.link
  · intro i; simp only [levels,List.not_mem_nil,if_false]; exact j.deep _
  have w := j.cost
  unfold paid at *
  rw [h.low] at w
  change _ + (o.cost + (next o.value refs).cost + 15) ≤
    (next o.value refs).value.board.paid _ _ _ + _ + _
  have := h.cost
  omega

end Layering

end
end FastLDMI.Gliding
