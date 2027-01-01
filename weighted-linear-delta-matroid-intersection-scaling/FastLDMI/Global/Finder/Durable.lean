import FastLDMI.Global.Finder.Rejoin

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

open Global.Finder.Path (path Loss stitch alongside)
theorem switch_durable (cfg : Batched.Batch β ε α N₀ v.len b)
    (next_ok : Durable v P Y E n b d next) :
    Crossing v P Y E [] n b d (switch v β cfg.pos next) := by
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
  intro i
  have j := next_ok o.value refs p i
  rw [h.low] at j
  simpa only [levels,List.not_mem_nil,if_false] using j

theorem walk_durable (cfg : Batched.Batch β ε α N₀ v.len b)
    (next_ok : Runs v P Y E n b d (Queue.cost α ε N₀) next)
    (dur : Durable v P Y E n b d next) (roots : List V) :
    Crossing v P Y E roots n b d (walk v β cfg.pos next roots) := by
  induction roots with
  | nil => rw [walk]; exact switch_durable cfg dur
  | cons h tail ih =>
    intro t refs q
    obtain ⟨l,f,o,u⟩ := (q.todo.ample h List.mem_cons_self).gate q.start.skin
    cases refs with
    | nil =>
      have y := le_trans (geometry u.peel).spare q.start.enough
      exact False.elim (Nat.not_succ_le_zero _ y)
    | cons r refs =>
      have a : t.info.nodes h = .fork l f o.toBed o.nodes := u.fork
      rw [walk]
      simp only [a]
      obtain ⟨s,y⟩ := enter_ok u q (Queue.cost α ε N₀)
      dsimp only [cross]
      rw [s]
      exact y.recover q (walk_ok cfg next_ok tail _ _ y.seed) (ih _ _ y.seed)


end Layering

end
end FastLDMI.Gliding
