import FastLDMI.Window.Layering.Cross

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

theorem walk_ok (cfg : Batched.Batch β ε α N₀ v.len b)
    (next_ok : Runs v P Y E n b d (Queue.cost α ε N₀) next) (roots : List V) :
    Walks v P Y E roots n b d (Queue.cost α ε N₀) (walk v β cfg.pos next roots) := by
  induction roots with
  | nil => rw [walk]; exact switch_ok cfg next_ok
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
      exact cross_ok q u ih

theorem Path.shift {z : Result (Board V K)} (a : Path v P Y E refs b d fee d₀ u A B)
    (w : Shifted true u.board.high.m v.len b fee u.board z) :
    Path v P Y E refs b (d+1) fee d₀ ⟨z.value,u.order,u.act⟩ A B := by
  refine ⟨?_,?_,?_,a.capsule,?_,a.ordered,?_,?_⟩
  · change Reshape _ _ _ _ z.value.high _
    rw [w.high]; exact a.shape
  · change Saved _ _ _ z.value.stream.forms
    rw [w.forms]; exact a.saved
  · change _ = Queue.forward z.value.stream.events * _
    rw [w.events]; exact a.link
  · change Alt z.value.stream.main
    rw [w.main]; exact a.alt
  · change z.value.stream.events.length ≤ _
    rw [w.events]; exact a.count
  exact w.turns.trans (congrArg (·+1) a.turns)

end Layering

end
end FastLDMI.Gliding
