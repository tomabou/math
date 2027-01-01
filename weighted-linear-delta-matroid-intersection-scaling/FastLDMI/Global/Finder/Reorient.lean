import FastLDMI.Global.Finder.Durable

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

theorem bottom_durable (cfg : Batched.Batch β ε α N₀ v.len b)
    :
    Durable v P Y E n b 0 (bottom v β cfg.pos) := by
  intro d₀ refs q i
  let z := Twin.stop v β cfg.pos d₀.stream
  let a := Twin.start v z.value.main z.value.forms
  let t : Board V K := ⟨d₀.info,a.value⟩
  obtain ⟨p,r,w,g⟩ := Twin.stop_ok q.still cfg q.start.turns
    (by have := q.start.capacity; omega)
  obtain ⟨s,e,j,k,h,-,u⟩ := Twin.start_ok v true d₀.low.m cfg.pos
    z.value.main z.value.forms (Queue.cost α ε N₀)
  have m : t.stream.main = d₀.stream.main := j.trans p
  have o : t.stream.forms = d₀.stream.forms := k.trans r
  have a' : t.high = d₀.low := by
    change t.info.mask t.stream.main = _
    rw [m]
    exact congrArg d₀.info.atB (between_mask q.start.skin.bare)
  change Loss 0 (path univ d₀.low i) (path univ t.high i)
  rw [a']
  exact Loss.refl _

theorem layer_durable (cfg : Batched.Batch β ε α N₀ v.len b)
    (next_ok : Runs v P Y E n b d (Queue.cost α ε N₀) next)
    (dur : Durable v P Y E n b d next) :
    Durable v P Y E n b (d+1) (layer v β cfg.pos Y.owner E next) := by
  intro t refs p
  let r := schedule v Y.owner t.info E
  let w := walk v β cfg.pos next r.value t refs
  let s := shift v β cfg.pos w.value.board
  let c := Queue.cost α ε N₀
  obtain ⟨a,j,k⟩ := schedule_ok v Y t.low E
  have q : Seed v P Y E r.value refs n b d t :=
    ⟨p.start,⟨j,fun i => (a i).mp,p.closed⟩,before p.start.skin a p.closed p.ready,p.still.busy _⟩
  have o : Pass v P Y E r.value refs n b d c t w :=
    walk_ok cfg next_ok r.value t refs q
  have y : Shifted true w.value.board.high.m v.len b c w.value.board s := shift_ok cfg o.busy
  intro i
  change Loss ↑(d+1) (path univ t.low i) (path univ s.value.high i)
  rw [y.high]
  exact (walk_durable cfg next_ok dur r.value t refs q i).mono
    (by unfold levels; split <;> omega)

theorem run_durable (cfg : Batched.Batch β ε α N₀ v.len b) (P : Book V K) (Y : Tier.Bin V K)
    (E : Finset V) (n d : ℕ) :
    Durable v P Y E n b d (run v β cfg.pos Y.owner E d) := by
  induction d with
  | zero => rw [run]; exact bottom_durable cfg
  | succ d ih => rw [run]; exact layer_durable cfg (run_ok cfg P Y E n d) ih


end Layering

end
end FastLDMI.Gliding
