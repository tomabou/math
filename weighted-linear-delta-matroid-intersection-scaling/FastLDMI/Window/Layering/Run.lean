import FastLDMI.Window.Layering.Walk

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

theorem layer_ok (cfg : Batched.Batch β ε α N₀ v.len b)
    (next_ok : Runs v P Y E n b d (Queue.cost α ε N₀) next) :
    Runs v P Y E n b (d+1) (Queue.cost α ε N₀) (layer v β cfg.pos Y.owner E next) := by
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
  obtain ⟨A,B,g⟩ := o.path
  refine ⟨⟨A,B,g.shift y⟩,?_,?_,?_⟩
  · change ∀ i, After _ _ _ s.value.high _ s.value.stream.main i _
    rw [y.high,y.main]
    exact after p.start.skin a p.closed g.shape o.deep
  · change Twin.Still true s.value.high.m _ _ s.value.stream
    rw [y.high]; exact y.still
  have x := o.cost
  have u := y.cost
  change r.cost ≤ _ at k
  change t.paid v.len b c + (r.cost+w.cost+s.cost+49) ≤
    s.value.paid v.len b c + 2*reserve v.len b t.low.m + budget v.len b c (d+1)
  unfold paid at x
  unfold budget at x ⊢
  rw [Nat.mul_add _ (d+1) 1,Nat.mul_one]
  omega

theorem run_ok (cfg : Batched.Batch β ε α N₀ v.len b) (P : Book V K) (Y : Tier.Bin V K)
    (E : Finset V) (n d : ℕ) :
    Runs v P Y E n b d (Queue.cost α ε N₀) (run v β cfg.pos Y.owner E d) := by
  induction d with
  | zero => rw [run]; exact fun _ _ => bottom_ok cfg
  | succ d ih => rw [run]; exact layer_ok cfg ih

end Layering

end
end FastLDMI.Gliding
