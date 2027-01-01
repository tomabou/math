import FastLDMI.Global.Finder.Reorient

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

theorem dispatch_value (cfg : Batched.Batch β ε α N₀ v.len b)
    (q : Done v P Y E v.indices n b d (Queue.cost α ε N₀) d₀ ans)
    (w : d ≤ b*b) (m : d₀.stream.events = []) :
    let z := dispatch v β cfg.pos ans.value
    z.value.tree = ans.value.board.high := by
  obtain ⟨A,B,p⟩ := q.path
  let t := ans.value
  let a := Twin.stop v β cfg.pos t.board.stream
  let r := Tables.external v t.board.info.m a.value.main
  let c := Queue.cost α ε N₀
  let z := dispatch v β cfg.pos t
  obtain ⟨main,-,cost,act⟩ := Twin.stop_ok q.still cfg (p.turns.le.trans w)
    (by have hh : t.board.stream.events.length ≤ v.len := p.count
        exact hh.trans (by omega))
  obtain ⟨e,k⟩ := Tables.external_ok v t.board.info.m a.value.main
  have main' : a.value.main = t.board.stream.main := main
  have h : z.value.tree = t.board.high := by
    change t.board.info.atB r.val = _
    rw [show r.val = _ from e,main']
    rfl
  exact h

theorem orient_durable (cfg : Batched.Batch β ε α N₀ v.len b) (t : Tier.Cache P Y All x L)
    (p : Closed x.m (· ∈ E)) (q : ∀ i, Before n Y (· ∈ E) x i d) (m : d ≤ b*b) :
    let z := orient v β cfg.pos Y.owner E d x
    ∀ i, Loss d (path univ x i) (path univ z.value.tree i) := by
  let y := load v x
  let w := run v β cfg.pos Y.owner E d y.value v.indices
  let z := dispatch v β cfg.pos w.value
  let c := Queue.cost α ε N₀
  let u := (c+600)*(v.len+1)^2*b
  have alt : Alt x.B := ⟨fun i => t.diag i trivial, fun i j => t.skew i j trivial trivial⟩
  obtain ⟨h,e,j,a⟩ := load_ok v cfg.pos c (Skin.init t) alt p q m
  have s : Done v P Y E v.indices n b d c y.value w := run_ok cfg P Y E n d _ _ j
  have r := dispatch_value cfg s m e
  dsimp only
  intro i
  change Loss d (path univ x i) (path univ z.value.tree i)
  rw [r]
  have k := run_durable cfg P Y E n d _ _ j i
  rwa [h] at k

end Layering

end
end FastLDMI.Gliding
