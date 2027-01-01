import FastLDMI.Window.Layering.Dispatch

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

structure Exposed (v : Axis V) (P : Book V K) (Y : Tier.Bin V K) (E : Finset V)
    (n b d fee : ℕ) (x : Store V K) (a : View V K) (A : Matrix V V K) : Prop where
  shape : Reshape P Y (· ∈ E) x a.tree A
  alt : Alt a.raw
  high : a.tree.B = remainder a.tree.m a.raw
  ordered : a.order.Perm v.indices
  deep : ∀ i, After n Y (· ∈ E) a.tree a.order a.raw i d
  capsule : ∀ F, (a.act F).Ensures (· = F * A⁻¹) (allowance v.len b fee)

theorem dispatch_ok (cfg : Batched.Batch β ε α N₀ v.len b)
    (q : Done v P Y E v.indices n b d (Queue.cost α ε N₀) d₀ ans)
    (w : d ≤ b*b) (m : d₀.stream.events = []) :
    let z := dispatch v β cfg.pos ans.value
    let c := Queue.cost α ε N₀
    (∃ A, Exposed v P Y E n b d c d₀.low z.value A) ∧
      ans.value.board.paid v.len b c + z.cost ≤ 300*((c+600)*(v.len+1)^2*b) := by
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
  have u : z.value.raw = t.board.stream.main := main'
  refine ⟨⟨A,?_,?_,?_,p.ordered,?_,?_⟩,?_⟩
  · rw [h]; exact p.shape
  · rw [u]; exact p.alt
  · rw [h,u]; rfl
  · rw [h,u]; exact q.deep
  · have b' := p.link
    rw [m, show Queue.forward (V:=V) (K:=K) [] = 1 by rfl, Matrix.mul_one] at b'
    intro F
    rw [b']
    exact combine_ok p.capsule act cfg.pos F
  have f : 1 ≤ (v.len+1)^2 := Nat.succ_le_of_lt (by positivity)
  have g := scale_unit v.len c cfg.pos
  change t.board.paid v.len b c + (a.cost+r.time+40) ≤ 300*((c+600)*(v.len+1)^2*b)
  change r.time ≤ _ at k
  change t.board.paid v.len b c + a.cost ≤ 128*(c+600)*(v.len+1)^2*b+25 at cost
  rw [show 128*(c+600)*(v.len+1)^2*b = 128*((c+600)*(v.len+1)^2*b) by ring] at cost
  omega

end Layering

end
end FastLDMI.Gliding
