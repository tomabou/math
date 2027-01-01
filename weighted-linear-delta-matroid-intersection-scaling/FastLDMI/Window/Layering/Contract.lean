import FastLDMI.Window.Layering.Runner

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
  {d₀ d₁ : Board V K} {order order' refs roots : List V}variable {β : MM.Bank} {hb : 0 < b} {next : Runner V K} {fee N₀ : ℕ}
  {ε α : ℝ} {u : Out V K} {ans : Result (Out V K)}

def budget (n b fee d : ℕ) :=
  512*(fee+600)*(n+1)^2*b + 500*(n+1)*(d+1)

def replay (n b fee : ℕ) := 4+32*(fee+600)*(n+1)^2*b

def paid (n b fee k : ℕ) (d₀ : Board V K) (o : Result (Out V K)) :=
  d₀.paid n b fee + o.cost ≤
    o.value.board.paid n b fee + 2*reserve n b d₀.low.m + k

/-- A reference per pending fork. No injection choices are made at
execution time: the first free reference is always consumed. -/
structure Start (v : Axis V) (P : Book V K) (Y : Tier.Bin V K)
    (refs : List V) (b d : ℕ) (t : Board V K) : Prop where
  skin : Skin P Y t.low
  alt : Alt t.stream.main
  vacant : Vacant refs t.stream.forms
  nodup : refs.Nodup
  enough : Crown.spare univ t.low.m ≤ refs.length
  capacity : t.stream.events.length + refs.length ≤ v.len
  turns : t.stream.turns b + d ≤ b*b

structure Input (v : Axis V) (P : Book V K) (Y : Tier.Bin V K)
    (E : Finset V) (refs : List V) (n b d : ℕ) (t : Board V K) : Prop where
  start : Start v P Y refs b d t
  closed : Closed t.low.m (· ∈ E)
  ready : ∀ i, Before n Y (· ∈ E) t.low i d
  still : Twin.Still false t.low.m v.len b t.stream

structure Seed (v : Axis V) (P : Book V K) (Y : Tier.Bin V K)
    (E : Finset V) (roots refs : List V) (n b d : ℕ) (t : Board V K) : Prop where
  start : Start v P Y refs b (d+1) t
  todo : Work Y (· ∈ E) t.low roots
  ready : ∀ i, Before n Y (· ∈ E) t.low i (levels t.low.m roots d i)
  busy : Twin.Busy false t.low.m (Due t.low.m roots) v.len b t.stream

structure Path (v : Axis V) (P : Book V K) (Y : Tier.Bin V K)
    (E : Finset V) (refs : List V) (b d fee : ℕ) (t : Board V K)
    (o : Out V K) (A B : Matrix V V K) : Prop where
  shape : Reshape P Y (· ∈ E) t.low o.board.high A
  saved : Foil.Saved refs A t.stream.forms o.board.stream.forms
  link : A * Queue.forward t.stream.events = Queue.forward o.board.stream.events * B
  capsule : ∀ F, (o.act F).Ensures (· = F*B⁻¹) (replay v.len b fee)
  alt : Alt o.board.stream.main
  ordered : o.order.Perm v.indices
  count : o.board.stream.events.length ≤ refs.length
  turns : o.board.stream.turns b = d

structure Done (v : Axis V) (P : Book V K) (Y : Tier.Bin V K)
    (E : Finset V) (refs : List V) (n b d fee : ℕ) (t : Board V K)
    (o : Result (Out V K)) : Prop where
  path : ∃ A B, Path v P Y E refs b d fee t o.value A B
  deep : ∀ i, After n Y (· ∈ E) o.value.board.high o.value.order o.value.board.stream.main i d
  still : Twin.Still true o.value.board.high.m v.len b o.value.board.stream
  cost : paid v.len b fee (budget v.len b fee d) t o

structure Pass (v : Axis V) (P : Book V K) (Y : Tier.Bin V K)
    (E : Finset V) (roots refs : List V) (n b d fee : ℕ) (t : Board V K)
    (o : Result (Out V K)) : Prop where
  path : ∃ A B, Path v P Y E refs b d fee t o.value A B
  deep : ∀ i, After n Y (· ∈ E) o.value.board.high o.value.order o.value.board.stream.main i
    (levels t.low.m roots d i)
  busy : Twin.Busy true o.value.board.high.m (fun i => ¬ Due t.low.m roots i) v.len b o.value.board.stream
  cost : paid v.len b fee (budget v.len b fee d+60) t o

end Layering

end
end FastLDMI.Gliding
