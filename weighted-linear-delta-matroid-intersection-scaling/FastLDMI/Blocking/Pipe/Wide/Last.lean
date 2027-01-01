import FastLDMI.Blocking.Pipe.Wide.Segment
import FastLDMI.Blocking.Pipe.Tree.CloseSpec

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} {r : ℕ} {z₂ : Physical d.capacity K}
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}
theorem last_matrix (v : Permit θ d.capacity q C)
    (h : Arrayed z₀ A p d.globalRank) (r : d.globalRank ≤ d.capacity)
    (l : Below p S) (i j : Index d) :
    (screenMatrix θ z₀ S).value i j = if i ∈ S ∧ j ∈ S then A i j else 0 := by
  have w := h.room
  have e := flush_value v v.positive
    (show z₀.table.pending.length ≤ 2*d.capacity by omega)
  simp only [screenMatrix,e,MM.tabulate_uniform,Matrix.of_apply]
  split
  next u =>
    exact h.rep.column (f:=fun _ : Fin 1 => j) (fun a _ => h.originals j (l _ u.2) a) i 0
  rfl

theorem screen_valid (v : Permit θ d.capacity q C)
    (h : Arrayed z₀ A p d.globalRank) (r : d.globalRank ≤ d.capacity)
    (l : Below p S) (a : Alt A) :
    Alt (screenMatrix θ z₀ S).value ∧
    ∀ T ⊆ S, Reg (screenMatrix θ z₀ S).value T ↔ Reg A T := by
  have t := last_matrix v h r l
  refine ⟨⟨fun i => by simp [t,a.diag],fun i j => ?_⟩,?_⟩
  · rw [t,t,a.skew i j]
    simp only [and_comm]
    split <;> simp_all only [↓reduceIte,neg_zero]
  exact fun _ s => reg_congr fun _ i _ j => (t _ _).trans (if_pos ⟨s i,s j⟩)

theorem last_cost {z : Physical N K} {Z : Finset (Fin N)}
    (a : Permit θ N q C) (r : z.table.pending.length ≤ N) (e : z.table.pending.length ≤ w) :
    (screenMatrix θ z Z).cost + 1000 ≤ finalRate N C + 500*C*(N*q*w) := by
  have y := flush_time a a.positive le_rfl (show z.table.pending.length ≤ 2*N by omega)
  have t := Nat.mul_le_mul_left (500*C) (Nat.add_le_add_left
    (Nat.mul_le_mul_left (N*q) e) (N*N))
  simp only [screenMatrix,MM.tabulate_uniform,MM.loopCost,fetch1,pass1,callWith,sendArgs,fields,
    produce,returnArgs,store1,test1,arith1,finalRate]
  ring_nf at y t ⊢
  omega

theorem last (a : Permit θ d.capacity q C) (r : LastRule axis θ K G L)
    (h : Present g A k p bal y c₀)
    (w₀ : y.stack.table.table.pending.length ≤ w)
    (e : G = 0 ∨ y.stack.path = []) :
    let t := finalPart axis θ y G
    (∃ n, Response g A y.terms (zones y.stack.path) G t.value ∅ n) ∧
      t.cost + 200 ≤ L + finalRate d.capacity C + 500*C*(d.capacity*q*w) := by
  have v := h.habitat
  obtain ⟨s,w⟩ := screen_valid a v.array v.rank v.physical v.clean.alt
  obtain ⟨⟨n,m⟩,u⟩ := r _ s y.terms _ le_rfl
  have l := last_cost (Z:=y.terms) a (v.array.room.trans v.rank) w₀
  refine ⟨⟨n,close_response v e m w⟩,?_⟩
  simp only [finalPart]
  scalar_charges

end
end FastLDMI.Blocking.Tree.Tier.Wide
