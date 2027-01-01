import FastLDMI.Blocking.Pipe.Tier.CircuitFill

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]

variable {xx yy : List (Ack I K)} {rs rt : List (Reply I K)}
    {ord : I → X} {rx : Ack I K} {ry : Reply I K}
    {π : Option (Plan I K)} {τ : Option (LayoutPlan I K)}
    {f : ForkData I X K} {w : Option (X × (I → K))}

variable {ij : ℕ × ℕ} {uv : Sides I}

variable {α β γ : Panel I}

variable [Fintype I]

variable {st : Stage q I K} {val : RecordState I X K}
    {ps : List (PacketLog I X K)} {qs : List (Turn I X K)}

variable {w₀ : Zone I X K} {hs : List (Finset I)} {zs : List (Slip I X K)}
    {D : Type} {bs : List (Bid D I K)} {resolution : Resolution D I K}
    {strip : Compact I X K}


open RestorePlan

def volume (rs : List (Reply I K)) (ds : List (Slip I X K)) :=
  (ds.map Slip.cost).sum + rs.length

theorem seed_mass (v : ∀ r ∈ rs, seedAnswer r) : mass rs ≤ rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp v
    have u : debt r ≤ 1 := by
      cases r with
      | loss _ => exact Nat.zero_le _
      | win p =>
        cases p with
        | base => exact le_rfl
        | add | put => exact False.elim h
    rw [mass_cons,List.length_cons,Nat.add_comm _ 1]
    exact Nat.add_le_add u (ih t)

theorem packed_mass (h : Packed w₀ rs H hs zs rt) : mass rt ≤ 2*volume rs zs := by
  induction h with
  | last v =>
    have t := seed_mass v
    simp only [volume,List.map_nil,List.sum_nil]
    omega
  | @next L H hs zs z ys ps u r k ih =>
    let w := (w₀.atLive L).slab H
    have t := run_mass w.matrix w.T w.live w.plan.ord ps (initialState w)
    rw [r.answers,r.strokes] at t
    refine (fill_mass _ _).trans (t.trans ?_)
    simp only [volume,List.map_cons,List.sum_cons,Slip.cost] at ih ⊢
    omega

theorem obtained_mass (h : Obtained w₀ hs bs strip resolution) {request : Bid D I K} {a : Plan I K}
    (v : resolution.selected = some (request,a)) : words a ≤ 2*strip.volume := by
  obtain ⟨rs,k,rfl⟩ := h
  refine (replies_mass _ v).trans ((fill_mass _ _).trans ((packed_mass k).trans ?_))
  unfold volume Compact.volume
  omega


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
