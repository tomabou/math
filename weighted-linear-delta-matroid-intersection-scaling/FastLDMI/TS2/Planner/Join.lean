import FastLDMI.TS2.Planner.Loop

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Planner

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (collect vector restrict vector_time vector_val restrict_val restrict_time cons join)
open Compress
variable {t : Twig V K} {c : V → Twig V K} {fuel : ℕ} {v : Ambient.Layout V} {g : List V}
variable {emit : Maker V K a}

def insertJob (r : Loom.Proposal a) (d : Fin a → V) (x : Bed V K)
    (h : V) (φ : V → K) (Q : Queue a K) := do
  let _ ← ref r.n
  let _ ← ref r.m
  let p ← ref r.plan
  let u ← TS2.Probe.packet p d x h φ
  let m ← ref (Move.node p)
  let w ← join m u
  cons w Q

theorem insertJob_ok (r : Loom.Proposal a) (d : Fin a → V) (x : Bed V K)
    (h : V) (φ : V → K) (Q : Queue a K) :
    (insertJob r d x h φ Q).Ensures (· = Moves.fork r.plan d x h φ :: Q)
      (50*(a+1)*(r.m+1)+20) := by
  obtain ⟨u,t⟩ := TS2.Probe.packet_ok r.plan d x h φ
  simp only [insertJob,Pulse.Ensures,bind_val,bind_time,ref_val,ref_time,u,Pulse.join,Pulse.cons]
  exact ⟨rfl,by omega⟩

def link (v : Ambient.Layout V) (emit : Maker V K a) (d : Fin a → V)
    (C : Finset V) (x : Bed V K) (h : V) (φ : V → K)
    (c : V → Twig V K) (Q : Queue a K) (r : Loom.Proposal a) := do
  let R ← insertJob r d x h φ Q
  children v emit C x c R

theorem link_ok (b : Good o mode E d γ D P) (t : Correct o mode E d γ D P fuel emit)
    (y : ∀ i ∈ C, D i) (a₀ : C.card ≤ fuel+1)
    (j : Arbor.Branch P (inside C) h q M l φ x L) (u : Below P C x L c)
    (v : Ambient.Layout V) (Q : Queue a K) {r : Loom.Proposal a} (r₀ : Loom.Verified d C x h r) :
    (link v emit d C x h φ c Q r).Ensures (More Q (Sequence.Valid o mode E d γ P C h q M))
      (50*(a+1)*(r.m+1)+20+1+
        (100*(Fintype.card V+1)+rate V*Ledger.charge C x.m (sons C x.m))) := by
  have s := insertJob_ok r d x h φ Q
  have z : ∀ i, (part C x.m i).card ≤ fuel :=
    fun i => Nat.le_of_lt_succ (lt_of_lt_of_le (Small.decrease j i) a₀)
  unfold link
  apply Pulse.fixed s.1 s.2
  apply Pulse.Ensures.post (children_ok b t y u z v _)
  rintro R ⟨Y,w,e⟩
  exact ⟨_,by rw [w,List.append_assoc];rfl,
    Sequence.Valid.parent b.live b.grid r₀ j b.alt b.honest e⟩

theorem room (b : Good o mode E d γ D P)
    (j : Arbor.Branch P (inside C) h q M l φ x L)
    {r : Loom.Proposal a} (r₀ : Loom.Verified d C x h r) :
    40 + (3000*(Fintype.card V+1)+1+
      (3+(50*(a+1)*(r.m+1)+20+1+
        (100*(Fintype.card V+1)+rate V*Ledger.charge C x.m (sons C x.m))))) ≤
       rate V * Ledger.cost C := by
  obtain ⟨e,w,_,k,u⟩ := r₀
  have i := Fintype.card_le_of_injective d b.grid.span.inj
  rw [Fintype.card_fin] at i
  have y := Nat.mul_le_mul_left (rate V) (Ledger.amortize j k u)
  rw [mul_add (rate V)] at y
  apply le_trans _ y
  unfold rate
  have i' := Nat.mul_le_mul_right (r.m+1) (Nat.succ_le_succ i)
  nlinarith [Nat.zero_le ((Fintype.card V)*r.m)]

end Planner

end
end FastLDMI.TS2
