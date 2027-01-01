import FastLDMI.Cove.Stamp

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Cove
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin Quay
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}

variable {S : Finset (Seat a)} {E : List (Slot V K)}


def sides (p : V) (o : Many.Extended.Reply V K) (e : Stop V n) := do
  let x ← Pulse.view e (leaf p o) (fun i => Pulse.join [] i)
  let i ← Pulse.snd x
  let l ← Pulse.fst x
  let y ← Pulse.cons i l
  Pulse.cons p y

def more (d : Axis V) (p : V) (o : Many.Extended.Reply V K) (e : Option (Stop V n)) := do
  let z ← Pulse.cases e (fun _ => Pulse.ref []) (sides p o)
  lists d z

def part (p : V) (F : TF.Book V K n) (j₀ : Fin n → V) (e : Option (Stop V n)) :=
  e.elim ∅ (Stop.part p F j₀)

include w
theorem sides_ok (d : Axis V) (e : Stop V n) :
    (sides p o e).val.toFinset = Stop.part p F j₀ e ∧
    (sides p o e).val.length ≤ d.len+2 ∧
    (sides p o e).time ≤ 31+Many.bill c n l.length := by
  cases e with
  | inl i =>
    obtain ⟨b,u,m,t⟩ := leaf_spec (w:=w) i
    have := nodup_bound d b
    simp only [sides,Pulse.view,Sum.elim_inl,Pulse.bind_val,Pulse.bind_time,
      Pulse.snd,Pulse.fst,Pulse.cons,List.toFinset_cons,List.length_cons,u,m]
    refine ⟨?_,by omega,by omega⟩
    ext;simp [Stop.part,Stop.side,Stop.fromArm,or_assoc]
  | inr i =>
    simp only [sides,Pulse.view,Sum.elim_inr,Pulse.bind_val,Pulse.bind_time,
      Pulse.join,Pulse.snd,Pulse.fst,Pulse.cons,List.length_cons,List.length_nil]
    refine ⟨?_,by omega,by omega⟩
    simp [Stop.part,Stop.side,Stop.fromArm]

theorem more_ok (d : Axis V) (e : Option (Stop V n)) :
    (more d p o e).val = part p F j₀ e ∧
    (more d p o e).time ≤ 100*(d.len+1)+Many.bill c n l.length := by
  cases e with
  | none =>
    have y := lists_ok d []
    simp only [more,Pulse.bind_val,Pulse.bind_time,Pulse.cases,Pulse.ref_val,Pulse.ref_time,y.1]
    exact ⟨rfl,by have := y.2;simp only [List.length_nil] at this;omega⟩
  | some i =>
    obtain ⟨s,v,t⟩ := sides_ok (w:=w) d i
    have y := lists_ok d (sides p o i).val
    simp only [more,Pulse.bind_val,Pulse.bind_time,Pulse.cases,y.1,s]
    exact ⟨rfl,by have := y.2;omega⟩


end
end FastLDMI.Cove
