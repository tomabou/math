import FastLDMI.Cove.Take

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


def extra (u : Event a n V K) (i : Fin a) := do
  let x ← Pulse.ref u.key
  Pulse.cases x (fun _ => do
    let b ← Pulse.ref u.label
    let t ← Pulse.fst b
    let y ← Pulse.snd t
    Pulse.equal (Quay.row a) (seat i) y) (fun _ => Pulse.ref false)

def marks (u : Event a n V K) (S : Finset (Seat a)) := Pulse.mask (fin a) (fun i => do
  let b ← extra u i
  let y ← Pulse.bit S (seat i)
  Pulse.either b y)

omit [Fintype V] [DecidableEq V] [DecidableEq K] [Field K] in
theorem marks_ok (u : Event a n V K) (S : Finset (Seat a)) :
    (marks u S).val = cut (need u S) ∧ (marks u S).time ≤ 32*(a+1) := by
  constructor
  · ext i
    rw [cut_mem,marks,Pulse.mask_val,Axis.mem_bits]
    cases h : u.key <;>
      simp [need,h,extra,Pulse.cases,Pulse.fst,Pulse.snd,Pulse.bit,Pulse.either_val,Pulse.equal]
  refine (Pulse.mask_le _ (n:=26) (fun i => ?_)).trans ?_
  · simp only [Pulse.bind_time,Pulse.bit,Pulse.either,Pulse.test_time,Pulse.ref_time]
    cases h : u.key <;>
      simp [extra,h,Pulse.cases,Pulse.fst,Pulse.snd,Pulse.equal]
  rw [Axis.length_eq,Fintype.card_fin];omega

def strip (d : Axis V) (U : List (TF.Entry V K)) (u : Event a n V K) (S : Finset (Seat a)) := do
  let x ← marks u S
  let l ← list U x
  lists d l

include w in
theorem strip_ok (d : Axis V) (b : Virtual B (place p v) (M.map band) (need u S) E) :
    (strip d (flat N) u S).val = gather (pad u₀) (need u S) ∧
    (strip d (flat N) u S).time ≤
      32*(a+1)+50*(d.len+1)+(Tree.port k+100)*a^2 := by
  obtain ⟨x,l,t⟩ := list_spec (w:=w) b
  have := nodup_bound d x
  obtain ⟨y,m⟩ := marks_ok u S
  obtain ⟨v,r⟩ := lists_ok d (list (flat N) (cut (need u S))).val
  simp only [strip,Pulse.bind_time,Pulse.bind_val,y,v,l]
  exact ⟨trivial,by omega⟩


end
end FastLDMI.Cove
