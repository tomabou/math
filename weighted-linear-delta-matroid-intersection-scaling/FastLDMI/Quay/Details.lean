import FastLDMI.Quay.Query

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Quay
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin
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


def details (a : ℕ) (p : V) (U : List (TF.Entry V K)) :=
  Pulse.tab (fin a) fun i => pay (slot p i.val 0 U)

omit [DecidableEq K] [DecidableEq V] [Field K] [Fintype V] in
theorem details_ok (p : V) (U : List (TF.Entry V K)) (a : ℕ) :
    (details a p U).val = cells a p U ∧
    (details a p U).time ≤ 4+a*(20*(TF.width U+1)+5) := by
  refine ⟨rfl,(Pulse.tab_le _ (n:=1+20*(TF.width U+1)) (fun i => ?_)).trans ?_⟩
  swap
  · rw [Axis.length_eq (fin a),Fintype.card_fin]
    ring_nf;exact le_rfl
  exact Nat.add_le_add_left (slot_time ..) 1

def channel (d : Axis V) (n : ℕ) (o : Many.Extended.Reply V K)
    (B : Matrix V V K) (Z : Fin a → TF.Cell V) (i : Fin a) := do
  let x ← Pulse.read Z i
  let p ← Pulse.ref x.pivot
  let r ← Pulse.read B p
  query d n o r

def channels (d : Axis V) (n : ℕ) (o : Many.Extended.Reply V K)
    (B : Matrix V V K) (Z : Fin a → TF.Cell V) :=
  Pulse.tab (fin a) (channel d n o B Z)

def wire (B : Matrix V V K) (F : TF.Book V K n) (Z : Fin a → TF.Cell V) (i : Fin a) :=
  Atoll.fresh F (B (Z i).pivot)

include w

theorem channels_ok (d : Axis V) :
    let Z := cells a A.pivot (flat N)
    (channels d n o B Z).val = wire B F Z ∧
    (channels d n o B Z).time ≤ 4+a*((c+80)*(n+1)+10*d.len) := by
  constructor
  · funext i
    exact query_eq (w:=w) d (mark (w:=w) i)
  refine (Pulse.tab_le _ (n:=(c+60)*(n+1)+10*d.len+10) (fun i => ?_)).trans ?_
  swap
  · rw [Axis.length_eq (fin a),Fintype.card_fin]
    ring_nf;omega
  simp only [channel,Pulse.bind_time,Pulse.bind_val,Pulse.read,Pulse.ref_time,Pulse.ref_val]
  have := query_le (w:=w) d (B (cells a A.pivot (flat N) i).pivot)
  omega


end
end FastLDMI.Quay
