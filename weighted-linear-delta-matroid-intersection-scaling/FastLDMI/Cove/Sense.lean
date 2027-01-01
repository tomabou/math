import FastLDMI.Cove.Lookup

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


def dock (a : ℕ) (p : V) (U : List (TF.Entry V K)) (g : V → K) := do
  let r ← pay (fill a U g)
  let x ← Pulse.read g p
  longer r x 0

include w
theorem dock_time (g : V → K) :
    (dock a p (flat N) g).time ≤ (Tree.port k+130)*(a+1) := by
  have h := w.links.fill_bound g
  simp only [dock,Pulse.bind_time,pay_time,Pulse.read]
  refine (Nat.add_le_add_left (Nat.add_le_add_left (longer_ok _ _ _).2 _) _).trans ?_
  ring_nf at h ⊢;omega

theorem dock_val (b : blank (erased δ m A.zone) g) :
    (dock a p (flat N) g).val = TF.row (place p v) g := by
  rw [dock,Pulse.bind_val,Pulse.bind_val,(longer_ok _ _ _).1,pay_val,w.load b]
  funext i
  rcases Basin.split i with ⟨j,rfl⟩|rfl|rfl
  · simp [TF.row,place]
  · simp [TF.row,place,Pulse.read,Star.dot_unit]
  simp [TF.row,place]

omit w
def sense (d : Axis V) (p : V) (U : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (g : V → K) (l : List (Event a n V K)) := do
  let ρ ← dock a p U g
  let χ ← query d n o g
  Reef.choose (Quay.row a) (gap a) ρ χ l

def senseFee (k c : ℕ) := Tree.port k+c+5100

include z
theorem sense_ok (g : V → K) (b : Bool) (x : blank (erased δ m A.zone) g) :
    let s := page b B A N p W
    let y := sense d p (flat N) o g s
    Reef.Choice (sig p v F g) s y.val ∧ y.time ≤ senseFee k c * (d.len+1) := by
  have g₁ := query_eq (w:=z.toFit) d (g:=g) (fun i y =>
    x i (erased_mono (subset_union_right.trans z.plan.sub) y))
  have g₂ := dock_val (w:=z.toFit) x
  simp only [sense,Pulse.bind_val,Pulse.bind_time,g₁,g₂]
  refine ⟨(Reef.choose_ok _ _ _ _ _).1,?_⟩
  refine (Nat.add_le_add (Nat.add_le_add_right (dock_time (w:=z.toFit) _) _)
    (Nat.add_le_add (Nat.add_le_add_right (query_le (w:=z.toFit) d g) _)
      (Reef.choose_ok _ _ _ _ _).2)).trans ?_
  have := z.dim
  have := z.mass b
  have := Nat.mul_le_mul_left (Tree.port k) (show a ≤ d.len by omega)
  have := Nat.mul_le_mul_left c (show n ≤ d.len by omega)
  unfold senseFee
  ring_nf;omega


end
end FastLDMI.Cove
