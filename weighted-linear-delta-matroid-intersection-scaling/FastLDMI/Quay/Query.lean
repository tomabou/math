import FastLDMI.Quay.Vector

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


def branch (v : Fin n → K) (g : V → K) (e : Stop V n) :=
  Pulse.view e (Pulse.read v) (Pulse.read g)

omit [Fintype V] [DecidableEq V] [Field K] [DecidableEq K] in
theorem branch_eq (v : Fin n → K) (g : V → K) (e : Stop V n) :
    (branch v g e).time = 6 := by cases e <;> rfl

def query (d : Axis V) (n : ℕ) (o : Many.Extended.Reply V K) (g : V → K) := do
  let r ← values n o g
  Pulse.tab (axis d n) (branch r g)

omit [DecidableEq V] [Field K] [DecidableEq K] in
theorem axis_size (d : Axis V) (n : ℕ) : (axis d n).len = n+d.len := by
  simp only [Axis.length_eq,Fintype.card_sum,Fintype.card_fin]

include w

theorem query_le (d : Axis V) (g : V → K) :
    (query d n o g).time ≤ (c+60)*(n+1)+10*d.len := by
  rw [query,Pulse.bind_time]
  refine (Nat.add_le_add (Nat.add_le_add_right (values_le (w:=w) g) _)
    (Pulse.tab_le _ (n:=6) (fun i => (branch_eq _ _ i).le))).trans ?_
  rw [axis_size];ring_nf;omega

theorem query_eq (d : Axis V) (y : blank (erased δ m t) g) :
    (query d n o g).val = Atoll.fresh F g := by
  rw [query,Pulse.bind_val,values_eq (w:=w) y,Pulse.tab_val]
  funext e
  cases e with
  | inl i => rfl
  | inr i => exact (Star.dot_unit i g).symm

theorem mark (i : Fin a) :
    blank (erased δ m t) (B (cells a A.pivot (flat N) i).pivot) := by
  obtain ⟨X,h,u⟩ := w.links.all i
  rw [(w.links.table _).atCell X h i u]
  have x : X.site ∈ TF.sites M := List.mem_map_of_mem h
  obtain ⟨y,z,_⟩ := w.plan.route.lane.march.member x
  exact sparse_row w.pins.sparse w.calm.alt (subset_union_right.trans w.plan.sub)
    (z y.mem) (disjoint_left.mp (w.plan.outside x) y.mem)

theorem source : blank (erased δ m t) A.normal :=
  fun _ n => w.zero _ (erased_mono (subset_union_right.trans w.plan.sub) n)


end
end FastLDMI.Quay
