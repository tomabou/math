import FastLDMI.Window.Relay.Signal

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}

def added (s : State V K) : Finset V := by
  classical
  exact univ.filter fun i => extra s (some i)

structure Dates (V : Type) where
  indices : List V
  stamp : V → ℕ

def Dates.rank (z : Dates V) : Option V → ℕ
  | none => 1
  | some i => z.stamp i

structure Right (s : State V K) (g : V → ℕ) (m : ℕ) (z : Dates V) : Prop where
  rank : z.rank = schedule s g m
  mem : ∀ i, i ∈ z.indices ↔ extra s (some i)
  length : z.indices.length = (added s).card

def date (d : Desk V K) (r : V → V) (g : V → ℕ) (m : ℕ) (b : V → Bool)
    (i : V) : Result ℕ :=
  ⟨if b i then dilate m (d.born r i) + g i + 1 else dilate m (d.stamp i),
    steps [.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.add,.mul,.add,
      .read,.read,.read,.add,.add,.write]⟩

def catalog (v : Index V) (d : Desk V K) (r : V → V) (g : V → ℕ) (m : ℕ) :=
  let a := markAll v d r
  let k := v.fill 0 (date d r g m a.value)
  (⟨⟨v.list.filter a.value,k.value⟩,a.cost+k.cost+7*v.len+steps [
    .read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.write,.write]⟩ : Result (Dates V))

theorem catalog_ok (v : Index V) (t : d.Plays D s R p) (a : s.Closed M)
    (g : V → ℕ) (m : ℕ) :
    Right s g m (catalog v d D.hub g m).value ∧
      (catalog v d D.hub g m).cost ≤ 36+85*Fintype.card V := by
  classical
  obtain ⟨k,h⟩ := markAll_ok v t
  let B := (markAll v d D.hub).value
  have x (i : V) : (date d D.hub g m B i).value = schedule s g m (some i) := by
    rw [date]
    by_cases u : extra s (some i)
    · have z := (inserted a u).2.1
      simp only [B,(k i).mpr u,if_true,t.born (a.valid.eligible z).active,schedule,if_pos u]
    simp only [B,schedule,if_neg (mt (k i).mp u),if_neg u,t.stamp]
  obtain ⟨e,y⟩ := v.fill_spec 0 _ _ x (n := 33) (fun _ => le_rfl)
  have z (i : V) : i ∈ v.list.filter B ↔ extra s (some i) := by
    rw [List.mem_filter,k i,and_iff_right (v.contains _)]
  unfold B at e y
  simp only [catalog,steps,List.length_cons,List.length_nil,e]
  refine ⟨⟨?_,z,?_⟩,by rw [← v.length]; omega⟩
  · funext b; cases b <;> rfl
  change (v.list.filter B).length = _
  rw [← List.toFinset_card_of_nodup (v.nodup.filter B)]
  congr 1
  ext i
  simp only [added,List.mem_toFinset,z,mem_filter,mem_univ,true_and]

end Relay

end
end FastLDMI.Gliding
