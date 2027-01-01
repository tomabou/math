import FastLDMI.Weir.Combine

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}


def Major (C : Context U V K) (q : V → V) (p : V) (r : List V) :=
  (C.star = ∅ ∧ C.arms = [] ∧ C.hub = q ∧ Binary q ∧ Spoke.Row C.star [] r) ∨
  Fielding C.hub q C.form C.star p C.arms r

def long (H : Finset V) (p : V) (l : List V) := if p ∈ H then p :: l else []

structure Input (C : Context U V K) (f : V → K) (q : V → V) (p : V) (r : List V)
    (Q : V → ℤ) (k : ℕ) : Prop where
  place : Lagoon.Place C.slots C.price C.embed C.project C.dummy C.arms Q
  calm : Calm C.hub C.form univ
  major : Major C q p r
  active : Binary C.hub ∨ ∃ i ∈ C.arms, sees C.hub C.form univ f (Star.unitVec K i)
  sparse : Pins C.hub C.form univ C.star C.dummy C.mate
  row : blank C.dummy f
  prices : Colors C.form univ Q
  mono : TJ.Mono univ Q f
  size : r.length ≤ 2^k

def flag (H : Finset V) (p : V) (A : Site V K) := do
  let b ← Pulse.bit H p
  Pulse.test b (fun _ => do
    let Z ← Pulse.ref A.zone
    Pulse.bit Z p) (fun _ => Pulse.ref false)

theorem flag_ok (H : Finset V) (p : V) (A : Site V K) :
    ((flag H p A).val ↔ p ∈ H ∧ p ∈ A.zone) ∧ (flag H p A).time ≤ 11 := by
  simp only [flag,Pulse.bind_time,Pulse.ref_time,Pulse.bit,Pulse.bind_val,
    Pulse.ref_val,Pulse.test_time,Pulse.test_val,decide_eq_true_eq]
  split <;> simp_all

variable {x : Input C f q p r Q k}

namespace Input
include x

theorem rowOrder : Spoke.Row C.star (long C.star p C.arms) r := by
  unfold long
  rcases x.major with v|v
  · rw [if_neg (by simp [v.1])]
    exact v.2.2.2.2
  rw [if_pos v.pivot];exact v.row

theorem side : (C.starᶜ).card = r.length := by
  have y : C.starᶜ = r.toFinset := by
    ext i;rw [mem_compl,List.mem_toFinset,x.rowOrder.minor]
  rw [y,List.toFinset_card_of_nodup x.rowOrder.short]

theorem mirror : Mirror C.hub q C.starᶜ := by
  rcases x.major with ⟨_,_,u,z,_⟩|v
  · rw [u];exact ⟨z,fun _ _ => rfl,fun _ _ _ => Iff.rfl⟩
  exact v.mirror

theorem paired : Gale.Paired C.hub univ := by
  rcases x.major with d|v
  · exact fun i _ => x.mirror.paired i (by simp [d.1])
  exact v.paired _

end Input


end
end FastLDMI.Dale
