import FastLDMI.Cove.Path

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


def cut (S : Finset (Seat a)) := univ.filter fun j => seat j ∈ S

@[simp] theorem cut_mem : i ∈ cut S ↔ seat i ∈ S := by simp [cut]

theorem cut_empty : cut (∅ : Finset (Seat a)) = ∅ := by ext;simp

theorem cut_add (i : Fin a) (S : Finset (Seat a)) :
    cut (insert (seat i) S) = insert i (cut S) := by
  ext;simp [strict.injective.eq_iff]

omit [Fintype V] [DecidableEq K] in
theorem shrink (z : Virtual B (place p v) (M.map band) S E) : Virtual B v M (cut S) E := by
  induction M generalizing S E with
  | nil =>
    cases z
    rw [cut_empty];exact .nil
  | cons X M ih =>
    rw [List.map_cons] at z
    cases z with
    | skip y => exact .skip (ih y)
    | take y g =>
      obtain ⟨i,u,rfl⟩ := (via X _).mp y
      rw [cut_add,place,at_seat]
      exact .take u (ih g)

omit [Fintype V] in
theorem gather_cut (S : Finset (Seat a)) (u₀ : Fin a → Finset V) :
    gather u₀ (cut S) = gather (pad u₀) S := by
  ext i
  simp only [gather,mem_biUnion,cut_mem]
  constructor
  · rintro ⟨j,x,m⟩
    exact ⟨seat j,x,by rwa [Basin.pad,at_seat]⟩
  rintro ⟨j,x,m⟩
  rcases Basin.split j with ⟨k,rfl⟩|rfl|rfl
  · exact ⟨k,x,by rwa [Basin.pad,at_seat] at m⟩
  · simp [Basin.pad] at m
  simp [Basin.pad] at m


end
end FastLDMI.Cove
