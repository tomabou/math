import FastLDMI.Dune.Plant
import FastLDMI.Mist.Build

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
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


abbrev Seat (a : ℕ) := Fin (a+2)

def seat (i : Fin a) : Seat a := ⟨i.val,by omega⟩
def hub (a : ℕ) : Seat a := ⟨a,by omega⟩
def gap (a : ℕ) : Seat a := ⟨a+1,by omega⟩

@[simp] theorem seat_lt (i : Fin a) : seat i < hub a := i.isLt
@[simp] theorem hub_lt (a : ℕ) : hub a < gap a := Nat.lt_succ_self _
theorem split (i : Seat a) : (∃ j, i = seat j) ∨ i = hub a ∨ i = gap a := by
  by_cases h : i.val < a
  · exact .inl ⟨⟨i,h⟩,rfl⟩
  right;simp only [Fin.ext_iff,hub,gap];omega

theorem strict : StrictMono (@seat a) := fun _ _ h => h

def lift {α : Type} (v : Fin a → α) (p t : α) (i : Seat a) : α :=
  if h : i.val < a then v ⟨_,h⟩ else if i = hub a then p else t

@[simp] theorem at_seat {α : Type} (v : Fin a → α) (p t : α) (i : Fin a) :
    lift v p t (seat i) = v i := dif_pos i.isLt

@[simp] theorem at_hub {α : Type} (v : Fin a → α) (p t : α) :
    lift v p t (hub a) = p := by simp [lift,hub]

@[simp] theorem at_gap {α : Type} (v : Fin a → α) (p t : α) :
    lift v p t (gap a) = t := by simp [lift,(hub_lt a).ne',gap,hub]

def band (X : TF.Band (Fin a) V K) : TF.Band (Seat a) V K :=
  ⟨X.site,X.via.image seat,seat X.cap⟩

omit [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
theorem via (X : TF.Band (Fin a) V K) (j : Seat a) :
    j ∈ (band X).via ↔ ∃ i ∈ X.via, seat i = j := mem_image

theorem full (X : TF.Band (Fin a) V K) (j : Seat a) :
    j ∈ (band X).full ↔ ∃ i ∈ X.full, seat i = j := by
  rw [←mem_image,Band.full,Band.full,image_insert];rfl

@[simp] theorem sites (M : List (TF.Band (Fin a) V K)) : TF.sites (M.map band) = TF.sites M := by
  rw [TF.sites,List.map_map];rfl


end
end FastLDMI.Basin
