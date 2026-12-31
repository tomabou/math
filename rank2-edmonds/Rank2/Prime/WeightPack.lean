import Rank2.Prime.WeightRound
import Rank2.Internal.Packing
import Rank2.Internal.BagWeb

/-! Counting and packing every remaining neighborhood by two nested linear scans. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}
open Rank2.Internal.Star.Scout
open BoolMM
variable {r : Rule} {q : Gate} {L : Library d m} {B₀ : Polynomial ℕ}
open Rank2.Internal.Cut (Packing.Output Packed included mem_included)
variable {S : Set (Fin m)} {n u : ℕ}

abbrev Deck (d m : ℕ) := Both (WeightInput d m) (Mask m)
abbrev Bins (m : ℕ) := Table (Fin m) (Cut.Packing.Output m)
abbrev Grid (d m : ℕ) := Both (Deck d m) (Bins m)

def deck (z : Fin d → K) (W : Cells m K) (S : Set (Fin m)) : Deck d m K :=
  ((z,W),included S)

def neighbors (W : Cells m K) (S : Set (Fin m)) (k : Fin m) :=
  {i ∈ S | Edge W i k}

def Layout (W : Cells m K) (S : Set (Fin m)) (y : Bins m K) :=
  ∀ k, (y k).1 = (neighbors W S k).ncard ∧ Packed (neighbors W S k) (y k).2

def front (d m : ℕ) : Code (Deck d m) (TableW m) := .seq .fst .snd

def matchesF (d : ℕ) (k i : Fin m) :=
  both (.atIdx .snd i) (edge (front d m) (.addr i) (.addr k))

def gather (d : ℕ) (k : Fin m) : Code (Deck d m) (Cut.Packing.Output m) :=
  .seq (.pair (Cut.identity m) (.tab (matchesF d k))) (Cut.Packing.pack m m le_rfl)

def prepare (d m : ℕ) : Code (Deck d m) (Bins m) :=
  .tab (gather d)

def gatherW (m : ℕ) := m*3+m*(frame+2)+(1+14*m)
def prepW (m : ℕ) := m*(gatherW m+2)

omit [DecidableEq K] in
theorem Small.deck (h₀ : Small g h z W) (S : Set (Fin m)) :
    Low g h (Deck d m) (Weight.deck z W S) :=
  ⟨⟨h₀.alphabet.2,h₀.data⟩,fun _ => trivial⟩

omit [DecidableEq K] in
theorem Small.grid (h₀ : Small g h z W) (S : Set (Fin m)) (y : Bins m K) :
    Low g h (Grid d m) (Weight.deck z W S,y) :=
  ⟨h₀.deck S,fun _ => ⟨trivial,fun _ => trivial⟩⟩

theorem dense (m : ℕ) : Bag.Graph (fun i j : Fin m => i ≠ j) := by
  refine ⟨fun _ _ => ne_comm,fun i h => h rfl,?_⟩
  rintro S ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨i,hi,j,hj,fun e => hj (e ▸ hi)⟩

def increasing (hm : 0 < m) : Cut.Priority (Bag.web (dense m)) where
  root := ⟨0,hm⟩
  rank := Fin.val
  inj := Fin.val_injective
  parent := fun _ => ⟨0,hm⟩
  step := fun _ he => ⟨Nat.pos_of_ne_zero (fun e => he (Fin.ext e)),he⟩
  least := fun _ _ _ _ => Nat.zero_le _

theorem gather_ok (h₀ : Small g h z W) (S : Set (Fin m)) (k : Fin m) :
    Yields g (gather d k) (deck z W S)
      (fun y => y.1 = (neighbors W S k).ncard ∧ Packed (neighbors W S k) y.2)
      (gatherW m) (roof frame h) := by
  have ht (i : Fin m) : Tests g (matchesF d k i) (deck z W S)
      (i ∈ neighbors W S k) frame (roof frame h) := by
    apply test (h₀.deck S)
    · simp [matchesF,front,both,edge,opposite,getH,box,Code.get,Code.atIdx,cap,frame]
    rw [matchesF,val_both,edge_iff,val_atIdx,val_snd]
    exact and_congr (mem_included ..) Iff.rfl
  have hv := (Cut.identity_ok g (D := Deck d m) (deck z W S) m).pair
    (Cut.tab_mask (S := neighbors W S k) ht)
  have ho : Cut.Ordered (increasing (Nat.zero_lt_of_lt k.isLt)) id := fun _ => rfl
  obtain ⟨f,hf,hp⟩ := Cut.Packing.sorted g ho (neighbors W S k)
  refine ⟨_,(hv.seq hp).weaken le_rfl (by simp),rfl,hf.packed⟩

theorem prepare_ok (h₀ : Small g h z W) (S : Set (Fin m)) :
    Yields g (prepare d m) (deck z W S) (Layout W S)
      (prepW m) (roof frame h) := by
  have hh := Yields.tab (gather_ok h₀ S)
  rw [Fintype.card_fin] at hh
  exact hh

end Weight

end Rank2.Prime
