import FastLDMI.Window.Shelf.Sail

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Cells
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C D H : Finset V} {m : V → V} {h i j : V}
  {P : Arbor.Input V K} {x y : Store V K} {a : V → Twig V K}
  {L M A B R J : Matrix V V K} {b : Bed V K} {t : Twig V K}
  {k n N : ℕ} {f : V → K} {l : ℤ} {q : V → ℤ}

def hubs (C : Finset V) (m : V → V) := C.filter (fun h => m h = h)
def area (C : Finset V) (m : V → V) (h : V) := C.filter (fun i => m i = h)
def other (C : Finset V) (m : V → V) (h : V) := C.filter (fun i => m i ≠ h)

theorem belongs {i : V} : i ∈ area C m h ↔ i ∈ C ∧ m i = h := mem_filter

theorem same_area (C : Finset V) (m : V → V) (h : V) :
    (· ∈ area C m h) = region (· ∈ C) m h := funext fun _ => propext mem_filter

theorem split (C : Finset V) (m : V → V) (h : V) :
    (area C m h).card + (other C m h).card = C.card :=
  card_filter_add_card_filter_not ..

def Partition (C : Finset V) (m : V → V) := ∀ i ∈ C, m i ∈ hubs C m

theorem roots (h : Surface P (· ∈ C) b L) : Partition C b.m :=
  fun _ k => mem_filter.mpr ⟨h.internal k,h.fixed _ k⟩

theorem active (y : h ∈ hubs C m) : h ∈ area C m h := by simpa [area,hubs] using y

theorem sub (C : Finset V) (m : V → V) (h : V) : area C m h ⊆ C := filter_subset ..

theorem nonempty (z : h ∈ hubs C m) : 0 < (area C m h).card :=
  Finset.card_pos.mpr ⟨_,active z⟩

variable (u : Partition C m)
include u

theorem sum {F : V → ℕ} :
    ∑ h ∈ hubs C m, (area C m h).card * F h = ∑ i ∈ C, F (m i) := by
  calc
    _ = ∑ h ∈ hubs C m, ∑ i ∈ C, if m i = h then F h else 0 := by
      apply sum_congr rfl
      intro h _
      rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id];rfl
    _ = _ := by rw [sum_comm];exact sum_congr rfl fun i w => by simp [u i w]

theorem count : ∑ h ∈ hubs C m, (area C m h).card = C.card := by
  simpa using sum (F:=fun _ => 1) u

theorem square : (∑ i ∈ C, (other C m (m i)).card) +
    (∑ h ∈ hubs C m, (area C m h).card^2) = C.card^2 := by
  rw [←sum (F:=fun h => (other C m h).card) u,←sum_add_distrib]
  calc
    _ = ∑ h ∈ hubs C m, (area C m h).card * C.card := by
      apply sum_congr rfl
      intro h _
      rw [sq,←Nat.mul_add,add_comm (other _ _ _).card,split]
    _ = _ := by rw [←sum_mul,count u,sq]

theorem lower (r : h ∈ C)
    (w : ∃ i, i ∈ C ∧ m i ≠ m h) :
    2 ≤ (hubs C m).card := by
  obtain ⟨i,k,s⟩ := w
  exact Finset.one_lt_card.mpr ⟨_,u _ k,_,u _ r,s⟩

omit u in
theorem strict (z : 2 ≤ (hubs C m).card) (r : h ∈ hubs C m) :
    (area C m h).card < C.card := by
  obtain ⟨i,w,d⟩ := Finset.exists_mem_ne z h
  have a : i ∈ other C m h :=
    mem_filter.mpr ⟨(mem_filter.mp w).1,by rw [(mem_filter.mp w).2];exact d⟩
  have p := Finset.card_pos.mpr ⟨i,a⟩
  have y := split C m h
  omega

end Cells

end
end FastLDMI.Gliding
