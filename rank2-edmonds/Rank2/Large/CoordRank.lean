import Rank2.Large.Order
import Rank2.Large.BlockIndex
import Rank2.Large.BinaryLabel
import Rank2.Large.Neighborhood
import Mathlib.Order.Interval.Finset.Fin

/-! Numbering a compact group. Each predecessor count reads exactly
the previously reported list of addresses. No search through the
ambient dimension is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.CompactIndex
open Run Code Flow Finset

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {W : Wire} {G : Finset (Fin m)}

def slot (G : Finset (Fin m)) : G → Fin G.card := (G.orderIsoOfFin rfl).symm

def direct (G : Finset (Fin m)) : Fin G.card → G := G.orderIsoOfFin rfl

@[simp] theorem back (G : Finset (Fin m)) (i : G) : direct G (slot G i) = i :=
  (G.orderIsoOfFin rfl).apply_symm_apply i

@[simp] theorem forth (G : Finset (Fin m)) (j : Fin G.card) : slot G (direct G j) = j :=
  (G.orderIsoOfFin rfl).symm_apply_apply j

theorem slot_lt (i j : G) : slot G i < slot G j ↔ i.val < j.val :=
  (G.orderIsoOfFin rfl).symm.lt_iff_lt

theorem slot_eq (i : G) :
    (univ.filter (fun j : G => j.val < i.val)).card = (slot G i).val := by
  rw [← Fin.card_Iio]
  apply Finset.card_bij (fun j _ => slot G j)
  · exact fun j hj => mem_Iio.mpr ((slot_lt j i).mpr (mem_filter.mp hj).2)
  · exact fun j _ k _ e => by simpa using congrArg (direct G) e
  · intro j hj
    exact ⟨direct G j,mem_filter.mpr ⟨mem_univ _,(slot_lt _ _).mp
      (by rw [forth];exact mem_Iio.mp hj)⟩,forth G j⟩

def predecessors (G : Finset (Fin m)) (i : G) : Code W Index :=
  countAll (fun j : G => .le (.number (j.val.val+1)) (.number i.val.val))

theorem predecessors_ok (i : G) (h : K → ℕ) (u : W K) :
    Meets ((predecessors G i).run h u) (slot G i).val (G.card*6+1) 0 := by
  have ht := countAll_meets (P := fun j : G => j.val < i.val)
    (fun j : G => (Tests.num (j.val.val+1) i.val.val h u).iff Iff.rfl)
  rw [slot_eq,Fintype.card_coe] at ht
  exact ht

def fallback (G : Finset (Fin m)) (i : G) : Fin G.card :=
  ⟨0, card_pos.mpr ⟨_,i.2⟩⟩

def convert (G : Finset (Fin m)) (i : G) (s : ℕ) : Fin G.card :=
  if h : s < G.card then ⟨s,h⟩ else fallback G i

def rankOne (G : Finset (Fin m)) (i : G) : Flow W W (Fin G.card) :=
  ((readBits G.card 0).runOn (predecessors G i)).bind fun s =>
    note (.addr (convert G i s)) (convert G i s)

theorem rankOne_ok (i : G) (h : K → ℕ) (u : W K) :
    Holds (rankOne G i) h u u (slot G i) (G.card*9+2) 0 := by
  have hs : (slot G i).val < 0+2^G.card := by
    rw [zero_add]; exact (slot G i).isLt.trans Nat.lt_two_pow_self
  have ht := (readBits_ok h (Nat.zero_le _) hs).runOn (predecessors_ok i h u)
  have he : convert G i (slot G i).val = slot G i :=
    dite_eq_left (slot G i).isLt
  have hm : Meets ((Code.addr (convert G i (slot G i).val) : Code W _).run h u)
      (slot G i) 1 0 := ⟨he,le_rfl,le_rfl⟩
  have hb := ht.bind (f := fun s => note (.addr (convert G i s)) (convert G i s))
    (note_spec hm _)
  rw [he] at hb
  exact hb.weaken (by omega) le_rfl

def ranks (G : Finset (Fin m)) : Flow W W (G → Fin G.card) :=
  everyAll (rankOne G) (fallback G)

theorem ranks_ok (G : Finset (Fin m)) (h : K → ℕ) (u : W K) :
    Holds (ranks G) h u u (slot G) (G.card*(G.card*9+3)) 0 := by
  obtain ⟨t,ht,hw⟩ := everyAll_spec (P := fun i j => j = slot G i)
    (fun i => ⟨_,rfl,rankOne_ok i h u⟩) (fallback G)
  rw [funext ht,Fintype.card_coe] at hw
  exact hw

end Rank2.Large.CompactIndex
