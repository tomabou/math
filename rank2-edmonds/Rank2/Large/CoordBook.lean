import Rank2.Large.Order
import Rank2.Large.CoordRank

/-! Both directions of the compact address map, computed by comparisons
in at most 22 times the square of the length of a small list. The total
includes the inverse search for every slot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.CompactIndex
open Run Code Flow Finset
variable {m n : ℕ} {K : Type} [Field K] [DecidableEq K] {W : Wire} {G : Finset (Fin m)}

def first (G : Finset (Fin m)) (j : Fin G.card) : G := by
  let l : List G := (Online.ordered univ)
  have hn : l ≠ [] := by
    have he : l.length = G.card := by simp [l]
    intro he'
    rw [he',List.length_nil] at he
    have hj := j.isLt
    omega
  exact l.head hn

def same (r : G → Fin G.card) (j : Fin G.card) (i : G) : Code W Flag :=
  Tests.both (.le (.number (r i).val) (.number j.val))
    (.le (.number j.val) (.number (r i).val))

def source (r : G → Fin G.card) (j : Fin G.card) : Flow W W G :=
  (scanAll (same r j)).map (fun o => o.getD (first G j))

theorem source_ok (j : Fin G.card) (h : K → ℕ) (u : W K) :
    Holds (source (slot G) j) h u u (direct G j) (G.card*9) 0 := by
  have hh (i : G) : Tests (same (slot G) j i) h u (slot G i = j) 8 0 :=
    ((Tests.num _ _ h u).and (Tests.num _ _ h u)).iff (le_antisymm_iff.symm.trans Fin.ext_iff.symm)
  obtain ⟨o,he,ht⟩ := scanAll_spec hh
  rw [Fintype.card_coe] at ht
  have hx : o.getD (first G j) = direct G j := by
    cases o with
    | none => exact (he (direct G j) (forth G j)).elim
    | some i =>
      have hc : slot G i = j := he
      rw [← hc,back]
      rfl
  have hw := ht.map (fun o => o.getD (first G j))
  rw [hx] at hw
  exact hw

def invert (r : G → Fin G.card) : Flow W W (Fin G.card → G) :=
  everyAll (source r) (first G)

theorem invert_ok (G : Finset (Fin m)) (h : K → ℕ) (u : W K) :
    Holds (invert (slot G)) h u u (direct G) (G.card*(G.card*9+1)) 0 := by
  obtain ⟨t,ht,hw⟩ := everyAll_spec (P := fun j i => i = direct G j)
    (fun j => ⟨_,rfl,source_ok j h u⟩) (first G)
  rw [funext ht,Fintype.card_fin] at hw
  exact hw

structure Book (G : Finset (Fin m)) where
  localIndex : G → Fin G.card
  address : Fin G.card → G

def canonical (G : Finset (Fin m)) : Book G := ⟨slot G,direct G⟩

def Book.outer (t : Book G) (i : Line G.card) : Line m :=
  ((t.address i.1).val,i.2)

def Book.inner (t : Book G) (i : Line m) (hi : i.1 ∈ G) : Line G.card :=
  (t.localIndex ⟨i.1,hi⟩,i.2)

theorem outer_eq (G : Finset (Fin m)) : (canonical G).outer = label G := rfl

theorem inner_eq (G : Finset (Fin m)) (i : Line m) (hi : i.1 ∈ G) :
    label G ((canonical G).inner i hi) = i := by
  change ((direct G (slot G ⟨i.1,hi⟩)).val,i.2) = i
  rw [back]

def compute (G : Finset (Fin m)) : Flow W W (Book G) :=
  (ranks G).bind fun r => (invert r).map (Book.mk r)

def fee (n : ℕ) := 22*(n*n)

theorem compute_ok (G : Finset (Fin m)) (h : K → ℕ) (u : W K) :
    Holds (compute G) h u u (canonical G) (fee G.card) 0 := by
  have he := (ranks_ok G h u).bind (f := fun r => (invert r).map (Book.mk r))
    ((invert_ok G h u).map (Book.mk (slot G)))
  exact he.weaken (by unfold fee; nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) G.card]) le_rfl

theorem fee_le (h : Fintype.card (Line G.card) ≤ n) : fee G.card ≤ 6*(n*n) := by
  rw [line_size] at h
  have hs := Nat.mul_le_mul h h
  unfold fee
  nlinarith

end Rank2.Large.CompactIndex
