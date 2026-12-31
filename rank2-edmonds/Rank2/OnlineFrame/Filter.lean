import Rank2.OnlineFrame.Packed
import Rank2.Online.Range

/-! Filter a physical range exactly once. The selected list can be
reused for every row of a materialized table. -/
set_option autoImplicit false
namespace Rank2.OnlineFrame
open Online Address
variable {I : Type} {P : I → Prop}

def scan (P : I → Prop) [DecidablePred P] : List I → Run (List (Subtype P))
  | [] => .step [] 8
  | i::l =>
    let q := scan P l
    .step (if h : P i then ⟨i,h⟩::q.val else q.val) (q.work + 64)

theorem scan_mem [DecidablePred P] (l : List I) (x : Subtype P) :
    x ∈ (scan P l).val ↔ x.val ∈ l := by
  induction l with
  | nil => simp [scan,Run.step]
  | cons i l ih =>
    rw [scan]
    by_cases h : P i
    · simp only [Run.step,dite_eq_left h,List.mem_cons,ih,Subtype.ext_iff]
    · have hx : x.val ≠ i := fun e => h (e ▸ x.property)
      simp [Run.step,h,hx,ih]

theorem scan_work (P : I → Prop) [DecidablePred P] (l : List I) :
    (scan P l).work = l.length*64 + 8 ∧ (scan P l).peak = 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [scan,List.length_cons,Run.step,Nat.succ_mul]
    exact ⟨by omega,trivial⟩

variable [Address I]

theorem scan_sorted (P : I → Prop) [DecidablePred P] (l : List I) (h : Sorted l) :
    Sorted (scan P l).val := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.pairwise_cons.mp h
    simp only [scan,Run.step]
    split
    · exact List.pairwise_cons.mpr ⟨fun x hx => hi x.val ((scan_mem l x).mp hx),ih ht⟩
    exact ih ht

structure Range (I : Type) [Address I] where
  items : List I
  order : Sorted items
  full : ∀ i, i ∈ items

namespace Range

@[instance_reducible] def listing (s : Range I) : Listing I where
  fee := 1
  empty := s.items.isEmpty
  make _ := .step s.items 8
  test := by simp [Run.step]
  sorted := s.order
  all := s.full
  work := (Nat.le_add_left 8 (16*s.items.length)).trans (Listing.base_fee _)
  peak := rfl

theorem length (s : Range I) [Fintype I] : s.items.length = Fintype.card I :=
  @Listing.length I _ s.listing _

def index (s : Range I) := pack s.items s.order s.full

theorem index_ok (s : Range I) [Fintype I] :
    s.index.work ≤ span I + 48*Fintype.card I + 64 ∧ s.index.peak=0 :=
  ⟨(pack_ok _ s.order s.full).1.trans_eq (by rw [s.length]), rfl⟩
end Range

variable [Listing I]

def filterRange (P : I → Prop) [DecidablePred P] : Run (Range (Subtype P)) :=
  let q := Listing.make (I:=I) ()
  let t := scan P q.val
  let u : Range (Subtype P) :=
    ⟨t.val,scan_sorted _ _ (Listing.sorted (I:=I)),fun i =>
      (scan_mem _ _).mpr (Listing.all i.val)⟩
  .step u (q.work+t.work+24)

theorem filter_work [Fintype I] (P : I → Prop) [DecidablePred P] :
    (filterRange P).work ≤ listCost (Listing.fee I+1) (Fintype.card I) ∧
    (filterRange P).peak = 0 := by
  have ht : 1 ≤ limit (Fintype.card I) := by unfold limit;omega
  have hu := Nat.mul_le_mul_right (Fintype.card I+1) ht
  have h := listing_fee (I:=I)
  simp only [filterRange,Run.step,(scan_work P _).1,Listing.length,listCost] at *
  rw [Nat.succ_mul (Listing.fee I),Nat.mul_assoc 512]
  rw [Nat.mul_assoc 512] at h
  exact ⟨by omega,trivial⟩

end Rank2.OnlineFrame
