import Rank2.UniformForest.Scatter

/-! A stable packed directory for one partial function between finite
intervals. The actual arrays include the reverse index, permitting
bidirectional reindexing at constant access cost. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

namespace Slots
variable {x : Owners n m} {i j : Fin n} {r s : Fin m}

structure Book (n m : ℕ) where
  owners : Owners n m
  counts : Positions n m
  offsets : RowBase m
  data : Flat n

structure Book.Valid (d : Book n m) : Prop where
  ranks : Prefix d.owners n d.counts
  offsets : Starts d.owners m d.offsets
  put : Scattered d.owners n d.data

def build (x : Owners n m) : Run (Book n m) :=
  pass (ranks x) fun a =>
  pass (offsets a) fun b =>
  pass (scatter x a b) fun z =>
    .step ⟨x,a,b,z⟩ 12

def buildW (n m : ℕ) := 79*n+37*m+104

theorem build_ok (x : Owners n m) :
    Post (build x) (buildW n m) 0 (fun d => d.owners=x ∧ d.Valid) := by
  have h₁ := ranks_ok x
  have h₂ := offsets_ok h₁.val
  have h₃ := scatter_ok h₁.val h₂.val
  refine ⟨⟨rfl,h₁.val,h₂.val,h₃.val⟩,?_,
    max_le h₁.peak (max_le h₂.peak (max_le h₃.peak le_rfl))⟩
  have hw := h₁.work
  have hv := h₂.work
  have hu := h₃.work
  simp only [ranksW,offsetsW,scatterW,buildW,build,pass,Run.step] at hw hv hu ⊢
  omega

namespace Book
variable {d : Book n m}

def count (d : Book n m) (r : Fin m) : ℕ := d.counts.size.get r

def find (d : Book n m) (r : Fin m) (i : Fin n) : Run (Option ℕ) :=
  .step (if d.owners.get i = some r then some (d.counts.index.get i) else none) 20

def row (d : Book n m) (r : Fin m) (k : ℕ) : Run (Option (Fin n)) :=
  let j := d.offsets.2.get r+k
  if h : k < d.count r ∧ j < n then .step (d.data.get ⟨j,h.2⟩) 24
  else .step none 20

theorem row_time (d : Book n m) (r : Fin m) (k : ℕ) :
    (d.row r k).work ≤ 24 ∧ (d.row r k).peak = 0 := by
  unfold row
  dsimp only
  split <;> simp [Run.step]

namespace Valid

theorem count_eq (h : d.Valid) (r : Fin m) :
    d.count r = seen d.owners r.val n := h.ranks.size r

theorem find_eq (h : d.Valid) (hi : d.owners.get i = some r) :
    (d.find r i).val = some (seen d.owners r.val i.val) := by
  simp only [find,Run.step,ite_eq_left hi,h.ranks.index i i.isLt r hi]

theorem position (h : d.Valid) (hi : d.owners.get i = some r) :
    (d.row r (seen d.owners r.val i.val)).val = some i := by
  have ht := seen_lt hi i.isLt
  rw [← h.count_eq] at ht
  simp only [row,h.offsets.stored r r.isLt,
    dite_eq_left (And.intro ht (show start d.owners r.val+seen d.owners r.val i.val < n from
      place_bound hi)),Run.step]
  exact h.put _ i.isLt _ hi

theorem specified (h : d.Valid) (r : Fin m) {k : ℕ} (hk : k < d.count r) :
    ∃ i : Fin n, (d.row r k).val = some i ∧ d.owners.get i = some r ∧
      (d.find r i).val = some k := by
  rw [h.count_eq] at hk
  obtain ⟨i,_,hi,rfl⟩ := seen_hit d.owners r le_rfl hk
  exact ⟨i,h.position hi,hi,h.find_eq hi⟩

end Valid
end Book
end Slots
end Rank2.UniformForest
