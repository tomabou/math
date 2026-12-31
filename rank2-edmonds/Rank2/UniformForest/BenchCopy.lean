import Rank2.UniformForest.BenchShort

/-! Replacing an index by a finite ordinal controls the cost of the
ordinal arithmetic. It also requires rebuilding the maps from those
ordinals to the physical pivot positions. Carrying a composite lookup
function to the next round would retain the prior round's decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
namespace Rank2.UniformForest.Interior.Handover.Fresh
open Forest Forest.Epoch Online OnlineRename UniformDense
variable {I J : Type} {m p n : ℕ} {s : Lane m p}

/-- Both lookup and reconstruction use the compact ordinal code.
A cell reads one of the current disjoint summands, possibly inside
two extensions, and one entry of the earlier materialized vector. -/
@[noinline,nospecialize] def copy (ord : I ≃ Fin n) (f : I → J) :
    Run {g : I → J // g = f} :=
  let r := fill fun j => Run.step (f (ord.symm j)) 1024
  ⟨⟨r.val.get ∘ ord,by
      funext i
      have h := fill_ok (w:=1024) (b:=0)
        (f:=fun j => Run.step (f (ord.symm j)) 1024)
        (P:=fun j x => x = f (ord.symm j)) fun j => ⟨rfl,le_rfl,le_rfl⟩
      exact (h.val (ord i)).trans (by rw [ord.symm_apply_apply])⟩,
    r.work+16,r.peak⟩

theorem copied (ord : I ≃ Fin n) (f : I → J) (hn : n ≤ width m) :
    OnlineLocal.Charge (copy ord f) (fillW (width m) 1024+16) := by
  have h := fill_ok (w:=1024) (b:=0)
    (f:=fun j => Run.step (f (ord.symm j)) 1024)
    (P:=fun j x => x = f (ord.symm j)) fun j => ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨Nat.add_le_add_right (h.work.trans (by unfold fillW;omega)) 16,
    Nat.eq_zero_of_le_zero h.peak⟩

structure Tables (x : Resident s) where
  slots : {g // g = x.column.slots.get}
  rows : {g // g = x.column.value}
  cols : {g // g = x.finalMap}

@[macro_inline] def capture (x : Resident s) : Run (Tables x) :=
  let a := copy (Equiv.refl (Fin x.column.slots.size)) x.column.slots.get
  let b := copy x.rows.numbering.code x.column.value
  let c := copy x.cols.numbering.code x.finalMap
  ⟨⟨a.val,b.val,c.val⟩,a.work+b.work+c.work+64,max a.peak (max b.peak c.peak)⟩

def budget (m : ℕ) := 3*(fillW (width m) 1024+16)+64

theorem captured (x : Resident s) :
    OnlineLocal.Charge (capture x) (budget m) := by
  have a := copied (Equiv.refl (Fin x.column.slots.size)) x.column.slots.get
    (x.column.order.card.le.trans x.first)
  have b := copied x.rows.numbering.code x.column.value ((size x.rows).le.trans x.first)
  have c := copied x.cols.numbering.code x.finalMap ((size x.cols).le.trans x.second)
  refine ⟨?_,?_⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a.work b.work)
      c.work) 64).trans (by unfold budget; omega)
  · simp only [capture,a.peak,b.peak,c.peak,Nat.max_self]

@[macro_inline] def renew (x : Resident s) (t : Tables x) : Resident s :=
  { x with
    column := ⟨⟨x.column.slots.size,t.slots.val⟩,
      by rw [t.slots.property]; exact x.column.order,
      t.rows.val, fun i => (congrFun t.rows.property i).trans (x.column.correct i)⟩
    finalMap := t.cols.val
    finalOK := t.cols.property.trans x.finalOK }

theorem renewed (x : Resident s) (t : Tables x) : renew x t = x := by
  rcases t with ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
  rfl

def compactCost (m : ℕ) := 16*width m+136

/-- Creating an index on a consecutive interval is substantially
cheaper than creating an index on a general listing. -/
theorem interval [Fintype I] {key : Address I} (u : Indexed I key)
    (h : Fintype.card I ≤ width m) :
    OnlineLocal.Charge (compress u) (compactCost m) := by
  rw [compress_eq]
  refine ⟨?_, rfl⟩
  change (Listing.finUp (Fintype.card I) (Fintype.card I) le_rfl).work + 128 ≤ _
  apply (Nat.add_le_add_right (Listing.finUp_ok _ _ le_rfl).2.2.2.1 128).trans
  unfold compactCost
  omega

theorem enough (m : ℕ) :
    350+budget m+1+compactCost m+1+compactCost m+1 ≤
      350+cost (width m)+1+cost (width m)+1 := by
  have h : 1 ≤ limit (width m+1) := by unfold limit;omega
  have t := Nat.le_mul_of_pos_right (32768*(width m+1)) h
  unfold cost budget compactCost fillW
  omega

end Rank2.UniformForest.Interior.Handover.Fresh
