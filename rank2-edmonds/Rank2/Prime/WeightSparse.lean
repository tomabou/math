import Rank2.Prime.WeightPack

/-! Removing certified endpoint neighborhoods and checking sparse intersections after the last removal. -/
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
variable {y : Bins m K}

def Pending (r : Rule) (W : Cells m K) (S : Set (Fin m)) :=
  ∀ ⦃i j k⦄, r.Bad W i j k → i ∈ S ∧ j ∈ S

def trim (W : Cells m K) (S : Set (Fin m)) (v : Fin m) := S \ neighbors W S v

omit [DecidableEq K] in
theorem Pending.trimmed (hw : Standard W) (hr : r.Assumes W)
    (h : Pending r W S) (hc : Covers r W v) :
    Pending r W (trim W S v) :=
  fun _ _ _ hb => ⟨⟨(h hb).1,fun ht => hc ht.2 hb⟩,
    (h hb).2,fun ht => hc ht.2 (swap_bad hw hr hb)⟩

omit [DecidableEq K] in
theorem size_trim (W : Cells m K) (S : Set (Fin m)) (v : Fin m) :
    (trim W S v).ncard + (neighbors W S v).ncard = S.ncard :=
  Set.ncard_sdiff_add_ncard_of_subset (show neighbors W S v ⊆ S from fun _ ht => ht.1)

def tableF (d m : ℕ) : Code (Grid d m) (TableW m) := .seq .fst (front d m)

def prune (d : ℕ) (v i : Fin m) : Code (Grid d m) Flag :=
  both (.atIdx (.seq .fst .snd) i) (opposite (edge (tableF d m) (.addr i) (.addr v)))

def remove (d : ℕ) (v : Fin m) : Code (Grid d m) (Deck d m) :=
  .pair (.seq .fst .fst) (.tab (prune d v))

def removeW (m : ℕ) := m*(frame+2)
def removeH (h : ℕ) := max h (roof frame h)

theorem remove_ok (h₀ : Small g h z W) (S : Set (Fin m)) (v : Fin m) (y : Bins m K) :
    Cost g (remove d v) (deck z W S,y) (deck z W (trim W S v))
      (removeW m) (removeH h) := by
  have ht (i : Fin m) : Tests g (prune d v i) (deck z W S,y)
      (i ∈ trim W S v) frame (roof frame h) := by
    apply test (h₀.grid S y)
    · simp [prune,tableF,front,edge,getH,box,Code.get,Code.atIdx,opposite,both,cap,frame]
    rw [prune,val_both,val_opposite,edge_iff]
    change included S i = true ∧ ¬Edge W i v ↔ i ∈ S ∧ ¬ (i ∈ S ∧ Edge W i v)
    rw [mem_included]
    tauto
  have hp := (Cost.fst (D := Bins m) (h₀.deck S) y).left
  exact (hp.pair (Cut.tab_mask (S := trim W S v) ht)).weaken (by simp [removeW]) le_rfl

abbrev SparseSet (m n : ℕ) := Fin m × Fin n × Fin n

def place (d : ℕ) (o k : Fin m) (l : Fin n) : SelectV (Grid d m) m :=
  .read (.seq (.atIdx .snd k) .snd) (.bounded (.number l.val) o)

theorem readPlace (o k i : Fin m) (S : Set (Fin m)) (y : Bins m K)
    (hi : i.val < n) :
    val (place d o k (⟨i.val,hi⟩ : Fin n)) (deck z W S,y) = (y k).2 i := by
  rw [place,val_read,val_seq,val_snd,val_atIdx,val_snd]
  have he : val (A := Grid d m) (K := K) (Code.bounded (.number i.val) o) (deck z W S,y) = i := by
    change (if h : i.val < m then (⟨i.val,h⟩ : Fin m) else o) = i
    rw [dite_eq_left i.isLt]
  rw [he]

def sparse (d n : ℕ) (o : Fin m) (r : Rule) : Code (Grid d m) (Result m) :=
  sweep (tableF d m)
    (fun b : SparseSet m n => place d o b.1 b.2.1)
    (fun b => place d o b.1 b.2.2)
    (fun b => .addr b.1) r (word false o o o)

def sparseW (m n : ℕ) := sweepW (m*(n*n)) 4
def sparseH (h : ℕ) := sweepH h 0

theorem sparse_ok (h₀ : Small g h z W) (hp : Pending r W S) (hy : Layout W S y)
    (o : Fin m) (hn : ∀ k, ¬ n ≤ (y k).1) :
    Yields g (sparse d n o r) (deck z W S,y) (Found (r.Bad W)) (sparseW m n)
      (sparseH h) := by
  have he : Fintype.card (SparseSet m n) = m*(n*n) := by simp [SparseSet]
  unfold sparse sparseW
  rw [←he]
  apply Yields.imp _ (fun _ => finish)
  apply sweep_ok (h₀.grid S y) (by simp [tableF,front,cap,frame]) rfl
  · intro i; simp [place,Code.atIdx,cap,frame]
  · intro i; simp [place,Code.atIdx,cap,frame]
  · intro i; simp [cap,frame]
  intro hh
  apply stop
  intro i j k hb
  have hi : i ∈ neighbors W S k := ⟨(hp hb).1,hb.2.1⟩
  have hj : j ∈ neighbors W S k := ⟨(hp hb).2,hb.2.2.1⟩
  obtain ⟨a,ha,ha'⟩ := (hy k).2.onto i hi
  obtain ⟨b,hhb,hb'⟩ := (hy k).2.onto j hj
  have hu : (neighbors W S k).ncard < n := (hy k).1 ▸ lt_of_not_ge (hn k)
  have hu' := hh (k,⟨a.val,ha.trans hu⟩,⟨b.val,hhb.trans hu⟩)
  dsimp only at hu'
  rw [readPlace,readPlace,ha',hb',val_addr] at hu'
  exact hu' hb

end Weight

end Rank2.Prime
