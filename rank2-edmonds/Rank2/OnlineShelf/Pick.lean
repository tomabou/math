import Rank2.OnlineShelf.Slots

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.OnlineShelf
open Online Online.Ordinal
open Forest Forest.Bristle Forest.Space Meso.Delay Code Run Internal Internal.Bundle
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}
open scoped Classical
variable {p : ℕ} {Y : Memory m p}

variable [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] {h h' : ℕ}
    {ε D : ℝ} {P : Polynomial ℕ} {e : I → Line m} {r : Bristle.Index Y}
    {g : Gauge K} {U : Matrix I (Line m) K} {L : Matrix (Fin n) (Line m) K}
    {C : Mid m K} {R : EntryTable m p K} {q : Handler m n p a} {x : Held m n p a K}

variable {S : Finset Y.nodes} {z : A K} {u : Code A (Cells Y r S)}

def transport (Y : Memory m p) (r : Bristle.Index Y) {u v : Option Y.nodes}
    (h : u = v) (p : Code A (wire Y r u)) : Code A (wire Y r v) := h ▸ p

theorem transport_ok {t l : Option Y.nodes} (h : t = l) {f : Code A (wire Y r t)}
    (hp : Meets (f.run (height g) z) (value C r t) 0 0) :
    Meets ((transport Y r h f).run (height g) z) (value C r l) 0 0 := by
  subst l
  exact hp

def pick (r : Bristle.Index Y) (S : Finset Y.nodes) (j : Y.nodes)
    (hj : j ∈ S) : Code (Cells Y r S) (Faces Y r j) :=
  transport Y r (live S hj)
    (OnlineBundle.get (fun i => wire Y r (locate Y S i)) (root Y j)
      (OnlineFast.depth 2 m) 0 (Nat.zero_le _) (fits ..))

theorem pick_ok (j : Y.nodes) (hj : j ∈ S) :
    Meets ((pick r S j hj).run (height g) (array C r S))
      (C.submatrix (atLine (Component.points (Y.forest.set j))) (columns Y r j)) 0 0 :=
  transport_ok (C:=C) (live S hj) (OnlineBundle.get_ok
    (y:=fun i => value C r (locate Y S i)) _ _ _ _ _)

def row (Y : Memory m p) (j : Y.nodes) (i : Line m) (hi : Y.forest.set j i.1 = true) :
    Line (count (Y.forest.set j)) :=
  (Component.locate (Component.points_cover _) i.1 hi,i.2)

def col (Y : Memory m p) (r : Bristle.Index Y) (j : Y.nodes)
    (t : Fin (r j).1) (l : Line m) : Line (r j).1 :=
  (t,if l = (r j).2 t then 0 else 1)

theorem column_ok {j : Y.nodes} {t : Fin (r j).1} {l : Line m}
    (hl : l ∈ Meso.Cache.needs Y {(r j).2 t}) : columns Y r j (col Y r j t l) = l := by
  simp only [Meso.Cache.needs,Finset.image_singleton,Finset.mem_union,Finset.mem_singleton] at hl
  by_cases he : l = (r j).2 t
  · simp [columns,col,he]
  · simp [columns,col,he,←hl.resolve_left he]

def panel (r : Bristle.Index Y) (S : Finset Y.nodes) (u : Code A (Cells Y r S))
    (j : Y.nodes) (hj : j ∈ S) (t : Fin (r j).1) : Bank A (Line m) (Line m) :=
  fun i l => if hi : Y.forest.set j i.1 then
    Code.get (.seq u (pick r S j hj)) (row Y j i hi) (col Y r j t l)
    else .lit false

theorem shows (ha : Meets (u.run (height g) z) (array C r S) 0 0)
    (hc : Small g h C) (j : Y.nodes) (hj : j ∈ S)
    (t : Fin (r j).1) (i : Line m) (hi : Y.forest.set j i.1 = true)
    (l : Line m) (hl : l ∈ Meso.Cache.needs Y {(r j).2 t}) :
    Gives g (panel r S u j hj t i l) z (C i l) 4 h := by
  have hp := get_meets (M:=C.submatrix (atLine (Component.points (Y.forest.set j)))
      (columns Y r j)) (row Y j i hi) (col Y r j t l)
      (seq_meets ha (pick_ok (r:=r) j hj))
  rw [Matrix.submatrix_apply,column_ok hl,
      show atLine (Component.points (Y.forest.set j)) (row Y j i hi) = i by
        simp [atLine,row]] at hp
  rw [panel,dite_eq_left hi]
  exact ⟨hp.weaken le_rfl (Nat.zero_le _),hc _ _⟩

end Rank2.OnlineShelf

