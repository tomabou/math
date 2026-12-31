import Rank2.Forest.RoadBuild
import Rank2.Forest.LeadHit

/-! The logarithmic path queries access the previously decoded ancestor
table. We prove equality with the abstract parent search on reachable labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Road
open Internal Circuit PairScan

variable {m : ℕ} {J K : Type} [Field K] {D S : Support m} {T : Tree S}
    {A : Wire} {a : Left m K} {C : Mid m K} {b : Right m K}
    {R : Matrix (Line m) J K} {z : Sample A m (Option J)}
    {p q : Bank A Unit (Line m)} {L : Lead m J} {t : ListUp m} {n : ℕ}

def atLevel (t : ListUp m) (k : ℕ) (i : Fin m) :=
  if h : k < levels m then t ⟨k,h⟩ i else i

def Usable (t : ListUp m) (T : Tree S) :=
  ∀ k, k < levels m → ∀ i, S i = true → atLevel t k i = T.jump k i

theorem compatible {f : Fin m → Fin m} (hf : ∀ i, S i = true → f i = T.parent i) :
    Usable (result f) T := by
  have he (k : ℕ) (i : Fin m) (hi : S i = true) : Products.above f k i = T.jump k i := by
    induction k generalizing i with
    | zero => exact hf i hi
    | succ k ih =>
      rw [Products.above,Tree.jump,ih i hi,ih _ (T.jump_stays k hi)]
  intro k hk i hi
  rw [atLevel,dite_eq_left hk]
  exact he _ _ hi

def dive (t : ListUp m) (T : Tree S) (p q : Bank A Unit (Line m)) :
    ℕ → Fin m → Select A (Guide m J)
  | 0,i => .label (Lead.line (atLevel t 0 i) i)
  | n+1,i =>
    .branch (Lead.compare p q T.root (atLevel t n i)) (dive t T p q n i)
      (dive t T p q n (atLevel t n i))

def trace (t : ListUp m) (T : Tree S) (p q : Bank A Unit (Line m)) (n : ℕ) (G : Guide m J) :
    List (Fin m) → Select A (Guide m J)
  | [] => .label G
  | i::l => .branch (Lead.compare p q T.root i) (trace t T p q n G l) (dive t T p q n i)

def route (t : ListUp m) (T : Tree S) (p q : Bank A Unit (Line m)) (n : ℕ) (L : Lead m J) :
    Select A (Guide m J) :=
  .branch (Lead.compare p q T.root T.root)
    (trace t T p q n L.accept L.sites) (.label (Lead.line T.root T.root))

theorem dive_eq (ht : Usable t T) (hn : n ≤ levels m) {i : Fin m} (hi : S i = true) :
    dive (J:=J) t T p q n i = Lead.dive T p q n i := by
  induction n generalizing i with
  | zero =>
    rw [dive,Lead.dive,ht 0 (Nat.zero_lt_succ _) i hi,Tree.jump]
  | succ n ih =>
    rw [dive,Lead.dive,ht n hn i hi,ih (by omega) hi,ih (by omega) (T.jump_stays n hi)]

theorem trace_eq (ht : Usable t T) (hn : n ≤ levels m) {G : Guide m J} {l : List (Fin m)}
    (hl : ∀ i ∈ l, S i = true) :
    trace t T p q n G l = Lead.trace T p q n G l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [trace,Lead.trace,ih (fun j hj => hl j (by simp [hj])),dive_eq ht hn (hl i (by simp))]

theorem route_eq (ht : Usable t T) (hn : n ≤ levels m) (hl : L.Valid D T a C b R) :
    route t T p q n L = Lead.route T p q n L := by
  rw [route,Lead.route,trace_eq ht hn hl.inside]

def hit (t : ListUp m) (D : Support m) (T : Tree S) (z : Sample A m (Option J))
    (q : Bank A Unit (Line m)) (n : ℕ) (L : Lead m J) :
    Select A (Memo J D S) :=
  (route t T z.a q n L).bind (two D S z)

theorem hit_eq (ht : Usable t T) (hn : n ≤ levels m) (hl : L.Valid D T a C b R) :
    hit t D T z q n L = PairScan.hit D T z q n L := by
  rw [hit,PairScan.hit,route_eq ht hn hl]

end Road
end Rank2.Forest
