import GMP.Tour.Probe
import GMP.Tour.ChangeBasis

/-!
# Reading one entry of the current fundamental matrix

The arguments are one-based physical edge names. An inactive column
uses its two stationary vertex visits, so no separate endpoint table
is required at query time.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit

def tokens (V e : ℕ) :=
  Cost.bind (Cost.sub e 1) fun i =>
  Cost.bind (Cost.mul 2 i) fun offset =>
  Cost.bind (Cost.add V offset) fun left =>
  Cost.bind (Cost.add left 1) fun right => ret (left,right)

def access (d : Data) (e j : ℕ) :=
  Cost.bind (tokens d.1.2.1 e) fun x =>
  Cost.bind (tokens d.1.2.1 j) fun y =>
  probe (current d) x.1 x.2 y.1 y.2

theorem checkedAccess :
    Checked Bit (fun z : Data × ℕ × ℕ => keep z (access z.1 z.2.1 z.2.2)) := by
  unfold access
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  have read := ((checkedCurrent (F := Bit)).left (X := ℕ × ℕ) |>.left (X := ℕ × ℕ)
    |>.left (X := ℕ × ℕ))
  have work := checkedProbe read (.fst (.snd (.fst .arg))) (.snd (.snd (.fst .arg)))
    (.fst (.snd .arg)) (.snd (.snd .arg))
  have mv : Move Bit (fun z : ((Data × ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => z.1.1) := by certify_cost
  exact checkedKeepMove work mv

theorem tokens_eq (V i : ℕ) : tokens V (i+1) = ((arc V i false,arc V i true),8) := rfl

def accessCost (bits : ℕ) := 40+4*(travelCost bits+3)

variable {n m Q bits t : ℕ} {G : Instance (Fin n) (Fin m)}
    {d : Data} {r : Times} {onTree : ℕ → Bool} {rot : ℕ → ℕ}

theorem Snapshot.access_spec (h : Snapshot G Q bits t rot onTree r d)
    {I J : Type} {a : I → ℕ} {b : J → ℕ} (i : I) (j : J)
    (hi : a i < 2*m+n) (hj : b j < 2*m+n) :
    let z := access d (a i+1) (b j+1)
    z.1 = table n (r t) a b i j ∧ z.2 ≤ accessCost bits := by
  have lt (e : ℕ) (he : e < 2*m+n) : ∀ c, arc (n+1) e c < room n m :=
    fun c => arc_lt _ he c
  obtain ⟨v,c⟩ := probe_spec h.current_spec (lt _ hi false) (lt _ hi true)
    (lt _ hj false) (lt _ hj true)
  simp only [access,h.header,tokens_eq,Cost.bind]
  exact ⟨v,by unfold accessCost; omega⟩

theorem access_le (hn : 0 < n) : accessCost (depth n) ≤ 2976*Time.width n^2 := by
  have := travel_le hn
  have := Time.width_pos hn
  have positive : 0 < Time.width n^2 := by positivity
  unfold accessCost
  omega

end GMP.Tour.History
