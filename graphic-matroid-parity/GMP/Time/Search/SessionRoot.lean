import GMP.Time.Search.SessionBook

/-!
# Setting up the unsplit root and its rank directory
-/

namespace GMP.Search.Wire.Session

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Parcel
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {o : Directory} {c f : ℕ}

abbrev Start := (Store × Film) × ℕ × ℕ × ℕ

def start (z : Start) : Run Pad :=
  Cost.bind (Cost.frame Canopy.new ((z.1,z.2.2.2),z.2.1,z.2.2.1,0,0)) fun t =>
  Cost.bind (Cost.frame VEB.seed ((t.1.1,t.2),t.1.2,1)) fun u => ret (u.1.1,u.1.2,u.2)

theorem start_checked : Checked Bit start := by
  certify_cost [Canopy.new_checked,VEB.seed_checked]

def first (s : Store) (K : ℕ) (v : Film) (h : ℕ) : Site := ⟨s,Canopy.root K 0 0,v,h⟩

variable {s : Store} {u : Film} {h : ℕ}

theorem only {i : ℕ} (z : (first s K u h).tree.node i) : i = 1 := by
  change 0 < i ∧ i < 2 at z
  omega

theorem first_current (c : ℕ) : (first s K u h).Current c := by
  intro i n
  rw [only n]
  exact Nat.zero_le _

theorem first_valid (p : GMP.Near.Physical s N K H) (g : Incidence s N) (r : 0 < K)
    (j : u.2 ≤ K) : (first s K u h).Valid N K H := by
  refine ⟨p,g,initial s r H 0 0,j,?_⟩
  intro i n l
  rw [only n] at l
  exact (l rfl).elim

theorem start_spec (p : GMP.Near.Physical s N K H) (g : Incidence s N) (r : 0 < K)
    (j : u.2 ≤ K) (t : 0 < u.1.1) (v : 0 < h) (e : roof H < 2^h) :
    ∃ m b d, start ((s,u),h,K,VEB.layers N) = (pad (first s K u h) m b,d) ∧
      Bound (first s K u h) N K H (fun _ => (1,1)) m b ∧
      d ≤ 225+16*h+378*VEB.layers N := by
  obtain ⟨m,x,l⟩ := Canopy.new_spec h K 0 0
  obtain ⟨w,c⟩ := VEB.seed_spec (VEB.layers N) 1
  refine ⟨m,_,16+16*h+((VEB.seed (VEB.layers N,1)).2+0+1)+1,?_,
    ⟨⟨first_valid p g r j,t,l⟩,Indexed.start p r 0 0,w,v,e,?_⟩,by omega⟩
  · simp only [start,Cost.frame,Cost.bind,x]
    rfl
  intro i j x y _
  rw [only x,only y]

end GMP.Search.Wire.Session

