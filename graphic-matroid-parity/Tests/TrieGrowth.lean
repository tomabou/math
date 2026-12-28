import Tests.TrieTrace
import GMP.Queries.Keys.Register

/-!
# Charging unused capacity on comparison-index insertions

The directory grows on every insertion, including repeated keys.
This accounts for the arrays as well as the traversal itself.
-/

namespace GMP.Queries.TrieChecks

open GMP.Execution GMP.Structures Keys

variable {M D h c : ℕ} {k : Format} {s : Buckets.Data}
  {l r : List (Buckets.Item k)} {x : Buckets.Item k}

def cells (s : Buckets.Data) := s.1.2.size + s.2.1.size + s.2.2.size

theorem size (a : Buckets.Spec M D h c s l) : cells s = 4*(c+1) + 2*M := by
  obtain ⟨_,v,_⟩ := a.ring.linked
  rw [cells,a.valid.length,v.left.1,v.right.1]
  omega

theorem first (M D h : ℕ) (k : Format) :
    cells (Buckets.start (M,D)).1 = 4*(D+1)+2*M :=
  size (Buckets.start_spec M D h k).1

/-- The store count here is that of the trie traversal. Before it starts,
four scalar cells have already been added for every bit of the key. -/
theorem insertion (a : Buckets.Spec M D h c s l)
    (row : x.1 < M) (tag : x.2.1 < D) (free : x.1 ∉ l.map Prod.fst) :
    let u := Buckets.reserve (h*k.width,s)
    let t := (lookup k).eval (((true,h),x.2.2),x.2.1+1,u.1.1)
    let z := Buckets.insert k (((M,h),x),s)
    cells u.1 = cells s+4*(h*k.width) ∧ cells z.1 = cells u.1 ∧
      z.1.1 = t.1.2 ∧ t.2.count .load = h*k.width ∧ t.2.count .store ≤ h*k.width ∧
      z.2 = 21 + (39*h+2)*k.width + 3*t.2.count .store := by
  let n := h*k.width
  let u := Buckets.reserve (n,s)
  let w : Format.Lookup k := (((true,h),x.2.2),x.2.1+1,u.1.1)
  let t := (lookup k).eval w
  let z := Buckets.insert k (((M,h),x),s)
  obtain ⟨v,eq,cost⟩ := a.reserve n
  have stored : Buckets.Spec M D h (c+n) z.1 (x::l) := (a.insert row tag free).1
  have reserve : cells u.1 = cells s+4*n := by
    rw [size v,size a]
    omega
  have unchanged : cells z.1 = cells u.1 := (size stored).trans (size v).symm
  have root : x.2.1+1 ≤ u.1.1.1 := tag.trans_le v.roots
  have room : u.1.1.1+n ≤ c+n := Nat.add_le_add_right (eq.le.trans a.valid.space) _
  have bound : (k.find w).2 + 1 ≤ (19*h+2)*k.width :=
    (Format.find_spec (add := true) v.valid root (fun _ => Nat.succ_pos _) (fun _ => room) x.2.2).2
  obtain ⟨result,loads,bill⟩ := traversal k w
  have count : (k.find w).2 + 1 = (16*h+2)*k.width+3*t.2.count .store := by
    rw [← result]
    exact bill
  have step : u.2 = 23*(h*k.width)+1 := cost
  have total : z.2 = 1+(1+(u.2+((k.find w).2+15+1)+1)+1)+1 := rfl
  have same : z.1.1 = (k.find w).1.2 := rfl
  rw [← result] at same
  refine ⟨reserve,unchanged,same,loads,?_,?_⟩
  · change t.2.count .store ≤ h*k.width
    simp only [Nat.add_mul,Nat.mul_assoc] at bound count
    omega
  · change z.2 = 21+(39*h+2)*k.width+3*t.2.count .store
    simp only [Nat.add_mul,Nat.mul_assoc] at count ⊢
    omega

theorem deletion (a : Buckets.Spec M D h c s (l++x::r)) :
    let z := Buckets.erase (x.1,s)
    z.1.1 = s.1 ∧ cells z.1 = cells s ∧ z.2 = 15 :=
  ⟨rfl,(size a.erase).trans (size a).symm,rfl⟩

end GMP.Queries.TrieChecks
