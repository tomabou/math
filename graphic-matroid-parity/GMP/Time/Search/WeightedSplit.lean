import GMP.Time.Search.Thirds

/-!
# Weighted split, with implementation cost and exact guarantees

The word "weight" in this module means the number of delivered
marks, including repeated arrivals at the same leaf rank.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

structure Balanced (s : Store) (K H : ℕ) (p : Shape) (T : Multiset ℕ) (q : Group) : Prop where
  valid : ∀ j < 5, Good s K (part q j)
  progress : ∀ j < 5, height s H p < height s H (part q j)
  cover : ∀ e, region s p e → ∃! j, j < 5 ∧ region s (part q j) e
  inside : ∀ j < 5, ∀ e, region s (part q j) e → region s p e
  balanced : ∀ j < 5, Large s (part q j) → 3*mass (region s (part q j)) T ≤ 2*T.card

abbrev Task := ((Store × ℕ) × Shape) × Array ℕ

def thirds (a : Array ℕ) :=
  Cost.bind (Cost.size a) fun n =>
  Cost.bind (Cost.div n 3) fun i =>
  Cost.bind (Cost.mul 2 n) fun d =>
  Cost.bind (Cost.div d 3) fun j =>
  Cost.bind (Cost.read a i 0) fun e =>
  Cost.bind (Cost.read a j 0) fun f =>
  ret (e,f)

def splitSorted (x : Task) :=
  Cost.bind (thirds x.2) fun pair => carve (x.1.1,x.1.2,pair)

def divide (x : Task) : Run (Store × Group) :=
  Cost.bind (Cost.frame Tournament.sort x) fun y =>
  Cost.bind (splitSorted y) fun q =>
  ret (y.1.1.1,q)

theorem thirds_expr : Expr Bit thirds := by certify_cost
theorem splitSorted_expr : Expr Bit splitSorted := by certify_cost [thirds_expr,carve_expr]
theorem divide_checked : Checked Bit divide := by
  unfold divide
  certify_cost [Tournament.sort_checked,splitSorted_expr]

theorem thirds_eq (a : Array ℕ) :
    thirds a = ((load a (a.size/3),load a (2*a.size/3)),12) := rfl

theorem splitSorted_spec (s : Store) (N : ℕ) (p : Shape) (a : Array ℕ) :
    let z := splitSorted (((s,N),p),a)
    z.1 = group s N p (load a (a.size/3)) (load a (2*a.size/3)) ∧ z.2 ≤ 97 := by
  obtain ⟨eq,cost⟩ := carve_spec s N p (load a (a.size/3)) (load a (2*a.size/3))
  simp only [splitSorted,Cost.bind,thirds_eq,eq]
  exact ⟨trivial,by omega⟩

theorem divide_eq (s : Store) (N : ℕ) (p : Shape) (a : Array ℕ) :
    let b := (Tournament.sort a).1
    let z := divide (((s,N),p),a)
    z.1 = (s,group s N p (load b (b.size/3)) (load b (2*b.size/3))) ∧
      z.2 ≤ Tournament.cost a.size+99 := by
  obtain ⟨eq,bill⟩ := splitSorted_spec s N p (Tournament.sort a).1
  have price := (Tournament.sort_spec a).2
  simp only [divide,Cost.bind,Cost.frame,ret,eq]
  exact ⟨trivial,by omega⟩

variable {s : Store} {N K H : ℕ} {p : Shape} {a : Array ℕ}

theorem choose_thirds (l : GMP.Near.Physical s N K H) (g : Good s K p)
    (big : Large s p) (nonempty : 0 < a.size) (inside : ∀ e ∈ a.toList, region s p e)
    (ord : a.toList.Pairwise (· ≤ ·)) :
    Balanced s K H p ↑a.toList (group s N p (load a (a.size/3)) (load a (2*a.size/3))) := by
  have n : 0 < a.toList.length := by simpa using nonempty
  have hi : a.toList.length/3 < a.toList.length := by omega
  have hj : 2*a.toList.length/3 < a.toList.length := by omega
  have lower : load a (a.size/3) = a.toList[a.toList.length/3] := by
    simp [load_eq (by omega : a.size/3 < a.size)]
  have upper : load a (2*a.size/3) = a.toList[2*a.toList.length/3] := by
    simp [load_eq (by omega : 2*a.size/3 < a.size)]
  rw [lower,upper]
  have split := refines l g big (inside _ (List.getElem_mem hi)) (inside _ (List.getElem_mem hj))
    (monotone ord hi hj (by omega))
  refine ⟨fun j h => (split.each j h).ok,fun j h => (split.each j h).progress,
    fun x => (split.single x).1,fun j h x => (split.single x).2 j h,?_⟩
  exact fun j h a => light_bound ord n rfl rfl (split.each j h).weight a

theorem divide_spec (l : GMP.Near.Physical s N K H) (g : Good s K p)
    (big : Large s p) (nonempty : 0 < a.size) (inside : ∀ e ∈ a.toList, region s p e) :
    let z := divide (((s,N),p),a)
    z.1.1 = s ∧ Balanced s K H p ↑a.toList z.1.2 ∧
      z.2 ≤ 129+a.size*(74+40*Time.width a.size) := by
  obtain ⟨eq,bill⟩ := divide_eq s N p a
  simp only [eq]
  have perm := Tournament.perm a
  have pos : 0 < (Tournament.sort a).1.size := by
    simpa using ((show 0 < a.toList.length by simpa using nonempty).trans_eq perm.length_eq.symm)
  refine ⟨trivial,?_,by unfold Tournament.cost at bill; omega⟩
  rw [← Multiset.coe_eq_coe.mpr perm]
  exact choose_thirds l g big pos (fun x h => inside x (perm.mem_iff.mp h)) (Tournament.sorted a)

end GMP.Search.Parcel

