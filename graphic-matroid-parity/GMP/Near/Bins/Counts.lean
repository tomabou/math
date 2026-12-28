import GMP.Near.Radix.Position
import GMP.Shell.Groups

/-!
# Locating an occurrence in a sorted coordinate array

Each axis uses the same directory of owner offsets. This argument
proves its meaning independently of the order of tied coordinates.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Radix

variable {n i j u : ℕ} {a : Array ℕ} {d : Digit}

theorem read_at (p : Permutation n a) (hi : i < a.toList.length) :
    a.toList[i] = load a i := by
  have eq := p.read (show i < n by simpa [p.size] using hi)
  rw [List.getElem?_eq_getElem hi] at eq
  exact Option.some.inj eq

theorem perm (p : Permutation n a) : a.toList.Perm (List.range n) := by
  have nodup : a.toList.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro x y eq
    change a.toList[x.val] = a.toList[y.val] at eq
    rw [read_at p x.isLt,read_at p y.isLt] at eq
    exact Fin.ext (p.injective _ (by simpa [p.size] using x.isLt)
      _ (by simpa [p.size] using y.isLt) eq)
  rw [List.perm_ext_iff_of_nodup nodup List.nodup_range]
  intro k
  rw [List.mem_range]
  refine ⟨?_,p.member⟩
  rintro h
  obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp h
  rw [read_at p hx]
  exact p.valid _ (by simpa [p.size] using hx)

def Ordered (n : ℕ) (a : Array ℕ) (d : Digit) :=
  ∀ i j, i ≤ j → j < n → (d (load a i)).1 ≤ (d (load a j)).1

def offset (d : Digit) (n u : ℕ) := Buckets.offset d (List.range n) u

theorem offset_eq (p : Permutation n a) (d : Digit) (u : ℕ) :
    offset d n u = (a.toList.filter (fun x => decide ((d x).1 < u))).length :=
  ((perm p).filter _).length_eq.symm

theorem before (p : Permutation n a) (h : Ordered n a d) (hi : i < n)
    (lt : (d (load a i)).1 < u) : i < offset d n u := by
  let test := fun x => decide ((d x).1 < u)
  have eq : (a.toList.take (i+1)).filter test = a.toList.take (i+1) := by
    rw [List.filter_eq_self]
    intro x mem
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
    have le : k ≤ i := by rw [List.length_take] at hk; omega
    rw [List.getElem_take,read_at p]
    exact decide_eq_true (lt_of_le_of_lt (h k i le hi) lt)
  rw [offset_eq p d u,← List.take_append_drop (i+1) a.toList,List.filter_append,eq,
    List.length_append,List.length_take,Array.length_toList,p.size]
  omega

theorem after (p : Permutation n a) (h : Ordered n a d) (hi : i < n)
    (ge : u ≤ (d (load a i)).1) : offset d n u ≤ i := by
  let test := fun x => decide ((d x).1 < u)
  have eq : (a.toList.drop i).filter test = [] := by
    rw [List.filter_eq_nil_iff]
    intro x mem
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
    have lt : i+k < n := by rw [List.length_drop,Array.length_toList,p.size] at hk; omega
    rw [List.getElem_drop,read_at p]
    exact fun pass => (ge.trans (h i _ (Nat.le_add_right _ _) lt)).not_gt (of_decide_eq_true pass)
  rw [offset_eq p d u,← List.take_append_drop i a.toList,List.filter_append,eq,List.append_nil]
  exact (List.length_filter_le _ _).trans (by simp [List.length_take])

theorem position_iff (p : Permutation n a) (h : Ordered n a d) (hi : i < n) :
    offset d n u ≤ i ∧ i < offset d n (u+1) ↔ (d (load a i)).1 = u := by
  constructor
  · rintro ⟨le,lt⟩
    have low : u ≤ (d (load a i)).1 := le_of_not_gt (fun g => le.not_gt (before p h hi g))
    have high := lt_of_not_ge (fun g : u+1 ≤ (d (load a i)).1 => lt.not_ge (after p h hi g))
    omega
  intro eq
  exact ⟨after p h hi eq.ge,before p h hi (Nat.lt_succ_of_le eq.le)⟩

end GMP.Near.Bins
