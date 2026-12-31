import NR53.History
import NR53.DoublePivot

/-! Probe one leg of a pair, returning a pivot if it is nonzero.
The guard handles the absence of live unit rows. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}
variable [DecidableEq F] {x : Input F} {u v : Answer}
variable {c : Cache F} {s : Mem Bool} {w : Mem F}

def Marks (s : Mem Bool) (S : Selection r) := ∀ l : Fin r, s l.val = true ↔ l ∈ S

theorem Marks.erase (h : Marks s S) (l : Fin r) :
    Marks (store s l.val false) (S.erase l) := by
  intro k
  by_cases e : k = l
  · subst k;simp
  · rw [store_other _ _ (mt Fin.ext e),h,mem_erase,and_iff_right e]

def good (s : Mem Bool) (w : Mem F) (l : ℕ) := s l && !(decide (w l = 0))

def peek (r : ℕ) (s : Mem Bool) (c : Cache F) (t : ℕ) :=
  let w := column r c t
  let l := largest (good s w) (fun _ => 0) r
  (decide (l < r) && good s w l,l,w)

omit [DecidableEq F] in
theorem Cached.push (h : Cached c A S E) (i : Fin p) (b : Bool) (y : Pin F)
    (l : Fin r) (m : l ∈ S) (a : y.1 = l.val) (e : y.2 = column r c (2*i.val+leg b)) :
    Cached (Greedy.push c y) A (S.erase l) (strike E l (A.col (i,b))) := by
  intro j d k u
  have t := (mem_erase.mp u).2
  rw [later,act,tab_in _ _ k.isLt,e,a,h _ _ k t,h _ _ k t,h _ _ l m,h _ _ l m,strike_apply]

theorem hit (h : Cached c A S E) (q : Marks s S) (i : Fin p) (b : Bool)
    (t : peek r s c (2*i.val+leg b) = (true,l.val,w)) :
    l ∈ S ∧ E l (A.col (i,b)) ≠ 0 ∧ Cached (push c (l.val,w)) A (S.erase l)
      (strike E l (A.col (i,b))) := by
  let j := 2*i.val+leg b
  have e := congrArg Prod.fst t
  have a : largest (good s (column r c j)) (fun _ => 0) r = l.val :=
    congrArg (fun v => v.2.1) t
  have y : column r c j = w := congrArg (fun v => v.2.2) t
  dsimp only [peek] at e
  unfold j at a
  rw [a] at e
  have z := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp e).2
  have m := (q l).mp z.1
  have n : column r c j l.val ≠ 0 := by simpa using z.2
  exact ⟨m,by rw [← h i b _ m];exact n,h.push i b _ l m rfl y.symm⟩

theorem located (c : Cache F) (s : Mem Bool) (r : ℕ) (i : Fin p) (b : Bool)
    (t : (peek r s c (2*i.val+leg b)).1 = true) :
    ∃ l : Fin r, ∃ w, peek r s c (2*i.val+leg b) = (true,l.val,w) := by
  have a : (peek r s c (2*i.val+leg b)).2.1 < r :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp t).1
  exact ⟨⟨_,a⟩,_,Prod.ext t rfl⟩

theorem miss (h : Cached c A S E) (q : Marks s S) (i : Fin p) (b : Bool)
    (t : (peek r s c (2*i.val+leg b)).1 ≠ true) :
    ∀ l ∈ S, E l (A.col (i,b)) = 0 := by
  intro l m
  by_contra z
  let w := column r c (2*i.val+leg b)
  have ok : good s w l.val := by simp [good,w,h i b l m,z,(q l).mpr m]
  have y := (largest_spec (good s w) (fun _ => 0) r _ l.isLt ok).1
  have a : largest (good s w) (fun _ => 0) r < r := by
    rcases largest_bound (good s w) (fun _ => 0) r with a|a
    · exact a
    · rw [a];exact Nat.zero_lt_of_lt l.isLt
  exact t ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true a,y⟩)
end NR53.Ordinary.Greedy
