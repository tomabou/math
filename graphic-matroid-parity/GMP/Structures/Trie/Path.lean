import GMP.Structures.Trie.Storage
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Fixed-length binary keys

A path is written with its last digit first. Traversal processes
the least significant digit of an index first. An allocated node
determines both its parent and its incoming digit.
-/

namespace GMP.Structures.Trie

variable {cap i j x y h : ℕ} {s t : Storage}

def travel (s : Storage) (i : ℕ) : List ℕ → ℕ
  | [] => i
  | b::bs => child s (travel s i bs) b

def Binary (a : List ℕ) := ∀ b ∈ a, b < 2

def code : ℕ → ℕ → List ℕ
  | 0, _ => []
  | h+1, x => code h (x/2) ++ [x%2]

variable {a b : List ℕ}

theorem Binary.cat (ha : Binary a) (hb : Binary b) : Binary (a++b) :=
  List.forall_mem_append.mpr ⟨ha,hb⟩

theorem code_binary (h x : ℕ) : Binary (code h x) := by
  induction h generalizing x with
  | zero => simp [Binary,code]
  | succ h ih =>
    rw [code]
    exact (ih _).cat (by simp [Binary]; omega)

@[simp] theorem length_code (h x : ℕ) : (code h x).length = h := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp [code,ih]

theorem code_unique (hx : x < 2^h) (hy : y < 2^h) (he : code h x = code h y) :
    x = y := by
  induction h generalizing x y with
  | zero => simp at hx hy; omega
  | succ h ih =>
    simp only [code] at he
    have equal := congrArg List.reverse he
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
      List.cons.injEq,List.reverse_inj] at equal
    rw [Nat.pow_succ] at hx hy
    have := ih (x := x/2) (y := y/2) (by omega) (by omega) equal.2
    omega

theorem travel_cat (s : Storage) (i : ℕ) (a b : List ℕ) :
    travel s i (a++b) = travel s (travel s i b) a := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,travel,ih]

theorem travel_succ (s : Storage) (i x h : ℕ) :
    travel s i (code (h+1) x) = travel s (child s i (x%2)) (code h (x/2)) := by
  rw [code,travel_cat]
  rfl

theorem Valid.limit_path (v : Valid s cap) (root : i ≤ s.1) (a : List ℕ) :
    travel s i a ≤ s.1 := by
  cases a with
  | nil => exact root
  | cons _ _ => exact v.limit _

theorem Extends.path (e : Extends s t) (v : Valid s cap) (ha : Binary a)
    (present : 0 < travel s i a) : travel t i a = travel s i a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [Binary,List.forall_mem_cons] at ha
    have prev : 0 < travel s i a := by
      by_contra bad
      rw [travel,Nat.eq_zero_of_le_zero (Nat.le_of_not_gt bad),v.null ha.1] at present
      omega
    rw [travel,ih ha.2 prev]
    exact e.2 _ present

theorem Valid.identify (v : Valid s cap) (ha : Binary a) (hb : Binary b)
    (len : a.length = b.length) (present : 0 < travel s i a)
    (eq : travel s i a = travel s j b) : i = j ∧ a = b := by
  induction a generalizing b with
  | nil =>
    cases b
    · exact ⟨eq,rfl⟩
    · simp at len
  | cons u a ih =>
    cases b with
    | nil => simp at len
    | cons z b =>
      simp only [Binary,List.forall_mem_cons] at ha hb
      simp only [List.length_cons,Nat.succ.injEq] at len
      have tab := v.unique (2*travel s i a+u) (2*travel s j b+z) present eq
      have prev : 0 < travel s i a := by
        have := v.address (2*travel s i a+u) present
        omega
      obtain ⟨roots,words⟩ := ih ha.2 hb.2 len prev (by omega)
      exact ⟨roots,congrArg₂ List.cons (by omega) words⟩

end GMP.Structures.Trie
