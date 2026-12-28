import GMP.Structures.Trie.Traverse
import GMP.Queries.Keys.Interface

/-!
# Indexing a fixed tuple without packing

The tag chooses a root. Starting at that root, traverse the h digits
of each coordinate in turn. Equality of two reached nodes implies
equality of the tags and of each coordinate, by parent uniqueness.
-/

namespace GMP.Queries.Keys.Format

open GMP.Cost GMP.Structures GMP.Structures.Trie

def width : Format → ℕ
  | atom => 1
  | pair k l => width k + width l

def path (h : ℕ) : (k : Format) → k.Data → List ℕ
  | atom, x => code h x
  | pair k l, x => path h l x.2 ++ path h k x.1

variable {k l : Format} {h cap i j : ℕ} {s t : Storage} {x y : k.Data}
  {add : Bool}

theorem binary (k : Format) (x : k.Data) (h : ℕ) : Binary (k.path h x) := by
  induction k with
  | atom => exact code_binary h x
  | pair k l left right => exact (right x.2).cat (left x.1)

@[simp] theorem path_length (k : Format) (x : k.Data) (h : ℕ) :
    (k.path h x).length = h * k.width := by
  induction k with
  | atom => exact (length_code h x).trans (Nat.mul_one _).symm
  | pair k l left right =>
    rw [path,List.length_append,left,right,width,Nat.mul_add,Nat.add_comm]

theorem path_eq (a : Within h k x) (b : Within h k y)
    (e : k.path h x = k.path h y) : x = y := by
  induction k with
  | atom => exact code_unique a b e
  | pair k l left right =>
    rw [path,path] at e
    have both := List.append_inj e (by rw [path_length,path_length])
    exact Prod.ext (left a.1 b.1 both.2) (right a.2 b.2 both.1)

def number (s : Storage) (h i : ℕ) (x : k.Data) :=
  travel s (i+1) (k.path h x)

theorem distinct (v : Valid s cap) (a : Within h k x) (b : Within h k y)
    (nz : 0 < number s h i x) (eq : number s h i x = number s h j y) :
    i = j ∧ x = y := by
  obtain ⟨p,q⟩ := v.identify (k.binary x h) (k.binary y h)
    (by rw [path_length,path_length]) nz eq
  exact ⟨Nat.succ.inj p,path_eq a b q⟩

theorem stable (v : Valid s cap) (e : Extends s t) (p : 0 < number s h i x) :
    number t h i x = number s h i x := e.path v (k.binary x h) p

abbrev Lookup (k : Format) := ((Bool × ℕ) × k.Data) × Position

def childPair (p : Lookup k → Run Position) (q : Lookup l → Run Position)
    (x : Lookup (.pair k l)) : Run Position :=
  Cost.bind (frame p ((x.1.1,x.1.2.2),(x.1.1,x.1.2.1),x.2)) q

def find : (k : Format) → Lookup k → Run Position
  | atom => Trie.scalar
  | pair k l => childPair k.find l.find

theorem pair_checked {p : Lookup k → Run Position} {q : Lookup l → Run Position}
    (a : Checked Bit p) (b : Checked Bit q)
    (u : Scalar Bit k.Data) (v : Scalar Bit l.Data) : Checked Bit (childPair p q) := by
  certify_cost

theorem find_checked (k : Format) : Checked Bit k.find := by
  induction k with
  | atom => exact Trie.scalar_checked
  | pair k l a b => exact pair_checked a b k.scalar l.scalar

theorem find_spec (v : Valid s cap) (root : i ≤ s.1)
    (hi : add = true → 0 < i) (space : add = true → s.1+h*k.width ≤ cap) (x : k.Data) :
    let z := k.find (((add,h),x),i,s)
    Traversed cap add s i (k.path h x) z.1 ∧ z.2+1 ≤ (19*h+2)*k.width := by
  induction k generalizing s i with
  | atom =>
    rw [width,Nat.mul_one] at space
    have sub := scalar_spec v root hi space x
    refine ⟨sub.1,?_⟩
    change (Trie.scalar (((add,h),x),i,s)).2 + 1 ≤ (19*h+2)*1
    rw [Nat.mul_one]
    exact Nat.succ_le_succ sub.2
  | pair k l a b =>
    rw [width,Nat.mul_add] at space
    let u := k.find (((add,h),x.1),i,s)
    have p := a v root hi (fun on => by have := space on; omega) x.1
    have pu : Traversed cap add s i (k.path h x.1) u.1 := p.1
    have sp (on : add = true) : u.1.2.1+h*l.width ≤ cap := by
      have g := pu.growth
      rw [path_length] at g
      have := space on
      omega
    have q := b pu.valid (pu.limit root) pu.present sp x.2
    refine ⟨pu.then_path q.1 (k.binary x.1 h),?_⟩
    have e := Nat.add_le_add p.2 q.2
    simp only [find,childPair,Cost.bind,frame,width,Nat.mul_add]
    exact le_trans (by omega :
      u.2 + (l.find (((add,h),x.2),u.1)).2 + 1 + 1 ≤
      u.2 + 1 + ((l.find (((add,h),x.2),u.1)).2 + 1)) e

end GMP.Queries.Keys.Format
