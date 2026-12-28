import GMP.Queries.Net.Answer

/-!
# Extracting one actual row of an odd walk

To read the walk we use the true entry oracle on its individual
occurrences. The oracle is a checked subroutine and the following
bound carries its cost explicitly. Its state is restored on every
call. The order of testing occurrences need not be traversal order.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic
open Keys (Label positions Bit)

variable {A X Y S : Type}

abbrev Picker (S X A : Type) := S × X → Run (S × Maybe A)
abbrev Reader (S A : Type) := S × A → Run (S × Bool)

def first (p : Picker S X A) : Picker S (X × X) A :=
  fun z =>
  Cost.bind (frame p (z.2.2,z.1,z.2.1)) fun u =>
  branch (ret u.2.2.1) (fun _ => ret u.2) (fun _ => p (u.2.1,u.1))

def each : (d : ℕ) → {X : Type} → Picker S X A → Picker S (Label d X) A
  | 0, _, p => p
  | d+1, _, p => each d (first p)

def one (p : Reader S A) : Picker S A A :=
  fun z =>
  let u := frame p (z.2,z)
  ((u.1.2.1,u.1.2.2,u.1.1),u.2)

def pick (d : ℕ) (p : Reader S A) : Picker S (Label d A) A := each d (one p)

variable {p : Picker S X A} {q : Reader S A} {s : S}
  {r : A → Bit} {U : Multiset A} {c d : ℕ} {f : X → List A}

theorem first_checked (a : Scalar Bit A) (x : Scalar Bit X)
    (u : Checked Bit p) : Checked Bit (first p) := by certify_cost

theorem each_checked (a : Scalar Bit A) (x : Scalar Bit X)
    (u : Checked Bit p) (d : ℕ) : Checked Bit (each d p) := by
  induction d generalizing X with
  | zero => exact u
  | succ d ih => exact ih (.pair x x) (first_checked a x u)

theorem pick_checked (a : Scalar Bit A) (u : Checked Bit q) (d : ℕ) :
    Checked Bit (pick d q) :=
  each_checked a a (p := one q) (by certify_cost) d

def Tests (q : Reader S A) (s : S) (r : A → Bit) (U : Multiset A) (c : ℕ) :=
  ∀ x ∈ U, let z := q (s,x)
    z.1.1 = s ∧ (z.1.2 = true ↔ r x ≠ 0) ∧ z.2 ≤ c

def Picks (p : Picker S X A) (s : S) (f : X → List A) (r : A → Bit)
    (U : Multiset A) (c : ℕ) :=
  ∀ x, (∀ a ∈ f x, a ∈ U) →
    let z := p (s,x)
    z.1.1 = s ∧ Located (fun a => a ∈ f x ∧ r a ≠ 0) z.1.2 ∧ z.2 ≤ c

theorem Tests.one (a : Tests q s r U c) :
    Picks (Net.one q) s original r U c := by
  intro x hx
  have p := a x (hx x List.mem_cons_self)
  refine ⟨p.1,⟨fun e => ⟨List.mem_cons_self,p.2.1.mp e⟩,?_⟩,p.2.2⟩
  rintro y ⟨hy,e⟩
  exact p.2.1.mpr ((List.mem_singleton.mp hy) ▸ e)

theorem Picks.first (a : Picks p s f r U c) :
    Picks (Net.first p) s (both f) r U (c+c+2) := by
  rintro ⟨x,y⟩ ok
  simp only [Digit.Dynamic.both,List.forall_mem_append] at ok
  have u := a x (fun i hi => ok.1 i (List.mem_reverse.mpr hi))
  have v := a y ok.2
  have h (b : A) : b ∈ both f (x,y) ↔ b ∈ f x ∨ b ∈ f y := by simp [Digit.Dynamic.both]
  let l := p (s,x)
  let t := p (s,y)
  have e : l.1.1 = s := u.1
  have found : Located (fun b => b ∈ both f (x,y) ∧ r b ≠ 0)
      (if l.1.2.1 then l.1.2 else t.1.2) :=
    (u.2.1.combine v.2.1).congr fun i => by rw [h,or_and_right]
  have lc : l.2 ≤ c := u.2.2
  have tc : t.2 ≤ c := v.2.2
  dsimp only [Net.first,frame,Cost.bind,branch,ret]
  by_cases yes : l.1.2.1 = true
  · rw [ite_eq_left yes] at found
    change (p (s,x)).1.2.1 = true at yes
    simp only [yes,ite_true]
    exact ⟨e,found,by change l.2+1+1 ≤ _; omega⟩
  · rw [ite_eq_right yes] at found
    change (p (s,x)).1.2.1 ≠ true at yes
    change (p (s,x)).1.1 = s at e
    simp only [yes,e,Nat.zero_add]
    exact ⟨v.1,found,by change l.2+(t.2+1)+1 ≤ _; omega⟩

def work (c : ℕ) : ℕ → ℕ
  | 0 => c
  | d+1 => work (c+c+2) d

theorem Picks.each (a : Picks p s f r U c) (d : ℕ) :
    Picks (Net.each d p) s (positions d f) r U (work c d) := by
  induction d generalizing X c with
  | zero => exact a
  | succ d ih => exact ih a.first

theorem work_eq (c d : ℕ) : work c d + 2 = 2^d*(c+2) := by
  induction d generalizing c with
  | zero => simp [work]
  | succ d ih =>
    rw [work,ih,pow_succ,Nat.mul_assoc]
    congr 1
    omega

end GMP.Queries.Net
