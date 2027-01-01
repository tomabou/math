import FastLDMI.Blocking.BufferWork
import FastLDMI.Blocking.Cursor

/-!
A linear scan returns a persistent pointer to the first matching suffix.
On a failed test the scan advances to the next cell. Only constructors
of the scalar language may occur in the test.
-/

namespace FastLDMI.Blocking.Root
open MM

namespace Term
variable {K A X : Type} [Field K] [DecidableEq K]

/-- A test reads a tag and a head, forms an argument pair and branches.
The failed case additionally reads a tail and transfers control. -/
def scan (p : Term K (A × X) Bool) (a : A) : List X → Result (List X)
  | [] => ⟨[],1+1⟩
  | x::xs =>
    let v := p.run (a,x)
    if v.value then ⟨x::xs,1+1+2+v.cost+1+1⟩
    else
      let y := p.scan a xs
      ⟨y.value,1+1+2+v.cost+1+1+1+y.cost⟩

def find (p : Term K (A × X) Bool) (a : A) (xs : List X) : Result (Option X) :=
  let y := p.scan a xs
  ⟨y.value.head?,y.cost+1+1+1⟩

theorem scan_length (p : Term K (A × X) Bool) (a : A) (xs : List X) :
    (p.scan a xs).value.length ≤ xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan]
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

theorem scan_le (p : Term K (A × X) Bool) (a : A) (xs : List X) :
    (p.scan a xs).cost ≤ (p.work+7) * (xs.length - (p.scan a xs).value.length + 1) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have l := p.scan_length a xs
    rw [scan,p.run_eq]
    split
    · simp
      omega
    · change 1+1+2+p.work+1+1+1+(p.scan a xs).cost ≤ _ * _
      simp only [List.length_cons]
      rw [show xs.length + 1 - (p.scan a xs).value.length =
        xs.length - (p.scan a xs).value.length + 1 by omega, Nat.mul_add _ _ 1, Nat.mul_one]
      omega

theorem find_le (p : Term K (A × X) Bool) (a : A) (xs : List X) :
    (p.find a xs).cost ≤ (p.work+10) * (xs.length+1) := by
  have v := (p.scan_le a xs).trans
    (Nat.mul_le_mul_left (p.work+7) (show xs.length - (p.scan a xs).value.length + 1 ≤
      xs.length+1 by omega))
  unfold find
  simp only
  nlinarith

theorem find_val (p : Term K (A × X) Bool) (a : A) (xs : List X) :
    (p.find a xs).value = xs.find? (fun x => p.val (a,x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [find,scan,run_eq,List.find?_cons] at *
    cases p.val (a,x)
    · exact ih
    · rfl

end Term

end FastLDMI.Blocking.Root
