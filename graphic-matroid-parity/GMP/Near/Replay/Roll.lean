import GMP.Near.Replay.Profiles
import GMP.Near.Fixed.Tables
import GMP.Near.Fixed.Compile

/-! # A scalar expression for a two-by-two Schur update -/

namespace GMP.Near.Replay

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed

def plus (u : Two) := u.1 + u.2
def minus (u : Two) := u.1 - u.2
def times (u : Two) := u.1 * u.2
def frac (u : Two) := u.1 / u.2

def plusCode : Formula Bit plus := ⟨fun u => fadd u.1 u.2,by certify_cost,fun _ => rfl⟩
def minusCode : Formula Bit minus := ⟨fun u => fsub u.1 u.2,by certify_cost,fun _ => rfl⟩
def timesCode : Formula Bit times := ⟨fun u => fmul u.1 u.2,by certify_cost,fun _ => rfl⟩
def fracCode : Formula Bit frac := ⟨fun u => fdiv u.1 u.2,by certify_cost,fun _ => rfl⟩

def schur (v : Four × Two × Two) :=
  let p := v.1
  let x := v.2.1
  let y := v.2.2
  let d := minus (times (p.1.1,p.2.2),times (p.1.2,p.2.1))
  let l := minus (times (y.1,p.2.2),times (p.1.2,y.2))
  let r := minus (times (p.1.1,y.2),times (y.1,p.2.1))
  plus (times (frac (l,d),x.1),times (frac (r,d),x.2))

def schurCode : Formula Bit schur := by
  fixed_formula [plusCode,minusCode,timesCode,fracCode]

theorem schur_eq (p : Four) (x y : Two) : schur (p,x,y) = loss p x y := rfl

abbrev Box := ℕ × Array Bit
def cell (z : Box × ℕ × ℕ) := z.1.2[z.2.1*z.1.1+z.2.2]?.getD 0
def square (z : Box × ℕ) := z.1.1*z.1.1

def change (z : (Box × ℕ) × ℕ) :=
  let k := 2*z.1.2
  let h := k+1
  let i := z.2/z.1.1.1
  let j := z.2%z.1.1.1
  let p := ((cell (z.1.1,k,k),cell (z.1.1,k,h)),cell (z.1.1,h,k),cell (z.1.1,h,h))
  let x := (cell (z.1.1,i,k),cell (z.1.1,i,h))
  let y := (cell (z.1.1,k,j),cell (z.1.1,h,j))
  minus (cell (z.1.1,i,j),schur (p,x,y))

def cellCode : Formula Bit cell := by fixed_formula
def squareCode : Formula Bit square := by fixed_formula
def changeCode : Formula Bit change := by fixed_formula [minusCode,schurCode,cellCode]

end GMP.Near.Replay

/-! # The physical, square array updated once per recorded day -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

def squareOf (n : ℕ) (a : Array Bit) : Grid := fun i j => cell ((n,a),i,j)

def Stores (n : ℕ) (A : Grid) (a : Array Bit) :=
  ∀ i < n, ∀ j < n, squareOf n a i j = A i j

variable {n t i j : ℕ} {a : Array Bit} {A : Grid}

theorem address (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  have u := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at u
  omega

theorem split (_hi : i < n) (hj : j < n) :
    (i*n+j)/n = i ∧ (i*n+j)%n = j := by
  rw [Nat.mul_comm i n,Nat.mul_add_div (by omega),Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
  simp

theorem stores {f : ℕ → Bit} (v : Exact (n*n) f a)
    (g : ∀ i < n, ∀ j < n, f (i*n+j) = A i j) : Stores n A a := by
  intro i hi j hj
  rw [squareOf,cell,v.cell _ (address hi hj),g _ hi _ hj]
  rfl

theorem revise (v : Stores n A a) (ht : 2*t+1 < n)
    (hi : i < n) (hj : j < n) :
    change (((n,a),t),i*n+j) = step A (2*t) i j := by
  obtain ⟨row,col⟩ := split hi hj
  have h : 2*t < n := by omega
  simp only [change,row,col]
  change squareOf n a i j - loss (core (squareOf n a) (2*t))
    (left (squareOf n a) (2*t) i) (right (squareOf n a) (2*t) j) = _
  simp only [core,left,right,v _ hi _ hj,v _ h _ h,v _ h _ ht,v _ ht _ h,v _ ht _ ht,
    v _ hi _ h,v _ hi _ ht,v _ h _ hj,v _ ht _ hj]
  rfl

def cycle (n i : ℕ) (a : Array Bit) := table squareCode changeCode 0 ((n,a),i)
def roll (z : (ℕ × ℕ) × Array Bit) := loop z.1.1 (cycle z.1.2) z.2

theorem checkedCycle :
    Checked Bit (fun z : ℕ × (ℕ × ℕ) × Array Bit => keep z.2.1 (cycle z.2.1.2 z.1 z.2.2)) := by
  have pre : Move Bit (fun z : ℕ × (ℕ × ℕ) × Array Bit =>
      (z.2.1,(z.2.1.2,z.2.2),z.1)) := by certify_cost
  exact .input pre (.frame (.output (checkedTable squareCode changeCode 0) .snd))

theorem checkedRoll : Checked Bit roll :=
  .output (checkedLoop (n := Prod.fst) (body := fun i z => cycle z.2 i)
    (.fst .arg) checkedCycle) .snd

theorem cycle_spec : ∃ C, ∀ {A n i a}, Stores n A a → 2*i+1 < n →
    Stores n (step A (2*i)) (cycle n i a).1 ∧ (cycle n i a).2 ≤ C*(n*n+1) := by
  obtain ⟨C,h⟩ := table_spec squareCode changeCode 0
  refine ⟨C,?_⟩
  intro A n i a v hi
  obtain ⟨ok,l⟩ := h ((n,a),i)
  exact ⟨stores ok (fun _ hj _ hk => revise v hi hj hk),l⟩

theorem roll_spec : ∃ C, ∀ {A n t a}, Stores n A a → 2*t ≤ n →
    Stores n (replay A t) (roll ((t,n),a)).1 ∧
      (roll ((t,n),a)).2 ≤ 1+t*(C*(n*n+1)) := by
  obtain ⟨C,one⟩ := cycle_spec
  refine ⟨C+2,?_⟩
  intro A n t a v ht
  change Stores n (replay A t) (loop t (cycle n) a).1 ∧
    (loop t (cycle n) a).2 ≤ _
  induction t with
  | zero => exact ⟨v,by simp [loop,loopFrom]⟩
  | succ t ih =>
    obtain ⟨before,cost⟩ := ih (by omega)
    obtain ⟨after,paid⟩ := one before (i := t) (by omega)
    rw [replay,loop_succ,Nat.succ_mul t]
    exact ⟨after,by dsimp only; rw [Nat.add_mul C 2] at cost ⊢; omega⟩

end GMP.Near.Replay
