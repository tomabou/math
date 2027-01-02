import NR15.Root.Probe

/-! The two cache banks are charged separately, with a potential
equal to four times the total number of remaining classes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Many
open NR53 NR15.Run Finset Engine RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {w : I → ℕ} {a n b : ℕ} {i j : I}
  {m : Mem ℕ} {u : View F} {x : Data F} {U : Bool → Finset ℕ} {D : Bool → Slices}
  {r : Bool → Index} {c : Bool}

def block (u : View F) (c : Bool) := side u.2.2.1 c
def size (u : View F) (c : Bool) := (block u c).1.1
def live (χ : I → Bool) (c : Bool) := univ.filter fun i => χ i ≠ c
def balance (U : Bool → Finset ℕ) (u : View F) (r : Bool → Index) :=
  4*cells (U true) (size u true) (r true) + 4*cells (U false) (size u false) (r false)
def ValidBank (u : View F) (U : Bool → Finset ℕ) (D : Bool → Slices) (x : Sides Bank)
    (r : Bool → Index) :=
  ∀ c, Certified u.1.1 (U c) (D c) (size u c) (side x c) (r c)
def cache (u : View F) (U : Bool → Finset ℕ) (D : Bool → Slices) (x : Data F) (b : ℕ) :=
  x.1 = u ∧ ∃ r, ValidBank u U D x.2 r ∧ b = balance U u r

theorem update {z : Bank} {q : Index} {v : Sides Bank} {k h : ℕ}
    (g : ValidBank u U D v r) (d : Certified u.1.1 (U c) (D c) (size u c) z q)
    (l : k + 4*cells (U c) (size u c) q ≤ h + 4*cells (U c) (size u c) (r c)) :
    ∃ b, cache u U D (u,put v c z) b ∧ k + b ≤ h + balance U u r := by
  let r' := fun t => if t = c then q else r t
  have b : ValidBank u U D (put v c z) r' := by
    intro t
    cases c <;> cases t <;> simp [put,side,r'] <;> first | exact d | exact g _ 
  refine ⟨_,⟨rfl,r',b,rfl⟩,?_⟩
  cases c <;> simp [balance,r'] <;> omega

def Enough (K : Matrix I I F) (e : I → ℕ) (χ : I → Bool) (w : I → ℕ)
    (a : ℕ) (i : I) (s : Stack) :=
  (∃ v : ℕ → I, (∀ k < s.1, s.2 k = e (v k)) ∧
    ((List.range s.1).map v).Nodup ∧
    2*a < mass w ((List.range s.1).map v).toFinset ∧
    ((List.range s.1).map v).toFinset ⊆ hits K i) ∧
  ∀ T ⊆ live χ (χ i), s.1 ≤ T.card → a < mass w T

structure Setup (K : Matrix I I F) (e : I → ℕ) (χ : I → Bool)
    (w : I → ℕ) (a n : ℕ) (u : View F) (m : Mem ℕ)
    (U : Bool → Finset ℕ) (D : Bool → Slices) : Prop where
  white : ∀ i j, χ i = χ j → K i j = 0
  edge : ∀ i j, u.1.1 (e i) (e j) = K j i
  color : ∀ i, u.1.2 (e i) = χ i
  weight : ∀ i, u.2.1.2 (e i) = w i
  sample : ∀ i, 2*a < deg K w i → Enough K e χ w a i (u.2.1.1 (e i))
  bound : ∀ i j, χ i = χ j → (u.2.1.1 (e i)).1 ≤ m (e j+1)
  cap : u.2.2.2 = n
  member : ∀ i, e i ∈ U (χ i)
  width : ∀ c, (U c).card ≤ n
  shape : ∀ c, Valid (block u c).1 (D c)
  norm : ∀ c, ∀ v ∈ nodes (size u c), Norm u.1.1 (U c) (D c v) ((block u c).2 v)
  slices : ∀ c, D c 1 = (live χ c).image e
  depth : ∀ c, size u c ≤ n

end NR15.Root.DNS.Many
