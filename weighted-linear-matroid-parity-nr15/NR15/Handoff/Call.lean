import NR15.Handoff.Patch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}


abbrev Call (F : Type) := (Mouth.Scale × ℕ × ℕ) × Report F

def request (p : Mouth.Scale) (n t H : ℕ) (z z' : Cabinet F) (m₀ : Mem ℕ) : Call F :=
  ((p,t,H),(n,z),z',m₀)

def count (s : Call F) := s.2.1.1
def ask (s : Call F) (u l : ℕ) (A : Grid F) : Journal.Packet F :=
  ((s.1.1,(u,l),s.1.2),s.2,A)

def use (s : Call F) (u l : ℕ) (A : Grid F) := applyTo (ask s u l A)

abbrev Batch (F : Type) := (Call F × ℕ × Mem Bool) × Grid F × Grid F
def batch (s : Call F) (b : ℕ) (f : Mem Bool) (A V : Grid F) : Batch F :=
  ((s,b,f),A,V)

def frame (s : Bool) (a : Batch F) :=
  let n := count a.1.1
  let b := a.1.2.1
  (ids a.1.2.2 (if s then n else b),if s then b else n)

def query (s : Bool) (a : Batch F) :=
  let r := frame s a
  ask a.1.1 r.2 r.1.1 (pull s r.1 r.2 a.2.1)

def cross (a : Batch F) :=
  patch a.1.2.2 (count a.1.1) a.1.2.1 (applyTo (query false a))
    (applyTo (query true a)) a.2.2

structure Ready (δ : ℝ) (a : Batch F) (v : ℝ) : Prop where
  pos : 1 ≤ v
  wide : (count a.1.1:ℝ) ≤ v
  rows : (a.1.2.1:ℝ) ≤ v
  area : ∀ s, ((frame s a).2:ℝ)*(frame s a).1.1 ≤ v
  pass : ∀ s, PaidAt δ (query s a) v

theorem pay_use (d₀ : 0 < δ) (a : ι → (Call F × ℕ × ℕ) × Grid F) (k₀ : Budget T)
    (w : ∀ i, PaidAt δ (ask (a i).1.1 (a i).1.2.1 (a i).1.2.2 (a i).2) (T i)) :
    Paid F a (fun i => use (a i).1.1 (a i).1.2.1 (a i).1.2.2 (a i).2) T := by
  have q : Fixed F (fun a : (Call F × ℕ × ℕ) × Grid F =>
      ask a.1.1 a.1.2.1 a.1.2.2 a.2) := by unfold ask; circuit
  exact (q.paid a k₀).seq (pay_apply d₀ _ w)


end NR15.Handoff
