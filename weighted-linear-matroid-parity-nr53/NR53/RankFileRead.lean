import NR53.OrderAccessAll

/-! One permanent handle per generated position. The sentinel handle zero stays after all live axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}

section

abbrev Book := (Panel × ℕ) × Mem ℕ × Mem ℕ
abbrev Anchor := Bool × ℕ
abbrev Edit := (Bool × ℕ) × Bool × Anchor
def noneOn : Bits := (false,false,false)
def rowBit (b : Bool) : Bits := (b,!b,false)
def handle (t : Book) (i : Fin n) := t.2.1 i.val
def key (t : Book) (i : Fin n) := loc t.1.1 (handle t i)
def tail (t : Book) := loc t.1.1 0
def subsetAt (t : Book) (A : Finset (Fin n)) (σ : Fin n → Bool) (b : Bool) :=
  (A.filter fun i => σ i = b).image (handle t)

structure Shows (H : ℕ) (S : Finset ℕ) (t : Book) (σ : Fin n → Bool)
    (A : Finset (Fin n)) (ρ : Fin n → ℕ) : Prop where
  count : 0 < t.1.2
  view : Holds H (range t.1.2) S (subsetAt t A σ true) (subsetAt t A σ false) ∅ t.1.1
  valid : ∀ i ∈ A, handle t i ∈ range t.1.2
  name : ∀ i ∈ A, t.2.2 (handle t i) = i.val
  stop : ∀ i ∈ A, key t i < tail t
  order : ∀ i ∈ A, ∀ j ∈ A, key t i < key t j ↔ ρ i < ρ j

variable {t : Book} (d : Shows H S t σ A ρ)
include d
theorem Shows.inj : Set.InjOn (handle (n:=n) t) A :=
  fun i u j v e => Fin.ext ((d.name i u).symm.trans ((congrArg _ e).trans (d.name j v)))

theorem Shows.distinct : Set.InjOn (key (n:=n) t) A :=
  fun _ u _ v e => d.inj u v (d.view.file.links.qinj (d.valid _ u) (d.valid _ v) e)

theorem Shows.ranked : Set.InjOn ρ A := by
  intro i u j v e
  apply d.distinct u v
  exact le_antisymm (le_of_not_gt fun q => (d.order j v i u |>.mp q).ne e.symm)
    (le_of_not_gt fun q => (d.order i u j v |>.mp q).ne e)

end

/-! Removing a live axis invalidates its three flags only. Insertion uses a fresh permanent label just before a live key or the end marker. -/
section
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}

def point (t : Book) (q : Anchor) := if q.1 then loc t.1.1 (t.2.1 q.2) else tail t
def add (H : ℕ) (t : Book) (j : ℕ) (b : Bool) (q : Anchor) : Book :=
  let u := t.1.2
  ((insertAt H t.1.1 (point t q) u (rowBit b),u+1),store t.2.1 j u,store t.2.2 u j)
def remove (H : ℕ) (t : Book) (j : ℕ) : Book :=
  ((adjust H t.1.1 (t.2.1 j) noneOn,t.1.2),t.2)
def step (H : ℕ) (t : Book) (e : Edit) :=
  if e.1.1 then add H t e.1.2 e.2.1 e.2.2 else remove H t e.1.2
def fee (H : ℕ) (t : Book) (e : Edit) :=
  if e.1.1 then effort H t.1.1 (point t e.2.2) else access H

theorem Shows.subset_erase (d : Shows H S t σ A ρ) (l : x ∈ A) (b : Bool) :
    subsetAt (remove H t x.val) (A.erase x) σ b = (subsetAt t A σ b).erase (handle t x) := by
  ext j
  simp only [subsetAt,mem_image,mem_filter,mem_erase]
  constructor
  · rintro ⟨i,⟨⟨r,m⟩,u⟩,rfl⟩
    exact ⟨fun e => r (d.inj m l e),i,⟨m,u⟩,rfl⟩
  rintro ⟨r,i,⟨m,u⟩,rfl⟩
  exact ⟨i,⟨⟨fun z => r (congrArg (handle t) z),m⟩,u⟩,rfl⟩

theorem Shows.erase (d : Shows H S t σ A ρ) (l : x ∈ A) :
    Shows H S (remove H t x.val) σ (A.erase x) ρ := by
  refine ⟨d.count,?_,fun i r => d.valid i (mem_erase.mp r).2,
    fun i r => d.name i (mem_erase.mp r).2,fun i r => d.stop i (mem_erase.mp r).2,
    fun i r j u => d.order i (mem_erase.mp r).2 j (mem_erase.mp u).2⟩
  rw [d.subset_erase l true,d.subset_erase l false]
  have p := d.view.adjust (d.valid x l) noneOn
  simpa only [remove,handle,noneOn,toggle,Bool.false_eq_true,↓reduceIte,erase_empty] using p

end

end NR53.OrderTree.Log
