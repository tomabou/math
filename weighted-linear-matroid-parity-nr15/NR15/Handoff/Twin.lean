import NR15.Handoff.Copy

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

variable {Y : ℕ → Fin n → F} {Q b₀ : ℕ}
variable {s : Call F}


def Table (b d : ℕ) (K : Matrix (Fin n) (Fin n) F) (A : Grid F) :=
  ∀ i j : Fin n, i.val < b → j.val < d → A i.val j.val = K i j

def block (K : Matrix (Fin n) (Fin n) F) (j : ℕ) (i : Fin n) :=
  if e : j < n then K i ⟨j,e⟩ else 0

theorem Table.lists (w : Table b d K A) (v : d ≤ n) : Mouth.Lists A b d (block K) := by
  intro i r j e
  rw [block,dite_eq_left (e.trans_le v)]
  exact w i ⟨j,e.trans_le v⟩ r e

theorem mult (w : Mouth.Lists A b d (fun j => G *ᵥ block K j)) :
    Table b d (G*K) A := by
  intro i j u v
  rw [w i u j.val v]
  have m : block K j.val = fun i => K i j := by ext; simp [block]
  simp only [m]
  rfl

structure Twin (b d : ℕ) (K : Matrix (Fin n) (Fin n) F) (a : Grid F × Grid F) :
    Prop where
  fst : Table b d K a.1
  snd : Table d b Kᵀ a.2

theorem Table.flip (w : Table b d (G*K) A) (e : Table d b Kᵀ V)
    (z₀ : Stays C G) (k : Marked C f) :
    Table d b (G*K)ᵀ (copy f b d A V) := by
  intro i j u v
  rw [transpose_apply]
  by_cases h : f j.val
  · rw [copy_in h v u,w _ _ v u]
  rw [copy_out h,e _ _ u v,transpose_apply]
  exact (z₀.outside (i:=j) (fun l => h ((k _).mpr l)) (fun j => K j i)).symm

theorem flip_mul (K G : Matrix (Fin n) (Fin n) F) :
    G * (G*K)ᵀ = (transport G K)ᵀ := by
  rw [transport,transpose_mul _ Gᵀ,transpose_transpose]


end NR15.Handoff
