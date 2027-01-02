import NR15.Root.HallApply
import NR15.Root.Refresh
import NR53.UpdateCode

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}

def Visible (D : Factors F) (e : I → ℕ) (K : Matrix I I F) (S : Finset I) :=
  ∀ i ∈ S, ∀ j ∈ S, access D (e i) (e j) = K i j

def Scope (e : I → ℕ) (S : Finset I) (n : ℕ) := ∀ i ∈ S, e i < n

def Pointed (e : I → ℕ) (Q : Finset I) (s : Stack) :=
  Set.InjOn e Q ∧ Stack.Lists s (Q.image e)

structure Ordered (e : I → ℕ) (Q : Finset I) (s : Stack) (φ : Fin s.1 ≃ ↥Q) : Prop where
  value : ∀ i, s.2 i.val = e (φ i)

theorem Pointed.size (d : Pointed e Q s) : s.1 = Q.card :=
  d.2.2.trans (card_image_iff.mpr d.1)

theorem Pointed.number (d : Pointed e Q s) : ∃ φ, Ordered e Q s φ := by
  have f (a : Fin s.1) : ∃ i : ↥Q, s.2 a.val = e i := by
    obtain ⟨i,m,y⟩ := mem_image.mp (d.2.get a.isLt)
    exact ⟨⟨i,m⟩,y.symm⟩
  choose u h using f
  have b : Function.Bijective u := by
    refine (Fintype.bijective_iff_injective_and_card u).mpr ⟨?_,?_⟩
    · intro i j y
      exact Fin.ext (d.2.inj (mem_range.mpr i.isLt) (mem_range.mpr j.isLt)
        ((h i).trans (by rw [y,h j])))
    rw [Fintype.card_fin,Fintype.card_coe,d.size]
  exact ⟨Equiv.ofBijective _ b,⟨h⟩⟩

def sample (D : Factors F) (s t : Stack) :=
  Query.read s.1 t.1 (width D) (base D) (Port.left D) (Port.right D) s.2 t.2

def scanRows (D : Factors F) (s : Stack) (n : ℕ) :=
  sample D s (n,tab 0 n id)

def scanIds (D : Factors F) (s : Stack) (n : ℕ) :=
  let B := scanRows D s n
  rectangle s.1 s.1 fun i j => B i (s.2 j)

theorem sample_entry (u : a < s.1) (v : b < t.1) :
    sample D s t a b = access D (s.2 a) (t.2 b) :=
  Query.cell u v

theorem scan_cell (D : Factors F) (u : a < s.1) (v : b < n) :
    scanRows D s n a b = access D (s.2 a) b := by
  rw [scanRows,sample_entry u v]
  simp [tab_in _ _ v]

end NR15.Root.Vault
