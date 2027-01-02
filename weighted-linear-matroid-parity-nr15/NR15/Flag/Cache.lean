import NR15.Flag.Schedule
import NR15.Flag.Scatter

/-! Supply the right factor on demand. In a narrow call we
materialize only source rows actually reached. Repeated requests
for a source overwrite it with the same vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly.Cache
open NR53 Finset Numerical
variable {F X : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T U : ι → ℝ} {m n i j k l : ℕ}
    {x : Frame F} {b : Task F} {y : X}
    (f : (X × ℕ) × ℕ → F)


def vector (m : ℕ) (y : X) (k : ℕ) := tab (0:F) m (fun j => f ((y,k),j))

def write (m : ℕ) (y : X) (a : Ids) (g : Grid F) :=
  scatter a.1 a.2 (vector f m y ∘ a.2) g

def sparse (x : Frame F) (y : X) :=
  scan (fun _ _ => (0:F)) (fun i g =>
    write f (cols x) y (Short.ids (compact x) i) g)

def dense (x : Frame F) (y : X) :=
  tab (fun _ => (0:F)) (rank x) (vector f (cols x) y)

def source (b : Task F) (y : X) :=
  if narrow b then sparse f b.1 y (rows b.1) else dense f b.1 y

def install (b : Task F) (g : Grid F) : Task F :=
  ((b.1.1,b.1.2.1,g),b.2)

def ready (b : Task F) (y : X) := install b (source f b y)

open scoped Classical in
theorem write_spec (m : ℕ) (y : X) (a : Ids) (g : Grid F) (k : ℕ) :
    write f m y a g k = if ∃ t < a.1, a.2 t = k then vector f m y k else g k := by
  split
  next u =>
    obtain ⟨i,p,rfl⟩ := u
    exact scatter_on (dest:=a.2) (f:=vector f m y ∘ a.2) p
      (fun _ _ h => congrArg (vector f m y) h.symm)
  next u => exact scatter_off fun i p e => u ⟨i,p,e.symm⟩

theorem sparse_at (a : LegalRows x) (v : i < n)
    (d : n ≤ rows x) (t : k < rank x)
    (e : reached (x.2.1 i) (stages x) k) :
    sparse f x y n k = vector f (cols x) y k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show sparse f x y (n+1) = write f (cols x) y (Short.ids (compact x) n)
          (sparse f x y n) from rfl,write_spec]
    rcases (Nat.le_of_lt_succ v).eq_or_lt with r|r
    · subst i
      apply ite_eq_left
      change ∃ j < (Assembly.names (saved x) n).1, (Assembly.names (saved x) n).2 j = k
      rw [names_in d]
      exact (legal_build (a n d)).listed.all k t ((selected ..).mpr e)
    split
    · rfl
    exact ih r (by omega)

theorem at_source (a : LegalRows b.1) (v : i < rows b.1) (u : j < cols b.1)
    (w : l < stages b.1) (h : (b.1.2.1 i l).1) :
    source f b y (b.1.2.1 i l).2.1 j = f ((y,(b.1.2.1 i l).2.1),j) := by
  have t := a i v l w h
  unfold source
  split
  · rw [sparse_at f a v le_rfl t ⟨l,w,h,rfl⟩,vector,tab_in _ _ u]
  rw [dense,tab_in _ _ t,vector,tab_in _ _ u]

theorem applies_eq (a : LegalRows b.1) (v : i < rows b.1) (u : j < cols b.1) :
    applies (ready f b y).1 i j =
      ∑ l ∈ range (stages b.1), (if (b.1.2.1 i l).1 then
        (b.1.2.1 i l).2.2 * f ((y,(b.1.2.1 i l).2.1),j) else 0) := by
  unfold applies
  refine sum_congr rfl ?_
  intro l w
  change term (b.1.2.1 i l) (source f b y) j = _
  unfold term
  split
  next h => rw [at_source f a v u (mem_range.mp w) h]
  rfl

end NR15.Flag.Assembly.Cache
