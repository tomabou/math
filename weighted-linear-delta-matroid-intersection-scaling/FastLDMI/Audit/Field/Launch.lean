import FastLDMI.Audit.Field.Entry

/-!
The elimination and full pivot entries read the two input dimensions
and build the frame chain. The header inventory is exactly the union
of those input dimensions and the fields of the chain.
-/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F A B : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n h : ℕ}

def sources (m n : ℕ) (d : Frame h) (j : ℕ) : Prop :=
  j = m ∨ j = n ∨ has d j

def installed (p : Entry F A B m n) : Prop :=
  ∀ (h : ℕ) (d : Frame h) (a : m ≤ width h) (b : n ≤ width h),
    ready (sources m n d) (p h a b)

theorem report_installed : installed (report (F := F) (m := m) (n := n)) :=
  fun _ d a b => report_ok (D := sources m n d) (d := d)
    (fun _ h => Or.inr (Or.inr h)) (Or.inl rfl) (Or.inr (Or.inl rfl)) a b

theorem pivot_installed : installed (pivotEntry (F := F) (m := m)) :=
  fun _ d a _ => pivot_ok (D := sources m m d) (d := d)
    (fun _ h => Or.inr (Or.inr h)) (Or.inl rfl) a

def launchZero (z : F → Bool) (s : Seed) (p : Entry F A B m n) (x : A) : Result B :=
  let d := dimensions m n
  let r := execute z s (p d.value.height (Schur.fits m n).1 (Schur.fits m n).2.1).code
    (d.value.stack,x)
  ⟨r.value,2+2+1+d.cost+1+2+2+1+r.cost⟩

theorem launch_exact (u : ∀ x, z x = true ↔ x = 0) (s : Seed)
    {p : Entry F A B m n} (a : installed p) (x : A) :
    launchZero z s p x = launch s p x := by
  let d := (dimensions m n).value
  have g := execute_exact u s (a _ d.stack (Schur.fits m n).1 (Schur.fits m n).2.1)
    (d.stack,x)
  unfold launchZero launch
  dsimp only
  rw [g]

theorem eliminate_exact (u : ∀ x, z x = true ↔ x = 0) (s : Seed) (a : Rect F m n) :
    launchZero z s report a = eliminate s a :=
  launch_exact u s report_installed a

theorem principal_exact (u : ∀ x, z x = true ↔ x = 0)
    (s : Seed) (b : Flags m) (a : Sq F m) :
    launchZero z s pivotEntry (a,b) = principal s b a :=
  launch_exact u s pivot_installed (a,b)

end FastLDMI.Audit.FieldCheck
