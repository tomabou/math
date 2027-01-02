import NR53.ShellHigh
import NR53.ReelIndex

/-! The first orientation at an address records the two new record numbers and the previous trace. All other entries retain their default value. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}

namespace Scene
variable (s : Scene F)

open UMP.Shell.TreeTransfer.Twins
open NR53.Transfer

abbrev Paths := Mem (Mem (Data ℕ))
def emptyPaths : Paths := fun _ _ => nil 0
def readPath (m n : ℕ) (t : Paths) (i j : ℕ) :=
  if n = 0 then add m i (nil 0) else t i j

def writePaths (m n : ℕ) (t : Paths) (l : Origins m) : Paths :=
  l.foldr (fun e a => store2 a (addr e.i) (addr e.j)
    (add m (addr e.i) (add m (addr e.j) (readPath m n t (addr e.x) (addr e.y))))) emptyPaths

theorem readPaths {t : Paths} {l : Origins m} {x y : Point m} {e : Edge (Point m) (Point m)}
    (g : l.find? (fun z => decide (z.i=x ∧ z.j=y)) = some e) :
    writePaths m n t l (addr x) (addr y) =
      add m (addr x) (add m (addr y) (readPath m n t (addr e.x) (addr e.y))) := by
  induction l with
  | nil => simp at g
  | cons a l ih =>
    change store2 (writePaths m n t l) (addr a.i) (addr a.j) _ (addr x) (addr y) = _
    by_cases h : a.i = x
    · subst x
      by_cases q : a.j = y
      · subst y
        simp at g
        subst e
        simp [store2]
      · simp [q] at g
        rw [store2,store_same,store_other _ _ (fun r => q (inj r.symm)),ih (by simpa using g)]
    · simp [h] at g
      rw [store2,store_other _ _ (fun r => h (inj r.symm)),ih (by simpa using g)]

theorem fixed_paths : Fixed F (fun _ : X => emptyPaths) :=
  (fixed_nil (Fixed.num 0)).empty.empty

theorem fixed_readPath {m n i j : X → ℕ} {t : X → Paths} (a : Fixed F m) (b : Fixed F n)
    (c : Fixed F t) (d : Fixed F i) (e : Fixed F j) :
    Fixed F (fun z => readPath (m z) (n z) (t z) (i z) (j z)) :=
  (b.eq (.num 0)).by_test (fixed_add a d (fixed_nil (.num 0))) ((c.get d).get e)

end Scene
end NR53.Shell
