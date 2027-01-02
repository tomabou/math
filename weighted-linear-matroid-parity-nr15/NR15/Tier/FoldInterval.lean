import NR15.Tier.Fold
import NR53.LevelExtent
/-! Read the unique stamp interval of a wide physical cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def key (p : Level.Sound n x) (q : Slot x) : Key n := (black x (Body p q),hub p q)

@[simp] theorem in_body : i ∈ Body p q ↔ i ∈ Level.cell x (top q) (hub p q) :=
  Set.mem_toFinset
@[simp] theorem in_core : i ∈ Core p q ↔ i ∈ Level.cell x (bot q) (hub p q) :=
  Set.mem_toFinset

theorem black_eq (S : Set (Fin n)) :
    black x S.toFinset = rows (Level.row x n) S := by
  ext i
  rw [black,mem_filter,Set.mem_toFinset,in_rows,Level.row_iff]

theorem key_slot (p : Level.Sound n x) (q : Slot x) : Level.Slot x (key p q) q.val := by
  obtain ⟨⟨S,i⟩,z⟩ := Level.to_key p _ q.isLt
  have m : hub p q = i := Fin.ext (z.name p)
  have j : key p q = (S,i) := by
    refine Prod.ext ?_ m
    rw [key,Body,m,black_eq]
    exact (z.first p).2.symm
  exact j.symm ▸ z

theorem depth (p : Level.Sound n x) (q : Slot x) : top q ≤ bot q := by
  have h : top q < (entry q).2.2.1 := (key_slot p q).nonempty p
  unfold bot
  omega

theorem interval (p : Level.Sound n x) (q : Slot x) (d : ℕ) :
    Level.occurs x (key p q) d ↔ top q ≤ d ∧ d ≤ bot q := by
  have w : top q < (entry q).2.2.1 := (key_slot p q).nonempty p
  rw [(key_slot p q).interval p]
  change top q ≤ d ∧ d < (entry q).2.2.1 ↔ _
  unfold bot
  omega

theorem wide (h : top q ≤ d) (u : d ≤ bot q) :
    IndexStack.wide (hub p q) (Level.cell x d (hub p q)) :=
  ((interval p q d).mpr ⟨h,u⟩).1

theorem same (h : top q ≤ d) (u : d ≤ bot q) :
    black x (Level.cell x d (hub p q)).toFinset = black x (Body p q) := by
  rw [black_eq]
  exact ((interval p q d).mpr ⟨h,u⟩).2.symm

theorem common (p : Level.Sound n x)
    (u : top q ≤ d) (v : d ≤ bot q) (a : top r ≤ d) (b : d ≤ bot r)
    (m : hub p q = hub p r) : q = r := by
  have y := ((interval p q d).mpr ⟨u,v⟩).2
  have z := ((interval p r d).mpr ⟨a,b⟩).2
  have e : key p q = key p r := by
    refine Prod.ext ?_ m
    rw [y,z]
    exact congrArg (fun i => rows (Level.row x n) (Level.cell x d i)) m
  exact Fin.ext ((key_slot p q).unique p (e.symm ▸ key_slot p r))

theorem unique (p : Level.Sound n x) (m : IndexStack.wide i (Level.cell x d i)) :
    ∃! q : Slot x, hub p q = i ∧ top q ≤ d ∧ d ≤ bot q := by
  let z : Key n := (rows (Level.row x n) (Level.cell x d i),i)
  obtain ⟨r,g,w,k⟩ := Level.to_slot p (z:=z) (d:=d) ⟨m,rfl⟩
  let q : Slot x := ⟨r,g.1⟩
  have l : hub p q = i := Fin.ext (g.name p)
  have t : d ≤ bot q := Nat.le_sub_one_of_lt k
  exact ⟨q,⟨l,w,t⟩,fun _ h => common p h.2.1 h.2.2 w t (h.1.trans l.symm)⟩

end NR15.Tier.Fold
