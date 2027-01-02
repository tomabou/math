import NR15.Mouth.Lens

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}


def bin (p : Scale) (α : Mem ℕ) :=
  scan (fun _ => 0) (fun i v => store v (α i) (v (α i) + value p i))

theorem score (p : Scale) (α : Mem ℕ) (n k : ℕ) :
    bin p α n k = ∑ i ∈ range n, if α i = k then value p i else 0 := by
  induction n with
  | zero => simp [bin,scan]
  | succ n ih =>
    change store (bin p α n) (α n) (bin p α n (α n)+value p n) k = _
    rw [sum_range_succ]
    by_cases h : α n = k
    · rw [h,store_same,ite_eq_left rfl,ih]
    rw [store_other _ _ (Ne.symm h),ite_eq_right h,add_zero,ih]

theorem Reads.tally (f : Reads a g z) (s : Closed a g) (e : d < g i) (p : Scale) :
    bin p (name z d) z.1.1 (topID z i.val d) = mass p (zone a d i) := by
  rw [f.size,f.id,score,← Fin.sum_univ_eq_sum_range (fun j =>
    if name z d j = (tip a d i).val then value p j else 0),← sum_filter,mass]
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and,Set.mem_toFinset,f.inside s e j]

def hot (p : Scale) (z : Glass F) (d : ℕ) (α : Mem ℕ) (i : ℕ) :=
  decide (d < z.2.2 i) && decide (p.2.2 < α (topID z i d))

def lamps (p : Scale) (z : Glass F) (d : ℕ) :=
  hot p z d (bin p (name z d) z.1.1)

theorem Reads.lit (f : Reads a g z) (s : Scope p a χ g t) (i : Fin n) (d : ℕ) :
    lamps p z d i.val ↔ d < cut p a g i := by
  rw [lamps,hot,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,f.level,s.big_iff]
  exact and_congr_right (fun y => by rw [f.tally s.frame y])

def choose (n : ℕ) (r : Mem Bool) : Bool × ℕ :=
  let u := largest r (fun _ => 0) n
  (r u,u)

def lamp (p : Scale) (z : Glass F) (d : ℕ) := choose z.1.1 (lamps p z d)


end NR15.Mouth
