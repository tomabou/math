import NR15.Flag.ScriptPay
import NR15.Flag.PaletteIndex

/-! Execute a single incoming stage on all the pale probes requested
at that slot. The questions are numbered consecutively. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}


open NR15.Flag.Ordered

def single (x : Act F) (n : ℕ) (Y : Grid F) : Trial F :=
  ((1,fun _ => x),Palette.series n,Y)

variable {x : Act F} {Y : Grid F} {S : Finset ℕ}

theorem preserves_one (h : Listed x) : Preserves (single x n Y).1 := by
  refine ⟨fun _ _ => h,?_,?_⟩
  · intro t e; change t+1 < 1 at e; omega
  intro t e i m k p; change t < 1 at e; omega

theorem unique_one (n : ℕ) : Set.InjOn (Palette.series n).2 (range (Palette.series n).1) := by
  intro i v j z e
  exact (tab_in 0 id (mem_range.mp v)).symm.trans (e.trans (tab_in 0 id (mem_range.mp z)))

theorem compact_one (h : Listed x) (e : ∀ i, marked x i → i ∈ S) (g : #S ≤ r)
    (a : switches x ≤ r) (b : Query.charge (cmds x) ≤ r) :
    Compact (single x n Y).1 r := by
  refine ⟨preserves_one h,⟨S,g,fun _ _ => e⟩,?_,?_⟩
  · simpa [mass,single] using a
  simpa [work,single] using b

theorem read_single (h : Listed x) (u : ∀ i < n, Maps x (Y i) (change x (Y i))) (p : j < n) :
    run (single x n Y) j = change x (Y j) := by
  have z (j : ℕ) (e : j < n) : (single x n Y).2.1.2 j = j := tab_in 0 id e
  have d : Blends (single x n Y) := by
    intro t e k q
    change t < 1 at e
    have : t = 0 := by omega
    subst t
    rw [z k q]
    exact u k q
  have w : Preserves (single x n Y).1 := preserves_one h
  have b := correct d (w.census (unique_one n)) (j:=j) p
  rw [z j p] at b
  exact b

end NR15.Flag.Script
