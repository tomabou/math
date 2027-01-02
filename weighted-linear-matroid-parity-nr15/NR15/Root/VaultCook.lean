import NR15.Root.VaultUnload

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
variable {R₀ G b₀ : ℕ} {w : Bool}

def cook (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) :
    Job F (Make F) (Product F × Factors F) :=
  ((make F u).along id (by circuit)).seq <|
    ((Vault.append F).along (fun x => ((x.1.1,x.1.2.2,x.1.2.1.1),x.2)) (by circuit)).seq <|
    Job.step (fun x => (x.1.2,x.2)) (by circuit)

def cooked (D : Factors F) (s : Stack) (o : ℕ) :=
  (build D s o,joinAt D o s.1 (build D s o))

def menu (ε : ℝ) (m q o : ℕ) :=
  ⌈forming ε m q o⌉₊ + (o+1)*(q+m+1) + 1

theorem cook_runs (u : 0 < ε) (p : 0 < s.1) (q : s.1 ≤ o)
    (b : menu ε s.1 (width D) o ≤ n) :
    (cook F u).Runs (D,s,o) (cooked D s o) n := by
  let a : Make F := (D,s,o)
  let d := build D s o
  unfold menu at b
  have nn : 0 < n := by omega
  have j : forming ε s.1 (width D) o ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  exact ⟨(a,d),⟨rfl,_,⟨p,q,le_rfl,rfl⟩,j,nn⟩,((a,d),joinAt D o s.1 d),
    ⟨rfl,rfl,by change (o+1)*(width D+s.1+1)+1 ≤ n; omega⟩,⟨rfl,nn⟩⟩

theorem pointed_fits (p : Pointed e Q s) (u : Scope e Q n) : s.1 ≤ n := by
  rw [p.2.2]
  have d : Q.image e ⊆ range n := by
    intro i m
    obtain ⟨j,h,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (u _ h)
  exact (card_le_card d).trans_eq (card_range _)

end NR15.Root.Vault
