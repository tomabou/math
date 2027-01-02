import NR15.Root.VaultWide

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

def fullFare (R G W n : ℕ) (ε : ℝ) :=
  Short.fee .factor R G n R (Short.price (Short.level R G) (Short.width R W)) ε

def toll (ε : ℝ) (o R G m q n : ℕ) (w : Bool) :=
  ⌈if w then fullFare R G q (n+1) ε else sampling ε (m+1) q (n+1)⌉₊ +
    (m+1)*(n+1) + 2*o + 2

def Crossed (R G W : ℕ) := Short.Full R G W (Short.width R W)
  (Short.price (Short.level R G) (Short.width R W))

theorem unpack_runs (u : 0 < ε) (p : s.1 ≤ t.1)
    (h : w = true → Crossed R₀ G (width D) ∧ s.1+1 ≤ R₀)
    (b : toll ε o R₀ G s.1 (width D) t.1 w ≤ n) :
    (unpack F u).Runs ((o,w),R₀,D,s,t) (dumped o D s t) n := by
  unfold toll at b
  have nn : 0 < n := by omega
  have z : (if w then fullFare R₀ G (width D) (t.1+1) ε else
      sampling ε (s.1+1) (width D) (t.1+1)) ≤ (n:ℝ) := by
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr (by omega)
  let a : Ask F := (D,pad s,pad t)
  let x : Push F := ((o,w),R₀,D,s,t)
  let y : Push F := ((o,w),R₀,a)
  let L := sample D (pad s) (pad t)
  refine ⟨(x,y),⟨rfl,nn⟩,((x,y),L),⟨rfl,?_⟩,(((x,y),L),release D s t),
    ⟨rfl,rfl,?_⟩,(o,release D s t),⟨rfl,nn⟩,patch o (release D s t),
    ⟨rfl,?_⟩,⟨rfl,nn⟩⟩
  · cases w
    · rw [ite_eq_right Bool.false_ne_true] at z
      exact ⟨a,⟨rfl,nn⟩,_,⟨Nat.succ_pos _,Nat.succ_le_succ p,le_rfl,rfl⟩,z,nn⟩
    rw [ite_eq_left rfl] at z
    obtain ⟨e,k⟩ := h rfl
    exact ⟨(R₀,a),⟨rfl,nn⟩,_,⟨G,_,_,e,k,le_rfl,rfl⟩,z,nn⟩
  · change (s.1+1)*(t.1+1)+1 ≤ n; omega
  change 2*o+1+1 ≤ n
  omega

end NR15.Root.Vault
