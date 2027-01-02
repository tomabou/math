import NR53.AxleSample
import NR53.AxleDevice
import NR53.RecallTable

/-! One numerical direction and its actual earliest reference are shared by all contacts of an inserted coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}

abbrev Shot (F : Type) := ℕ × ℕ × F × Recall.Label

def lengthOf (z : Surface F) := z.2.1.1.1.1
def rowsOf (z : Surface F) := z.2.1.1.1.2
def breadth (m n j : ℕ) := if j < m then n else m

def shot (n j : ℕ) (p : Cue.Pool) (a : Sample F) : Shot F :=
  (j,a.1.1.1,scalar j a,Recall.slot ((n+1)*p.2.2.1 j+j) j)

def shoot (z : Surface F) (p : Cue.Pool) (j : ℕ) :=
  shot (lengthOf z) j p (inspect z j)

def value (a : Front.Data F) (b : Shot F) (i : ℕ) :=
  edge a i b.1 - b.2.2.1 * edge a i b.2.1

def candidate (a : Front.Data F) (b : Shot F) (i : ℕ) :=
  if value a b i = 0 then Recall.none else b.2.2.2

def widen (a : Front.Data F) (b : Shot F) (x : Mem Recall.Label) :=
  scan x (fun i g => store g i (Recall.sooner (g i) (candidate a b i)))

def stage (z : Surface F) (p : Cue.Pool) (x : Mem Recall.Label) (j : ℕ) :=
  widen (picture z) (shoot z p j) x (breadth (rowsOf z) (lengthOf z) j)

def foldShots (z : Surface F) (p : Cue.Pool) :=
  Tape.fold (stage z p) (fun _ => Recall.none)

theorem widen_at (a : Front.Data F) (b : Shot F) (x : Mem Recall.Label) (r i : ℕ) :
    widen a b x r i =
      if i < r then Recall.sooner (x i) (candidate a b i) else x i := by
  induction r with
  | zero => simp [widen,scan]
  | succ r ih =>
    change store (widen a b x r) r
      (Recall.sooner (widen a b x r r) (candidate a b r)) i = _
    by_cases h : i = r
    · subst i
      rw [store_same,ih,ite_eq_right (lt_irrefl _),ite_eq_left (Nat.lt_succ_self _)]
    rw [store_other _ _ h,ih]
    exact if_congr (by omega) rfl rfl

end NR53.Reserve.Strand
