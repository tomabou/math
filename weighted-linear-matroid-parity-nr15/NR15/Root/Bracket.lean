import NR15.Root.Indexed
import NR15.Root.RollKit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)

variable {lo hi : ℕ}

/-- The roots of repeated outgoing pins are the first occurrence of each pin. -/
def anchor (z : Strip) (i : ℕ) :=
  if ptr z (low z i) = ptr z i then low z i else i

def edge (z : Strip) (i : ℕ) := 2*len z - ptr z i

def emit (z : Strip) (i : ℕ) := decide (1 < i) &&
  decide (anchor z i = i) && color z (ptr z i)

def chosen (z : Strip) (n : ℕ) := Stack.takeIf (emit z) (n,id) n

def signs (z : Strip) (n : ℕ) := (range n).filter fun i => emit z i

def inverse (u : Stack) := M1.inverse u u.1
def labelAt (z : Strip) (r : ℕ) (u : Stack) (j : ℕ) :=
  if decide (1 < j) && color z (ptr z j) then inverse u (anchor z j) else r

def spanPair (z : Strip) (u : Stack) (i : ℕ) :=
  if i < u.1 then (u.2 i,edge z (u.2 i) - u.2 i) else (0,0)

def shading (z : Strip) (lo hi i : ℕ) :=
  decide (len z ≤ i) && decide (lo ≤ low z i) && decide (low z i < hi)

def plan (z : Strip) (lo hi r d : ℕ) (u : Stack) : Vista :=
  (((len z,r),(min (lo+1) (len z),d)),
    (tab r (len z) (labelAt z r u),u.2),
    tab false (2*len z) (shading z lo hi),
    tab (0,0) r (spanPair z u))

def picture (z : Strip) (lo hi r d : ℕ) := plan z lo hi r d (chosen z (len z))

variable {u₀ : Stack}

theorem signs_ok (z : Strip) (m : ℕ) : Stack.Lists (chosen z m) (signs z m) :=
  DNS.Chain.take_lists (s:=(m,id)) (V:=range m)
    ⟨by simp [RangeCheck.support],by simp⟩ _

theorem stay (z : Strip) (h : m ≤ n) (b : i < (chosen z m).1) :
    i < (chosen z n).1 ∧ (chosen z n).2 i = (chosen z m).2 i := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨b,rfl⟩
  | succ n _ ih =>
    rw [show chosen z (n+1) = if emit z n then Stack.push (chosen z n) n else chosen z n
      from rfl]
    split
    · exact ⟨ih.1.trans (Nat.lt_succ_self _),(store_other _ _ ih.1.ne).trans ih.2⟩
    exact ih

theorem located (z : Strip) (v : i ∈ signs z m) (h : m ≤ n) :
    inverse (chosen z n) i < (signs z m).card ∧
    (chosen z n).2 (inverse (chosen z n) i) = i := by
  obtain ⟨j,q,e⟩ := (signs_ok z m).exists v
  obtain ⟨b,t⟩ := stay z h q
  rw [inverse,← (t.trans e),M1.inverse_at (signs_ok z n) b le_rfl]
  exact ⟨q.trans_eq (signs_ok z m).2,rfl⟩

end NR15.Root.Roll
