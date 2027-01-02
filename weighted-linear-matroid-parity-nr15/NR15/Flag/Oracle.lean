import NR15.Flag.Consume
import NR53.PackResult
import NR53.TierProgram

/-! Control-level recovery of a true weighted answer. We use the old
one-augmentation-at-a-time loop with either threshold one or the actual
row count. The latter makes a full maximum call at a special motion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Rack NR53.Ordinary NR53.Recovery NR53.Recovery.Extract
open NR53.Recovery.Book NR53.Substitute.Pool
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

def width (all : Bool) (x : Loom F) : ℕ := if all then x.r else 1
def solve (all : Bool) (x : Loom F) := x.middle (width all x)

def code (F : Type) [Field F] [DecidableEq F] (d : 0 < δ) :=
  (from_masks.{1} F d).choose

def factor (F : Type) [Field F] [DecidableEq F] (d : 0 < δ) : ℕ :=
  (from_masks.{1} F d).choose_spec.choose

variable {b : Argument F} {y : Answer} {z : Region}

theorem used {C : Labels.Return F → Prop} (d : 0 < δ)
    (p : Call.{1} F (feed b y) z C) :
    C ((code F d).run (b,y)).1 ∧
      (((code F d).run (b,y)).2:ℝ) ≤ factor F d * target δ z.m z.N := by
  obtain ⟨v,⟨w,u,h⟩,_⟩ := (from_masks.{1} F d).choose_spec.choose_spec b y z C p
  change (code F d).run (b,y) = v at w
  rw [w]
  exact ⟨u,h⟩

def labels (d : 0 < δ) (b : Argument F) (y : Answer) :=
  ((code F d).run (b,y)).1
def output (d : 0 < δ) (f : KeyData) (b : Argument F) (y : Answer) :=
  result f (y,labels d b y)

def Correct {r p e : ℕ} (A : Mat F r p) (c : Fin p → ℤ) (P : Prices r e)
    (s u : Answer) (all : Bool) (g : ℕ) :=
  let J := chosen p s.1
  let L := chosen r s.2
  let K := chosen p u.1
  let T := chosen r u.2
  Tight A c P J L K T ∧ T.card + 2 * g = L.card ∧
    (MaxTie A c P J L K T ∨ all = false ∧ 0 < g)

section
open Matrix Finset Skew Skew.Fan Wedge Force
variable {U H : Type} [Fintype U] {N : ℕ} {D : Skew.Family F (Fin N) U}
  {R : Hubs D H} {S : Set H} {x : Loom F} {o : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor o (Fin x.c) x.tray} {π σ : Fin N → ℤ}
  {A : Form F (Fin N → F)}
  {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))}
  {cost : Fin (Labels.count b) → ℤ}
  {m h : ℕ} {P : NR53.Prices m h} {E : Mat F m (Labels.count b)}
  {w : Fin (Labels.count b) → ℤ} {s : Answer}
  {u : ↥(chosen m s.2) → Fin N} {f : Mem ℕ}
  {q : ↥(chosen m s.2) ≃ ↥(loose x.r x.k)}

theorem exact_result (d : 0 < δ) (all : Bool)
    (hp : Plan.{1} b z R S a π σ A Q cost)
    (hf : Faithful E w P (chosen (Labels.count b) s.1) (chosen m s.2) R S u π σ A Q cost)
    (hg : ∀ i, singlesAt a (q i) = u i) (hq : ∀ i, f i.val.val = (q i).val.val)
    (p : 0 < x.r) :
    let y := solve all x
    Correct E w P s (output d ((m,Labels.count b),s,f) b y) all (x.profit y) ∧
      (((code F d).run (b,y)).2:ℝ) ≤ factor F d * target δ z.m z.N := by
  have l : 0 < width all x := by unfold width;split <;> omega
  have j : x.From (width all x) (solve all x) := x.middle_spec p _
  obtain ⟨v,k⟩ := used d (hp.call j)
  obtain ⟨b₀,c,g⟩ := hp.outcome hf hg l j v
  refine ⟨?_,k⟩
  simp only [Correct,output,pair_result,unit_result rfl hq]
  refine ⟨b₀,c,g.imp_right (fun h => ⟨?_,h.2.2⟩)⟩
  cases all
  · rfl
  exact (h.1 rfl).elim

end
end NR15.Flag.Oracle

