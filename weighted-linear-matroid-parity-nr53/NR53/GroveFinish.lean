import NR53.DuskPacket

/-! Sparse updates to both layers use exactly the output of the routes and the rank frontier. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}

abbrev Ending := (ℕ × Layers) × SplitState × (Log.Book × Reserve.Shelf) × Reserve.Strand.Routes
abbrev Joined := Ending × SplitState

def newLabels (z : Ending) := regroup z.2.1.1 z.2.2.2

def pendingEdits (z : Joined) :=
  edits z.1.2.1.2 z.2.2 z.1.2.2.1.2

def nextLight (z : Joined) :=
  transition z.1.1.1 z.1.1.2.1 z.2.1 z.2.1 z.1.2.2.1.1 z.1.1.2.2 (pendingEdits z).1

def afterRun (z : Ending) : Layers :=
  let e := newLabels z
  (e.1,repaint (nextLight (z,e)))

def afterFee (z : Ending) :=
  listCost z.2.1.1.2.1 z.2.2.2.2.1 + z.2.1.2.1.1 +
  (newLabels z).2.1.1 + z.2.2.1.2.1.1 + 1

theorem pending_bound (z : Ending) :
    (pendingEdits (z,newLabels z)).1.1 ≤ afterFee z := by
  have a := union3_bound z.2.1.2.1 (newLabels z).2.1 z.2.2.1.2.1
  unfold afterFee
  exact a.trans (by omega)

/-! Enumerate each moving member, batch the reindexing, and mark each affected key once. -/
def costAfter (z : Ending) : ℝ := afterFee z

theorem paid_newLabels : Paid F id newLabels costAfter := by
  obtain ⟨p,C,u⟩ := regroup_program F
  have v : Computes F (fun z => regroup z.1 z.2)
      (fun z : Filing × Reserve.Strand.Routes => C*(listCost z.1.2.1 z.2.2.1+1)) :=
    ⟨p,fun z => u _ _⟩
  have h := Paid.input (F:=F) (a:=id (α:=Ending)) (T:=costAfter)
  apply (h.snd.fst.fst.pair h.snd.snd.snd).seq
  apply v.paid _ C
  intro z
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  change listCost z.2.1.1.2.1 z.2.2.2.2.1 + 1 ≤ afterFee z
  unfold afterFee
  omega

theorem paid_pending : Paid F id (fun z => pendingEdits (z,newLabels z)) costAfter := by
  have a := Paid.input (F:=F) (a:=id (α:=Ending)) (T:=costAfter)
  have b := paid_newLabels (F:=F)
  apply paid_union3 _ a.snd.fst.snd.fst b.snd.fst a.snd.snd.fst.snd.fst
  · intro i;apply Nat.cast_le.mpr;dsimp [afterFee];omega
  · intro i;apply Nat.cast_le.mpr;dsimp [afterFee];omega
  · intro i;apply Nat.cast_le.mpr;dsimp [afterFee];omega
  · intro i;exact Nat.one_le_cast.mpr (Nat.succ_pos _)

/-! Reindex the two colors from the union, charging all calls to the underlying codes. -/
theorem paid_nextLight :
    Paid F id (fun z => nextLight (z,newLabels z)) costAfter := by
  have a := Paid.input (F:=F) (a:=id (α:=Ending)) (T:=costAfter)
  have b := (paid_newLabels (F:=F)).fst
  have u := paid_pending (F:=F)
  exact ((a.fst.fst.pair (a.fst.snd.fst.fst.pair b.fst)).pair
    (b.pair a.snd.snd.fst.fst)).pair (a.fst.snd.snd.pair u.fst)

theorem paid_after : Paid F id afterRun costAfter := by
  obtain ⟨q,D,h⟩ := repaint_program F
  have a : Computes F Reserve.Strand.repaint (fun z => D*(3*z.2.2.1+1)) := ⟨q,h⟩
  apply (paid_newLabels (F:=F)).fst.pair
  apply paid_nextLight.seq
  apply a.paid _ (D*4)
  intro z
  unfold costAfter
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [mul_assoc D]
  apply Nat.mul_le_mul_left
  change 3*(pendingEdits (z,newLabels z)).1.1+1 ≤ 4*afterFee z
  have h₀ : 0 < afterFee z := Nat.succ_pos _
  have := pending_bound z
  omega

end NR53.Front.Look.ScanEnv
