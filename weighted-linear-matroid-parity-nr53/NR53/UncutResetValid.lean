import NR53.RestartReady
import NR53.WindowDisplay
import NR53.UncutResetMotion
import NR53.UncutResetEntries
import NR53.RestartLimit
import NR53.UncutResetFinish
import NR53.ResetFull

/-! The linear part of the encoded exterior-algebra operator is exactly the axis map required by the long movement program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {y : Package F} {c : Mem F} {Z : Grid F} {a : ℕ}

section

def wholeForm (x : Refill.File F) (H : Form F (Fin n → F))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :=
  (Refill.tag x n).motion (Spin.forestForm H A₀) x.count

namespace Global
variable (z : Global τ x α q P₀ A₀ H f G)
include z

theorem whole :
    Uncut (topForm H A₀) (Recording.label τ) (x.pile n x.count)
      f (Spin.physical H) (Spin.physical (wholeForm x H A₀)) (Spin.mat A₀) := by
  have u := z.built
  have b : vac (A₀ 1) ≠ 0 := by rw [u.confined.one];simp
  refine ⟨z.trace,(Spin.mat_bij u.operator b).1,?_⟩
  intro i k
  have e := z.order.kept.all_entries z.count (Spin.forestForm H A₀) (axis F i) (axis F k)
  refine e.symm.trans ?_
  exact congrArg (fun M : Form F (Fin n → F) =>
    M.val (Spin.mat A₀ (axis F i)) (Spin.mat A₀ (axis F k)))
    (Refill.matrix_read (wholeForm x H A₀)).symm

theorem view_uncut (g : Marks τ c) (l : UniformGate τ x.rows) (v : Addr) :
    let y := start (depot x v c) 0
    Uncut (topForm H A₀) (Recording.label τ) (piles n y)
      (currentPin n y) (entries n y) (Spin.physical (wholeForm x H A₀)) (Spin.mat A₀) := by
  have r := z.reading (v:=v) g l
  dsimp only
  rw [z.decode,r.1,r.2]
  exact z.whole

end Global

end

/-! Unmasked entries and the single dummy row form the initial numerical rectangle for a restarted long move. -/
section

def transcript (x : Refill.File F) := ordered x.width x.rows x.table x.tape

def framed (n d : ℕ) (c : Mem F) (Z : Grid F) :=
  rectangle (d+1) (n+1) (fun i j => if i = 0 then c (j-1) else Z (i-1) (j-1))

def depictsInput (y : Package F) (Z : Grid F) :=
  framed y.1.width y.1.rows y.2.2 Z

def Matches (y : Package F) (Z : Grid F) :=
  ∀ i < y.1.rows, ∀ j < y.1.width, Z i j = (transcript y.1).atStep y.1.count i j

namespace Supports
variable (a₁ : Supports A w L J S l τ y α q P₀ A₀ H)
include a₁

theorem entry (u : Matches y Z) (i j : Fin n) (b : i.val < y.1.rows) :
    Z i.val j.val = Spin.physical (wholeForm y.1 H A₀) i j := by
  rw [u i.val b j.val (j.isLt.trans_eq a₁.size.symm),transcript,a₁.size]
  exact Ordered.unmasked a₁.board a₁.order.kept a₁.count _ _ b

theorem given (u : Matches y Z) :
    Window.Displays (Window.axes (convert y).1) (convert y).1 (depictsInput y Z) := by
  obtain ⟨f,G,g⟩ := a₁.full
  have w : Window.axes (convert y).1 = n := a₁.size
  rw [w]
  refine ⟨_,_,_,_,g.view_uncut a₁.marks a₁.uniform y.2.1,?_,?_⟩
  · intro i
    rw [depictsInput,framed,a₁.size,rectangle_in _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)]
    simp; rfl
  intro i j a
  change i.val < y.1.rows at a
  rw [depictsInput,framed,a₁.size,rectangle_in _ (Nat.succ_lt_succ a) (Nat.succ_lt_succ j.isLt)]
  simpa using a₁.entry u i j a

end Supports

theorem Rebuilt.display (h : Rebuilt A w L J S l y) (u : Matches y Z) :
    Window.Displays (Window.axes (convert y).1) (convert y).1 (depictsInput y Z) := by
  obtain ⟨_,_,_,_,_,_,_,q⟩ := h
  exact q.given u

end

/-! The same compressed cuts are valid on the cleaned leaf matrix. The old contact masks may be discarded for the additional terminal pass. -/
section
open Postorder.Split Contacts.Remap
variable {S₀ : Table} {X : Shrink F} {U : Copy F} {ι : Type*} {σ δ : ℝ}
  {t₁ : TaggedIn F} {z₁ : Sheet F}

theorem Rebuilt.valid_uncut (b₁ : Rebuilt A w L J S l y)
    (v₁ : Runs.Blocks y.1.count (transcript y.1).pin S₀) :
    Runs.Valid (transcript y.1) S₀ := by
  obtain ⟨n,τ,α,q,P,M,H,u⟩ := b₁
  have sz : y.1.width = n := u.size
  subst n
  let x := y.1
  have t := u.order.kept.taped
  have r : x.count = α.nodes := u.count
  refine ⟨v₁,?_,?_,?_,u.small,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=α.zone)
    have b := t.span
    rw [zero_add,← r] at b
    exact b
  · intro i b
    exact tab_in 0 id b
  · intro i b
    exact tab_in 0 id b
  · intro i b e
    let j : Fin x.width := ⟨i,b⟩
    have k : x.table.1.2.1 j.val = rowBits x.width x.rows j := u.board.color j
    change x.table.1.2.1 j.val = true at e
    rw [k,rowBits,decide_eq_true_eq] at e
    exact e
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o) (by rw [zero_add,← r];exact b)
  change (transcript x).pin o = j.val at f
  change rectangle x.count x.width x.vectors o j.val = 1 at hj
  rw [rectangle_in _ (show o < x.count from b) j.isLt] at hj
  change x.vectors o ((transcript x).pin o) = 1
  rwa [f]

def fullGrid (y : Package F) (S₀ : Table) :=
  Runs.finalGrid (Runs.fold (transcript y.1) S₀)

def readyGrid (t : TaggedIn F) := depictsInput (rejoin t) (fullGrid (rejoin t) t.2)

theorem Rebuilt.uncut_grid (u : Rebuilt A w L J S l (rejoin t₁))
    (b₁ : Divided (copy t₁.1).1 t₁.2) :
    Window.Displays (Window.axes (convert (rejoin t₁)).1)
      (convert (rejoin t₁)).1 (readyGrid t₁) := by
  have g := u.valid_uncut (S₀:=t₁.2) b₁.reindex
  exact u.display (Z:=fullGrid (rejoin t₁) t₁.2)
    (fun _ a _ b => Runs.folded_final g a b)

/-! The address maps, the adjusted transaction dimensions and the source row are all materialized by scalar code. -/
section
variable {v₁ : ι → Package F} {Z₁ : ι → Grid F} {T₁ : ι → ℝ} {v₂ : ι → TaggedIn F}

def frameCost (y : Package F) := ((y.1.rows:ℝ)+1)*((y.1.width:ℝ)+1)

theorem cost_box (y : Package F) :
    1 ≤ frameCost y ∧ (y.1.rows:ℝ)+1 ≤ frameCost y ∧ (y.1.width:ℝ)+1 ≤ frameCost y := by
  unfold frameCost
  exact ⟨one_le_mul_of_one_le_of_one_le (by simp) (by simp),
    le_mul_of_one_le_right (by positivity) (by simp),
    le_mul_of_one_le_left (by positivity) (by simp)⟩

theorem pay_transcript (v₁ : ι → Package F) :
    Paid F v₁ (fun i => transcript (v₁ i).1) (fun i => frameCost (v₁ i)) := by
  have b : Budget (fun i => frameCost (v₁ i)) := fun i => (cost_box _).1
  have e := Fixed.var (F:=F) (X:=Package F)
  have p := e.fst.fst.fst.snd
  have n := p.fst.fst.fst
  have d := e.fst.fst.fst.fst
  have a := n.payTab (.num 0) Fixed.right v₁ b
    (fun _ => (le_add_of_nonneg_right zero_le_one).trans (cost_box _).2.2)
  have w := p.snd.fst.pair ((n.pair p.snd.snd.fst.snd).pair p.snd.snd.snd)
  have u := w.pair (p.fst.snd.pair p.fst.fst.snd)
  exact (u.paid v₁ b).pair ((d.paid v₁ b).pair (a.pair a))

theorem pay_frame (v₁ : ι → Package F) (Z₁ : ι → Grid F) :
    Paid F (fun i => (v₁ i,Z₁ i)) (fun i => depictsInput (v₁ i) (Z₁ i))
      (fun i => frameCost (v₁ i)) := by
  let X := Package F × Grid F
  have b : Budget (fun i => frameCost (v₁ i)) := fun i => (cost_box _).1
  have e := Fixed.var (F:=F) (X:=X)
  have w := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have p := e.fst.fst.fst.fst
  have d := p.fst.inc (.num 1)
  have n := p.snd.fst.fst.fst.inc (.num 1)
  have k := w.fst.fst
  have j := w.snd.dec (.num 1)
  have r := Fixed.by_test (w.fst.snd.eq (.num 0)) (k.fst.snd.snd.get j)
    ((k.snd.get (w.fst.snd.dec (.num 1))).get j)
  refine d.payRect n r (fun i => (v₁ i,Z₁ i)) b ?_
  intro i
  push_cast
  exact ⟨(cost_box _).2.1,(cost_box _).2.2,le_rfl⟩

/-! After the ordinary sparse reconstruction, a terminal rectangle of all entries can be obtained within the same asymptotic allowance. -/

def grid (y : Sheet F) := readyGrid (along y)

end

end

end NR53.Branched.Restart
