import NR53.SparsePressEvents
import NR53.ResetProgram
import NR53.PageSpotCost

/-! Charge the actual compressed opening and exchange separately from the subsequent rebuilding of the stacks. -/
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
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Pages.Compressed Phys.Reader.Collect.Balance

section
open Contacts.Remap

def sparseLimit (δ : ℝ) (p r n d c H : ℕ) :=
  openingLimit n d c H + ((p:ℝ)+r+Flip.budget (9/4+δ) d n +
    sparsePrice δ n c d (2*d) H)

theorem time_pos (h : 0 < δ) (g : PressOK Y₀) : 1 ≤ pressTime δ Y₀ := by
  have e : (2:ℝ) ≤ 9/4+δ := by linarith
  exact le_add_of_le_of_nonneg (open_bounds _).1 (add_nonneg
    (zero_le_one.trans (fieldsFit e g.1).1) (zero_le_one.trans (price_min ..)))

theorem paid_along_sparse (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) :
    Paid F a (fun i => along (a i)) (fun i => pressTime δ (a i)) := by
  have u : Budget (fun i => pressTime δ (a i)) := fun i => time_pos h (g i).1
  have e := Fixed.var (F:=F) (X:=Sheet F × Pressed F × Table)
  have t := (e.fst.pair e.snd.fst).seq fixed_dispatch
  exact (Paid.input.pair (paid_sparse h a g l)).thenFixed (t.pair e.snd.snd) u

theorem limit_exchange (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (s₀ : Rounds.Summed z) :
    pressTime δ (sheet r p z v l u x) ≤
      sparseLimit δ p r z.1.1.1.1.1 z.1.1.1.1.2 (tickets z) (Roll.depth (unroll z)) :=
  add_le_add (limit_open a₀ b₀ s₀) le_rfl

end

/-! Compute the possible locations for the next contact reconstruction together with the exchange. -/
def operand (a : Sheet F) : Pages.Operand F := (a.2.2.1.2.1,compileJob (normInput a))
def exceptions (a : Sheet F) := spots (operand a)

set_option maxHeartbeats 1400000 in
theorem paid_directory_given (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (U : ι → ℝ) (C : ι → ℕ) (p₀ : Budget U)
    (c₀ : ∀ i, (compileJob (normInput (a i))).count ≤ C i)
    (y₀ : Paid F a (fun i => sparseInput (a i)) U) :
    Paid F a (fun i => exceptions (a i)) (fun i => priceWithPiles δ (a i) (U i) (C i)) := by
  let B := fun i => priceWithPiles δ (a i) (U i) (C i)
  let D := fun i => (a i).1.1.1.1.1.2
  let J := fun i => normInput (a i)
  let M := fun i => compileJob (J i)
  let V := fun i => revisionTime (9/4+δ) (D i) (J i).1
  let W := fun i => sparsePrice δ (M i).width (C i) (D i) (2*D i) (ceiling (a i))
  have hs : (2:ℝ) < 9/4+δ := by linarith
  have w (i) : Sized (J i).1 (D i) := (g i).1.1
  have r (i) : 0 ≤ V i := zero_le_one.trans (fieldsFit hs.le (w i)).1
  have s (i) : 0 ≤ W i := zero_le_one.trans (price_min ..)
  have u := p₀.nonneg
  have p (i) : U i ≤ B i := le_add_of_nonneg_right (add_nonneg (r i) (s i))
  have q (i) : V i ≤ B i := le_add_of_nonneg_of_le (u i) (le_add_of_nonneg_right (s i))
  have t (i) : W i ≤ B i := le_add_of_nonneg_of_le (u i) (le_add_of_nonneg_left (r i))
  have e := Paid.input (F:=F) (a:=a) (T:=B)
  have b := y₀.mono p
  have y := b.seq ((pay_compile (fun i => sparseInput (a i)) (d₀:=D) hs.le w).mono q)
  let O : ι → Pages.Operand F := fun i => ((a i).2.2.1.2.1,M i)
  choose Z hz using fun i => (g i).1.2
  have v := guide_from_piles h O Z (fun i => (hz i).1)
    (fun i => (a i).1.2) (fun i => ceiling (a i)) (fun i => (g i).2.1) (fun i => (g i).2.2)
  have p (i) : archiveBill δ (O i) (Z i).length (ceiling (a i)) ≤ W i :=
    price_mono h le_rfl (c₀ i) (hz i).2.1.le (hz i).2.2 le_rfl
  exact ((e.snd.snd.fst.snd.fst.pair y).pair e.fst.snd).seq
    (v.mono (fun i => (p i).trans (t i)))

theorem paid_directory (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) :
    Paid F a (fun i => exceptions (a i)) (fun i => pressTime δ (a i)) :=
  paid_directory_given h a g _ _ (fun i => (open_bounds (a i)).1)
    (fun i => direct_size (a i).1 (a i).2.2) (paid_input a l)

theorem paid_marked (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) :
    Paid F a (fun i => (along (a i),exceptions (a i))) (fun i => pressTime δ (a i)) :=
  (paid_along_sparse h a g l).pair (paid_directory h a g l)

end NR53.Branched.Restart
