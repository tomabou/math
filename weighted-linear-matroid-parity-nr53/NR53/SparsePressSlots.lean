import NR53.SparsePressHandProgram
import NR53.StackRunVisible
import NR53.SlotRunQueries

/-! Compute the stack directory and identify every visible component with the old resumption. -/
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

def directory (y : Sheet F) := Fast.ready (handed y)

theorem tape_room_after (h : 0 < δ) (g : PressOK Y₀) :
    Contacts.Remap.Runs.Short.tapeTime (copy (sent Y₀)).1 (clips Y₀) ≤ afterTime δ Y₀ :=
  (room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ) _ _).2.1.trans (after_room h g).2.2

theorem paid_stack_directory (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paid F a (fun i => directory (a i)) (fun i => afterTime δ (a i)) :=
  (paid_handed h a g l q).seq
    ((Fast.paid_ready (fun i => component (a i))).mono (fun i => tape_room_after h (g i).1))

theorem visit_room_after (h : 0 < δ) (g : PressOK Y₀) :
    Fast.visit (directory Y₀).1.1.1 ≤ afterTime δ Y₀ :=
  (Fast.time_room (Fast.parts (handed Y₀))).2.1.trans ((Fast.time_le (component Y₀)).trans
    ((Contacts.Remap.Runs.Short.tape_room _ _).2.1.trans (tape_room_after h g)))

theorem dir_valid (q : usable Y₀) :
    Fast.pile (directory Y₀) = (resume Y₀).1.1.2 ∧
    Fast.heads (directory Y₀) = (rejoin (along Y₀)).1.heads ∧
    Fast.fees (directory Y₀) = (rejoin (along Y₀)).1.fees :=
  ⟨(Fast.from_sheet q).pile_eq,(Fast.from_sheet q).heads_eq,(Fast.from_sheet q).fees_eq⟩

theorem paid_visible (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paid F a (fun i => ((rejoin (along (a i))).1.heads,(rejoin (along (a i))).1.fees))
      (fun i => afterTime δ (a i)) := by
  have e := fun i => visit_room_after h (g i).1
  have m := Fast.paid_headers (fun i => directory (a i)) (T:=fun i => afterTime δ (a i))
    (fun i => (Fast.visit_pos _).trans (e i))
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (e i))
  have t := (paid_stack_directory h a g l q).seq m
  simp only [fun i => (dir_valid (q i)).2.1,fun i => (dir_valid (q i)).2.2] at t
  exact t

/-! Discharge all recovery-index preconditions for the real exchange transcript. -/
section
open Restitch

theorem Rebuilt.root_facts {b : Package F} (a : Rebuilt A w L J S l b)
    (q : Priority b.1 b.1.width) : Slim.Roots b.1 := by
  obtain ⟨_,_,_,_,_,_,_,k⟩ := a
  rw [k.size] at q
  exact Slim.roots (k.setup q) k.order (Supports.names k.listed k.pairs) k.count

def slotInput (y : Sheet F) : Slim.Start F := (directory y,y.2.1.1.1,(handed y).2.2.1.1)

theorem slots_fit (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) :
    Slim.Fits (slotInput (sheet r p z v l u x)) := by
  let y := sheet r p z v l u x
  have ok := usable_at a₀ b₀ c e
  have q := pressOK a₀ b₀ c e
  have g := after_press_ordered a₀ c e
  have t : Rebuilt A w L K T u (rejoin (along y)) := Rebuilt.refold
    (U:=copy (sent y)) (S₀:=clips y) g.1 q.clipped.1
  have b : Restitch.Priority (rejoin (along y)).1 (rejoin (along y)).1.width :=
    refolded_priority (U:=copy (sent y)) (S₀:=clips y) g.2.2.2
  exact ⟨rfl,Fast.from_sheet ok,Slim.nested_at (y:=copy (sent y)) ok,t.root_facts b,
    t.legal.2,t.legal.1⟩

end

end NR53.Branched.Restart
