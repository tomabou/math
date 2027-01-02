import NR53.SparsePressJoint

/-! A single program from the original sheet to the rebuilt packet and the search data for refilling the stacks. -/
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
open Contacts.Remap

def usable (y : Sheet F) :=
  Runs.Short.Sound (copy (sent y)).1 (clips y) (exceptions y)

theorem usable_at (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) :
    usable (sheet r p z v l u x) := by
  have g := pressOK a₀ b₀ c e
  refine ⟨?_,reserved a₀ c e,tracks g⟩
  obtain ⟨_,_,_,_,_,_,_,b⟩ := (after_press a₀ c e).1
  exact b.admissible g.clipped.1

def component (y : Sheet F) : Labeled F := (copy (sent y),clips y,exceptions y)

def afterTime (δ : ℝ) (y : Sheet F) :=
  pressTime δ y + linear (sent y).1 + reconstruction (9/4+δ) (copy (sent y)).1 (clips y)

def handed (y : Sheet F) := (component y,rejoin (along y))

theorem after_room (h : 0 < δ) (g : PressOK Y₀) :
    pressTime δ Y₀ ≤ afterTime δ Y₀ ∧ linear (sent Y₀).1 ≤ afterTime δ Y₀ ∧
    reconstruction (9/4+δ) (copy (sent Y₀)).1 (clips Y₀) ≤ afterTime δ Y₀ := by
  have a := zero_le_one.trans (time_pos h g)
  have b : 0 ≤ linear (sent Y₀).1 := by unfold linear;positivity
  have c := zero_le_one.trans (room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ)
    (copy (sent Y₀)).1 (clips Y₀)).2.2.2
  exact ⟨(le_add_of_nonneg_right b).trans (le_add_of_nonneg_right c),
    (le_add_of_nonneg_left a).trans (le_add_of_nonneg_right c),
    le_add_of_nonneg_left (add_nonneg a b)⟩

theorem paid_handed (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paid F a (fun i => handed (a i)) (fun i => afterTime δ (a i)) := by
  have r := fun i => after_room h (g i).1
  have y := (paid_marked h a g l).mono (fun i => (r i).1)
  have t := y.fst.fst.seq ((pay_copy _).mono (fun i => (r i).2.1))
  have f : Paid F a (fun i => component (a i)) (fun i => afterTime δ (a i)) :=
    t.pair (y.fst.snd.pair y.snd)
  exact f.pair (f.seq ((paid_joint (square_product F δ h) (by linarith)
    (fun i => component (a i)) q).mono (fun i => (r i).2.2)))

/-! A structural price for rebuilding the full contact packet. Neither opening nor translation contains width times record count. -/
def translation (n c b : ℕ) :=
  ((b:ℝ)+1)*(((n:ℝ)+1)*logFactor c) + ((b:ℝ)+1)*((n:ℝ)+c+1)

def handLimit (δ : ℝ) (p r n d c H : ℕ) :=
  sparseLimit δ p r n d c H + fee (9/4+δ) p r n d (6*d+2) + translation n c (6*d+2)

theorem translate_mono {X : Shrink F} {S₀ : Table} {n c b : ℕ}
    (e : X.width ≤ n) (l : X.count ≤ c) (g : S₀.1 ≤ b) :
    Runs.Short.gridTime X S₀ + Runs.Short.stripeTime X S₀ ≤ translation n c b := by
  unfold Runs.Short.gridTime Runs.Short.rowTime Runs.Short.seek Runs.Short.stripeTime
    Runs.Short.layerTime Stairs.price translation
  have z := logFactor_mono l
  gcongr

theorem after_value (δ : ℝ) (Y : Sheet F) :
    let g := (copy (sent Y)).1
    let l := clips Y
    afterTime δ Y = pressTime δ Y + (linear (sent Y).1 +
      Contacts.Remap.bill (9/4+δ) (Runs.fold g.order l)) +
      (Runs.Short.gridTime g l + Runs.Short.stripeTime g l) := by
  dsimp only
  rw [afterTime,reconstruction,Runs.Short.cost]
  ring

theorem limit_handed (h : 0 < δ) (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T)
    (s₀ : Rounds.Summed z) :
    afterTime δ (sheet r p z v l u x) ≤
      handLimit δ p r z.1.1.1.1.1 z.1.1.1.1.2 (tickets z) (Roll.depth (unroll z)) := by
  have q := pressOK a₀ b₀ c e
  have g := after_press a₀ c e
  let y := sheet r p z v l u x
  have t : (copy (sent y)).1.count ≤ tickets z := direct_size z x
  rw [after_value,handLimit]
  exact add_le_add (add_le_add (limit_exchange a₀ b₀ s₀)
    (add_le_add le_rfl (page_mono (σ:=9/4+δ) (by linarith) g.2.1 g.2.2 q.clipped.2)))
    (translate_mono g.2.2 t q.clipped.2)

end NR53.Branched.Restart
