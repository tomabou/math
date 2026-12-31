import NR53.KittiwakeMark
import NR53.VergeUnion
import NR53.KittiwakeDebit
import NR53.SkuaKeys

/-! Only the old pin and zero coefficient are required for a top outside the release set. These default entries are installed once and subsequently changed along the edit list. -/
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
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Archive.Wide Initial
variable {pops pins : Mem ℕ} {d roots : Ids} {mask : Mem Bool}
  {B : Basket} {s : Archive.Wide.Seed F}
  {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {a₁ : Filing} {raw : Mem (Pile F)}
variable {a₂ : Filing} {g₀ : Reserve.Shelf} {h₀ : Mem (Pile F)}
  {I : Type*} {T : I → ℝ} {Y : Type}

def filler (F : Type) [Field F] (i : ℕ) : Pile F :=
  (0,1,fun _ => (0,i,((blankPile F).2.2 0).2.2))

def standby (F : Type) [Field F] (n : ℕ) (pins : Mem ℕ) :=
  tab (blankPile F) n (fun i => filler F (pins i))

def replacePins (h : Mem (Pile F)) (pins : Mem ℕ) (d : Ids) :=
  overWrite h (fun i => filler F (pins i)) d

def Standby (w : Look R x P) (h : Mem (Pile F)) :=
  ∀ i : Fin n, h i.val = filler F (w.guide.stage.pin i).val

theorem standby_ok (a : Filed w.guide.stage.pin a₁) :
    Standby w (standby F n a₁.1) := by
  intro i
  rw [standby,tab_in _ _ i.isLt,a.key i]

theorem Releases.quiet (e : Releases w d) (v : ¬occurs d i.val) :
    w.guide.stage.pin i = w.childHub i ∧ w.peel.coeff i = 0 := by
  have r := mt (e.every i) v
  simp only [mem_union,splitting,ejected,mem_filter,mem_univ,true_and,not_or,ne_eq,
    not_not] at r
  exact r

def reveal (h : Mem (Pile F)) (q : Initial.Access F) (d : Ids) :=
  overWrite h (livePile q) d

theorem reveal_ok (g : ColdRows w x₀ pops) (a : Filed w.guide.stage.pin a₁)
    (h : Standby w h₀) (e : Releases w d) :
    let u := reveal h₀ (accessAt x₀ a₁.1 pops) d
    HeaderReads w u ∧ ReadsCoeff w u := by
  have t (i : Fin n) (o : w.opening (w.parts.ofAxis i)) :
      let z := Pile.top (reveal h₀ (accessAt x₀ a₁.1 pops) d i.val)
      z.2.1 = (w.childHub i).val ∧ z.2.2.1 = w.peel.coeff i := by
    dsimp only [reveal]
    rw [overWrite_read]
    split
    · have c := g.read_head i (by have := w.shortening i o; omega) (a.key i)
      exact ⟨c.1.trans (opening_child o),c.2.trans (old_coeff w i o)⟩
    next q =>
      obtain ⟨p,b⟩ := e.quiet q
      rw [h i,p,b]
      exact ⟨rfl,rfl⟩
  exact ⟨fun i o => (t i o).1,fun i o => (t i o).2⟩

/-! The temporary top view is built by point writes from the current group directory and the initial stack references. Reading one index of a delayed array remains subject to its access factor. -/
theorem write_fixed {u : X × ℕ → Y} {z : X → Mem Y} {d : X → Ids}
    (v : Fixed F u) (a : Fixed F z) (g : Fixed F d)
    (x : I → X) (h : Budget T) (l : ∀ i, ((d (x i)).1:ℝ) ≤ T i) :
    Paid F x (fun i => overWrite (z (x i)) (fun j => u (x i,j)) (d (x i))) T := by
  refine paid_overWrite (U:=fun _ => 1) (a.paid x h) (g.paid x h) h
    (fun _ => le_rfl) (fun i => by rw [mul_one];exact l i) ?_
  exact v.paid _ (fun _ => le_rfl)

theorem fixed_filler {i : X → ℕ} (a : Fixed F i) :
    Fixed F (fun x => filler F (i x)) := by
  have u := (blank_cost (F:=F) (X:=X)).snd.snd.get (.num 0)
  exact (Fixed.num 0).pair ((Fixed.num 1).pair
    ((Fixed.num 0).pair (a.pair u.snd.snd)).empty)

theorem paid_standby (x : I → ℕ × Mem ℕ) (h : Budget T) (l : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => standby F (x i).1 (x i).2) T :=
  Fixed.left.payTab blank_cost (fixed_filler (Fixed.left.snd.get Fixed.right)) x h l

theorem paid_replacePins (x : I → Mem (Pile F) × Mem ℕ × Ids) (h : Budget T)
    (l : ∀ i, ((x i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => replacePins (x i).1 (x i).2.1 (x i).2.2) T :=
  write_fixed (fixed_filler (Fixed.left.snd.fst.get Fixed.right))
    Fixed.left Fixed.right.snd x h l

theorem paid_reveal (x : I → Mem (Pile F) × Initial.Access F × Ids) (h : Budget T)
    (l : ∀ i, ((x i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => reveal (x i).1 (x i).2.1 (x i).2.2) T :=
  write_fixed (Initial.fixed_pile Fixed.left.snd.fst Fixed.right)
    Fixed.left Fixed.right.snd x h l

/-! Supply a temporary pile view and the release list using only the opening roots and their buckets. The output reflects every effect of popping a group. -/
abbrev Offer (F : Type) := (ℕ × Ids) × (Basket × Mem ℕ) × Mem (Pile F) × Initial.Access F

def offer (n : ℕ) (roots : Ids) (B : Basket) (x₀ : Cabinet F) (pins pops : Mem ℕ)
    (h : Mem (Pile F)) : Offer F :=
  ((n,roots),(B,pops),h,accessAt x₀ pins pops)

def folder (v : Offer F) : Archive.Wide.Reader :=
  (v.2.1,(v.1.1,v.2.2.2.2.1,rootMask v.1.2),v.1.2)

def presentTops (v : Offer F) : Ids × Mem (Pile F) :=
  let d := (Archive.Wide.release (folder v)).1
  (d,reveal v.2.2.1 v.2.2.2 d)

def amount (v : Offer F) := readTime (folder v)

theorem present_size (v : Offer F) :
    (presentTops v).1.1 ≤ NR53.Tape.expense v.1.2 (Archive.Wide.reads v.2.1.1 v.2.1.2) :=
  (drain_complete _ _ _ _).2.1

theorem present_budget (v : Offer F) :
    (presentTops v).1.1 + v.1.2.1 + 1 ≤ amount v := by
  rw [amount,readTime_eq]
  exact Nat.succ_le_succ (Nat.add_le_add_right (present_size v) _)

def preparedKeys (s : Archive.Wide.Seed F) (x₀ : Cabinet F) := prepareKeys s.1.1 (thin x₀)

theorem present_ok (p : Primitive s n (thin x₀).2) (g : ColdRows w x₀ pops)
    (a : Filed w.guide.stage.pin a₁) (h : Standby w h₀)
    (q : Log.Listed roots w.openingRoots) :
    let v := offer n roots (preparedKeys s x₀) x₀ a₁.1 pops h₀
    let z := presentTops v
    Releases w z.1 ∧ HeaderReads w z.2 ∧ ReadsCoeff w z.2 := by
  have e := releases_ok p g a.key (header_read q) q
  exact ⟨e,reveal_ok g a h e⟩

theorem amount_bound (g : ColdRows w x₀ pops) (B : Basket)
    (q : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts) (pins : Mem ℕ) (h : Mem (Pile F)) :
    amount (offer n roots B x₀ pins pops h) + unopened y x₀ B ≤
      unopened w x₀ B + w.openingRoots.card + 1 := by
  rw [amount,readTime_eq]
  change NR53.Tape.expense roots (Archive.Wide.reads B pops) + roots.1 + 1 + _ ≤ _
  have e := unopened_step y g B q b
  omega

/-! Uniform programs for indexing and supplying old stack cells. Their time is a multiple of the directory size or of the actual total of accessed row lengths. -/
theorem offer_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Offer F) (Ids × Mem (Pile F))) (C : ℕ), ∀ v,
      (p.run v).1 = presentTops v ∧ (p.run v).2 ≤ C*amount v := by
  let T := fun v : Offer F => (amount v:ℝ)
  have g : Budget T := Budget.of_nat (fun _ => Nat.succ_pos _)
  have a := Paid.input (F:=F) (a:=@id (Offer F)) (T:=T)
  have d : Paid F id (fun v : Offer F => rootMask v.1.2) T :=
    write_fixed (Fixed.bit true) (Fixed.bit false).empty Fixed.left.snd id g
      (fun v => Nat.cast_le.mpr (show v.1.2.1 ≤ amount v by have := present_budget v;omega))
  have e : Paid F id (@folder F) T :=
    a.snd.fst.pair ((a.fst.fst.pair (a.snd.snd.snd.snd.fst.pair d)).pair a.fst.snd)
  have b := (e.seq (Archive.Wide.paid_release _)).fst
  have z := (a.snd.snd.fst.pair (a.snd.snd.snd.pair b)).seq
    (paid_reveal _ g (fun v => Nat.cast_le.mpr
      (show (presentTops v).1.1 ≤ amount v by have := present_budget v;omega)))
  obtain ⟨p,C,t⟩ := b.pair z
  refine ⟨p,C,fun v => ⟨(t v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(amount v:ℝ) from (t v).2)

theorem key_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Branched.Refill.Fast.Frozen.Bank F × Cabinet F) Basket)
      (C : ℕ), ∀ (n : ℕ) (s : Archive.Wide.Seed F) (x : Cabinet F),
      Primitive s n (thin x).2 →
      let a := p.run (s.1.1,thin x)
      a.1 = preparedKeys s x ∧ a.2 ≤ C*(Archive.Wide.capacity s+1) := by
  let X := Branched.Refill.Fast.Frozen.Bank F × Cabinet F
  let T := fun v : X => ((v.1.1.1 * Archive.Wide.columns v.1+1:ℕ):ℝ)
  have h : Budget T := Budget.of_nat (fun _ => Nat.succ_pos _)
  obtain ⟨p,C,e⟩ := paid_keys (F:=F) id h (fun _ => Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨p,C,fun n s x q => ⟨(e _).1,?_⟩⟩
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ q.area))
  exact Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_mul];exact (e _).2)

end NR53.Front.Look.ScanEnv
