import NR15.Tier.OdSize
import NR15.Tier.NbSwap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log
open Branched Branched.Refill Postorder Postorder.Split Contacts.Remap
open NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d o j : ℕ} [NeZero n]
  {i : Fin n} {e : Fin m ↪ Fin n} {c : Postorder.Split.Table}
  {κ κ' : Replace.Packet F} {μ : Fin n → Prop}
  {u : Moves F} {z : Log.Book F} {p : Mem ℕ} {x : Grid F}
  {A B G : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}


theorem copy_step (p : CopyCell n κ k κ' j) :
    step n κ' j = step n κ k := by
  have v : Old.pin n κ' j = Old.pin n κ k := by simp [Old.pin,p.pin]
  rw [step,step,Old.delta,Old.delta,v,p.row]

theorem full_copies (h : Copies n κ b κ' t l) :
    full n κ' t l = full n κ b l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have g := ih (fun i p => h _ (Nat.lt_succ_of_lt p))
    unfold full at g ⊢
    rw [taken (A:=fun _ => True) trivial,taken (A:=fun _ => True) trivial,g,
      copy_step (h l (Nat.lt_succ_self _))]

theorem full_cover (s : Splice.Covers κ κ' b) :
    full n κ' b κ.1 = full n κ 0 κ.1 := by
  apply full_copies
  intro o t
  rw [Nat.zero_add]
  exact s.cell t

theorem covered_sane (s : Splice.Covers κ κ' b) (h : Sane n κ') : Sane n κ := by
  have a (o) (w : o < κ.1) : Old.pin n κ' (b+o) = Old.pin n κ o := by
    simp [Old.pin,s.flags _ w]
  constructor
  · intro o t
    rw [← s.flags o t,h.address _ (s.cell (n:=n) t).bound,a o t]
  intro o t
  have x := s.cell (n:=n) t
  have y := h.zero _ x.bound
  rwa [Old.delta,a o t,x.row] at y

theorem future_bundle {s : Splice.Strip F}
    (h : Splice.Sound n s) (v : Splice.Covers s.1 κ' b) (y : Sane n κ') :
    Bundle n s.1 s.2.1 (future n s) :=
  ⟨covered_sane v y,_,_,grouped h,rfl⟩

theorem covered_lives (p : Orderly n κ') (h : Splice.Covers κ κ' b)
    (q : ∀ o < κ.1, Old.area n κ' (b+o) ⊆ Set.range e) : Lives e κ 0 κ.1 := by
  intro o _ w i t
  rw [Nat.zero_add] at w
  have r := h.cell (n:=n) w
  apply q _ w
  apply inside_delta (p.localAt _ r.bound)
  have a : Old.pin n κ' (b+o) = Old.pin n κ o := by simp [Old.pin,h.flags _ w]
  rw [Old.delta,a,r.row]
  exact t

end NR15.Reel
