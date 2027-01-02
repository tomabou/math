import NR15.Cove.Law
import NR15.Root.HiGraft
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cove



open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest NR53.Branched.Rescan.Renew
open NR15.Root.High.Logbook NR15.Cedar
variable {P : Branched.Sheet F} {B : Raise.Batch F} {out : Raise.Done F}
  {cost : Fin p → ℤ} {R : Request F} {z₀ : Cabinet F} {u₀ : Mem Bool} {k₀ : ℕ} 
  {D : Matrix (Fin n) (Fin n) F} {X : Tableau F} {β : Spin.Structure (Fin n)}
variable [NeZero n]
variable {C : Matrix (Fin n) (Fin n) F} {f g : Replace.Packet F}
  {c₁ : Postorder.Split.Table} {K₀ : Grid F}
open NR53.Phase
local notation "mk" => refolded (copy R) c₁

theorem recount (a₀ : Crop.Slots (Function.Embedding.refl (Fin n)) (orderTag n f)
      (orderTag n g)) (h : Cedar.Legal n f) :
    Old.basis n g g.1 = Old.basis n f f.1 := by
  have sz : g.1 = f.1 := a₀.length
  rw [sz]
  suffices aux : ∀ k ≤ f.1, Old.basis n g k = Old.basis n f k from aux _ le_rfl
  intro k d₀
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨j,_,e⟩ := h.named k d₀
    have q : (g.2.1.2 k).1 = (f.2.1.2 k).1 := (a₀.pin k d₀ j e).trans e.symm
    have pin : Old.pin n g k = Old.pin n f k := by rw [Old.pin,Old.pin,q]
    have v : (orderTag n g).col k = (orderTag n f).col k := funext (a₀.row k d₀)
    have a : Old.advance n g k = Old.advance n f k := by
      rw [Old.advance,Old.advance,Old.delta,Old.delta,pin,v]
    change (Old.advance n g k).comp (Old.basis n g k) =
      (Old.advance n f k).comp (Old.basis n f k)
    rw [a,ih (Nat.le_of_succ_le d₀)]

theorem show_grid (e : SortedAt n d R)
    (h : Cedar.Legal n R.2.2) (u : Rebuilt A w L J S l mk)
    (v : readable n R.2.1 = Uncut.change C (Old.basis n R.2.2 R.2.2.1))
    (a₀ : Uncut.Depicts d (cut (mk).2.2 C) (fun i => (mk).2.2 i.val) K₀) :
    Window.Displays n (convert mk).1 K₀ := by
  obtain ⟨m,_,_,_,_,_,_,b⟩ := u
  obtain ⟨z,r,c,_⟩ := e.rates (c₁:=c₁)
  have a := b.size.symm.trans z
  subst m
  rw [← r] at a₀
  apply display b _ a₀
  rw [c,v]
  have t : Old.basis n (Refill.File.tape (Prod.fst mk)) (Refill.File.count (Prod.fst mk)) =
      Old.basis n R.2.2 R.2.2.1 := by
    rw [refolded_eq]
    exact recount (g:=(refresh R).1.tape) e.align.slots h
  rw [t]

end NR15.Cove
