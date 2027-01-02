import NR15.Tier.XhFirm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Coat
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o d t : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {γ : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}
  {ys xs : List (Slip F (Fin n))} {a b c : Slip F (Fin n)}
  {v w : Stamp n} {L : Set (Fin n)} {i j : Fin n}

variable [NeZero n]

def Short (γ : Fin n → Bool) (κ : Replace.Packet F) :=
  ∀ k < κ.1, ∀ l < κ.1, Old.area n κ k = Old.area n κ l →
    γ (Old.pin n κ k) = γ (Old.pin n κ l) → k = l

theorem at_color (a : AtRank n κ k v) : Old.pin n κ k = v.2 := by
  have p : (κ.2.1.2 k).1 = v.2.val := a.pin
  simp [Old.pin,p,v.2.isLt]

theorem no_equal (w : Organized γ κ) (h : Peel.Trace n κ κ')
    (e : k < l) (b : l < κ'.1) (g : Old.area n κ' k = Old.area n κ' l)
    (a : γ (Old.pin n κ' k) = γ (Old.pin n κ' l)) : False := by
  obtain ⟨L,ys,t,r⟩ := w
  obtain ⟨xs,c,d⟩ := h
  have s := Collect.Balance.unique_read t.2 c.2 (t.1.symm.trans c.1)
  subst ys
  obtain ⟨v,u,p,q,f⟩ := pair_rank d.2 e (b.trans_eq d.1)
  have y := r.sub (Collect.Balance.subfold xs)
  have j : [v,u].Sublist ((Fold.fold xs).map Bands.stamp) :=
    f.trans (List.filter_sublist.map _)
  have z : v ∈ (broad (Fold.fold xs)).map Bands.stamp := f.subset (by simp)
  obtain ⟨b,m,h⟩ := List.mem_map.mp z
  have v₁ : ¬Tiny v.1 := by
    rw [← h]
    simpa [Fold.tiny,Bands.stamp] using (List.mem_filter.mp m).2
  have x : v.1 = u.1 := p.area.symm.trans (g.symm.trans q.area)
  rw [at_color q,at_color p] at a
  exact no_loop y (folded_firm xs) j x v₁ a.symm

theorem trimmed (w : Organized γ κ) (h : Peel.Trace n κ κ') : Short γ κ' := by
  intro k e l b g a
  rcases lt_trichotomy k l with t|t|t
  · exact (no_equal w h t b g a).elim
  · exact t
  exact (no_equal w h t e g.symm a.symm).elim

end NR15.Coat
