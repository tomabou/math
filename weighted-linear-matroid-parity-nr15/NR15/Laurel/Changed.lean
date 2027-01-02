import NR15.Laurel.Notes
import NR15.Laurel.Build
import NR15.Laurel.Retain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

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
variable [NeZero n] {θ : Bool} {I : Set ℕ} {β : Spin.Structure (Fin n)} {X : Tableau F}
open NR15.Cedar

abbrev after (b : ArchiveIn F) := proxy (transition b).1 (transition b).2.1

set_option maxHeartbeats 1200000 in
theorem changed (b : Archived a α q x θ t) (g : Holds A w L J S a d v l x)
    (c₀ : Masks u K T) (e₀ : Tight A w L J S K T)
    (h : Initial (proxy x t) n I)
    (z : ∀ k ∈ I, ∀ i ∈ Old.area n t k, i ∉ a.order (J ∆ K)) :
    Preserved n (proxy x t) (after (revision n r p v l u x,t)) I := by
  obtain ⟨C,side,m,o,_⟩ := g.form
  obtain ⟨_,_,_,_,j⟩ := b.prepare g c₀ e₀ m o
  obtain ⟨_,⟨u',_⟩,_⟩ := b.change g c₀ e₀
  let D := orderJob (revision n r p v l u x) t
  let e : Fin n ≃ Fin D.width := Equiv.refl _
  let y := after (revision n r p v l u x,t)
  have a₀ := contains b
  have v₀ : (D.archive e).Span 0 D.count α.zone := a₀
  have f := j.readable.feed (Postorder.sound v₀)
  have r₀ : Run (proxy x t) y (D.session e) :=
    build (D:=D) (e:=e) rfl (fun _ => rfl) rfl (applies b) (applies u') a₀
      (rated u' (b.played g c₀ e₀)) f
  refine retain r₀ f h z ?_
  intro k d' i m'
  have l₀ := z k d' i m'
  have y₀ : i ∈ α.zone := a₀.inside k (Nat.zero_le _) (h.1 k d') i m'
  have c : (D.session e).charge 0 i = x.2 i.val :=
    (j.readable.initial α.zone i y₀).trans (ite_eq_right l₀)
  have a₁ : (fun i : Fin n => y.table.2 i.val) =
      Spin.twist (a.used (J ∆ K) T) (fun i => x.2 i.val) := g.names.negate g.mask c₀ _
  have k₀ : y.table.2 i.val = x.2 i.val := by
    refine (congrFun a₁ i).trans ?_
    rw [Layout.used,Spin.twist,ite_eq_right (by
      rw [List.mem_append]
      exact fun w => w.elim l₀ (fun y => j.outside i y y₀))]
  exact ⟨c.trans k₀.symm,k₀.symm⟩


end NR15.Laurel
