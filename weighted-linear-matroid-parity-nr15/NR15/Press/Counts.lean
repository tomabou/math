import NR15.Press.Snapshot
import NR15.Contact.Ports
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Ordinary NR53.Phys.Reader NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phase NR53.Wedge NR53.Branched.Rescan.Period
open scoped Classical symmDiff
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n m r p h k b i j d l c D : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {v : Addr} {e u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d₀ : Packing.IndexStack F} {y : Branched.Sheet F}

theorem real_size (a : Layout p S n) (J : Selection p) : (a.order J).length = 2*#J := by
  rw [Layout.order,Contact.leg_size]
  have q : (univ.toList.filter (· ∈ J)).Nodup := univ.nodup_toList.filter _
  rw [← List.toFinset_card_of_nodup q]
  simp

set_option maxHeartbeats 1600000 in
theorem counts (a₀ : Branched.Full A w L J S e (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (f : Tight A w L J S K T) :
    let y := sheet r p z v e u x
    moves y = 2*#(J ∆ K) + #(S \ T) ∧
    ∃ U : List (Fin (operand y).2.width), OpenInput (operand y).1 (operand y).2 U ∧
      #(Bands.rowSet (operand y).2.width (operand y).1) = z.1.1.1.1.2 ∧
      U.length = 2*#(J ∆ K) ∧ U.length ≤ 2*z.1.1.1.1.2 := by
  obtain ⟨τ,h,q⟩ := normalized_license a₀ c f
  obtain ⟨⟨G,vs,t,w⟩,m⟩ := original_color a₀ b₀
  obtain ⟨ws,u₀,r₀,y⟩ := w.filtered t h.2.2.2.1
  refine ⟨?_, (layout τ).order (J ∆ K),Canvas.open_input ⟨q,?_,?_⟩,
    m,real_size _ _,h.1.realChanges c f⟩
  · obtain ⟨C,b,g,s,_⟩ := h.1.form
    have j := h.1.names.valid h.1.mask c g s f
    let a := layout τ
    rw [← Contact.used_size a]
    have t := Contact.enum_size (Flip.planned j).chosen rfl
      (s:=fun i => decide (i ∈ (a.used (J ∆ K) T).reverse)) fun i =>
        (j.mask i).trans (decide_eq_true_iff).symm
    refine t.trans ?_
    rw [Contact.count,Fintype.card_subtype,← List.toFinset_card_of_nodup j.nodup]
    congr 1
    ext i
    simp [a]
  · exact Bands.move_bound (t₀:=(normalized z x).2) ⟨G,ws,u₀,r₀,y⟩ rfl rfl rfl
  exact (Reduce.Peel.initial_pad z).clean x


end NR15.Press
