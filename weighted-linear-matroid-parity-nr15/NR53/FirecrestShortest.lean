import NR53.RivalRoot
import NR53.GateOne

/-! Read the exact number of inserted ordinary pairs from the two output masks, including the terminal gadgets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Rack.Loom
open Finset Matrix Ordinary Skew Fan Route
variable {F I : Type} [Field F] {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)}
  {B : Matrix I I F} {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
  {y : Answer}

theorem Index.insert_exact (o : x.Index d) (y : Answer) :
    (x.set y \ givenPairs x.p x.k).card =
      (x.picked y).ncard + (x.pureChoices y).ncard := by
  have c : x.picked y = ↑(x.candidates y) := by ext; simp [picked,candidates]
  have h : x.pureChoices y = ↑(x.literals y) := by ext; simp [pureChoices,literals]
  rw [c,h,Set.ncard_coe_finset,Set.ncard_coe_finset]
  refine le_antisymm (o.insertions y) ?_
  rw [← card_disjSum]
  apply card_le_card_of_injOn (fun j : Fin x.a ⊕ Fin x.c =>
    o.number (.inr (.inr j)))
  · intro i h
    rw [SetLike.mem_coe,mem_sdiff,member,given]
    rcases i with i | i
    · rw [o.axis]
      exact ⟨(mem_filter.mp (inl_mem_disjSum.mp h)).2,by omega⟩
    · rw [o.pure]
      exact ⟨(mem_filter.mp (inr_mem_disjSum.mp h)).2,by omega⟩
  intro i _ j _ e
  exact Sum.inr.inj (Sum.inr.inj (o.number.injective e))

theorem Index.count_length (o : x.Index d) (s : x.s = 2)
    (b : Completed (content x.tray) (x.set y) ∅) :
    x.length y + 1 = 2*((x.picked y).ncard + (x.pureChoices y).ncard) := by
  have v : 2*(x.set y).card + (∅ : Selection x.r).card = x.r := b.2
  have q : 2*(givenPairs x.p x.k).card + (loose x.r x.k).card = x.r := x.sized.tall
  rw [loose_count x,s] at q
  rw [card_empty] at v
  have l := card_sdiff_add_card_inter (x.set y) (givenPairs x.p x.k)
  have r := card_sdiff_add_card_inter (givenPairs x.p x.k) (x.set y)
  rw [inter_comm] at r
  rw [← o.insert_exact y]
  unfold length distance
  omega

/-! The successful two-terminal answer has least distance among all completions, and hence uses the fewest inserted pairs. -/
section
variable [DecidableEq F]

theorem one_shortest (s : x.s = 2)
    (b : Completed (content x.tray) (x.set y) ∅) :
    x.length x.one ≤ x.length y := by
  let z := (HI.first F).run x.state
  have v : Valid x.state := valid x.tray x.sized
  have e : Len.Report x.state x.r z := (HI.first F).ok x.state v (x.positive s)
  have t : (singles x.state).card = 2 := by
    rw [state,loose_mask]; exact (loose_count x).trans s
  have j : Augment x.state.1.matrix (x.state.1.decode x.state.2.1)
      (singles x.state) (x.set y) ∅ :=
    ⟨b,empty_subset _,by rwa [sdiff_empty]⟩
  have p := e.lower _ _ j
  have c : z.1 ≤ x.r := p.trans (Len.width v j.1)
  have h := (e.hit c).2.le.trans p
  change distance (x.baseInput.decode x.start.1) (x.set x.one) ≤
    distance (x.baseInput.decode x.start.1) (x.set y) at h
  rwa [show x.baseInput.decode x.start.1 = givenPairs x.p x.k from given_mask x.tray] at h

variable [Fintype I] [DecidableEq I]

theorem Describes.minimum (v : Describes x d o a m) (alt : Alt B) (s : x.s = 2)
    {C : Set (Fin x.a)} {G : Set (Fin x.c)} (c : Arraying.allowed d C)
    (t : NonsingularOn B (a.root G C ∅)) :
    (x.picked x.one).ncard + (x.pureChoices x.one).ncard ≤ C.ncard + G.ncard := by
  obtain ⟨z,_,g,f,b,_⟩ := v.realize alt (empty_subset _) c t
  have off := (v.both alt s).mpr ⟨empty_subset _,G,C,c,t⟩
  have k : Completed (content x.tray) (x.set x.one) (x.left x.one) :=
    (one_spec s).valid
  rw [off] at k
  have r := o.count_length s b
  rw [f,g] at r
  have l := o.count_length s k
  have h := one_shortest s b
  omega

end

end NR53.Rack.Loom
