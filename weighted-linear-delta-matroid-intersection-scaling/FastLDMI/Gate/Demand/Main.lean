import FastLDMI.Gate.Demand.Guard
import FastLDMI.Gate.Demand.Operands

/-! # Every operand of the marked search, including the unsuccessful trials

First construct a script in lockstep with the finite derivation of
the restricted loop. The listing semantics is single valued, hence
the conclusion covers every script with the given starting packet.
-/
open LDMI LDMI.Check
namespace FastLDMI.Gate.Demand
open Global Scaling Numeric Numeric.Dynamic Subcalls
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700
set_option maxHeartbeats 300000

variable {I K : Type} {n m : ℕ} [DecidableEq I] [Field K] [DecidableEq K]
variable (c : Marked.Controller (Fin n) I K) (r : Cache.Rig (Fin n) I K m)
  (find : Cache.Rig.Exposed (Fin n) I K → Pulse (Marked.Answer (Fin n) I))
  (P : Cache.Rig.Exposed (Fin n) I K → Prop) (α : I → ℤ) (data : Data (Fin n) I)
  (h : c.side.locate = r.locate (Platter.procedure find))

include h

theorem trial {x y g t} {q : Cap}
    (a : Marked.attempt (guarded c r find P) α (x,(Doubling.header data q).out) (y,g) t) :
    Marked.attempt c α (x,(Doubling.header data q).out) (y,g) t ∧
    ∃ l, Listing.Demand.Answered (Upper.search c r find α)
      (x,(Trial.header data q).value) (y,g) l ∧ Good P l := by
  obtain ⟨b,v,d,p,e⟩ := attempt c r find P α h a
  rw [Trial.header_value]
  exact ⟨b,_,⟨v,d,e,rfl⟩,response_good _ _ p⟩

theorem loop {x y t} {q : Cap} (a : Marked.Loop (guarded c r find P) α data x q y t) :
    Marked.Loop c α data x q y t ∧
    ∃ l, Listing.Demand.Batch (Upper.search c r find α) data x q y l ∧ Good P l := by
  induction a with
  | stop go =>
    obtain ⟨b,l,d,u⟩ := trial c r find P α data h go
    exact ⟨.stop b,_,.done d ((Trial.done_iff _).mpr rfl),one_good u _ _ _⟩
  | more go yes _ ih =>
    obtain ⟨b,l,d,u⟩ := trial c r find P α data h go
    obtain ⟨t,k,v,w⟩ := ih
    exact ⟨.more b yes t,_,.more d ((Trial.again_iff _).mpr yes)
      (Trial.change_value ..) v,more_good u w _ _ _⟩

theorem batch {x y t} (a : Marked.batchOp (guarded c r find P) α data x y t) :
    Marked.batchOp c α data x y t ∧
    ∀ y' l, (Listing.Demand.body (Upper.search c r find α) data).run x y' l →
      ∀ arg, Listing.Command.feed (Listing.Demand.Arg.solve arg) ∈ l → P arg := by
  obtain ⟨u,w,e⟩ := a
  obtain ⟨b,l,d,v⟩ := loop c r find P α data h w
  refine ⟨⟨u,b,e⟩,?_⟩
  rintro y' l' ⟨k,f,rfl⟩
  obtain ⟨_,rfl⟩ := d.single f
  exact finished_good v

end
end FastLDMI.Gate.Demand
