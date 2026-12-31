import Rank2.Auto.Reserve
import Rank2.Auto.Sums
import Rank2.Online.Ops

/-! Evaluate partial sums in exactly the key order used by the
mathematical specification. One enumeration is charged per reduction. -/
set_option autoImplicit false
namespace Rank2.Online
variable {I K : Type} {A : Wire} {N c a j : ℕ} [Field K]

def total (f : I → Run K) (h : K → ℕ) : List I → Run K
  | [] => .step 0 48 (h 0)
  | i::l =>
    (f i).bind fun x => (total f h l).bind fun y => .step (x+y) 48 (h (x+y))

theorem total_same {f g : I → Run K} (he : ∀ i, Same (f i) (g i))
    (h k : K → ℕ) (l : List I) : Same (total f h l) (total g k l) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => exact (he i).bind fun _ => ih.bind fun _ => .step

variable [DecidableEq K] {p : I → Code A Scalar} (e : ∀ i, EC (p i) c a)

theorem total_ok (hc : a+j+1 ≤ c) (h : K → ℕ)
    {x : Storage A K} {y : A K} (hx : Rep N A x y) (l : List I) :
    let t := total (fun i => (e i).run h x) h l
    let r := (Code.sumList p l).run h y
    t.val = r.val ∧ t.peak = r.peak ∧ l.length ≤ r.work ∧
      Saved N c (j*(l.length+1)) r.work t.work := by
  induction l with
  | nil =>
    simp only [Code.sumList,Code.run,Run.step,total,List.length_nil,Nat.zero_add,
      Nat.mul_one]
    exact ⟨rfl,rfl,Nat.zero_le _,Saved.init (by omega) (by decide)⟩
  | cons i l ih =>
    obtain ⟨hv,hp,hl,hw⟩ := ih
    have he := (e i).ok h hx
    simp only [Code.sumList,Code.add,Code.run,Run.bind,Run.step,Arith.eval,Arith.cost,
      total,List.length_cons,Nat.mul_succ j (l.length+1),he.rep.scalar,hv,he.peak,hp,true_and]
    exact ⟨by omega, hw.prepend he.paid hc⟩

namespace EC
variable [Address I] [Listing I] [Fintype I]

@[macro_inline] def fixedSum (hc : a+(Listing.fee I+1)+1 ≤ c := by decide) :
    EC (Code.fixedSum p) c 0 where
  run h x :=
    let t := Listing.make (I:=I) ()
    let r := total (fun i => (e i).run h x) h t.val
    ⟨r.val,t.work+r.work+16,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨hv,hp,hl,hw⟩ := total_ok e hc h hx (Listing.make (I:=I) ()).val
    have ht := hw.settle Listing.work hl
    unfold Code.fixedSum
    rw [← Listing.order]
    exact ⟨hv,hp,ht⟩
  same := by
    intro K _ _ h g x
    have ht := total_same (fun i => (e i).same h g x) h g (Listing.make (I:=I) ()).val
    exact ⟨ht.1,congrArg (fun t => (Listing.make (I:=I) ()).work+t+16) ht.2⟩

end EC
end Rank2.Online

