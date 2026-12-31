import Rank2.OnlineBatch.Seed

/-! Setup of a pass whose suffix includes recursion. A lower bound
for the prefix already suffices to justify reading an index range. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {I J α β : Type} {c a n d : ℕ}

theorem Toll.prefix {p : Flow A B α} {f : α → Flow B C β} (hp : Toll p n) :
    AtLeast (p.bind f).finish n := by
  intro K _ _ h x
  have t := hp h x x (fun i => (f i).compile (fun _ => Code.snd (A:=A))) (t:=0)
    (fun _ _ => Nat.zero_le _)
  simpa only [Flow.bind,Flow.finish,Code.run,Run.bind,Run.pure,Nat.zero_add,Nat.add_zero]
    using t

@[macro_inline] def EF'.preparePaid {view : J → α} {p : Flow A B α} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EF' p view c a) (hp : AtLeast p.finish n) :
    EF' p view (c+d) (a+d+1) where
  run h x :=
    let u := t ()
    let v := (e u.val he).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := (e _ he).ok h hx
    have hh := hp h y
    rw [ht.finish] at hh
    simp only [hz,Nat.zero_max]
    exact ⟨z,w,ht,hr,hc.prepare hh hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun v => (t ()).work+v+16) ht.2⟩

namespace Batch
open Listing

def full (I : Type) [Address I] [Listing I] : Run (Finset I) :=
  let r := Listing.make (I:=I) ()
  .step ⟨r.val,(Listing.sorted (I:=I)).nodup⟩ (r.work+16)

theorem full_value (I : Type) [Address I] [Listing I] [Fintype I] :
    (full I).val = Finset.univ := by
  ext i
  change i ∈ (Listing.make (I:=I) ()).val ↔ i ∈ Finset.univ
  simp [Listing.order]

theorem full_cost (I : Type) [Address I] [Listing I] [Fintype I] :
    (full I).work ≤ listCost (fee I+1) (Fintype.card I) := by
  have h := listing_fee (I:=I)
  have he : 1 ≤ limit (Fintype.card I) := by unfold limit;omega
  simp only [full,Run.step,listCost] at *
  rw [Nat.succ_mul (fee I)]
  have hh : 16 ≤ 512 * limit (Fintype.card I) * (Fintype.card I+1) := by
    rw [Nat.mul_succ]
    omega
  omega

end Batch
end Rank2.Online
