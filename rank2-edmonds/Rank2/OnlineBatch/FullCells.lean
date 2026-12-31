import Rank2.OnlineBatch.Roll
import Rank2.Large.Each

/-! Apply a block in every cell. Only a label map is returned. All
payloads remain in the machine's immutable stores. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A W : Wire} {I J α : Type} [Fintype I] [Address I] [Listing I] [DecidableEq I]
  {p : I → Flow A A α} {f : J → α} {a c k : ℕ}

namespace EF'

@[macro_inline] def queueLoad {d : I → α}
    (u : Unit → Run (Slots I J)) (hv : Slots.view f (u ()).val=d)
    (hw : (u ()).work ≤ listCost k (Fintype.card I)) (hz : (u ()).peak=0)
    (e : ∀ i, EF' (p i) f c a) (hp : ∀ i, AtLeast (p i).finish 1) :
    EF' (Slots.queue p (ordered Finset.univ) d) (Slots.view f)
      (c+(a+1)+Listing.fee I+k) (1+Listing.fee I+1+k+1) where
  run h x := chain (u ()) fun d =>
    chain (Listing.make ()) fun l => Slots.roll (fun i => (e i).run h) l d x
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hl,hb⟩ := Slots.roll_ok e hp (Listing.make ()).val (u ()).val h hx
    rw [Listing.length] at hl
    have hs := hb (N+w) le_rfl (by omega)
    rw [hv,Listing.order] at ht
    refine ⟨z,w,?_,hr,?_⟩
    · simpa only [chain,hz,Listing.peak,Nat.zero_max,Listing.order] using ht
    · exact (Credit.prepare (a:=1) (c:=c+(a+1)) hs hl listing_fee).prepare hl hw
  same := fun h g x => Same.chain ⟨rfl,rfl⟩ fun d =>
    Same.chain ⟨rfl,rfl⟩ fun l => Slots.roll_same (fun i => (e i).same h g) l d x

variable {r : Flow (Both A W) (Both A W) α}

@[macro_inline] def shared (i : I) (e : EF' r f c a) (hc : 7 ≤ c := by decide) :
    EF' (Flow.shared i r) f c (2+1+a+1+1+(4+1)+1) :=
  e.fixed (EC.pair (EC.atIdx EC.fst i (by omega)) EC.snd)
    (EC.pair (EC.write (EC.seq EC.fst EC.fst) (EC.addr i (by omega))
      (EC.seq EC.snd EC.fst) hc) (EC.seq EC.snd EC.snd))

end EF'

omit [Address I] [Listing I] in
theorem AtLeast.cell (i : I) (v : Flow A A α) : AtLeast (Flow.cell i v).finish 1 := by
  intro K _ _ h x
  simp only [Flow.cell,Flow.finish,Flow.withData,Flow.post,Flow.pre,Flow.keep,Flow.bind,
    Flow.exec,Code.atIdx,Code.run,Run.pure,Run.bind,Run.step]
  omega

omit [Address I] [Listing I] in
theorem AtLeast.shared (i : I) (v : Flow (Both A W) (Both A W) α) :
    AtLeast (Flow.shared i v).finish 1 := by
  intro K _ _ h x
  simp only [Flow.shared,Flow.finish,Flow.withData,Flow.post,Flow.pre,Flow.keep,Flow.bind,
    Flow.exec,Code.atIdx,Code.run,Run.pure,Run.bind,Run.step]
  omega

omit [Address I] [Listing I] in
theorem cells_eq (p : I → Flow A A α) (l : List I) (d : I → α) :
    Flow.cells p l d = Slots.queue (fun i => Flow.cell i (p i)) l d :=
  Slots.queue_eq _ (fun _ => rfl) (fun _ _ _ => rfl) _ _

omit [Address I] [Listing I] in
theorem across_eq (p : I → Flow (Both A W) (Both A W) α) (l : List I) (d : I → α) :
    Flow.across p l d = Slots.queue (fun i => Flow.shared i (p i)) l d :=
  Slots.queue_eq _ (fun _ => rfl) (fun _ _ _ => rfl) _ _

namespace EF'
@[macro_inline] def eachFrom (d : Slots I J)
    (e : ∀ i, EF' (p i) f c a) (hc : 3 ≤ c := by decide) :
    EF' (Flow.each p (Slots.view f d)) (Slots.view f)
      (c+(0+1+a+1+1+(0+1)+1+1)+Listing.fee I) (1+Listing.fee I+1+1) := by
  rw [Flow.each,cells_eq]
  exact queueLoad (k:=0) (fun _ => .pure d) rfl (Nat.zero_le _) rfl
    (fun i => cell i (e i) hc) (fun i => AtLeast.cell i (p i))

@[macro_inline] def manyFrom (d : Slots I J)
    {q : I → Flow (Both A W) (Both A W) α}
    (e : ∀ i, EF' (q i) f c a) (hc : 7 ≤ c := by decide) :
    EF' (Flow.many q (Slots.view f d)) (Slots.view f)
      (c+(2+1+a+1+1+(4+1)+1+1)+Listing.fee I) (1+Listing.fee I+1+1) := by
  rw [Flow.many,across_eq]
  exact queueLoad (k:=0) (fun _ => .pure d) rfl (Nat.zero_le _) rfl
    (fun i => shared i (e i) hc) (fun i => AtLeast.shared i (q i))
end EF'
end Rank2.Online
