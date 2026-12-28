import GMP.Time.Search.Fuse

/-!
# The checked arrival list at a guarded Join

The two previously allocated stacks are borrowed for the merge.
Their contents and metadata are returned unchanged along with the
ordered array of all arrivals, including the possible retiree.
-/

namespace GMP.Search.Climb

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Blend

abbrev Working := Found × Stamps

def input (w : Working) : Source :=
  ((w.2,w.1.guide.parent),((0,w.1.highSize),w.1.work.high.stack),
    ((0,w.1.lowSize),w.1.work.low.stack))

def gather (w : Working) : Run (Working × Array ℕ) :=
  let z := w.1
  Cost.bind (Cost.frame combine ((z.1,z.guide.rep,z.guide.label,z.work.epoch,
    (z.work.high.1,z.work.high.marks),(z.work.low.1,z.work.low.marks)),input w)) fun u =>
  let h := u.1
  let r := u.2.1
  let a := h.2.2.2.2.1
  let b := h.2.2.2.2.2
  ret (((h.1,(h.2.1,h.2.2.1,r.1.2),h.2.2.2.1,
    (a.1,a.2,r.2.1.2),(b.1,b.2,r.2.2.2)),r.1.1),u.2.2)

theorem gather_checked : Checked Bit gather := by
  unfold gather input
  certify_cost [combine_checked]

variable {n m k : ℕ} {s : UMP.HI.State (Node n m) Bit} {f : Fork (Node n m)}
  {c : Config (Node n m)} {q : Guide} {a : Found} {t : Stamps} {x y : Node n m}

structure Ranks (t : Stamps) (c : Config (Node n m)) (s : UMP.HI.State (Node n m) Bit) :
    Prop where
  order : ∀ u, Config.Pending s u → ∀ v, Config.Pending s v →
    (notLater (stamp t (num (s.parent u))) (stamp t (num (s.parent v))) ↔
      key c s u ≤ key c s v)

theorem gather_val (w : Working) (d : Array ℕ)
    (out : (combine (input w)).1 =
      (((input w).1,stop (input w).2.1,stop (input w).2.2),d)) :
    (gather w).1 = (w,d) := by
  simp only [gather,bind_val,Cost.frame,out,ret]
  rfl

theorem predecessor (e : Entrances s f) (h : q.Models s) (z : Node n m)
    (hz : Config.arrivals s f z) :
    q.parent[num z]?.getD 0 = num (s.parent z) := by
  have prior := h.parent_eq z
  rw [Guide.upNum,h.name_eq,e.free _ hz,up,e.free _ hz] at prior
  exact prior

theorem gather_run (proof : Ranks t c s) (h : q.Models s) (data : a.Matches q s f)
    (e : Entrances s f) (route : c.Route s x y f) :
    (gather (a,t)).1 = ((a,t),((batch c s f).map num).toArray) ∧
    (gather (a,t)).2 ≤ 8 + 36 * (batch c s f).length := by
  have left : Holds (input (a,t)).2.1 (pending s f.high) := by
    refine ⟨(Nat.zero_add _).trans data.highLen.symm,?_⟩
    intro i hi
    change _ = some (a.work.high.entry (0+i))
    rw [Nat.zero_add]
    exact data.highStack i hi
  have right : Holds (input (a,t)).2.2 (pending s f.low) := by
    refine ⟨(Nat.zero_add _).trans data.lowLen.symm,?_⟩
    intro i hi
    change _ = some (a.work.low.entry (0+i))
    rw [Nat.zero_add]
    exact data.lowStack i hi
  have cmp : Compatible (input (a,t)).1 (earlier c s)
      (pending s f.high) (pending s f.low) := by
    intro z hz v hv
    have hi := high_arr (f := f) hz
    have lo := low_arr (f := f) hv
    simp only [input,data.keep,parentKey,predecessor e h _ hi,predecessor e h _ lo,earlier]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact proof.order v ⟨route.known _ (f.contains _ lo.1),lo.2⟩
      z ⟨route.known _ (f.contains _ hi.1),hi.2⟩
  obtain ⟨out,price⟩ := combine_spec cmp left right rfl rfl
  refine ⟨gather_val _ _ out,?_⟩
  rw [batch_length]
  change (combine (input (a,t))).2 + 0 + 1 ≤ _
  unfold steps
  exact (Nat.succ_le_succ price).trans (by omega)

theorem gather_actual (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (old : s.Quiet)
    (proof : Ranks t c s) (h : q.Models s) (data : a.Matches q s f) :
    (gather (a,t)).1 = ((a,t),(((stage c s f).batch c f).map num).toArray) ∧
    (gather (a,t)).2 ≤ 8 + 36 * (steps s f.high + steps s f.low) := by
  rw [← actual_batch bank scan found old,← batch_length c]
  exact gather_run proof h data (entrances bank scan found) (scan.found bank found).1

end GMP.Search.Climb
