import GMP.Time.Search.Publish

/-!
# The upper label roll

In a reuse the entire batch is active. In an insertion the retiree is
skipped and a separate tip is appended after the batch for its copy
gate. Both lists are generated from the original predecessor keys.
-/

namespace GMP.Search.Roll.Upper

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes Climb

variable {n m k : ℕ} {x y g z : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Fork (Node n m)}

def active (g tip : ℕ) (z : Node n m) := (num z != g) && (num z != tip)

theorem active_zero (z : Node n m) : active 0 0 z = true := by simp [active,(positive z).ne']

theorem active_id (g tip z : Node n m) :
    active (num g) (num tip) z = true ↔ z ≠ g ∧ z ≠ tip := by
  simp only [active,Bool.and_eq_true,bne_iff_ne,Names.injective.ne_iff]

theorem installed (t : State (Node n m) Bit) (c : Config (Node n m))
    (f : Fork (Node n m)) (x y : Node n m) (ret : Option (Node n m × Node n m)) :
    let b := t.batch c f
    let w := t.install c b (t.armsPath f x y) ret
    w.vl = t.vl.push (t.live b) (c.height w) := by
  intro b w
  change t.vl.push (t.live b) (fun z => Path.level c.real (t.armsPath f x y z)) = _
  unfold VL.push
  congr 1
  funext j
  apply congrArg (t.vl.bucket j ++ ·)
  apply List.filter_congr
  intro z hz
  have mem := (List.mem_filter.mp hz).1
  have eq : w.path z = t.armsPath f x y z := (State.install_new mem).1
  simp [Config.height,eq]

theorem reuse_roster (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (old : t.Quiet) (diff : f.left ≠ f.right) :
    Roster c t (c.reuse t k x y f) (batch c t f) (active 0 0) := by
  have eq := (no_pivot bank scan found diff).batch_eq (of_scan bank scan found)
  rw [eq]
  refine ⟨State.batch_nodup,?_,?_⟩
  · intro z
    simp only [State.batch_mem,Config.reuse,State.join,State.install,
      Bool.or_eq_true,List.contains_iff_mem]
    cases h : t.labeled z <;> simp
  have live : (t.batch c f).filter (active 0 0) = t.live (t.batch c f) := by
    apply List.filter_congr
    intro z hz
    have free := (State.batch_mem.mp hz).2
    have keep : t.retired z = false :=
      Bool.eq_false_iff.mpr (fun a => Bool.noConfusion (free.symm.trans (old z a)))
    rw [active_zero,keep]; rfl
  rw [live]
  exact installed t c f x y none

theorem old_batch (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (_m : c.NewArm t f g) (hz : z ∈ batch c t f) :
    (c.step t f g).old z := by
  have known := (scan.found bank found).1.known _ (f.contains _ (mem_batch.mp hz).1)
  exact (bank.beforeChart.space _ scan.step.ready.good).old (.inr known)

theorem insert_roster (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (old : t.Quiet) (m : c.NewArm t f g) :
    let d := c.step t f g
    Roster c t (c.insertArm t k x y f d) (batch c t f ++ [d.tip]) (active (num g) (num d.tip)) := by
  intro d
  let w := t.pivot d
  have rank : Ranking c t w f := with_pivot bank scan found old m
  have eq : batch c t f = w.batch c f := rank.batch_eq (of_scan bank scan found)
  have idle : t.labeled d.tip = false := (bank.beforeChart.space _ scan.step.ready.good).spare _
  have prior : ∀ z ∈ w.batch c f, d.old z := fun z hz => old_batch bank scan found m (eq.symm ▸ hz)
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨State.batch_nodup,by simp,fun _ hz _ hv same =>
      (prior _ hz).2 (same.trans (List.mem_singleton.mp hv))⟩
  · intro z
    have ch : (c.insertArm t k x y f d).labeled z = true ↔
        t.labeled z = true ∨ z = d.tip ∨ z ∈ w.batch c f := by
      simp only [Config.insertArm,State.join,State.install,State.pivot,Bool.or_eq_true,
        beq_iff_eq,List.contains_iff_mem,w,or_assoc]
    rw [ch,List.mem_append,List.mem_singleton,rank.membership]
    unfold Config.arrivals
    grind only
  have live : (w.batch c f ++ [d.tip]).filter (active (num g) (num d.tip)) =
      w.live (w.batch c f) := by
    rw [List.filter_append]
    have empty : [d.tip].filter (active (num g) (num d.tip)) = [] := by simp [active]
    rw [empty,List.append_nil]
    apply List.filter_congr
    intro z hz
    have free := (rank.membership.mp hz).2
    have keep : t.retired z = false :=
      Bool.eq_false_iff.mpr (fun a => Bool.noConfusion (free.symm.trans (old z a)))
    apply Bool.eq_iff_iff.mpr
    rw [active_id]
    have ne : z ≠ d.tip := (prior z hz).2
    have dg : d.g = g := rfl
    simp [w,State.pivot,keep,dg,ne]
  rw [live]
  exact installed w c f x y (some (d.g,d.bud))

end GMP.Search.Roll.Upper
