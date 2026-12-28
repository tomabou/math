import GMP.Time.Search.Entrances

/-!
# The order of the actual HI batch

All required comparisons on both merge branches can be answered
before changing a single position, parent or retirement flag.
-/

namespace GMP.Search.Climb

open UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {s t : State V Bit} {x y g z v : V}
  {f : Fork V} {c : Config V} {k : ℕ}

theorem quiet {A : V → V → Bit}
    (h : c.Changes c.ChartSource (c.start A) k s) : s.Quiet := by
  induction h with
  | refl => exact Config.quiet_start _ _
  | next _ step ih =>
    cases step with
    | grow => exact Config.quiet_discover ih _
    | blossom => exact Config.quiet_merge ih

theorem high_sorted (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) :
    (pending s f.high).Pairwise fun z v => key c s v < key c s z := by
  have h := scan.step.ready.good
  exact (of_scan bank scan found).high_flight.sorted (bank.beforeChart.core _ h)
    h.1.2.2 (fun z hz => (scan.found bank found).1.known _
      (f.contains _ (high_arr (f := f) hz).1))

theorem low_sorted (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) :
    (pending s f.low).Pairwise fun z v => key c s v < key c s z := by
  have h := scan.step.ready.good
  exact (of_scan bank scan found).low_flight.sorted (bank.beforeChart.core _ h)
    h.1.2.2 (fun z hz => (scan.found bank found).1.known _
      (f.contains _ (low_arr (f := f) hz).1))

theorem tie_heads (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (hz : z ∈ pending s f.high) (hv : v ∈ pending s f.low)
    (eq : key c s z = key c s v) :
    f.left = f.right ∧ f.high.head? = some z ∧ f.low.head? = some v := by
  have r := (scan.found bank found).1
  have o := (bank.beforeChart.core _ scan.step.ready.good).ord
  have e := o.unique _ _ (o.pred _ (r.known _ (f.contains _ (high_arr hz).1)))
    (o.pred _ (r.known _ (f.contains _ (low_arr hv).1))) eq
  obtain ⟨same,a,b⟩ := (of_scan bank scan found).ends hz hv e
  have named := entrances bank scan found
  rw [Option.mem_def,named.high] at a
  rw [Option.mem_def,named.low] at b
  exact ⟨same,a,b⟩

theorem no_pivot (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (different : f.left ≠ f.right) :
    Ranking c s s f := by
  refine ⟨fun _ _ => rfl,high_sorted bank scan found,low_sorted bank scan found,
    fun _ _ _ _ => Iff.rfl,?_⟩
  intro z hz v hv eq
  exact (different (tie_heads bank scan found hz hv eq).1).elim

theorem with_pivot (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (old : s.Quiet) (m : c.NewArm s f g) :
    Ranking c s (s.pivot (c.step s f g)) f := by
  have h := scan.step.ready.good
  have space := bank.beforeChart.space _ h
  have core := bank.beforeChart.core _ h
  have r := (scan.found bank found).1
  refine ⟨?_,high_sorted bank scan found,low_sorted bank scan found,
    fun _ a _ b => insertion_keys m space core r a b,?_⟩
  · intro z hz
    have prior : (c.step s f g).old z := space.old (.inr (r.known _ (f.contains _ hz)))
    simp [State.pivot,prior.2]
  intro z hz v hv eq
  have ez := Option.some.inj ((tie_heads bank scan found hz hv eq).2.1.symm.trans m.first)
  have ne : v ≠ g := fun h => (of_scan bank scan found).apart hz ((h.trans ez.symm) ▸ hv)
  have live : s.retired v = false := Bool.eq_false_iff.mpr fun h =>
    Bool.noConfusion ((mem_pending.mp hv).2.symm.trans (old v h))
  change (s.retired z || z == g) = true ∧ (s.retired v || v == g) = false
  simp [ez,ne,live]

def stage (c : Config V) (s : State V Bit) (f : Fork V) :=
  if f.left = f.right then
    match f.high.head? with
    | none => s
    | some g => s.pivot (c.step s f g)
  else s

theorem actual (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (old : s.Quiet) :
    Ranking c s (stage c s f) f := by
  unfold stage
  split
  · next eq =>
    obtain ⟨g,m⟩ := (scan.found bank found).2 eq
    rw [m.first]
    exact with_pivot bank scan found old m
  · next ne => exact no_pivot bank scan found ne

theorem actual_batch (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (old : s.Quiet) :
    batch c s f = (stage c s f).batch c f :=
  (actual bank scan found old).batch_eq (of_scan bank scan found)

end GMP.Search.Climb
