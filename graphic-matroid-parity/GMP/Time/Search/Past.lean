import GMP.Time.Search.Mutations

/-!
# The no-past property, including newly internal contacts

A pending entrance names its own block. An older label in that block
can never precede the entrance's predecessor in rank. Across blocks,
SO1 supplies the same conclusion from the actual edge. This direct
argument avoids recovering the original discovery of an inherited bud.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V} {s t : State V Bit}
  {x y z v g : V} {k a b r i j : ℕ} {M : V → V → Bit} {p q : V → Code V}
  {f : Fork V}

/-- The predicate includes the entire old slot list, in both blocks. -/
def NoPast (c : Config V) (M : V → V → Bit) (k : ℕ)
    (s t : State V Bit) (q : V → Code V) : Prop :=
  ∀ ⦃r i z⦄, c.model.vl t r i = some z → c.model.vl s r i ≠ some z →
    ∀ ⦃a j v⦄, c.model.vl s a j = some v → r+a < 2*k+1 → value M (q z) (q v) = 0

theorem Chart.rank (a : Chart c M s p) (bank : c.Bank) (h : c.ChartSource s)
    (pending : Config.Pending s z) (label : s.labeled v = true)
    (contact : value M (p z) (p v) ≠ 0) :
    c.rank s (s.parent z) ≤ c.rank s v := by
  by_cases same : s.block z = s.block v
  · have floor := h.1.2.2.label _ label
    rw [Config.floorRank,← same,h.2.2.1.tracked.names.waiting _ pending.2] at floor
    exact floor
  · rw [a.sound same,bit_ne] at contact
    exact (bank.beforeChart.core _ h).ord.so1 _ _ pending.1 label contact

theorem Chart.earlier (u : Chart c M s p) (bank : c.Bank) (h : c.ChartSource s)
    (pending : Config.Pending s z) (slot : c.model.vl s a j = some v)
    (before : a < c.height s (s.parent z)) : value M (p z) (p v) = 0 := by
  have ord := (bank.beforeChart.core _ h).ord
  obtain ⟨lv,ev⟩ := ord.slots _ _ _ slot
  by_contra contact
  have le := ord.monotone _ _ (ord.pred _ pending.1) lv (u.rank bank h pending lv contact)
  exact before.not_ge (le.trans_eq ev)

theorem patched_earlier (u : Chart c M s p) (bank : c.Bank)
    (scan : c.MergeScan s k x y) (found : s.fork x y = some f) (m : c.NewArm s f g)
    (pending : Config.Pending s z) (slot : c.model.vl s a j = some v)
    (before : a < c.height s (s.parent z)) :
    value M (patch (c.step s f g) M p (f.low.head?.getD g) z) (p v) = 0 := by
  let d := c.step s f g
  have h := scan.step.ready.good
  have core := bank.beforeChart.core _ h
  have space := bank.beforeChart.space _ h
  have ins := arm bank scan found m
  have ok := ins.ok
  have old : d.old z := space.old (.inr pending.1)
  have prior := u.earlier bank h pending slot before
  by_cases retire : z = d.g
  · rw [retire,patch_g ok,value_nil]
  rw [patch_old old retire]
  split
  · next step =>
    obtain ⟨eq,hs⟩ := step
    rw [← eq] at hs ⊢
    obtain ⟨_,inside,touch⟩ := (shift_iff ok u.sound ins.whole).mp hs
    obtain ⟨pz,_,_⟩ := core.ord.child m.branch old inside touch
    obtain ⟨pg,_,ng⟩ := core.ord.child m.branch ok.old_g ok.gone ok.arc.symm
    have eg : s.parent (c.step s f g).g = s.parent z := pg.trans pz.symm
    have kg : Config.Pending s (c.step s f g).g :=
      ⟨(m.branch.ancestor _ ok.old_g ok.gone).1,Bool.eq_false_iff.mpr ng⟩
    have hit := u.earlier bank h kg slot (by rw [eg]; exact before)
    have clean := ins.clean u
    rw [value_both (clean _ inside touch) (clean _ ok.gone ok.arc.symm),prior,hit,zero_add]
  · exact prior

theorem merge_earlier (u : Chart c M s p) (bank : c.Bank)
    (scan : c.MergeScan s k x y) (pending : Config.Pending s z)
    (slot : c.model.vl s a j = some v) (before : a < c.height s (s.parent z)) :
    value M (mergeCode c s M p x y z) (p v) = 0 := by
  have prior := u.earlier bank scan.step.ready.good pending slot before
  unfold mergeCode
  cases found : s.fork x y with
  | none => exact prior
  | some f =>
    by_cases e : f.left = f.right
    · obtain ⟨g,m⟩ := (scan.found bank found).2 e
      simp only [ite_eq_left e,m.first]
      exact patched_earlier u bank scan found m pending slot before
    · simp only [ite_eq_right e]
      exact prior

/-- A new Join position is at or above the current high level and is
inserted strictly after the high endpoint in case of equality. -/
theorem release (bank : c.Bank) (ins : c.model.Inspecting c.ChartSource k b i j s)
    (kh : k < b) (hh : b ≤ 2*k+1) (hi : i < (c.model (F := Bit)).width)
    (hj : j < (c.model (F := Bit)).width)
    (high : c.model.vl s b i = some x) (low : c.model.vl s (2*k+1-b) j = some y)
    (edge : c.model.edge s x y = true) (sep : c.model.separate s x y = true)
    (same : c.model.sameRoot s x y = true) {l : ℕ}
    (post : c.model.vl (c.merge s k x y) r l = some z) (fresh : c.model.vl s r l ≠ some z) :
    Config.Pending s z ∧ r + c.height s (s.parent z) = 2*k+1 ∧
      (b < r ∨ b = r ∧ i < l) := by
  have core := bank.beforeChart.core _ ins.good
  have space := bank.beforeChart.space _ ins.good
  have shape := bank.beforeChart.shape ins kh hh hi hj high low edge sep same
  obtain ⟨w,f,m⟩ := shape.raised core space high low edge
  have slots := (m.arms.append m.read).slots m.read.old m.read.unseen m.read.apart
  have new : Config.arrivals s f z := by
    by_contra hz
    exact fresh (slots.kept r l z post hz)
  have suf := m.arms.suffix m.read hh high low edge
  have sum := suf.sum r l z post new
  refine ⟨⟨(suf.ancestor _ new).1,new.2⟩,sum,?_⟩
  have bound := slots.late core.ord suf new
  rcases (show b ≤ r by omega).eq_or_lt with rfl|lt
  · exact .inr ⟨rfl,suf.append _ _ _ _ _ high post new⟩
  exact .inl lt

theorem merge_safe (u : Chart c M s p) (bank : c.Bank) (scan : c.MergeScan s k x y) :
    NoPast c M k s (c.merge s k x y) (mergeCode c s M p x y) := by
  intro r i z post fresh a j v slot past
  have core := bank.beforeChart.core _ scan.step.ready.good
  rw [(merge_advance bank scan u).fixed _ (core.ord.slots _ _ _ slot).1]
  have check := fun pending => merge_earlier u bank scan (z := z) pending slot
  obtain ⟨_,_,_,ins,kh,hh,hi,hj,high,low,edge,sep,same⟩ := scan
  obtain ⟨pending,sum,_⟩ := release bank ins kh hh hi hj high low edge sep same post fresh
  exact check pending (by omega)

end GMP.Search.Physical

