import GMP.Time.Search.Redirect

/-!
# Incoming names represent all contracted blocks

Each nonempty strict arm starts with an unlabeled entrance. Every
vertex along that arm belongs to one of the blocks named on its
trimmed stack. The high and low heads are accessible as the final
entries of these stacks, independently of any overshoot.
-/

namespace GMP.Search.Climb

open UMP.HI GMP.Graphic

variable {V F : Type} {s : State V F} {x y g z u v : V} {p : List V}
  {f : Fork V} {c : Config V} {k : ℕ}

theorem head_last (orig : Config.Origins s) (chain : (u :: p).IsChain (Config.Link s))
    (known : ∀ z ∈ p, s.known z = true) (out : ∀ z ∈ p, s.block u ≠ s.block z) :
    (pending s p).getLast? = p.head? := by
  cases p with
  | nil => rfl
  | cons z p =>
    have name := ((List.isChain_cons_cons.mp chain).1.resolve_left (out z List.mem_cons_self)).1
    have off := orig.name z (known z List.mem_cons_self) name
    simp [pending,off]

theorem spans (orig : Config.Origins s) (chain : (u :: p).IsChain (Config.Link s))
    (known : ∀ z ∈ p, s.known z = true) (hz : z ∈ p) :
    s.block z = s.block u ∨ s.block z ∈ pending s p := by
  induction p generalizing u with
  | nil => contradiction
  | cons v p ih =>
    obtain ⟨link,rest⟩ := List.isChain_cons_cons.mp chain
    have cur : s.block v = s.block u ∨ s.block v ∈ pending s (v :: p) := by
      rcases link with same|⟨name,_⟩
      · exact .inl same.symm
      · exact .inr (name.symm ▸ mem_pending.mpr
          ⟨List.mem_cons_self,orig.name _ (known _ List.mem_cons_self) name⟩)
    rcases List.mem_cons.mp hz with rfl|mem
    · exact cur
    rcases ih rest (fun w hw => known _ (List.mem_cons_of_mem _ hw)) mem with e|inside
    · rwa [e]
    exact .inr (mem_pending.mpr ⟨List.mem_cons_of_mem _ (mem_pending.mp inside).1,
      (mem_pending.mp inside).2⟩)

structure Entrances (s : State V F) (f : Fork V) : Prop where
  high : (pending s f.high).getLast? = f.high.head?
  low : (pending s f.low).getLast? = f.low.head?
  cover : ∀ z ∈ f.arms, Config.arrivals s f (s.block z)
  free : ∀ z, Config.arrivals s f z → s.block z = z

variable [DecidableEq V] [Fintype V]

theorem entrances {s : State V Bit} (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) : Entrances s f := by
  have r := (scan.found bank found).1
  have h := scan.step.ready.good
  have p := h.2.2.1
  have orig := h.2.2.2
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  obtain ⟨hi,lo⟩ := p.walks.arms p.simple lx ly found
  have joint := (s.fork_spec found).1
  have older (z : V) (hz : z ∈ f.arms) := r.known z (f.contains s hz)
  have oldh (z : V) (hz : z ∈ f.high) := older z (List.mem_append_left _ hz)
  have oldl (z : V) (hz : z ∈ f.low) := older z (List.mem_append_right _ hz)
  have sep (z : V) (hz : z ∈ f.arms) : s.block f.left ≠ s.block z :=
    fun e => Config.fork_misses found (p.simple _ lx) (p.simple _ ly) e.symm hz
  have sh (z : V) (hz : z ∈ f.high) := sep z (List.mem_append_left _ hz)
  have sl (z : V) (hz : z ∈ f.low) : s.block f.right ≠ s.block z := by
    rw [← joint]; exact sep z (List.mem_append_right _ hz)
  refine ⟨head_last orig hi oldh sh,head_last orig lo oldl sl,?_,
    fun z hz => p.tracked.names.waiting _ hz.2⟩
  intro z hz
  rcases List.mem_append.mp hz with high|low
  · exact high_arr ((spans orig hi oldh high).resolve_left (Ne.symm (sh z high)))
  · exact low_arr ((spans orig lo oldl low).resolve_left (Ne.symm (sl z low)))

omit [Fintype V] in
theorem Entrances.inside (e : Entrances s f) :
    f.inside s z = true ↔
      (f.left ≠ f.right ∧ s.block z = s.block f.left) ∨ Config.arrivals s f (s.block z) := by
  rw [Fork.inside,List.any_eq_true]
  constructor
  · rintro ⟨u,mem,eq⟩
    rw [beq_iff_eq.mp eq]
    rw [Fork.seeds] at mem
    split at mem
    · exact .inr (e.cover _ mem)
    · next ne =>
      rcases List.mem_cons.mp mem with rfl|a
      · exact .inl ⟨ne,rfl⟩
      exact .inr (e.cover _ a)
  · rintro (⟨ne,eq⟩|arr)
    · exact ⟨f.left,by simp [Fork.seeds,ne],beq_iff_eq.mpr eq⟩
    exact ⟨s.block z,by unfold Fork.seeds; split <;> simp [arr.1],
      beq_iff_eq.mpr (e.free _ arr).symm⟩

end GMP.Search.Climb
