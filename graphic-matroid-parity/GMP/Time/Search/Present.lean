import GMP.Time.Search.Headings

/-!
# The known and listed flags

The seed remains the single unlabeled entrance. Only this cell and
the cells on the new roll need a write. Sources can therefore be
recognized by a label with the known flag still unset.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}

theorem Action.known (a : Action A s t k x y w d xs live)
    (ok : valid A s t) (l : Lump t w d xs b) :
    t.labeled b = false ∧
      ∀ z, w.known z = true ↔ t.known z = true ∨ z = b ∨ z ∈ xs := by
  have e := l.target
  have names := ok.2.2.1.tracked.names
  clear l
  cases a with
  | discover h both =>
    cases both
    · have eq := Names.injective (e.symm.trans (map_ordinary h names).target)
      subst b
      refine ⟨(h.line.fresh _ (.inl rfl)).2,?_⟩
      intro z
      simp [Config.discover,Config.lower,Config.prepare,Config.pair,Roll.Lower.labels]
    have eq := Names.injective (e.symm.trans (map_instant h names).target)
    subst b
    refine ⟨h.space.spare _,?_⟩
    intro z
    simp only [Config.discover,Config.instant,Config.lower,Config.prepare,Config.pair,
      State.join,State.pivot,Roll.Lower.labels,ite_true,Bool.or_eq_true,beq_iff_eq,
      List.mem_cons,List.not_mem_nil,or_false]
    tauto
  | @reuse f scan found diff =>
    have eq := Names.injective (e.symm.trans (map_reuse scan found diff).target)
    subst b
    have track := ok.2.2.1.tracked
    obtain ⟨name,pend⟩ := names.two _ _ (track.exits.last found) (track.exits.right found)
      diff (t.fork_spec found).1
    refine ⟨name.symm ▸ pend.2,?_⟩
    intro z
    change t.known z = true ↔ _
    refine ⟨fun hz => .inl hz,?_⟩
    rintro (old|eq|mem)
    · exact old
    · rw [eq,name]; exact pend.1
    exact (scan.found (bank A s) found).1.known _ (f.contains _ (mem_batch.mp mem).1)
  | @insert f g scan found arm =>
    have eq := Names.injective (e.symm.trans (map_arm scan found arm).target)
    subst b
    refine ⟨((bank A s).beforeChart.space _ (ready ok)).spare _,?_⟩
    intro z
    simp only [Config.insertArm,State.join,State.install,State.pivot,Bool.or_eq_true,beq_iff_eq,
      List.mem_append,List.mem_singleton]
    have before : z ∈ batch (config A s) t f → t.known z = true :=
      fun hz => (scan.found (bank A s) found).1.known _ (f.contains _ (mem_batch.mp hz).1)
    tauto

theorem Action.pending (a : Action A s t k x y w d xs live)
    (ok : valid A s t) (l : Lump t w d xs b) : Config.Pending w b := by
  obtain ⟨off,known⟩ := a.known ok l
  refine ⟨(known b).mpr (.inr (.inl rfl)),?_⟩
  exact Bool.eq_false_iff.mpr (fun on => l.extra (((a.roster ok).exactNew _).mpr ⟨on,off⟩))

theorem listed_label (ok : valid A s t) (h : t.Listed z) : t.labeled z = true := by
  obtain ⟨i,mem⟩ := h
  exact (ok.1.1.places.slots _ _ mem).1

theorem Action.listed (a : Action A s t k x y w d xs live)
    (ok : valid A s t) : w.Listed z ↔ t.Listed z ∨ z ∈ xs ∧ live z = true := by
  unfold State.Listed
  rw [(a.roster ok).positions]
  simp [VL.push,List.mem_filter]
  constructor
  · rintro ⟨p,h|⟨hz,_,e⟩⟩
    · exact .inl ⟨p,h⟩
    exact .inr ⟨hz,e⟩
  rintro (⟨p,h⟩|⟨hz,e⟩)
  · exact ⟨p,.inl h⟩
  exact ⟨_,.inr ⟨hz,rfl,e⟩⟩

theorem Action.outside (a : Action A s t k x y w d xs live)
    (ok : valid A s t) (l : Lump t w d xs b) (hz : z ≠ b) (no : z ∉ xs) :
    w.known z = t.known z ∧ w.labeled z = t.labeled z ∧
      (w.Listed z ↔ t.Listed z) := by
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,?_⟩
  · simp [(a.known ok l).2,hz,no]
  · refine ⟨fun h => Bool.eq_true_of_not_eq_false (fun nil =>
      no (((a.roster ok).exactNew z).mpr ⟨h,nil⟩)),(a.diagram ok).mono z⟩
  simp [a.listed ok,no]

end GMP.Search.Change
