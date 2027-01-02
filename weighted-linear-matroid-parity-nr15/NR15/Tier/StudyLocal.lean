import NR15.Tier.StudyInside

/-! The compressed field book realizes the whole local graph, not
just the collection of its regular supports. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front NR53.Wedge
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F]
variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {n : ℕ} {x : Cabinet F} {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {root : Fin n → Fin n} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {d : Fin (directory x).1 ≃ E} {A K B : Matrix (Fin n) (Fin n) F}
  {u W : Fin n → Fin n → F}

theorem white {i k : Fin n} (v : ∀ i j, B i j ≠ 0 → paint n x i + paint n x j = 0)
    (a : ¬i.val < count x) (b : ¬k.val < count x) : B i k = 0 := by
  by_contra t
  unfold Level.count at a b
  have h := v _ _ t
  simp [paint,Front.paint,Hubs.side,small,a,b] at h

theorem Computed.eq (m : Computed x root A u K W)
    (e : Alt B) (r : ∀ i j, B i j ≠ 0 → paint n x i + paint n x j = 0)
    (f : ∀ i j : Fin n, i.val < count x → (run x).2.2.2 i.val j.val = B i j) : K = B := by
  ext i j
  by_cases a : i.val < count x
  · exact (m.output i j a).symm.trans (f i j a)
  by_cases b : j.val < count x
  · rw [m.alt.entry i j,e.entry i j,← f j i b,m.output j i b]
  rw [white m.opposite a b,white r a b]

variable {p h : ℕ} {j : Fin n} {f : Fin p × Bool ↪ Fin n} {w : Fin h ↪ Option E}

theorem graph (c : Print.Effective x T D g root M) (m : Source x root A u)
    (l : Computed x root A u K W)
    (r : Sector.Owned T (currentPin n x) j f w) :
    let Y := Sector.localAtPrice x T f w
    NR15.Trace.PortGraph Y.names Y.mat (K.submatrix f f) := by
  obtain ⟨d,b⟩ := c.listed
  have a := printed c b
  have s : Wire.Simple (Print.book x T) :=
    simple c.valid m.model.alt (inset c.trace) (inner c.trace)
  have z := c.valid.colors m.legal m.tones
  have q := a.solution s
  let X := canon (Print.book x T) (Print.order d)
    (GridOp.solved (count x) ((directory x).1+1) n (prepare (Print.file x)).2)
  have y : K = kernel (Print.book x T) X := by
    apply l.eq (kernel_alt s.alt X) (fun _ _ => opposite s q z (Print.order d))
    intro i k v
    have e := a.output s i k v
    unfold GridOp.solved at e
    rw [boxed c b] at e
    unfold X GridOp.solved
    rw [boxed c b]
    exact e
  let U := T.finish (prices n x) 0
  have t : Wire.Simple U := simple c.valid Alt.zero (inset c.trace) (inner c.trace)
  have v : Solution U X := q.inside (inset c.trace)
  have e : K.submatrix f f = (kernel U X).submatrix f f := by
    rw [y]
    ext i k
    exact internal_value m.model.clean
      (T:=T) (p:=prices n x) (S:=X)
      (fun i k => owner c.valid (inset c.trace) s q (Print.order d))
      (((r.original _).mp (Set.mem_range_self i)).trans
        ((r.original _).mp (Set.mem_range_self k)).symm)
  rw [e]
  exact NR15.Trace.PortGraph.read ((r.isolated c.valid).graph
    (v.portGraph (Print.order d) t)) (Equiv.refl _) (Equiv.refl _)

end NR15.Tier.Wire.Reader
