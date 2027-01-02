import NR15.Tier.SrWhile

/-! A displayed movement acts on the whole current matrix, as well as
all later probes. Its mathematical basis is exactly the one carried by
the old uncut proof, including every simultaneous stack release. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}

structure Seen (s : Bundle F) (z : Cabinet F) (k : ℕ)
    (K G : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (probe : ℕ → Fin n → F) : Prop where
  thin_eq : s.1.1 = thin z
  bound : Bounded z
  count : s.2.1 = k
  panel : Depicts (rows z) (transport G K) (G *ᵥ x) s.1.2
  bank : ∀ i < k, Copied (s.2.2 i) (G *ᵥ probe i)

theorem Seen.next (v : Seen s z k K G x probe)
    (w : Look R z P) (q : Uncut A root (piles n z) (Wedge.home R) D.B (transport G K) M)
    (y : D.c = G *ᵥ x) :
    Seen (update s) (hopBack z) k K (TickMatrix w * G) x probe := by
  obtain ⟨⟨b,f⟩,l,g⟩ := s
  obtain ⟨e,a,j,t,p⟩ := v
  change b = thin z at e
  change l = k at j
  subst b l
  have r : Depicts (rows z) (transport G K) D.c f := y.symm ▸ t
  obtain ⟨h,u,c⟩ := step w q r a
  refine ⟨u,bounded_hop _,rfl,?_,?_⟩
  · have e : w.peel.family.c = (TickMatrix w * G) *ᵥ x := by
      rw [← Matrix.mulVec_mulVec,← y,TickMatrix,← Matrix.mulVec_mulVec,slide_vector,unfold_ray]
      rfl
    rw [jump_transport,transport_comp,e] at c
    exact c
  intro i d
  change Copied (sample (thin z) (read (thin z,f)) k g i) _
  rw [h,← Matrix.mulVec_mulVec]
  exact sample_ok w _ d (p i d)

theorem Seen.left (v : Seen s z k K G x probe) : left s = leftTime z := by
  rw [Screen.left,v.thin_eq]
  rfl

theorem walk (j : Walk R z P y)
    (r : Repair.Frame delay price α K x R z t G)
    (h : Separated delay price K) (m : Timed delay price α x)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B (transport G K) M)
    (u : Pulls G M W) (v : Preserves G color (shade n z))
    (b : Seen s z k K G x probe) :
    ∃ G' N s' l, Passage delay price α K x (t+leftTime z) (evalAt n y.1.1.1.2) G' ∧
      Above (evalAt n y.1.1.1.2) (G' *ᵥ x) (α+(t+leftTime z)) ∧
      Pulls G' N W ∧ Preserves G' color (shade n y) ∧
      Reached A root y (transport G' K) (G' *ᵥ x) N ∧
      Seen s' y k K G' x probe ∧ Trace s s' l := by
  induction j generalizing t G M s with
  | stop a e =>
    rw [e,Nat.cast_zero,add_zero]
    exact ⟨G,M,s,0,r.route,r.above a,u,v,⟨_,_,inferInstance,inferInstance,_,_,_,a,r.source,q⟩,
      b,.stop s (b.left.trans e)⟩
  | @step U H _ D R z y P w _ ih =>
    obtain ⟨L,q',u'⟩ := event w q
    rw [transport_comp] at q'
    have e : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    have p := b.next w q r.source
    have a : left (update s) < left s := by
      rw [p.left,b.left,Look.spent]
      have := w.le
      have := w.pos
      omega
    obtain ⟨G',N,s',l,z₁,z₂,z₃,z₄,z₅,z₆,z₇⟩ :=
      ih (r.step h m w) q' (u'.comp u) (tick_side w v) p
    rw [← e]
    exact ⟨G',N,s',l+1,z₁,z₂,z₃,z₄,z₅,z₆,.go _ _ _ a z₇⟩

end NR15.Small.Screen
