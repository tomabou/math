import NR15.Domino.Lines

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact


open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}


set_option maxHeartbeats 1700000 in
theorem fit_all {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}
    (h : Filed τ C q z) (m : InSync (layout τ) C q x)
    (g : Holds A w L J S (layout τ) d v l x)
    (b : Holds A w L J S (layout τ) d v l (Restart.normalized z x).1)
    (a : Still z x) (k : Masks u K T) (t : Tight A w L J S K T) :
    ∃ B e, Port (sheet r p z v l u x) (layout τ) J K T B e ∧
      Lines (sent (sheet r p z v l u x)) ((layout τ).restrict t.sub) e := by
  unfold Still at a
  rw [h.length] at a
  obtain ⟨o,y⟩ := holds g
  obtain ⟨B,p₀,j,_⟩ := o.pivot g.cost t
  have run := g.names.valid g.mask k o y t
  have z₁ : Flip.Encodes (Restart.normalized z x).1.1 (readable n x) (leafBits n x) := by
    rw [← a]
    exact (holds b).2
  have r₀ := b.names.valid b.mask k o z₁ t
  have e₀ : Flip.Encodes (sent (sheet r p z v l u x)).2.1.1 B
      (switched (leafBits n x) ((layout τ).used (J ∆ K) T).reverse) := by
    rw [sent_eq,h.length]
    exact Flip.correct r₀ p₀ j.alt
  have c₀ : Locates (sent (sheet r p z v l u x)).1 ((layout τ).restrict t.sub)
      (injectName τ t.sub) := by
    rw [sent_eq]
    exact locates h b.names k t.sub
  obtain ⟨e,g₀,u₀⟩ := locate_all w K e₀ c₀
  refine ⟨B,e,⟨?_,p₀,j.alt,parity h m,relabel g₀ _ rfl⟩,u₀⟩
  change Flip.Correct (instruction (revision z.1.1.1.1.1 r p v l u x)) (readable n x)
    (leafBits n x) _
  rw [h.length]
  exact run


set_option maxHeartbeats 2000000 in
theorem ports_all (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (a : Still z x) (c : Masks u K T) (e : Tight A w L J S K T) :
    ∃ (a : Layout p S z.1.1.1.1.1), ∃ B e₀, Names a v ∧
      Port (sheet r p z v l u x) a J K T B e₀ ∧
      Lines (sent (sheet r p z v l u x)) (a.restrict e.sub) e₀ := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  rw [h.filed.length] at t ⊢
  obtain ⟨α,a₁,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (Restart.normalized z x) := by
    rw [Restart.normalized,h.filed.length]
    exact a₁.peeled g tw
  obtain ⟨B,e',t'⟩ := fit_all h.filed m g b.1 a c e
  exact ⟨_,B,e',g.names,t'⟩



end NR15.Contact
