import NR15.Root.Principal

/-! For an epoch, the live table and all future principal tests are
recoverable from the base and a block of width 2*(first uses + successes).
We count both first uses and repeated uses of the same star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Schur
open NR53 NR53.Skew NR53.Wedge Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B C : Matrix I I F} {P Q R S T : Finset I} {X : List I} {g w z b : ℕ}

inductive Epoch (A : Matrix I I F) :
    Matrix I I F → Finset I → Finset I → ℕ → ℕ → ℕ → ℕ → Prop where
  | begin (S : Finset I) : Epoch A A ∅ S 0 0 0 0
  | pivot {B C : Matrix I I F} {Q R S T : Finset I} {X : List I}
      {g z b w zj bj : ℕ} (prev : Epoch A B Q S g z b w)
      (use : Batch A Q X.toFinset R zj bj)
      (alt : Alt B) (reg : Regular (Spin.corner B X)) (op : Spin.Principal X B C)
      (inputs : X.toFinset ⊆ S) (live : T ⊆ S) (dis : Disjoint X.toFinset T) :
      Epoch A C R T (g+1) (z+zj) (b+bj) (w+X.toFinset.card)

theorem Epoch.invariant (a : Epoch A B Q S g z b w) :
    Eliminated A Q B S ∧ Q.card = 2*(b+g) ∧ w = 2*(z+g) ∧ b ≤ z := by
  induction a with
  | begin S => exact ⟨initial _ _,rfl,rfl,le_rfl⟩
  | pivot _ use alt reg op inputs live dis ih =>
    have := use.size
    exact ⟨use.spin ih.1 alt reg op inputs live dis,by omega,by omega,by omega⟩

theorem Epoch.test (a : Epoch A B Q S g z b w) (t : T ⊆ S) :
    Nonsingular B T ↔ Nonsingular A (Q ∪ T) :=
  (a.invariant.1.union_iff t).symm

theorem Epoch.we4 (a : Epoch A B Q S g z b w) :
    Regular (block A Q) ∧ Fintype.card ↥Q = 2*(b+g) ∧
      ∀ i ∈ S, ∀ j ∈ S,
        B i j = A i j - (cols A Q * (block A Q)⁻¹ * rows A Q) i j := by
  have h := a.invariant
  exact ⟨nonsingular_iff.mp h.1.regular,by rw [Fintype.card_coe,h.2.1],
    fun _ hi _ hj => h.1.factor hi hj⟩

theorem Epoch.aux (a : Epoch A B Q S g z b w) {d u : I}
    (socket : Socket A d u) (hd : d ∈ S) (hu : u ∈ Q) :
    (∀ i ∈ S, B i d = left A Q i ⟨u,hu⟩) ∧
      (∀ l v, Socket A l v → l ∈ S → ∀ hv : v ∈ Q,
        B d l = (block A Q)⁻¹ ⟨u,hu⟩ ⟨v,hv⟩) :=
  ⟨fun _ hi => socket.column a.invariant.1 hu hd hi,
    fun _ _ v hl hv => socket.both v a.invariant.1 hu hv hd hl⟩

theorem Epoch.next (a : Epoch A B Q S g z b w) {d u : I}
    (socket : Socket A d u) (hd : d ∈ S) (hu : u ∈ S) :
    ∀ i ∈ S, B d i = (if i = u then 1 else 0) ∧ B i d = (if i = u then -1 else 0) :=
  fun _ hi => socket.future a.invariant.1
    (fun q => disjoint_left.mp a.invariant.1.away q hu) hd hi

theorem Batch.stock (a : Batch A Q P R z b) :
    z ≤ b + (Q \ R).card := by
  induction a with
  | units => omega
  | @fresh P R z b h u prev h₀ u₀ ne ih =>
    have e : Q \ R ⊆ Q \ insert h (insert u R) := by
      intro i hi
      obtain ⟨q,s⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨q,fun m => by
        rcases mem_insert.mp m with rfl|m
        · exact h₀ (mem_union_left _ q)
        rcases mem_insert.mp m with rfl|m
        · exact u₀ (mem_union_left _ q)
        exact s m⟩
    have := card_le_card e
    omega
  | @replace P R z b d u v prev socket old kept d₀ v₀ ne ih =>
    have nv : v ∉ Q := fun h => v₀ (mem_union_left _ h)
    have e : insert u (Q \ R) ⊆ Q \ insert v (R.erase u) := by
      intro i hi
      rcases mem_insert.mp hi with rfl|t
      · have eq : i ≠ v := fun w => nv (w ▸ old)
        simp [eq,old]
      obtain ⟨q,s⟩ := mem_sdiff.mp t
      have eq : i ≠ v := fun w => nv (w ▸ q)
      simp [eq,q,s]
    have l := card_le_card e
    rw [card_insert_of_notMem (by simp [kept])] at l
    omega

theorem Epoch.load (a : Epoch A B Q S g z b w) :
    z ≤ g * (2*(b+g)) := by
  induction a with
  | begin => simp
  | @pivot B C Q R S T X g z b w zj bj prev use _ _ _ _ _ _ ih =>
    have p : zj ≤ bj + Q.card :=
      use.stock.trans (Nat.add_le_add_left (card_le_card sdiff_subset) _)
    have := prev.invariant.2.1
    have grow := Nat.mul_le_mul_left g (show 2*(b+g) ≤ 2*(b+bj+(g+1)) by omega)
    rw [Nat.succ_mul]
    omega

end NR15.Root.Schur
