import NR15.Tier.RnReserve

/-! Reassemble one protected layer while retaining all the leaf balances. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

structure Account (n : ℕ) where
  root : Fin n → Fin n
  fixed : ∀ i, root (root i) = root i
  base : Fin n → ℤ

def Receipt (τ : Account n) (z : Cabinet F) :=
  Anchored τ.root z ∧ Payments τ.root (leafPrice n z) τ.base

variable {τ : Account n}
structure Invoiced (τ : Account n) (q : Fin n → Y) (d : Fin n → ℤ)
    (z z' : Cabinet F) (v' : Grid F) (x : Fin n → F)
    (K G : Matrix (Fin n) (Fin n) F)
    (M N : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  tape : (Repair.printed z').1 = (Repair.printed z).1
  trials : z'.1.2.1 = z.1.2.1
  unit : IsUnit G
  localG : Internal q G
  sides : Preserves G (shade n z) (shade n z')
  link : Pulls G N M
  result : Rect z' v' (transport G K)
  tracks : Tracks z z' 1 G
  archive : Listed q τ.root z' (transport G K) N
  active : Delayed d (evalAt n z.1.1.1.2) (leftTime z) (evalAt n z'.1.1.1.2) G
  source : Above (evalAt n z'.1.1.1.2) (G *ᵥ x) (leftTime z)
  anchor : Anchored τ.root z'
  same : Payments τ.root (leafPrice n z') (leafPrice n z)
  offset : ∀ i : Fin n, Reserved i z z' ((leftTime z:ℤ)-d i)
  time : ∀ i : Fin n, Spent i z z' ((leftTime z:ℤ)-d i)
/-! A parallel sweep from one prepared board is sound for all disjoint groups and charges at most the released amount to each individual leaf. -/
set_option maxHeartbeats 1150000 in
theorem run [Fintype H] (w : Prepared q d z v A P₀ K M τ.root)
    (a : Anchored τ.root z) :
    ∃ G N, Invoiced τ q d z (sweep (z,v)).1 (sweep (z,v)).2 B.c K G M N := by
  have j := Front.walk w.ready
  have e : (sweep (z,v)).1 = conclude z := sweep_fst j le_rfl v
  rw [e]
  have k := w.uncut
  have l : transport (1 : Matrix (Fin n) (Fin n) F) (onChildren q K) = onChildren q K :=
    by simp [transport]
  have r : Rect z v (transport 1 K) := by simpa [transport] using w.matrix
  obtain ⟨G,N,c,y,g,m,u,o,b,t⟩ := journey j w.frame w.apart w.signal (by rw [l];exact k)
    (Pulls.ident M) (show Preserves (1 : Matrix (Fin n) (Fin n) F) (shade n z) (shade n z)
      from internal_id _) (internal_id q) w.partition r le_rfl
  rw [zero_add] at c y
  rw [zero_add] at y
  obtain ⟨lat,unit⟩ := c.control w.apart w.signal
  have f' (i) : Reserved i z (conclude z) ((leftTime z:ℤ) - d i) := by
    have h := walk_reserve j w.frame w.apart w.signal i w.valid
    have m := w.late i
    have f := w.early i
    exact Reserve.mono h (by omega)
  obtain ⟨a',b',_⟩ := walk_price j k w.valid a τ.fixed
  exact ⟨G,N,j.finished.2.2,j.finished.2.1,unit,u,m,g,b,t,
    list_full u w.matrix.1 (w.partition.after j) (walk_depth j w.valid) o,
    lat,y,a',b',f',w.spent j⟩

structure StageAt (τ : Account n) (q : Fin n → Fin n)
    (z : Cabinet F) (v : Grid F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  matrix : Rect z v K
  typed : Proper n z
  listed : Listed q τ.root z K M
  safe : SoundAt q (evalAt n z.1.1.1.2) (currentPin n z) K
  tolls : Receipt τ z

structure PrimedAt (r : Layer F n) (τ : Account n) (e : Segment)
    (z : Cabinet F) (v : Grid F) (R T : ℕ) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (x : Fin n → F) : Prop where
  fit : Fits r e z
  matrix : Rect z v K
  typed : Proper n z
  listed : Listed r.top τ.root z K M
  safe : SoundAt r.top (evalAt n z.1.1.1.2) (currentPin n z) K
  tolls : Receipt τ z
  early : ∀ i, r.hours i ≤ T
  take : trialRow n z.1 R = x
  mono : MonoRow r.side r.phase x
  timed : Timed (r.delay T) (gauge r.sign (r.delta T) (evalAt n z.1.1.1.2)) 0 x

variable {r : Layer F n} {e : Segment}
set_option maxHeartbeats 720000 in
theorem StageAt.promote (l : StageAt τ r.child z v (transport D K) M)
    (m : Fits r e z) (b : ∀ i, r.hours i ≤ T)
    (a : SoundAt r.top r.price r.child K)
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side) (t : trialRow n z.1 R = D *ᵥ r.source) :
    PrimedAt r τ e z v R T (transport D K) M (D *ᵥ r.source) := by
  refine ⟨m,l.matrix,l.typed,?_,Layer.recombine a d₀ c l.safe,l.tolls,b,t,
    u.mono r.impulse,Layer.timed T (Layer.lift d₀) u c⟩
  obtain ⟨_,_,_,_,_,A,h₁,h₂,h₃⟩ := l.listed
  exact ⟨_,_,inferInstance,inferInstance,_,A,h₁,h₂,fun i j y => r.sub _ _ (h₃ i j y)⟩

/-! Release and sibling constraints supply the price checks for the initial scan. -/
section
variable {r : Layer F n} {e : Segment} (w : PrimedAt r τ e z v R T K M x)

include w

theorem PrimedAt.positive (i : Fin n) : 0 ≤ r.delay T i :=
  sub_nonneg.mpr (by exact_mod_cast w.early i)

theorem PrimedAt.base (i : Fin n) (b : x i ≠ 0) :
    0 ≤ (turn z v R T e).1.1.2.1 + (turn z v R T e).1.1.1.2 i.val := by
  change 0 ≤ 0 + evalAt n (turn z v R T e).1.1.1.2 i
  rw [zero_add,w.fit.forward]
  exact le_trans (by simpa using w.positive i) (w.timed i b)

theorem PrimedAt.cover (a : currentPin n z = Wedge.home A) (i j : Fin n)
    (y : Repair.mask A (onChildren r.top K) i j ≠ 0) :
    0 ≤ (turn z v R T e).1.1.1.2 i.val + (turn z v R T e).1.1.1.2 j.val := by
  have g : Graded K r.side Bool.not := by rw [← w.fit.side];exact w.matrix.2.1
  obtain ⟨b,c⟩ := mask_support y
  have u := onChildren_local _ _ i j c
  have f : currentPin n z i ≠ currentPin n z j := by rw [a];exact mt (home_iff A ..).mp b
  rw [onChildren_same u] at c
  change 0 ≤ evalAt n (turn z v R T e).1.1.1.2 i + evalAt n (turn z v R T e).1.1.1.2 j
  rw [w.fit.forward]
  exact Layer.sound g T w.safe i j u f c

end

/-! One sweep starts directly from the current piles. Its full table and trials have one common linear transformation. -/
section
variable {r : Layer F n} {e : Segment}

set_option maxHeartbeats 1150000 in
theorem PrimedAt.primed (w : PrimedAt r τ e z v R T K M x) :
    ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H) (B : Family F (Fin n) U)
      (A : Hubs B H) (P₀ : H → FamilyOut F (Fin n)),
      B.c = x ∧ Prepared r.top (r.delay T) (turn z v R T e) v A P₀ K M τ.root := by
  obtain ⟨_,_,_,_,_,A,b,a,t⟩ := w.listed
  have p := fit_panel w.fit t v R T b
  obtain ⟨P₀,f⟩ := p.shelves
  have h₀ := launch w.fit w.typed a w.matrix w.take w.mono T
  refine ⟨_,_,inferInstance,inferInstance,_,maskedHubs A (onChildren_alt r.top w.matrix.1) x,
    P₀,rfl,w.matrix,⟨⟨h₀,w.cover a,w.base,p.parity⟩,mask_clean _ _ _,f⟩,
    t,fun i j e => (r.constant T e).1,rfl,w.positive,?_,?_,rfl,p.exterior,p.valid⟩
  · intro i
    exact sub_le_self (T:ℤ) (Nat.cast_nonneg _)
  rw [w.fit.forward]
  exact w.timed

set_option maxHeartbeats 720000 in
theorem PrimedAt.returned (w : PrimedAt r τ e z v R T K M x) :
    let y := sweep (turn z v R T e,v)
    ∃ G N, Invoiced τ r.top (r.delay T) (turn z v R T e) y.1 y.2 x K G M N ∧ Proper n y.1 ∧
      SoundAt r.top (evalAt n y.1.1.1.1.2) (currentPin n y.1) (transport G K) := by
  obtain ⟨_,_,_,_,_,_,_,rfl,h₀⟩ := w.primed
  obtain ⟨G,N,o⟩ := run h₀ w.tolls.1
  exact ⟨G,N,o,h₀.safe.1,h₀.safe.2 _ o.result⟩

end

/-! The paid duration of each axis is exactly its old edge length, including zero for idle branches. -/
section

structure ClosedAt (r : Layer F n) (τ : Account n)
    (z z' : Cabinet F) (v' : Grid F) (K G : Matrix (Fin n) (Fin n) F)
    (M N : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  tape : (Repair.printed z').1 = (Repair.printed z).1
  trials : z'.1.2.1 = z.1.2.1
  unit : IsUnit G
  localG : Internal r.top G
  sides : Preserves G r.side r.side
  link : Pulls G N M
  tracks : Tracks z z' 1 G
  level : StageAt τ r.top z' v' (transport G K) N
  offset : ∀ i : Fin n, Reserved i z z' (r.hours i)
  spent : ∀ i : Fin n, Spent i z z' (r.hours i)

variable {r : Layer F n} {e : Segment}

set_option maxHeartbeats 800000 in
theorem settle (w : PrimedAt r τ e z v R T K M x)
    (y : Invoiced τ r.top (r.delay T) (turn z v R T e) z' v' x K G M N)
    (a : Proper n z')
    (g : SoundAt r.top (evalAt n z'.1.1.1.2) (currentPin n z') (transport G K)) :
    ClosedAt r τ z (unturn z' T e) v' K G M N := by
  have m := w.fit.across (z':=z') y.tape
  have q := w.fit.enter R T v
  have f := m.leave T
  refine ⟨y.tape,y.trials,y.unit,y.localG,?_,y.link,y.tracks,
    ⟨y.result,a,m.unload T y.archive,m.unload_safe T y.result g,
      ⟨y.anchor,?_⟩⟩,?_,?_⟩
  · have l : Preserves G (shade n z) (shade n z') := y.sides
    rwa [w.fit.side,m.side] at l
  · intro i e
    have u := y.same i e
    rw [q,f] at u
    simp only [gauge] at u
    have k := w.tolls.2 i e
    omega
  · intro i
    have u := y.offset i
    rw [Reserved,Reserve,q,f] at u
    rw [show ((leftTime (turn z v R T e)):ℤ)-r.delay T i = r.hours i from
      sub_sub_cancel (T:ℤ) _] at u
    rw [show piles n (turn z v R T e) = piles n z from rfl,show piles n z' = piles n (unturn z' T e) from rfl] at u
    simpa only [Reserved,Reserve,gauge,add_sub_add_right_eq_sub] using u
  intro i
  have u := spent_gauge q f (y.time i)
  rw [show ((leftTime (turn z v R T e)):ℤ)-r.delay T i = r.hours i from
    sub_sub_cancel (T:ℤ) _] at u
  exact u

end

/-! After removing the shift the old price lower bound holds for all axes, including all released pivots. -/
section
variable {r : Layer F n} {e : Segment}

theorem ClosedAt.parent (b : ClosedAt r τ z z' v' (transport D (transport r.change K)) G M N) :
    StageAt τ r.top z' v' (transport (G*D*r.change) K) N := by
  rw [← transport_comp,← transport_comp]
  exact b.level

theorem reassemble (m : Fits r e z)
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side)
    (y : Invoiced τ r.top (r.delay T) (turn z v R T e) z' v' (D *ᵥ r.source) K G M N)
    (b : Preserves G r.side r.side) :
    Carries r.old (evalAt n (unturn z' T e).1.1.1.2) (G*D*r.change) := by
  have m' := m.across (z':=z') y.tape
  apply Layer.cost (Layer.lift d₀) y.localG c u b
  · rw [← m.forward R T v,← m'.back T];exact y.active
  rw [← m'.back T]
  exact y.source

/-! Simultaneous ascent of one color and one old level of the upper forest. -/
set_option maxHeartbeats 960000 in
theorem StageAt.ascend (l : StageAt τ r.child z v (transport D (transport r.change K)) M)
    (m : Fits r e z) (b : ∀ i, r.hours i ≤ T)
    (a : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side) (t : trialRow n z.1 R = D *ᵥ r.source) :
    let y := climbUp (z,v) R T e
    ∃ G N, ClosedAt r τ z y.1 y.2 (transport D (transport r.change K)) G M N ∧
      Carries r.old (evalAt n y.1.1.1.1.2) (G*D*r.change) := by
  have w := l.promote m b a d₀ c u t
  obtain ⟨G,N,y,k,j⟩ := w.returned
  have z₀ := settle w y k j
  exact ⟨G,N,z₀,reassemble m d₀ c u y z₀.sides⟩



end
end NR53.Repair.Actual.Middle.Veil


