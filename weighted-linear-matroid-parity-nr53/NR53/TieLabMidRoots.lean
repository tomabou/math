import NR53.TieLabMidSegment

/-! Restoring the old signs exactly cancels the temporary price offset. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}

section
variable {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
namespace Fits
variable {r : Layer F n} {e : Segment} (h : Fits r e z)

include h

theorem across (l : (Repair.printed z').1 = (Repair.printed z).1) : Fits r e z' :=
  ⟨by rw [l,h.width],by rw [l];exact h.bound,
    by rw [shade,l];exact h.side,h.top,h.old⟩

theorem value (T : ℕ) (i : Fin n) :
    net (Repair.printed z).1.2 T e i.val = r.sign i * r.delta T i := by
  have g (i : Fin n) : decide (i.val < (Repair.printed z).1.2) = r.side i := by
    rw [← h.side]; simp [shade,Hubs.side]
  have f (i : Fin n) : e.2 i.val = r.old i := congrFun h.old i
  simp only [net,h.top,g,f,Layer.sign,Layer.delta,Branched.signs]
  cases a : r.side i <;> cases b : r.side (r.top i) <;> simp

theorem forward (R T : ℕ) (v : Grid F) :
    evalAt n (turn z v R T e).1.1.1.2 =
    gauge r.sign (r.delta T) (evalAt n z.1.1.1.2) := by
  funext i
  change prices z T e true i.val = _
  simp only [prices,h.width,tab_in _ _ i.isLt,ite_true,h.value,gauge,evalAt]

theorem back (T : ℕ) :
    evalAt n z.1.1.1.2 = gauge r.sign (r.delta T) (evalAt n (unturn z T e).1.1.1.2) := by
  funext i
  change z.1.1.1.2 i.val = prices z T e false i.val + _
  simp [prices,h.width,h.value]

end Fits
end

/-! The rectangular scan is the alternating restriction read on the present axis set. -/
section
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

section
variable {r : Layer F n} {e : Segment}

theorem front_color (b : Rect z v K) (q : Fin n → Y) (A : Hubs B H) :
    Graded (Repair.mask A (onChildren q K)) (shade n z) Bool.not := by
  intro i j t
  have y := (mask_support t).2
  rw [onChildren_same (onChildren_local _ _ _ _ y)] at y
  exact b.2.1 i j y

theorem focus_rect (m : Fits r e z) (y : Proper n z) (a : currentPin n z = Wedge.home A)
    (b : Rect z v K) :
    Rect z (focus z v e) (Repair.mask A (onChildren r.top K)) := by
  refine ⟨mask_alt A (onChildren_alt _ b.1),front_color b _ A,?_⟩
  intro i j g
  rw [focus,m.width,rectangle_in _ g j.isLt]
  simp only [y i,y j,a,pin_eq,m.top,Repair.mask,Matrix.of_apply]
  by_cases d : r.top i = r.top j
  · rw [ite_eq_left (congrArg Fin.val d),onChildren_same d,b.2.2 i j g]
  rw [ite_eq_right (show (r.top i).val ≠ (r.top j).val from fun f => d (Fin.ext f)),
    onChildren_diff d]

/-! The stored source and restricted table satisfy the literal front input relation. -/
set_option maxHeartbeats 720000 in
theorem launch (m : Fits r e z) (y : Proper n z) (a : currentPin n z = Wedge.home A)
    (b : Rect z v K) (g : trialRow n z.1 R = x) (h₀ : MonoRow r.side r.phase x)
    (T : ℕ) :
    InputOK (maskedHubs A (onChildren_alt r.top b.1) x) (Repair.printed (turn z v R T e)) := by
  refine ⟨m.width,m.bound,?_,?_,?_,front_color b _ A,⟨r.phase,?_⟩⟩
  · intro i
    exact (y i).trans (congrArg Fin.val (congrFun a i))
  · intro i j
    exact (focus_rect m y a b).edge i j
  · intro i
    exact congrFun g i
  change MonoRow (shade n z) r.phase x
  rw [m.side]
  exact h₀

end

/-! The full matrix and stack certificates at one height and the exact preconditions for a simultaneous ascent. -/
section

structure Levelled (τ : Reprice.Task X n) (q : Fin n → Fin n)
    (z : Cabinet F) (v : Grid F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  matrix : Rect z v K
  typed : Proper n z
  listed : Listed q (Recording.label τ) z K M
  safe : SoundAt q (evalAt n z.1.1.1.2) (currentPin n z) K
  tolls : Tolls τ (leafPrice n z)

structure Eligible (r : Layer F n) (τ : Reprice.Task X n) (e : Segment)
    (z : Cabinet F) (v : Grid F) (R T : ℕ) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (x : Fin n → F) : Prop where
  fit : Fits r e z
  matrix : Rect z v K
  typed : Proper n z
  listed : Listed r.top (Recording.label τ) z K M
  safe : SoundAt r.top (evalAt n z.1.1.1.2) (currentPin n z) K
  tolls : Tolls τ (leafPrice n z)
  early : ∀ i, r.hours i ≤ T
  take : trialRow n z.1 R = x
  mono : MonoRow r.side r.phase x
  timed : Timed (r.delay T) (gauge r.sign (r.delta T) (evalAt n z.1.1.1.2)) 0 x

variable {r : Layer F n} {e : Segment}

theorem paint_eq (m : Fits r e z) : Front.paint n z.1.1 = r.sign := by
  change Branched.signs (shade n z) = _
  rw [m.side];rfl

end

/-! The corrected children provide all contacts and the materialized trial source of the parent pass. -/
section
variable {r : Layer F n} {e : Segment}

set_option maxHeartbeats 720000 in
theorem Levelled.promote (l : Levelled τ r.child z v (transport D K) M)
    (m : Fits r e z) (b : ∀ i, r.hours i ≤ T)
    (a : SoundAt r.top r.price r.child K)
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side) (t : trialRow n z.1 R = D *ᵥ r.source) :
    Eligible r τ e z v R T (transport D K) M (D *ᵥ r.source) := by
  refine ⟨m,l.matrix,l.typed,?_,Layer.recombine a d₀ c l.safe,l.tolls,b,t,
    u.mono r.impulse,Layer.timed T (Layer.lift d₀) u c⟩
  obtain ⟨_,_,_,_,_,A,h₁,h₂,h₃⟩ := l.listed
  exact ⟨_,_,inferInstance,inferInstance,_,A,h₁,h₂,fun i j y => r.sub _ _ (h₃ i j y)⟩

theorem delta_groups (t : Groups r.top A) (T : ℕ) : Groups (r.delta T) A :=
  fun i j e => (r.constant T (t i j e)).2

theorem fit_panel (m : Fits r e z) (t : Groups r.top A) (v : Grid F) (R T : ℕ)
    (b : Panel A root (Front.paint n z.1.1) (evalAt n z.1.1.1.2) (piles n z) K M) :
    Panel A root (Front.paint n (turn z v R T e).1.1)
      (evalAt n (turn z v R T e).1.1.1.2) (piles n (turn z v R T e)) (onChildren r.top K) M := by
  rw [paint_eq m] at b
  rw [m.forward]
  have p := (b.restrict t).shift r.odd (delta_groups t T)
  rw [show Front.paint n (turn z v R T e).1.1 = r.sign from paint_eq (z:=z) m]
  exact p

end

/-! Release and sibling constraints supply the price checks for the initial scan. -/
section
variable {r : Layer F n} {e : Segment} (w : Eligible r τ e z v R T K M x)

include w

theorem Eligible.positive (i : Fin n) : 0 ≤ r.delay T i :=
  sub_nonneg.mpr (by exact_mod_cast w.early i)

theorem Eligible.base (i : Fin n) (b : x i ≠ 0) :
    0 ≤ (turn z v R T e).1.1.2.1 + (turn z v R T e).1.1.1.2 i.val := by
  change 0 ≤ 0 + evalAt n (turn z v R T e).1.1.1.2 i
  rw [zero_add,w.fit.forward]
  exact le_trans (by simpa using w.positive i) (w.timed i b)

theorem Eligible.cover (a : currentPin n z = Wedge.home A) (i j : Fin n)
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
theorem Eligible.primed (w : Eligible r τ e z v R T K M x) :
    ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H) (B : Family F (Fin n) U)
      (A : Hubs B H) (P₀ : H → FamilyOut F (Fin n)),
      B.c = x ∧ Prepared r.top (r.delay T) (turn z v R T e) v A P₀ K M (Recording.label τ) := by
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
theorem Eligible.returned (w : Eligible r τ e z v R T K M x) :
    let y := sweep (turn z v R T e,v)
    ∃ G N, Returned τ r.top (r.delay T) (turn z v R T e) y.1 y.2 x K G M N ∧ Proper n y.1 ∧
      SoundAt r.top (evalAt n y.1.1.1.1.2) (currentPin n y.1) (transport G K) := by
  obtain ⟨_,_,_,_,_,_,_,rfl,h₀⟩ := w.primed
  exact h₀.finish

/-! Undoing the temporary shift recovers the same physical matrix, pins and prices of hidden children. -/
theorem Fits.enter (w : Fits r e z) (R T : ℕ) (v : Grid F) :
    leafPrice n (turn z v R T e) = gauge r.sign (r.delta T) (leafPrice n z) :=
  fee_gauge (w.forward R T v) rfl

theorem Fits.leave (w : Fits r e z) (T : ℕ) :
    leafPrice n z = gauge r.sign (r.delta T) (leafPrice n (unturn z T e)) :=
  fee_gauge (w.back T) rfl

theorem Fits.unload (w : Fits r e z) (T : ℕ) (l : Listed r.top root z K M) :
    Listed r.top root (unturn z T e) K M := by
  obtain ⟨_,_,_,_,_,A,t,b,c⟩ := l
  rw [paint_eq w,w.back T] at t
  have p := t.unshift r.odd (delta_groups c T)
  rw [← paint_eq w] at p
  exact ⟨_,_,inferInstance,inferInstance,_,A,p,b,c⟩

theorem Fits.unload_safe (w : Fits r e z) (T : ℕ) (k : Rect z v K)
    (t : SoundAt r.top (evalAt n z.1.1.1.2) (currentPin n z) K) :
    SoundAt r.top (evalAt n (unturn z T e).1.1.1.2) (currentPin n (unturn z T e)) K := by
  rw [w.back T] at t
  have j : Graded K r.side Bool.not := by rw [← w.side];exact k.2.1
  exact Layer.unshift_sound j t

end

/-! The paid duration of each axis is exactly its old edge length, including zero for idle branches. -/
section

structure Settled (r : Layer F n) (τ : Reprice.Task X n)
    (z z' : Cabinet F) (v' : Grid F) (K G : Matrix (Fin n) (Fin n) F)
    (M N : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  tape : (Repair.printed z').1 = (Repair.printed z).1
  trials : z'.1.2.1 = z.1.2.1
  unit : IsUnit G
  localG : Internal r.top G
  sides : Preserves G r.side r.side
  link : Pulls G N M
  tracks : Tracks z z' 1 G
  level : Levelled τ r.top z' v' (transport G K) N
  spent : ∀ i : Fin n, Spent i z z' (r.hours i)

variable {r : Layer F n} {e : Segment}

set_option maxHeartbeats 800000 in
theorem settle (w : Eligible r τ e z v R T K M x)
    (y : Returned τ r.top (r.delay T) (turn z v R T e) z' v' x K G M N)
    (a : Proper n z')
    (g : SoundAt r.top (evalAt n z'.1.1.1.2) (currentPin n z') (transport G K)) :
    Settled r τ z (unturn z' T e) v' K G M N := by
  have m := w.fit.across (z':=z') y.tape
  have q := w.fit.enter R T v
  have f := m.leave T
  refine ⟨y.tape,y.trials,y.unit,y.localG,?_,y.link,y.tracks,
    ⟨y.result,a,m.unload T y.archive,m.unload_safe T y.result g,
      toll_gauge q f w.tolls y.same⟩,?_⟩
  · have l : Preserves G (shade n z) (shade n z') := y.sides
    rwa [w.fit.side,m.side] at l
  intro i
  have u := spent_gauge q f (y.time i)
  rw [show ((leftTime (turn z v R T e)):ℤ)-r.delay T i = r.hours i from
    sub_sub_cancel (T:ℤ) _] at u
  exact u

end

/-! After removing the shift the old price lower bound holds for all axes, including all released pivots. -/
section
variable {r : Layer F n} {e : Segment}

theorem preserves_mul (a : Preserves D color color) (b : Preserves G color color) :
    Preserves (G*D) color color := by
  intro i j h
  obtain ⟨k,f,y⟩ := mul_trace h
  exact (b i k f).trans (a k j y)

theorem Settled.parent (b : Settled r τ z z' v' (transport D (transport r.change K)) G M N) :
    Levelled τ r.top z' v' (transport (G*D*r.change) K) N := by
  rw [← transport_comp,← transport_comp]
  exact b.level

theorem reassemble (m : Fits r e z)
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side)
    (y : Returned τ r.top (r.delay T) (turn z v R T e) z' v' (D *ᵥ r.source) K G M N)
    (b : Preserves G r.side r.side) :
    Carries r.old (evalAt n (unturn z' T e).1.1.1.2) (G*D*r.change) := by
  have m' := m.across (z':=z') y.tape
  apply Layer.cost (Layer.lift d₀) y.localG c u b
  · rw [← m.forward R T v,← m'.back T];exact y.active
  rw [← m'.back T]
  exact y.source

/-! Simultaneous ascent of one color and one old level of the upper forest. -/
set_option maxHeartbeats 960000 in
theorem Levelled.ascend (l : Levelled τ r.child z v (transport D (transport r.change K)) M)
    (m : Fits r e z) (b : ∀ i, r.hours i ≤ T)
    (a : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side) (t : trialRow n z.1 R = D *ᵥ r.source) :
    let y := climbUp (z,v) R T e
    ∃ G N, Settled r τ z y.1 y.2 (transport D (transport r.change K)) G M N ∧
      Carries r.old (evalAt n y.1.1.1.1.2) (G*D*r.change) := by
  have w := l.promote m b a d₀ c u t
  obtain ⟨G,N,y,k,j⟩ := w.returned
  have z₀ := settle w y k j
  exact ⟨G,N,z₀,reassemble m d₀ c u y z₀.sides⟩

end

/-! Physical roots retain the full alternating form when the currently exposed contacts are not yet all admissible. -/
section
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}

structure Roots (root g : Fin n → Fin n) (color : Fin n → Bool) (p : Fin n → ℤ)
    (h : Fin n → Pile F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  fixed : ∀ i, g (g i) = g i
  alt : Alt K
  graded : Graded K color Bool.not
  inject : Function.Injective M
  trees : ∀ i, g i = i →
    Phys.Tree (Uncut.change K M) root h i {j | g j = i} (fun x => M (axis F x))
  shelves : ∀ i, g i = i → ∃ P, Shelf (Branched.signs color) p h i {j | g j = i} P
  valid : ∀ i, TrueDepth (h i)
  parity : ∀ i, tint (p (g i)) = tint (p i)

theorem Roots.top_size (v : Roots root g color p h K M) (i : Fin n) :
    (h i).1 = (h (g i)).1 := by
  obtain ⟨_,t⟩ := v.shelves _ (v.fixed i)
  exact t.size _ rfl

theorem Roots.branch (v : Roots root g color p h K M) (e : g i = i) (y : 0 < (h i).1) :
    ∃ D P t, Phys.Branch (Branched.signs color) p h g i D P t := by
  obtain ⟨_,u⟩ := v.shelves i e
  cases u with
  | flat _ _ a _ => exact (y.ne' (a i e)).elim
  | @high _ _ _ _ _ d t g _ b c e y m l _ _ =>
    exact ⟨d,_,t,⟨g,b,c,e,m,y,l⟩⟩

theorem Roots.localMap (v : Roots root g color p h K M) : LocalMap g M :=
  fun i => (v.trees _ (v.fixed i)).local_row i rfl

end

end

end NR53.Repair.Actual.Middle
