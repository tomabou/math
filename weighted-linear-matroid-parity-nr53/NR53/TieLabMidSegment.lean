import NR53.TieLabMidAgreement

/-! The paired update preserves agreement, including on concealed entries, and gives feasible visible entries in the unmasked table. -/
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
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}

theorem secure (j : Walk A z P₀ z') (c : Partitioned q A)
    (k : Rect z v K) (l : leftTime z ≤ T) (m : AgreesOn q C K)
    (a : Uncut J root (piles n z) (Wedge.home A) B.B C M) :
    Proper n z' ∧ ∀ L₀, Rect z' (action^[T] (z,v)).2 L₀ →
      SoundAt q (evalAt n z'.1.1.1.2) (currentPin n z') L₀ := by
  induction j generalizing C K M T v with
  | stop y i =>
    rw [idle (_,v) i]
    refine ⟨Proper.known y.root.data,fun r h => ?_⟩
    rw [rect_unique h k];exact exposed y a m
  | @step U H _ B A z y P₀ w _ ih =>
    have t := w.le
    have p := w.pos
    cases T with
    | zero => omega
    | succ T =>
      obtain ⟨_,a',_⟩ := event w a
      rw [Function.iterate_succ_apply,one w]
      exact ih (c.step w) (step_rect w k) (by rw [Look.spent];omega)
        (m.transport (c.tick w)) a'

/-! Return the canonical heads and a feasibility certificate for the next level, alongside the pricing and table guarantees of the original sweep. -/
theorem Prepared.safe [Fintype H] (w : Prepared q d z v A P₀ K M root) :
    Proper n (sweep (z,v)).1 ∧ ∀ L₀, Rect (sweep (z,v)).1 (sweep (z,v)).2 L₀ →
      SoundAt q (evalAt n (sweep (z,v)).1.1.1.1.2) (currentPin n (sweep (z,v)).1) L₀ := by
  have j := Front.walk w.ready
  rw [show (sweep (z,v)).1 = conclude z from sweep_fst j le_rfl v]
  exact secure j w.partition w.matrix le_rfl (fun _ _ t => onChildren_same t) w.uncut

theorem Prepared.finish [Fintype H]
    (w : Prepared q d z v A P₀ K M (Recording.label τ)) :
    let y := sweep (z,v)
    ∃ G N, Returned τ q d z y.1 y.2 B.c K G M N ∧ Proper n y.1 ∧
      SoundAt q (evalAt n y.1.1.1.1.2) (currentPin n y.1) (transport G K) := by
  obtain ⟨G,N,t⟩ := w.run
  exact ⟨G,N,t,w.safe.1,w.safe.2 _ t.result⟩

/-! One parallel descent record. All selected positive parents have the same pivot side. Other parents have a zero-duration identity record. -/
section
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

section

/-- One saved descent pass. All parents released in this pass have a pivot of the same color. -/
structure Layer (F : Type) [Field F] (n : ℕ) where
  top : Fin n → Fin n
  child : Fin n → Fin n
  price : Fin n → ℤ
  old : Fin n → ℤ
  side : Fin n → Bool
  hours : Fin n → ℕ
  scalar : Fin n → F
  phase : Bool
  anchored : ∀ i, top (top i) = top i
  sub : ∀ i j, child i = child j → top i = top j
  equal : ∀ i j, top i = top j → hours i = hours j
  same : ∀ i, 0 < hours i → side (top i) = phase
  zero : ∀ i, scalar (top i) = 0
  allowed : ∀ i, scalar i ≠ 0 → side i = side (top i) ∧ price (top i) ≤ price i ∧ 0 < hours i
  root : ∀ i, old i = price i - Phys.adjust i.val (top i).val (hours i)

namespace Layer
variable (r : Layer F n)

def change : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => (axis F i + r.scalar i • axis F (r.top i)) j

def source (i : Fin n) := if 0 < r.hours i then r.change i (r.top i) else 0

def delay (T : ℕ) (i : Fin n) : ℤ := (T:ℤ) - r.hours i

def sign := Branched.signs r.side

def delta (T : ℕ) (i : Fin n) := r.sign (r.top i) * ((T:ℤ)-r.old (r.top i))

theorem old_price (i : Fin n) :
    r.old (r.top i) = r.price (r.top i) + r.hours i := by
  rw [r.root,r.anchored,r.equal (r.top i) i (r.anchored i)]
  simp [Phys.adjust]

end Layer

end

/-! The simultaneous undo of old exposed pivots is invertible, even when some entries vanish or the field has characteristic two. -/
namespace Layer

section
variable (r : Layer F n)

theorem apply (x : Fin n → F) (i : Fin n) :
    (r.change *ᵥ x) i = x i + r.scalar i * x (r.top i) := by
  change (axis F i + r.scalar i • axis F (r.top i)) ⬝ᵥ x = _
  rw [add_dotProduct,axis_dot,smul_dotProduct,axis_dot,smul_eq_mul]

theorem pin (i : Fin n) : r.change (r.top i) = axis F (r.top i) := by
  change axis F (r.top i) + r.scalar (r.top i) • axis F _ = _
  rw [r.zero,zero_smul,add_zero]

theorem unit : IsUnit r.change := by
  let C := Matrix.of fun i j => (axis F i - r.scalar i • axis F (r.top i)) j
  have e : C * r.change = 1 := by
    ext i j
    change (axis F i - r.scalar i • axis F (r.top i)) ⬝ᵥ (fun k => r.change k j) = _
    rw [sub_dotProduct,axis_dot,smul_dotProduct,axis_dot,r.pin]
    change (axis F i + r.scalar i • axis F (r.top i)) j - _ = _
    rw [Pi.add_apply,Pi.smul_apply,add_sub_cancel_right]
    by_cases f : i = j
    · subst j;simp [axis]
    simp [axis,f,Ne.symm f]
  have t : C.det * r.change.det = 1 := by rw [← Matrix.det_mul,e,Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul (by rw [t];exact one_ne_zero : C.det*r.change.det ≠ 0)))

theorem cases {r : Layer F n} (h : r.change i j ≠ 0) :
    i = j ∨ j = r.top i ∧ r.scalar i ≠ 0 := by
  by_cases q : i = j
  · exact .inl q
  have e : j = r.top i := by
    by_contra t
    exact h (by simp [Layer.change,axis,t,Ne.symm q])
  exact .inr ⟨e,fun t => h (by simp [Layer.change,axis,t,Ne.symm q])⟩

/-! The packed source respects group colors and price floors, and each horizontal group has a common release time. -/
theorem local_change : Internal r.top r.change := by
  intro i j h
  rcases Layer.cases h with rfl|⟨rfl,_⟩
  · rfl
  exact (r.anchored _).symm

theorem preserve : Preserves r.change r.side r.side := by
  intro i j h
  rcases Layer.cases h with rfl|⟨rfl,v⟩
  · rfl
  exact (r.allowed i v).1

theorem supports {r : Layer F n} (h : r.source i ≠ 0) :
    0 < r.hours i ∧ r.side i = r.phase ∧ r.price (r.top i) ≤ r.price i := by
  rw [source] at h
  split at h
  next m =>
    refine ⟨m,?_,?_⟩
    · exact (r.preserve i _ h).trans (r.same _ m)
    rcases Layer.cases h with t|⟨_,v⟩
    · rw [← t]
    exact (r.allowed i v).2.1
  exact (h rfl).elim

theorem impulse : MonoRow r.side r.phase r.source :=
  fun _ h => (Layer.supports h).2.1

theorem constant (T : ℕ) (h : r.top i = r.top j) :
    r.delay T i = r.delay T j ∧ r.delta T i = r.delta T j := by
  simp only [delay,delta,h,r.equal _ _ h,and_self]

/-! A single transformed source column multiplexes all old pivot columns. Other columns are read without a correction. -/
theorem zoom {r : Layer F n} (g : Internal r.top G) (b : 0 < r.hours i) :
    (G*r.change) i (r.top i) = (G *ᵥ r.source) i := by
  change (G i) ⬝ᵥ (fun j => r.change j (r.top i)) = G i ⬝ᵥ r.source
  apply sum_congr rfl
  intro j _
  by_cases e : G i j = 0
  · rw [e,zero_mul,zero_mul]
  have v := g i j e
  have u : 0 < r.hours j := b.trans_eq (r.equal _ _ v)
  rw [source,ite_eq_left u,v]

theorem ordinary {r : Layer F n} (g : Internal r.top G)
    (b : j ≠ r.top i ∨ r.hours i = 0) :
    (G*r.change) i j = G i j := by
  change (G i) ⬝ᵥ (fun k => r.change k j) = _
  rw [← dot_axis (G i) j]
  apply sum_congr rfl
  intro k _
  by_cases e : G i k = 0
  · rw [e,zero_mul,zero_mul]
  have v := g i k e
  have m : r.scalar k = 0 ∨ j ≠ r.top k := by
    by_cases u : r.scalar k = 0
    · exact .inl u
    have y : 0 < r.hours i := by rw [r.equal _ _ v];exact (r.allowed k u).2.2
    exact .inr (by rw [← v];exact b.resolve_right y.ne')
  have p : axis F k j = axis F j k := by
    by_cases t : j = k
    · subst k;rfl
    simp [axis,t,Ne.symm t]
  rcases m with a|a
  · simp [Layer.change,a,p]
  simp only [Layer.change,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,axis,
    Pi.single_eq_of_ne a,smul_zero,add_zero]
  exact congrArg (fun v => G i k * v) p

/-! The release threshold and opposite color cancellation are local to each old parent. -/
theorem odd (i : Fin n) : r.sign i % 2 = 1 := by
  simp [sign,Branched.signs]
  split <;> decide

theorem signed (T : ℕ) (a : r.side i = r.side (r.top i)) :
    r.sign i*r.delta T i = (T:ℤ)-r.old (r.top i) := by
  simp [delta,sign,Branched.signs,a]
  split <;> ring

theorem equal_sign (T : ℕ) (v : r.top i = r.top j) (a : r.side i = r.side j) :
    r.sign i*r.delta T i = r.sign j*r.delta T j := by
  rw [(r.constant T v).2]
  simp [sign,Branched.signs,a]

theorem opposite_sign (T : ℕ) (v : r.top i = r.top j) (a : r.side i ≠ r.side j) :
    r.sign i*r.delta T i = -(r.sign j*r.delta T j) := by
  rw [(r.constant T v).2]
  cases b : r.side i <;> cases e : r.side j <;>
    simp [sign,Branched.signs,b,e] at a ⊢

theorem signal (T : ℕ) : Timed (r.delay T) (gauge r.sign (r.delta T) r.price) 0 r.source := by
  intro i a
  obtain ⟨u,y,w⟩ := Layer.supports a
  rw [gauge,r.signed T (y.trans (r.same _ u).symm),r.old_price,delay]
  omega

end

/-! A lower correction preserves every release bound. A shift preserves every admissible contact. -/
section
variable {r : Layer F n}

theorem timed (T : ℕ) (v : Internal r.top D) (s : Preserves D r.side r.side)
    (c : Carries r.price p D) :
    Timed (r.delay T) (gauge r.sign (r.delta T) p) 0 (D *ᵥ r.source) := by
  intro i h
  obtain ⟨k,y,w⟩ := vec_trace h
  have z := r.signal T k w
  have t := c _ _ y
  rw [gauge,(r.constant T (v _ _ y)).1,r.equal_sign T (v _ _ y) (s _ _ y)]
  rw [gauge] at z
  omega

theorem sound (v : Graded K r.side Bool.not) (T : ℕ)
    (a : SoundAt r.top p l K) : SoundAt r.top (gauge r.sign (r.delta T) p) l K := by
  intro i j e u y
  have t := a _ _ e u y
  rw [gauge,gauge,r.opposite_sign T e (graded_off v i j y)]
  omega

theorem unshift_sound (v : Graded K r.side Bool.not)
    (a : SoundAt r.top (gauge r.sign (r.delta T) p) l K) : SoundAt r.top p l K := by
  intro i j e u y
  have t := a _ _ e u y
  rw [gauge,gauge,r.opposite_sign T e (graded_off v i j y)] at t
  omega

/-! Contacts inside sibling groups survive the correction of all descendants. -/
theorem lift (v : Internal r.child D) : Internal r.top D :=
  fun i j e => r.sub _ _ (v i j e)

theorem recombine (a : SoundAt r.top r.price r.child K) (v : Internal r.child D)
    (c : Carries r.price p D) (u : SoundAt r.child p l (transport D K)) :
    SoundAt r.top p l (transport D K) := by
  intro i j e t h
  by_cases b : r.child i = r.child j
  · exact u _ _ b t h
  obtain ⟨k,m,y,w,h'⟩ := transport_trace h
  have e' := (lift v i k y).symm.trans (e.trans (lift v j m w))
  have z := a _ _ e' (by rwa [← v _ _ y,← v _ _ w]) h'
  exact z.trans (add_le_add (c _ _ y) (c _ _ w))

theorem cheaper (a : j ≠ r.top j ∨ r.hours j = 0) :
    r.old j = r.price j - r.hours j := by
  rw [r.root]
  rcases a with t|t
  · simp [Phys.adjust,show j.val ≠ (r.top j).val from fun e => t (Fin.ext e)]
  simp [Phys.adjust,t]

/-! The delayed bound pays for ordinary coordinates. Only each selected pivot needs the source bound. -/
theorem cost (v : Internal r.top D) (m : Internal r.top G)
    (c : Carries r.price p D) (w : Preserves D r.side r.side) (z : Preserves G r.side r.side)
    (a : Delayed (r.delay T) (gauge r.sign (r.delta T) p) T
      (gauge r.sign (r.delta T) P) G)
    (t : Above (gauge r.sign (r.delta T) P) (G *ᵥ (D *ᵥ r.source)) T) :
    Carries r.old P (G*D*r.change) := by
  intro i j e
  by_cases u : j = r.top i ∧ 0 < r.hours i
  · rw [u.1,Layer.zoom (m.comp v) u.2,← Matrix.mulVec_mulVec] at e
    have h := t _ e
    have y := z.mono (w.mono r.impulse) _ e
    rw [gauge] at h
    rw [u.1]
    have p₀ : r.side i = r.side (r.top i) := y.trans (r.same _ u.2).symm
    rw [r.signed T p₀] at h
    omega
  have b : j ≠ r.top i ∨ r.hours i = 0 := by
    by_cases f : j = r.top i
    · exact .inr (Nat.eq_zero_of_not_pos (fun y => u ⟨f,y⟩))
    exact .inl f
  rw [Layer.ordinary (m.comp v) b] at e
  obtain ⟨k,g,h⟩ := mul_trace e
  have w := a.lower i k g
  rw [gauge,gauge,r.equal_sign T (m _ _ g) (z _ _ g),delay] at w
  have q := v _ _ h
  have f := (m _ _ g).trans q
  have y := c _ _ h
  rw [Layer.cheaper (show j ≠ r.top j ∨ r.hours j = 0 by
    rw [← f,← r.equal _ _ f];exact b)]
  rw [r.equal _ _ q] at w
  omega

end

end Layer

/-! One ascent keeps the full table and submits only the current sibling contacts to the scan. -/
abbrev Segment := Mem ℕ × Mem ℤ

def net (a T : ℕ) (e : Segment) (i : ℕ) : ℤ :=
  let c := (T:ℤ)-e.2 (e.1 i)
  if decide (i < a) = decide (e.1 i < a) then c else -c

def prices (z : Cabinet F) (T : ℕ) (e : Segment) (forward : Bool) :=
  tab 0 (Repair.printed z).1.1 fun i =>
    let c := net (Repair.printed z).1.2 T e i
    if forward then z.1.1.1.2 i + c else z.1.1.1.2 i - c

def focus (z : Cabinet F) (v : Grid F) (e : Segment) :=
  rectangle (Repair.printed z).1.2 (Repair.printed z).1.1 fun i j =>
    if (Repair.printed z).2.1 i = (Repair.printed z).2.1 j then 0
    else if e.1 i = e.1 j then v i j else 0

def turn (z : Cabinet F) (v : Grid F) (R T : ℕ) (e : Segment) : Cabinet F :=
  let m := Repair.printed z
  (((((m.1,m.2.1,focus z v e,z.1.2.2 R),prices z T e true),0,T,z.1.1.2.2.2),z.1.2),z.2)

def unturn (z : Cabinet F) (T : ℕ) (e : Segment) : Cabinet F :=
  ((((Repair.printed z,prices z T e false),z.1.1.2),z.1.2),z.2)

def climbUp (y : Atlas F) (R T : ℕ) (e : Segment) : Atlas F :=
  let w := sweep (turn y.1 y.2 R T e,y.2)
  (unturn w.1 T e,w.2)

structure Fits (r : Layer F n) (e : Segment) (z : Cabinet F) : Prop where
  width : (Repair.printed z).1.1 = n
  bound : (Repair.printed z).1.2 ≤ n
  side : shade n z = r.side
  top : ∀ i : Fin n, e.1 i.val = (r.top i).val
  old : evalAt n e.2 = r.old

end

end NR53.Repair.Actual.Middle
