import NR53.TieLabMidInverse

/-! In each released cell the global inverse gives exactly the lower vectors of the stored physical tree. -/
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
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}

theorem HeldAt.local_column (a : HeldAt r h h' j) (u : r.top i = j) :
    Matrix.toLin' r.changeᵀ (axis F i) = axis F i := by
  have e : r.scalar i = 0 := by
    by_contra x
    exact (r.allowed i x).2.2.ne' (a.wait i u)
  rw [r.column,e,zero_smul,add_zero]

theorem Release.local_column (a : Release r h h' j D₀ P₁ m) (u : r.top i = j) :
    Matrix.toLin' r.changeᵀ (axis F i) = D₀.lift j (axis F i) := by
  rw [r.column,a.coeff i u,u,Plate.axis_at]

theorem Release.equal_axis (a : Release r h h' j D₀ P₁ m)
    (v : Pulls r.change N M)
    (b : Phys.Children J root j {k | r.top k = j} D₀ (fun k => M (axis F k)) y)
    (u : r.top i = j) : y i = N (axis F i) := by
  have d := a.branch.info
  have c := d.child i u
  have l := ((b.trees _ c).local_row _ (show i ∈ D₀.cell (D₀.pin i) from rfl)).widen
    (d.subset _ c)
  apply r.faithful
  change Matrix.toLin' r.changeᵀ (y i) = r.changeᵀ *ᵥ N (axis F i)
  rw [v]
  exact (l.same (fun k u => a.local_column u)).trans (b.entry _ u).symm

/-! A suspended branch keeps all its physical vectors. -/
theorem HeldAt.keep (a : HeldAt r h h' j) (w₀ : r.top j = j)
    (v : Pulls r.change N M)
    (t : Phys.Tree J root h j {k | r.top k = j} (fun k => M (axis F k))) :
    Phys.Tree J root h' j {k | r.child k = j} (fun k => N (axis F k)) := by
  rw [a.cell w₀]
  apply t.change
  · intro i u
    rw [a.pile i u];exact .inl rfl
  intro i u
  have e := t.local_row i u
  apply r.faithful
  change Matrix.toLin' r.changeᵀ (M (axis F i)) = r.changeᵀ *ᵥ N (axis F i)
  rw [v]
  exact e.same (N:=LinearMap.id) (fun k h => a.local_column h)

/-! The physical children of one released root agree with the inverse on all their axes. -/
theorem Release.children (a : Release r h h' j D₀ P₁ m)
    (v : Pulls r.change N M) (t : Phys.Tree J root h j {k | r.top k = j}
      (fun k => M (axis F k))) :
    Phys.Children J root j {k | r.top k = j} D₀ (fun k => M (axis F k)) (fun k => N (axis F k)) := by
  obtain ⟨_,b⟩ := t.opened a.branch.points a.branch.info
  refine ⟨fun k u => (b.trees k u).change (fun _ _ => .inl rfl)
    (fun i e => a.equal_axis v b (a.branch.info.subset _ u e)),?_,?_⟩
  · intro i c k d g
    rw [b.cross i c k d g,a.equal_axis v b c,a.equal_axis v b d]
  intro i c
  exact (b.entry i c).trans (congrArg (D₀.lift j) (a.equal_axis v b c))

theorem Release.keep (a : Release r h h' j D₀ P₁ m)
    (e : r.top i = j) (f : r.child i = i)
    (v : Pulls r.change N M)
    (t : Phys.Tree J root h j {k | r.top k = j} (fun k => M (axis F k))) :
    Phys.Tree J root h' i {k | r.child k = i} (fun k => N (axis F k)) := by
  rw [a.cell e f]
  have q := a.center e f
  exact ((a.children v t).trees _ q).change
    (fun k u => .inr (a.popped (a.branch.info.subset _ q u))) (fun _ _ => rfl)

/-! The lower forest admits a single full alternating form extending all its hidden contacts. -/
theorem Division.trees (a : Division r h h') (v : Roots root r.top r.side r.old h K M)
    (b : Pulls r.change N M) (i : Fin n) (f : r.child i = i) :
    Phys.Tree (Uncut.change (transport r.change K) N) root h' i {k | r.child k = i}
      (fun k => N (axis F k)) := by
  rw [b.change]
  rcases a.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · have y := (t.center rfl f).symm
    rw [y] at t
    exact t.keep y b (v.trees i y)
  exact t.keep rfl f b (v.trees _ (r.anchored i))

theorem Division.roots (a : Division r h h') (v : Roots root r.top r.side r.old h K M)
    (b : Pulls r.change N M) : Roots root r.child r.side r.price h' (transport r.change K) N :=
  ⟨a.fixed,transport_alt _ v.alt,r.preserve.cross (graded_off v.graded),
    pulls_injective b v.inject,a.trees v b,rest_shelf a v,rest_depth a v,rest_parity a v⟩

/-! The physical pairing on two cells determines the entire block of contacts between them. -/
theorem reflect_entry (l : LocalMap q M) (u : Function.Injective M)
    (a : ∀ k, q k = q i → ∀ m, q m = q j →
      Uncut.change K M k m = Uncut.change J M k m) : K i j = J i j := by
  obtain ⟨x,v,b⟩ := l.preimage u i
  obtain ⟨z,w,e⟩ := l.preimage u j
  have t (C : Matrix (Fin n) (Fin n) F) :
      x ⬝ᵥ Uncut.change C M *ᵥ z = C i j := by
    have d : x ⬝ᵥ Uncut.change C M *ᵥ z = M x ⬝ᵥ C *ᵥ M z :=
      v.pairing w (fun _ _ _ _ => rfl)
    rw [d,b,e,axis_dot];exact dot_axis _ _
  exact (t K).symm.trans ((v.local_eq w (fun k y m c => a k y m c)).trans (t J))

/-! The full transformed matrix agrees with each stored plate between distinct children. -/
theorem Release.contact (t : Release r h h' j D₀ P₁ m)
    (v : Roots root r.top r.side r.old h K M) (a : Division r h h') (b : Pulls r.change N M)
    {k : Fin n} (e : r.top i = j) (f : r.top k = j) (y : r.child i ≠ r.child k) :
    transport r.change K i k = D₀.K i k := by
  have u := a.roots v b
  have z := t.children b (v.trees _ t.branch.fixed)
  apply reflect_entry u.localMap u.inject
  intro l c m d
  have x := (r.sub l _ c).trans e
  have o := (r.sub m _ d).trans f
  rw [b.change]
  exact z.cross l x m o (by rw [← t.child _ x,← t.child _ o,c,d];exact y)

/-! An old level can be opened without any assumption on contacts outside the current parent. -/
theorem Division.siblings (a : Division r h h') (v : Roots root r.top r.side r.old h K M) :
    SoundAt r.top r.price r.child (transport r.change K) := by
  intro i k e f y
  rcases a.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · exact (f ((t.child i rfl).trans (t.child k e.symm).symm)).elim
  rw [t.contact v a (r.inverseOn_pulls M) rfl e.symm f] at y
  rw [t.price i rfl,t.price k e.symm]
  exact (t.branch.info.legal _ rfl _ e.symm y).1

theorem Division.refine (a : Division r h h') (v : Roots root r.top r.side r.old h K M) :
    Roots root r.child r.side r.price h' (transport r.change K) (r.inverseOn M) ∧
      SoundAt r.top r.price r.child (transport r.change K) ∧
      Uncut.change (transport r.change K) (r.inverseOn M) = Uncut.change K M :=
  ⟨a.roots v (r.inverseOn_pulls M),a.siblings v,(r.inverseOn_pulls M).change K⟩

/-! The descent rule selects one color of positive roots with sufficient remaining length. -/
def scheduled (h : Fin n → Pile F) (color : Fin n → Bool)
    (b : Bool) (f : Fin n → ℕ) (j : Fin n) :=
  decide (color j = b ∧ 0 < (h j).1 ∧ (h j).1 ≤ f j)

theorem scheduled_select (h : Fin n → Pile F) (g : Fin n → Fin n)
    (color : Fin n → Bool) (b : Bool) (f : Fin n → ℕ) :
    Select (scheduled h color b f) h g color b :=
  ⟨fun _ _ e => (of_decide_eq_true e).2.1,fun _ _ e => (of_decide_eq_true e).1⟩

def nextLayer (v : Roots root g color p h K M) (b : Bool) (f : Fin n → ℕ) :=
  selectLayer v (scheduled_select h g color b f)

theorem next_rule (v : Roots root g color p h K M) (b : Bool) (f : Fin n → ℕ)
    (i : Fin n) (u : f (g i) = f i) :
    (nextLayer v b f).hours i =
      if color (g i) = b ∧ 0 < (h i).1 ∧ (h i).1 ≤ f i then (h i).1 else 0 := by
  change dropTime (scheduled h color b f) h g i = _
  simp only [dropTime,scheduled,u,← v.top_size i,decide_eq_true_eq]

/-! The target of a repricing and the invariant at a restored depth include the singleton fees and the entire physical pairing. -/
section
variable {a k₀ : ℕ} {v v' : Grid F} {e : Segment} {y₀ y₁ : Atlas F}
  {z₀ : Cabinet F} {ξ ξ' : ℕ → Fin n → F}
  {book book' : Mem Segment}

structure Target (F X : Type) [Field F] (n : ℕ) where
  rows : ℕ
  color : Fin n → Bool
  init : Fin n → ℤ
  raw : Matrix (Fin n) (Fin n) F
  task : Reprice.Task X n

structure Corrected (U₀ : Target F X n) (g : Fin n → Fin n) (p : Fin n → ℤ)
    (h : Fin n → Pile F) (K D : Matrix (Fin n) (Fin n) F) (y₀ : Atlas F) : Prop where
  width : (Repair.printed y₀.1).1 = (n,U₀.rows)
  bound : U₀.rows ≤ n
  side : shade n y₀.1 = U₀.color
  prices : Carries p (evalAt n y₀.1.1.1.1.2) D
  preserves : Preserves D U₀.color U₀.color
  localD : Internal g D
  invert : IsUnit D
  table : ∃ M, Levelled U₀.task g y₀.1 y₀.2 (transport D K) M ∧
    Uncut.change (transport D K) M = U₀.raw
  time : ∀ i, |leafPrice n y₀.1 i - U₀.init i| + (Repair.length (piles n y₀.1 i) : ℤ) ≤
    Repair.length (h i)

def Rows (ξ : ℕ → Fin n → F) (R : ℕ) (D : Matrix (Fin n) (Fin n) F) (z : Cabinet F) :=
  R ≤ z.1.2.1 ∧ ∀ k < R, trialRow n z.1 k = D *ᵥ ξ k

def ShiftRows (r : Layer F n) (ξ ξ' : ℕ → Fin n → F) (R : ℕ) :=
  ξ' R = r.source ∧ ∀ k < R, ξ' k = r.change *ᵥ ξ k

def AtRoot (r : Layer F n) (e : Segment) :=
  (∀ i : Fin n, e.1 i.val = (r.top i).val) ∧ evalAt n e.2 = r.old

/-! Length and fee changes telescope even when the new stacks do not have the old shape. -/
section
variable {U₀ : Target F X n}

theorem division_time (l : Corrected U₀ r.child r.price h' K D (z,v))
    (y : Division r h h') (u : ∀ i : Fin n, Spent i z z' (r.hours i)) (i : Fin n) :
    |leafPrice n z' i - U₀.init i| + (Repair.length (piles n z' i) : ℤ) ≤
      Repair.length (h i) := by
  have e := u i
  unfold Spent at e
  have f := l.time i
  have o := y.length i
  have m := abs_sub_le (leafPrice n z' i) (leafPrice n z i) (U₀.init i)
  change |leafPrice n z i - U₀.init i| + (Repair.length (piles n z i) : ℤ) ≤ _ at f
  omega

theorem root_fits (l : Corrected U₀ g p h K D y₀)
    (a : r.side = U₀.color) (s : AtRoot r e) : Fits r e y₀.1 :=
  ⟨by rw [l.width],by rw [l.width];exact l.bound,l.side.trans a.symm,s.1,s.2⟩

theorem root_color (l : Corrected U₀ g p h K D y₀)
    (a : r.side = U₀.color) : Preserves D r.side r.side := by
  rw [a];exact l.preserves

end

/-! All older stored sources are transported by the very same matrix as the current scan. -/
theorem Rows.signal (a : Rows ξ' (R+1) D z) (b : ShiftRows r ξ ξ' R) :
    trialRow n z.1 R = D *ᵥ r.source := by
  rw [a.2 _ (Nat.lt_succ_self _),b.1]

theorem Rows.step (a : Rows ξ' (R+1) D z) (b : ShiftRows r ξ ξ' R)
    (t : Settled r τ z z' v' K G M N) :
    Rows ξ R (G*D*r.change) z' := by
  constructor
  · rw [t.trials];exact (Nat.le_succ _).trans a.1
  intro j e
  have u := t.tracks j ((Nat.lt_succ_of_lt e).trans_le a.1) (D *ᵥ ξ' j)
    (by rw [Matrix.one_mulVec,a.2 j (Nat.lt_succ_of_lt e)])
  rw [u,b.2 j e,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

/-! When a pass ends, the correction at the lower depth gives one at its parent depth. -/
section
variable {U₀ : Target F X n}

set_option maxHeartbeats 800000 in
theorem Corrected.close (l : Corrected U₀ r.child r.price h' (transport r.change K) D (z,v))
    (y : Division r h h') (b : r.side = U₀.color)
    (t : Settled r U₀.task z z' v' (transport D (transport r.change K)) G M N)
    (u : Carries r.old (evalAt n z'.1.1.1.2) (G*D*r.change))
    (o : Uncut.change (transport D (transport r.change K)) M = U₀.raw) :
    Corrected U₀ r.top r.old h K (G*D*r.change) (z',v') := by
  refine ⟨t.tape.trans l.width,l.bound,?_,u,?_,
    (t.localG.comp (Layer.lift l.localD)).comp r.local_change,(t.unit.mul l.invert).mul r.unit,
    ⟨N,t.parent,?_⟩,division_time l y t.spent⟩
  · change shade n z' = _
    rw [shade,t.tape];exact l.side
  · rw [← b];exact preserves_mul r.preserve (preserves_mul (root_color l b) t.sides)
  rw [← transport_comp,← transport_comp,t.link.change,o]

end

/-! The inverse traversal reads one saved segment at each step in decreasing order. -/
def rewind (T : ℕ) (book : Mem Segment) : ℕ → Atlas F → Atlas F
  | 0, y => y
  | k+1, y => rewind T book k (climbUp y k T (book k))

theorem rewind_congr (T : ℕ) (c : ∀ j < R, book j = book' j) (y : Atlas F) :
    rewind T book R y = rewind T book' R y := by
  induction R generalizing y with
  | zero => rfl
  | succ R ih =>
    rw [rewind,rewind,c R (Nat.lt_succ_self _)]
    exact ih (fun j h => c j (Nat.lt_succ_of_lt h)) _

theorem rewind_step (T : ℕ) (c : ∀ j < R, book' j = book j)
    (f₀ : book' R = e) (y : Atlas F) :
    rewind T book' (R+1) y = rewind T book R (climbUp y R T e) := by
  rw [rewind,f₀,rewind_congr _ c]

structure Outline (F : Type) [Field F] (n : ℕ) where
  pin : Fin n → Fin n
  price : Fin n → ℤ
  pile : Fin n → Pile F
  table : Matrix (Fin n) (Fin n) F

end

end NR53.Repair.Actual.Middle
