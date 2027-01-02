import NR53.SilentHopData

/-! Recover each branch from the same two Boolean tests used by the program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}

theorem check_positive : 1 ≤ checkFee a h f :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem Hop.positive (e : Hop a h f f' t j) : 1 ≤ t := by
  cases e with
  | ring => exact Nat.succ_pos _
  | drop => exact check_positive
  | accept =>
    exact check_positive.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem Hop.first (e : Hop a h f f' t j) (u : f.2.1.1.1 = 0) : f' = reawaken a h f := by
  cases e
  · rfl
  all_goals omega

theorem Hop.check (e : Hop a h f f' t j) (u : f.2.1.1.1 ≠ 0) : checkFee a h f ≤ t := by
  cases e
  · contradiction
  · exact le_rfl
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem Hop.discard (e : Hop a h f f' t j) (u : f.2.1.1.1 ≠ 0) (y : ready a h f ≠ true) :
    f' = takeOff a h f := by
  cases e
  · contradiction
  · rfl
  contradiction

theorem Hop.send (e : Hop a h f f' t j) (u : f.2.1.1.1 ≠ 0) (y : ready a h f = true) :
    ∃ k p d, approval a h f k p d ∧ f' = accepted a h f p d ∧
      t = acceptFee a h f k ∧ j = fileFee h f := by
  cases e
  · contradiction
  · contradiction
  exact ⟨_,_,_,by assumption,rfl,rfl,rfl⟩

/-! Basic card and queue operations fit in the charged rate including the old and new file heights. -/
def lineTime (h : Settings F) (f : LineUp F) (ℓ t j : ℕ) := t * lineRate h f ℓ + j

structure Available (h : Settings F) (f : LineUp F) (ℓ : ℕ) (τ : ℝ) : Prop where
  time : 1 ≤ τ
  key : (access f.1.1.1.1.1:ℝ) ≤ τ
  parents : (h.1.2.2.2.2:ℝ) ≤ τ

theorem line_low (h : Settings F) (f : LineUp F) (ℓ : ℕ) :
    perTest f.1.1 h.1.2.2.2.2 ℓ ≤ lineRate h f ℓ ∧
    access h.1.1.1 ≤ lineRate h f ℓ :=
  ⟨Nat.le_add_right ..,Nat.le_add_left ..⟩

theorem line_pos (h : Settings F) (f : LineUp F) (ℓ : ℕ) : 1 ≤ lineRate h f ℓ :=
  Nat.le_trans (Nat.succ_pos _) (line_low h f ℓ).2

theorem Hop.lower (_e : Hop a h f f' t j) (ℓ : ℕ) : t ≤ lineTime h f ℓ t j :=
  (Nat.le_mul_of_pos_right _ (line_pos h f ℓ)).trans (Nat.le_add_right ..)

theorem Hop.available (e : Hop a h f f' t j) (b : (lineTime h f ℓ₀ t j:ℝ) ≤ τ) :
    Available h f ℓ₀ τ := by
  have u := le_trans (Nat.cast_le.mpr (Nat.le_trans
    (Nat.le_mul_of_pos_left _ e.positive) (Nat.le_add_right _ j))) b
  refine ⟨le_trans (by exact_mod_cast line_pos h f ℓ₀) u,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr (Nat.le_trans
      ((Nat.le_add_right ..).trans (Nat.le_add_left ..)) (line_low h f ℓ₀).1)) u
  exact le_trans (Nat.cast_le.mpr ((Nat.le_add_right ..).trans (line_low h f ℓ₀).1)) u

theorem Hop.enlarge (e : Hop a h f f' t j) (u : f.2.1.1.1 ≠ 0)
    (b : (lineTime h f ℓ₀ t j:ℝ) ≤ τ) :
    (added h.2.1 (asOffice a f.1.1) h.1.2.2.2.2 f.2.1:ℝ) ≤ τ := by
  apply le_trans _ b
  exact Nat.cast_le.mpr (((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans ((e.check u).trans (e.lower ℓ₀)))

/-! The number of pair registrations, trials, parent ascents and opposite entries are bounded by the abstract service account. The separate file charge is used exactly once. -/
structure Ticket (h : Settings F) (f : LineUp F) (ℓ k : ℕ) (τ : ℝ) : Prop where
  paint : (OrderTree.Log.admitCost (h.1,f.1.2,keyOf f):ℝ) ≤ τ
  publish : (postRate f.1.1 (marksAt h f).1 h.1.2.2.2.2 (keyOf f) ℓ:ℝ) ≤ τ
  climb : ((k:ℝ)+1)*(Front.Look.toll h.1.2.2.2.2 f.1.1:ℝ) ≤ τ
  file : (fileFee h f:ℝ) ≤ τ
  sides : ((oldCells h.1.2 f.2.2.2 (keyOf f) * perTest f.1.1 h.1.2.2.2.2 ℓ:ℕ):ℝ) ≤ τ
  near : ((degree (marksAt h f).1 (keyOf f+1) * lengthFee f.1.1.1 ℓ:ℕ):ℝ) ≤ τ

theorem ticket_ok (b : (lineTime h f ℓ₀ (acceptFee a h f k) (fileFee h f):ℝ) ≤ τ) :
    Ticket h f ℓ₀ k τ := by
  have sub (u v : ℕ) (x : u ≤ acceptFee a h f k) (y : v ≤ lineRate h f ℓ₀) :
      ((u*v:ℕ):ℝ) ≤ τ :=
    (Nat.cast_le.mpr ((Nat.mul_le_mul x y).trans (Nat.le_add_right ..))).trans b
  have e := @check_positive F _ _ a h f
  have l : degree (marksAt h f).1 (keyOf f+1)+k+2 ≤
      feeAt (marksAt h f).1 h.1.2.2.2.2 (keyOf f) k :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have y : oldCells h.1.2 f.2.2.2 (keyOf f) ≤ sideWork h.1.2 f.2.2.2 (keyOf f) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have r := line_low h f ℓ₀
  have z : degree (marksAt h f).1 (keyOf f+1)+k+2 ≤ acceptFee a h f k := by
    unfold acceptFee;omega
  refine ⟨sub (amount h.1.2 (keyOf f)+1) _ (by unfold acceptFee;omega) r.2,
    sub (degree (marksAt h f).1 (keyOf f+1)+2) _ (by omega) r.1,?_,
    (Nat.cast_le.mpr (Nat.le_add_left ..)).trans b,
    sub _ _ (by unfold acceptFee;exact y.trans (Nat.le_add_left ..)) r.1,
    sub (degree (marksAt h f).1 (keyOf f+1)) _ (by omega) ((Nat.le_add_left ..).trans r.1)⟩
  have d : Front.Look.toll h.1.2.2.2.2 f.1.1 ≤ lineRate h f ℓ₀ :=
    (Nat.add_le_add_left (Nat.le_add_right ..) _).trans r.1
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using sub (k+1) _ (by omega) d

/-! Read both guards and the queue tail from the input layout. The dormant branch has no cost for registration or publication. -/
theorem paid_reawaken
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (f : Paid F x E₁ T)
    (e : ∀ i, Available (M i) (E₁ i) (ℓ i) (T i)) :
    Paid F x (fun i => reawaken (B i) (M i) (E₁ i)) T := by
  have g : Budget T := fun i => (e i).time
  have q := paid_refill (B:=B) (Q:=fun i => (E₁ i).1.2.1) b f.fst.fst
    m.fst.snd.snd.snd.snd f.snd.snd.fst f.snd.fst (fun i => (e i).key) (fun i => (e i).parents)
  have a := f.snd.snd.fst.thenFixed (fixed_later Fixed.var) g
  exact (q.fst.pair f.fst.snd).pair (q.snd.pair (a.pair f.snd.snd.snd))

theorem paid_ready
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (f : Paid F x E₁ T)
    (e : ∀ i, Available (M i) (E₁ i) (ℓ i) (T i)) :
    Paid F x (fun i => ready (B i) (M i) (E₁ i)) T :=
  paid_permit (B:=B) (Q:=fun i => (E₁ i).1.2.1) (G:=fun i => (M i).2.1)
    b f.fst.fst m.fst.snd f.snd.fst m.snd.snd.fst (fun i => (e i).key) (fun i => (e i).parents)

theorem paid_queue (d : ∀ i, Hop (B i) (M i) (E₁ i) (E₂ i) (R₁ i) (R₂ i))
    (v : ∀ i, (E₁ i).2.1.1.1 ≠ 0)
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (f : Paid F x E₁ T)
    (l : ∀ i, (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ) ≤ T i) :
    Paid F x (fun i => queueAt (B i) (M i) (E₁ i)) T := by
  have e (i) := (d i).available (l i)
  exact paid_expand (B:=B) m.snd.fst b f.fst.fst m.fst.snd.snd.snd.snd f.snd.fst
    (fun i => (e i).key) (fun i => (e i).time) (fun i => (e i).parents)
    (fun i => (d i).enlarge (v i) (l i))

/-! The same tree mark update provides the index used in the parent-ascent loop. The candidate and the row bit come from the queue. -/
theorem paid_marks (m : Paid F x M T) (f : Paid F x E₁ T)
    (e : Budget T) (t : ∀ i, Ticket (M i) (E₁ i) (ℓ i) (K i) (T i)) :
    Paid F x (fun i => marksAt (M i) (E₁ i)) T := by
  have j := f.snd.fst.fst.thenFixed (fixed_peek Fixed.var) e
  have p := m.fst.pair (f.fst.snd.pair j)
  exact p.seq (((OrderTree.Log.paid_admitMarks F).pull
    (fun i => ((M i).1,(E₁ i).1.2,keyOf (E₁ i)))).mono (fun i => (t i).paint))

theorem paid_approval (d : ∀ i, approval (B i) (M i) (E₁ i) (K i) (U' i) (D' i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (f : Paid F x E₁ T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x (fun i => queueAt (B i) (M i) (E₁ i)) T)
    (a : Paid F x (fun i => marksAt (M i) (E₁ i)) T)
    (l : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (e : Budget T) (t : ∀ i, Ticket (M i) (E₁ i) (ℓ i) (K i) (T i)) :
    Paid F x (fun i => (U' i,D' i)) T := by
  have j := f.snd.fst.fst.thenFixed (fixed_peek Fixed.var) e
  have y := (j.pair m.fst.snd.snd.fst).thenFixed (Fixed.left.lt Fixed.right) e
  exact paid_transmit (B:=B) (L₀:=K) (U:=fun i => (E₁ i).1.1) (U':=U') (D':=D')
    (fun i => d i) h b f.fst.fst r w a.fst m.fst.snd.snd.snd.snd j y q.fst l
    (fun i => (t i).publish) (fun i => (t i).file) (fun i => (t i).climb)

/-! Complete a valid submission and route both sets of notifications through the updated compact table. -/
set_option maxHeartbeats 680000 in
theorem paid_accept (d : ∀ i, approval (B i) (M i) (E₁ i) (K i) (U' i) (D' i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (f : Paid F x E₁ T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x (fun i => queueAt (B i) (M i) (E₁ i)) T)
    (l : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (e : Budget T) (t : ∀ i, Ticket (M i) (E₁ i) (ℓ i) (K i) (T i)) :
    Paid F x (fun i => accepted (B i) (M i) (E₁ i) (U' i) (D' i)) T := by
  have a := paid_marks m f e t
  have y := paid_approval d h b m f r w q a l e t
  have j := f.snd.fst.fst.thenFixed (fixed_peek Fixed.var) e
  have z := y.snd.pair q.snd
  refine (y.fst.pair a).pair (z.pair ?_)
  refine paid_signals (B:=B) (U:=U') (H:=fun i => (D' i,(queueAt (B i) (M i) (E₁ i)).2))
    (G:=fun i => (M i).2.1) h b y.fst r w m.fst.snd m.snd.snd.fst m.snd.snd.snd
    j a.fst f.snd.snd.fst f.snd.snd.snd e ?_ ?_
  · intro i
    unfold perTest lengthFee
    rw [approve_height (d i)]
    exact (t i).sides
  intro i
  unfold lengthFee
  rw [approve_height (d i)]
  exact (t i).near

/-! Only a successful guard executes admission and transmission. Rejection simply uses the computed queue tail. -/
theorem paid_next (d : ∀ i, Hop (B i) (M i) (E₁ i) (E₂ i) (R₁ i) (R₂ i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (f : Paid F x E₁ T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (l : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (g : ∀ i, (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ) ≤ T i)
    (p : ∀ i, (E₁ i).2.1.1.1 ≠ 0) :
    Paid F x E₂ T := by
  have v (i) := (d i).available (g i)
  have e : Budget T := fun i => (v i).time
  have q := paid_queue d p b m f g
  apply Paid.split e (paid_ready (B:=B) b m f v)
  · let I₀ := {i // ready (B i) (M i) (E₁ i) = true}
    let u := fun i : I₀ => i.val
    choose k z y a c s t using fun i : I₀ => (d i).send (p i) i.property
    have o (i : I₀) : Ticket (M i) (E₁ i) (ℓ i) (k i) (T i) := by
      have x₀ := g i
      rw [s i,t i] at x₀
      exact ticket_ok x₀
    exact (paid_accept a (fun i => h i) (b.pull u) (m.pull u) (f.pull u) (r.pull u)
      (w.pull u) (q.pull u) (fun i => l i) (fun i => e i) o).congr (fun i => (c i).symm)
  · exact ((f.fst.pair (q.pair f.snd.snd)).pull Subtype.val).congr
      (fun i => ((d i.val).discard (p i.val) i.property).symm)

/-! A single uniform code path for a controller step. No proof trace, branch selector, output queue or ascent count is supplied as an argument. -/
theorem paid_hop (d : ∀ i, Hop (B i) (M i) (E₁ i) (E₂ i) (R₁ i) (R₂ i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (f : Paid F x E₁ T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (l : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (g : ∀ i, (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ) ≤ T i) :
    Paid F x E₂ T := by
  have v (i) := (d i).available (g i)
  have e : Budget T := fun i => (v i).time
  apply Paid.split e (f.snd.fst.fst.fst.thenFixed (Fixed.var.eq (.num 0)) e)
  · exact ((paid_reawaken (B:=B) b m f v).pull Subtype.val).congr
      (fun i => ((d i.val).first (of_decide_eq_true i.property)).symm)
  · let I₀ := {i // decide ((E₁ i).2.1.1.1 = 0) ≠ true}
    let u := fun i : I₀ => i.val
    exact paid_next (fun i : I₀ => d i) (fun i => h i) (b.pull u) (m.pull u) (f.pull u)
      (r.pull u) (w.pull u) (fun i => l i) (fun i => g i) (fun i => mt decide_eq_true i.property)

/-! The physical stopping predicate tests only the two queue lengths. The charge sums both counters before multiplying by the invariant height rate. -/
section
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}

inductive March (a : Data F) (h : Settings F) :
    LineUp F → LineUp F → ℕ → ℕ → ℕ → Prop where
  | stop {f : LineUp F} : checking f = false → March a h f f 0 0 0
  | take {f f' f'' : LineUp F} {l t j k b : ℕ} :
    Hop a h f f' t j → March a h f' f'' l k b → March a h f f'' (l+1) (t+k) (j+b)

theorem fixed_checking {u : X → LineUp F} (q : Fixed F u) :
    Fixed F (fun x => checking (u x)) :=
  ((q.snd.fst.fst.fst.eq (.num 0)).both (q.snd.snd.fst.fst.fst.eq (.num 0))).neg

end

end NR53.Reserve.Splice
