import NR53.RepairSilence
import NR53.RepairStep
import NR53.LookRank
import NR53.RepairRestore

/-! A P.5 coordinate change on all raw axes has each row supported on the original axis and at most one pivot. Its inverse is the simultaneous undo from the same guide. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
section
open Matrix Finset Skew
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}

section
open Skew.Hubs Classical Wedge
variable {H : Type} [Fintype U] {B : Family F I U} {A : Hubs B H}
  {E : A.Resolution} {k : H} {S : H → Prop}

def slide (g : Guide E) : Matrix I I F := Matrix.of fun i j => g.vec i j
def reverseSlide (g : Guide E) : Matrix I I F :=
  Matrix.of fun i j => (axis F i + g.coeff i • axis F (g.stage.pin i)) j

theorem reverse_slide (g : Guide E) : reverseSlide g * slide g = 1 := by
  ext i j
  change (axis F i + g.coeff i • axis F (g.stage.pin i)) ⬝ᵥ (fun z => g.vec z j) = _
  rw [add_dotProduct,axis_dot,smul_dotProduct,axis_dot,smul_eq_mul]
  have h := congrFun (g.undo i) j
  have u : axis F i j = (1 : Matrix I I F) i j := by
    by_cases e : i = j
    · subst j;simp [axis]
    · simp [axis,e,Ne.symm e]
  rw [← u]
  exact h

theorem slide_unit (g : Guide E) : IsUnit (slide g) := by
  have h : (reverseSlide g).det * (slide g).det = 1 := by
    rw [← Matrix.det_mul,reverse_slide,Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul (by rw [h]; exact one_ne_zero : (reverseSlide g).det*(slide g).det ≠ 0)))

theorem slide_cases (g : Guide E) (h : slide g i j ≠ 0) :
    i = j ∨ g.coeff i ≠ 0 ∧ g.stage.pin i = j ∧ E.full (A.ofAxis i) ∧ E.full (A.ofAxis j) := by
  by_cases e : i = j
  · exact .inl e
  have u : g.coeff i ≠ 0 ∧ g.stage.pin i = j := by
    by_contra! z
    apply h
    change g.vec i j = 0
    rw [g.coeff_pin]
    by_cases y : g.coeff i = 0
    · simp [axis,y,Ne.symm e]
    · simp [axis,Ne.symm e,Ne.symm (z y)]
  have a : E.full (A.ofAxis i) := by
    by_contra m
    exact u.1 (by simp [Guide.coeff,m])
  exact .inr ⟨u.1,u.2,a,(E.same (show E.together (A.ofAxis i) (A.ofAxis j)
    from by rw [← u.2];exact g.of_who i)).mp a⟩

/-! The latency condition is a statement about the actual tight matrix. Only nonzero tight entries need to be passed to the static resolution at an event. -/
section
variable {d : I → ℤ} {t u α : ℤ}

def Whole (A : Hubs B H) (d : I → ℤ) (t : ℤ) :=
  ∀ i j, A.ofAxis i = A.ofAxis j → t < d i → t < d j

def pending (A : Hubs B H) (d : I → ℤ) (t : ℤ) :=
  fun k => t < d (A.hub k)

structure TightPart (B : Family F I U) (Q : I → ℤ) (b : ℤ)
    (K : Matrix I I F) (x : I → F) : Prop where
  source : ∀ i, B.c i ≠ 0 → x i ≠ 0 ∧ Q i = b
  table : ∀ i j, B.B i j ≠ 0 → K i j ≠ 0 ∧ Q i + Q j = 0

theorem Whole.pins (w : Whole A d t) (i) :
    pending A d t (A.ofAxis i) ↔ t < d i :=
  ⟨w _ i (A.own _),w i _ (A.own _).symm⟩

theorem TightPart.island (q : TightPart B Q (α+t) K x)
    (w : Whole A d t) (z : Isolated d Q α K x t) :
    Island A (pending A d t) := by
  constructor
  · intro i r
    by_contra h
    obtain ⟨n,y⟩ := q.source i h
    have g := z.1 i ((w.pins i).mp r) n
    omega
  · intro i j n e
    by_contra h
    have v : B.B j i ≠ 0 := by rw [B.form.entry];exact neg_ne_zero.mpr h
    obtain ⟨g,l⟩ := q.table j i v
    have p := z.2 j i ((w.pins j).mp e) (le_of_not_gt (mt (w.pins i).mpr n)) g
    omega

theorem TightPart.dark (q : TightPart B Q (α+t) K x)
    (w : Whole A d t) (z : Isolated d Q α K x t) (g : Guide E) (h : t < d i) :
    E.dark (A.ofAxis i) :=
  (q.island w z).dark g ((w.pins i).mpr h)

end

end

/-! A chain of actual one-source events. The accumulated table and start vector are transported through every step, with no release-time split inserted into the run. -/
section
variable {d : I → ℤ} {α t u T : ℤ}

inductive Passage (d P : I → ℤ) (α : ℤ) (K : Matrix I I F) (x : I → F) :
    ℤ → (I → ℤ) → Matrix I I F → Prop where
  | zero {Q : I → ℤ} {D : Matrix I I F} (localize : Internal d D) (init : Carries P Q D) (unit : IsUnit D) :
      Passage d P α K x 0 Q D
  | next {t u : ℤ} {Q R : I → ℤ} {D G : Matrix I I F} (path : Passage d P α K x t Q D)
      (ev : Event d Q α (transport D K) (D *ᵥ x) t u R G) (unit : IsUnit G) :
      Passage d P α K x u R (G*D)

theorem Passage.control (y : Passage d P α K x T Q D) (h : Separated d P K)
    (u : Timed d P α x) : Delayed d P T Q D ∧ IsUnit D := by
  induction y with
  | zero l v z => exact ⟨.initial l v,z⟩
  | next _ a b ih => exact ⟨ih.1.step h u a,b.mul ih.2⟩

end

/-! The Guide that actually drives an event satisfies the two price estimates of the delayed induction. Darkness is proved by testing every ordinary port selection. -/
section
open Skew.Hubs Classical Wedge
variable {H : Type} [Fintype U] {B : Family F I U} {A : Hubs B H}
  {E : A.Resolution} {k : H} {S : H → Prop}
variable {d : I → ℤ} {t u α : ℤ}

theorem TightPart.event (q : TightPart B Q (α+t) K x)
    (w : Whole A d t) (g : Guide E)
    (h : ∀ i, g.coeff i ≠ 0 → Q (g.stage.pin i) = Q i) (n : ℕ) :
    Event d Q α K x t (t+n) (g.advance Q n) (slide g) := by
  have tie (i j) (v : slide g i j ≠ 0) : Q j = Q i := by
    rcases slide_cases g v with rfl | ⟨a₀,rfl,_⟩
    · rfl
    · exact h i a₀
  constructor
  · omega
  · intro i j y
    rw [tie i j y,Guide.advance]
    unfold Guide.velocity
    split_ifs <;> simp only [mul_neg,mul_one,mul_zero] <;> omega
  · intro z
    have r (i j) (v : slide g i j ≠ 0) (f : t < d i ∨ t < d j) : i = j := by
      rcases slide_cases g v with m | ⟨_,_,a₁,a₂⟩
      · exact m
      rcases f with u₁ | u₂
      · exact (E.inactive (q.dark w z g u₁) a₁).elim
      · exact (E.inactive (q.dark w z g u₂) a₂).elim
    refine ⟨fun i j v f => congrArg d (r i j v f),?_⟩
    intro i j l v
    have y := q.dark w z g l
    rw [r i j v (.inr l),Guide.advance,Guide.velocity,ite_eq_right (g.still y),ite_eq_left y]
    simp

theorem slide_vector (g : Guide E) (x : I → F) :
    slide g *ᵥ x = g.pullRow x := by
  funext i
  exact dotProduct_comm (g.vec i) x

theorem slide_contact (g : Guide E) (K : Matrix I I F) :
    transport (slide g) K i j = g.vec i ⬝ᵥ K *ᵥ g.vec j := by
  change (g.vec i ᵥ* K) ⬝ᵥ g.vec j = _
  exact (dotProduct_mulVec _ _ _).symm

/-! Partition invariant across successive resolutions. A block that still contains a pending axis is monochromatic for its release time. -/
def Linked (A : Hubs B H) (d : I → ℤ) (t : ℤ) :=
  ∀ i j, A.ofAxis i = A.ofAxis j → t < d i → d i = d j

theorem Linked.whole (h : Linked A d t) : Whole A d t :=
  fun i j e l => (h i j e l) ▸ l

theorem Linked.later (h : Linked A d t) (l : t ≤ u) : Linked A d u :=
  fun i j e m => h i j e (lt_of_le_of_lt l m)

theorem Linked.groups (h : Linked A d t) (g : Guide E)
    (q : TightPart B Q (α+t) K x) (v : Isolated d Q α K x t)
    (C : Matrix I I F) (a : Alt C) (c : I → F) :
    Linked (g.clusters C c a) d t := by
  intro i j e l
  have p : g.stage.pin i = g.stage.pin j := congrArg Subtype.val e
  have m : E.together (A.ofAxis i) (A.ofAxis j) := g.group.mp (g.joined.mp p)
  exact h i j (E.singleton m (E.inactive (q.dark h.whole v g l))) l

/-! Only cross contacts involving a pending release are needed to determine whether unresolved components stay isolated. Internal entries may differ from the unmasked table. -/
def Across (d : I → ℤ) (t : ℤ) (M K : Matrix I I F) :=
  ∀ i j, d i ≠ d j → (t < d i ∨ t < d j) → M i j = K i j

theorem Late.move (h : Late d t D) (v : D i j ≠ 0) : t < d i ↔ t < d j :=
  ⟨fun e => (h i j v (.inl e)) ▸ e,fun e => (h i j v (.inr e)).symm ▸ e⟩

theorem Across.later (h : Across d t M K) (e : t ≤ u) : Across d u M K :=
  fun i j a b => h i j a (b.imp (lt_of_le_of_lt e) (lt_of_le_of_lt e))

theorem Across.trans {L : Matrix I I F} (h : Across d t M K) (v : Across d t K L) :
    Across d t M L := fun i j a b => (h i j a b).trans (v i j a b)

theorem Across.pull (h : Across d t M K) (l : Late d t D) :
    Across d t (transport D M) (transport D K) := by
  intro i j a b
  by_contra z
  have v : transport D (M-K) i j ≠ 0 := by
    rw [transport_sub,Matrix.sub_apply]; exact sub_ne_zero.mpr z
  obtain ⟨p,r,m,n,g⟩ := transport_trace v
  have c : t < d p ∨ t < d r := b.imp (l.move m).mp (l.move n).mp
  have y : d p ≠ d r := by
    intro e
    have f : t < d p := by omega
    have x := l i p m (.inr f)
    have w := l j r n (.inr (by omega))
    exact a (x.trans (e.trans w.symm))
  exact g (sub_eq_zero.mpr (h p r y c))

theorem Across.isolated (h : Across d t M K) (v : Isolated d Q α K x t) :
    Isolated d Q α M x t := by
  refine ⟨v.1,fun i j a b g => v.2 i j a b ?_⟩
  rwa [← h i j (by omega) (.inl a)]

theorem Linked.ne (h : Linked A d t) (a : d i ≠ d j) (b : t < d i ∨ t < d j) :
    A.ofAxis i ≠ A.ofAxis j := by
  intro y
  exact a (b.elim (h i j y) (fun r => (h j i y.symm r).symm))

theorem Linked.late (h : Linked A d t) (r : Internal A.ofAxis D) : Late d t D := by
  intro i j m b
  exact b.elim (h i j (r i j m)) (fun v => (h j i (r i j m).symm v).symm)

end

end

/-! The linear change of basis when positive branches expire simultaneously. It is a blockwise shear with price-nondecreasing support and a concrete inverse. -/
section
open Matrix Finset Skew Skew.Hubs Front Wedge Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}

section
variable {o : H → Prop} {p s : Fin n → ℤ} {h : Fin n → Pile F}
  (a : Peel A s p h P₀ o)

def unfoldRows (A : Hubs B H) (f : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => (axis F i + f i • axis F (Wedge.home A i)) j

theorem unfold_apply (A : Hubs B H) (f x : Fin n → F) (i : Fin n) :
    (unfoldRows A f *ᵥ x) i = x i + f i * x (Wedge.home A i) := by
  change (axis F i + f i • axis F (Wedge.home A i)) ⬝ᵥ x = _
  rw [add_dotProduct,axis_dot,smul_dotProduct,axis_dot,smul_eq_mul]

theorem unfold_cases {f : Fin n → F} {i j : Fin n} (e : unfoldRows A f i j ≠ 0) :
    i = j ∨ f i ≠ 0 ∧ Wedge.home A i = j := by
  by_cases y : i = j
  · exact .inl y
  right
  by_contra! z
  apply e
  by_cases m : f i = 0
  · simp [unfoldRows,axis,m,Ne.symm y]
  · simp [unfoldRows,axis,Ne.symm y,Ne.symm (z m)]

theorem unfold_internal (f : Fin n → F) : Internal A.ofAxis (unfoldRows A f) := by
  intro i j m
  rcases unfold_cases m with rfl | ⟨_,rfl⟩
  · rfl
  · exact (A.own _).symm

theorem unfold_unit : IsUnit (unfoldRows A a.coeff) := by
  have e : unfoldRows A (-a.coeff) * unfoldRows A a.coeff = 1 := by
    ext i j
    change (unfoldRows A (-a.coeff) *ᵥ (fun k => unfoldRows A a.coeff k j)) i = _
    rw [unfold_apply]
    change (axis F i + a.coeff i • axis F (Wedge.home A i)) j +
      (-a.coeff) i * (axis F (Wedge.home A i) +
        a.coeff (Wedge.home A i) • axis F (Wedge.home A (Wedge.home A i))) j = _
    simp only [a.shear.pinned,zero_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Pi.neg_apply,neg_mul]
    by_cases y : i = j
    · subst j;simp [axis]
    · simp [axis,y,Ne.symm y]
  have v := congrArg Matrix.det e
  rw [Matrix.det_mul,Matrix.det_one] at v
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul (by rw [v];exact one_ne_zero : (unfoldRows A (-a.coeff)).det *
      (unfoldRows A a.coeff).det ≠ 0)))

theorem unfold_carries : Carries p p (unfoldRows A a.coeff) := by
  intro i j m
  rcases unfold_cases m with rfl | ⟨g,rfl⟩
  · exact le_rfl
  · exact (a.shear.same _ g).1

theorem unfold_ray (x : Fin n → F) : unfoldRows A a.coeff *ᵥ x = a.ray x := by
  ext i; rw [unfold_apply,a.ray_at]

/-! The open operation restores an internal form, in addition to changing the frame. Its internal entries do not affect any cross contact needed by R.6. -/
theorem unfold_contact (A : Hubs B H) (f : Fin n → F) (K : Matrix (Fin n) (Fin n) F)
    (i j : Fin n) :
    transport (unfoldRows A f) K i j = K i j + f j * K i (Wedge.home A j) +
      f i * (K (Wedge.home A i) j + f j * K (Wedge.home A i) (Wedge.home A j)) := by
  have e (k : Fin n) : (K * (unfoldRows A f)ᵀ) k j =
      K k j + f j * K k (Wedge.home A j) := by
    change (K k) ⬝ᵥ (unfoldRows A f j) = _
    rw [dotProduct_comm]
    exact unfold_apply A f (K k) j
  rw [transport,Matrix.mul_assoc]
  change (unfoldRows A f *ᵥ (fun l => (K * (unfoldRows A f)ᵀ) l j)) i = _
  rw [unfold_apply,e,e]

theorem peel_linked (v : Linked A d t) : Linked a.hubs d t := by
  intro i j e
  have h' : a.pin i = a.pin j := congrArg Subtype.val e
  apply v i j
  rw [← a.parent i,← a.parent j,h']

theorem peel_across (v : Linked A d t) :
    Across d t a.mat (transport (unfoldRows A a.coeff) B.B) := by
  intro i j m n'
  have z := v.ne m n'
  rw [a.mat_at,unfold_contact,Peel.K,Matrix.of_apply,ite_eq_right z,zero_add]

theorem peel_event (v : Linked A d t) (K : Matrix (Fin n) (Fin n) F)
    (x : Fin n → F) (α : ℤ) :
    Event d p α K x t t p (unfoldRows A a.coeff) := by
  have u := unfold_carries a
  exact ⟨le_rfl,fun i j w => by simpa using u i j w,
    fun _ => ⟨v.late (unfold_internal _),fun i j _ => u i j⟩⟩

end

/-! Relating the mathematical contact transformation to the actual registers of the one-source search. Every trial in the cabinet is transformed by the same matrix. -/
structure Frame (d P : Fin n → ℤ) (α : ℤ) (K : Matrix (Fin n) (Fin n) F)
    (x : Fin n → F) (A : Hubs B H) (z : Cabinet F)
    (t : ℤ) (D : Matrix (Fin n) (Fin n) F) : Prop where
  route : Passage d P α K x t (evalAt n z.1.1.1.2) D
  linked : Linked A d t
  contacts : Across d t B.B (transport D K)
  source : B.c = D *ᵥ x
  price : z.1.1.2.1 = -(α+t)

def TickMatrix (w : Look A z P₀) := unfoldRows w.parts w.peel.coeff * slide w.guide

theorem tick_trial (w : Look A z P₀) (k : ℕ) (m : k < z.1.2.1) :
    trialRow n (hopBack z).1 k = TickMatrix w *ᵥ trialRow n z.1 k := by
  rw [TickMatrix,← Matrix.mulVec_mulVec,slide_vector,unfold_ray,w.trial k m]

theorem Frame.above (r : Frame d P α K x A z t D) (j : Stacked A z P₀) :
    Above (evalAt n z.1.1.1.2) (D *ᵥ x) (α+t) := by
  rw [← r.source]
  intro i m
  have v := j.root.base i m
  rw [r.price] at v
  unfold evalAt; omega

theorem Frame.isolated (r : Frame d P α K x A z t D)
    (h : Separated d P K) (m : Timed d P α x) :
    Isolated d (evalAt n z.1.1.1.2) α (transport D K) B.c t := by
  rw [r.source]
  have l := (r.route.control h m).1
  exact ⟨fun _ => l.start m,fun _ _ => l.cross h⟩

theorem peel_price (w : Look A z P₀) :
    evalAt n (hopBack z).1.1.1.2 = w.price := w.priced

theorem peel_time (z : Cabinet F) (a : z.1.1.2.1 = -(α+t)) :
    (hopBack z).1.1.2.1 = -(α+(t+elapsed z)) := by
  change z.1.1.2.1 - (elapsed z:ℤ) = _
  omega

/-! Applying the isolation argument to the actual price filter in the search state. Resolutions are the ones used to execute the next movement. -/
section

theorem actual_tight (B : Family F (Fin n) U) (y : Drive F)
    (b : y.2.1 = -(α+t)) :
    TightPart ((trimmed B y.1.2).inputRow (eqRow B y)) (evalAt n y.1.2)
      (α+t) B.B B.c := by
  constructor
  · intro i h
    change (if y.2.1 + y.1.2 i = 0 then B.c i else 0) ≠ 0 at h
    split at h
    · exact ⟨h,by unfold evalAt;omega⟩
    · exact (h rfl).elim
  · intro i j h
    change (trimmed B y.1.2).B i j ≠ 0 at h
    rw [trim_at] at h
    split at h
    next a => exact ⟨h,a⟩
    · exact (h rfl).elim

variable (w : Look A z P₀)

theorem actual_event (b : z.1.1.2.1 = -(α+t)) (h : Linked A d t)
    (l : Across d t B.B K) :
    Event d (evalAt n z.1.1.1.2) α K B.c t (t+elapsed z) w.price (slide w.guide) := by
  have q := actual_tight B z.1.1 b
  have v := q.event (A := startHubs A z.1.1) h.whole w.guide w.shear_tie (elapsed z)
  exact ⟨v.elapsed,v.speed,fun e => v.still (l.isolated e)⟩

theorem actual_groups (b : z.1.1.2.1 = -(α+t)) (h : Linked A d t)
    (l : Across d t B.B K) (v : Isolated d (evalAt n z.1.1.1.2) α K B.c t) :
    Linked w.parts d t := by
  have g : Linked (startHubs A z.1.1) d t := h
  exact g.groups w.guide (actual_tight B z.1.1 b) (l.isolated v) _ B.form B.c

theorem actual_outside (a : Linked w.parts d t) :
    Across d t (w.guide.outside B.B) (transport (slide w.guide) B.B) := by
  intro i j u v
  have p : w.guide.point i ≠ w.guide.point j :=
    fun y => a.ne u v (Subtype.ext (w.guide.joined.mpr y))
  rw [Guide.outside,Matrix.of_apply,ite_eq_left p,slide_contact]

end

/-! Preservation in one executable iteration, including any number of simultaneous openings. There is no extra event at a release time. -/
theorem Frame.step (r : Frame d P α K x A z t D) (h : Separated d P K)
    (m : Timed d P α x) (w : Look A z P₀) :
    Frame d P α K x w.peel.hubs (hopBack z) (t+elapsed z) (TickMatrix w*D) := by
  have iso := r.isolated h m
  have q := actual_event w r.price r.linked r.contacts
  have y := actual_groups w r.price r.linked r.contacts iso
  have start := r.route
  have l := (q.still iso).1
  rw [r.source] at q
  have g := start.next q (slide_unit w.guide)
  have v := y.later (show t ≤ t+(elapsed z:ℤ) by omega)
  have o := peel_event w.peel v (transport (slide w.guide*D) K) ((slide w.guide*D) *ᵥ x) α
  have e : evalAt n (climb z).1.1.1.2 = w.price := w.priced
  conv at o => arg 2; rw [e]
  conv at o => arg 8; rw [e]
  constructor
  · rw [peel_price w,TickMatrix,Matrix.mul_assoc]
    exact g.next o (unfold_unit w.peel)
  · exact peel_linked w.peel v
  · have c := (actual_outside w y).trans (r.contacts.pull l)
    rw [transport_comp] at c
    have b := c.later (show t ≤ t+(elapsed z:ℤ) by omega)
    have n' := b.pull (v.late (unfold_internal w.peel.coeff))
    rw [transport_comp] at n'
    rw [TickMatrix,Matrix.mul_assoc]
    exact (peel_across w.peel v).trans n'
  · rw [TickMatrix,← Matrix.mulVec_mulVec,← r.source,← Matrix.mulVec_mulVec,
      slide_vector,unfold_ray]
    rfl
  · exact peel_time z r.price

end

end NR53.Repair
