import NR53.KeaRoom
import NR53.DeckPrepare
import NR53.KeaLayer

/-! Read the actual table dimensions, including the two extra gates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
section
open Matrix Finset Substitute Substitute.Pool
variable {F : Type} [Field F] {X Y : Pool F}
  {u n m N : ℕ} {s δ : ℝ}
variable {x : Deck} {W : Type} {J K : Type*} {T : J → ℝ}
  {R : J → Deck.Feed F W}

theorem survey (h : Shape m N (x.pool true F) (x.pool false F)) (w : x.1 ≤ N+2)
    (s : ℝ) (u : ℕ) :
    (∀ b, Deck.Limit x b (own s m N u)) ∧ (x.t true:ℝ)*x.t false ≤ own s m N u := by
  have a := h.pos
  have b := h.le
  have a₁ : 0 < N := a.trans_le b
  have a₂ : N ≤ m*N := Nat.le_mul_of_pos_left _ a
  have e : x.n false = x.n true := h.same
  have l : x.n true + x.n true ≤ 8*m := h.short
  have y : x.t true ≤ 8*m := h.rows
  have t : x.t false ≤ 8*N := h.cols
  constructor
  · intro i
    refine ⟨budget _ _ a b,small s u (by omega),small s u (by cases i <;> omega),?_⟩
    have v := Nat.mul_le_mul (show x.n i ≤ 4*m by cases i <;> omega)
      (show x.1+1 ≤ 4*N by omega)
    exact_mod_cast small s u (v.trans (show 4*m*(4*N) ≤ 136*(m*N) by nlinarith))
  exact_mod_cast small s u ((Nat.mul_le_mul y t).trans
    (show 8*m*(8*N) ≤ 136*(m*N) by nlinarith))

end

/-! Resolve every needed child address from the unique local tip, preserving promised correctness for every compatible child reply. -/
section
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels Pins
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {q : Stem F W J K} {goal : J ⊕ K → Return F → Prop}
variable {z : Accounts F J K} {i : J} {k : ℕ} {d : Mem F}

section

structure Network (q : Stem F W J K) (z : Accounts F J K) (goal : J ⊕ K → Return F → Prop) where
  layer : ∀ i, Layer q z goal i
  leaf : ∀ k, goal (.inr k) (z.tip k)

namespace Network
variable (u : Network q z goal)

def spec : q.Contract where
  claim := goal
  need i k d := ∃ a, ((u.layer i).tip a).val = k ∧ test (u.layer i).c a d
  accepts i k d y := ∀ a, ((u.layer i).tip a).val = k → test (u.layer i).c a d →
    returned (u.layer i).c a d y

theorem replies {g : ReplyFn F} (h : u.spec.Good i g) :
    Replies (u.layer i).c (u.layer i).tip g :=
  fun a w b => h _ w ⟨a,rfl,b⟩ a rfl b

def Edge (i : J) (k : ℕ) (d : Mem F) (t : J ⊕ K) :=
  q.input t = q.ask i k d ∧ q.rank t < (q.region i).mid ∧ z.reach t ≤ z.width i ∧
    z.base t ≤ q.price i k ∧ count (q.input t) = count (q.arg i) ∧
    ∀ y, goal t y → u.spec.accepts i k d y

theorem edge (m : u.spec.need i k d) : ∃ t, u.Edge i k d t := by
  obtain ⟨a,rfl,b⟩ := m
  obtain ⟨t,g,w,l,p,j,h⟩ := (u.layer i).step a d b
  refine ⟨t,g,w,l,p,j,fun y v c r _ => ?_⟩
  have e : c = a := (u.layer i).job.tip (Fin.ext r)
  subst c
  exact h y v

end Network

end

/-! Well-founded evaluation on the stated request height. The proof index never occurs in the runtime state. -/
namespace Network
variable (v : Network q z goal)
open scoped Classical

def next (i : J) (k : ℕ) (d : Mem F) (h : v.spec.need i k d) := (v.edge h).choose

theorem next_ok {i : J} {k : ℕ} {d : Mem F} (h : v.spec.need i k d) :
    v.Edge i k d (v.next i k d h) := (v.edge h).choose_spec

theorem smaller {i : J} {k : ℕ} {d : Mem F} (h : v.spec.need i k d) :
    q.rank (v.next i k d h) < q.rank (.inl i) := by
  have u := (q.region i).inner (n:=0) (Nat.zero_le _)
  apply lt_trans (v.next_ok h).2.1
  change _ < (q.region i).level
  omega

def evaluate (a : J ⊕ K) : Return F :=
  match a with
  | .inr i => z.tip i
  | .inl i => q.node i (fun k d =>
      if h : v.spec.need i k d then evaluate (v.next i k d h) else Pool.empty F noneChosen)
termination_by q.rank a
decreasing_by exact v.smaller _

def resolve (i : J) : ReplyFn F := fun k d =>
  if h : v.spec.need i k d then v.evaluate (v.next i k d h) else Pool.empty F noneChosen

theorem equation (i : J) : v.evaluate (.inl i) = q.node i (v.resolve i) := by
  rw [evaluate];rfl

theorem at_key {i : J} {k : ℕ} {d : Mem F} (h : v.spec.need i k d) :
    v.resolve i k d = v.evaluate (v.next i k d h) := by rw [resolve,dite_eq_left h]

/-! Correctness of each nested response and stability of the substitution matrices by induction on request height. -/
theorem accepts (i : J)
    (ih : ∀ a, q.rank a < q.rank (.inl i) → goal a (v.evaluate a)) :
    v.spec.Good i (v.resolve i) := by
  intro k d h
  rw [v.at_key h]
  exact (v.next_ok h).2.2.2.2.2 _ (ih _ (v.smaller h))

theorem valid (a : J ⊕ K) : goal a (v.evaluate a) := by
  induction a using (measure q.rank).wf.induction with
  | h a ih =>
    cases a with
    | inr k => rw [evaluate];exact v.leaf k
    | inl i =>
      have m := v.accepts i ih
      rw [equation]
      have b := (v.layer i).job.solve _ (v.replies m)
      exact b.2 _ (q.solved i _ b.1)

theorem correct (i : J) : v.spec.Good i (v.resolve i) :=
  v.accepts i (fun a _ => v.valid a)

theorem ready (i : J) : q.ready i (v.resolve i) := ((v.layer i).job.solve _ (v.replies (v.correct i))).1

theorem evaluated (i : J) : (q.plan v.resolve).val i = v.evaluate (.inl i) :=
  (q.exact v.resolve i).trans (v.equation i).symm

theorem claim (i : J) : goal (.inl i) ((q.plan v.resolve).val i) :=
  (v.evaluated i).symm ▸ v.valid (.inl i)

/-! A parent and each invoked child use the same identifier range and a nonincreasing width. -/
def parent (s : ℝ) (i : J) : Request (Labels.Raw F W) (Return F) :=
  ⟨q.arg i,(q.plan v.resolve).val i,(q.region i).level,
    z.time q s i ((q.plan v.resolve).val i)⟩

def terminalRequest (q : Stem F W J K) (z : Accounts F J K) (k : K) :
    Request (Labels.Raw F W) (Return F) :=
  ⟨q.terminal k,z.tip k,0,z.base (.inr k)⟩

def request (s : ℝ) := Sum.elim (v.parent s) (terminalRequest q z)

theorem fields (s : ℝ) (t : J ⊕ K) :
    (v.request s t).arg = q.input t ∧ (v.request s t).val = v.evaluate t ∧
    (v.request s t).height = q.rank t ∧
    (v.request s t).time = z.base t + stake s (z.reach t)
      (chosen (count (q.input t)) (v.request s t).val.2.2).card := by
  cases t with
  | inl i => exact ⟨rfl,v.evaluated i,rfl,rfl⟩
  | inr k =>
    refine ⟨rfl,?_,rfl,?_⟩
    · rw [evaluate];rfl
    · simp [request,terminalRequest,stake,Accounts.reach]

theorem edge_cost (a : 2 < s) {t : J ⊕ K} (b : v.Edge i k d t) :
    (v.request s t).time ≤ q.price i k +
      stake s (z.width i) (chosen (count (q.arg i)) (v.request s t).val.2.2).card := by
  rw [(v.fields s t).2.2.2,b.2.2.2.2.1]
  exact add_le_add b.2.2.2.1 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b.2.2.1) (unitFee_nn a)) (excess_nn ..))

/-! Each live call is routed by its actual address, with both components of its budget proved for the reply that was read. -/
theorem calls (a : 2 < s) (b : Bool) (c : (q.menu b v.resolve).batch.Call)
    (r : (q.menu b v.resolve).live c) :
    let L := q.menu b v.resolve
    ∃ t, let y := v.request s t
         y.arg = visit (L.askChild c) ∧ y.val = L.received c ∧
         y.height < (q.region c.i).mid ∧
         y.time ≤ L.price c.i c.j + (z.extra q a).leaf c := by
  let L := q.menu b v.resolve
  have m : v.spec.need c.i (q.key c.i b c.j) ((q.pool c.i b).pull c.j c.z) :=
    (v.layer c.i).job.live (b:=b) (k:=c.j) c.lt c.tested r
  let t := v.next _ _ _ m
  have l := v.next_ok m
  have h := v.fields s t
  have e : (v.request s t).val = L.received c := h.2.1.trans (v.at_key m).symm
  refine ⟨t,h.1.trans (l.1.trans ?_),e,h.2.2.1.trans_lt l.2.1,?_⟩
  · have j : c.j < (q.sheet c.i).n b := c.lt
    exact Prod.ext (Deck.target_at (q.dir c.i) j).symm rfl
  · rw [Accounts.extra,actual_stake a c r,← e]
    exact v.edge_cost a l

theorem driven (a : 2 < s) (b : Bool)
    (w : ∀ i, (q.pool i b).n ≤ (q.pool i b).t) :
    (q.menu b v.resolve).Driven (Set.range (v.request s))
      (fun i => (q.region i).mid) (z.extra q a) := by
  let L := q.menu b v.resolve
  let U := {c // L.live c}
  choose f h using fun c : U => v.calls a b c.val c.property
  have e := (Requests.frame_ok (q:=L) w).pull (fun c : U => c.val)
  refine ⟨fun c => v.request s (f c),fun c => ⟨⟨f c,rfl⟩,(h c).2.2⟩,?_,?_⟩
  · exact (fixed_visit.paid _ e).congr (fun c => (h c).1.symm)
  exact Paid.input.snd.congr (fun c => (h c).2.1)

/-! Scan each physical result slot and each individual identifier. Input masks and output collection are executed by the same code. -/
section
variable (a : 2 < s) (h : Costed q z s)

section

theorem available (i : J) (h : Costed q z s) : 1 ≤ z.localTime s i :=
  budget _ _ (h.lengths i).pos (h.lengths i).le

include h in
theorem feed :
    Paid F q.arg ((q.menu true v.resolve).input (q.menu false v.resolve)
      q.table q.size q.pin q.gate) (z.localTime s) := by
  apply h.prepare.seq
  exact Deck.paid_emit q.data (fun i => (survey (h.lengths i) (h.span i) _ _).1)
    (fun i => (survey (h.lengths i) (h.span i) _ _).2)

include h in
theorem readout :
    Paid F (fun i => (q.arg i,(q.plan v.resolve).ans i))
      (q.plan v.resolve).val (z.localTime s) := by
  let p := q.plan v.resolve
  have b : Budget (z.localTime s) := fun i => available i h
  have r := Paid.input (F:=F) (a:=fun i => (q.arg i,p.ans i)) (T:=z.localTime s)
  have f := v.feed h
  have o := (r.fst.fst.fst.snd.pair ((r.fst.seq f.fst.fst).pair r.snd.fst)).seq
    (paid_collect (fun i => count (q.arg i)) (fun i => (q.pool i true).n)
      (fun i => (p.ans i).1) b (fun i => (h.lengths i).mask (h.labels i) _ _))
  exact r.snd.snd.fst.pair (r.snd.snd.snd.pair o)

end

/-! W.11 paid locally. The sum includes the root allocation, any terminal charges, both physical passes, and the returned masks. -/
section

include h in
theorem account (i : J) :
    let L := q.menu true v.resolve
    let R := q.menu false v.resolve
    Batch.load s * z.localTime s i + (L.batch.sumFee i + R.batch.sumFee i) +
      L.reserve R q.table (z.extra q a) (z.extra q a) i ≤ (v.parent s i).time := by
  have f := (v.layer i).actual _ (v.replies (v.correct i)) _
    (q.solved i _ (v.ready i)) (s-1) (by linarith)
  have b : excess (s-1) (max (z.prepaid i) (z.degree i)) ≤
      excess (s-1) (z.prepaid i) + excess (s-1) (z.degree i) := by
    rcases le_total (z.prepaid i) (z.degree i) with l|l
    · rw [max_eq_right l]; exact le_add_of_nonneg_left (excess_nn ..)
    · rw [max_eq_left l]; exact le_add_of_nonneg_right (excess_nn ..)
  have y := distribute (m:=z.rows i) (N:=z.width i) a b f
  dsimp only
  rw [Accounts.extra,joint_stake,add_right_comm]
  refine (add_le_add_left y _).trans ?_
  rw [add_right_comm]
  exact add_le_add_left (h.total i) _

end

/-! The costed stages and all their real children form one closed recursive program. -/
section

include h a

theorem stage :
    (q.menu true v.resolve).Stage (q.menu false v.resolve) q.table q.size q.pin
      q.gate s (v.parent s) (fun i => (q.region i).mid) (z.localTime s) := by
  refine ⟨v.ready,v.feed h,v.readout h,?_,h.rank,?_⟩
  · intro i
    exact (h.lengths i).core a.le (h.degree i) (h.axes i)
  intro i
  exact (le_add_of_nonneg_right (Requests.reserve_nn _)).trans (v.account a h i)

theorem tree :
    ∃ f, (q.menu true v.resolve).MeasuredTree (q.menu false v.resolve) q.table q.size
      q.pin q.gate s (v.parent s) (fun i => (q.region i).mid) (z.localTime s)
      (terminalRequest q z) f (z.extra q a) (z.extra q a) := by
  obtain ⟨f,e,g,l⟩ := h.select
  exact ⟨f,v.stage a h,v.account a h,e,g,l,h.funded,h.tip,
    (Fixed.bit false).empty,(Fixed.bit false).empty,
    v.driven a true (fun i => (v.ready i).lt),
    v.driven a false (fun i => (v.ready i).rt)⟩

end

/-! W.11 with a time bound stated on the very mask computed by the program. The input depth is read and converted to fuel in the same execution. -/
section

include v h a in
theorem execute (prod : ProductSpec F s (fun n d => d ≤ n)) (w : Blank F W) :
    Paid F q.arg (q.plan v.resolve).val
      (fun i => z.time q s i ((q.plan v.resolve).val i)) := by
  obtain ⟨f,e⟩ := v.tree a h
  have b : Budget (fun i => (v.parent s i).time) :=
    fun i => e.budget prod a (.inl i)
  have x := Fixed.var (F:=F) (X:=Labels.Raw F W)
  have y := (x.fst.fst.fst.paid q.arg b).congr h.initial
  have k := y.thenFixed (fixed_fuel Fixed.var) b
  exact (Paid.input.pair k).seq (e.paid prod a
    (nameBlank w).mem (nameBlank w).mem (.mem .bit)
    ((nameBlank w).pair (.mem .nil)) valBlank
    (fun i : J => Sum.inl i) (fun i => fuel (q.region i).m)
    (fun i => (q.region i).depth))

include v in
theorem program {δ : ℝ} (p : 0 < δ) (e : Costed q z (9/4+δ)) (w : Blank F W) :
    ∃ (c : Code F (Labels.Raw F W) (Return F)) (C : ℕ), ∀ i, ∃! y : Return F × ℕ,
      Returns c (q.arg i) y.1 y.2 ∧ goal (.inl i) y.1 ∧
      (y.2:ℝ) ≤ C * z.time q (9/4+δ) i y.1 := by
  obtain ⟨c,C,b⟩ := v.execute (by linarith) e (square_product F δ p) w
  refine ⟨c,C,fun i => ⟨c.run _,⟨rfl,?_⟩,fun _ r => r.1.symm⟩⟩
  rw [(b i).1]
  exact ⟨v.claim i,(b i).2⟩

end

end

end Network

end

end NR53.Recovery.Upper
