import NR53.KeaProgram

/-! The base amount is one logarithmic scan of the rectangle. The nonlinear term is charged only to the extra selected children. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Matrix Finset Substitute Substitute.Pool
variable {F : Type} [Field F] {X Y : Pool F}
  {u n m N : ℕ} {s δ : ℝ}

structure Slender (m N : ℕ) (X Y : Pool F) : Prop where
  pos : 0 < m
  le : m ≤ N
  same : Y.n = X.n
  short : X.n+X.n ≤ 8*m
  rows : X.t ≤ 8*N
  rectangle : X.t*Y.t ≤ 64*(m*N)
  cols : Y.t ≤ 8*N
theorem Slender.core (h : Slender m N X Y) (p : 2 ≤ s) (v : X.n ≤ u+1) (t : n ≤ N) :
    (X.t:ℝ)*Y.t + WideChoice.tariff s X.n X.t + WideChoice.tariff s Y.n Y.t +
      Pool.work s X Y n ≤ factor s * amount (s-1) m N u := by
  have b := h.le
  have d := h.rows
  have l := h.short
  have a := h.pos
  have ht : X.t*Y.t ≤ 64*(m*N) := h.rectangle
  have q : n*(X.n+X.n) ≤ 8*(m*N) := (Nat.mul_le_mul t l).trans (by nlinarith)
  have r : (X.t:ℝ)*Y.t ≤ 64*((m:ℝ)*N) := by exact_mod_cast ht
  have j : (n:ℝ)*((X.n+X.n:ℕ):ℝ) ≤ 8*((m:ℝ)*N) := by exact_mod_cast q
  have z : ((X.n+X.n:ℕ):ℝ)^s ≤ 8*(6:ℝ)^(s-1) * amount (s-1) m N u := by
    rw [← linear_total (by linarith : 1 ≤ s),mul_comm]
    simpa using scale a (show 0 ≤ s-1 by linarith) v (show X.n+X.n ≤ 8*N by omega)
  have a₁ := plain (by linarith : 1 ≤ s) a v (show X.t ≤ 8*N by omega)
  have a₂ := plain (by linarith : 1 ≤ s) a v h.cols
  rw [Pool.work,h.same,factor]
  linarith only [a₁,a₂,r,j,z,enough (s-1) m N u]

/-! Allow for the Boolean mask over all original and virtual identifiers, as well as every occupied row and column. -/
theorem Slender.mask (h : Slender m N X Y) (c : n ≤ N) (s : ℝ) (u : ℕ) :
    (n:ℝ)*((X.n:ℝ)+1) ≤ own s m N u := by
  have p := h.pos
  have q := h.short
  have r : n*(X.n+1) ≤ 136*(m*N) :=
    (Nat.mul_le_mul c (show X.n+1 ≤ 9*m by omega)).trans
      (by nlinarith [Nat.zero_le (m*N)])
  exact_mod_cast small s u r

section
open Matrix Finset Substitute Substitute.Pool
variable {F : Type} [Field F] {X Y : Pool F}
  {u n m N : ℕ} {s δ : ℝ}
variable {x : Deck} {W : Type} {J K : Type*} {T : J → ℝ}
  {R : J → Deck.Feed F W}

theorem light_survey (h : Slender m N (x.pool true F) (x.pool false F)) (w : x.1 ≤ N+2)
    (s : ℝ) (u : ℕ) :
    (∀ b, Deck.Limit x b (own s m N u)) ∧ (x.t true:ℝ)*x.t false ≤ own s m N u := by
  have a := h.pos
  have b := h.le
  have a₁ : 0 < N := a.trans_le b
  have a₂ : N ≤ m*N := Nat.le_mul_of_pos_left _ a
  have e : x.n false = x.n true := h.same
  have l : x.n true + x.n true ≤ 8*m := h.short
  have y : x.t true ≤ 8*N := h.rows
  have t : x.t false ≤ 8*N := h.cols
  constructor
  · intro i
    refine ⟨budget _ _ a b,small s u (by omega),small s u (by cases i <;> omega),?_⟩
    have v := Nat.mul_le_mul (show x.n i ≤ 4*m by cases i <;> omega)
      (show x.1+1 ≤ 4*N by omega)
    exact_mod_cast small s u (v.trans (show 4*m*(4*N) ≤ 136*(m*N) by nlinarith))
  exact_mod_cast small s u (h.rectangle.trans (show 64*(m*N) ≤ 136*(m*N) by omega))

end

/-! Resolve every needed child address from the unique local tip, preserving promised correctness for every compatible child reply. -/
section
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels Pins
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {q : Stem F W J K} {goal : J ⊕ K → Return F → Prop}
variable {z : Accounts F J K} {i : J} {k : ℕ} {d : Mem F}
structure Allocated (q : Stem F W J K) (z : Accounts F J K) (s : ℝ) : Prop where
  prepare : Paid F q.arg q.data (z.localTime s)
  tip : Paid F q.terminal z.tip (fun k => z.base (.inr k))
  funded : Budget (fun k => z.base (.inr k))
  select : ∃ f : Labels.Raw F W → Bool, Fixed F f ∧
    (∀ i, f (q.arg i) = true) ∧ ∀ k, f (q.terminal k) = false
  lengths : ∀ i, Slender (z.rows i) (z.width i) (q.pool i true) (q.pool i false)
  labels : ∀ i, count (q.arg i) ≤ z.width i
  span : ∀ i, (q.sheet i).1 ≤ z.width i+2
  axes : ∀ i, q.size i ≤ z.width i
  rank : ∀ i, (q.region i).mid + 1 + Nat.clog 2 (q.pool i true).n < (q.region i).level
  degree : ∀ i, (q.pool i true).n ≤ max (z.prepaid i) (z.degree i) + 1
  total : ∀ i, z.staticBill s i + (slots q i true + slots q i false) ≤ z.base (.inl i)
  initial : ∀ i, Labels.initial (q.arg i) = (q.region i).m

namespace Network
variable (v : Network q z goal)
/-! Scan each physical result slot and each individual identifier. Input masks and output collection are executed by the same code. -/
section
variable (a : 2 < s) (h : Allocated q z s)

section

theorem light_available (i : J) (h : Allocated q z s) : 1 ≤ z.localTime s i :=
  budget _ _ (h.lengths i).pos (h.lengths i).le

include h in
theorem light_feed :
    Paid F q.arg ((q.menu true v.resolve).input (q.menu false v.resolve)
      q.table q.size q.pin q.gate) (z.localTime s) := by
  apply h.prepare.seq
  exact Deck.paid_emit q.data (fun i => (light_survey (h.lengths i) (h.span i) _ _).1)
    (fun i => (light_survey (h.lengths i) (h.span i) _ _).2)

include h in
theorem light_readout :
    Paid F (fun i => (q.arg i,(q.plan v.resolve).ans i))
      (q.plan v.resolve).val (z.localTime s) := by
  let p := q.plan v.resolve
  have b : Budget (z.localTime s) := fun i => light_available i h
  have r := Paid.input (F:=F) (a:=fun i => (q.arg i,p.ans i)) (T:=z.localTime s)
  have f := v.light_feed h
  have o := (r.fst.fst.fst.snd.pair ((r.fst.seq f.fst.fst).pair r.snd.fst)).seq
    (paid_collect (fun i => count (q.arg i)) (fun i => (q.pool i true).n)
      (fun i => (p.ans i).1) b (fun i => (h.lengths i).mask (h.labels i) _ _))
  exact r.snd.snd.fst.pair (r.snd.snd.snd.pair o)

end

/-! W.11 paid locally. The sum includes the root allocation, any terminal charges, both physical passes, and the returned masks. -/
section

include h in
theorem light_account (i : J) :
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

/-! The costed stages and all their real children form one closed recursive light_program. -/
section

include h a

theorem light_stage :
    (q.menu true v.resolve).Stage (q.menu false v.resolve) q.table q.size q.pin
      q.gate s (v.parent s) (fun i => (q.region i).mid) (z.localTime s) := by
  refine ⟨v.ready,v.light_feed h,v.light_readout h,?_,h.rank,?_⟩
  · intro i
    exact (h.lengths i).core a.le (h.degree i) (h.axes i)
  intro i
  exact (le_add_of_nonneg_right (Requests.reserve_nn _)).trans (v.light_account a h i)

theorem light_tree :
    ∃ f, (q.menu true v.resolve).MeasuredTree (q.menu false v.resolve) q.table q.size
      q.pin q.gate s (v.parent s) (fun i => (q.region i).mid) (z.localTime s)
      (terminalRequest q z) f (z.extra q a) (z.extra q a) := by
  obtain ⟨f,e,g,l⟩ := h.select
  exact ⟨f,v.light_stage a h,v.light_account a h,e,g,l,h.funded,h.tip,
    (Fixed.bit false).empty,(Fixed.bit false).empty,
    v.driven a true (fun i => (v.ready i).lt),
    v.driven a false (fun i => (v.ready i).rt)⟩

end

/-! W.11 with a time bound stated on the very mask computed by the light_program. The input depth is read and converted to fuel in the same execution. -/
section

include v h a in
theorem light_execute (prod : ProductSpec F s (fun n d => d ≤ n)) (w : Blank F W) :
    Paid F q.arg (q.plan v.resolve).val
      (fun i => z.time q s i ((q.plan v.resolve).val i)) := by
  obtain ⟨f,e⟩ := v.light_tree a h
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
theorem light_program {δ : ℝ} (p : 0 < δ) (e : Allocated q z (9/4+δ)) (w : Blank F W) :
    ∃ (c : Code F (Labels.Raw F W) (Return F)) (C : ℕ), ∀ i, ∃! y : Return F × ℕ,
      Returns c (q.arg i) y.1 y.2 ∧ goal (.inl i) y.1 ∧
      (y.2:ℝ) ≤ C * z.time q (9/4+δ) i y.1 := by
  obtain ⟨c,C,b⟩ := v.light_execute (by linarith) e (square_product F δ p) w
  refine ⟨c,C,fun i => ⟨c.run _,⟨rfl,?_⟩,fun _ r => r.1.symm⟩⟩
  rw [(b i).1]
  exact ⟨v.claim i,(b i).2⟩

end

end

end Network

end

end NR53.Recovery.Upper

