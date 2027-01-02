import NR53.Flow

/-! P.1.2. Nonterminal sweeps reduce the logarithmic potential,
including when the number of remaining private axes does not change. -/
set_option autoImplicit false
namespace NR53.Bundle
section
open Forest CrossInverse Phase
variable {F : Type} [Field F] [DecidableEq F] (x : Bundle F)
  {L : Mat F x.r x.p} {w : Fin x.p → ℤ} {J : Selection x.p}
  (s : Compact L w J x.a x.d) (pos : 0 < x.r)

def level := depth (x.d.live.card+1)

include s pos

omit [DecidableEq F] in
theorem exists_net : ∃ G, Describes x.m x.2.2 G := by
  have := s.basis.2
  exact graph_spec _ _ s.nest s.weak.odd s.simple
    (by unfold m; omega) (by unfold m; omega)

theorem moved_sheet (wide : 5*x.r < 2*x.h) : Sheet L w J x.moved.a x.moved.d := by
  obtain ⟨G,d⟩ := x.exists_net s pos
  rw [x.moved_spec d]
  exact s.moved d.fits d.paths (x.round_spec d s wide)

theorem decrease (wide : 5*x.r < 2*x.h) :
    x.moved.k ≤ x.h ∧ Compact L w J x.moved.sweep.a x.moved.sweep.d ∧
      x.moved.sweep.level < x.level := by
  have t := x.moved_sheet s pos wide
  obtain ⟨a,c⟩ := x.moved.sweep_spec t
  refine ⟨a,c,?_⟩
  obtain ⟨G,d⟩ := x.exists_net s pos
  obtain ⟨f,g,q,b,u⟩ := x.moved.labels t.neat (t.neat.located t.weak)
  obtain ⟨r,h⟩ := x.moved.check q b u
  rw [x.moved_spec d] at q r h
  have k := s.progress wide d.fits d.paths d.reduced
    (by rw [Bundle.d,live_count]) (x.round_spec d s wide) q r h
  unfold level
  rw [x.moved.rerouted b u,x.moved_spec d]
  exact k.2.2

omit s pos

abbrev Slot (F : Type) := ℕ × Grid F × TreeData
def slot : Slot F := (x.h,x.2)
def put (y : Slot F) : Bundle F := ((x.r,x.p,y.1),y.2)
def step := if 5*x.r < 2*x.h then x.moved.sweep.slot else x.slot

def trail : ℕ → Slot F := scan x.slot (fun _ y => (x.put y).step)
def atTime (i : ℕ) := x.put (x.trail i)

include s pos

theorem step_spec :
    (x.put x.step).h ≤ x.h ∧ (x.put x.step).e = x.e ∧
      Compact L w J (x.put x.step).a (x.put x.step).d ∧
      (5*x.r < 2*(x.put x.step).h → (x.put x.step).level < x.level) := by
  by_cases wide : 5*x.r < 2*x.h
  · rw [show x.step = x.moved.sweep.slot by simp [step,wide]]
    obtain ⟨a,b,c⟩ := x.decrease s pos wide
    exact ⟨a,rfl,b,fun _ => c⟩
  · rw [show x.step = x.slot by simp [step,wide]]
    exact ⟨le_rfl,rfl,s,fun t => (wide t).elim⟩

theorem trail_spec (i : ℕ) :
    (x.atTime i).h ≤ x.h ∧ (x.atTime i).e = x.e ∧
      Compact L w J (x.atTime i).a (x.atTime i).d ∧
      (5*x.r < 2*(x.atTime i).h → (x.atTime i).level + i ≤ x.level) := by
  induction i with
  | zero => exact ⟨le_rfl,rfl,s,fun _ => le_rfl⟩
  | succ i ih =>
    obtain ⟨b,d,c,u⟩ := ih
    let y := x.atTime i
    obtain ⟨l,e,h,p⟩ := y.step_spec c pos
    have eq : x.atTime (i+1) = y.put y.step := rfl
    refine ⟨l.trans b,e.trans d,h,fun t => ?_⟩
    rw [eq] at t ⊢
    have a := p t
    have k := u (show 5*x.r < 2*y.h by omega)
    change y.level + i ≤ x.level at k
    omega

end

/-! Uniform cost of a compression sweep, including the branch for
an already short certificate. The stored number of edge slots stays
constant even as the number of positive lengths decreases. -/
section
open Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {x : I → Bundle F} {s : ℝ}

section

def Stable (x : Bundle F) : Prop :=
  0 < x.r ∧ ∃ L : Mat F x.r x.p, ∃ w J, Compact L w J x.a x.d

def Prepared (x : Bundle F) : Prop :=
  0 < x.r ∧ ∃ L : Mat F x.r x.p, ∃ w J, Sheet L w J x.a x.d

omit [DecidableEq F] in
theorem Stable.ready {x : Bundle F} (h : x.Stable) : x.Prepared := by
  obtain ⟨l,L,w,J,t⟩ := h
  exact ⟨l,L,w,J,t.toSheet⟩

omit [DecidableEq F] in
theorem Prepared.fit {x : Bundle F} (h : x.Prepared) : 0 < x.m ∧ x.m ≤ x.t := by
  obtain ⟨l,L,w,J,t⟩ := h
  have := t.basis.2
  have p := Finset.card_le_univ J
  rw [Fintype.card_fin] at p
  unfold m Bundle.t; omega

theorem Prepared.after {x : Bundle F} (h : x.Prepared) :
    x.k ≤ x.h ∧ x.sweep.Stable := by
  obtain ⟨l,L,w,J,t⟩ := h
  obtain ⟨a,b⟩ := x.sweep_spec t
  exact ⟨a,l,L,w,J,b⟩

theorem Stable.moved {x : Bundle F} (h : x.Stable) (wide : 5*x.r < 2*x.h) :
    x.moved.Prepared := by
  obtain ⟨l,L,w,J,t⟩ := h
  exact ⟨l,L,w,J,x.moved_sheet t l wide⟩

theorem Stable.history {x : Bundle F} (h : x.Stable) (i : ℕ) :
    (x.atTime i).Stable ∧ (x.atTime i).h ≤ x.h ∧ (x.atTime i).e = x.e := by
  obtain ⟨l,L,w,J,t⟩ := h
  obtain ⟨a,b,c,_⟩ := x.trail_spec t l i
  exact ⟨⟨l,L,w,J,c⟩,a,b⟩

omit [Field F] [DecidableEq F] in
theorem rate_le {x y : Bundle F} (hs : 2 ≤ s)
    (r : y.r = x.r) (p : y.p = x.p) (e : y.e = x.e) (h : y.h ≤ x.h) :
    rate s y ≤ rate s x := by
  unfold Bundle.e at e
  have a : y.cap ≤ x.cap := by unfold cap m; omega
  have b : y.span ≤ x.span := by unfold span t; omega
  exact (wide_mono a hs).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr b) (by positivity))

theorem fixed_slot : Fixed F (fun x : Bundle F => x.slot) := by
  have u := Fixed.var (F := F) (X := Bundle F)
  exact u.fst.snd.snd.pair u.snd

theorem fixed_put : Fixed F (fun x : Bundle F × Slot F => x.1.put x.2) := by
  have u := Fixed.var (F := F) (X := Bundle F × Slot F)
  exact (u.fst.fst.fst.pair (u.fst.fst.snd.fst.pair u.snd.fst)).pair u.snd.snd

variable (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)

omit [DecidableEq F] in
theorem square_rate (hs : 2 < s) (a : ∀ i, (x i).Prepared) :
    Square (fun i => (x i).cap) (fun i => rate s (x i)) := by
  refine ⟨fun i => Nat.succ_pos _,fun i => ?_⟩
  have b := (a i).fit.2
  exact (rate_box (x i) hs.le le_rfl
    (show (x i).cap ≤ (x i).span by unfold cap span; omega)).2.2

include P hs
theorem paid_prepared (a : ∀ i, (x i).Prepared) :
    Paid F x (fun i => (x i).sweep) (fun i => rate s (x i)) :=
  paid_sweep ⟨P,hs,fun i => (a i).fit.1,fun i => (a i).fit.2⟩
    (fun i => (a i).after.1)

theorem paid_step (a : ∀ i, (x i).Stable) :
    Paid F x (fun i => (x i).step) (fun i => rate s (x i)) := by
  have q := square_rate hs (fun i => (a i).ready)
  have u := Fixed.var (F := F) (X := Bundle F)
  have test := ((Fixed.num 5).times u.fst.fst).lt ((Fixed.num 2).times u.fst.snd.snd)
  let D := {i // decide (5*(x i).r < 2*(x i).h) = true}
  let f := fun i : D => i.val
  have p := (paid_moved q (fun i => (a i).ready.fit.1) (fun _ => le_rfl)).pull f
  have h : ∀ i : D, (x (f i)).moved.Prepared :=
    fun i => (a _).moved (of_decide_eq_true i.property)
  have left := (p.seq (paid_prepared P hs h)).thenFixed fixed_slot (q.budget.pull f)
  have right := (fixed_slot.paid x q.budget).pull
    (fun i : {i // decide (5*(x i).r < 2*(x i).h) = false} => i.val)
  apply (Paid.choose q.budget (test.paid x q.budget) (b := fun i => (x i).moved.sweep.slot)
    (d := fun i => (x i).slot) left right).congr
  intro i; simp [step,r,Bundle.h]; rfl

end

/-! Complete costed compression from a coherent, exact sheet. All
bounds refer to dimensions of the input sheet, before shortening. -/
section

def rounds (x : Bundle F) : ℕ := 289*logFactor x.m
def trim (x : Bundle F) := x.atTime x.rounds
def compress (x : Bundle F) := x.sweep.trim

theorem trim_spec (x : Bundle F)
    {L : Mat F x.r x.p} {w : Fin x.p → ℤ} {J : Selection x.p}
    (s : Compact L w J x.a x.d) (pos : 0 < x.r) :
    x.trim.h ≤ x.h ∧ x.trim.e = x.e ∧ Compact L w J x.trim.a x.trim.d ∧
      2*x.trim.h ≤ 5*x.r := by
  obtain ⟨a,b,t,h⟩ := x.trail_spec s pos x.rounds
  refine ⟨a,b,t,le_of_not_gt (fun u => ?_)⟩
  have l := h u
  have r : x.level ≤ 288*logFactor x.m := depth_bound (s.height pos)
  have := logFactor_pos x.m
  unfold rounds at l
  omega

theorem compress_spec (x : Bundle F)
    {L : Mat F x.r x.p} {w : Fin x.p → ℤ} {J : Selection x.p}
    (s : Sheet L w J x.a x.d) (pos : 0 < x.r) :
    x.compress.h ≤ x.h ∧ x.compress.e = x.e ∧
      Compact L w J x.compress.a x.compress.d ∧ Stamp L w J x.compress.a x.compress.d := by
  obtain ⟨a,b⟩ := x.sweep_spec s
  obtain ⟨c,d,g,m⟩ := x.sweep.trim_spec b pos
  exact ⟨c.trans a,d,g,g.stamp m⟩

noncomputable def fullRate (s : ℝ) (x : Bundle F) := rate s x * (logFactor x.m:ℝ)

variable (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
include P hs
theorem paid_trim (a : ∀ i, (x i).Stable) :
    Paid F x (fun i => (x i).trim) (fun i => fullRate s (x i)) := by
  let n := fun i => (x i).rounds
  let U := fun i => rate s (x i)
  let T := fun i => fullRate s (x i)
  have b : Budget U := (square_rate hs (fun i => (a i).ready)).budget
  have l : Budget (fun i => (logFactor (x i).m:ℝ)) := Budget.of_nat (fun _ => logFactor_pos _)
  have h : Budget T := b.mul l
  have ln := (fixed_m.asInt.paid x h).seq (paid_log F (fun i => (x i).m) h
    (fun i => le_mul_of_one_le_left (l.nonneg i) (b i)))
  have count : Paid F x n T := ln.thenFixed ((Fixed.num 289).times Fixed.var) h
  let state := fun i => (x i).trail
  have u : Paid F x (fun i => state i (n i)) T := by
    apply Paid.loop (s := state) h b 289 _ count (fixed_slot.paid x h)
    · let y := fun j : Tick n => (x j.1).atTime j.2.val
      have g := fun j : Tick n => (a j.1).history j.2.val
      have cost : Paid F y (fun j => (y j).step) (fun j => U j.1) :=
        (paid_step P hs (x := y) (fun j => (g j).1)).mono
          (fun j => rate_le hs.le rfl rfl (g j).2.2 (g j).2.1)
      have v := Fixed.var (F := F) (X := (Bundle F × ℕ) × Slot F)
      exact ((v.fst.fst.pair v.snd).seq fixed_put |>.paid _ (b.pull (fun j : Tick n => j.1))).seq cost
    · intro i
      dsimp only [n,U,T,rounds,fullRate]; push_cast; exact le_of_eq (by ring)
  exact (Paid.input.pair u).thenFixed fixed_put h

theorem paid_compress (a : ∀ i, (x i).Prepared) :
    Paid F x (fun i => (x i).compress) (fun i => fullRate s (x i)) := by
  have y := fun i => (a i).after
  have b := (square_rate hs a).budget
  have l : Budget (fun i => (logFactor (x i).m:ℝ)) := Budget.of_nat (fun _ => logFactor_pos _)
  have r := (square_rate hs (fun i => (y i).2.ready)).budget
  exact ((paid_prepared P hs a).mono (U := fun i => fullRate s (x i))
    (fun i => le_mul_of_one_le_right (b.nonneg i) (l i))).seq
    ((paid_trim P hs (fun i => (y i).2)).mono (fun i => by
      have q : (x i).sweep.h ≤ (x i).h := (y i).1
      have p : (x i).sweep.m ≤ (x i).m := by
        change (x i).r+(x i).sweep.h+(x i).sweep.h ≤ _
        unfold m; omega
      exact mul_le_mul (rate_le hs.le rfl rfl rfl q)
        (Nat.cast_le.mpr (logFactor_mono p)) (by positivity) (b.nonneg i)))

end

end

end NR53.Bundle
