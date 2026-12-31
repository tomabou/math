import NR53.Tap

/-! The scalar events and the mathematical limits are equivalent at
every selected site. Halving is exact by coherence of the dual. -/
set_option autoImplicit false
namespace NR53.Bundle
section
open Forest Cleared Finset
variable {F : Type} [Field F] [DecidableEq F] (x : Bundle F)
  {L : Mat F x.r x.p} {w : Fin x.p → ℤ} {J : Selection x.p}
  {G : Locations x.m x.e x.v} (d : Describes x.m x.2.2 G)
  (s : Compact L w J x.a x.d) (pos : 0 < x.b) {k : Fin x.v}
  (hk : k ∈ Cleared.pick G (tailSet x.b x.h))

omit [Field F] [DecidableEq F] in
theorem delay_private (k : Fin x.v) (j : Fin x.h) (pos : 0 < x.b) :
    x.delay k.val (x.e+j.val) =
    ((0-x.d.price (x.head pos k)-x.d.price (Fin.natAdd x.b j))/2).toNat := by
  rw [delay,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  rfl

include d s pos hk

theorem to_limit {i : ℕ} (hi : i < x.e+x.h) (a : x.event k.val i) :
    0 < x.delay k.val i ∧ Limit x.a (Compact.charges x.h w) G x.d k (x.delay k.val i) := by
  by_cases l : i < x.e
  · rw [event,ite_eq_left l] at a
    have q := (d.branch k ⟨i,l⟩).mp a
    rw [delay,ite_eq_left l]
    exact ⟨d.fits.positive _ _ q,Or.inl ⟨_,q,rfl⟩⟩
  let j : Fin x.h := ⟨i-x.e,by omega⟩
  have eq : i = x.e+j.val := (Nat.add_sub_of_le (not_lt.mp l)).symm
  rw [eq] at a ⊢
  obtain ⟨u,v,nz⟩ := (x.event_private d pos k j).mp a
  have z : minor2 x.a (Fin.natAdd x.p j) (x.head pos k) (Fin.natAdd x.b j) ≠ 0 :=
    by rwa [s.neat.required_minor]
  obtain ⟨n,hn,r⟩ := s.cleared.half d.fits s.coherent (Compact.even w) hk u v z
  rw [delay_private _ _ _ pos]
  rw [Extra.pay_last] at r
  refine ⟨by omega,Or.inr ⟨_,_,_,u,v,z,?_⟩⟩
  rw [Compact.charges,Extra.pay_last]; omega

theorem from_limit {n : ℕ} (q : Limit x.a (Compact.charges x.h w) G x.d k n) :
    ∃ i < x.e+x.h, x.event k.val i ∧ x.delay k.val i = n := by
  rcases q with ⟨i,a,rfl⟩|⟨i,y,z,u,v,nz,e⟩
  · refine ⟨i.val,lt_of_lt_of_le i.isLt (Nat.le_add_right _ _),?_,?_⟩
    · rw [event,ite_eq_left i.isLt]; exact (d.branch k i).mpr a
    · rw [delay,ite_eq_left i.isLt]; rfl
  obtain ⟨j,rfl⟩ := tail_iff.mp (s.cleared.private_id hk u v nz)
  rw [Compact.charges,Extra.pay_last] at e
  refine ⟨x.e+j.val,Nat.add_lt_add_left j.isLt _,?_⟩
  rw [event_private _ d pos,delay_private _ _ _ pos]
  rcases s.neat.oriented j y z nz with ⟨rfl,t⟩|⟨rfl,t⟩
  · rw [x.head_eq d pos s.neat hk u v t]
    exact ⟨⟨u,v,t⟩,by unfold b; omega⟩
  · rw [x.head_eq d pos s.neat hk v u t]
    exact ⟨⟨v,u,t⟩,by unfold b; omega⟩

omit hk pos in
theorem round_spec (wide : 5*x.r < 2*x.h) :
    Round x.a (Compact.charges x.h w) G x.d (tailSet x.b x.h) x.vector := by
  have pos : 0 < x.b := by unfold b; omega
  obtain ⟨u,t⟩ := s.widths wide d.fits d.reduced (by rw [Bundle.d,live_count])
  suffices x.vector = u by rw [this]; exact t
  funext k
  have pick : x.picked k.val ↔ k ∈ Cleared.pick G (tailSet x.b x.h) := d.pick_iff k
  rw [vector,widths,tab_in _ _ k.isLt]
  split
  next a =>
    have hk := pick.mp a
    obtain ⟨i,hi,g,l⟩ := x.from_limit d s pos hk (t.event k hk)
    obtain ⟨z,le⟩ := largest_spec (x.event k.val) (fun i => 0-(x.delay k.val i:ℤ))
      (x.e+x.h) _ hi g
    have b := largest_bound (x.event k.val) (fun i => 0-(x.delay k.val i:ℤ)) (x.e+x.h)
    rw [stopAt,tab_in _ _ k.isLt]
    apply Nat.le_antisymm (by omega)
    exact t.least k _ (x.to_limit d s pos hk (by omega) z).2
  next a => exact (Nat.eq_zero_of_not_pos (fun l => a (pick.mpr ((t.active k).mp l)))).symm

end

/-! A table of one trigger index per site. Evaluate its scalar slack
once again at the selected index, then mask the inactive sites. -/
section
open Forest
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {T : I → ℝ} {n : I → ℕ} {x : I → Bundle F}

theorem fixed_b : Fixed F (fun x : Bundle F => x.b) := by
  have u := Fixed.var (F := F) (X := Bundle F)
  exact u.fst.fst.inc u.fst.snd.snd

theorem fixed_delay {a : X → Bundle F} {f : X → Mem ℕ} {k j : X → ℕ}
    (u : Fixed F a) (o : Fixed F f) (p : Fixed F k) (l : Fixed F j) :
    Fixed F (fun y => if j y < (a y).e then (a y).2.2.2.2.2 (j y) else
      ((0-(a y).2.2.2.1 (f y (k y))-(a y).2.2.2.1 ((a y).b+(j y-(a y).e)))/2).toNat) := by
  have t := u.snd.snd
  have r := t.snd.fst
  have b := (u.seq fixed_b).inc (l.dec t.fst)
  exact Fixed.by_test (l.lt t.fst) (t.snd.snd.snd.get l)
    (((Fixed.int 0).minus (r.get (o.get p))).minus (r.get b)).half.clip

abbrev Trigger (F : Type) := Bundle F × Graph × Mem ℕ

theorem fixed_event :
    Fixed F (fun y : (Trigger F × ℕ) × ℕ =>
      let x := y.1.1.1
      let a := y.1.1.2.1
      let k := y.1.2
      let i := y.2
      let r := y.1.1.2.2 k
      if i < x.e then a.2.2.1 k i else
        decide (a.2.1 r = k) && decide (a.2.1 (x.b+(i-x.e)) = k) &&
          !(decide (x.2.1 r (2*(x.p+(i-x.e))) = 0))) := by
  have y := Fixed.var (F := F) (X := (Trigger F × ℕ) × ℕ)
  have u := y.fst.fst.fst
  have a := y.fst.fst.snd.fst.snd
  have p := y.fst.snd
  have r := y.fst.fst.snd.snd.get p
  have e := u.snd.snd.fst
  have j := y.snd.dec e
  have f := (a.fst.get r).eq p
  have g := (a.fst.get ((u.seq fixed_b).inc j)).eq p
  have z := ((u.snd.fst.get r).get ((Fixed.num 2).times (u.fst.snd.fst.inc j))).isZero
  exact Fixed.by_test (y.snd.lt e) ((a.snd.fst.get p).get y.snd) ((f.both g).both z.neg)

variable (q : Square n T) (pos : ∀ i, 0 < (x i).m) (lim : ∀ i, (x i).cap ≤ n i)
include q pos lim

omit q [Field F] [DecidableEq F] in
theorem dims (i : I) :
    (x i).m < n i ∧ (x i).v < n i ∧ (x i).e+1 < n i ∧
      (x i).e+(x i).h < n i ∧ (x i).b < n i := by
  have p := pos i
  have l := lim i
  have := count_le (x i).2.2
  unfold cap at l
  unfold e v b
  unfold m at *
  omega

theorem paid_net : Paid F x (fun i => (x i).net) T := by
  have p := Paid.input (F := F) (a := x) (T := T)
  exact ((fixed_m.paid x q.budget).pair p.snd.snd).seq
    (paid_graph q (fun i => (dims pos lim i).1) (fun i => (dims pos lim i).2.2.1))

theorem paid_widths : Paid F x (fun i => (x i).widths) T := by
  have h := q.budget
  have p := Paid.input (F := F) (a := x) (T := T)
  have d := dims pos lim
  have v := fun i => (d i).2.1
  have l := fun i => q.line i (v i).le
  have g := paid_net q pos lim
  have b := fixed_b.paid x h
  have pk : Paid F x (fun i => (x i).picked) T :=
    (g.pair ((fixed_m.paid x h).pair (b.pair p.snd.snd.fst))).seq
      (Graph.paid_pick q v (fun i => (d i).1) (fun i => Nat.lt_of_succ_lt (d i).2.2.1))
  have y := Fixed.var (F := F) (X := ((Graph × ℕ) × ℕ) × ℕ)
  have a := (y.fst.fst.fst.snd.fst.get y.snd).eq y.fst.snd
  have o : Paid F x (fun i => (x i).nozzle) T :=
    (g.pair b).seq (Fixed.left.fst.tableMax Fixed.right a (.int 0) _ h
      (fun i => q.rect i (v i).le (d i).2.2.2.2))
  have u := Fixed.var (F := F) (X := Trigger F)
  have z := Fixed.var (F := F) (X := (Trigger F × ℕ) × ℕ)
  have key := (Fixed.int 0).minus (fixed_delay z.fst.fst.fst z.fst.fst.snd.snd
    z.fst.snd z.snd).asInt
  have c := u.fst.snd.snd.fst.inc u.fst.fst.snd.snd
  have st : Paid F x (fun i => (x i).stopAt) T :=
    (p.pair (g.pair o)).seq (u.snd.fst.fst.tableMax c fixed_event key _ h
      (fun i => q.rect i (v i).le (d i).2.2.2.1))
  have j := Fixed.var (F := F)
    (X := ((ℕ × Trigger F × Mem Bool × Mem ℕ) × ℕ))
  have r := j.fst.snd
  have cell := (r.snd.fst.get j.snd).branch
    (fixed_delay r.fst.fst r.fst.snd.snd j.snd (r.snd.snd.get j.snd)) (.num 0)
  exact (g.fst.pair ((p.pair (g.pair o)).pair (pk.pair st))).seq
    (Fixed.left.payTab (.num 0) cell _ h l)

end

end NR53.Bundle
