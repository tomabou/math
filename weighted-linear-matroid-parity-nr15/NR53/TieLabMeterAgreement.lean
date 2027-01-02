import NR53.TieLabMeterBand

/-! The masks may disagree behind cuts after complete recovery. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock.Meter
section
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F]
  {k u N r p h j : ℕ} {δ : ℝ} {z : Request F}
  {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : NR53.Counts} {x y : List (Request F)} {K : Selection p}
variable {t i j₀ L z₀ : ℕ} {d : Bool} {sig : Ticket}
  {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}
open scoped Classical
open NR53.Branched.Rounds (bits bits_le bits_lt)
variable {T U : Selection r} {R : Selection p} {n i₀ : ℕ}

theorem agreed {V : Selection p}
    (v : SearchStep k u t A (markedCost c X.marks) X.dual X.marks (E ∩ V)
      X.chosen X.live K T z sig) (a : u^5 ≤ t)
    (h : X.valid A c)
    (f : Feasible A (markedCost c X.marks) X.dual R T) (vis : R ∩ V = K ∩ V) :
    Posted A c X R T (E ∩ V) u sig := by
  have alt := price_fixed (Feasible.exchange h v.out) f
  exact restored v a f.basis alt (window_inter vis _) h

/-! When the guard is false all marks and charges stay unchanged. -/
theorem Posted.no_watch (q : Posted A c X R T E u sig) (g : sig.2.1 = false) :
    returned X R T E u = Restarting.after X R T ∧
      receipt X R T E u = NR53.Counts.zero := by
  have a := q.mark
  rw [ite_eq_right (by simp [g])] at a
  change repair R X.marks E (u^8) = X.marks at a
  simp only [returned,receipt,Restarting.seen,Restarting.count,Restarting.after,
    a,sdiff_self,NR53.Counts.zero]
  exact ⟨trivial,rfl⟩

theorem Posted.clear (q : Posted A c X R T E u sig) (g : sig.2.2 = false) :
    Exhausted A (markedCost c (returned X R T E u).marks)
      (returned X R T E u).dual (returned X R T E u).chosen (returned X R T E u).live :=
  q.done g

end

/-! A common width keeps the same selected sites across interruptions. -/
section
open Finset Snapshot Locations
variable {F : Type} [Field F] {r p e v n i j d u : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {X Y Z : Snapshot r p e} {G : Locations r e v} {f : Fin v → ℕ} {k : Fin v}
  {ρ : Fin e → Fin e} {J K R : Selection p} {S T : Selection r}
  {L : Prices r e} {b l : NR53.Counts}

structure Common (G : Locations r e v) (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e)
    (f : Fin v → ℕ) : Prop where
  ready : X.Ready A c
  fits : G.Fits X.dual
  paths : G.Paths X.dual
  red : (G.nodes X.live).Reduced X.live.card
  limits : G.Maxima A (markedCost c X.marks) X.dual X.chosen X.live f
  regular : ¬ (G.nodes X.live).special X.live.card

def point (G : Locations r e v) (X : Snapshot r p e) (J : Selection p) (d : ℕ) :=
  { G.moved X (fun _ => d) with chosen := J }

def Allowed (G : Locations r e v) (S : Selection r) (f : Fin v → ℕ) (i : ℕ) :=
  ∀ k ∈ G.pick S, i ≤ f k

def chargeFor (G : Locations r e v) (S : Selection r) (d : ℕ) : NR53.Counts :=
  ⟨G.profit S (fun _ => d), S.card*d, 0, 0, 0⟩

theorem point_zero (G : Locations r e v) (X : Snapshot r p e) :
    point G X X.chosen 0 = X := by
  simp [point,Locations.moved,Locations.move,Locations.width,Locations.drop,Locations.toll]

theorem Allowed.lower (h : Allowed G S f j) (z : i ≤ j) :
    Allowed G S f i := fun k w => z.trans (h k w)

/-! An alternative basis of the same marked cost remains valid at every partial width. -/
section
variable (m : Common G A c X f) (basis : Completed A J X.live)
  (eq : NR53.cost (markedCost c X.marks) J = NR53.cost (markedCost c X.marks) X.chosen)

section

include m basis eq

theorem Common.rebase (a : Allowed G X.live f i) :
    Prepared A c (point G X J i) := by
  obtain ⟨leg,valid⟩ := m.limits.apply (u:=fun _ => i) m.fits m.ready.valid a
  have q : Tight A (markedCost c X.marks) (G.moved X (fun _ => i)).dual
      X.chosen X.live J X.live := by
    refine ⟨basis,Subset.refl _,?_⟩
    simp only [slack,potential,eq,sub_self]
  have d := card_le_card (moved_live G X.dual (G.width X.live (fun _ => i)))
  exact ⟨valid.exchange q,preserve m.paths m.ready.coherent leg,
    m.ready.nested.moved G _,(Nat.add_le_add_right d 1).trans m.ready.enough⟩

end

/-! Resume a width and charge only the newly advanced interval. -/
section

include m basis eq

theorem Common.advance (a : Allowed G X.live f (i+d)) :
    Action A c (point G X J i) (point G X J (i+d)) (chargeFor G X.live d) := by
  have g := (m.rebase basis eq a).valid
  refine Action.move d _ g rfl rfl rfl le_rfl ?_ ?_ (common_gain m.red m.regular d)
  · intro x _
    simp only [point,Locations.moved,Locations.width,Locations.move]
    split <;> omega
  obtain ⟨leg,_⟩ := m.limits.apply (u:=fun _ => i) m.fits m.ready.valid
    (a.lower (Nat.le_add_right i d))
  obtain ⟨leg',_⟩ := m.limits.apply (u:=fun _ => i+d) m.fits m.ready.valid a
  have h := gains m.red leg
  have l := gains m.red leg'
  have w : G.profit X.live (fun _ => i+d) =
      G.profit X.live (fun _ => i) + G.profit X.live (fun _ => d) := by
    simp [Locations.profit,mul_add,sum_add_distrib]
  rw [w,Nat.cast_add] at l
  simp only [point,Locations.moved]
  omega

end

end

/-! Resume an interrupted common displacement after any optimal basis exchange. -/
section
variable (m : Common G A c X f)

section

include m

theorem Common.equivalent (a : Allowed G X.live f i)
    (h : (point G X J i).valid A c) :
    NR53.cost (markedCost c X.marks) J = NR53.cost (markedCost c X.marks) X.chosen := by
  have g := (m.limits.apply (u:=fun _ => i) m.fits m.ready.valid a).2
  exact le_antisymm (Feasible.fixed h g.basis) (g.fixed h.basis)

theorem Common.segment (a : Allowed G X.live f (i+d))
    (h : (point G X J i).valid A c) :
    Prepared A c (point G X J (i+d)) ∧
      Prefix A c (point G X J i) (point G X J (i+d)) (chargeFor G X.live d) := by
  have eq := m.equivalent (a.lower (Nat.le_add_right i d)) h
  exact ⟨m.rebase h.basis eq a,
    by simpa only [NR53.Counts.append,NR53.Counts.zero,chargeFor,zero_add]
      using (Prefix.start h).more (m.advance h.basis eq a)⟩

end

/-! Initial common segment at a folded boundary. -/
section

include m

theorem Common.beginning (a : Allowed G X.live f d) :
    Prepared A c (point G X X.chosen d) ∧
      Prefix A c X (point G X X.chosen d) (chargeFor G X.live d) := by
  have q : Allowed G X.live f (0+d) := by simpa
  have r : (point G X X.chosen 0).valid A c := by rw [point_zero];exact m.ready.valid
  simpa only [zero_add,point_zero] using m.segment q r

theorem Common.positive :
    0 < X.live.card := m.red.active

end

end

/-! Rebuild the simple tree after an exhaustive exchange without billing a new move. -/
theorem normalize (h : Prepared A c Y)
    (done : Exhausted A (markedCost c Y.marks) Y.dual Y.chosen Y.live)
    (res : Y.dual.Respects Y.live ρ) (simple : (Y.dual.fold ρ).Simple Y.live) :
    let Z := Snapshot.settled Y Y.chosen Y.live (Y.dual.fold ρ)
    Z.Ready A c ∧ Prefix A c Y Z NR53.Counts.zero := by
  intro Z
  have v : Z.valid A c := res.feasible h.valid
  have s : Z.vertices ≤ Y.vertices :=
    (Nat.add_le_add_right (Prices.no_more Y.dual ρ) 1).trans h.enough
  have a : Action A c Y Z NR53.Counts.zero := by
    rw [show NR53.Counts.zero = ⟨0,Y.live.card * 0,0,0,0⟩ by simp [NR53.Counts.zero]]
    apply Action.move (X:=Y) (Y:=Z) 0 0 v rfl rfl rfl s
    · intro i _
      change Y.dual.price i - Y.dual.price i ≤ ((0:ℕ):ℤ)
      simp
    · simp [Z,Snapshot.settled,Prices.fold_total]
      exact sub_self _
    · simp
  exact ⟨⟨⟨v,res.coherent h.coherent,h.nested.folded ρ,le_rfl⟩,rfl,simple,
    Prices.fold_exhausted ρ done⟩,(Prefix.start h.valid).more a⟩

/-! An unsplit event on a common path, independent of the physical boundaries. -/
section
variable (m : Common G A c X f) (hk : k ∈ G.pick X.live)
    (a : Allowed G X.live f (f k))

include m hk a

theorem Common.endpoint :
    let D := (point G X X.chosen (f k)).dual
    D.live.card < X.dual.live.card ∨
      ¬ Exhausted A (markedCost c X.marks) D X.chosen X.live := by
  intro D
  obtain ⟨leg,h⟩ := m.limits.apply (u:=fun _ => f k) m.fits m.ready.valid a
  rcases m.limits.hit leg hk rfl with ⟨i,hi,zi⟩|⟨K,T,localMove,tie⟩
  · left
    apply card_lt_card
    refine ⟨moved_live G X.dual (G.width X.live (fun _ => f k)),fun b => ?_⟩
    have g := Prices.mem_live.mp (b (Prices.mem_live.mpr (m.fits.positive k i hi)))
    exact g.ne' zi
  exact Or.inr (fun e => h.exhausted_iff.mp e _ _ tie localMove.aug)

theorem Common.finished (sub : Z.live ⊆ X.live)
    (nodes : Z.vertices ≤ (point G X X.chosen (f k)).dual.live.card+1)
    (done : Z.live = X.live → Exhausted A (markedCost c X.marks)
      (point G X X.chosen (f k)).dual X.chosen X.live) :
    Z.todo < X.todo := by
  have edges := m.ready.exactCount
  have n := card_le_card sub
  unfold todo
  rcases m.endpoint hk a with l|h
  · omega
  have t := card_lt_card (show Z.live ⊂ X.live from
    ⟨sub,fun z => h (done (Subset.antisymm sub z))⟩)
  have bound : (point G X X.chosen (f k)).dual.live.card ≤ X.dual.live.card :=
    card_le_card (moved_live G X.dual _)
  omega

end

/-! Charge a completed stage despite intervening periods. -/
section
variable [DecidableEq F]

section
variable (m : Common G A c X f) (hk : k ∈ G.pick X.live)

include m hk

theorem Common.width_positive : 0 < f k := (m.limits k hk).pos

theorem Common.progress (full : Completed A K ∅)
    (area : X.live.card*f k ≤ b.area) (l : Z.todo < X.todo) :
    Progress u X Z b 1 :=
  full_stage m.ready m.positive full
    ((Nat.le_mul_of_pos_right _ (m.width_positive hk)).trans area) l

end

/-! After a final search use the old tree before simplifying. -/
section
variable {E : Selection p} {sig : Ticket}

theorem Posted.prepared (q : Posted A c X R T E u sig) (h : Prepared A c X) :
    Prepared A c (returned X R T E u) :=
  ⟨q.history.account.valid,h.coherent.restrict q.history.account.sub,h.nested,h.enough⟩

end

end

/-! An idle search certifies the endpoint even after changing the optimal basis. -/
section
open NR53.Interval
variable [DecidableEq F] {E : Selection p} {sig : Ticket} {z : Request F} {w t : ℕ}

theorem exhausted_on_idle (s : SearchStep w u t A c L R E J S K T z sig)
    (idle : ¬T.card < S.card) : Exhausted A c L J S := by
  have stop : sig.2.2 = false :=
    Bool.eq_false_iff.mpr (fun yes => idle (s.flags.retry.mp yes).1)
  exact fun _ _ eq => eq_of_subset_of_card_le eq.sub
    ((not_lt.mp idle).trans ((s.maximum stop).2 _ _ eq))

theorem Common.old_done (m : Common G A c X f)
    (a : Allowed G X.live f i) (h : (point G X J i).valid A c)
    (done : Exhausted A (markedCost c X.marks) (point G X J i).dual J X.live) :
    Exhausted A (markedCost c X.marks) (point G X J i).dual X.chosen X.live := by
  have q : Tight A (markedCost c X.marks) (point G X J i).dual J X.live X.chosen X.live := by
    refine ⟨m.ready.valid.basis,Subset.refl _,?_⟩
    simp only [slack,potential,m.equivalent a h,sub_self]
  exact fun _ _ w => done _ _ (q.trans w)

end

/-! No tight augmentation appears strictly before the common endpoint. -/
section
variable (m : Common G A c X f) (a : Allowed G X.live f (i+1))

include m a

theorem Common.earlier :
    Exhausted A (markedCost c X.marks) (point G X X.chosen i).dual X.chosen X.live := by
  obtain ⟨_,h⟩ := m.limits.apply (u:=fun _ => i) m.fits m.ready.valid
    (a.lower (Nat.le_succ i))
  obtain ⟨_,h'⟩ := m.limits.apply (u:=fun _ => i+1) m.fits m.ready.valid a
  apply h.exhausted_iff.mpr
  intro B U tie aug
  have z := tie.exactCost
  have later := h'.lower _ _ aug.2.1 aug.1
  have n := (G.move X.dual (G.width X.live (fun _ => i+1))).nonneg X.live U
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp aug.2.2
  rw [slack_two aug.2.1 ne eq] at z later
  apply m.ready.valid.exhausted_iff.mp m.ready.exhausted _ _ _ aug
  refine ⟨aug.1,aug.2.1,?_⟩
  simp only [Locations.width] at z later
  split_ifs at z later <;> omega

theorem Common.interior (h : (point G X J i).valid A c) :
    Exhausted A (markedCost c X.marks) (point G X J i).dual J X.live := by
  have q : Tight A (markedCost c X.marks) (point G X J i).dual X.chosen X.live J X.live := by
    refine ⟨h.basis,Subset.refl _,?_⟩
    simp only [slack,potential,m.equivalent (a.lower (Nat.le_succ i)) h,sub_self]
  exact fun _ _ w => m.earlier a _ _ (q.trans w)

end

/-! At an exhausted endpoint at least one positive branch disappears. -/
section
variable [DecidableEq F]

theorem Common.edge (m : Common G A c X f) (hk : k ∈ G.pick X.live)
    (a : Allowed G X.live f (f k)) (h : (point G X J (f k)).valid A c)
    (done : Exhausted A (markedCost c X.marks) (point G X J (f k)).dual J X.live) :
    ∃ i, 0 < X.dual.len i ∧ (point G X J (f k)).dual.len i = 0 := by
  obtain ⟨leg,y⟩ := m.limits.apply (u:=fun _ => f k) m.fits m.ready.valid a
  rcases m.limits.hit leg hk rfl with ⟨i,hi,zi⟩|⟨K,T,localMove,tie⟩
  · exact ⟨i,m.fits.positive _ i hi,zi⟩
  exact (y.exhausted_iff.mp (m.old_done a h done) _ _ tie localMove.aug).elim

end

end

end NR53.Branched.Rescan.Period.Stock.Meter
