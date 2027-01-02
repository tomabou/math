import NR15.Flag.WarmSchedule
import NR15.Flag.VesselFinal
import NR15.Flag.CapeBacks
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier.Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K i j k l n o r₀ : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ r u z : Slot x}
    {a : Fin N} {c d : Bool}
namespace Flock

def ticket (p : Level.Sound N x) (q : Slot x) :=
  roomAt (extentCount x) (rank p q) q.val
def count (K : ℕ) (x : Cabinet F) := Zone.step K * extentCount x
def reached (p : Level.Sound N x) (q : Slot x) (n : ℕ) :=
  root p q ∧ ticket p q < n

def present (a : Data F × ℕ) := a.2 % a.1.1.1.2.1
def valid (a : Data F × ℕ) :=
  a.1.2.2.1 (present a) &&
    decide (roomAt a.1.1.1.2.1 (a.1.1.2 (present a)) (present a) = a.2)

theorem wired :
    Fixed F (fun x : Data F × ℕ => (valid x,present x)) := by circuit

theorem main (p : Level.Sound N x) (q : Slot x) :
    present (index x,ticket p q) = q.val := by
  change (rank p q*extentCount x + q.val) % extentCount x = q.val
  rw [Nat.add_comm,Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt q.isLt

theorem bounded (p : Level.Sound N x) (q : Slot x) (g : N ≤ K) :
    ticket p q < count K x := by
  have e := ahead (l:=0) (rank_small g p q) q.isLt
  rw [roomAt,roomAt,Nat.add_zero] at e
  exact e

theorem launch (p : Level.Sound N x) (i : ℕ) (v : i < count K x) :
    valid (index x,i) = true ↔ ∃ q, root p q ∧ ticket p q = i := by
  have h : 0 < extentCount x := Nat.pos_of_ne_zero (fun z => by rw [count,z,mul_zero] at v;omega)
  let q : Slot x := ⟨present (index x,i),Nat.mod_lt _ h⟩
  change ((index x).2.2.1 q.val && decide (roomAt (extentCount x)
    ((index x).1.2 q.val) q.val = i)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,index_root p,index_level p]
  constructor
  · exact fun u => ⟨q,u⟩
  rintro ⟨r,t,e⟩
  have m : q = r := Fin.ext ((congrArg (fun n => present (index x,n)) e.symm).trans (main p r))
  rw [m]
  exact ⟨t,e⟩

theorem ticket_inj (p : Level.Sound N x) : Function.Injective (ticket p) :=
  fun q r e => Fin.ext ((main p q).symm.trans
    ((congrArg (fun n => present (index x,n)) e).trans (main p r)))

theorem lower (e : rank p r < rank p q) : ticket p r < ticket p q := ahead e r.isLt

theorem first (e : ticket p r < ticket p q) :
    rank p r < rank p q ∨ rank p r = rank p q ∧ r.val < q.val := by
  rcases lt_trichotomy (rank p r) (rank p q) with t|t|t
  · exact .inl t
  · unfold ticket roomAt at e
    rw [t] at e
    exact .inr ⟨t,Nat.lt_of_add_lt_add_left e⟩
  exact (e.not_ge (lower t).le).elim

theorem order (r₁ : root p r) (q₂ : root p q)
    (b : a ∈ Body p r) (u : a ∈ Body p q) (t : ticket p r < ticket p q) :
    rank p r < rank p q := by
  rcases first t with e|⟨e,m⟩
  · exact e
  have y := (branches u b r₁ e.symm).antisymm (branches b u q₂ e)
  exact (m.ne (congrArg Fin.val y)).elim

theorem above (b : a ∈ Body p r) (u : a ∈ Body p q)
    (e : rank p r < rank p q) : Torch.Above p q r := by
  apply Torch.Above.at_axis u b
  by_contra! y
  exact e.not_ge (within_rank (Torch.Above.at_axis b u y.le).2)

theorem earlier (r₁ : root p r) (q₂ : root p q) (b : a ∈ Body p r)
    (u : under p q q₀) (m : a ∈ Body p q₀) (t : ticket p r < ticket p q) :
    rank p r < rank p q₀ ∧ Torch.Above p q₀ r ∧ q₀ ≠ r := by
  have y := (order r₁ q₂ b (u.2.2 m) t).trans_eq u.2.1
  exact ⟨y,above b m y,fun h => y.ne (congrArg _ h.symm)⟩

theorem blocked (q₂ : root p q) (u : under p q q₀)
    (b : a ∈ Body p q₀ \ Fold.Core p q₀) (r₁ : reached p r (ticket p q)) :
    a ∉ Body p r := by
  intro h
  obtain ⟨_,w,n⟩ := earlier r₁.1 q₂ h u (mem_sdiff.mp b).1 r₁.2
  exact (mem_sdiff.mp b).2 ((w.trim n).2 h)

theorem tiny (q₂ : root p q) (u : under p q q₀)
    {b : Fin N} (c : b ∈ Fold.Children p q₀)
    (z : ¬IndexStack.wide b (Level.cell x (Fold.bot q₀+1) b))
    (f : a ∈ Level.cell x (Fold.bot q₀+1) b)
    (r₁ : reached p r (ticket p q)) : a ∉ Body p r := by
  intro h
  obtain ⟨i,m⟩ := (mem_filter.mp c).2
  obtain ⟨v,g⟩ := mem_filter.mp m
  have t : a ∈ Fold.Core p q₀ :=
    Fold.in_core.mpr (Fold.within p (Fold.in_core.mp v) g (Nat.le_succ _) f)
  obtain ⟨_,w,n⟩ := earlier r₁.1 q₂ h u (Fold.shrink _ _ t) r₁.2
  exact z (lift_wide (Fold.wide le_rfl (Fold.depth p r)) (Fold.in_body.mp (Fold.home p r))
    (Fold.within p f (Fold.in_body.mp h) (w.trim n).1) b)

theorem parent (c : Child p q r) (d : Child p u r) : q = u := by
  have h := Fold.home p r
  have v : Fold.bot q = Fold.bot u := Nat.succ.inj (c.1.symm.trans d.1)
  rcases le_total (Fold.top q) (Fold.top u) with e|e
  · exact Fold.same_slot (c.sub h) (d.sub h) e ((Fold.depth p _).trans_eq v.symm)
  exact (Fold.same_slot (d.sub h) (c.sub h) e ((Fold.depth p _).trans_eq v)).symm

theorem branch (u : Child p q₀ r) (e : rank p r < rank p q₀) : root p r := by
  rintro ⟨z,g⟩
  have y := parent u g.1
  exact e.ne (g.2.symm.trans (congrArg _ y.symm))

theorem direct (q₂ : root p q) (u : under p q q₀) (c : Child p q₀ r)
    (e : rank p r < rank p q) (b : a ∈ Body p r)
    (v : reached p z (ticket p q)) (h : a ∈ Body p z) : ticket p z ≤ ticket p r := by
  by_contra! g
  have hj := order (branch c (e.trans_eq u.2.1)) v.1 b h g
  obtain ⟨_,w,n⟩ := earlier v.1 q₂ h u (c.sub b) v.2
  exact Fold.Wave.child_gap c b (w.passed n)
    ((above b h hj).passed (fun t => hj.ne (congrArg _ t.symm))) h

theorem ready_future (q₂ : root p q) (r₁ : root p r) (u : under p q q₀)
    (g : ticket p r < ticket p q) (b : a ∈ Body p r) (h : a ∈ Torch.region p q₀ d)
    (t : Torch.needed p q₀ d q₁ c) : Torch.future p r (late r) q₁ c := by
  obtain ⟨e,v,m⟩ := earlier r₁ q₂ b u (Torch.subset p q₀ d h) g
  refine ⟨t.1.trans v,.inl ?_⟩
  rintro rfl
  exact e.not_ge (within_rank t.1.2)

end Flock
end NR15.Flag.Aux.Ridge
