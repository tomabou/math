import NR53.PreferredScan
import NR53.NormalizeRow
import NR53.SteerCost

/-! Retain a nonzero hub in the unique old part with a row. Resolve the remaining choices by hub priority, then by axis index. Normalize the row at the resulting representative to remove dependence on discovery order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}

def rawNorm (z : MapData F) (i : ℕ) :=
  if i = markAt z i then (1:F) else factorAt z i

def seenRow (z : MapData F) := bucket z.1.2.1 (fun _ => true) z.1.1.2

def fitPin (z : MapData F) (seen : Mem ℕ) (i : ℕ) :=
  wideAt z i && decide (z.1.2.1 i = i) && !(decide (seen i = 0)) && !(decide (rawNorm z i = 0))

def rowVotes (z : MapData F) := bucket (markAt z) (fitPin z (seenRow z)) z.1.1.1

def supportedAt (z : MapData F) (i : ℕ) :=
  wideAt z i && !decide (rawNorm z i = 0)

def atHub (z : MapData F) (i : ℕ) :=
  supportedAt z i && decide (z.1.2.1 i = i)

def hubVotes (z : MapData F) := bucket (markAt z) (atHub z) z.1.1.1
def allVotes (z : MapData F) := bucket (markAt z) (supportedAt z) z.1.1.1

def winner (r h a : Mem ℕ) (k : ℕ) :=
  if r k = 0 then if h k = 0 then a k else h k else r k

def votes (z : MapData F) :=
  tab 0 z.1.1.1 (winner (rowVotes z) (hubVotes z) (allVotes z))

def elected (f : Mem ℕ) (i : ℕ) := if f i = 0 then i else f i-1

def pinCard (z : MapData F) (f : Mem ℕ) (h : ℕ) : Card F :=
  ((if wideAt z h then elected f (markAt z h) else h,if rateAt z h = 0 then 0 else 1,wideAt z h),0,0,0)

def chosenNorm (z : MapData F) (f : Mem ℕ) (i : ℕ) :=
  if wideAt z i then rawNorm z i / rawNorm z (elected f (markAt z i)) else 0

def reselect (z : MapData F) : MapData F :=
  ((z.1.1,z.1.2.1,z.1.2.2.1,tab 0 z.1.1.1 (chosenNorm z (votes z))),
   ((fun _ => (false,0,0)),fun _ => 0,tab (zeroCard 0) z.1.1.1 (pinCard z (votes z))))

def guided (x : Data F) := reselect (steer x)

def Sticky (g : Guide E) (m : ℕ) :=
  ∀ k, E.full k → (∃ i : Fin n, R.ofAxis i = k ∧ i.val < m) →
    (∀ i : Fin n, E.together k (R.ofAxis i) → i.val < m → R.ofAxis i = k) →
    E.row k (R.hub k) ≠ 0 → g.pin k = R.hub k

theorem Shows.norm (s : Shows z g) (i : Fin n) (t : E.full (R.ofAxis i)) :
    rawNorm z i.val = g.normLine (R.ofAxis i) i := by
  simp only [rawNorm,s.pin,s.value,Fin.val_inj]
  split
  next e =>
    exact (by simpa only [← e] using (show (1:F) = g.normLine (R.ofAxis i) (g.point i) from
      (g.at_norm t).symm))
  next e =>
    rw [Guide.coeff,ite_eq_left ⟨t,e⟩,Guide.point,Guide.normLine,Pi.smul_apply,smul_eq_mul,
      div_eq_mul_inv,mul_comm]

theorem seen_iff (d : InputOK R z.1) (k : H) :
    seenRow z (R.hub k).val ≠ 0 ↔ ∃ i : Fin n, R.ofAxis i = k ∧ i.val < z.1.1.2 := by
  unfold seenRow
  rcases bucket_good z.1.2.1 (fun _ => true) z.1.1.2 (R.hub k).val with ⟨u,v⟩|⟨j,l,_,e,t⟩
  · refine ⟨fun h => (h u).elim,?_⟩
    rintro ⟨i,b,m⟩
    exact (v i.val m rfl ((d.hub i).trans (by rw [b]))).elim
  have r : j < n := l.trans_le d.bound
  have g₀ : R.hub (R.ofAxis ⟨j,r⟩) = R.hub k := Fin.ext ((d.hub ⟨j,r⟩).symm.trans e)
  exact iff_of_true (t ▸ Nat.succ_ne_zero _)
    ⟨⟨j,r⟩,by simpa [R.own] using congrArg R.ofAxis g₀,l⟩

/-! Each vote comes from a nonzero coordinate at an old hub with at least one row in that old part. Its address is the current pivot. -/
namespace Shows
variable (s : Shows z g) (d : InputOK R z.1)

include s d

theorem ballot (i : Fin n) :
    fitPin z (seenRow z) i.val = true ↔ E.full (R.ofAxis i) ∧ R.hub (R.ofAxis i) = i ∧
      (∃ j : Fin n, R.ofAxis j = R.ofAxis i ∧ j.val < z.1.1.2) ∧ E.row (R.ofAxis i) i ≠ 0 := by
  simp only [fitPin,Bool.and_eq_true,s.full,d.hub,decide_eq_true_eq,Fin.val_inj,
    Bool.not_eq_true',decide_eq_false_iff_not,and_assoc]
  refine and_congr_right fun e => and_congr_right fun u => ?_
  rw [← seen_iff d (R.ofAxis i),u,s.norm i e]
  simp [Guide.normLine,g.atPin e]

theorem supported (i : Fin n) :
    supportedAt z i.val = true ↔ E.full (R.ofAxis i) ∧ E.row (R.ofAxis i) i ≠ 0 := by
  simp only [supportedAt,Bool.and_eq_true,s.full,Bool.not_eq_true',decide_eq_false_iff_not]
  exact and_congr_right fun e => by rw [s.norm i e];simp [Guide.normLine,g.atPin e]

theorem supported_hub (i : Fin n) :
    atHub z i.val = true ↔ (E.full (R.ofAxis i) ∧ E.row (R.ofAxis i) i ≠ 0) ∧
      R.hub (R.ofAxis i) = i := by
  simp only [atHub,Bool.and_eq_true,s.supported d,d.hub,decide_eq_true_eq,Fin.val_inj]

theorem options (k : H) (f : Mem Bool) :
    let V := bucket (markAt z) f z.1.1.1
    (V (g.pin k).val = 0 ∧ ∀ i : Fin n, f i.val = true → ¬E.together k (R.ofAxis i)) ∨
    ∃ i : Fin n, f i.val = true ∧ E.together k (R.ofAxis i) ∧ V (g.pin k).val = i.val+1 := by
  rcases bucket_good (markAt z) f z.1.1.1 (g.pin k).val with
    ⟨p,h⟩|⟨i,b,o,u,t⟩
  · exact .inl ⟨p,fun i v m => h _ (i.isLt.trans_eq d.length.symm) v
      ((s.pin i).trans (congrArg Fin.val (g.group.mpr (E.eqv.symm m))))⟩
  let j : Fin n := ⟨i,b.trans_eq d.length⟩
  have y : g.point j = g.pin k := Fin.ext ((s.pin j).symm.trans u)
  exact .inr ⟨j,o,g.group.mp y.symm,t⟩

theorem votes_at (k : H) :
    votes z (g.pin k).val = winner (rowVotes z) (hubVotes z) (allVotes z) (g.pin k).val := by
  exact tab_in _ _ ((g.pin k).isLt.trans_eq d.length.symm)

theorem when_full (k : H) (t : E.full k) :
    ∃ i : Fin n, votes z (g.pin k).val = i.val+1 ∧ E.together k (R.ofAxis i) ∧
      E.row k i ≠ 0 ∧ (E.row k (R.hub k) ≠ 0 → R.hub (R.ofAxis i) = i) ∧
      (rowVotes z (g.pin k).val ≠ 0 → fitPin z (seenRow z) i.val = true) := by
  rw [s.votes_at d,winner]
  rcases s.options d k (fitPin z (seenRow z)) with ⟨p,_⟩|⟨i,a,b,r⟩
  · change rowVotes z (g.pin k).val = 0 at p
    rw [ite_eq_left p]
    rcases s.options d k (atHub z) with ⟨q,h⟩|⟨i,a,b,r⟩
    · change hubVotes z (g.pin k).val = 0 at q
      rw [ite_eq_left q]
      have v : E.row k (R.hub k) = 0 := by
        by_contra y
        exact h (R.hub k) (by rw [s.supported_hub d,R.own];exact ⟨⟨t,y⟩,rfl⟩)
          (by rw [R.own];exact E.eqv.refl _)
      rcases s.options d k (supportedAt z) with ⟨_,u⟩|⟨i,a,b,r⟩
      · have l := E.atom (g.atPin t)
        exact (u (g.pin k) ((s.supported d _).mpr ⟨(E.same l).mp t,
          by rw [← E.agree l]; exact g.atPin t⟩) l).elim
      exact ⟨i,r,b,by rw [E.agree b]; exact ((s.supported d _).mp a).2,
        fun l => (l v).elim,fun l => (l p).elim⟩
    obtain ⟨⟨_,g₀⟩,l⟩ := (s.supported_hub d i).mp a
    change hubVotes z (g.pin k).val = i.val+1 at r
    rw [ite_eq_right (show hubVotes z (g.pin k).val ≠ 0 by rw [r];omega)]
    exact ⟨i,r,
      b,by rw [E.agree b];exact g₀,fun _ => l,fun u => (u p).elim⟩
  change rowVotes z (g.pin k).val = i.val+1 at r
  rw [ite_eq_right (show rowVotes z (g.pin k).val ≠ 0 by rw [r];omega)]
  obtain ⟨_,l,_,u⟩ := (s.ballot d _).mp a
  exact ⟨i,r,b,by rw [E.agree b];exact u,fun _ => l,fun _ => a⟩

end Shows

end NR53.Front
