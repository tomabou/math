import NR53.HIShortest
import NR53.PaidSplit

/-! Late phase. Ordinary one-augmentation routine with a failure bit,
a shortest-length certificate and no cutoff. The entry consists of
the current basis and its chart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Shortest
open NR53 NR53.Ordinary NR53.Ordinary.Route Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Ordinary.State F} {n r : ℕ} {y : Answer}

def length (x : Ordinary.State F) (y : Answer) :=
  distance (pairsAt x.1 x.2) (pairsAt x.1 y)

def units (x : Ordinary.State F) (y : Answer) :=
  (unitsAt x.1 x.2 \ unitsAt x.1 y).card

def success (x : Ordinary.State F) := ((HI.first F).run x).1 ≤ x.1.rows
instance (x : Ordinary.State F) : Decidable (success x) :=
  inferInstanceAs (Decidable (((HI.first F).run x).1 ≤ x.1.rows))
def ask (x : Ordinary.State F) := (decide (success x),((HI.first F).run x).2)

structure Result (x : Ordinary.State F) (z : Bool × Answer) : Prop where
  exits : Exit x.1 x.2 0 z.2
  single : z.1 = true → Len.Gain x (length x z.2) z.2
  lower : Len.Floor x (length x z.2)
  failure : z.1 = false → z.2 = x.2 ∧ Best x

theorem result (a : Valid x) (b : 0 < x.1.rows) : Result x (ask x) := by
  let z := (HI.first F).run x
  have u : Len.Report x x.1.rows z := (HI.first F).ok x a b
  by_cases h : z.1 ≤ x.1.rows
  · have e := u.hit h
    have v := e.1.gain a
    have l : length x z.2 = z.1 := e.2
    change Result x (decide (z.1 ≤ x.1.rows),z.2)
    rw [decide_eq_true h]
    refine ⟨⟨e.1.1,e.1.2.1,Or.inr (Nat.zero_le _),?_,?_⟩,?_,?_,by simp⟩
    · exact (Nat.le_succ _).trans_eq v.symm
    · intro f
      exact ((Nat.succ_ne_self _) (v.symm.trans f)).elim
    · exact fun _ => ⟨e.1,rfl⟩
    · exact l.symm ▸ u.lower
  · have t := lt_of_not_ge h
    change Result x (decide (z.1 ≤ x.1.rows),z.2)
    rw [decide_eq_false h,u.miss t]
    have g := u.complete a le_rfl t
    refine ⟨⟨a,Subset.rfl,Or.inl g,le_rfl,fun _ => rfl⟩,by simp,?_,fun _ => ⟨rfl,g⟩⟩
    intro K T v
    simp [length,distance_self]

variable {z : Bool × Answer}

theorem Result.removed (v : Result x z) :
    units x z.2 = if z.1 then 2 else 0 := by
  by_cases h : z.1 = true
  · rw [ite_eq_left h]
    exact (v.single h).1.2.2
  rw [ite_eq_right h,(v.failure (Bool.eq_false_iff.mpr h)).1]
  simp [units]

theorem Result.gained (v : Result x z) (u : Valid x) :
    (pairsAt x.1 z.2).card = (pairsAt x.1 x.2).card + if z.1 then 1 else 0 := by
  by_cases h : z.1 = true
  · rw [ite_eq_left h]
    exact (v.single h).1.gain u
  rw [ite_eq_right h,(v.failure (Bool.eq_false_iff.mpr h)).1,add_zero]

theorem Result.impossible (v : Result x z) (u : Valid x) :
    z.1 = false ↔ Best x := by
  refine ⟨fun h => (v.failure h).2,fun h => ?_⟩
  by_contra! ne
  have a := v.gained u
  rw [ite_eq_left (Bool.eq_true_of_not_eq_false ne)] at a
  have t : (pairsAt x.1 z.2).card ≤ (pairsAt x.1 x.2).card := h _ (Completed.free v.exits.valid)
  exact (Nat.not_succ_le_self _) (a ▸ t)


theorem paid_ask (x : I → Ordinary.State F) (v : ∀ i, Valid (x i))
    (u : ∀ i, 0 < (x i).1.rows) :
    Paid F (fun i => entry (x i)) (fun i => ask (x i))
      (fun i => HI.runTime (x i).1) := by
  have a := HI.paid_first x v u
  have c := (HI.load_bound x).budget
  have g := Fixed.var (F:=F) (X:=(ℕ × Answer) × Ordinary.State F)
  have b := g.fst.fst.atMost g.snd.fst.fst.fst
  exact (a.pair Paid.input.fst).seq ((b.pair g.fst.snd).paid _ c)

def rate (n r : ℕ) : ℝ := ((r*n*logFactor (11*n):ℕ):ℝ)

theorem price (b : 0 < x.1.rows) (u : x.1.rows ≤ r) (p : x.1.pairs ≤ n) (q : r ≤ n) :
    HI.runTime x.1 ≤ 8 * rate n r := by
  have d : HI.span x.1.pairs x.1.rows (HI.room x.1) ≤ 11*n := by
    unfold HI.span HI.room
    omega
  have l : HI.levels x.1 ≤ logFactor (11*n) := logFactor_mono d
  have a : (x.1.rows+1) ≤ 2*r := by omega
  have z : spanSize x.1 + 1 ≤ 4*n := by unfold spanSize; omega
  have h : HI.prepTime x.1 ≤ 8 * (r*n*logFactor (11*n)) := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul a z) l).trans_eq (by ring)
  unfold rate HI.runTime
  exact_mod_cast h

theorem paid_rate (x : I → Ordinary.State F) (n r : I → ℕ)
    (v : ∀ i, Valid (x i)) (u : ∀ i, 0 < (x i).1.rows)
    (a : ∀ i, (x i).1.rows ≤ r i) (p : ∀ i, (x i).1.pairs ≤ n i)
    (q : ∀ i, r i ≤ n i) :
    Paid F (fun i => entry (x i)) (fun i => ask (x i))
      (fun i => 8 * rate (n i) (r i)) :=
  (paid_ask x v u).mono (fun i => price (u i) (a i) (p i) (q i))

end NR15.Flag.Shortest

