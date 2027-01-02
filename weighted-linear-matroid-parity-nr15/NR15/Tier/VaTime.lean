import NR15.Tier.MarketPlant
import NR15.Tier.SliceSite
import NR15.Tier.FoldSurveyCost
/-! Local time in one physical star is the number of its own directory
operations already performed by the full sweep. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}

section
variable {g : Mem Bool}

def past (g : Mem Bool) (d : ℕ) := (enumerate g d).1

theorem past_step (g : Mem Bool) (d : ℕ) : past g (d+1) =
    if g d then past g d + 1 else past g d := by
  change (if g d then pushId d (enumerate g d) else enumerate g d).1 = _
  split <;> rfl

theorem past_mono (g : Mem Bool) : Monotone (past g) := by
  apply monotone_nat_of_le_succ
  intro d
  rw [past_step]
  split <;> omega

theorem past_hit (e : s < t) (u : g s = true) :
    past g s < (enumerate g t).1 ∧ (enumerate g t).2 (past g s) = s := by
  induction t,e using Nat.le_induction with
  | base =>
    change past g s < (if g s then pushId s (enumerate g s) else enumerate g s).1 ∧
      (if g s then pushId s (enumerate g s) else enumerate g s).2 _ = _
    rw [ite_eq_left u]
    exact ⟨Nat.lt_succ_self _,store_same ..⟩
  | succ t e ih =>
    change past g s < (if g t then pushId t (enumerate g t) else enumerate g t).1 ∧
      (if g t then pushId t (enumerate g t) else enumerate g t).2 _ = _
    split
    · exact ⟨Nat.lt_succ_of_lt ih.1,(store_other _ _ ih.1.ne).trans ih.2⟩
    exact ih

def invert (a : Ids) := plant 0 a.1 (fun _ => true) a.2 id

theorem invert_at {a : Ids} (u : NR53.Lists g t a) (e : s < a.1) :
    invert a (a.2 s) = s :=
  plant_at _ _ _ _ _ _ _ ⟨s,e,rfl,rfl⟩ (fun i k _ h => u.inject i k s e h)

theorem invert_time (e : s < t) (u : g s = true) :
    invert (enumerate g t) s = past g s := by
  obtain ⟨m,h⟩ := past_hit e u
  exact (congrArg (invert _) h).symm.trans (invert_at (enumerate_spec _ _) m)

end

def chosen (x : Hand F) (Q : Mem ℕ) (t : ℕ) := owns x (Q t)
def ticks (x : Hand F) (Q : Mem ℕ) := enumerate (chosen x Q) ((Deal.file x).1-1)
def localTime (x : Hand F) (X : Cabinet F) := past (chosen x (Wave.queue X))

def tracked (p : Level.Sound n X) (j : Fin n) (q : Fold.Slot X) :=
  currentPin n X (hub p q) = j

theorem endAt (a : Site x X ρ j f) :
    (Deal.file x).1 - 1 = (Level.directory X).1 := by
  rw [a.view.file]
  exact Nat.add_sub_cancel _ _

theorem keyAt (a : Site x X ρ j f) (p : Level.Sound n X) (q : Fold.Slot X) :
    chosen x (Wave.queue X) (Wave.time q) = true ↔ tracked p j q := by
  have e : Deal.board x = X := congrArg (fun y => y.2.1) a.view.file
  have h : q.val + 1 ≠ (Level.Print.file X).1 := (Nat.succ_lt_succ q.isLt).ne
  rw [chosen,Wave.queue_time,owns,a.view.file,decide_eq_false_iff_not.mpr h,
    Bool.false_or,decide_eq_true_eq,owner,e,a.root]
  change X.1.1.1.1.2.1 (hub p q).val = j.val ↔ _
  rw [p.own,Fin.val_inj]
  rfl

theorem localEnd (a : Site x X ρ j f) :
    localTime x X (Level.directory X).1 = (ticks x (Wave.queue X)).1 := by
  rw [ticks,endAt a]
  rfl

theorem stamp (a : Site x X ρ j f) (e : tracked p j q) :
    let t := ticks x (Wave.queue X)
    localTime x X (Wave.time q) < t.1 ∧ t.2 (localTime x X (Wave.time q)) = Wave.time q ∧
      invert t (Wave.time q) = localTime x X (Wave.time q) := by
  have b := (keyAt a p q).mpr e
  have h : Wave.time q < (Deal.file x).1 - 1 := (Wave.time_bound q).trans_eq (endAt a).symm
  exact ⟨(past_hit h b).1,(past_hit h b).2,invert_time h b⟩

end NR15.Tier.Deal.Mini
