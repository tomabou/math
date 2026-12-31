import Rank2.Forest.Branch

/-! All Boolean outcomes of a finite set of tests can be retained as
the control state of the algorithm, for a charge of one conditional
per outcome in addition to the tests themselves. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Branch
open Code Run

variable {I : Type} [DecidableEq I] {A B : Wire} {K : Type} [Field K] [DecidableEq K]
    {w v h b : ℕ} {x : A K} {g : Gauge K} {P : B K → Prop}
    {f : I → Bool} {t : I → Code A Flag} {k : (I → Bool) → Code A B}

def flags (t : I → Code A Flag) (k : (I → Bool) → Code A B) :
    List I → (I → Bool) → Code A B
  | [], a => k a
  | i::l, a => .cond (t i) (flags t k l (Function.update a i true))
    (flags t k l (Function.update a i false))

theorem flags_runs (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w h)
    (hk : Runs g (k f) x P v b) (l : List I) (a : I → Bool)
    (ha : ∀ i, i ∉ l → a i = f i) :
    Runs g (flags t k l a) x P (l.length*(w+1)+v) (max h b) := by
  induction l generalizing a with
  | nil =>
    have he : a = f := funext fun i => ha i (by simp)
    rw [flags,he]
    exact hk.weaken (Nat.le_add_left ..) (le_max_right ..)
  | cons i l ih =>
    have he : ∀ j, j ∉ l → Function.update a i (f i) j = f j := by
      intro j hj
      by_cases he : j = i
      · subst j; simp
      · rw [Function.update_of_ne he]
        exact ha j (by simp [he,hj])
    rw [flags,List.length_cons,Nat.succ_mul]
    exact (Runs.cond (f := fun c => flags t k l (Function.update a i c))
      (ht i) (ih _ he)).weaken (by omega) (by omega)

variable [Fintype I]

def all (t : I → Code A Flag) (k : (I → Bool) → Code A B) :=
  flags t k Finset.univ.toList (fun _ => false)

theorem all_runs (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w h)
    (hk : Runs g (k f) x P v b) :
    Runs g (all t k) x P (Fintype.card I*(w+1)+v) (max h b) := by
  simpa only [all,Finset.length_toList,Finset.card_univ] using
    flags_runs ht hk Finset.univ.toList (fun _ => false) (by simp)

theorem all_meets {y : B K}
    (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w h)
    (hk : Meets ((k f).run (height g) x) y v b) :
    Meets ((all t k).run (height g) x) y (Fintype.card I*(w+1)+v) (max h b) := by
  obtain ⟨_,he,rfl⟩ := all_runs (P := fun z => z = y) ht (k := k) ⟨y,hk,rfl⟩
  exact he

end Rank2.Forest.Branch
