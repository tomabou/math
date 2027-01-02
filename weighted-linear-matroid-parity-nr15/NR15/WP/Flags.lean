import NR15.WP.Sweep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

abbrev Flags (F : Type) := (Mem (Ref F) × Mem ℕ) × Mem ℕ
def cleanFlags (F : Type) [Field F] : Flags F := ((fun _ => none F, fun _ => 0),fun _ => 0)

def raiseFlag (a : Action F) (k n : ℕ) (m : Flags F) : Flags F :=
  if a.1 then ((store m.1.1 k a.2.2,store m.1.2 k (n+1)),m.2) else
    (m.1,store m.2 a.2.1 (n+1))

def flagsFor (s : ℕ → ℕ) : List (Action F) → Flags F
  | [] => cleanFlags F
  | a::l => raiseFlag a (s a.2.1) l.length (flagsFor s l)

variable {L : List (Action F)}

theorem flags_time (L : List (Action F)) (s : ℕ → ℕ) (i : ℕ) :
    (flagsFor s L).1.2 i ≤ L.length ∧ (flagsFor s L).2 i ≤ L.length := by
  induction L with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a l ih =>
    simp only [flagsFor,raiseFlag,List.length_cons]
    split <;> simp only [store] <;> split_ifs <;> omega

theorem flags_target (s : ℕ → ℕ) (L : List (Action F)) (k : ℕ) :
    (flagsFor s L).1.1 k = target s L k := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases t : a.1
    · simpa [flagsFor,raiseFlag,target,t] using ih
    simp [flagsFor,raiseFlag,t,target,store,ih,eq_comm (a:=k) (b:=s a.2.1)]

theorem flags_mark (s : ℕ → ℕ) (L : List (Action F)) (i : ℕ) :
    (flagsFor s L).1.2 (s i) < (flagsFor s L).2 i ↔ marked s L i = true := by
  induction L with
  | nil => simp [flagsFor,cleanFlags,marked]
  | cons a l ih =>
    cases t : a.1
    · by_cases e : i = a.2.1
      · rw [flagsFor,raiseFlag,ite_eq_right (by simp [t])]
        simp [marked,t,e,show (flagsFor s l).1.2 (s a.2.1) < l.length+1 from
          Nat.lt_succ_of_le (flags_time l s _).1]
      simpa [flagsFor,raiseFlag,t,marked,Ne.symm e,store_other _ _ e] using ih
    by_cases e : s i = s a.2.1
    · have n := (flags_time l s i).2
      simp [flagsFor,raiseFlag,t,marked,e]; omega
    simpa [flagsFor,raiseFlag,t,marked,Ne.symm e,store_other _ _ e] using ih

end Atlas
end NR15.WP
