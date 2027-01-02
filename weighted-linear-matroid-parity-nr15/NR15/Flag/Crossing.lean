import NR15.Flag.SluicePriced
/-! Chronological composition for the two directions of the flag
pass. The histories are logical witnesses for the fast numerical
evaluator, and are never enumerated by the algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

abbrev Claim (F : Type) := Mem F → Prop
def beginAt {X : Type} (e : Bool) (a b : X) : X := if e then b else a
def hold (S : Set ℕ) (G H : Mem F) := ∀ i, i ∉ S → G i = H i
def Step (z : Rotor.Frame F) (l : ℕ) (back : Bool) (G H : Mem F) :=
  Rotor.works z l back (beginAt back G H) (beginAt back H G)

def Journey (d : Mem (Event F)) (o n : ℕ) (c : Bool) (l : ℕ) (back : Bool)
    (G H : Mem F) :=
  ∃ W : ℕ → Mem F, W 0 = G ∧ W n = H ∧ ∀ i < n,
    Step (reel (d (o+i)) c) l back (W i) (W (i+1))

def Pass (d : Mem (Event F)) (o n : ℕ) (c : Bool) (l : ℕ) (back : Bool)
    (S : Set ℕ) (P Q : Claim F) :=
  ∀ G, beginAt back P Q G → ∃ H, beginAt back Q P H ∧
    hold S G H ∧ Journey d o n c l back (beginAt back G H) (beginAt back H G)

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}

theorem Journey.join (a : Journey d o n c l back G H)
    (b : Journey d (o+n) m c l back H M) :
    Journey d o (n+m) c l back G M := by
  obtain ⟨X,rfl,k,f⟩ := a
  obtain ⟨Y,j,rfl,g⟩ := b
  let Z := fun i => if i ≤ n then X i else Y (i-n)
  have u (i : ℕ) (h : i ≤ n) : Z i = X i := ite_eq_left h
  have v (i : ℕ) : Z (n+i) = Y i := by
    by_cases h : i = 0
    · subst i
      exact (u _ le_rfl).trans (k.trans j.symm)
    simp only [Z,ite_eq_right (show ¬n+i ≤ n by omega),Nat.add_sub_cancel_left]
  refine ⟨Z,u _ (Nat.zero_le _),v _,?_⟩
  intro i h
  by_cases w : i < n
  · rw [u i w.le,u _ w]
    exact f i w
  have e : i = n+(i-n) := by omega
  generalize z₀ : i-n = z at *
  rw [e,v,add_assoc n z 1,v,← add_assoc]
  exact g z (by omega)

theorem Pass.empty : Pass d o 0 c l back ∅ P P := by
  intro G h
  refine ⟨G,h,fun _ _ => rfl,?_⟩
  exact ⟨fun _ => beginAt back G G,rfl,rfl,fun i z => (Nat.not_lt_zero i z).elim⟩

theorem Pass.one (y : ∀ G, beginAt back P Q G → ∃ H, beginAt back Q P H ∧
    hold S G H ∧ Rotor.works (reel (d o) c) l back G H) :
    Pass d o 1 c l back S P Q := by
  intro G h
  obtain ⟨H,w,f,r⟩ := y G h
  refine ⟨H,w,f,fun i => if i=0 then beginAt back G H else beginAt back H G,?_,?_,?_⟩
  · exact ite_eq_left rfl
  · exact ite_eq_right (by decide)
  intro i z
  obtain rfl : i=0 := by omega
  cases back <;> exact r

end NR15.Flag.Aux.Crossing

