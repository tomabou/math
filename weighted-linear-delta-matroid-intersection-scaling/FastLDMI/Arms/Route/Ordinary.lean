import FastLDMI.Arms.Route.Winner

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K]
    {B : Mat (Axes T I) K} {l r : T} {live t : Finset T}
    {a b : Finset I} {s u : Finset (I ⊕ I)}

open Blocking MM
noncomputable section

variable {tt : Axis T} {ii : Axis I} {Z : List (Pair I)}
    {n m k b' : ℕ} {D : Splitter (Pair I) K}

/-! # The ordinary terminal task with cap one

The shortest uncolored search chooses two terminals. A firstTask topological
survey and the local flag circuits then maximize inclusion of the ordinary
mask while preserving precisely those two terminals.
-/

open Scaling
variable [DecidableEq K]

abbrev Factory (I K : Type) := Mat (Pair I) K → Splitter (Pair I) K

inductive Claim (tt : Axis T) (ii : Axis I) (B : Mat (Axes T I) K)
    (D : Splitter (Pair I) K) : Option (HI.Victory T I) → Finset T × Finset I → ℕ → Prop
  | miss : Claim tt ii B D none ((blank tt).value,(blank ii).value)
      ((blank tt).cost+(blank ii).cost+steps [.read,.jump,.read,.jump,.write,.write])
  | hit {v a n} : Finish tt ii B D v.terminals a n →
      Claim tt ii B D (some v) (v.terminals,a)
        (n+steps [.read,.jump,.read,.read,.jump,.read,.write,.write])

def firstTask (tt : Axis T) (ii : Axis I) (L : Factory I K) : Query.Ordinary T I K :=
  fun x q t => ∃ k,
    Claim tt ii x.1 (L (interior x.1)) (win tt ii x.1 x.2.1).result q k ∧
    t = (win tt ii x.1 x.2.1).time + k +
      steps [.read,.read,.read,.jump,.read,.jump,.read,.jump,.read,.write]

variable {L : Factory I K} {q y : Finset T × Finset I} {v : Option (HI.Victory T I)}

theorem Claim.same (p : Claim tt ii B D v q n) (w : Claim tt ii B D v y m)
    (e : Determined D) : q = y ∧ n = m := by
  cases p with
  | miss => cases w;exact ⟨rfl,rfl⟩
  | hit a =>
    cases w with
    | hit b =>
      obtain ⟨rfl,rfl⟩ := a.same b e
      exact ⟨rfl,rfl⟩

theorem single_deterministic (e : ∀ H, Determined (L H)) (tt : Axis T) (ii : Axis I) :
    Task.Deterministic (firstTask tt ii L) := by
  rintro _ _ _ _ _ ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
  obtain ⟨rfl,rfl⟩ := p.same q (e _)
  exact ⟨rfl,rfl⟩

theorem claim (tt : Axis T) (ii : Axis I) (c : Neutral B) (e : Alt B)
    (x : Splits hub (interior B) D b') (g : Fintype.card (Pair I) ≤ 2^k)
    (w : Found B live v) :
    ∃ t a i n, Claim tt ii B D v (t,a) n ∧ Query.Selected B live 1 t a i ∧
      n ≤ (budget b' k+47000)*(Fixed.width T I)^2 := by
  have y : 1 ≤ (Fixed.width T I)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  cases v with
  | none =>
    refine ⟨_,_,0,_,.miss,?_,?_⟩
    · rw [(blank_spec tt).1,(blank_spec ii).1]
      exact stopped c w
    have t := (blank_spec tt).2
    have u := (blank_spec ii).2
    have z : Fintype.card T + Fintype.card I < Fixed.width T I := by
      rw [Fixed.width_eq];omega
    simp only [steps,List.length_cons,List.length_nil,add_mul]
    nlinarith [Nat.zero_le (budget b' k * Fixed.width T I ^ 2)]
  | some v =>
    obtain ⟨m,z,j⟩ := w
    obtain ⟨a,n,t⟩ := finish tt ii c e x g j
    obtain ⟨u,h⟩ := t.correct c e x g m z
    refine ⟨_,_,1,_,.hit t,u,?_⟩
    simp only [steps,List.length_cons,List.length_nil]
    rw [add_mul] at h ⊢
    omega

theorem single_run (tt : Axis T) (ii : Axis I) (c : Neutral B) (e : Alt B)
    (x : Splits hub (interior B) (L (interior B)) b')
    (g : Fintype.card (Pair I) ≤ 2^k) (live : Finset T) :
    ∃ t a i n, firstTask tt ii L (B,live,1) (t,a) n ∧ Query.Selected B live 1 t a i ∧
      n ≤ (budget b' k+325000000)*(Fixed.width T I)^2 := by
  obtain ⟨t,a,i,n,p,q,h⟩ := claim tt ii c e x g (found tt ii e live)
  refine ⟨_,_,_,_,⟨_,p,rfl⟩,q,?_⟩
  have y : 1 ≤ (Fixed.width T I)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have u := win_time tt ii e live
  simp only [steps,List.length_cons,List.length_nil]
  rw [add_mul] at h ⊢
  omega

end
end FastLDMI.Arms.Route
