import FastLDMI.Arms.TJ.Shield.Omit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {I : Type} [Fintype I] [LinearOrder I] {C : Board I K}
    {L A J U : Finset I} {φ ψ : I → I} {v : I → V → K} {d : I → Finset V}
    {l r : List (Label I K)} {w t : Label I K} {ρ η : I → K}
    {F : TF.Book V K l.length} {p : Fin l.length} {y : Cull.Reply I K}

variable [DecidableEq K] {o : Order I} {T : List (I × I)} {S : List (Script I K)}
    {b : ℕ → Bool} {m : ℕ}

def postTime (I : Type) [Fintype I] (T : List (I × I)) (S : List (Script I K)) :=
  300100*(Fintype.card I+1)*(nodes S+T.length+1) + 30*(nodes S+1)^2

/-- Publish the full labels, replay the probe pass with the constrained
input mask, and mark omitted columns by comparing their scalar terms. -/
inductive Post (o : Order I) (C : Board I K) (A : Finset I) (φ : I → I) (U : Finset I)
    (T : List (I × I)) (S : List (Script I K)) :
    List (Label I K) → (ℕ → Bool) → ℕ → Prop
  | emit {y n} : Cull.Pay.Walk o C A univ φ U T S y n →
      Post o C A φ U T S (issue T S).result (omitAt y.keep (issue T S).result 0).result
        (n+(issue T S).time+(omitAt y.keep (issue T S).result 0).time+
          steps [.read,.jump,.read,.jump,.read,.read,.jump,.read,.write,.write])

theorem Post.same (e : Post o C A φ U T S l u n) (f : Post o C A φ U T S r b m) :
    l = r ∧ u = b ∧ n = m := by
  cases e with
  | emit x =>
    cases f with
    | emit y =>
      obtain ⟨rfl,rfl⟩ := x.unique y (subset_univ _)
      exact ⟨rfl,rfl,rfl⟩

theorem post_exists (q : Paint (view (symbols C) 0) A univ φ)
    (w : Series (symbols C) A univ φ T J ψ S) (o : Order I) (U : Finset I) :
    ∃ l u n, Post o C A φ U T S l u n := by
  obtain ⟨_,_,z,_⟩ := Cull.Pay.solve o q (.refl _ _) w U
  exact ⟨_,_,_,.emit z⟩

structure Chosen (U : Finset I) (l : List (Label I K)) (u : ℕ → Bool) : Prop where
  get : ∃ r, Cull.Selection (Cull.Allowed U) l r ∧ u = (omitAt r l 0).result

theorem Chosen.audit (p : Chosen U l u) (a : Image D v U)
    (g : Sheet C v d l F) (b : ∀ i, ∃ r, F.starts r i) : Audit D F u := by
  obtain ⟨r,t,rfl⟩ := p.get
  exact omitAt_audit t a g b

theorem Post.spec (p : Post o C A φ U T S l u n)
    (q : Paint (view (symbols C) 0) A univ φ)
    (w : Series (symbols C) A univ φ T J ψ S) :
    l = publish T S ∧ Chosen U l u ∧ n ≤ postTime I T S := by
  cases p with
  | emit z =>
    obtain ⟨_,_,a,d,f⟩ := Cull.Pay.solve o q (.refl _ _) w U
    obtain ⟨rfl,rfl⟩ := z.unique a (subset_univ _)
    obtain ⟨x,y⟩ := issue_spec T S
    rw [x]
    refine ⟨rfl,⟨_,select_valid f.toValid,rfl⟩,?_⟩
    have h := (w.correct q (.refl _ _)).publish.2.1
    have b := (omitAt_cap f.sub).trans
      (show 30*Dag.Work (publish T S)*(Dag.Work (publish T S)+1)+3 ≤
        30*nodes S*(nodes S+1)+3 by gcongr)
    change _+10 ≤ _
    unfold postTime
    unfold Cull.Pay.bound at d
    ring_nf at *
    omega

end Shield

end
end FastLDMI.Arms.TJ
