import FastLDMI.Arms.TJ.Shield.Post
import FastLDMI.Arms.TJ.Shield.Coherent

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

inductive Print (o : Order I) (C : Board I K) (T : List (I × I)) (U : Finset I) :
    List (Label I K) → (ℕ → Bool) → ℕ → Prop
  | emit {l u S n m} : Prepare o C T S n → Post o C (lights C) id U T S l u m →
      Print o C T U l u (n+m+steps [.read,.jump,.read,.read,.jump,.write,.write])

theorem Print.same (e : Print o C T U l u n) (f : Print o C T U r b m) :
    l = r ∧ u = b ∧ n = m := by
  cases e with
  | emit x h =>
    cases f with
    | emit y j =>
      obtain ⟨rfl,rfl⟩ := x.same y
      obtain ⟨rfl,rfl,rfl⟩ := h.same j
      exact ⟨rfl,rfl,rfl⟩

theorem print_exists (q : Base (view (symbols C) 0) A univ)
    (o : Order I) (T : List (I × I)) (U : Finset I) : ∃ l u n, Print o C T U l u n := by
  obtain ⟨_,_,v⟩ := prepare_terminates q o T
  have e := q.identify
  subst A
  cases v with
  | build w =>
    obtain ⟨_,_,_,p⟩ := post_exists q.initial w.read o U
    exact ⟨_,_,_,.emit (.build w) p⟩

def Uniform (C : Board I K) (l : List (Label I K)) :=
  ∀ Q : I → ℤ, Coherent C Q → ∀ w ∈ l, ∃ z, Uses Q z w.2.f

theorem Uniform.mono (p : Uniform C l) {Q : I → ℤ} {g : V → ℤ}
    (q : Coherent C Q) (e : Sheet C v d l F) (k : ∀ i, Fiber s g (Q i) (v i)) :
    ∀ i, Mono s g (F.arm i) := by
  intro i
  obtain ⟨_,h⟩ := p Q q _ (List.get_mem _ i)
  rw [e.arm]
  exact (h.linear k).mono

theorem print_time {r c a b h : ℕ}
    (q : a ≤ 6000000*(h+1)*(h+c+1))
    (d : b ≤ 300100*(h+1)*(r+c+1)+30*(r+1)^2)
    (u : r ≤ 16*h+12*c) :
    a+b+7 ≤ 13000000*(h+c+1)^2 := by
  have e : b ≤ 300100*(h+1)*(16*h+12*c+c+1)+30*(16*h+12*c+1)^2 := d.trans (by gcongr)
  ring_nf at q e ⊢
  omega

theorem Print.sound (p : Print o C T U l u n)
    (q : Base (view (symbols C) 0) A univ) (e : A.Nonempty) :
    Printed C T l ∧ Chosen U l u ∧ Uniform C l ∧ n ≤ 13000000*(volume I T)^2 := by
  have r := q.identify
  subst A
  cases p with
  | emit x y =>
    obtain ⟨z,t⟩ := x.valid q e
    cases x with
    | build b =>
      obtain ⟨rfl,f,g⟩ := y.spec q.initial b.read
      exact ⟨z.printed,f,fun _ h _ v => h.series b.read v,print_time t g z.size⟩

end Shield

end
end FastLDMI.Arms.TJ
