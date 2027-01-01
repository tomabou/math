import FastLDMI.Arms.Finish.Probe
import FastLDMI.Arms.Finish.Flush
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Fuelled maximal principal search

The work list is consumed from its head. Each successful step removes
its partner from the remaining list and records a single pending patch.
On return, the two selected bits are set in the mask returned by the
recursive call.
-/

variable {P Q : Pack V K}


def stop (d : Axis V) :=
  let z := blank d
  (⟨z.value,z.cost+steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.write]⟩ :
    Result (Finset V))

def search (g : Kernels) (d : Axis V) (b : ℕ) :
    ℕ → ℕ → List V → Pack V K → Result (Finset V)
  | 0, _, _, _ => stop d
  | _+1, 0, _, _ => stop d
  | _+1, _+1, [], _ => stop d
  | r+1, G+1, x::l, P =>
    let c := probe P x l
    match c.value with
    | none =>
      let q := search g d b r (G+1) l P
      ⟨q.value,c.cost+q.cost+steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,
        .read,.read,.jump,.read,.jump,.read,.add,.read,.read,.read,.read,.read,.read,.jump,.write]⟩
    | some y =>
      let p := remove y l
      let u := P.advance d g b x y
      let q := search g d b r G p.value u.value
      ⟨insert x (insert y q.value),c.cost+p.cost+u.cost+q.cost+
        steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,
          .jump,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,
          .add,.read,.add,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.write,
          .read,.read,.write,.write]⟩

def Spent (C D ε : ℝ) (n b r f : ℕ) : ℝ :=
  ((toll n b*(r+1) : ℕ) : ℝ) + f*refresh C D ε n b

def Done (P : Pack V K) (l : List V) (G : ℕ) (C D ε : ℝ) (n b : ℕ)
    (z : Result (Finset V)) : Prop :=
  ∃ k f : ℕ, Selected P.current l.toFinset G z.value k ∧
    f*b ≤ P.patches.length+k ∧ (z.cost : ℝ) ≤ Spent C D ε n b l.length f

omit [DecidableEq K] in
theorem stop_ok (d : Axis V) (a : 0 < b) (u : Selected P.current l.toFinset G ∅ 0) :
    Done P l G C D ε d.len b (stop d) := by
  refine ⟨0,0,by simpa only [stop,(blank_spec d).1] using u,by simp,?_⟩
  simp only [Spent,Nat.cast_zero,zero_mul,add_zero]
  exact_mod_cast (show (stop d).cost ≤ toll d.len b*(l.length+1) from by
    simp only [stop,steps,List.length_cons,List.length_nil]
    nlinarith [blank_le d a,Nat.zero_le (toll d.len b*l.length)])

theorem skipped_time {n b l f x y c : ℕ}
    (x₁ : x + 50 ≤ toll n b)
    (y₁ : (y:ℝ) ≤ Spent C D ε n b l f)
    (c₁ : c ≤ 50) : ((x+y+c:ℕ):ℝ) ≤ Spent C D ε n b (l+1) f := by
  have u : ((x+c : ℕ):ℝ) ≤ (toll n b : ℝ) := by
    exact_mod_cast (show x + c ≤ toll n b from by omega)
  unfold Spent at *
  push_cast at *
  linarith

theorem taken_time {n b l r f g x p y u c : ℕ}
    (x₁ : x + p + 300*(n+1)*b + 50 ≤ toll n b)
    (u₁ : (u:ℝ) ≤ ((300*(n+1)*b:ℕ):ℝ) + g*refresh C D ε n b)
    (y₁ : (y:ℝ) ≤ Spent C D ε n b r f)
    (c₁ : c ≤ 50) (r₁ : r ≤ l) :
    ((x+p+u+y+c:ℕ):ℝ) ≤ Spent C D ε n b (l+1) (g+f) := by
  have h : ((x+p+300*(n+1)*b+c : ℕ):ℝ) ≤ (toll n b : ℝ) := by
    exact_mod_cast (show x+p+300*(n+1)*b+c ≤ toll n b from by omega)
  have j : ((toll n b*(r+1):ℕ):ℝ) ≤ ((toll n b*(l+1):ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (toll n b) (Nat.succ_le_succ r₁)
  unfold Spent at *
  push_cast at *
  linarith

end
end FastLDMI.Arms.Finish
