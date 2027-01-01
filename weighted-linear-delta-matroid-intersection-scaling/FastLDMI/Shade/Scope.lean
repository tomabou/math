import FastLDMI.Shade.Run

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}

theorem agreement [DecidableEq K] {c : ℕ} (w : Given n c P Q C D h x L)
    (s : Solved n P Q C h x.q L (x.nodes h) z M)
    (b : History n (c*D.card) P Q D C h x.q L (x.nodes h) z M)
    (u : Run P C x L r) (v : Run Q C z.out M r') (k : i ∈ C) :
    Agreement (3*(c*D.card)) (guard D r (3*(c*D.card)))
      (spine D i (stripe (expand C x))) (spine D i (stripe (expand C z.out))) := by
  obtain ⟨_,_,_,u⟩ := u
  obtain ⟨_,_,_,v⟩ := v
  apply align (ordered u D i) (ordered v D i) (calibrate u D i _)
  rw [localize w.forest _ k,localize s.forest _ k]
  exact matched w ⟨M,s,b⟩ k

def dues (D : Finset V) (φ : Finset V → Bool) (i : V) (r : List (Event V K)) :=
  r.countP (fun e => decide (quiet D e.scope ∧ i ∈ e.scope ∧ φ e.scope = false))

theorem remain_dues (w : Extracted P J X L r Y M) (D : Finset V) (φ : Finset V → Bool)
    (i : V) : remain φ (spine D i Y) = dues D φ i r := by
  unfold remain dues
  induction w with
  | nil _ g => rw [visit_nil g]; simp
  | @snoc r W B Y M o w a ih =>
    rw [List.countP_append,← ih]
    by_cases p : i ∈ o.scope
    · rw [visit_in a _ p,put]
      by_cases t : quiet D o.scope
      · simp [List.countP_cons,t,p]
      simp [t]
    simp [visit_out a _ p,p]

def cover (D : Finset V) (φ : Finset V → Bool) (r : List (Event V K)) :=
  (r.map fun o => if quiet D o.scope ∧ φ o.scope = false then o.scope.card else 0).sum

theorem cover_eq (u : Run P C x L r) (D : Finset V) (φ : Finset V → Bool) :
    cover D φ r = ∑ i ∈ C, dues D φ i r := by
  have sub : ∀ {o}, o ∈ r → o.scope ⊆ C := fun h => u.sub h
  clear u
  unfold cover dues
  induction r with
  | nil => simp
  | cons o r ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq,sum_add_distrib]
    rw [ih (fun g => sub (.tail _ g)),add_comm _ (∑ _ ∈ C, _)]
    congr 1
    have k : C.filter (fun i => i ∈ o.scope) = o.scope := by
      ext i; simp; exact fun v => sub (.head _) v
    by_cases h : quiet D o.scope ∧ φ o.scope = false
    · simp [h.1,h.2,← sum_filter,inter_eq_right.mpr (sub (.head _))]
    have b : ∀ i : V, ¬(quiet D o.scope ∧ i ∈ o.scope ∧ φ o.scope = false) :=
      fun _ g => h ⟨g.1,g.2.2⟩
    simp [h,b]


end
end FastLDMI.Shade
