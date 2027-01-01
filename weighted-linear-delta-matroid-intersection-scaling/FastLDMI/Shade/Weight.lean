import FastLDMI.Shade.Mass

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
open Armed
variable {G : Charge V K}

variable [DecidableEq K]

def energy (D : Finset V) (t : ℕ) (r : List (Event V K)) :=
  (r.map (cap D t)).sum

theorem run_energy (w : Forest P (inside C) x L) (u : Run P C x L r)
    (D : Finset V) (t : ℕ) :
    total (touched t D) C x = (energy D t r : ℤ) := by
  obtain ⟨_,_,_,a⟩ := u
  rw [← all_local w]
  exact recorded a D t

theorem mass {c : ℕ} (w : Given n c P Q C D h x L)
    (s : Solved n P Q C h x.q L (x.nodes h) z M)
    (b : History n (c*D.card) P Q D C h x.q L (x.nodes h) z M)
    (u : Run P C x L r) (v : Run Q C z.out M r') (k : D.card ^ 2 ≤ C.card) :
    energy D (threshold C.card D.card) r + energy D (threshold C.card D.card) r' ≤
      (40+10*c)*C.card*D.card := by
  have a := capped w ⟨M,s,b⟩ k
  rw [run_energy w.forest u,run_energy s.forest v] at a
  exact_mod_cast a

def heavy (D : Finset V) (t : ℕ) (o : Event V K) :=
  decide (¬ quiet D o.scope ∧ t < (ink o.scope o.row).card)

def massKeep (D : Finset V) (φ : Finset V → Bool) (t : ℕ) (o : Event V K) :=
  if φ o.scope || heavy D t o then 0 else (ink o.scope o.row).card

def light (D : Finset V) (φ : Finset V → Bool) (t : ℕ) (r : List (Event V K)) :=
  (r.map (massKeep D φ t)).sum

theorem light_one (D : Finset V) (φ : Finset V → Bool) (t : ℕ) (o : Event V K) :
    massKeep D φ t o ≤ cap D t o +
      if quiet D o.scope ∧ φ o.scope = false then o.scope.card else 0 := by
  have a : (ink o.scope o.row).card ≤ o.scope.card := card_le_card (filter_subset ..)
  unfold massKeep cap heavy
  by_cases p : quiet D o.scope
  · cases k : φ o.scope <;> simp [k,p,a]
  by_cases b : t < (ink o.scope o.row).card
  · simp [p,b]
  cases k : φ o.scope <;> simp [k,p,b,min_eq_right (le_of_not_gt b)]

theorem light_le (D : Finset V) (φ : Finset V → Bool) (t : ℕ) (r : List (Event V K)) :
    light D φ t r ≤ energy D t r + cover D φ r := by
  unfold light energy cover
  induction r with
  | nil => simp
  | cons o r ih =>
    simp only [List.map_cons,List.sum_cons]
    have a := light_one D φ t o
    omega

theorem heavy_le (D : Finset V) (t : ℕ) (r : List (Event V K)) :
    t * r.countP (heavy D t) ≤ energy D t r := by
  unfold energy
  induction r with
  | nil => simp
  | cons o r ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    split
    · rename_i g
      obtain ⟨a,b⟩ := of_decide_eq_true g
      rw [cap,if_neg a,min_eq_left b.le,mul_add,mul_one,add_comm _ t]
      exact Nat.add_le_add_left ih _
    rw [add_zero]; omega


end
end FastLDMI.Shade
