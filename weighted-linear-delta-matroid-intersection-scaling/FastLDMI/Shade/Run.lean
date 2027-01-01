import FastLDMI.Shade.Guard
import FastLDMI.Unroll.Total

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

theorem vacant (b : Alt P.mat) (u : Forest P All x L) : Valid P ∅ (stripe x) L := by
  refine ⟨fun i => u.fixed i trivial,fun {_ _} n => u.block _ _ trivial trivial n,?_,?_⟩
  · intro i; rw [group_full]; exact u.stored i trivial
  intro i
  rw [group_full]
  intro U _ _ e s
  have k := ((u.stored i trivial).face b).reserve_safe s b
  have d : partOf e (∅ : Finset V) = ∅ := by ext; simp
  rw [d]
  apply k.attains
  · intro i v; simp at v
  · exact ((vertical_empty (screen_projects _ _) k.iso).test _).mpr (graph_shows ..)
  · simp [Input.reserve,cost]

def Run (P : Input V K) (C : Finset V) (x : Store V K) (L : Matrix V V K)
    (r : List (Event V K)) :=
  r.length ≤ C.card ∧ ∃ X M, Extracted (subproblem C P) ∅ X M r
    (stripe (expand C x)) (diagonal C L)

theorem fuel (C : Finset V) (x : Store V K) :
    Fintype.card V ≤ C.card + Unroll.count (stripe (expand C x)) := by
  have g : (univ \ C : Finset V) ⊆ univ.image (stripe (expand C x)).m := by
    intro i k
    exact mem_image.mpr ⟨i,mem_univ _,if_neg (mem_sdiff.mp k).2⟩
  have t := card_le_card g
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at t
  unfold Unroll.count
  omega

theorem run [DecidableEq K] (v : Axis V) (b : Alt P.mat) (u : Forest P (inside C) x L) :
    Run P C x L (Unroll.extract v C.card (stripe (expand C x)) []).val.2 := by
  obtain ⟨Y,N,r,e,p,a⟩ := extract_spec v C.card [] (Isle.alt b C)
    (vacant (Isle.alt b C) (Extend.forest u b)) (fuel C x)
  rw [e,List.append_nil]; exact ⟨p,_,_,a⟩

theorem dom {A : V → Prop} (w : Extracted P J X L r Y M)
    (k : ∀ i, P.mate i ≠ i → A i) (b : o ∈ r) : ∀ i ∈ o.scope, A i := by
  induction w with
  | nil => simp at b
  | snoc _ g ih =>
    rcases List.mem_append.mp b with e|e
    · exact ih e
    obtain rfl := List.mem_singleton.mp e
    exact fun i a => k i (g.ordinary i a)

theorem Run.sub (w : Run P C x L r) (g : o ∈ r) : o.scope ⊆ C := by
  obtain ⟨_,_,_,s⟩ := w
  exact fun i p => dom (A:=inside C) s (fun i t => by
    by_contra h; exact t (if_neg h)) g i p


end
end FastLDMI.Shade
