import FastLDMI.Stash.Invoice

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small


def visit (i : V) (C : Finset V) (h : V) : Twig V K → List (Trace V)
  | .point | .pair _ _ => []
  | .fork l _ b r => ⟨C,l,b.q h⟩ :: visit i (part C b.m (b.m i)) (b.m i) (r (b.m i))

def stack (C : Finset V) (x : Store V K) (i : V) :=
  visit i (part C x.m (x.m i)) (x.m i) (x.nodes (x.m i))

def side (x : Stripe V K) (i : V) :=
  visit i (Shade.band x i) (x.m i) (x.nodes (x.m i))

def coin (M : ℕ) (D C : Finset V) (x : Store V K) (i : V) :=
  debt D M (stack C x i).tail

def reserve (M : ℕ) (D C : Finset V) (x : Store V K) :=
  ∑ i ∈ C, coin M D C x i

omit [Field K] in
theorem visit_mem (u : e ∈ visit i C h τ) : e.scope ⊆ C := by
  induction τ generalizing C h with
  | point | pair => simp [visit] at u
  | fork l f b r ih =>
    rw [visit,List.mem_cons] at u
    rcases u with rfl|u
    · exact Subset.rfl
    exact (ih _ u).trans (smaller ..)

omit [Field K] in
theorem coin_small (g : C.card ≤ M) (D : Finset V) (x : Store V K) (i : V) :
    coin M D C x i = 0 := by
  apply small
  intro o u
  exact (card_le_card ((visit_mem (List.mem_of_mem_tail u)).trans (smaller ..))).trans g

theorem track {U Z : Stripe V K} (v : Step P D U L o Z N) :
    side Z i = if i ∈ o.scope then snap o :: side U i else side U i := by
  split
  next b =>
    rw [side,Shade.step_in v b,(v.scope _).mp b]
    rw [v.scope] at b
    cases v with
    | @branch y R h l f b₀ T a z =>
      have g : Shade.band (opening Z h b₀ a) i =
          part (Unroll.covers Z h) b₀.m (b₀.m i) := by
        ext j
        rw [Shade.in_band,mem_part]
        have r := congrFun (z.inside b) j
        simpa only [Unroll.covers,mem_filter,mem_univ,true_and,group,region] using r.to_iff
      change Z.m i = h at b
      simp only [side,g]
      simp only [snap,emit,z.tag,visit,opening,if_pos b,if_pos (z.sub b)]
  next b =>
    rw [v.scope] at b
    cases v with
    | @branch y N h l f u T a z =>
      have g : Shade.band (opening Z h u a) i = Shade.band Z i := by
        ext j; rw [Shade.in_band,Shade.in_band]; exact (congrFun (z.outside b) j).to_iff
      change Z.m i ≠ h at b
      simp only [side,g]
      simp only [opening,if_neg b,z.valid.fixed]

theorem unpack (g : Path P C s) (m : ℕ) (a : m ≤ k) :
    side (g.x m) i = lane s i 0 m := by
  induction m with
  | zero =>
    rw [lane_zero,side]
    cases e : (g.x 0).nodes ((g.x 0).m i) with
    | point | pair => rfl
    | fork => exact (g.bottom i _ _ _ _ e).elim
  | succ m ih =>
    let u : Fin k := ⟨m,a⟩
    rw [track (g.step u),lane_step (j₀:=u) (Nat.zero_le _),ih (Nat.le_of_succ_le a)]


end
end FastLDMI.Stash
