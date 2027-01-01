import FastLDMI.Tier.Readings.Iterate

/-! # Recovering all old readings and cuts in quadratic time -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

variable {b₂ b₃ : Desk V K}

def fee (n s : ℕ) := 3+n*(121+n*124)+(n*s)*((s+1)*56)+n*duty n

def run (v : Axis V) (σ : V → V) (y : Traverse.State V K)
    (es : List (Traverse.Entry V K)) := walk (event v) (initial v y σ) es

theorem build (v : Axis V) (r : Expose.Path s P y M es x L) (t : Tiny.seats P.mate) :
    let b := run v P.mate y es
    (∃ A X, Current s P y M es x L A X b.val) ∧
      b.time + count x.m * duty v.len ≤ cost v.len s es + count y.m * duty v.len := by
  induction r with
  | nil w z =>
    exact ⟨⟨_,_,first v w z t⟩,by simp [run,walk,cost,area]⟩
  | @snoc es x L a b h l z N p o ih =>
    obtain ⟨⟨A,X,y₀⟩,e⟩ := ih
    obtain ⟨_,_,q⟩ := p.valid
    have f := event_bound v p y₀ o
    constructor
    · unfold run
      rw [snoc_val]
      exact ⟨_,_,advance y₀ o q v⟩
    simp only [run,cost,area,List.length_append,List.length_singleton,List.map_append,
      List.map_singleton,List.sum_append,List.sum_singleton] at e f ⊢
    rw [snoc_time]
    linarith

theorem result (v : Axis V) (r : Expose.Path s P y M es x L) (t : Tiny.seats P.mate) :
    (run v P.mate y es).Ensures
      (fun b => ∃ A X, Current s P y M es x L A X b) (fee v.len s) := by
  obtain ⟨h,u⟩ := build v r t
  refine ⟨h,(Nat.le_add_right ..).trans (u.trans ?_)⟩
  have a : es.length ≤ v.len := r.steps.trans v.length_eq.symm.le
  have c : area es ≤ v.len*s := (area_le r).trans (Nat.mul_le_mul_right _ v.length_eq.symm.le)
  have m : count y.m ≤ v.len := (count_le _).trans v.length_eq.symm.le
  unfold fee cost
  gcongr

theorem fee_rate (v₀ : v.len ≤ n) (z : R*s ≤ m) (u : s ≤ R*s) (k : m^2 ≤ 4*n) :
    fee v.len s ≤ 1000*(n+1)^2 := by
  have b : s*s ≤ 4*n := by
    rw [← pow_two]; exact (Nat.pow_le_pow_left (u.trans z) 2).trans k
  have q : s ≤ 4*n := by nlinarith
  unfold fee duty
  have e := Nat.mul_le_mul v₀ b
  have r := Nat.mul_le_mul v₀ q
  nlinarith [Nat.mul_le_mul v₀ v₀]
end
end FastLDMI.Tier.Readings
