import FastLDMI.Global.Delivery.Together

/-! # Restricting a bucket interval to the common ordered targets -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}

abbrev Tag := ℕ × Bool

def key (w : Heavy.Band V K) : Tag := (w.bucket,w.priority)

def clip (P : List (Shot V W K)) (g : Tag) := P.filter fun z => key z.1 == g

def Common (l : Pack V K) (C : Finset V) := ∀ i ∈ C, uniform l i

variable {g : Tag}

theorem inward (h : Cheap γ S s) (p : Common l C) (d : l.IsChain Adjacent)
    (a : t ∈ l) (u : s ∈ l) (ci : i ∈ C) (w : δ ∈ s.bands)
    (e : Spans C (t.order δ.priority) δ.coeff (t.order δ.priority i)) :
    s.covers δ i := by
  obtain ⟨⟨j,x,g,r⟩,⟨k,y,n,b⟩⟩ := e
  exact ⟨(h.support _ w _ (p _ x _ u) g).1.trans
      ((sorted d (p j x) (p i ci) a u _).mp r),
    ((sorted d (p i ci) (p k y) a u _).mp b).trans (h.support _ w _ (p _ y _ u) n).2⟩

theorem within (s : Stage V K) (C : Finset V) (i : V) (q : V → ℤ)
    (w : ∀ δ ∈ s.bands, key δ = g → Spans C q δ.coeff (q i) → s.covers δ i)
    (A : Matrix V W K) :
    debtAt (clip (s.emit A) g) C q (q i) ≤
      (s.bands.filter fun δ => s.belongs δ i).length := by
  classical
  unfold Stage.emit
  generalize h : s.bands = l at w ⊢
  clear h
  induction l with
  | nil => exact le_rfl
  | cons d l ih =>
    have p := ih (fun _ a => w _ (List.mem_cons_of_mem _ a))
    simp only [clip,List.map_cons,List.filter_cons,debtAt,Stage.lift] at p ⊢
    split
    · rename_i e
      have z := w _ List.mem_cons_self (beq_iff_eq.mp e)
      simp only [List.map_cons,List.sum_cons,volume,Stage.belongs,decide_eq_true_eq] at p ⊢
      unfold Stage.covers at z
      split_ifs <;> (try simp only [List.length_cons]) <;> first | omega | tauto
    split
    · rw [List.length_cons]; exact p.trans (Nat.le_succ _)
    exact p

end
end FastLDMI.Global.Delivery
