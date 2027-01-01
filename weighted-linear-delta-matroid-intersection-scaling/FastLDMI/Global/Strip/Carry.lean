import FastLDMI.Global.Strip.Receipt

/-! # Conservation of marginal debt at persistent register keys -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}


def carry (keep : Mask V) (f : Entry V W K → ℕ) (b : Entry V W K) :=
  if keep b.hub b.scope.card then f b else 0

def spent (keep : Mask V) (f : Entry V W K → ℕ) (b : Entry V W K) :=
  if keep b.hub b.scope.card then 0 else f b

theorem total_debit (keep : Mask V) (f : Entry V W K → ℕ) (S : Script V W K) :
    tally (carry keep f) S + tally (spent keep f) S = tally f S := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    rw [tally_cons,tally_cons,tally_cons,add_add_add_comm,ih]
    simp [carry,spent]
    split <;> simp

def kept (keep : Mask V) (S : Script V W K) :=
  (keys S).toFinset.filter fun z => keep z.1 z.2

def byKey (c₀ : Settings V W) (N : ℕ) (R : Register V W K)
    (w : Book V K) (z : V × ℕ) :=
  (w z.1 z.2).elim 0 (arrears c₀ N R)

theorem in_keys (a : Whole v γ d E T S) (p : Member E T A) :
    A.key ∈ (keys S).toFinset := by
  obtain ⟨b,y,rfl⟩ := a.reach p
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,y,rfl⟩)

theorem same_keys (x : Whole v γ d E T S₁) (y : Whole v γ d E T' S₂)
    (g : Retained D E T T' keep) : kept keep S₁ = kept keep S₂ := by
  ext z
  simp only [kept,mem_filter]
  apply and_congr_left
  intro w
  obtain ⟨A,B,k,m,p,r⟩ := (g _ _).mp w
  change B.key = z at r
  exact iff_of_true ((p.key.trans r) ▸ in_keys x k) (r ▸ in_keys y m)

theorem key_sum (c₀ : Settings V W) (N : ℕ) (R : Register V W K)
    (o : Forest P (inside E) T L) (x : Whole v γ d E T S) (keep : Mask V) :
    tally (carry keep (debit c₀ N R)) S =
      ∑ z ∈ kept keep S, byKey c₀ N R (written S) z := by
  rw [kept,sum_filter,List.sum_toFinset _ (Windowed.unique x o),keys,List.map_map]
  unfold Seek.tally
  congr 1
  apply List.map_congr_left
  intro b y
  have s := (x.catalog o _ _ b.toNode).mpr ⟨(x.locate y).2,rfl⟩
  simp only [Function.comp_apply,byKey,carry,debit,Node.key,s,Option.elim_some]

theorem conserved (N : ℕ) (c₀ : Settings V W)
    (x : Whole v γ d E T S₁) (y : Whole v γ d E T' S₂)
    (o : Forest P (inside E) T L) (n : Forest Q (inside E) T' M)
    (g : Retained D E T T' keep)
    (r : ∀ A, Windowed.Active keep A → board R₁ A = board R₀ A) :
    tally (carry keep (debit c₀ N R₁)) S₂ =
      tally (carry keep (debit c₀ N R₀)) S₁ := by
  rw [key_sum _ _ _ n y,key_sum _ _ _ o x,same_keys x y g]
  refine sum_congr rfl fun z v => ?_
  obtain ⟨A,B,k,m,p,h⟩ := (g _ _).mp (mem_filter.mp v).2
  unfold byKey
  rw [(x.catalog o _ _ _).mpr ⟨k,p.key.trans h⟩,(y.catalog n _ _ _).mpr ⟨m,h⟩]
  exact debit_transfer N c₀ o n g r k m p

end
end FastLDMI.Global.Strip
