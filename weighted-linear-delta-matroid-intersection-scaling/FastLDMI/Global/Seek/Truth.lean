import FastLDMI.Global.Seek.Order

/-! # Truth table for every reachable key -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


theorem order_correct (k : Ordered S) (old : Forest P (inside E) T L)
    (new : Forest Q (inside C) T' M) (store : Stores w E T)
    (on : ∀ b ∈ S, Form v γ d Q b ∧ Member C T' b.toNode) :
    ∀ b ∈ S, Suitable D E T (out v D w S) b.toNode := by
  induction k with
  | nil => simp
  | @cons c S x rest ih =>
    have prev := ih fun _ y => on _ (List.mem_cons_of_mem _ y)
    have h := on c List.mem_cons_self
    have base := step_valid h.1 old store (x.certify prev)
    intro b t
    rcases List.mem_cons.mp t with rfl|z
    · exact base
    by_cases m : b.toNode.key = c.toNode.key
    · rw [((on b (List.mem_cons_of_mem c z)).2.unique new h.2 m)]
      exact base
    have y : b.hub ≠ c.hub ∨ b.scope.card ≠ c.n := by
      rw [h.1.size];exact not_and_or.mp (fun t => m (Prod.ext t.1 t.2))
    change Suitable D E T (step v D w c (out v D w S)).val b.toNode
    unfold Suitable
    rw [step,bind_val,bind_val,bind_val,ref_val,ref_val,record_val,Slate.other _ _ y]
    exact prev b z

theorem out_on (x : Whole v γ d C T' S) (old : Forest P (inside E) T L)
    (new : Forest Q (inside C) T' M) (store : Stores w E T)
    (k : Member C T' A) : Suitable D E T (out v D w S) A := by
  obtain ⟨b,h,rfl⟩ := x.reach k
  exact order_correct (script_order x) old new store (fun _ t => ⟨spec x new t,(x.locate t).2⟩) b h

theorem out_active (k : out v D w S i n) : ∃ b ∈ S, b.hub = i ∧ b.n = n := by
  induction S with
  | nil => cases k
  | cons b S ih =>
    by_cases m : i = b.hub ∧ n = b.n
    · exact ⟨b,List.mem_cons_self,m.1.symm,m.2.symm⟩
    have y : i ≠ b.hub ∨ n ≠ b.n := by tauto
    change (step v D w b (out v D w S)).val i n at k
    rw [step,bind_val,bind_val,bind_val,ref_val,ref_val,record_val,Slate.other _ _ y] at k
    obtain ⟨b',t,z⟩ := ih k
    exact ⟨b',List.mem_cons_of_mem _ t,z⟩

end
end FastLDMI.Global.Seek
