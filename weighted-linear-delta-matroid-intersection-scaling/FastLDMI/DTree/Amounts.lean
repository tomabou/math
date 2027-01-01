import FastLDMI.DTree.Pulled

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

/-! # Additive local ledgers -/

variable {R : Type} [AddCommMonoid R] {α : Fin k}

def history (v : Traverse.Entry V K → R) (J : Jobs V K k) : ℕ → V → R
  | 0,_ => 0
  | t+1,i => history v J t i +
    if p : t < k then if i = (J ⟨t,p⟩).item.hub then v (J ⟨t,p⟩) else 0 else 0

def portion (v : Traverse.Entry V K → R) (J : Jobs V K k) (t : ℕ) (ρ : W → V) :=
  ∑ i, history v J t (ρ i)

omit [Field K] [Fintype V] [DecidableEq W] in
theorem portion_zero (v : Traverse.Entry V K → R) (J : Jobs V K k) (ρ : W → V) :
    portion v J 0 ρ = 0 := by simp [portion,history]

omit [Field K] [Fintype V] [DecidableEq W] in
theorem portion_split (v : Traverse.Entry V K → R) (J : Jobs V K k) (t : ℕ) (ρ : W → V)
    (G : W → I) :
    portion v J t ρ = ∑ i, portion v J t (below ρ G i) := Bundle.sum G _

omit [Field K] [Fintype V] [DecidableEq W] in
theorem portion_skip (v : Traverse.Entry V K → R) (α : Fin k)
    (p : ∀ i, ρ i ≠ (J α).item.hub) :
    portion v J (α.val+1) ρ = portion v J α ρ := by
  simp only [portion,history,dif_pos α.isLt,if_neg (p _),add_zero]

omit [Field K] [Fintype V] in
theorem portion_up (v : Traverse.Entry V K → R) (α : Fin k)
    (r : Function.Injective ρ) (p : ρ h = (J α).item.hub) :
    portion v J (α.val+1) ρ = portion v J α ρ + v (J α) := by
  simp [portion,history,α.isLt,← p,r.eq_iff,sum_add_distrib]

theorem debts_total (J : Jobs V K k) (t : ℕ) (d : t ≤ k) :
    portion Route.debit J t id = Route.debits J t := by
  induction t with
  | zero => rw [portion_zero,Route.debits]
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    rw [portion_up _ α Function.injective_id (h:=(J α).item.hub) rfl,
      Route.debits_step J α,ih (Nat.le_of_succ_le d)]

omit [Field K] [Fintype V] [DecidableEq W] in
theorem Warp.portion (w : Warp (J α) ρ o h) (v : Traverse.Entry V K → R) :
    DTree.portion v J (α.val+1) ρ = DTree.portion v J α ρ + v (J α) := by
  classical
  exact portion_up _ _ w.span.inj w.last

omit [DecidableEq W] in
theorem Slice.portion (p : Slice (z.stage (α.val+1)) ρ h)
    (n : ρ h ≠ (J α).item.hub) (v : Traverse.Entry V K → R) :
    DTree.portion v J (α.val+1) ρ = DTree.portion v J α ρ :=
  portion_skip _ _ fun i e => p.away (z.step α) n i (e.symm ▸ (z.step α).good.hub)

def amount (z : Route.Locus policy J) (ρ : W → V) (t : ℕ) (d : Finset W) :=
  2 * (cost ((z.stage 0).q ∘ ρ) d - portion Route.debit J t ρ) -
    ∑ i, (z.stage t).q (ρ i)

theorem amount_zero (z : Route.Locus policy J) (ρ : W → V) (d : Finset W) :
    amount z ρ 0 d = score ((z.stage 0).q ∘ ρ) d := by
  rw [amount,portion_zero,sub_zero,score_eq]; rfl

theorem amount_split (z : Route.Locus policy J) (ρ : W → V) (t : ℕ) (G : W → I)
    (d : Finset W) :
    amount z ρ t d = ∑ i, amount z (below ρ G i) t (cut G i d) := by
  have y : cost ((z.stage 0).q ∘ ρ) d =
      ∑ i, cost ((z.stage 0).q ∘ below ρ G i) (cut G i d) := by
    have b : cost ((z.stage 0).q ∘ ρ) d =
        ∑ i, if i ∈ d then ((z.stage 0).q ∘ ρ) i else 0 := by
      rw [← sum_filter]
      simp [cost]
    rw [b,Bundle.sum G]
    simp only [atV,Function.comp_apply,below,cost,cut,sum_filter]
  rw [amount,portion_split _ _ _ _ G,y,Bundle.sum G (fun i => (z.stage t).q (ρ i))]
  simp only [amount,sum_sub_distrib,← mul_sum,atV,below,Function.comp_apply]

omit [DecidableEq W] in
theorem amount_skip (p : Slice (z.stage (α.val+1)) ρ h) (n : ρ h ≠ (J α).item.hub)
    (d : Finset W) : amount z ρ (α.val+1) d = amount z ρ α d := by
  rw [amount,amount,p.portion n]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ =>
    ((z.step α).outside (p.away (z.step α) n i)).2.1.symm)

omit [Field K] in
theorem packet_sum (b : Packet W K) (q : W → ℤ) :
    ∑ i, b.target q i = (∑ i, q i) - 2 * b.offset q := by
  rw [Packet.target,flip_sum,Packet.source,flip_sum]
  simp only [Packet.offset,Packet.source,cost,sum_singleton]
  omega

theorem amount_up (w : Warp (J α) ρ o h) (z : Route.Locus policy J)
    (σ : V ≃ Fin m) (d : Finset W) :
    amount z ρ (α.val+1) d = amount z ρ α d + shift W (J α).item.len := by
  let u := z.step α
  have b : (∑ i, (z.stage (α.val+1)).q (ρ i)) =
      (∑ i, (z.stage α).q (ρ i)) - 2 * Route.debit (J α) - shift W (J α).item.len := by
    change (∑ i, ((z.stage (α.val+1)).q ∘ ρ) i) =
      (∑ i, ((z.stage α).q ∘ ρ) i) - _ - _
    rw [w.grow u σ,sum_grow,packet_sum,w.debit,w.prices u]
  rw [amount,amount,w.portion,b]; omega

end
end FastLDMI.DTree
