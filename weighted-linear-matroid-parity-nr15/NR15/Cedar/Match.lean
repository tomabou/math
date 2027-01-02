import NR15.Cedar.Known
import NR15.Tier.WqMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {hh : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote

open NR53.Wedge.Spin
variable {θ : Bool} {α : Spin.Structure (Fin n)} {π σ : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {x' : Refill.File F}

structure Twin (n : ℕ) (x y : Refill.File F) : Prop where
  count : x.count = y.count
  old : Legal n x.tape
  cur : Legal n y.tape
  same : ∀ k < x.count, EqualRow n x.tape y.tape k
  prices : ∀ i : Fin n, x.table.2 i.val = y.table.2 i.val

theorem twin (a : Sorted n x.tape) (u : Legal n x.tape) (b : Sorted n x'.tape)
    (v : Legal n x'.tape) (w : Agree n x.tape x'.tape x.count x'.count)
    (q : ∀ i : Fin n, x.table.2 i.val = x'.table.2 i.val) : Twin n x x' := by
  have k := u.valid a
  have g := v.valid b
  have h := Agree.len k g w
  refine ⟨h,u,v,?_,q⟩
  change Agree _ _ _ x.tape.1 x'.tape.1 at w
  rw [← h] at w g
  exact fun _ t => Agree.same k g w t

namespace Twin

variable (h : Twin n x x')
include h

theorem facts (u : k < x.count) :
    Vote.Match x x' (Function.Embedding.refl (Fin n)) k k ∧
      ∀ i : Fin n, Selected x' n k i → x.vectors k i.val = x'.vectors k i.val := by
  have a := h.same k u
  obtain ⟨i,j,g⟩ := h.old.named k u
  obtain ⟨e,d,c⟩ := a.data ⟨i,j⟩
  have q (i : Fin n) : Selected x' n k i ↔ Selected x n k i := Set.ext_iff.mp a.1.symm i
  have m := h.old.pos k u
  have b := h.cur.pos k (u.trans_eq h.count)
  refine ⟨⟨q,fun i _ => ⟨i,rfl⟩,fun i => ?_,?_⟩,fun i y => c i ((q i).mp y)⟩
  · change (x.tape.2.1.2 k).1 = i.val ↔ (x'.tape.2.1.2 k).1 = i.val
    rw [e]
  exact (Int.toNat_of_nonneg m.le).symm.trans
    ((congrArg Nat.cast d).trans (Int.toNat_of_nonneg b.le))

theorem sync [NeZero n] (u : k ≤ x.count) :
    Vote.Sync x x' (Function.Embedding.refl (Fin n)) Set.univ k k := by
  induction k with
  | zero => exact Vote.Sync.start (fun _ _ y => y) (fun i _ => h.prices i)
  | succ k ih =>
    exact (ih (Nat.le_of_succ_le u)).step u
      (Nat.lt_of_lt_of_eq (show k < x.count from u) h.count) (h.facts u).1

theorem wins [NeZero n] (q : k < x.count) (v : Wins x n k) : Wins x' n k := by
  intro j t i e a b
  obtain ⟨m,g⟩ := h.facts q
  have z := h.sync q.le
  apply (z.high (a:=i) (b₀:=j) (Set.mem_univ _) (Set.mem_univ _)).mp
  apply v _ ((m.pin j).mpr t) _ ((m.area i).mp e)
  · rw [z.price _ (Set.mem_univ _),z.price _ (Set.mem_univ _)]
    exact a
  exact (g _ e).symm ▸ b

theorem rated [NeZero n] (v : Vote.Rated x n) : Vote.Rated x' n := by
  apply rank_of_wins
  · intro k d
    have g := d.trans_eq h.count.symm
    exact h.wins g (v.wins k g)
  intro k d
  obtain ⟨i,_,g⟩ := h.cur.named k d
  exact ⟨i,g⟩

end Twin


end NR15.Cedar
