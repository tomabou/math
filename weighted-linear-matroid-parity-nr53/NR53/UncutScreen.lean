import NR53.UncutApply
import NR53.ViewLight
import NR53.AlarmMap

/-! One physical rectangle with internal entries supplies the price-filtered scan. The source row is located at address zero. Only controls of the frozen input partition are used for masking. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}

section
variable [Fintype U] {E : R.Resolution} {g : Guide E}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut

structure Depicts (m : ℕ) (C : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (f : Grid F) : Prop where
  source : ∀ i : Fin n, f 0 (i.val+1) = c i
  value : ∀ i k : Fin n, i.val < m → f (i.val+1) (k.val+1) = C i k

variable {v₀ : Held.Frame F}

theorem visible (b : Stacked R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f)
    (i k : Fin n) (t : i.val < z.1.1.1.1.1.2) :
    (if z.1.1.1.1.2.1 i.val = z.1.1.1.1.2.1 k.val then 0 else f (i.val+1) (k.val+1)) =
      z.1.1.1.1.2.2.1 i.val k.val := by
  have h := b.root.data.mat i k
  rw [edge,ite_eq_left t] at h
  rw [h,g.value i k t,b.root.data.hub,b.root.data.hub]
  simp only [Fin.val_inj]
  split
  next l => exact (b.clean i k ((home_iff _ _ _).mp l)).symm
  next l => exact q.exterior l

theorem drawn (b : Stacked R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f)
    (p : Held.Online.Picture v₀ f) (l : Held.Stored v₀ b₀)
    (u : z.1.1.1.1.1.2+1 ≤ v₀.1.1) (v : n+1 ≤ v₀.1.2) :
    Scope.Drawn b₀ z.1.1 v₀ := by
  refine Scope.drawn_of_picture l p u (by rw [b.root.data.length];exact v) ?_
  intro i a k t _
  exact visible b q g ⟨i,a.trans_le b.root.data.bound⟩ ⟨k,t.trans_eq b.root.data.length⟩ a

theorem before_clock (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f) :
    Alarm.Between (armed z) f := by
  constructor
  · intro i b
    let l : Fin n := ⟨i,b.trans_eq w.state.root.data.length⟩
    exact (g.source l).trans (w.view.source w.state.root.data.input l).symm
  intro j a i b h
  let t : Fin n := ⟨j,a.trans_le w.state.root.data.bound⟩
  let l : Fin n := ⟨i,b.trans_eq w.state.root.data.length⟩
  have u : w.guide.point t ≠ w.guide.point l := by
    change markAt (contact z) t.val ≠ markAt (contact z) l.val at h
    rw [w.view.pin,w.view.pin] at h
    exact fun e => h (congrArg Fin.val e)
  have v := q.shift w.guide D.form z.1.1.1.1 w.state.root.data.mat (elapsed z)
  refine (g.value t l a).trans ((v.exterior (mt w.guide.joined.mp u)).trans ?_)
  rw [Guide.outside,of_apply,ite_eq_left u]
  exact (w.view.pulled w.state.root.data.mat t l).symm

end Uncut
end

/-! Encode one family of simultaneous additions on the augmented rectangle. Zero coefficients use their own addresses so no unused reference can go beyond the row array. -/
section
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
variable {d : Held.Offset F} {α : Fin n → Fin n}

def pointer (i k : ℕ) (c : F) : ℕ × F := (if c = 0 then i else k,c)

structure Directions (m : ℕ) (α : Fin n → Fin n) (c : Fin n → F)
    (d : Held.Offset F) : Prop where
  start : d 0 = (0,0)
  entry : ∀ i : Fin n, d (i.val+1) = pointer (i.val+1) ((α i).val+1) (c i)
  center : ∀ i, c (α i) = 0
  side : ∀ i, c i ≠ 0 → i.val < m → (α i).val < m

namespace Directions
variable (g : Directions m α c d)
include g

theorem bounds {k : ℕ} (u : k ≤ n) (h : ∀ i, c i ≠ 0 → i.val < k → (α i).val < k) :
    Held.FixedSources (k+1) d := by
  constructor
  · intro i l
    cases i with
    | zero => rw [g.start];exact Nat.succ_pos k
    | succ i =>
      let j : Fin n := ⟨i,(Nat.lt_of_succ_lt_succ l).trans_le u⟩
      rw [g.entry j]
      simp only [pointer]
      split
      · exact l
      next q => exact Nat.succ_lt_succ (h j q (Nat.lt_of_succ_lt_succ l))
  intro i l
  cases i with
  | zero => simp [g.start]
  | succ i =>
    let j : Fin n := ⟨i,(Nat.lt_of_succ_lt_succ l).trans_le u⟩
    rw [g.entry j]
    simp only [pointer]
    split
    next q => rw [g.entry];exact q
    · rw [g.entry];exact g.center j

theorem rows (l : m ≤ n) : Held.FixedSources (m+1) d := g.bounds l g.side
theorem cols : Held.FixedSources (n+1) d := g.bounds le_rfl (fun i _ _ => (α i).isLt)

theorem action {v : Fin n → F} (q : Depicts m C v f) :
    Depicts m (change C (offsetMap α c)) (fun i => v i + c i * v (α i))
      (Held.after f d d) := by
  constructor
  · intro i
    rw [Held.after_at,g.start,g.entry]
    by_cases h : c i = 0 <;> simp [pointer,h,q.source]
  intro i k t
  rw [Held.after_at,g.entry,g.entry,change,of_apply,offset_entry]
  by_cases h : c i = 0
  · by_cases e : c k = 0 <;> simp [pointer,h,e,q.value i _ t]
  have b := g.side i h t
  by_cases e : c k = 0
  · simp [pointer,h,e,q.value i _ t,q.value (α i) _ b]
  simp only [pointer,ite_eq_right h,ite_eq_right e,q.value i _ t,q.value (α i) _ b]
  ring

end Directions

end Uncut
end

end NR53.Phys
