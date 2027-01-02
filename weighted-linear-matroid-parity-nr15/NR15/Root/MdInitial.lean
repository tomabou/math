import NR15.Root.MdBallot
import NR15.Laurel.Build
import NR15.Laurel.Retain
import NR15.Cedar.Narrow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}


open NR15.Laurel NR15.Root.Weave NR53.Postorder NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid NR53.Branched.UpperFile
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}
theorem line (z : Upper.Taped (Refill.tag y n).Known θ o γ ρ π p s P A)
    (f : (Refill.tag y n).Fresh o γ.zone) (cost : ∀ i ∈ γ.zone, π i = y.table.2 i.val)
    (i : Fin n) (m : i ∈ γ.zone) : y.price n (o+γ.nodes) i = p i := by
  induction z with
  | real r => exact Old.previous r f cost i m
  | cut _ _ _ p _ =>
    rw [Upper.nodes,Nat.add_zero,Refill.File.price,Refill.before f m]
    exact (cost i m).symm.trans (p i m)
  | @merge o γ η _ _ _ _ _ _ _ _ u v d t w =>
    rw [Upper.nodes,← Nat.add_assoc]
    rcases m with l|l
    · have h := Refill.after v.span (Nat.le_add_right _ _) (Set.disjoint_left.mp d l)
      rw [Refill.File.price,h]
      exact t (f.sub Set.subset_union_left) (fun i e => cost i (.inl e)) l
    exact w (f.next d u.span) (fun i e => cost i (.inr e)) l
  | raise _ _ _ _ _ _ _ _ _ e t =>
    rw [Upper.nodes,← Nat.add_assoc]
    exact (raised e m (t f cost m)).price
  | adjust _ _ e t =>
    exact (t f (fun i a => (e i a).1.trans (cost i a)) m).trans (e i m).2.1

theorem laws (q : Upper.Taped (Refill.tag x n).Known θ o γ ρ π p s P A)
    (f : (Refill.tag x n).Fresh o γ.zone) (y : ∀ i ∈ γ.zone, π i = x.table.2 i.val)
    (u : o ≤ k) (d : k < o+γ.nodes) : Law n x k := by
  induction q with
  | real w => exact law w f y u d
  | cut => rw [Upper.nodes] at d; omega
  | @merge o a b _ _ _ _ _ _ _ _ l _ z i j =>
    rw [Upper.nodes,← Nat.add_assoc] at d
    rcases lt_or_ge k (o+a.nodes) with h|h
    · exact i (f.sub Set.subset_union_left) (fun i g => y i (.inl g)) u h
    exact j (f.next z l.span) (fun i g => y i (.inr g)) h d
  | @raise o a _ _ p _ _ _ l j v hv _ c _ held al _ _ off _ _ g ih =>
    rw [Upper.nodes,← Nat.add_assoc] at d
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|e
    · have r (i : Fin n) : x.vectors (o+a.nodes) i.val = v i :=
        (rectangle_in x.vectors g.valid i.isLt).symm.trans (congrFun g.row i)
      have h := line c f y
      have z : pivot n x (o+a.nodes) = j := Old.known_pin g
      constructor
      · rw [z];exact g.pin
      · rw [z];exact (g.area j).mpr held
      · rw [z,r,hv]
      · intro i t;rw [r];exact off i (mt (g.area i).mpr t)
      · rw [z,h _ held];exact g.base.symm
      intro i w
      by_cases e : j = i
      · rw [z,e]
      rw [r] at w
      have m : i ∈ a.zone := by by_contra b;exact w (off i b)
      rw [z,h _ held,h _ m]
      exact (al.coeff i (by simpa [Wedge.offset,Skew.axis,Pi.single_apply,e,Ne.symm e] using w)).1
    exact ih f y u e
  | adjust _ _ h ih => exact ih f (fun i e => (h _ e).1.trans (y _ e)) u d


theorem narrow (a : Upper.Taped (Refill.tag x n).Known θ k γ ρ π p s P A)
    (f : (Refill.tag x n).Fresh k γ.zone) (y : ∀ i ∈ γ.zone, π i = x.table.2 i.val)
    (q : θ = true) (u : k ≤ t) (d : t < k+γ.nodes) : Narrow x n t := by
  induction a with
  | real w => exact bounded w f y q u d
  | cut => rw [Upper.nodes] at d; omega
  | @merge o a b _ _ _ _ _ _ _ _ c _ z i j =>
    rw [Upper.nodes,← Nat.add_assoc] at d
    rcases lt_or_ge t (o+a.nodes) with h|h
    · exact i (f.sub Set.subset_union_left) (fun i g => y i (.inl g)) u h
    exact j (f.next z c.span) (fun i g => y i (.inr g)) h d
  | @raise o a _ _ p _ _ _ l j v _ _ c _ held _ _ _ _ range _ g ih =>
    rw [Upper.nodes,← Nat.add_assoc] at d
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|e
    · intro k p₀ i m nz
      have h : k = j := Fin.ext (p₀.symm.trans g.pin)
      subst k
      have r : x.vectors (o+a.nodes) i.val = v i :=
        (rectangle_in x.vectors g.valid i.isLt).symm.trans (congrFun g.row i)
      have h := line c f y
      rw [h _ ((g.area i).mp m),h _ held,show (x.flags (o+a.nodes)).2.2.2.1 = l from g.time]
      exact range q i (r ▸ nz)
    exact ih f y u e
  | adjust _ _ h ih => exact ih f (fun i e => (h _ e).1.trans (y _ e)) u d


def clean (n : ℕ) (x : Refill.File F) (Δ : Set (Fin n)) :=
  {k | k < x.count ∧ ∀ i ∈ arm n x k, i ∉ Δ}

theorem supplied (w : Upper.Kept (Refill.tag x n).Known true 0 γ ρ π p s P A)
    (g : x.count = γ.nodes) (a : ∀ i ∈ γ.zone, x.table.2 i.val = π i)
    (r : Vote.Rated x n) (Δ : Set (Fin n)) : Initial x n (clean n x Δ) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro k h l z i d e
    refine ⟨z.trans h.1,fun j m => h.2 j ?_⟩
    exact (w.taped.span.nested l k (Nat.zero_le _) z.le
      (by rw [Nat.zero_add,← g];exact h.1)).resolve_right (fun y => y i e d) j m
  intro k h
  exact ⟨r.wins _ h.1,narrow w.taped (by intro i w;omega) (fun i m => (a i m).symm) rfl
    (Nat.zero_le _) (by rw [Nat.zero_add,← g];exact h.1)⟩

end NR15.Root.Labels
