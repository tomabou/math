import WLMI.PivotBits.Actual
import WLMI.Reduction.TallRate

/-!
# The actual repeated compression of tall matrices

The uncompressed matrix of a prefix is needed only as a witness. Even a
list of blocks with repetitions has its summary bounded by a single
elimination on a subset of the original rows.
-/
noncomputable section
namespace WLMI.PivotBits
open Matrix Gauss Height Tall
variable {K : Type} [Field K] {r n m a b : ℕ}
    {g : Gauge K} {A : Mat K r n}

theorem rect_profile {B : Mat K n r} (h : Proper A B) : Profile (B*A) :=
  ⟨h.upper, fun i => (h.piv i).imp (fun hz => hz.mul A) id⟩

theorem unique_profile {P Q : Sq K n} (hp : Profile P) (hq : Profile Q)
    (he : SameRelations Q P) : P = Q := by
  have hf : Full Q Q := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [profile_fixed hq]; exact hq.1
    · rw [profile_fixed hq]; exact hq.2
    · rw [res,profile_fixed hq,profile_fixed hq,sub_self]
  rw [eq_of_relations hp he hf,profile_fixed hq]

def raw (A : Mat K r n) (w : List (Fin (blocks r n))) : Mat K (blocks r n * n) n :=
  .of fun i => if (finProdFinEquiv.symm i).1 ∈ w
    then piece A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 else 0

theorem raw_silent (w : List (Fin (blocks r n))) (x : Fin n → K) :
    silent (raw A w) id x ↔ ∀ i ∈ w, silent (piece A i) id x := by
  constructor
  · intro h i hi u
    simpa only [raw,Matrix.of_apply,Equiv.symm_apply_apply,ite_eq_left hi] using h (finProdFinEquiv (i,u))
  · intro h i
    obtain ⟨⟨v,u⟩,rfl⟩ := finProdFinEquiv.surjective i
    by_cases hv : v ∈ w
    · simpa only [raw,Matrix.of_apply,Equiv.symm_apply_apply,ite_eq_left hv] using h v hv u
    · simp only [raw,Matrix.of_apply,Equiv.symm_apply_apply,ite_eq_right hv,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

theorem raw_height (w : List (Fin (blocks r n))) (ha : Table g A b) :
    Table g (raw A w) b := by
  obtain ⟨d,hd,hb,hx⟩ := ha
  refine ⟨d,hd,hb,?_⟩
  intro i j
  rw [raw,Matrix.of_apply]
  split
  · unfold piece
    cases MM.inside r _ with
    | none => change g.short b (d*0); rw [mul_zero]; exact g.zero b
    | some a => exact hx a j
  · simpa using g.zero b

theorem silent_iff (M : Mat K m n) (x : Fin n → K) :
    silent M id x ↔ M *ᵥ x = 0 := by
  rw [funext_iff]
  simp [silent,mulVec,dotProduct,mul_comm]

/-- One generalized inverse suffices to bound the unique ordered summary. -/
theorem tall_single {P : Sq K n} (hp : Profile P)
    (he : ∀ x, silent A id x ↔ silent P id x)
    (ha : Table g A b) {m : ℕ} (hm : 0 < m) (hr : r ≤ m) (hn : n ≤ m) :
    Table g P (budget g (4*m) b+b+g.loss+r) := by
  let s := 2 ^ Nat.clog 2 m
  have hs : m ≤ s := Nat.le_pow_clog (by decide) _
  have ht : s ≤ 2*m := MM.padded_side (by decide) hm
  obtain ⟨f,hf,hsw⟩ := dyadic K (Nat.clog 2 m)
  let X := Gauss.resize s s A
  let B := Gauss.resize n r (f X)
  have hfull : Full A B := cropped (hr.trans hs) (hn.trans hs) (hf X)
  have eq : SameRelations (B*A) P := by
    intro x
    rw [← silent_iff,← silent_iff,Tall.retract hfull,he]
  rw [unique_profile hp (rect_profile hfull.toProper) eq]
  have hab : Table g B (budget g (4*m) b) := by
    obtain ⟨d,hd,hb,h⟩ := (Sequential.bound (hsw X) (ha.resize s s)).resize n r
    have h₁ : s+s ≤ 4*m := by omega
    have h₂ : budget g (s+s) b ≤ budget g (4*m) b :=
      Nat.mul_le_mul h₁ (Nat.add_le_add_left h₁ _)
    exact ⟨d,hd,g.mono h₂ hb,fun i j => g.mono h₂ (h i j)⟩
  have hh := product hab ha
  rw [Fintype.card_fin] at hh
  exact hh

variable [DecidableEq K]

theorem tall_prefix (E : Rect K (n+n) n a) (ha : Table g A b)
    (w : List (Fin (blocks r n))) :
    Table g (Matrix.of (w.foldr (appendRows E A) 0))
      (budget g (4*(r+n+1)) b + b + g.loss + (blocks r n * n)) := by
  apply tall_single (A:=raw A w) _ _ (raw_height w ha) (by omega) _ (by omega)
  · cases w with
    | nil =>
      refine ⟨fun _ _ _ => rfl,fun _ => .inl (fun _ => rfl)⟩
    | cons i w =>
      exact rect_profile
        (E.spec (Matrix.of (Half.join (w.foldr (appendRows E A) 0) (piece A i)))).toProper
  · intro x
    exact (raw_silent w x).trans (fold_iff E A w).symm
  · unfold blocks
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self r n
    omega

end WLMI.PivotBits
