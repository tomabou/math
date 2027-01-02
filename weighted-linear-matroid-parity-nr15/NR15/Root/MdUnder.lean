import NR15.Root.MdFloor
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

open NR15.Tier.Track
variable {c₀ : ℕ → Option ℤ} {w : Set (Fin n) → Prop}
local notation "old₀" => orderTag n κ
local notation "new₀" => orderTag n (clip n κ m)
def extend (m : Mem Bool) (c₀ : ℕ → Option ℤ) :=
  fun k => if m k then c₀ (idx m k) else none

theorem edge (v : Raw n χ κ D p₀)
    (a : Down n κ (fun k => m k = true))
    (e : k < κ.1) (b : m k = true)
    (h : Edge (new₀) (idx m k) t) :
    ∃ l < κ.1, m l = true ∧ idx m l = t ∧ Edge (old₀) k l := by
  obtain ⟨i,r,w,u,q,z⟩ := h
  obtain ⟨g,y,f⟩ := listed m (show t < idx m κ.1 from u)
  let l := pos m κ.1 t
  change l < κ.1 at g
  change m l = true at y
  change idx m l = t at f
  rw [← f] at w q z
  have h₀ (j) (w : j < κ.1) (r : m j = true) :
      (new₀).zone (idx m j) i ↔ (old₀).zone j i :=
    Set.ext_iff.mp (zone_exact (n:=n) (κ:=κ) (m:=m) w r) i
  refine ⟨l,g,y,f,i,(h₀ _ e b).mp r,?_,g,(h₀ _ g y).mp q,?_⟩
  · exact lt_of_not_ge (fun d => (not_lt_of_ge (increasing m d)) w)
  intro j t₀ t₁ d
  have u₀ := t₁.trans g
  have b₁ := a j u₀ l g (v.nested t₁.le g d ((h₀ _ g y).mp q)) y
  exact z (idx m j) (saved_at t₀ b).1 (saved_at t₁ b₁).1 ((h₀ j u₀ b₁).mpr d)

theorem kept_link (v : Raw n χ κ D p₀) (a : Down n κ (fun k => m k = true))
    (e : k < κ.1) (b : m k = true)
    (h : linked (new₀) c₀ (idx m k)) :
    linked (old₀) (extend m c₀) k := by
  have w : extend m c₀ k = c₀ (idx m k) := ite_eq_left b
  rcases h with h|⟨t,g,y⟩
  · exact Or.inl (w.trans h)
  obtain ⟨l,_,z,r,d⟩ := edge v a e b g
  have u : lengthAt (new₀) (idx m k) = lengthAt (old₀) k := by
    change ((clip n κ m).2.1.2 (idx m k)).2.2.2.1 = _
    rw [flag_exact e b];rfl
  refine Or.inr ⟨l,d,?_⟩
  rw [w,← u,y,extend,ite_eq_left z,r]

theorem tally_clip (v : Raw n χ κ D p₀) (a : Down n κ (fun k => m k = true))
    (e : k < κ.1) (b : m k = true) :
    tally (new₀) c₀ (idx m k) ≤ tally (old₀) (extend m c₀) k := by
  have w : extend m c₀ k = c₀ (idx m k) := ite_eq_left b
  have u : (new₀).flags (idx m k) = (old₀).flags k := flag_exact e b
  simp only [Height.tally,w,NR15.Height.beginAt,NR15.Height.lengthAt,u]
  by_cases f : linked (new₀) c₀ (idx m k)
  · rw [ite_eq_left f,ite_eq_left (kept_link v a e b f)]
  rw [ite_eq_right f]
  split <;> omega

theorem tally_all (v : Raw n χ κ D p₀) (a : Down n κ (fun k => m k = true))
    (u : k ≤ κ.1) (c₀ : ℕ → Option ℤ) :
    ∑ l ∈ range (idx m k), tally (new₀) c₀ l ≤
      ∑ l ∈ range k, tally (old₀) (extend m c₀) l := by
  induction k with
  | zero => rw [show idx m 0 = 0 from rfl];simp
  | succ k ih =>
    rw [sum_range_succ _ k]
    have y := ih (Nat.le_of_succ_le u)
    rcases eq_or_ne (m k) true with b|b
    · rw [rank_yes _ _ b,sum_range_succ]
      exact add_le_add y (tally_clip v a u b)
    rw [rank_no _ _ b,NR15.Height.idle _ (show extend m c₀ k = none from ite_eq_right b),add_zero]
    exact y

theorem limited (v : Raw n χ κ D p₀) (a : Down n κ (fun k => m k = true))
    (e : Spin.Kept (new₀).Known true 0 α π P σ T E)
    (l : (clip n κ m).1 = α.nodes)
    (y : ∀ c, Touches (old₀) c {i | i ∈ Z} → ∑ k ∈ range κ.1, tally (old₀) c k ≤ (q:ℤ)) :
    Limited (new₀) α Z (q:ℤ) := by
  intro c g
  apply le_trans (tally_all v a le_rfl c)
  apply y
  intro k d p
  have b : m k = true := by
    by_contra z
    exact p (ite_eq_right z)
  have t : idx m k < (clip n κ m).1 := (saved_at (show k < κ.1 from d) b).1
  have h₀ : c (idx m k) ≠ none := fun x => p ((ite_eq_left b).trans x)
  have h₁ := g _ t (fun i => zone_sub e (Nat.zero_le _) (by rw [Nat.zero_add,← l];exact t)) h₀
  obtain ⟨i,r,w⟩ := h₁
  exact ⟨i,r,(Set.ext_iff.mp (zone_exact (n:=n) (κ:=κ) (m:=m) d b) i).mp w⟩

end NR15.Root.Tidy
