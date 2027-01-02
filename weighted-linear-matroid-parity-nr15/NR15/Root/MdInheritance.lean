import NR15.Root.MdInitial
import NR15.Root.MdClipped
import NR15.Cedar.Blank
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

open NR15.Root.Tidy NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
variable {ν κ : Replace.Packet F} {m : Mem Bool}
local notation "idn" => Function.Embedding.refl (Fin n)
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

theorem cropped_vote (x₀ : x.tape = κ) (y₀ : y.tape = clip n κ m)
    (u : k < κ.1) (v : m k = true) :
    Vote.Match x y (idn) k (idx m k) ∧
    ∀ i : Fin n, x.vectors k i.val = y.vectors (idx m k) i.val := by
  have f : y.flags (idx m k) = x.flags k := by
    change y.tape.2.1.2 _ = x.tape.2.1.2 _
    rw [x₀,y₀,flag_exact u v]
  refine ⟨⟨?_,fun j _ => ⟨j,rfl⟩,fun i => by rw [f];rfl,by rw [f]⟩,?_⟩
  · intro i
    change i ∈ Old.area n y.tape (idx m k) ↔ i ∈ Old.area n x.tape k
    rw [x₀,y₀,zone_exact u v]
  intro i
  change x.tape.2.2 k i.val = y.tape.2.2 (idx m k) i.val
  rw [x₀,y₀,col_exact u v]

theorem cropped_prefix (x₀ : x.tape = κ) (y₀ : y.tape = clip n κ m)
    (f : ∀ i ∈ Z, x.table.2 i.val = y.table.2 i.val)
    (u : k ≤ κ.1)
    (v : ∀ t < k, m t ≠ true → Disjoint Z (Old.area n κ t)) :
    Vote.Sync x y (idn) Z k (idx m k) := by
  have len : x.count = κ.1 := by change x.tape.1 = _;rw [x₀]
  have nt : y.count = idx m κ.1 := by change y.tape.1 = _;rw [y₀];rfl
  induction k with
  | zero => exact Vote.Sync.start (fun _ _ z => z) f
  | succ k ih =>
    have r := ih (Nat.le_of_succ_le u) (fun t h => v t (by omega))
    rcases eq_or_ne (m k) true with h|h
    · rw [rank_yes _ _ h]
      exact r.step (by omega) ((saved_at u h).1.trans_eq nt.symm)
        (cropped_vote x₀ y₀ u h).1
    rw [rank_no _ _ h]
    refine r.left (by omega) ?_
    intro i z a
    change i ∈ Old.area n x.tape k at a
    rw [x₀] at a
    exact Set.disjoint_left.mp (v k (Nat.lt_succ_self _) h) z a

theorem cropped_win (x₀ : x.tape = κ) (y₀ : y.tape = clip n κ m)
    (u : k < κ.1) (v : m k = true)
    (f : ∀ i ∈ Old.area n κ k, x.table.2 i.val = y.table.2 i.val)
    (d : ∀ t < k, m t ≠ true → Disjoint (Old.area n κ k) (Old.area n κ t))
    (e : Old.pin n κ k ∈ Old.area n κ k)
    (w : Wins x n k) : Wins y n (idx m k) := by
  intro j h i g a b
  obtain ⟨r,c⟩ := cropped_vote x₀ y₀ u v
  have z := cropped_prefix x₀ y₀ f u.le d
  have pin : (x.flags k).1 = j.val := (r.pin j).mpr h
  have q : (κ.2.1.2 k).1 = j.val := by rw [← x₀];exact pin
  have qj : j ∈ Old.area n κ k := by
    simpa [Old.pin,q,j.isLt] using e
  have qi : i ∈ Old.area n κ k := by rw [← x₀];exact (r.area i).mp g
  apply (z.high qi qj).mp
  apply w j pin _ ((r.area i).mp g)
  · have p := z.price _ qi
    have t := z.price _ qj
    exact p.trans (a.trans t.symm)
  change x.vectors k i.val ≠ 0
  rw [c i]
  exact b

def Coherent (n : ℕ) (κ : Replace.Packet F) (π : Fin n → ℤ)
    (m : Mem Bool) (Z : Set (Fin n)) (p : Fin n → ℤ) :=
  ∀ k < κ.1, m k = true → Disjoint Z (Old.area n κ k) →
    (∀ i ∈ Old.area n κ k, π i = p i) ∧
    ∀ l < k, m l ≠ true → Disjoint (Old.area n κ k) (Old.area n κ l)

theorem valid_replica (π : Fin n → ℤ) (κ : Replace.Packet F) (i : Fin n) :
    (replica n π κ).table.2 i.val = π i :=
  dite_eq_left i.isLt

theorem each_win {Y : Set (Fin n)}
    (v : Upper.Kept (orderTag n ν).Known true 0 γ ρ p s (signs χ) P A)
    (e : ν.1 = γ.nodes)
    (q : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k)
    (con : Coherent n κ π m Z p)
    (u : Weave.Rated n κ Y π)
    (t : ν = clip n κ m)
    (b : y.tape = ν) (f : ∀ i ∈ γ.zone, y.table.2 i.val = p i)
    (d : k < ν.1) (empty : Disjoint Z (Old.area n ν k)) : Wins y n k := by
  subst ν
  let x := replica n π κ
  obtain ⟨r,w,a⟩ := listed m (show k < idx m κ.1 from d)
  let l := pos m κ.1 k
  have h : Old.area n (clip n κ m) k = Old.area n κ l := zone d
  rw [h] at empty
  obtain ⟨f₀,d₀⟩ := con _ r w empty
  have q₀ : Old.area n κ l ⊆ γ.zone := by
    rw [← h]
    exact fun _ a => v.taped.span.inside _ (Nat.zero_le _) (by rw [zero_add,← e];exact d) _ a
  have val := u x rfl (fun i _ => valid_replica _ _ _)
  have oh : Wins x n l := val.wins _ r
  rw [← a]
  exact cropped_win (x:=x) rfl b r w (fun i t =>
    (valid_replica π κ i).trans ((f₀ i t).trans (f i (q₀ t)).symm))
    d₀ (q _ r) oh



theorem initial {Y : Set (Fin n)}
    (v : Upper.Kept (orderTag n ν).Known true 0 γ ρ p s (signs χ) P A)
    (e : ν.1 = γ.nodes)
    (q : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k)
    (con : Coherent n κ π m Z p) (u : Weave.Rated n κ Y π)
    (t : ν = clip n κ m)
    (b : y.tape = ν) (f : ∀ i ∈ γ.zone, y.table.2 i.val = p i) :
    Initial y n (clean n y Z) := by
  have y₀ : Upper.Kept (Refill.tag y n).Known true 0 γ ρ p s (signs χ) P A := by
    rw [← b] at v;exact v
  have num : y.count = γ.nodes := by change y.tape.1 = _;rw [b,e]
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro k h l z i d e
    refine ⟨z.trans h.1,fun j m => h.2 j ?_⟩
    exact (y₀.taped.span.nested l k (Nat.zero_le _) z.le
      (by rw [Nat.zero_add,← num];exact h.1)).resolve_right (fun y => y i e d) j m
  intro k h
  refine ⟨each_win v e q con u t b f (by rw [e,← num];exact h.1) ?_,?_⟩
  · rw [← b]
    exact Set.disjoint_right.mpr h.2
  exact narrow y₀.taped (by intro i w;omega) (fun i w => (f i w).symm) rfl
    (Nat.zero_le _) (by rw [Nat.zero_add,← num];exact h.1)

theorem inherited {Y : Set (Fin n)}
    (v : Upper.Kept (orderTag n ν).Known true 0 γ ρ p s (signs χ) P A)
    (e : ν.1 = γ.nodes)
    (q : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k)
    (con : Coherent n κ π m ∅ p) (u : Weave.Rated n κ Y π)
    (t : ν = clip n κ m) :
    Weave.Rated n ν γ.zone p := by
  intro y b f
  have num : y.count = ν.1 := by change y.tape.1 = _;rw [b]
  apply rank_of_wins
  · intro k h
    exact each_win v e q con u t b f (h.trans_eq num) (Set.empty_disjoint _)
  intro k h
  exact ⟨_,Weave.names v e b k h⟩

theorem Coherent.exclude (skip : ∀ k < κ.1, m k ≠ true → Old.area n κ k ⊆ Z)
    (same : ∀ i ∉ Z, π i = p i) :
    Coherent n κ π m Z p := by
  intro k u _ sep
  exact ⟨fun i h => same i (Set.disjoint_right.mp sep h),
    fun l h s => sep.symm.mono_right (skip _ (h.trans u) s)⟩

theorem Coherent.closed (before : ∀ k < κ.1, m k = true →
    ∀ t < k, ∀ i ∈ Old.area n κ t, i ∈ Old.area n κ k → m t = true) :
    Coherent n κ π m ∅ π := by
  exact fun k h r _ => ⟨fun _ _ => rfl,fun t v b =>
    Set.disjoint_left.mpr fun i a g => b (before _ h r _ v i g a)⟩

end NR15.Root.Labels
