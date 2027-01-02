import NR15.Flag.RTFold

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


open Wedge.Spin.Fold
variable {a₀ b₀ : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
  {S A : Finset (Fin n)} {g t h : ℤ}
open NR15.Coat

theorem tiny_below (e : L ⊆ Y₀) (m : i ∈ L) (q : Tiny Y₀) : Tiny L := by
  obtain ⟨x,y,rfl⟩ := q
  by_cases u : x ∈ L
  · by_cases v : y ∈ L
    · exact ⟨x,y,Set.Subset.antisymm e (by simp [u,v,Set.insert_subset_iff])⟩
    refine ⟨x,x,Set.ext fun k => ?_⟩
    simp
    exact ⟨fun h => (Set.mem_insert_iff.mp (e h)).resolve_right
      (fun t => v ((Set.mem_singleton_iff.mp t) ▸ h)),fun t => t.symm ▸ u⟩
  have a : ∀ z ∈ L, z = y := fun z r => Set.mem_singleton_iff.mp
    ((Set.mem_insert_iff.mp (e r)).resolve_left (fun k => u (k ▸ r)))
  refine ⟨y,y,Set.ext fun k => ?_⟩
  have c : y ∈ L := a i m ▸ m
  simp [show k ∈ L ↔ k = y from ⟨a k,fun z => z.symm ▸ c⟩]

def chip (u : Route F n Y) (m : ℕ) (i : Fin n)
    (S A : Finset (Fin n)) (g t : ℤ) (k : ℕ) : ℕ :=
  if ¬Tiny (u.zone k) ∧ k ∈ hits u m i S A g t then 1 else 0

theorem paid_here (q : RunsTo u color m) (w : Quoted u m κ)
    (v : xs.length < m) (r : Fold.Has (orderTag n κ) xs.length a₀) (p : i ∈ A)
    (e : i ∈ a₀.domain → ¬Tiny a₀.domain → h = crown u m i (xs.length+1)) :
    costAt i S A g t h a₀ = chip u m i S A g t xs.length := by
  obtain ⟨x,y,z,d,_⟩ := priced (xs:=xs) q w v r
  simp only [costAt, chip, hits_mem, x, front, y, d, z]
  by_cases u₀ : Tiny a₀.domain
  · simp [u₀]
  by_cases b₀ : i ∈ a₀.domain
  · have a := e b₀ u₀
    rw [crown,u.tall_next,x,ite_eq_left b₀,z] at a
    simp only [u₀,not_false_eq_true,b₀,true_and,v,crown,u.tall_next,x,↓reduceIte,z]
    refine if_congr ?_ rfl rfl
    constructor <;> rintro ⟨s,t₀,l,r₀⟩ <;> exact ⟨s,by omega,by omega,by omega⟩
  have b : signature S a₀.domain ≠ A := fun r => b₀ (live p r)
  simp [b₀,b]

theorem chips (q : RunsTo u color m) (w : Quoted u m κ)
    (v : xs.length ≤ m) (r : Read (orderTag n κ) 0 xs) (p : i ∈ A)
    (e : ∀ k < xs.length, i ∈ u.zone k → ¬Tiny (u.zone k) → h = crown u m i xs.length) :
    charges i S A g t h xs = ∑ k ∈ range xs.length, chip u m i S A g t k := by
  induction xs generalizing h with
  | nil => simp [charges]
  | cons a xs ih =>
    rw [Read,zero_add] at r
    rw [List.length_cons] at v e ⊢
    have x := (priced (xs:=xs) q w v r.1).1
    rw [charges,sum_range_succ,add_comm,
      paid_here (xs:=xs) q w v r.1 p (by rw [← x];exact e _ (Nat.lt_succ_self _))]
    congr 1
    apply ih (Nat.le_of_succ_le v) r.2
    intro k b r₀ t₀
    have y := e k (Nat.lt_succ_of_lt b) r₀ t₀
    rw [y,added,← x,← (priced (xs:=xs) q w v r.1).2.2.1,crown,crown,u.tall_next]
    by_cases p₀ : i ∈ u.zone xs.length
    · have y : ¬Tiny (u.zone xs.length) := fun s =>
        t₀ (tiny_below (nested_zone q b.le v r₀ p₀) r₀ s)
      simp [y,p₀]; omega
    simp [p₀]


end NR15.Flag.RT
