import NR15.Tier.XnGate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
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


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat


theorem precedes (q : RunsTo u color m) (x : i ∈ u.zone k)
    (p : k < m) (_e : o ≤ m) :
    u.tall (k+1) i ≤ u.tall o i ↔ k < o := by
  refine ⟨?_,fun b => tall_increasing u i b⟩
  intro h
  exact (Age.last q p x).fits (by omega)

theorem earlier_tags (f : ∀ j ∈ u'.zone l', Echo u m u' m' j)
    (s : Concise u' color m') (q : RunsTo u color m) (_r : RunsTo u' color m')
    (g : l' < m') (p : k < m)
    (b : Age u i k (u'.tall (l'+1) i - 1))
    (c : tagAt u k = tagAt u' l')
    (e : o < m) (v : tagAt u o = tagAt u' l') : o ≤ k := by
  have w : i ∈ u'.zone l' := (show u.zone k = u'.zone l' from congrArg Prod.fst c) ▸ b.live
  have x : i ∈ u.zone o := (show u.zone o = u'.zone l' from congrArg Prod.fst v).symm ▸ w
  have y := (repeats (f _ w) s q (show l'+1 ≤ m' from g) e x).mp ⟨_,Nat.lt_succ_self _,v⟩
  by_contra! z
  have m₀ : u.tall (k+1) i ≤ u.tall o i := tall_increasing u i z
  have m₁ := (Age.first q e x).stop
  have := b.stop
  omega

theorem original_cut (f : ∀ j ∈ u'.zone l', Echo u m u' m' j)
    (s : Concise u' color m') (q : RunsTo u color m) (r : RunsTo u' color m')
    (g : l' < m') :
    ∃ k < m, u.zone k = u'.zone l' ∧
      (∀ j ∈ u'.zone l', u.tall (k+1) j = u'.tall (l'+1) j) ∧
      Coat.Reading u (catalog u' (l'+1)) (u'.zone l') m (k+1) := by
  have w := (r _ g).held
  obtain ⟨k,p,b,c⟩ := preimage (f _ w) r g w
  have z : u.zone k = u'.zone l' := congrArg Prod.fst c
  have d (j) (h : j ∈ u'.zone l') : u.tall (k+1) j = u'.tall (l'+1) j := by
    obtain ⟨o,e,y,v⟩ := preimage (f _ h) r g h
    have a := earlier_tags f s q r g p b c e v
    have a' := earlier_tags f s q r g e y v p c
    obtain rfl := le_antisymm a a'
    have l := (repeats (f _ h) s q (show l'+1 ≤ m' from g) e y.live).mp
      ⟨l',Nat.lt_succ_self _,v⟩
    have := y.stop
    omega
  refine ⟨_,p,z,d,p,by rw [← z];exact closed_after q p,?_⟩
  intro o e h
  rw [repeats (f _ h) s q (show l'+1 ≤ m' from g) e (q _ e).held,← d _ h]
  exact precedes q (q _ e).held e p

end NR15.Radius
