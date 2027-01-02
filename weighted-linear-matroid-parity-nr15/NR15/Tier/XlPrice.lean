import NR15.Tier.XkTrim
import NR15.Tier.XeTone
import NR15.Tier.XfCurve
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


theorem Age.fits (x : Age u i k h) (d : h < u.tall m i) : k < m := by
  by_contra! b
  exact d.not_ge ((tall_increasing u i b).trans x.start)

theorem price_match (q : RunsTo u color m) (r : RunsTo u' color m')
    (e : k ≤ m) (t : l' ≤ m') (a : u.tall k i = u'.tall l' i)
    (p : u.price 0 i = u'.price 0 i)
    (s : ∀ o < k, ∀ b < l', ∀ h, Age u i o h → Age u' i b h → u.top o = u'.top b) :
    u.price k i = u'.price l' i := by
  have d : minutes u k i = minutes u' l' i := by
    rw [minutes,minutes,← a]
    refine sum_congr rfl ?_
    intro z g
    have h : (z:ℤ) < u.tall k i := by have := mem_range.mp g;omega
    have y : 0 ≤ (z:ℤ) := by omega
    obtain ⟨v,b,w⟩ := Age.exists y h
    obtain ⟨v',b',w'⟩ := Age.exists y (h.trans_eq a)
    have x := s _ b _ b' _ w w'
    refine if_congr ⟨?_,?_⟩ rfl rfl
    · rintro ⟨j,f,z,a⟩
      rw [z.unique w,x] at a
      exact ⟨_,b',w',a⟩
    rintro ⟨j,f,z,a⟩
    rw [z.unique w',← x] at a
    exact ⟨_,b,w,a⟩
  have x := minutes_total (u:=u) (m:=k) (i:=i) (color:=color)
    (fun _ h => q _ (h.trans_le e))
  have y := minutes_total (u:=u') (m:=l') (i:=i) (color:=color)
    (fun _ h => r _ (h.trans_le t))
  omega

theorem price_below (q : RunsTo u color m) (r : RunsTo u' color m')
    (e : k ≤ m) (t : l' ≤ m') (a : u.tall k i = u'.tall l' i)
    (p : u.price 0 i = u'.price 0 i)
    (g : ContainedBelow u m u' m' i (u.tall k i)) :
    u.price k i = u'.price l' i := by
  refine price_match q r e t a p ?_
  intro o w b _ h x y
  obtain ⟨l,_,s,u⟩ := g o (w.trans_le e) h (x.end_height w) x
  rw [← s.unique y]
  exact u.top

theorem price_echo (q : RunsTo u color m) (r : RunsTo u' color m')
    (e : k ≤ m) (t : l' ≤ m') (a : u.tall k i = u'.tall l' i)
    (p : u.price 0 i = u'.price 0 i) (g : Coat.Echo u m u' m' i) :
    u.price k i = u'.price l' i := by
  refine price_match q r e t a p ?_
  intro o w b _ h x y
  obtain ⟨l,_,s,h⟩ := g.same o (w.trans_le e) h x
  rw [← s.unique y]
  exact congrArg Prod.snd h

end NR15.Radius
