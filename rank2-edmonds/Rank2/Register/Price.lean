import Rank2.Register.Ledger

/-! Charge for a query and all of its insertions. It includes the
difference of two nonnegative reserves, so successive inequalities
can be added without bounding a branch by a worst-case charge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K} {I J : Type}
    {R : Matrix (Line m) J K} {t : Handle m} {a a' a'' : Shelf m k}
    {Y : Archive k} {u : Fin d → K}
variable {l l' l'' : Log m K} {v : Shelf.Cache k N K}
    {f : Square.Routine d (slots k) 2} {L : ℕ[X]} {D₀ ε r₀ : ℝ}

def costUnit (D ε : ℝ) (k : ℕ) := D * (width (slots k):ℝ)^(3/2+ε)

def base (D ε : ℝ) (k : ℕ) :=
  (Shelf.readW k:ℝ) + 3 + D*(width (slots k):ℝ)^(9/4+ε) + costUnit D ε k * rate k

def toll (D ε : ℝ) (k : ℕ) := base D ε k + 92*(slots k:ℝ)

def stored (D ε : ℝ) (a : Shelf m k) := costUnit D ε k * a.reserve

def purse (D ε : ℝ) (a : Shelf m k) (l : Log m K) :=
  stored D ε a + (58*(m:ℝ)+2)*l.left

theorem Shelf.Posted.pay {t' : Handle m}
    (ha : Shelf.Posted a a' t t' S Y) (hd : 0 < D₀) (ε : ℝ) :
    a.effort t Y D₀ ε + stored D₀ ε a' ≤ base D₀ ε k + stored D₀ ε a := by
  have hs : (a'.reserve:ℝ) + a.drop t Y ≤ (a.reserve:ℝ) + rate k := by exact_mod_cast ha.cost
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ costUnit D₀ ε k by unfold costUnit; positivity)
  unfold effort Station.charge stored base costUnit
  unfold drop costUnit at hh
  linarith only [hh]

theorem price (hd : 0 < D₀) (ε : ℝ)
    (ha : Shelf.Posted a a' t (a.child t S) S Y) (hl : l'.left ≤ l.left) :
    a.effort t Y D₀ ε + ((92*slots k + (58*m+2)*(l.left-l'.left):ℕ):ℝ) +
    purse D₀ ε a' l' ≤ toll D₀ ε k + purse D₀ ε a l := by
  have hh := ha.pay hd ε
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl]
  push_cast
  unfold purse toll
  linarith

theorem purse_nn (hd : 0 < D₀) (ε : ℝ) (a : Shelf m k) (l : Log m K) :
    0 ≤ purse D₀ ε a l := by unfold purse stored costUnit; positivity

structure Wish (m : ℕ) where
  origin : Handle m
  extra : Area m

def Wish.area (w : Wish m) := w.origin.past ∪ w.extra

def Wish.Legal (w : Wish m) (a : Shelf m k) (n : ℕ) :=
  a.Well n w.origin ∧ w.extra.card ≤ packet k

def Promise (B : Mid m K) (D : EntryTable m 2 K) (q : List (Wish m)) (l : Log m K) :=
  ∀ w ∈ q, ∀ v, l.flat.In v → Clip B D w.area v

structure Dropped (l l' : Log m K) : Prop where
  prior : Prior l l'
  le : l'.left ≤ l.left
  less : ∀ v, l'.flat.In v → l.flat.In v

theorem Dropped.refl (l : Log m K) : Dropped l l :=
  ⟨Prior.refl _,le_rfl,fun _ h => h⟩

theorem Dropped.trans (h₁ : Dropped l l') (h₂ : Dropped l' l'') : Dropped l l'' :=
  ⟨h₁.prior.trans h₂.prior,h₂.le.trans h₁.le,fun _ h => h₁.less _ (h₂.less _ h)⟩

end Rank2.Local.History
