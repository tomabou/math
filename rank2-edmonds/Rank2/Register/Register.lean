import Rank2.Register.Price
import Rank2.Process.Raw

/-! A registered batch narrows the current solution set. Its cost
is linear in its size, plus the change in the common purse. -/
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

abbrev Tag (m k : ℕ) := Shelf m k × Cover m
abbrev Source (d m k N : ℕ) := Both (Shelf.Input d m k N) (File m)
abbrev Label (d m k N : ℕ) (_ : Tag m k) := Source d m k N

def load (u : Fin d → K) (B : Mid m K) (D : EntryTable m 2 K)
    (v : Shelf.Cache k N K) (l : Log m K) : Source d m k N K := (((u,B,D),v),l.file)

def priceH (m h b : ℕ) := max h (Flat.tax m b)

structure Change (g : Gauge K) (b : ℕ) (B : Mid m K) (D : EntryTable m 2 K)
    (a : Shelf m k) (l : Log m K) (n : ℕ) (q : List (Wish m))
    (a' : Shelf m k) (l' : Log m K) (D₀ ε r : ℝ) : Prop where
  valid : a'.Valid
  ledger : Ledger g b B D a' (n+1) l'
  grows : a.Grows a'
  size : a'.size = a.size + q.length
  lost : Dropped l l'
  promise : Promise B D q l'
  cost : r + purse D₀ ε a' l' ≤ q.length*toll D₀ ε k + purse D₀ ε a l

def Applied (g : Gauge K) (h b : ℕ) (u : Fin d → K) (B : Mid m K) (D : EntryTable m 2 K)
    (a : Shelf m k) (l : Log m K) (n : ℕ) (q : List (Wish m))
    (D₀ ε : ℝ) (y : Tag m k) (p : Source d m k N K) (r : ℝ) :=
  ∃ v' l', p = load u B D v' l' ∧ y.2 = l'.page ∧ Shelf.Synced g h B D y.1 v' ∧
    Change g b B D a l n q y.1 l' D₀ ε r

variable {o : Wish m} {q : List (Wish m)} {s₀ : ℝ}

theorem Change.compose (h₁ : Change g b B D a l n [o] a' l' D₀ ε r₀)
    (h₂ : Change g b B D a' l' n q a'' l'' D₀ ε s₀) :
    Change g b B D a l n (o::q) a'' l'' D₀ ε (r₀+s₀) where
  valid := h₂.valid
  ledger := h₂.ledger
  grows := h₁.grows.trans h₂.grows
  size := by rw [h₂.size,h₁.size,List.length_singleton,List.length_cons];omega
  lost := h₁.lost.trans h₂.lost
  promise := by
    intro i hi v hv
    rcases List.mem_cons.mp hi with rfl|h
    · exact h₁.promise _ (List.mem_singleton_self _) v (h₂.lost.less v hv)
    · exact h₂.promise _ h v hv
  cost := by
    have ha := h₁.cost
    have hb := h₂.cost
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_add,Nat.cast_one,one_mul] at ha ⊢
    linarith

theorem add_change (hl : Ledger g b B D a (n+1) l) (hv : a.Well n o.origin)
    (hd : 0 < D₀)
    (hp : a.Posted a' o.origin (a.child o.origin o.extra) o.extra Y)
    (he : l.Added l' g b (Clip B D (a.proposed o.origin o.extra).area)
      (Layout.tag B D (a.proposed o.origin o.extra).area (a.child o.origin o.extra))) :
    Change g b B D a l n [o] a' l' D₀ ε
      (a.effort o.origin Y D₀ ε + ((92*slots k + (58*m+2)*(l.left-l'.left):ℕ):ℝ)) := by
  have hL := hl.mono hp.grows le_rfl
  refine ⟨hp.valid,hL.add (hp.stays _ hv) (by rw [Shelf.past];exact he),hp.grows,hp.size,
    ⟨he.prior,he.le,fun _ hx => ((he.rep _).mp hx).1⟩,?_,?_⟩
  · intro i hi v hh
    obtain rfl := List.mem_singleton.mp hi
    have hP := hp.keeps
    rw [Shelf.past] at hP
    exact ((he.rep _).mp hh).2.mono hP
  · simpa using price hd ε hp he.le
end Rank2.Local.History
