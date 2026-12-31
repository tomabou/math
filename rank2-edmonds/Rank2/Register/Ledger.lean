import Rank2.History.Answer

/-! Proof of origin for every live record, and persistence under
a batch of further requests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K} {I J : Type}
    {R : Matrix (Line m) J K} {t : Handle m} {a a' a'' : Shelf m k}
    {Y : Archive k} {u : Fin d → K}

abbrev Log (m : ℕ) (K : Type) := Book m (Handle m) K
abbrev Cover (m : ℕ) := Page m (Handle m)
abbrev Policy (m : ℕ) := Clause m (Handle m)

variable {l l' l'' : Log m K}

structure Records (B : Mid m K) (D : Matrix (Line m) J K) (l : Log m K) : Prop where
  proper : ∀ e r, l.recs e = some r → Genuine B D r.origin.past (r.ends.eqn (l.raw e))
  accounted : ∀ e r, l.recs e = some r → ∀ v, l.flat.In v → Clip B D r.origin.past v

structure Ledger (g : Gauge K) (b : ℕ) (B : Mid m K) (D : EntryTable m 2 K)
    (a : Shelf m k) (n : ℕ) (l : Log m K) : Prop where
  sound : l.Sound g b
  cited : Records B D l
  well : ∀ e r, l.recs e = some r → a.Well n r.origin
  root : a.Well 0 (seed m)

theorem Records.replace (hr : Records B D l) (hd : Share D R) : Records B R l :=
  ⟨fun _ _ he => (hr.proper _ _ he).replace hd,
    fun _ _ he _ hv => hd.clip.mp (hr.accounted _ _ he _ hv)⟩

theorem fresh_ledger (hk : 0 < k) (hb : 2 ≤ b) :
    Ledger g b B D (Shelf.init m k) 0 (Book.fresh m (Handle m) K) :=
  ⟨Book.fresh_ok g hb,⟨fun i r h => by contradiction,fun i r h => by contradiction⟩,
    fun i r h => by contradiction,Shelf.seeded hk⟩

def Prior (l l' : Log m K) := ∀ e r, l.recs e = some r → l'.recs e = some r ∧ l'.raw e = l.raw e

omit [Field K] in
theorem Prior.refl (l : Log m K) : Prior l l := fun _ _ h => ⟨h,rfl⟩

omit [Field K] in
theorem Prior.trans (hl : Prior l l') (hl' : Prior l' l'') : Prior l l'' := by
  intro e r he
  obtain ⟨h₀,h₁⟩ := hl _ _ he
  obtain ⟨h₂,h₃⟩ := hl' _ _ h₀
  exact ⟨h₂,h₃.trans h₁⟩

theorem Ledger.mono (hl : Ledger g b B D a n l) (hg : a.Grows a') (hn : n ≤ r) :
    Ledger g b B D a' r l :=
  ⟨hl.sound,hl.cited,fun _ _ he => (hg.keep (hl.well _ _ he)).mono hn,hg.keep hl.root⟩

theorem Ledger.add (hl : Ledger g b B D a n l) (ht : a.Well n t)
    (he : l.Added l' g b (Clip B D t.past) (Layout.tag B D t.past t)) :
    Ledger g b B D a n l' := by
  have cases' (i : Line m) (r : Policy m) (hi : l'.recs i = some r) :
      (l.recs i = some r ∧ l'.raw i = l.raw i) ∨
      (r.origin = t ∧ Genuine B D t.past (r.ends.eqn (l'.raw i))) := by
    cases hh : l.recs i with
    | none => exact Or.inr (he.new i r hh hi)
    | some s =>
      obtain ⟨hs,hv⟩ := he.prior i s hh
      cases Option.some.inj (hi.symm.trans hs)
      exact Or.inl ⟨rfl,hv⟩
  refine ⟨he.sound,⟨?_,?_⟩,?_,hl.root⟩
  · intro i r hi
    rcases cases' i r hi with ⟨hr,hv⟩|⟨hr,hv⟩
    · rw [hv]; exact hl.cited.proper _ _ hr
    · rw [hr]; exact hv
  · intro i r hi v hv
    obtain ⟨h₁,h₂⟩ := (he.rep _).mp hv
    rcases cases' i r hi with ⟨hr,_⟩|⟨hr,_⟩
    · exact hl.cited.accounted _ _ hr v h₁
    · rw [hr]; exact h₂
  · intro i r hi
    rcases cases' i r hi with ⟨hr,_⟩|⟨hr,_⟩
    · exact hl.well _ _ hr
    · rw [hr]; exact ht

end Rank2.Local.History
