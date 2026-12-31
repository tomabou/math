import Rank2.Cued.Pass
import Rank2.Local.Contract

/-! Lift every rank bound and every rejected row through the
two-column compressor. There is no numerical specialization here. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

open Code Forest Internal
variable {z : Fin d → K} {D₂ : EntryTable m 2 K} {f : Jobs m} {r₀ : ℝ}
  {s s' : Shelf m k} {w₁ : Wish m}


theorem Clean.replace (hl : Clean g h B D₂ l) (hd : Share D₂ D) :
    Clean g h B D l := ⟨hl.sound,hl.cited.replace hd⟩

theorem Jobs.Valid.replace (hf : f.Valid k B D₂ l) (hd : Share D₂ D) :
    f.Valid k B D l :=
  ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,fun l' h₁ h₂ h₃ =>
    hf.2.2.2.2.2 l' h₁ h₂ fun w hw v hv => hd.clip.mpr (h₃ w hw _ hv)⟩

theorem Tight.replace (ht : Tight k B D₂ l f) (hd : Share D₂ D) :
    Tight k B D l f := by
  obtain ⟨G,hG,hg⟩ := ht
  refine ⟨G,hG,?_⟩
  intro j hj
  obtain ⟨S,hs⟩ := hg _ hj
  exact ⟨S,hs.range,hs.done,fun α => hd.clip.mp (hs.terminal α),hs.obeys⟩

theorem progress_original [Fintype I] [Fintype J] (hp : Progress k A B D n l)
    (hd : Share D₂ D) (hl : Clean g h B D₂ l) (ha : ∀ i, l.flat.In (A.row i))
    (ht : Tight k B D₂ l f) (hf : f.Valid k B D₂ l)
    (hl' : Clean g h' B D₂ l') (hr : Dropped l l') (hh : Promise B D₂ f.requests l') :
    Progress k A B D (n+1) l' :=
  hp.next (hl.replace hd) ha (ht.replace hd) (hf.replace hd) (hl'.replace hd) hr
    fun w hw v hv => hd.clip.mp (hh w hw v hv)

theorem origin_bound (ha : s.Valid) (hl : Ledger g h B D₂ s n l)
    (hn : n ≤ k^2+1) (he : l.recs e = some o) :
    o.origin.past.card ≤ slots k := by
  have hr : s.Ready o.origin ∅ :=
    ⟨ha,(hl.well _ _ he).mono hn,by simp⟩
  have h₀ := card_le_card hr.keeps
  rw [union_empty,hr.larger.2,Shelf.room,union_assoc] at h₀
  exact h₀.trans hr.fits

end Rank2.Local

