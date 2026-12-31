import Rank2.Prove.Compare
/-! A rejected row gives a small set of sites on which the original
transfer is nonzero. The witness is computed later. -/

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

namespace Verify
open Internal.Frag
variable [DecidableEq K] [Fintype I]


def Checked (k : ℕ) (A : Matrix I T K) (B : Mid m K) (D : Matrix T J K)
    (l : Log m K) : Option (I × T) → Prop
  | none => ∀ i, l.flat.In (A.row i)
  | some (i,e) => (region l.page e).card ≤ slots k ∧ ¬ Clip B D (region l.page e) (A.row i)

def scanW (n : ℕ) (u u' : Cover m) := 14*m+n*size u u'*65

theorem compareAll_ok [Online.Address I] (ha : Small g h A) (hl : Clean g h' B D₂ l)
    (hav : ∀ i, l.flat.In (A.row i))
    (hv : s.Valid) (hl' : Ledger g h B D₂ s N l') (hn : N ≤ k^2+1)
    (hd : Dropped l l') (hr : Share D₂ D) :
    ∃ o, Checked k A B D l' o ∧
      Large.Flow.Holds (compareAll l.page l'.page I) (height g) (A,l'.raw) (A,l'.raw)
        o (scanW (Fintype.card I) l.page l'.page) (Lens.endH h) := by
  have hc : Clean g h B D₂ l' := ⟨hl'.sound,hl'.cited⟩
  have hp := Delta.fresh_ok (W:=Left m I) g (A,l'.raw) l.page l'.page
  obtain ⟨r,hg,hv'⟩ := Large.Flow.seek_spec (compare_ok ha hl'.sound.low)
    (Online.ordered (Finset.univ (α:=I)) ×ˢ (Delta.picked (l'.page.stored \ l.page.stored)))
  refine ⟨r,?_,(hp.bind hv').weaken (by simp [List.length_product,scanW,size]) (by omega)⟩
  rcases r with _|⟨i,e⟩
  · exact all_ok hl hc hd hav fun i e he hb => hg (i,e) ⟨by simp [he],hb⟩
  obtain ⟨o,he,hb⟩ := hg.2
  have he' : l'.recs e = some o := he
  have hx : region l'.page e = o.origin.past := by simp [region,Book.page,he']
  rw [Checked,hx]
  exact ⟨origin_bound hv hl' hn he',fun ha =>
    hb (((hc.replace hr).cited.proper e o he').source _ ha)⟩

end Verify
end Rank2.Local
