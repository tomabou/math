import Rank2.History.Post
import Rank2.Process.Square

/-! Only the saved point and probe require field-valued storage.
The address of the unique numerical write is the corresponding key. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K}

abbrev Values (k : ℕ) := Station.Center (slots k) 2
abbrev Cache (k N : ℕ) := Table (Fin (N+1)) (Values k)
def pos (N i : ℕ) : Fin (N+1) := if hi : i ≤ N then ⟨i,by omega⟩ else 0

theorem pos_ne (hi : i ≤ N) (hj : j ≤ N) (hne : i ≠ j) : pos N i ≠ pos N j := by
  simp [pos,hi,hj,hne]

def Kept (g : Gauge K) (h : ℕ) (B : Mid m K) (D : EntryTable m 2 K)
    (c : Cell m k) (z : Values k K) : Prop :=
  Layout.Parked g h c.table c.mem B D z.1 z.2

def Synced (g : Gauge K) (h : ℕ) (B : Mid m K) (D : EntryTable m 2 K)
    (a : Shelf m k) (v : Cache k N K) :=
  ∀ i, i < a.size → a.active i → Kept g h B D (a.cell i) (v (pos N i))

variable {v : Cache k N K} {z : Values k K}

def zeros (k N : ℕ) (K : Type) [Field K] : Cache k N K :=
  fun _ => (0,0)

theorem synced (hb : 2 ≤ h) : Synced g h B D (init m k) (zeros k N K) :=
  fun _ _ _ => Layout.blank g _ B D hb

theorem Synced.save (hv : Synced g h B D a v) (hi : i < a.size) (hn : a.size ≤ N)
    (hz : Kept g h B D c z) :
    Synced g h B D (a.save i c) (Function.update v (pos N i) z) := by
  intro j hj he
  by_cases h₀ : j = i
  · subst j
    simpa only [Shelf.save,Function.update_self] using hz
  · rw [Function.update_of_ne (pos_ne (le_trans (Nat.le_of_lt hj) hn)
      (hi.le.trans hn) h₀),save_cell h₀]
    exact hv _ hj ((save_status h₀).mp he)

theorem Synced.tick (hv : Synced g h B D a v) (ha : a.Valid)
    (hi : i < a.size) (hd : ¬ a.due i) : Synced g h B D (a.tick i) v :=
  fun j hj he => hv _ hj ((ha.tick_status hi hd j).mp he)

theorem Synced.grow (hv : Synced g h B D a v) (hk : 0 < k) (t : Handle m) (S : Area m) :
    Synced g h B D (a.grow t S) v := by
  intro j hj he
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
  · exact hv _ hj ((former_status hj).mp he)
  · rw [active,Shelf.grow,born] at he; exact (hk.ne he).elim

def whereTo (a : Shelf m k) (t : Handle m) (Y : Archive k) : Option ℕ :=
  if a.due t.key then some t.key
  else if ticket k ≤ a.drop t Y then some (a.home t) else none

def update (i : Option ℕ) (v : Cache k N K) (z : Values k K) : Cache k N K :=
  match i with
  | some r => Function.update v (pos N r) z
  | none => v

theorem Synced.next (hv : Synced g h B D a v) (hr : a.Ready t S) (hn : a.size ≤ N)
    (hz : Kept g h B D (a.answer t S Y) z) :
    Synced g h B D (a.post t S Y) (update (a.whereTo t Y) v z) := by
  apply Synced.grow _ hr.valid.positive
  rw [whereTo,renew]
  by_cases he : a.due t.key
  · rw [ite_eq_left he,ite_eq_left he]
    exact hv.save hr.ok.key hn hz
  rw [ite_eq_right he,ite_eq_right he]
  have hx := hv.tick hr.valid hr.ok.key he
  by_cases ht : ticket k ≤ a.drop t Y
  · rw [ite_eq_left ht,ite_eq_left ht]
    exact hx.save hr.before hn hz
  rw [ite_eq_right ht,ite_eq_right ht]
  exact hx
end Shelf
end Rank2.Local.History
