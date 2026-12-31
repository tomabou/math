import Rank2.Contact.Input

/-! A collision consumes two sources, returns a certified request
and leaves the read-only tables intact. -/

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

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable [DecidableEq K] {t t' : Trail m} {c₁ c₂ : Cause m}

open Large Large.Flow


theorem join_core_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (h₁ : c₁.Valid B l.flat k i i₀) (h₂ : c₂.Valid B l.flat k j i₀)
    (hi : i₀ ∈ l.flat.toRoute.dead) (hne : i ≠ j)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (Y : Lens.Banks m K) :
    ∃ r o, l.recs r = some o ∧ (Jobs.pair i j o (c₁.before ∪ c₂.before)).Valid k B D₂ l ∧
      Holds (join a₀ l.page i j i₀ c₁ c₂) (height g)
        (state z B D₂ l R Y) (state z B D₂ l R Y) r (calculateW m k ρ) ρ.peak := by
  obtain ⟨x,hw,hx,hx'⟩ := recover_ok hc hs h₁ R Y
  obtain ⟨y,hw',hy,hy'⟩ := recover_ok hc hs h₂ R Y
  obtain ⟨r,o,hr,hj,hp⟩ := Sweep.collide_ok hs.clean hx hy hx' hy' h₁.pocket h₂.pocket hi hne
  have hf : Meets ((.fst : Code (Both (State d m) (Sweep.Board m)) (State d m)).run (height g)
      (state z B D₂ l R Y,Sweep.board l B x y l.flat.wt)) (state z B D₂ l R Y) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu := hp.withData (g:=fun _ => .fst) (input_ok hw hw') hf
  have hz := carry (a:=a₀) (u:=l.page) (x:=state z B D₂ l R Y)
    (c₁:=c₁) (c₂:=c₂) (i:=i) (j:=j) (i₀:=i₀) hu
  exact ⟨r,o,hr,hj,hz.weaken (by unfold calculateW;omega) (by have := hc.clash;omega)⟩

theorem join_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (h₁ : c₁.Valid B l.flat k i i₀) (h₂ : c₂.Valid B l.flat k j i₀)
    (hi : i₀ ∈ l.flat.toRoute.dead) (hne : i ≠ j)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (Y : Lens.Banks m K) :
    ∃ r o, l.recs r = some o ∧ (Jobs.pair i j o (c₁.before ∪ c₂.before)).Valid k B D₂ l ∧
      Holds (join a₀ l.page i j i₀ c₁ c₂) (height g)
        (state z B D₂ l R Y) (state z B D₂ l R Y) r (joinW m k ρ) ρ.peak := by
  obtain ⟨r,o,hr,hj,hw⟩ := join_core_ok hc hs h₁ h₂ hi hne R Y
  exact ⟨r,o,hr,hj,hw.weaken (by unfold joinW;omega) le_rfl⟩

def pairWith (u : Cover m) (i j : Fin m) (P : Area m) (r : T) : Jobs m :=
  match u.recs r with
  | none => Jobs.nil m
  | some o => Jobs.pair i j o P

def paired (u : Cover m) (i j : Fin m) (c₁ c₂ : Cause m) (r : T) :=
  pairWith u i j (c₁.before ∪ c₂.before) r

def contact (a : Gear d m k) (u : Cover m) (i j i₀ : Fin m) (t t' : Trail m) :
    Forest.Flow (State d m) (fun _ : Jobs m => State d m) :=
  (takeFlow (join a u i j i₀ (t.why i₀) (t'.why i₀))).bind fun r =>
    (takeFlow (Layout.Seat.gather (packet k) (t.why i₀).before (t'.why i₀).before)).bind fun P =>
      Forest.Flow.label (pairWith u i j P r)

def Linked (k : ℕ) (B : Mid m K) (D : Forest.EntryTable m 2 K)
    (l : Log m K) (i j : Fin m) (f : Jobs m) :=
  f.Valid k B D l ∧ f.used = {i,j} ∧ f.skip = ∅ ∧ f.requests.length = 1

theorem contact_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (ht : Trace B l.flat k i t) (ht' : Trace B l.flat k j t') (hne : i ≠ j)
    (hi : i₀ ∈ t.area) (hj : i₀ ∈ t'.area)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (Y : Lens.Banks m K) :
    Pays g (contact a₀ l.page i j i₀ t t') (state z B D₂ l R Y)
      (Lens.tells (W:=State d m) (Linked k B D₂ l i j) (state z B D₂ l R Y) (joinW m k ρ))
      ρ.peak := by
  have hh := ht.common ht' hs.clean.split hne hi hj
  have h₁ := ht.cause i₀ hi hh
  have h₂ := ht'.cause i₀ hj hh
  have hu : ((t.why i₀).before ∪ (t'.why i₀).before).card ≤ packet k :=
    (card_union_le ..).trans (by unfold packet; linarith only [h₁.size,h₂.size])
  have hp := Layout.Seat.gather_ok g (W:=State d m) (state z B D₂ l R Y) hu
  obtain ⟨r,o,hr,hj,hw⟩ := join_core_ok hc hs h₁ h₂ hh hne R Y
  unfold contact
  apply (Pays.take (P:=fun e y w => e = r ∧ y = state z B D₂ l R Y ∧ w = calculateW m k ρ)
    hw ⟨rfl,rfl,rfl⟩).bind_same
  rintro e y w ⟨rfl,rfl,rfl⟩
  apply ((Pays.take (P:=fun P y w =>
    P = (t.why i₀).before ∪ (t'.why i₀).before ∧ y = state z B D₂ l R Y ∧
    w = Layout.Seat.gatherW (packet k)) hp ⟨rfl,rfl,rfl⟩).weaken (Nat.zero_le _)).bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  apply Pays.label
  have he : l.page.recs e = some o := hr
  rw [pairWith,he]
  exact ⟨rfl,⟨hj,rfl,rfl,rfl⟩,by simp [joinW]⟩

end Round
end Rank2.Local
