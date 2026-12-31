import Rank2.ExpandPass.Grow

/-! Suppress the one equation consumed by a crossing. -/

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

open Forest
variable {W W' : Wire} {x₀ : W K} {y₀ : W' K} {L : Type} {a₁ b₁ : ℝ}

variable {V : Line m → Line m → K} {s₀ : Layout m (k^2)}


def feed (d m : ℕ) : Code (State d m) (Lens.Edit d m) :=
  .pair (.pair (.pair (letters d m) (dict d m)) (.pair (core d m) (raw d m))) .snd

def mute (a : Gear d m k) (u : Cover m) (E : Finset T) (e : T) :
    Code (State d m) (State d m) :=
  .pair .fst (.seq (feed d m) (Lens.disable a.label u E e))

theorem mute_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hy : Lens.pairOK g ρ.t B l E Y) (e : T) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ Y', Meets ((mute a₀ l.page E e).run (height g) (state z B D₂ l R Y))
             (state z B D₂ l R Y') (Lens.fixW m ρ.sort) ρ.peak ∧
        Lens.pairOK g ρ.t B l (insert e E) Y' := by
  obtain ⟨L,hl,hp⟩ := hc.label
  obtain ⟨Y',hw,ht⟩ := Lens.disable_ok hl (hs.raise hc) hs.core hs.clean.sound.low hc.height hy e R
  have h₁ : Meets ((.fst : Code (State d m) (Fixed d m)).run (height g)
      (state z B D₂ l R Y)) (fixed z B D₂ l R) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((feed d m).run (height g)
      (state z B D₂ l R Y)) (((z,R),B,l.raw),Y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨Y',(pair_meets h₁ (seq_meets h₂ hw)).weaken (by omega) (by omega),ht⟩

def ban (u : Cover m) (i : Fin m) (S : Area m) (e : T) : Jobs m :=
  match u.recs e with
  | none => Jobs.nil m
  | some o => Jobs.ban i e o S

structure Solo (k : ℕ) (B : Mid m K) (D : Forest.EntryTable m 2 K) (l : Log m K)
    (i : Fin m) (E : Finset T) (f : Jobs m) : Prop where
  valid : f.Valid k B D l
  used : f.used = {i}
  fresh : Disjoint E f.skip
  count : f.requests.length = 1

theorem ban_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hp : Pocket l.flat.toRoute i S) (hS : S.card ≤ k^2)
    (ht : Passes B l i S E (some (α,e))) :
    (Solo k B D₂ l i E (ban l.page i S e)) ∧
      E ∪ (ban l.page i S e).skip = insert e E := by
  have ht' : Lens.Success B (l.flat.axis (i,α)) S (Lens.enabled l (l.page.active \ E))
      (l.page.own i) (some e) := ht
  obtain ⟨ha,hn,ho,o,hr,hh⟩ := Lens.on_some ht'
  obtain ⟨G,P,Q,hk,_⟩ := hc.solve
  obtain ⟨x,hx,he,hb⟩ := Lens.cross hk (pad (k^2) S) hs.alphabet.1
    (a:=l.flat.axis (i,α)) (B:=B) (o:=o) (c:=l.raw e) (by rw [area_pad hS];exact hh)
  rw [area_pad hS] at hx
  have hu : l.page.recs e = some o := hr
  rw [ban,hu]
  exact ⟨⟨Jobs.ban_ok hs.clean hr hp hS ha ho hx he hb,rfl,by simp [Jobs.ban,hn],rfl⟩,
    by ext; simp [Jobs.ban,or_comm]⟩

end Round
end Rank2.Local

