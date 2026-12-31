import Rank2.Walk.Fee

/-! The owner array is separate from the pair of mutable indices.
On a change of the latter, save and restore the handle to the former. -/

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

variable {t t' : Trail m} {G G' : Area m}

variable {u₁ u₂ : Roster m}

variable [DecidableEq K] {owner : Fin m → ℕ} {W : Wire} {x₀ : W K}

open Forest
variable {L : Type} {w₀ w₁ : ℝ}


abbrev Desk (d m : ℕ) := Both (State d m) (Owners m)
def desk (z : Fin d → K) (B : Mid m K) (D : EntryTable m 2 K)
    (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    (Y : Lens.Banks m K) (v : Fin m → ℕ) : Desk d m K :=
  (state z B D l R Y,v)

def firstSide (p : Watch W L) (Q : Wire) : Watch (Both W Q) L :=
  (Flow.after .fst p).retain.bind fun i => Flow.send i (.pair .snd (.seq .fst .snd))

theorem firstSide_ok {p : Watch W L} {Q : Wire} {P₀ : L → W K → ℝ → Prop}
    (hp : Pays g p x₀ P₀ h) (y₀ : Q K) :
    Pays g (firstSide p Q) (x₀,y₀) (fun i b w => b.2 = y₀ ∧ P₀ i b.1 w) h := by
  have hh : Meets ((.fst : Code (Both W Q) W).run (height g) (x₀,y₀)) x₀ 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold firstSide
  apply (hp.pre hh).retain.bind_same
  rintro i ⟨p',x'⟩ c ⟨hp',hc⟩
  dsimp only at hp' hc
  subst p'
  have hr : Meets ((.pair .snd (.seq .fst .snd) : Code (Both (Both W Q) W) (Both W Q)).run
        (height g) ((x₀,y₀),x')) (x',y₀) 0 h := ⟨rfl,le_rfl,Nat.zero_le _⟩
  exact Pays.send (V:=fun _ : L => Both W Q) (i:=i) hr ⟨rfl,by simpa using hc⟩

def color (d : ℕ) (S : Area m) (x : ℕ) : Code (Desk d m) (Desk d m) :=
  .pair .fst (.seq .snd (paint S x))

theorem color_ok (g : Gauge K) (p : State d m K) (v : Fin m → ℕ) (S : Area m) (x h : ℕ) :
    Meets ((color d S x).run (height g) (p,v)) (p,set S x v) (3*S.card) h := by
  have hf : Meets ((.fst : Code (Desk d m) _).run (height g) (p,v)) p 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets ((.snd : Code (Desk d m) _).run (height g) (p,v)) v 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets hf (seq_meets hs (paint_ok g v S x))).weaken (by omega) (by omega)

def search (d : ℕ) (S : Area m) : Watch (Desk d m) (Overlap m) :=
  takeFlow ((detect S).right (State d m))

theorem search_ok (g : Gauge K) (h : ℕ) (p : State d m K) (he : Exact u₁ owner) (S : Area m) :
    Pays g (search d S) (p,owner)
      (fun f y c => y = (p,owner) ∧ Meet u₁ S f ∧ c ≤ findW S f) h := by
  obtain ⟨f,hf,hw⟩ := detect_ok g he S
  exact Pays.take ((hw.right p).weaken le_rfl (Nat.zero_le h)) ⟨rfl,hf,le_rfl⟩

end Round
end Rank2.Local

