import NR53.SpliceProbeSweep

/-! Reserve direct stamps for explicit ranks. Implicit ranks use only the chronology of their original coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}

def nameAt (s : Strip F) (extras : Mem ℕ) (r : ℕ) :=
  if r < 2 then r else if extras (r-2) = 0 then whenOn s (r-2) else extras (r-2)

structure Labeled (ρ : Fin n → ℕ) (N : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n))
    (names extras : Mem ℕ) : Prop where
  source : names 1 = 1
  stamped : ∀ i, w.guide.active i → ρ i < N →
    if extras i.val = 0 then u.L.used i ∧ names (i.val+2) = u.order i
    else names (i.val+2) = extras i.val
  vacant : ∀ i, w.guide.active i → N ≤ ρ i → extras i.val = 0

theorem label_start (h : w.Names ρ 0 u names) :
    w.Labeled ρ 0 u names (fun _ => 0) :=
  ⟨h.source,fun _ _ l => (Nat.not_lt_zero _ l).elim,fun _ _ _ => rfl⟩

theorem label_read (h : w.Labeled ρ N u names extras)
    (e : w.Spliced J S G ρ B u) (p : w.PriorName ρ N l) (C : Mem (ℕ × F)) :
    nameAt ((J,G),u.next,C) extras l = names l := by
  rcases p with rfl|⟨i,a,t,rfl⟩
  · exact h.source.symm
  have r := h.stamped _ a t
  simp only [nameAt,whenOn,show ¬i.val+2 < 2 by omega,↓reduceIte,Nat.add_sub_cancel]
  by_cases b : extras i.val = 0
  · rw [ite_eq_left b] at r
    rw [ite_eq_left b,w.splice_stamp e,ite_eq_left r.1,r.2]
  rw [ite_eq_right b] at r
  rw [ite_eq_right b,r]

/-! The exception table is read once, and at most one path is traversed per parent name. -/
theorem paid_nameAt {I : Type*} {x : I → X} {T : I → ℝ}
    {S : I → Strip F} {E : I → Mem ℕ} {R : I → ℕ}
    (s : Paid F x S T) (a : Paid F x E T) (r : Paid F x R T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => nameAt (S i) (E i) (R i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (S j).1.1) i).trans (e i)
  have z := r.thenFixed (Fixed.var.dec (.num 2)) g
  have w := paid_when s z e
  have d := (a.pair z).thenFixed (Fixed.left.get Fixed.right) g
  have p := Fixed.var (F:=F) (X:=ℕ × ℕ × ℕ)
  exact (r.pair (d.pair w)).thenFixed (Fixed.by_test (p.fst.lt (.num 2)) p.fst
    (Fixed.by_test (p.snd.fst.eq (.num 0)) p.snd.snd p.snd.fst)) g

end NR53.Front.Look
