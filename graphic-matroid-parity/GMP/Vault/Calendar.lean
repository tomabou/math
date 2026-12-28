import GMP.Vault.Queries

/-! # The newly stored coordinate views extend all earlier ones -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


open Ranks.Port (result)
open GMP.Console (sheet)
open Tracks (Badge)

variable {S : Type} {F : Thick.Device W Data} {fee : ℕ → ℕ} {u : State F}
  {book : Bundle F} {front : Static W} {a : S} {l r : Query}

variable {total : Thick.Total F F.cost} {rate : Formulas W c}
  {ℓ ℓ' : Tracks.Ledger G} {w : Tracks.Badge} {signal : Request}
  {U U' : Thresholds.Journal} {out : Depth.Choice} {H : ℕ}

def read (u : State F) : Thresholds.Book := u.1.1.1
theorem read_view (F : Thick.Device W Data) : View Bit (read (F := F)) := by
  unfold read
  certify_cost

def tape (u : State F) : Axis.Tape := u.1.1.2.2.1

theorem available (total : Thick.Total F F.cost) (rate : Formulas W c)
    (le : ℓ.time ≤ b) (paid : ∀ i ≤ ℓ.time, Priced u.1.2 i (F.cost n))
    (ok : Thresholds.Listed n (k+1) ℓ.time U (read u)) :
    Depth.Available (feed F total rate) read k b (calendar u ℓ U) u :=
  ⟨le,ok,fun _ hi => row_spec total rate (paid _ hi),
    fun _ hi t _ j => mark_spec total rate (paid _ hi) t j⟩

def top (u : State F) (H t d : ℕ) :=
  (Axis.lookup (tape u,H,t,d)).1

def signals (F : Thick.Device W Data) (book : Bundle F) (n i : ℕ) (z : Axis.Pair) :=
  axes (n,answer F book i (false,z.1),answer F book i (false,z.2))

theorem recorded (ok : Thresholds.Listed n H ℓ.time U (read u)) (i t j : ℕ) :
    wrote u i t j =
      signals F u.1.2 u.2.2.1 i (top u H t (Thresholds.level n j)) := by
  change signals F u.1.2 u.2.2.1 i
    (top u (read u).1.1 t (j/(read u).1.2/2)) = _
  rw [ok.high,ok.bits]
  rfl

variable {u' : State F} {ids : Array ℕ}

def Agrees (u u' : State F) (t : ℕ) :=
  u'.2 = u.2 ∧ ∀ i ≤ t, answer F u'.1.2 i = answer F u.1.2 i

theorem agrees {M : ℕ → F.Y → Prop} (same : u'.2 = u.2) (eq : u'.1.2.1 = u.1.2.1)
    (model : Model M t u.1.2.2) (y : F.Y)
    (push : u'.1.2.2 = (later (u.1.2.2,y)).1) : Agrees u u' t := by
  refine ⟨same,?_⟩
  intro i hi
  funext v
  rw [answer,answer,eq,push,old model y hi]
end GMP.Vault
