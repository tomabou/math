import FastLDMI.Thaw.Main
import FastLDMI.Peel.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Wipe
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
open Thaw

def erase (o : Event V K) : Event V K :=
  ⟨o.scope,o.hub,o.row,o.len,⟨id,o.low.q,0⟩⟩

def item (j : Item V K) : Item V K := (j.1,erase j.2)
def picks (z : List (Event V K) × List (Item V K)) :=
  (z.1.map erase,z.2.map item)

section
variable {J H S : Type}

theorem same {p q : Pulse J} (x : p.val = q.val) (y : p.time = q.time) : p = q := by
  cases p; cases q; cases x;cases y;rfl

structure Bridge (f : J → J) (u w : Pulse J) : Prop where
  val : u.val = f w.val
  time : u.time = w.time

theorem cross {f : J → J} {p q : Pulse J} (h : Bridge f p q)
    {a b : J → Pulse S} (z : ∀ i, a (f i) = b i) :
    (p >>= a) = (q >>= b) := by
  apply same <;> simp only [bind_val,bind_time,h.val,h.time,z]

theorem traverse (z : List H) {f : H → H} {d : S → S} {a : H → Pulse S}
    (p : ∀ i, Bridge d (a (f i)) (a i)) {b b₀ : S → J → Pulse J}
    {g : J → J} (u : ∀ i r, Bridge g (b₀ (d i) (g r)) (b i r)) {y : J} (x : y = g y) :
    Bridge g (roll (z.map f) a y b₀) (roll z a y b) := by
  induction z with
  | nil => exact ⟨x,rfl⟩
  | cons i z ih =>
    constructor
    · simp only [List.map_cons,roll,(p i).val,ih.val,(u _ _).val]
    · simp only [List.map_cons,roll,(p i).val,ih.val,(p i).time,ih.time,(u _ _).time]

theorem preserve (z : List H) {f : H → H} {b : H → J → Pulse J}
    (u : ∀ i r, b (f i) r = b i r) (y : J) :
    roll (z.map f) ref y b = roll z ref y b := by
  have p := traverse z (f:=f) (a:=ref) (b:=b) (b₀:=b) (d:=f) (g:=id)
    (fun _ => ⟨rfl,rfl⟩) (fun i r => by rw [u];exact ⟨rfl,rfl⟩) (y:=y) rfl
  exact same p.val p.time

theorem reverse (f : H → H) (z : List H) : Bridge (List.map f) (rev (z.map f) []) (rev z []) := by
  constructor <;> simp [rev_val,rev_time]

end

end
end FastLDMI.Wipe
