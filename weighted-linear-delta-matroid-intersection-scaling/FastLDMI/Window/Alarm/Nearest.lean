import FastLDMI.Window.Alarm.Probe

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Alarm
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable {d₀ : V → ℤ} {e₀ : V × V}

variable [DecidableEq K]
variable (w : Flow x.m a t x.q c)
    (σ : Schedule x.m a x.q f) (e : Motor.Probes ρ x.B κ)

structure Nearest (x : Store V K) (a : V → Star.Kind) (f : V → K) (u l : ℤ) : Prop where
  nonnegative : 0 ≤ l
  bound : l ≤ u
  barrier : l = u ∨ ¬Cruise.event x a f l
  inside : ∀ j : ℤ, 0 ≤ j → j < l → Cruise.event x a f j

include w σ e

theorem nearest (h : Tourney.Frontier (weigh x.m a x.q) (test x.m x.q a f ρ)
    (grid x a) u l) (u₀ : 0 ≤ u) : Nearest x a f u l := by
  have v := h.lower u₀ (by rintro ⟨i,j⟩ y;exact pos y)
  refine ⟨v,h.limit,?_,?_⟩
  · rcases h.stopped with g|⟨⟨i,j⟩,m,r,k⟩
    · exact .inl g
    change time x.m a x.q i j = l at r
    obtain ⟨o,t₀⟩ := (test_ok σ e i j).1.mp k
    rw [r] at t₀
    exact .inr fun w₀ => t₀ (w₀ o ((collision w v).mpr ⟨m,r⟩))
  intro p y q j i n g
  obtain ⟨m,r⟩ := (collision w y).mp g
  by_contra f₀
  have z := (test_ok σ e i j).1.mpr ⟨n,by rw [r];exact f₀⟩
  have y' := h.safe _ m (r.trans_lt q)
  rw [z] at y';contradiction

omit w σ e in
def selector (m : V → V) (a : V → Star.Kind) (active : Bool) (i : V) :=
  let u := velocity m a i
  (⟨if active then decide (u = -1) else decide (u ≤ 0),
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.jump,.jump,.write,.write,.write]⟩ : Result Bool)

omit w σ e in
def find (v : Axis V) (π : Plate V K) (a : V → Star.Kind) (f : V → K)
    (ρ : V → V → Result K) (u : ℤ) :=
  Tourney.search v (selector π.m a true) (selector π.m a false) π.q
    (weigh π.m a π.q) (test π.m π.q a f ρ) u

theorem find_ok (v : Axis V) (h : 0 ≤ u) :
    let y := find v (plate x) a f ρ u
    Nearest x a f u y.value ∧
    y.cost ≤ 1300*(180+4*κ+v.len.log2+1)*(v.len+1+(passed x a y.value).card) := by
  have i : Tourney.Chooses (selector x.m a true) (left x.m a) :=
    ⟨by simp [left,selector],fun _ => le_rfl⟩
  have j : Tourney.Chooses (selector x.m a false) (right x.m a) :=
    ⟨by simp [right,selector],fun _ => le_rfl⟩
  obtain ⟨b,z⟩ := Tourney.search_ok v i j (cheap x.m a x.q)
    (fun j _ => monotone _ _ _ j) (test:=test x.m x.q a f ρ)
    (b:=180+4*κ) (by rintro ⟨i,j⟩ _;exact (test_ok σ e i j).2) u
  exact ⟨nearest w σ e b h,z⟩

end Alarm

end
end FastLDMI.Gliding
