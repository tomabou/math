import FastLDMI.Cay.Mask

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Cay
open Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}

open TJ
variable {d : Frame δ ι π} {q₀ : ∀ i, Q (ι i) = q i}
    {t : Finset X} {f : Fin m → X → K} {c : ℕ → ℤ}

open Wave Reef
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}

open Dag
variable [DecidableEq K] {C : Board (Fin m) K} {J U : Finset (Fin m)}
    {α : Fin m} {σ τ ω : Wave.State (Fin m)} {b : Stop X n → Bool}
    {A : Stop X n → Wave.Column (Fin m) K} {ρ : Fin m → K} {ξ : Stop X n → K}
    {v₀ : Stamp C J α β σ (A e) (b e) r τ a}

variable {d₀ : Base s q ι π δ L β f F W Q C J U b}
    {eq : W = P ++ (e,r) :: T}
    {u₀ : Log C J α β A b (Reef.init β U) P σ l}
    {t₀ : target π k p (e,r) = some i}

variable {Z : Footer (Fin m) K}
variable {R Y : Page X K n m}

variable {d₁ : Seal s q ι π δ L β f F W Q C J U b Z}
    {pos : Reef.all true C W Z = R ++ g :: Y}
    {mark : name π k p W g = some i}
    {D : List (Jet.Rod V K)}
    {wd : Resin.Ready (data s q ι π δ L β f F W c) (drops π k p W) D}


namespace Code
open Pulse
variable {h : V → Bool}

def slot (π : X → V) (h : V → Bool) (u : Cell (Stop X n) (Fin m) K) := do
  let z ← ref u.key
  Pulse.cases z (fun _ => ref none) fun v =>
    Pulse.view v (fun _ => ref none) fun y => do
      let i ← Pulse.read π y
      let b ← Pulse.read h i
      Pulse.test b (fun _ => ref (some i)) (fun _ => ref none)

theorem slot_val : (slot π h g).val = index π h g.key := by
  simp only [slot,bind_val,ref_val]
  rcases g.key with _|(_|_) <;> simp [index,Pulse.cases,Pulse.view,Pulse.read,test_val]

theorem slot_le : (slot π h g).time ≤ 20 := by
  simp only [slot,bind_time,ref_time,ref_val]
  rcases g.key with _|(_|_) <;>
    simp only [Pulse.cases,Pulse.view,Sum.elim_inl,Sum.elim_inr,Pulse.read,bind_time,
      test_time,ref_time,ite_self] <;> decide

def keep (x : Option V × Cell (Stop X n) (Fin m) K) (l : Page X K n m) :=
  Pulse.cases x.1 (fun _ => Pulse.cons x.2 l) (fun _ => ref l)

def item (π : X → V) (h : V → Bool) (u : Cell (Stop X n) (Fin m) K) := do
  let i ← slot π h u
  Pulse.join i u

def prune (π : X → V) (h : V → Bool) (Y : Page X K n m) :=
  Pulse.roll Y (item π h) [] keep

theorem prune_val :
    (prune π (busy π k p W) Y).val = side π k p W Y := by
  induction Y with
  | nil => rfl
  | cons g Y ih =>
    unfold prune side at *
    rw [Pulse.roll,List.filter_cons]
    simp only [keep,item,bind_val,slot_val,Pulse.join,ih,name]
    cases index π (busy π k p W) g.key <;> rfl

theorem prune_le : (prune π h Y).time ≤ 3+39*Y.length := by
  refine (Pulse.roll_le (p:=item π h) (n:=25) (m:=8) Y [] keep ?_ ?_).trans (by omega)
  · intro g
    simp only [item,bind_time,Pulse.join]
    have := slot_le (g:=g) (π:=π) (h:=h)
    omega
  intro x y
  unfold keep
  cases x.1 <;> simp [Pulse.cases,Pulse.cons]
end Code


end
end FastLDMI.Cay
