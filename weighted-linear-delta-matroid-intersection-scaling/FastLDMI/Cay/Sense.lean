import FastLDMI.Cay.Prune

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
variable {w : Axis (Fin m)} {r₁ : Option (Stop X n)} {h : Fin n → K}

def fresh (u : X → K) (h : Fin n → K) (r : Option (Stop X n)) :=
  Pulse.cases r (fun _ => ref none) fun v => do
    let x ← Pulse.view v (Pulse.read h) (Pulse.read u)
    ref (some x)

def atCell (w : Axis (Fin m)) (β : Fin m) (ρ : Fin m → K) (p : Option K) (i : Fin m) :=
  Pulse.cases p (fun _ => Pulse.read ρ i) fun z => do
    let b ← equal w i β
    test b (fun _ => ref z) (fun _ => Pulse.read ρ i)

theorem atCell_ok (u : X → K) (h : Fin n → K) (r : Option (Stop X n)) (i : Fin m) :
    (atCell w β ρ (fresh u h r).val i).val = feed β ρ (Sum.elim h u) r i ∧
      (atCell w β ρ (fresh u h r).val i).time ≤ 12 := by
  rcases r with _|(_|_) <;> by_cases t : i = β <;>
    simp [atCell,fresh,feed,next,t,Pulse.equal,test_val,test_time,Pulse.cases,
      Pulse.view,Pulse.read] <;> subst i <;> simp

theorem fresh_le {r : Option (Stop X n)} : (fresh u h r).time ≤ 11 := by
  rcases r with _|(_|_) <;> simp [fresh,Pulse.cases,Pulse.view,Pulse.read]

def cell (w : Axis (Fin m)) (β : Fin m) (ρ : Fin m → K) (u : X → K) (h : Fin n → K)
    (g : Cell (Stop X n) (Fin m) K) := do
  let r ← ref g.key
  let e ← fresh u h r
  let l ← ref g.label
  let i ← snd l
  let x ← ref i.f
  sample (atCell w β ρ e) x

theorem cell_ok :
    (cell w β ρ u h g).val = score β ρ (Sum.elim h u) g ∧
      (cell w β ρ u h g).time ≤ 30*(g.label.2.f.size+1) := by
  have k := sample_ok _ (atCell_ok (w:=w) (β:=β) (ρ:=ρ) u h g.key) g.label.2.f
  simp only [cell,bind_time,bind_val,ref_val,ref_time,Pulse.snd]
  refine ⟨k.1,?_⟩
  have := fresh_le (u:=u) (h:=h) (r:=g.key)
  omega

def sampleAll (w : Axis (Fin m)) (β : Fin m) (ρ : Fin m → K) (u : X → K) (h : Fin n → K)
    (Y : Page X K n m) :=
  Pulse.roll Y (cell w β ρ u h) [] Pulse.cons

theorem sampleAll_ok :
    (sampleAll w β ρ u h Y).val = Y.map (score β ρ (Sum.elim h u)) ∧
      (sampleAll w β ρ u h Y).time ≤ 3+41*mass Y := by
  induction Y with
  | nil => simp [sampleAll,roll,mass]
  | cons g Y ih =>
    obtain ⟨d,j⟩ := cell_ok (w:=w) (β:=β) (ρ:=ρ) (u:=u) (h:=h) (g:=g)
    unfold sampleAll at *
    rw [roll]
    simp only [Pulse.cons,List.map_cons,d,ih.1,mass,List.sum_cons] at ih ⊢
    exact ⟨trivial,by omega⟩
end Code


end
end FastLDMI.Cay
