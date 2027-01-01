import FastLDMI.Egret.Inventory

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}


open Pulse
def mention (s : Stub U V) := do
  let i ← Pulse.fst s
  Pulse.cases i (fun _ => ref none) (fun j => do
    let u ← Pulse.join j true
    ref (some u))

theorem mention_at {s : Stub U V} {b : Bool} :
    (mention s).val = some (i,b) ↔ s.1 = some i ∧ b = true := by
  rcases s with ⟨_|j,r⟩ <;> simp [mention,Pulse.fst,Pulse.cases,Pulse.join,eq_comm]

def mark (w₀ : Axis U) (Y : List (Stub U V)) := do
  let a ← tab w₀ fun _ => ref false
  Heron.Write.applyAll Y a mention

theorem marked (t : List.Forall₂ (Match n) Z Y) (w₀ : Axis U) (i : U) :
    (mark w₀ Y).val i ↔ occurs Z i := by
  have u : (∃ y ∈ Y, y.1 = some i) ↔ occurs Z i := by
    induction t with
    | nil => simp [occurs]
    | @cons x y A B e u ih =>
      unfold occurs at ih ⊢
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,e.1,ih]
  rw [←u,mark,bind_val]
  constructor
  · intro e
    have a := Heron.Write.sound Y (tab w₀ fun _ => ref false).val mention i
    rw [e] at a
    rcases a with ⟨a,_⟩|⟨x,m,g⟩
    · contradiction
    exact ⟨x,m,(mention_at.mp g).1⟩
  rintro ⟨x,m,g⟩
  exact Heron.Write.set _ ⟨x,m,mention_at.mpr ⟨g,rfl⟩⟩ (fun _ _ _ h => (mention_at.mp h).2)

theorem mark_time (w₀ : Axis U) (Y : List (Stub U V)) :
    (mark w₀ Y).time ≤ 8+w₀.len*5+Y.length*31 := by
  have a := tab_le w₀ (p:=fun _ => ref false) (n:=1) (fun _ => le_rfl)
  have b := Heron.Write.cost Y (tab w₀ (fun _ => ref false)).val (p:=mention) (n:=12)
    (by rintro ⟨_|x,y⟩ <;> simp [mention,Pulse.fst,Pulse.cases,Pulse.join])
  rw [mark,bind_time];omega

def missing (w₀ : Axis U) (k : U) (Y : List (Stub U V)) := do
  let a ← mark w₀ Y
  Crag.selected w₀.indices fun i => do
    let b ← equal w₀ i k
    let t ← Pulse.read a i
    let f ← Pulse.either b t
    Pulse.neg f

theorem missing_ok (t : List.Forall₂ (Match n) Z Y) (w₀ : Axis U) (k : U) :
    Pool k Z (missing w₀ k Y).val := by
  rw [missing,bind_val,Crag.selected_val]
  refine ⟨w₀.nodup.filter _,fun i => ?_⟩
  simp only [List.mem_filter,bind_val,Pulse.read,equal,Pulse.neg_val,Pulse.either_val,
    marked t,decide_eq_true_eq,w₀.contains,true_and,not_or]

theorem missing_time (w₀ : Axis U) (k : U) (Y : List (Stub U V)) :
    (missing w₀ k Y).time ≤ 12+w₀.len*38+Y.length*31 := by
  unfold missing
  refine le_trans (Pulse.block (m:=3+w₀.len*(15+18)) (mark_time w₀ Y) ?_) (by omega)
  intro a
  exact Crag.selected_le (b:=15) (fun i => by simp [Pulse.read,equal,Pulse.either,Pulse.neg,test_time])

end
end FastLDMI.Egret
