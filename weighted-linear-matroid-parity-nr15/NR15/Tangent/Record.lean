import NR15.Tangent.Permit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tangent

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}

  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}
open NR15.Wade
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
variable {f' : Replace.Packet F} {c : Fin m → ℕ} {o : ℕ}
variable {u : NR15.Flag.Aux.Log} {Z : Set (Fin n)} {σ : Fin n → Fin m}
structure Contract (e : Fin m ↪ Fin n) (x y : Cabinet F)
    (A N : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin m) (Fin m) F)
    (f g : Replace.Packet F) (u : NR15.Flag.Aux.Log) (Z : Set (Fin n)) (σ : Fin n → Fin m) :
    Prop where
  start : Catalog n x f
  finish : Catalog m y g
  pass : Wade.Passage e x y A N B Z
  gate : Permit n f u Z
  address : ∀ i, u.1 (e i).val = i.val
  back : ∀ i, σ (e i) = i
  shape : ∀ k, Open n f u k → ∃ l, Course e f g k l
  color : ∀ k, Open n f u k → ∀ i, e i ∈ Old.area n f k → ((e i).val < Level.count x ↔ i.val < Level.count y)
  bottom : ∀ k, Open n f u k → ∀ i, e i ∈ Old.area n f k → Sources x y e i
  board : ∀ k, Open n f u k → ∀ i, e i ∈ Old.area n f k → ∀ j, e j ∈ Old.area n f k → N (e i) (e j) = B i j

namespace Contract
variable (w₀ : Contract e x y A N B f g u Z σ)
include w₀
theorem sound : Level.Sound n x := by
  obtain ⟨_,a⟩ := w₀.pass.start
  exact a.sound

theorem active {i : Fin n} (h : survives x u i) :
    ∃ k, Open n f u k ∧ i ∈ P k ∧ i = e (σ i) := by
  obtain ⟨⟨j,a⟩,m,q,v⟩ := h
  obtain ⟨k,d,y,_⟩ := selected w₀.start w₀.sound m q
  have b : i ∈ P k := y.symm ▸ Set.mem_toFinset.mp v
  obtain ⟨_,c⟩ := w₀.shape k d
  refine ⟨k,d,b,?_⟩
  rw [c.zone] at b
  obtain ⟨z,_,rfl⟩ := b
  rw [w₀.back]

theorem path (h : Open n f u k) : Tied e f g k :=
  fun i m t d r => w₀.shape t (w₀.gate.down h d m r)
end Contract

end NR15.Tangent
