import NR15.Sameness.Shared

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}

structure Join (root : Fin n → Fin n) (χ : Fin n → Bool)
    (c c' : Deck F n) (p p' : Fin n → ℤ)
    (K D G : Matrix (Fin n) (Fin n) F) (M N : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  old : Roots root c.pin χ p c.pole K M
  new : Roots root c'.pin χ p' c'.pole (transport D K) N
  binary : Binary root
  link : Pulls D N (Gauge.relabel M G)
  unit : IsUnit G
  pairs : Internal root G
  groups : ∀ i j, c'.pin i = c'.pin j → c.pin i = c.pin j
  safe : SoundAt c.pin p' c'.pin (transport D K)
  lift : Carries p p' D
  loc : Internal c.pin D
  iso : IsUnit D

def leaf (c : Deck F n) (p : Fin n → ℤ) := startPrices c.pole c.pin p
def tape (c : Deck F n) (p : Fin n → ℤ) (L : Set (Fin n)) :=
  book c.pin (clamp L p) c.pole L

namespace Join
variable (q : Join root χ c c' p p' K D G M N)
include q

theorem part0 (j : Fin n) : Handoff.Inside (part c.pin j) c.pin := by
  intro i k h
  change c.pin i = j ↔ c.pin k = j
  rw [h]

theorem part1 (j : Fin n) : Handoff.Inside (part c.pin j) c'.pin :=
  fun _ _ h => q.part0 j _ _ (q.groups _ _ h)

theorem pair (j : Fin n) :
    let W := part c.pin j
    ∃ α β P Q A₀ A₁,
      File root c (leaf c p) p (Branched.signs χ) (Uncut.change K M) M W (tape c p W) α ∧
      File root c' (leaf c' p') p' (Branched.signs χ) (Uncut.change (transport D K) N)
        N W (tape c' p' W) β ∧
      Kept (Branched.orderTag n (tape c p W)).Known false 0 α (leaf c p) (clamp W p)
        (Branched.signs χ) P A₀ ∧
      Kept (Branched.orderTag n (tape c' p' W)).Known false 0 β (leaf c' p') (clamp W p')
        (Branched.signs χ) Q A₁ ∧
      Comparable A₀ A₁ (Pane.link c.pin W q.old.alt) (Pane.link c'.pin W q.new.alt)
        (Pane.cut W D) (Pane.cut W G) root := by
  obtain ⟨α,L⟩ := Leaflet.read q.old (q.part0 j) q.binary
  obtain ⟨β,R⟩ := Leaflet.read q.new (q.part1 j) q.binary
  obtain ⟨_,_,_,_,y,z,u⟩ := transfer (c:=c) (c':=c') q.old L q.new R (q.part0 j) (q.part1 j)
    q.link q.pairs q.unit rfl
  exact ⟨_,_,_,_,_,_,L,R,y,z,u⟩
end Join

end NR15.Sameness
