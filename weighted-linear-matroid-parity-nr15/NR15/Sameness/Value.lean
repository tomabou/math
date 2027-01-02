import NR15.Leaflet.Last
import NR15.Sameness.Compare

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
variable {Z Y : List (Fin n)} {r₀ : Bool} {σ : Fin n → ℤ}
  {v w : Fin n → F} {E : Ext F (Fin n → F)}
  {A B : Type} {init : Fin n → ℤ}

set_option maxHeartbeats 460000 in
theorem size_bound [Fintype X]
    (q : Join (Recording.label τ) (Branched.rowBits n k) c c' p p' K D G M N)
    (x₀ : Tolls τ init) (x₁ : Tolls τ (leaf c' p')) (h : ∀ i, init i ≤ leaf c p i + 8)
    (r : c.pin x = j) (e : 0 < (c.pole j).1) (v : x ≠ j) (m : D⁻¹ x i ≠ 0)
    (keep : ∀ {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
        {w u : Fin n → F} {α β : Spin.Structure (Fin n)} {P Q : FamilyOut F (Fin n)},
        let S := part c.pin j
        Comparable A₀ A₁ (Pane.link c.pin S q.old.alt) (Pane.link c'.pin S q.new.alt)
          (Pane.cut S D) (Pane.cut S G) (Recording.label τ) →
        Built false α (leaf c p) (clamp S p) (Branched.tones n k) P A₀ →
        Built false β (leaf c' p') (clamp S p') (Branched.tones n k) Q A₁ →
        respects (Recording.label τ) α → ∀ Z, Pick α Z →
        tested (Pane.link c.pin S q.old.alt) w u (A₀ (term F Z.reverse)) ≠ 0 →
        tested (Pane.link c'.pin S q.new.alt) (Pane.cut S D *ᵥ w) (Pane.cut S D *ᵥ u)
          (A₁ (term F Z.reverse)) ≠ 0) :
    p' i ≤ p x + slack (leaf c p) init (part c.pin j) := by
  obtain ⟨α,β,P,Q,A₀,A₁,w,b,a,d,z⟩ := q.pair j
  have j₀ : c.pin j = j := by rw [← r,q.old.fixed]
  obtain ⟨l,t₁,t₂,t₃⟩ := Leaflet.last q.old j₀ e
  obtain ⟨u,c₀,c₁,c₂⟩ := q.lifted r m
  have h₁ : x ∈ part c.pin j := r
  have z₀ : 0 + α.nodes = l + 1 := by rw [zero_add,← w.size];exact t₁
  obtain ⟨_,_,_,_,y,f,g,_⟩ := test_witness (κ:=tape c p (part c.pin j)) (a:=k)
    a.taped z₀ (Nat.zero_le _) t₂ t₃ h₁ v c₁
  have z₁ := z.inequality a.clean.built d.clean.built w.pairs b.pairs
    (keep z a.clean.built d.clean.built w.pairs)
    w.zone b.zone x₀ x₁ h (q.right j) (fun _ => q.column j₀) c₀ y
    (by rw [idle_test]; exact f)
  rw [c₂] at z₁
  rw [clamp,ite_eq_left (show j ∈ part c.pin j from j₀),clamp,ite_eq_left h₁] at g
  omega


end NR15.Sameness
