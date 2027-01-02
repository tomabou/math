import NR15.Leaflet.Read
import NR53.TieLabMidReceiptRelay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Leaflet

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

theorem exact_basis (u : Roots root a χ p h K M) (y : Binary root) :
    Old.basis n (book a (clamp Set.univ p) h Set.univ)
      (book a (clamp Set.univ p) h Set.univ).1 = M := by
  obtain ⟨α,q⟩ := read (L:=Set.univ) u (fun _ _ _ => Iff.rfl) y
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact q.map (Set.mem_univ i)

variable {K' : Matrix (Fin n) (Fin n) F} {χ' : Fin n → Bool}
  {z₀ : Cabinet F} {v v' : Grid F}

theorem unique (u : Roots root a χ p h K M) (u' : Roots root a χ' p h K' N)
    (y : Binary root) : M = N := (exact_basis u y).symm.trans (exact_basis u' y)

theorem roots_from_level {g : Fin n → Fin n} {z : Cabinet F} {τ : Reprice.Task X n} {V : Grid F} (l : Levelled τ g z V K M) :
    Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M := by
  obtain ⟨_,_,_,_,_,a,t,v,_⟩ := l.listed
  rw [v]
  refine ⟨fun i => by simp [Wedge.home,a.own],t.alt,l.matrix.2.1,t.inject,
    t.trees,?_,t.valid,t.parity⟩
  obtain ⟨P,q⟩ := t.shelves
  intro i r
  have f : {j | Wedge.home a j = i} = {j | a.ofAxis j = a.ofAxis i} := by
    ext j
    exact (show Wedge.home a j = i ↔ a.ofAxis j = a.ofAxis i from by rw [← home_iff,r])
  rw [f]
  have w := q (a.ofAxis i)
  rw [show a.hub (a.ofAxis i) = i from r] at w
  exact ⟨_,w⟩

theorem same_level [Fintype X] (q : Levelled τ a z₀ v K M)
    (r₀ : Levelled τ a z₀ v' K' N) : M = N :=
  unique (roots_from_level q) (roots_from_level r₀) (Phys.Reader.binary τ)

theorem local_change (u : File root c π p s J M L κ α)
    (v : Kept (Branched.orderTag n κ).Known false 0 α π (clamp L p) s P A₀)
    (m : i ∈ L) : mat A₀ (axis F i) = M (axis F i) := by
  rw [← Old.final_basis v.taped u.size]
  exact u.map m


end NR15.Leaflet
