import NR15.Leaflet.Branch
import NR15.Leaflet.Walk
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

structure File (root : Fin n → Fin n) (c : Deck F n) (π p s : Fin n → ℤ)
    (J : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (L : Set (Fin n)) (κ : Replace.Packet F) (α : Spin.Structure (Fin n)) : Prop where
  zone : α.zone = L
  pairs : respects root α
  size : κ.1 = α.nodes
  share : ∀ x ∈ L, ∀ y, entire κ x y = (Reach.share y c x : ℤ)
  owners : ∀ i j, α.together i j → c.pin i = c.pin j
  joins : ∀ i ∈ L, ∀ j ∈ L, c.pin i = c.pin j → α.together i j
  saved : ∃ (P : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)),
    Kept (Branched.orderTag n κ).Known false 0 α π (clamp L p) s P A₀ ∧
    Samples L A₀ (fun i => M (axis F i)) (Reader.blocked c.pin J)

set_option maxHeartbeats 900000 in
theorem read (u : Roots root a χ p h K M) (g : Handoff.Inside L a) (r₀ : Binary root) :
    ∃ α, File root ⟨a,h⟩ (startPrices h a p) p (Branched.signs χ) (Uncut.change K M)
      M L (book a (clamp L p) h L) α := by
  obtain ⟨T,y,w,e⟩ := narrow u g
  let z := layer a (clamp L p) h L
  have m := seen e (clamp L p) h
  obtain ⟨j,_⟩ := ByOwner.records (b₀:=Collect.start z) r₀ (Branched.sign_odd χ) m y
    (fun k v => u.trees k v.2) w (Nat.lt_succ_self _)
  have t : a ⁻¹' centers a L = L := Set.ext fun i => (e i).symm
  rw [t] at j
  obtain ⟨_,α,Q,A₀,len,d,b,h₀,h₁,k,_,r⟩ := j
  refine ⟨α,d,b,?_,?_,h₀,h₁,Q,A₀,k _ (.refl _),r⟩
  · change 0 + α.nodes = (book a (clamp L p) h L).1 at len
    rwa [zero_add,eq_comm] at len
  intro x l y'
  have t₀ := through m y w (Nat.lt_succ_self _) (Collect.start z) x y'
  rw [ite_eq_left ((e x).mp l),time_eq (aligned u)] at t₀
  exact t₀.trans (zero_add _)

theorem File.map [NeZero n] (u : File root c π p s J M L κ α) (e : i ∈ L) :
    Old.basis n κ κ.1 (axis F i) = M (axis F i) := by
  obtain ⟨P,A₀,f,g⟩ := u.saved
  rw [Old.final_basis f.taped u.size]
  have b := g.axis_at i e
  rw [basisElt,f.clean.built.axis] at b
  simpa only [first_atom] using congrArg firstVec b


end NR15.Leaflet
