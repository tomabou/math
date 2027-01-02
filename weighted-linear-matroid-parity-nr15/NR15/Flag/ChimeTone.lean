import NR15.Root.MdCarrier
import NR15.Blank.Passage
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {h : Shelf F} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

open NR53.Wedge.Spin.Deferred.Ledger.Masks NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open NR53.Wedge.Recover Spin.Fold
variable {Θ : Fin n → ℤ} {Y : List (Fin n)}

theorem traffic (s : signs χ = Θ) (e : i ∈ Z) (p : j ∈ Z)
    (t : ∀ k ∈ Z, signs ψ k = edge i j Θ k) :
    Weave.dark ψ Z = Weave.dark χ Z - gap i j Θ := by
  by_cases a : i = j
  · rw [a, gap_self,sub_zero]
    apply sum_congr rfl
    intro z₀ _
    by_cases q : z₀ ∈ Z
    · have e := t _ q
      rw [a,edge_self,← s] at e
      unfold signs at e
      cases h : ψ z₀ <;> cases w : χ z₀ <;> simp [q,h,w] at e ⊢
    simp [q]
  let Z₀ := [i,j]
  have t₀ : Exactly {z₀ | z₀ ∈ Z₀} (Z) Z₀ := by
    intro z₀;constructor
    · intro y
      refine ⟨?_,y⟩
      simp only [Z₀,List.mem_cons,List.not_mem_nil,or_false] at y
      rcases y with rfl|rfl
      · exact e
      exact p
    exact fun w => w.2
  have z : Z₀.Nodup := by simp [Z₀,a]
  have x := dark_change (χ:=χ) (χ':=ψ) z t₀ (by
    intro z₀ c
    rw [t z₀ c,s]
    by_cases w : z₀ = i
    · subst z₀;simp [edge,switch,onSide,Z₀,a]
    by_cases w' : z₀ = j
    · subst z₀;simp [edge,switch,onSide,Z₀,Ne.symm a]
    simp [edge,switch,onSide,Z₀,w,w'])
  rw [s] at x
  simpa [gap,switch,Ne.symm a,Z₀,weight] using x

theorem edge_size (s : signs χ = Θ) (e : i ∈ Z) (p : j ∈ Z)
    (t : ∀ k ∈ Z, signs ψ k = edge i j Θ k) :
    sizeAt N H ψ Z j = sizeAt N H χ Z i := by
  unfold sizeAt
  rw [traffic s e p t,s,t j p]
  simp only [gap,edge,switch,ite_true]
  ring

theorem after_size (u : c.Changed ρ θ Y) (y : c.Site l₀ α) (w : i ∈ α.zone)
    (p : ∀ j ∈ α.zone, signs ψ j = twist Y (signs χ) j) :
    sizeAt N H ψ α.zone (θ i) = sizeAt N H χ α.zone (ρ i) := by
  have a : (Upper.cut l₀ α).Changed ρ θ Y := by
    clear p w
    induction c with
    | real => exact False.elim y
    | cut =>
      obtain ⟨rfl,rfl⟩ := y
      exact u
    | rise _ _ t => exact t u y
    | merge _ _ a b => exact y.elim (a u.1) (b u.2)
  obtain ⟨k,q,m,r,z⟩ := a
  rw [(z i w).1,(z i w).2.1]
  apply edge_size rfl q r
  intro x h
  rw [p x h]
  by_cases s : k = m
  · rw [s,edge_self]
    simp [twist,(z x h).2.2,s]
  by_cases b₀ : x = k
  · subst x
    simp [twist,(z k h).2.2,s,edge,switch]
  by_cases b₁ : x = m
  · subst x
    simp [twist,(z m h).2.2,s,Ne.symm s,edge,switch]
  simp [twist,(z x h).2.2,b₀,b₁,edge,switch]

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
