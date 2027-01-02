import NR53.LapwingShelfSetup
import NR53.WideLabBoardCollected

/-! Keep the actual mask, the hidden support and the board recovered by the same invocation of the lower solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}

def Delivered (o : Atlas F V n d m) (solver : Code F (Blocks.Task F) IDs)
    (d₂ : Desk F) (out : Returned F) (e₁ : Fin y₁.width ↪ Fin n)
    (D : V → Act F n) (X : Upper (Fin y₁.width)) (p₁ q₁ : Fin y₁.width → ℤ)
    (t₁ : Fin y₁.width → Bool) (P₂ : FamilyOut F (Fin y₁.width))
    (G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F))
    (C₂ : Form F (Fin y₁.width → F)) : Prop :=
  let p := blend e₁ X o.costs p₁
  let s := blend e₁ X o.base.side (signs t₁)
  let fee := ∑ g, weights o.base D g
  ∃ j δ₀ Γ U₀, ∃ sh : Shelved e₁ o.base D o.labels (Branched.ticket o.task) o.costs
      o.shape o.lower j δ₀ Γ U₀,
    let A := (chain sh.base U₀ δ₀ o.order).trans G₁
    ∃ β x₁ Z₀ q t' P' A₁ B₀ E Y K, Filled Γ X β univ ∧
      Replacement β X.hidden p s q₁ (signs t₁) (o.offset D) fee P₂ A x₁ Z₀ q t' P' A₁ B₀ E Y ∧
      Restored β X.hidden p s q₁ (o.offset D) fee C₂ A Z₀ q K ∧
      (∀ i, i ∈ Z₀ ↔ i ∈ hit solver d₂ (Branched.ticket o.task) e₁) ∧
      (∀ i : Fin y₁.width, out.2.1 i.val = true ↔ i ∈ Z₀) ∧
      Flipped out.2.2 e₁ o.base D d₂ o.order Z₀
        (contactForm o.base.sockets o.base o.lower D o.order (Pad e₁ (forestForm C₂ G₁))) K s

/-! Project the terminal certificates into the lower batch. Row counts and journal length cover the full cost. -/
set_option maxHeartbeats 2600000 in
theorem Backing.recover [NeZero n]
    (b₁ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (st : Stored v e₁ o.base D k)
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ (leafFees y₁.width y₁.source.table)
      q₁ (tones y₁.width y₁.source.rows) P₂ G₁ C₂)
    (loc : InPort y₁.source σ₁ y₁.addr φ₁ y₁.hidden y₁.ranges X)
    (enc : Flip.Encodes y₁.source.table.1 (Spin.physical (forestForm C₂ G₁))
      (rowBits y₁.width y₁.source.rows))
    (step : k+1 ≤ 64*η^12)
    (rk : 5*y₁.source.rows ≤ η^12) (ps : Fintype.card V ≤ η^8)
    (u : 0 < δ) (alg : UniformCover δ solver c₁) :
    let a := tables n r₁ D₁ H₁ x₀
    let d₂ := atEnd r₁ m x₀ stack a v y₁
    let out := recoverBoards solver n r₁ x₀ a board₀ d₂ addr
    Authorized n r₁ η N x₀ a board₀ d₂ addr solver c₁ δ ∧
    Delivered (y₁:=y₁) o solver d₂ out e₁ D X (leafFees y₁.width y₁.source.table)
      q₁ (rowBits y₁.width y₁.source.rows) P₂ G₁ C₂ := by
  intro a d₂ out
  have cl := b₁.closing st snd loc enc
  obtain ⟨C₁,s₀,R₁,ν,d₀,r,w,_,z,old⟩ := b₁.saved
  obtain ⟨j,δ₀,Γ,U₀,sh⟩ := o.data.current snd.path snd.synced
  obtain ⟨_,build⟩ := snd.build
  have bound : tally (rowBits y₁.width y₁.source.rows) + 4*Fintype.card V + 1 ≤ 16*η^12 := by
    have := tally_first y₁.width y₁.source.rows
    have := ps.trans (Nat.pow_le_pow_right b₁.hidden.positive (by decide : 8 ≤ 12))
    have := pow_pos b₁.hidden.positive 12
    omega
  obtain ⟨paid,rest⟩ := sh.recover w r z b₁.labels old b₁.hidden rfl build snd.synced
    (show CutList o.order from ⟨o.nodup,o.all⟩) snd.uniform o.colors snd.legal cl step bound u alg
  exact ⟨paid,j,δ₀,Γ,U₀,sh,rest⟩

/-! Retain the realizing sample of the same uniform choice used in physical recovery. -/
section
open NR53.Substitute

set_option maxHeartbeats 2600000 in
theorem Backing.sample [NeZero n]
    (b₁ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (st : Stored v e₁ o.base D k)
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ (leafFees y₁.width y₁.source.table)
      q₁ (tones y₁.width y₁.source.rows) P₂ G₁ C₂)
    (loc : InPort y₁.source σ₁ y₁.addr φ₁ y₁.hidden y₁.ranges X)
    (enc : Flip.Encodes y₁.source.table.1 (Spin.physical (forestForm C₂ G₁))
      (rowBits y₁.width y₁.source.rows))
    (step : k+1 ≤ 64*η^12)
    (rk : 5*y₁.source.rows ≤ η^12) (ps : Fintype.card V ≤ η^8)
    (alg : UniformCover δ solver c₁) :
    let a := tables n r₁ D₁ H₁ x₀
    let d₂ := atEnd r₁ m x₀ stack a v y₁
    ∃ sample, Every (remnant e₁ o.base D o.labels) Set.univ (selectedTags solver d₂ m) sample ∧
      vac ((forestForm C₂ G₁).C sample) ≠ 0 := by
  intro a d₂
  have cl := b₁.closing st snd loc enc
  obtain ⟨C₁,s₀,R₁,ν,d₀,r,_,_,_,_⟩ := b₁.saved
  have b := r.book.mass
  have y := r.book.scale.2
  have t := b₁.hidden.room.width
  have z := b₁.hidden.room.rank
  have l := b₁.hidden.broad
  have w : 0 < η^12 := pow_pos b₁.hidden.positive _
  have extra := ps.trans (Nat.pow_le_pow_right b₁.hidden.positive (by decide : 8 ≤ 12))
  have u₀ := tally_first y₁.width y₁.source.rows
  have s₀ : d₂.2.1.2 ≤ 4096*N := by
    change m ≤ _
    have := label_count o.task
    omega
  have sized := cl.size (r':=64*η^12) (U':=4096*N)
    (by omega : R₁.m ≤ _) (by omega) s₀ (by omega) (by omega) step
  exact (Ledger.select alg (r.catalogue rfl cl) sized).1

end

end NR53.Wedge.Spin.Deferred.Ledger
