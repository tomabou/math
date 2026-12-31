import NR53.WideLabDischargeExit
import NR53.WideLabBoxesWidth

/-! Two guarded block tables and their joint range partition fit in the linear rank allowance. -/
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
open Circuit Elim NR53.Substitute
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}
open NR53.Wedge.Spin.Deferred.Ledger.Masks
variable {j₁ : V → Fin y₁.width} {δ₀ : V → Act F y₁.width}
    {Γ : V → Spin.Structure (Fin y₁.width)}
    {U₀ : V → Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
    {J₁ : Selection m} {base : V → ℕ} {ξ : Fin n → ℤ}
    {Δ : Set (Fin y₁.width)} {b₁ : Carton F}

variable {M₁ : Form F (Fin y₁.width → F)}
  {Q₀ : Fin y₁.width → ℤ} {χ₁ : Fin n → Bool} {g₁ : V}
open NR53.Wedge.Spin.Deferred.Ledger.Pack

variable {τ₂ : Fin y₁.width → ℤ}
  {M₂ : Form F (Fin y₁.width → F)}
  {β₁ : Spin.Structure (Fin y₁.width)}
  {sample : Ext F (Fin y₁.width → F)}
  {l₂ : Ordinary.Answer}

set_option maxHeartbeats 1900000 in
theorem Receipt.size
    (a : Receipt b₁ o r₁ k b₁.upper)
    (f : Hidden.Ticket n r₁ η N b₁.cabinet b₁.tables b₁.board)
    (old : Collect.mass n (Roll.layer b₁.lib) ≤ N)
    (new : b₁.upper.source.count ≤ 100*N)
    (slots : b₁.upper.ranges.1.1 ≤ 38*η^12)
    (step : k+1 ≤ 64*η^12) (rk : 5*b₁.upper.source.rows ≤ η^12)
    (ps : Fintype.card V ≤ η^8) (u : 0 < δ) :
    Ledger.Masks.Size b₁ η N δ := by
  obtain ⟨e,D,X,φ,j,Δ,Z,H,⟨C₁,base,H₀,x,y,v,_,_,compact⟩,flip⟩ := a
  have q : b₁.width = n := congrArg Prod.fst f.length
  have z : b₁.height = r₁ := congrArg Prod.snd f.length
  have c : b₁.cut.1 ≤ η^12 := (v.close.stored.roots.count).trans_le
    (ps.trans (Nat.pow_le_pow_right f.positive (by decide : 8 ≤ 12)))
  have l : tally (rowBits b₁.upper.width b₁.upper.source.rows) + 4*Fintype.card V + 1 ≤ 16*η^12 := by
    have := tally_first b₁.upper.width b₁.upper.source.rows
    have := ps.trans (Nat.pow_le_pow_right f.positive (by decide : 8 ≤ 12))
    have := pow_pos f.positive 12
    omega
  obtain ⟨x₁,x₂⟩ := active_bound (b₂:=b₁) o.cut l v.close flip rfl
    (fun i => (v.asked i).trans (v.active i).symm)
  have he : b₁.high.table.1 ≤ 128*η^12 := by
    have := Carton.high_card (b₂:=b₁) v.maps.inside.high
    omega
  have le : b₁.low.table.1 ≤ 128*η^12 := by
    have := Carton.low_card q z compact v.maps.inside.low
    have := f.room.rank
    have := pow_pos f.positive 12
    omega
  have sz : b₁.raw.plan.1 ≤ 256*η^12 :=
    v.maps.inside.route.count_le.trans (show b₁.high.table.1+b₁.low.table.1 ≤ _ from by omega)
  have main := flip.src.size
  refine ⟨?_,?_,?_,?_,f.room.start.rapid.count.trans_le old,new,v.maps.total,
    c,slots,he,le,sz,x₂,?_,⟨_,_,_,(v.maps.prepare v.prepared v.earlier
      v.high.exactMap x).actual⟩,⟨_,_,_,(v.maps.prepare v.prepared v.earlier
      v.low.exactMap y).actual⟩,wide_positive v.maps.upper v.prepared,?_,?_⟩
  · rw [q,z];exact f
  · rw [q];simpa using Fintype.card_le_of_injective _ e.injective
  · rw [q];exact main
  · rw [q];exact v.close.stored.link.size
  · rw [main];exact x₁
  · rw [q];exact wide_positive v.maps.lower v.earlier
  rw [q,z]
  exact Pull.permitted v.close o.cut f step sz u l _

end NR53.Wedge.Spin.Deferred.Ledger
