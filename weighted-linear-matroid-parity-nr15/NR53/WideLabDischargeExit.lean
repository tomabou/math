import NR53.WideLabDischargeReceipt
import NR53.WideLabReleaseColor

/-! Simultaneous release with the complete amended archive and the visible-leg witnesses. -/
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

set_option maxHeartbeats 2500000 in
theorem Backing.complete [NeZero n]
    (b₀ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (prices : o.costs = leafPrice n x₀)
    (sums : ∀ i : Fin n, Pile.Sums i.val (x₀.2 i.val))
    (st : Stored v e₁ o.base D k)
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ (leafFees y₁.width y₁.source.table)
      q₁ (tones y₁.width y₁.source.rows) P₂ G₁ C₂)
    (loc : InPort y₁.source σ₁ y₁.addr φ₁ y₁.hidden y₁.ranges X)
    (face : Bound.Face y₁.source φ₁ X (Spin.physical (forestForm C₂ G₁)) q₁ P₂ G₁)
    (enc : Flip.Encodes y₁.source.table.1 (Spin.physical (forestForm C₂ G₁))
      (rowBits y₁.width y₁.source.rows))
    (wide : Reduce.Peel.Wide y₁.width y₁.source.tape)
    (rows : KeepsRows y₁.width y₁.source.rows y₁.source.tape y₁.ranges.1)
    (dur : Distance y₁.width y₁.span y₁.elapsed y₁.source y₁.hidden y₁.lengths)
    (room : Spare y₁.width y₁.span y₁.elapsed maxH y₁.source y₁.hidden)
    (lo : 2 ≤ maxH) (hi : maxH ≤ 4*η^4+2)
    (clock : y₁.span ≤ η^2) (limit : y₁.elapsed < y₁.span+2)
    (tim : Timed X y₁.lengths) :
    let a := tables n r₁ D₁ H₁ x₀
    let d₂ := atEnd r₁ m x₀ stack a v y₁
    let b := finalBox x₀ a board₀ stack r₁ m v y₁ out
    (∃ u, Every (remnant e₁ o.base D o.labels) Set.univ (selectedTags solver d₂ m) u ∧
      vac ((forestForm C₂ G₁).C u) ≠ 0) →
    Restitution o K costs L J₀ answer y₁ σ₁ solver d₂ out e₁ D X
      (leafFees y₁.width y₁.source.table) q₁ (rowBits y₁.width y₁.source.rows) G₁ C₂ →
    Receipt b o r₁ k y₁ ∧ Completed o K costs L b answer η := by
  intro a d₂ b sel rest
  obtain ⟨u,y,nz⟩ := sel
  obtain ⟨j,δ₀,Γ,U₀,sh,β,Z,q,H,fill,mov,hit₁,mask,flip,ord,zone,ext,rel⟩ := rest
  have flag (i : Fin y₁.width) := (mask i).trans (hit₁ i)
  have v₁ := b₀.register prices sums st snd loc face enc wide rows sh flag hit₁ flip
  refine ⟨⟨_,_,_,_,_,_,_,_,v₁,flip.contact⟩,?_⟩
  obtain ⟨C₁,base,H₀,x,y₀,w,cards,eq,_⟩ := v₁
  have paint := Restore.ordinary_color mov flip.signs
  have stamp := Restore.permission rel loc paint
  have seen := face.sight_color (shade:=finalColor d₂.screen o.base D o.order e₁ Z)
    dur room lo (fun i m => paint i (mt (loc.marks i).mpr m)) hi b₀.hidden.positive clock limit
  exact w.replay sh face.tape.kept face.fits cards eq tim snd.odd snd.uniform
    o.colors snd.legal y nz rfl fill mov ord zone stamp flip.board flip.signs ext
    (fun _ h => snd.visible_iff.mp h) seen

/-! The archive, recovered output and entry arrays determine the exact input to the final file construction. -/
def dispatchBox (n r m D H : ℕ) (x₀ : Cabinet F) (board₀ : Flip.Board F)
    (addr : Addr) (stack : IndexStack F) (v : Log F) (y : Reentry F)
    (solver : Code F (Blocks.Task F) IDs) :=
  let a := tables n r D H x₀
  let d₂ := atEnd r m x₀ stack a v y
  finalBox x₀ a board₀ stack r m v y (recoverBoards solver n r x₀ a board₀ d₂ addr)

set_option maxHeartbeats 1100000 in
theorem Archived.discharge [NeZero n]
    (a₁ : Archived o K costs L J₀ v k answer y₁ rank maxH N opt)
    (b₀ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (prices : o.costs = leafPrice n x₀)
    (sums : ∀ i : Fin n, Pile.Sums i.val (x₀.2 i.val))
    (lo : 2 ≤ maxH) (hi : maxH ≤ 4*η^4+2)
    (clock : y₁.span ≤ η^2) (limit : y₁.elapsed < y₁.span+2)
    (step : k+1 ≤ 64*η^12) (rk : 5*y₁.source.rows ≤ η^12)
    (ps : Fintype.card V ≤ η^8) (u : 0 < δ) (alg : UniformCover δ solver c₁) :
    let b := dispatchBox n r₁ m D₁ H₁ x₀ board₀ addr stack v y₁ solver
    Receipt b o r₁ k y₁ ∧ Completed o K costs L b answer η := by
  intro b
  obtain ⟨_,σ,e,D,X,φ,q,P,G,C,st,snd,loc,_,face,enc,_,wide,tim,sel,res⟩ :=
    a₁.timed_handoff b₀ step rk ps u alg
  exact b₀.complete prices sums st snd loc face enc wide a₁.filed.rows
    a₁.distance a₁.spare lo hi clock limit tim sel res

end NR53.Wedge.Spin.Deferred.Ledger
