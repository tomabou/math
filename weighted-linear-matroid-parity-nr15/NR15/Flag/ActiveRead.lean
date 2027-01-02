import NR15.Tier.WsMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}


namespace Reading
variable (u : Received task s c τ d N H b₁ t₀ T κ z W₀ K J)
    (r : Arrival z T (initial n z K) τ.root J x₁ V C M)

include r

theorem depth (v : currentPin n x₁.cabinet i = currentPin n x₁.cabinet j) :
    depthOf x₁.cabinet i = 0 ↔ depthOf x₁.cabinet j = 0 := by
  have h := r.trees
  rw [depthOf,depthOf,← (h.valid i).head,← (h.valid j).head,h.top_size i,h.top_size j,v]

theorem flat (h : depthOf x₁.cabinet i = 0) :
    currentPin n x₁.cabinet i = τ.root i := by
  have v := r.names i
  rw [pointed,savedName,ite_eq_left (show 0 = (x₁.cabinet.2 i.val).2.1 from h.symm)] at v
  exact Fin.ext ((r.typed i).symm.trans v)

include u

theorem same (v : currentPin n x₁.cabinet i = currentPin n x₁.cabinet j)
    (h : depthOf x₁.cabinet i = 0)
    (b : i ∈ c.zone) (t : i ∉ c.hidden) :
    rowBits n d j = rowBits n d i := by
  have w := u.first.task
  have e : j ∈ part τ.root (τ.root i) :=
    (flat r ((depth r v).mp h)).symm.trans (v.symm.trans (flat r h))
  rw [(w.fiber b t).1] at e
  rcases Set.mem_insert_iff.mp e with g|g
  · rw [g]
  exact (congrArg (rowBits n d) (Set.mem_singleton_iff.mp g)).trans (w.color i)

theorem marked (h : 0 < depthOf x₁.cabinet i) :
    ∃ k < κ.1, cluster x₁.cabinet i = Old.area n κ k := by
  obtain ⟨_,δ,a,b⟩ := r.curve
  have p : Fallen n z T x₁.cabinet δ := ⟨⟨_,a⟩,b,u.first.valid,r.typed⟩
  have t := u.origin.chart
  rw [p.height] at h
  obtain ⟨k,j,c₀,q⟩ := t.reverse_event (Nat.lt_of_sub_pos h)
  refine ⟨k,j,Set.Subset.antisymm ?_ ?_⟩
  · intro l x
    have m : currentPin n x₁.cabinet l = currentPin n x₁.cabinet i := x
    have w := p.synchronized m
    have n₀ : 0 < depthOf x₁.cabinet l := Nat.pos_of_ne_zero
      (fun e => by have := (depth r m).mp e;rw [p.height] at this;omega)
    rw [p.height] at n₀
    apply t.coincide j c₀ (by rw [← q,← w];exact Nat.lt_of_sub_pos n₀)
    rw [← q,← w,← a.label l,m,a.label i,q,t.level_at j c₀]
  intro l x
  exact (p.retained t j c₀ x q.le).2.symm

end Reading

end Pinnacle
end NR53.Repair.Actual.Middle.Veil

