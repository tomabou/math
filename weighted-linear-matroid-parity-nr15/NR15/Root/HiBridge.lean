import NR15.Root.HiStill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair

namespace Bridge
variable (w₀ : Bridge τ μ P C x f α Q D)
variable {q₀ : Fin n → ℤ} {V : Fin n → FamilyOut F (Fin n)}
  {φ : Fin n → Fin n}
include w₀


omit w₀ in
theorem real_respects (e : β.Pairs (realPair τ)) : Reader.respects (Recording.label τ) β := by
  induction β with
  | void => trivial
  | pair =>
    have h := realPair.labels e
    exact h.1.trans h.2.symm
  | merge _ _ a b => exact ⟨a e.1,b e.2⟩
  | stretchBy _ _ q => exact q e

theorem spread (u₀ : Crop.Slots (Function.Embedding.refl (Fin n)) (orderTag n f) (orderTag n g))
    (e : g.1 = f.1) :
    Bridge τ μ P C x g α Q D := by
  obtain ⟨Y,B,b⟩ := w₀.recorded
  have t : Copies n f 0 g 0 α.nodes := by
    intro l v
    rw [zero_add]
    have h : l < f.1 := v.trans_eq w₀.size.symm
    obtain ⟨j,_,j₀,_⟩ := b.taped.colors (Nat.zero_le l) (by rw [zero_add];exact v)
    refine ⟨h.trans_eq e.symm,u₀.zone _ h,u₀.time _ h,u₀.price _ h,?_,funext (u₀.row _ h)⟩
    exact Eq.trans (u₀.pin _ h j j₀) j₀.symm
  have s := Copies.keep b t
  refine ⟨w₀.keyed,w₀.zone,w₀.carries,w₀.internal,e.trans w₀.size,⟨Y,B,s⟩,?_,w₀.other⟩
  rw [w₀.raw,Old.final_basis b.taped w₀.size,Old.final_basis s.taped (e.trans w₀.size)]

omit w₀ in
theorem agrees (j : Bridge τ μ P C x pack.1.tape α Q D)
    (tag : FixedTags μ τ pack)
    (u₀ : Supports A w L J S l ν' pack β q P₀ A₀ H)
    (z : Global ν' pack.1 β q P₀ A₀ H φ V) : Follows μ φ := by
  obtain ⟨e,h⟩ := tag.post u₀
  intro i k a
  by_cases b : i ∈ realm ν'
  · have c : k ∈ realm ν' := (z.here k).mpr (a ▸ (z.here i).mp b)
    obtain ⟨_,_,v⟩ := j.recorded
    have r := Old.raised_together z.order.kept.taped (real_respects z.pairs) (z.together _ b _ c a)
    rw [zero_add,← z.count,show pack.1.count = α.nodes from j.size, h] at r
    rcases r with t|t
    · exact tag.pin _ _ t
    have v₀ : i ∈ α.zone := j.zone.symm ▸ e ▸ b
    exact (j.keyed _ v₀ _).mp (v.taped.past (by intro k u;omega) v₀ (by rwa [zero_add]))
  have c : k ∉ realm ν' := fun t => b ((z.here i).mpr (a.symm ▸ (z.here k).mp t))
  rw [z.ext_pin b,z.ext_pin c,h] at a
  exact tag.pin _ _ a

omit w₀ in
theorem fee (j : Bridge τ μ P C x pack.1.tape α Q D)
    (tag : FixedTags μ τ pack)
    (u₀ : Supports A w L J S l ν' pack β q P₀ A₀ H)
    (z : Global ν' pack.1 β q P₀ A₀ H φ V)
    (v : ∀ i : Fin n, pack.2.2 i.val = 0 → pack.1.table.2 i.val = x.2 i.val)
    (c : pack.2.2 i.val = 0) : q i = Q i := by
  obtain ⟨e,h⟩ := tag.post u₀
  have r : α.zone = realm ν' := j.zone.trans e.symm
  by_cases b : i ∈ α.zone
  · obtain ⟨_,_,y⟩ := j.recorded
    have v₀ (i : Fin n) (w : i ∈ α.zone) : leafValues n x i = pack.1.table.2 i.val := by
      have t : i ∈ realm ν' := r ▸ w
      exact (v i ((u₀.marks i).trans (ite_eq_right (real_active ν' t)))).symm
    have t := Old.previous y.taped (by intro k u;omega) v₀ i b
    rw [zero_add,← j.size] at t
    exact (z.live i).price.symm.trans t
  exact (u₀.outside _ (by rwa [← r])).trans ((v _ c).trans (j.other _ b).symm)

end Bridge
end Logbook
end NR15.Root.High
