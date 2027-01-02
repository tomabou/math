import NR15.Flag.VirtualWrite
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Queue
variable {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin n)} {jv : V → Fin n} {door wt bot key : V → ℕ}
  {top : ℕ → ℕ} {time : V → ℤ} {g : V} {S : Finset V}
  {η : Archive F (Fin n)} {ν : Replace.Packet F}

variable {B : Base V n} {D : V → Act F n} {f : Fin n → Fin n}
local notation "emb" => Function.Embedding.refl (Fin n)

open Upper.Align NR15.Root.Mid NR15.Flag.Lobby NR53.Branched.Refill
variable {relation : Fin n → Fin n → Prop} {z : Shelf F} {fee : Mem ℤ}
    {χ : Fin n → Bool} {K : Form F (Fin n → F)}

open NR15.Flag.Glass NR53.Branched.UpperFile
namespace Registry
variable {a : Ids} {i₀ : ℕ}


open Reduce Reduce.Peel

theorem read_col (h : k < μ.1) (i : Fin n) :
    (orderTag n μ).col k i = μ.2.2 k i.val := by
  change rectangle μ.1 n μ.2.2 k i.val = _
  exact rectangle_in _ h i.isLt

namespace Numbered
variable {e : Fin (roster z).1 ≃ V} (u : Numbered z r Γ jv e)
include u
local notation "price" => q₀ z.old r
local notation "toll" => bead (price) jv
local notation "doors" => gate z.old r jv
local notation "order₀" => Queue.post (toll) (doors)
local notation "order₁" => Queue.inset (toll) (doors) (code jv)
local notation "plan" => routes z r
local notation "out" => tape (plan) z

theorem copied (a : k < z.old.1) :
    order₀ k < (out).1 ∧ fetch (out) (order₀ k) = fetch z.old k := by
  rw [← u.top_entry a.le]
  refine ⟨u.top_lt a,?_⟩
  change readAt (emitted (plan) z) ((plan).2.1 k) = _
  rw [include_miss]
  · exact insert_read a fun i b v => by
      rcases lt_or_gt_of_ne v with g|g
      · exact (u.order g b.le).ne
      exact (u.order g a.le).ne'
  intro i h y
  exact u.apart a ⟨i,h⟩ y

theorem added (m : Function.Injective (code jv)) (a : 0 < toll g) :
    order₁ g < (out).1 ∧ fetch (out) (order₁ g) =
      (directive z (noted z r) (code jv g), raw (code jv g)) := by
  obtain ⟨i,rfl⟩ := e.surjective g
  have h := (u.token i).mpr a
  rw [← u.branch]
  refine ⟨u.branch_lt i h,?_⟩
  change readAt (emitted (plan) z) ((plan).2.2 i.val) = _
  have d : picked (plan) i.val = code jv (e i) := u.label i
  rw [include_read i.isLt h, d]
  · rfl
  exact fun j y b w => congrArg Fin.val (u.inj m i ⟨j,y⟩ h b w)

theorem old_area (a : k < z.old.1) :
    Old.area n (out) (order₀ k) = Old.area n z.old k := by
  have b : ((out).2.1.2 (order₀ k)) = z.old.2.1.2 k := congrArg Prod.fst (u.copied a).2
  ext i
  change ((out).2.1.2 _).2.2.2.2 i.val = true ↔ _
  rw [b]
  exact Iff.rfl

theorem script (m : Named c ρ Γ jv time) (v : Shelf.Ok z c f ρ π p χ Q A K)
    (a : Room (price) r c) :
    Script (price) Γ jv (order₀) (order₁) (shift (price) c ρ π)
      (orderTag n z.old) (orderTag n (out)) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro k y
    obtain ⟨t,d⟩ := u.copied y
    have b : (out).2.2 (order₀ k) = z.old.2.2 k := congrArg Prod.snd d
    refine ⟨t,congrArg Prod.fst d,?_⟩
    funext i
    rw [read_col t,read_col (μ:=z.old) y,b]
  intro g y
  have h : 0 < toll g := by simp [bead,Nat.ne_of_gt y]
  obtain ⟨t,d⟩ := u.added m.directory.inj h
  have b : (out).2.1.2 (order₁ g) = directive z (noted z r) (code jv g) :=
    congrArg Prod.fst d
  have j : (out).2.2 (order₁ g) = raw (code jv g) := congrArg Prod.snd d
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · intro i
    change ((out).2.1.2 _).2.2.2.2 i.val = true ↔ _
    rw [b];exact u.valid.area_iff _ _
  · change ((out).2.1.2 _).2.2.2.1 = _
    rw [b,directive,u.valid.slot]
  · change ((out).2.1.2 _).2.2.1 = _
    rw [b]
    have f := read_fee m v a (jv g)
    rw [fees,tab_in _ _ ((jv g).isLt.trans_eq v.width.symm)] at f
    exact f
  · change ((out).2.1.2 _).1 = (jv g).val
    rw [b];rfl
  funext i
  rw [read_col t,j]
  exact raw_at _ _

theorem padded (m : Function.Injective (code jv)) (b : Padded n z.old) :
    Padded n (out) := by
  intro k t i w
  rcases u.complete m t with ⟨j,y,rfl⟩|⟨j,y,rfl⟩
  · rw [u.top_entry y.le,(u.copied y).2]
    exact b j y i w
  rw [u.branch,(u.added m ((u.token _).mp y)).2]
  exact area_pad _ _ _ (u.valid.width.trans_le w)

end Numbered
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

