import NR15.Flag.VirtualNames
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


section
variable (x : Motion c d)
include x

theorem moved_strong (e : Strong c) : Strong d := by
  induction x with
  | stay => exact e
  | next _ _ h g => exact g (h e)
  | join _ _ h g => exact ⟨h e.1,g e.2⟩
  | lift u h => exact ⟨h e.1,by rw [← u.props.1];exact e.2⟩
  | unit => exact ⟨rfl,e⟩
  | rotate => exact ⟨⟨e.1,e.2.1⟩,e.2.2⟩
  | trade => exact ⟨⟨e.1.1,e.2⟩,e.1.2⟩

theorem moved_labels (e : Refill.Labels f ρ c) : Refill.Labels f ρ d := by
  induction x with
  | stay => exact e
  | next _ _ h g => exact g (h e)
  | join _ _ h g => exact ⟨h e.1,g e.2⟩
  | lift _ h => exact h e
  | unit => exact ⟨trivial,e⟩
  | rotate => exact ⟨⟨e.1,e.2.1⟩,e.2.2⟩
  | trade => exact ⟨⟨e.1.1,e.2⟩,e.1.2⟩

theorem moved_fees (e : c.FitsLeaves π s) : d.FitsLeaves π s := by
  induction x with
  | stay => exact e
  | next _ _ h g => exact g (h e)
  | join _ _ h g => exact ⟨h e.1,g e.2⟩
  | lift _ h => exact h e
  | unit => exact ⟨trivial,e⟩
  | rotate => exact ⟨⟨e.1,e.2.1⟩,e.2.2⟩
  | trade => exact ⟨⟨e.1.1,e.2⟩,e.1.2⟩

theorem moved_lasting (e : c.Lasting ρ s) : d.Lasting ρ s := by
  induction x with
  | stay => exact e
  | next _ _ h g => exact g (h e)
  | join _ _ h g => exact ⟨h e.1,g e.2⟩
  | lift _ h => exact h e
  | unit => exact ⟨trivial,e⟩
  | rotate => exact ⟨⟨e.1,e.2.1⟩,e.2.2⟩
  | trade => exact ⟨⟨e.1.1,e.2⟩,e.1.2⟩

theorem moved_pairs (e : c.full.Pairs relation) : d.full.Pairs relation := by
  induction x with
  | stay => exact e
  | next _ _ h g => exact g (h e)
  | join _ _ h g => exact ⟨h e.1,g e.2⟩
  | lift _ h => exact h e
  | unit => exact ⟨trivial,e⟩
  | rotate => exact ⟨⟨e.1,e.2.1⟩,e.2.2⟩
  | trade => exact ⟨⟨e.1.1,e.2⟩,e.1.2⟩

theorem moved_margin (h : Margin c μ r) : Margin d μ r :=
  fun l α e => h l α ((x.props.2.2.2.2.1 _ _).mpr e)

theorem moved_ok (e : Shelf.Ok z c f ρ π p χ Q A K) : Shelf.Ok z d f ρ π p χ Q A K := by
  obtain ⟨a,b₀,m,t,_,u⟩ := x.props
  exact ⟨e.width,x.keeps F e.tape,e.length.trans m,(u _).mp e.uniform,e.direct,
    fun i j h => e.openAt i j ((t i j).mpr h),e.values,e.fees,e.names,
    fun i => by rw [← b₀];exact e.virtual i,e.fixed,moved_labels x e.labels,
    moved_fees x e.leaves,moved_lasting x e.lasting,by rw [← a];exact e.scope⟩
end

theorem pairs (e : c.full.Pairs relation) (r : ℕ) : (place r c).full.Pairs relation := by
  induction c generalizing r with
  | real => exact e
  | cut => rw [place];split <;> exact e
  | merge _ _ h g => exact ⟨h e.1 _,g e.2 _⟩
  | rise _ _ h => exact h e _

def rebind (z : Shelf F) (ν : Replace.Packet F) (fee : Mem ℤ) : Shelf F :=
  (((z.board,fee),ν),z.2)

theorem shifted_ok (e : Shelf.Ok z c f ρ π p χ Q A K) (w : Strong c) (m : Named c ρ Γ jv time)
    (a : Room q r c) (y : Shift q c ρ π π₁)
    (h : ∀ i : Fin n, fee i.val = π₁ i)
    (u : Queue.Plan (bead q jv) Γ top bot time 0 0 c t S)
    (k : ν.1 = t) (v : Script q Γ jv top bot π₁ (orderTag n z.old) (orderTag n ν)) :
    Shelf.Ok (rebind z ν fee) (place r c) f ρ π₁ p χ Q A K := by
  refine ⟨e.width,bind v m.inside u e.tape a w y (fun g _ => m.fixed g),
    k.trans (layout_size u m.inside a).symm,uniform e.uniform r,e.direct,
    fun i j g => e.openAt i j ((together _ _ _ _).mp g),e.values,h,e.names,
    fun i => by rw [hidden];exact e.virtual i,e.fixed,labels e.labels _,y.fees a e.tape e.leaves,
    lasting e.lasting _,by rw [zone];exact e.scope⟩

theorem charted (e : Shelf.Ok z c f ρ π p χ Q A K) (m : Named c ρ Γ jv time)
    (v : Ledger.Columns.First (orderTag n z.old) jv door) :
    ∃ d S, Upper.Align.Motion c d ∧ Queue.Plan (bead q jv) Γ (Queue.post (bead q jv) door)
      (Queue.inset (bead q jv) door (code jv)) time 0 0 d
      (Queue.post (bead q jv) door z.old.1) S := by
  obtain ⟨d,l,S,h,t,k⟩ := Queue.index (wt:=bead q jv) m.directory v
    ⟨_,_,_,_,_,_,_,e.tape⟩ m.sites e.length m.marked
  rw [e.length,k]
  exact ⟨d,S,h,t⟩

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

