import NR15.Flag.VirtualConnect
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


structure Scheme (V : Type) [Fintype V] [DecidableEq V] (z : Shelf F) (c : Upper (Fin n))
    (ρ : Fin n → Fin n) (r : ℕ) where
  parts : V → Spin.Structure (Fin n)
  center : V → Fin n
  date : V → ℤ
  prior : Upper (Fin n)
  relabel : Fin (roster z).1 ≃ V
  used : Finset V
  names : Named c ρ parts center date
  pass : Numbered z r parts center relabel
  sort : Motion c prior
  room : Room (q₀ z.old r) r prior
  list : Queue.Plan (bead (q₀ z.old r) center) parts (Queue.post (bead (q₀ z.old r) center)
    (gate z.old r center)) (Queue.inset (bead (q₀ z.old r) center)
    (gate z.old r center) (code center)) date 0 0 prior
    (Queue.post (bead (q₀ z.old r) center) (gate z.old r center) z.old.1) used

namespace Scheme
variable {R : ℕ}

theorem possible (v : Shelf.Ok z c f ρ π p χ Q A K)
    (m : Synced emb B D c ρ π (signs χ)) (y : Margin c z.old R) (e : r ≤ R) :
    Nonempty (Scheme V z c ρ r) := by
  obtain ⟨Γ,time,u⟩ := ReserveSplit.names m v.tape.clean.build
  have w := valid u v
  obtain ⟨e₀,y₀⟩ := w.listing
  obtain ⟨d,S,h,t⟩ := charted (q:=q₀ z.old r) v u (first z.old r _)
  have v' := moved_ok h v
  have b := Room.of_margin (moved_margin h y) e v'.length v'.tape
  exact ⟨⟨Γ,_,time,d,e₀,S,u,⟨w,y₀⟩,h,b,t⟩⟩

variable (x : Scheme V z c ρ r)
def result := place r x.prior
def adjust (π : Fin n → ℤ) := shift (q₀ z.old r) x.prior ρ π
theorem support : x.result.zone = c.zone :=
  (zone r x.prior).trans x.sort.props.1.symm
theorem shade : x.result.hidden = c.hidden :=
  (hidden r x.prior).trans x.sort.props.2.1.symm
theorem external (h : i ∉ c.hidden) : x.adjust π i = π i := by
  apply ite_eq_right
  rwa [← x.sort.props.2.1]

theorem consistent (v : Shelf.Ok z c f ρ π p χ Q A K) (w : Strong c) :
    Shelf.Ok (changeZ z r) x.result f ρ (x.adjust π) p χ Q A K := by
  have u := moved_ok x.sort v
  have a := x.names.moved x.sort
  exact shifted_ok u (moved_strong x.sort w) a x.room shifted
    (read_fee a u x.room) x.list x.pass.count (x.pass.script a u x.room)

theorem matching (m : Synced emb B D c ρ π s) :
    Synced emb B D x.result ρ (x.adjust π) s :=
  synced_shift (moved_sync m x.sort) x.room shifted

theorem all (h : Strong c) : Strong x.result :=
  strong (moved_strong x.sort h) _

theorem preserves (u : c.full.Pairs relation) : x.result.full.Pairs relation :=
  pairs (moved_pairs x.sort u) _

theorem sites (h : x.result.Site l α) :
    ∃ l', c.Site l' α := by
  obtain ⟨t,y,_⟩ := x.room.site h
  exact ⟨_,(x.sort.props.2.2.2.2.1 _ _).mpr y⟩

end Scheme
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

