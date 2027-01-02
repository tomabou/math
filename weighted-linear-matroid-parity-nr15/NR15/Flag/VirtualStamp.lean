import NR15.Flag.VirtualRank
import NR15.Flag.VirtualOrder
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

abbrev old (z : Shelf F) (a : Notes) (k : ℕ) := rank a k z.width
abbrev add (a : Notes) (i : ℕ) := rank a (a.2 i).1 i

theorem Valid.old (h : Valid Γ (roster z) jv z) (r k : ℕ) :
    Registry.old z (noted z r) k =
      Queue.post (bead (q₀ z.old r) jv) (gate z.old r jv) k := by
  rw [Registry.old,h.rank,Queue.before_post]
  congr 2
  ext g
  have l : code jv g < z.width := by rw [h.width];exact (jv g).isLt
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and]
  unfold before
  exact ⟨fun t => t.elim Nat.le_of_lt (fun t => t.1.le),
    fun y => (lt_or_eq_of_le y).imp_right (fun m => ⟨m,l⟩)⟩

theorem Valid.add (h : Valid Γ (roster z) jv z) (r : ℕ) (g : V) :
    Registry.add (noted z r) (code jv g) =
      Queue.inset (bead (q₀ z.old r) jv) (gate z.old r jv) (code jv) g := by
  rw [Registry.add,h.slot,h.rank,Queue.inset,Queue.start,Nat.add_assoc]
  dsimp
  let a := gate z.old r jv
  let d := code jv
  have e : Disjoint (univ.filter fun i => a i < a g)
      (univ.filter fun i => a i = a g ∧ d i < d g) :=
    disjoint_filter.mpr fun i _ p t => p.ne t.1
  rw [← sum_union e]
  congr 2
  ext i
  rw [mem_filter,mem_union,mem_filter,mem_filter]
  simp only [mem_univ,true_and];rfl

theorem Valid.size (h : Valid Γ (roster z) jv z) (r : ℕ) :
    Registry.old z (noted z r) z.old.1 ≤ z.old.1 + (roster z).1 := by
  obtain ⟨e,_⟩ := h.listing
  rw [h.old,Queue.size (k:=z.old.1) (fun g => (first z.old r jv g).1)]
  exact Nat.add_le_add_left ((card_le_univ _).trans_eq
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin _))) _

def feeAt (z : Shelf F) (a : Notes) (i : ℕ) :=
  if z.cut i then
    if z.owner i = i then z.fee i - (a.2 (z.owner i)).2
    else z.fee i + (a.2 (z.owner i)).2
  else z.fee i

def fees (z : Shelf F) (a : Notes) := tab 0 z.width (feeAt z a)
def areaAt (z : Shelf F) (j i : ℕ) := z.cut i && decide (z.owner i = j)
def area (z : Shelf F) (j : ℕ) := tab false z.width (areaAt z j)

theorem read_fee (m : Named c ρ Γ jv time) (v : Shelf.Ok z c f ρ π p χ Q A K)
    (e : Room (q₀ z.old r) r c) (i : Fin n) :
    fees z (noted z r) i.val = shift (q₀ z.old r) c ρ π i := by
  rw [fees,tab_in _ _ (i.isLt.trans_eq v.width.symm),feeAt,v.fees,shift]
  by_cases h : i ∈ c.hidden
  · obtain ⟨l,α,y,u⟩ := hit_site h
    obtain ⟨g,rfl,_⟩ := m.covers _ _ y
    have b : z.owner i.val = code jv g := ((valid m v).area g i).mpr u |>.2
    rw [ite_eq_left ((v.virtual _).mpr h),ite_eq_left h,b,(valid m v).slot,m.clock e u,
      m.name _ _ u]
    simp [stretch,code,Fin.val_inj,sub_eq_add_neg]
  rw [ite_eq_right h,ite_eq_right (mt (v.virtual _).mp h)]

theorem Valid.area_iff (h : Valid Γ (roster z) jv z) (g : V) (i : Fin n) :
    Registry.area z (code jv g) i.val = true ↔ i ∈ (Γ g).zone := by
  rw [Registry.area,tab_in _ _ (i.isLt.trans_eq h.width.symm)]
  rw [areaAt,Bool.and_eq_true,decide_eq_true_eq]
  exact h.area g i

theorem area_pad (z : Shelf F) (i j : ℕ) (e : z.width ≤ i) :
    area z j i = false := by
  rw [area,tab_out _ _ e]

def directive (z : Shelf F) (a : Notes) (i : ℕ) : Replace.Directive :=
  (i,(fun _ => 0),feeAt z a i,(a.2 i).2,area z i)

def raw (i : ℕ) := store (fun _ => (0:F)) i 1

theorem raw_at (i j : Fin n) : raw (F:=F) i.val j.val = axis F i j := by
  by_cases e : j = i
  · subst j;simp [raw,axis]
  simp [raw,axis,store,e,Fin.val_inj]
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

