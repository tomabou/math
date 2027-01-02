import NR15.Flag.VirtualMotion
import NR15.Root.MdOutcomes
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

def eligible (z : Shelf F) (i : ℕ) := z.cut i && decide (z.owner i = i)
def roster (z : Shelf F) : Ids := enumerate (eligible z) z.width

theorem hit_site (h : i ∈ c.hidden) : ∃ l α, c.Site l α ∧ i ∈ α.zone := by
  induction c with
  | real => exact False.elim h
  | cut => exact ⟨_,_,⟨rfl,rfl⟩,h⟩
  | rise _ _ u => exact u h
  | merge _ _ u v =>
    rcases h with h|h
    · obtain ⟨l,α,t,d⟩ := u h
      exact ⟨l,α,.inl t,d⟩
    obtain ⟨l,α,t,d⟩ := v h
    exact ⟨l,α,.inr t,d⟩

structure Valid (Γ : V → Spin.Structure (Fin n)) (a : Ids) (jv : V → Fin n) (z : Shelf F) : Prop where
  width : z.width = n
  listing : ∃ e : Fin a.1 ≃ V, ∀ i, a.2 i.val = (jv (e i)).val
  area : ∀ g, ∀ i : Fin n,
    z.cut i.val = true ∧ z.owner i.val = (jv g).val ↔ i ∈ (Γ g).zone

theorem valid (m : Named c ρ Γ jv time) (v : Shelf.Ok z c f ρ π p χ Q A K) :
    Valid (Γ:=Γ) (roster z) jv z := by
  have owner (i : Fin n) (h : i ∈ c.hidden) :
      ∃ g, i ∈ (Γ g).zone ∧ z.owner i.val = (jv g).val := by
    obtain ⟨l,α,p,w⟩ := hit_site h
    obtain ⟨g,rfl,_⟩ := m.covers l α p
    exact ⟨g,w,(v.names i).trans (congrArg Fin.val ((same_hidden v.labels h).trans (m.name _ _ w)))⟩
  have area (g : V) (i : Fin n) :
      z.cut i.val = true ∧ z.owner i.val = (jv g).val ↔ i ∈ (Γ g).zone := by
    constructor
    · rintro ⟨u,h⟩
      obtain ⟨k,a,q⟩ := owner i ((v.virtual _).mp u)
      exact (m.unique (Fin.ext (q.symm.trans h))) ▸ a
    intro h
    have a := (m.hit g).below h
    exact ⟨(v.virtual _).mpr a,(v.names i).trans (congrArg Fin.val
      ((same_hidden v.labels a).trans (m.name _ _ h)))⟩
  have list : Lists (eligible z) n (roster z) := by
    rw [← v.width]
    exact enumerate_spec _ _
  have listed (i : Fin (roster z).1) : ∃ g, (roster z).2 i.val = (jv g).val := by
    obtain ⟨b,h⟩ := list.valid _ i.isLt
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨g,_,t⟩ := owner ⟨_,b⟩ ((v.virtual _).mp h.1)
    exact ⟨g,h.2.symm.trans t⟩
  choose d y using listed
  have inj : Function.Injective d := by
    intro i k e
    apply Fin.ext
    exact list.inject _ i.isLt _ k.isLt ((y _).trans (by rw [e,y k]))
  have onto : Function.Surjective d := by
    intro g
    have b : eligible z (jv g).val = true := by
      simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,area,m.inside]
    obtain ⟨k,h,t⟩ := list.all _ (jv g).isLt b
    exact ⟨⟨k,h⟩,m.unique (Fin.ext ((y ⟨k,h⟩).symm.trans t))⟩
  exact ⟨v.width,⟨Equiv.ofBijective d ⟨inj,onto⟩,y⟩,area⟩

theorem counted (m : Named c ρ Γ jv time) (v : Shelf.Ok z c f ρ π p χ Q A K) :
    (roster z).1 ≤ Fintype.card {i // χ i = true} := by
  obtain ⟨e,_⟩ := (valid m v).listing
  have live (g : V) : ∃ i ∈ (Γ g).zone, χ i = true :=
    lasting_dark v.lasting (m.hit g) _ (m.inside g) (m.fixed g)
  choose p h y using live
  rw [← Fintype.card_fin (roster z).1,Fintype.card_congr e]
  apply Fintype.card_le_of_injective (fun g => (⟨p g,y g⟩ : {i // χ i = true}))
  intro g k eq
  have a : p g = p k := congrArg Subtype.val eq
  exact m.unique ((m.name _ _ (h g)).symm.trans (a ▸ m.name _ _ (h k)))

def touch (μ : Replace.Packet F) (i k : ℕ) (v : ℕ × ℕ) :=
  if has μ i k then (min v.1 k,v.2-(μ.2.1.2 k).2.2.2.1.toNat) else v

def search (μ : Replace.Packet F) (r i : ℕ) :=
  scan (μ.1,r) (touch μ i) μ.1

theorem find_spec (μ : Replace.Packet F) (r i : ℕ) :
    (search μ r i).1 ≤ μ.1 ∧
    ((search μ r i).1 < μ.1 → has μ i (search μ r i).1 = true) ∧
    (∀ k < μ.1, has μ i k → (search μ r i).1 ≤ k) ∧
    (search μ r i).2 = r - allowance μ i := by
  have a (k : ℕ) (p : k ≤ μ.1) :
      let u := scan (μ.1,r) (touch μ i) k
      u.1 ≤ μ.1 ∧ (u.1 < μ.1 → has μ i u.1 = true) ∧
      (∀ o < k, has μ i o → u.1 ≤ o) ∧ u.2 = r - account μ i k := by
    induction k with
    | zero => simp [scan,account]
    | succ k ih =>
      obtain ⟨b,g,m,y⟩ := ih (by omega)
      simp only [scan,account_add,touch]
      split
      · next h =>
          simp only
          refine ⟨(min_le_left _ _).trans b,?_,?_,by simp [y,Nat.sub_sub]⟩
          · intro u
            rcases min_choice (scan (μ.1,r) (touch μ i) k).1 k with q|q
            · rw [q] at u ⊢
              exact g u
            rw [q];exact h
          intro o d t
          rcases Nat.lt_succ_iff_lt_or_eq.mp d with d|rfl
          · exact (min_le_left _ _).trans (m _ d t)
          exact min_le_right _ _
      next h =>
        rw [Nat.add_zero]
        refine ⟨b,g,?_,y⟩
        intro o d x
        rcases Nat.lt_succ_iff_lt_or_eq.mp d with d|rfl
        · exact m o d x
        exact False.elim (h x)
  exact a _ le_rfl

end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

