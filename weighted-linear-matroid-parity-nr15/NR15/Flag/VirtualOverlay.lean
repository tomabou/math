import NR15.Flag.VirtualScheme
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

namespace Queue.Plan
variable {I : Finset ℕ} {w : Set (Fin n) → Prop} {idx : ℕ}

theorem reached (u : Queue.Plan wt Γ top bot time o k c t S) (h : g ∈ S) :
    ∃ α, c.Site (time g) α ∧ α.zone = (Γ g).zone := by
  induction u with
  | real => simp at h
  | cut v _ y =>
    rw [mem_singleton] at h
    subst g
    exact ⟨_,⟨y.symm,rfl⟩,v⟩
  | merge _ _ _ l r =>
    rcases mem_union.mp h with v|v
    · obtain ⟨α,a,b⟩ := l v; exact ⟨α,.inl a,b⟩
    obtain ⟨α,a,b⟩ := r v; exact ⟨α,.inr a,b⟩
  | rise _ _ x => exact x h

theorem listed (u : Queue.Plan wt Γ top bot time o k c t S) (h : c.Site l α) :
    ∃ g ∈ S, α.zone = (Γ g).zone := by
  induction u with
  | real => exact h.elim
  | cut v _ _ => exact ⟨_,mem_singleton_self _,(congrArg Spin.Structure.zone h.2).symm.trans v⟩
  | merge _ _ _ l r =>
    rcases h with v|v
    · obtain ⟨g,a,b⟩ := l v;exact ⟨g,mem_union_left _ a,b⟩
    obtain ⟨g,a,b⟩ := r v;exact ⟨g,mem_union_right _ a,b⟩
  | rise _ _ x => exact x h

theorem alive_bound (u : Queue.Plan (bead q jv) Γ top bot time o k c t S)
    (v : ∀ g, jv g ∈ (Γ g).zone) (h : g ∈ S) (y : Room q r c) :
    q (jv g) ≤ r := by
  induction u generalizing r with
  | real => simp at h
  | cut a _ t =>
    rw [mem_singleton] at h
    subst g
    exact (y.2 _ (a.symm ▸ v _)).le
  | merge _ _ _ lhs rhs => exact (mem_union.mp h).elim (fun g₁ => lhs g₁ y.1) (fun g₁ => rhs g₁ y.2)
  | @rise _ _ _ _ l _ _ _ x => exact (x (r:=r-l.toNat) h y).trans (Nat.sub_le ..)

theorem chosen (u : Queue.Plan (bead q jv) Γ top bot time o k c t S)
    (v : ∀ g, jv g ∈ (Γ g).zone)
    (a : Room q r c) (y : Choice w (gauge r) k d (place r c) I)
    (h : g ∈ S) (p : 0 < bead q jv g) : bot g ∈ I := by
  have pos : 0 < q (jv g) := by unfold bead at p;split at p <;> omega
  induction u generalizing r d I with
  | real => simp at h
  | cut b m _ =>
    rw [mem_singleton] at h
    subst g
    have e := a.2 _ (b.symm ▸ v _)
    rw [place,ite_eq_right (show r ≠ 0 by omega)] at y
    cases y with
    | hold => simp [Upper.nodes,m]
    | rise _ child => cases child
  | merge x _ _ l f =>
    rw [place] at y
    cases y with
    | merge m t =>
      rw [layout_size x v a.1] at t
      rcases mem_union.mp h with p|p
      · exact mem_union_left _ (l a.1 m p)
      exact mem_union_right _ (f a.2 t p)
  | @rise _ _ _ _ l _ x _ f =>
    rw [place] at y
    cases y with
    | hold j _ =>
      have := win_iff.mp j
      have := x.alive_bound (r:=r-l.toNat) v h a
      omega
    | rise _ child =>
      rw [move] at child
      exact f a child h

end Queue.Plan
def Internal (κ : Archive F (Fin n)) : Upper (Fin n) → ℕ → Prop
  | .real _, _ => True
  | .cut _ _, _ => True
  | .merge c d, k => Internal κ c k ∧ Internal κ d (k+c.nodes) ∧
      κ.Span k (k+c.nodes) c.zone ∧ Disjoint c.zone d.zone
  | .rise _ c, k => Internal κ c k

theorem internal (v : Upper.Taped κ.Known b o c ρ π p s Q A) : Internal κ c o := by
  induction v with
  | real => trivial
  | cut => trivial
  | merge a _ y u v => exact ⟨u,v,a.span,y⟩
  | raise _ _ _ _ _ _ _ _ _ _ h => exact h
  | adjust _ _ _ h => exact h

theorem Queue.Plan.cleared (u : Queue.Plan (bead q jv) Γ top bot time o k c t S)
    (v : ∀ g, jv g ∈ (Γ g).zone) (a : Room q r c) (h : g ∈ S)
    (v₀ : Internal κ (place r c) k)
    (x : κ.Fresh k c.zone) : κ.Fresh (bot g) (Γ g).zone := by
  induction u generalizing r with
  | real => simp at h
  | cut b m _ =>
    rw [mem_singleton] at h
    subst g
    rw [m,← b]
    exact x
  | @merge o k α β c d S T u w y l b =>
    change Internal κ (.merge (place r c) (place r d)) k at v₀
    obtain ⟨a₁,a₂,p₀,sep⟩ := v₀
    rw [layout_size u v a.1] at a₂ p₀
    rw [zone] at p₀
    rw [zone,zone] at sep
    rcases mem_union.mp h with z|z
    · exact l a.1 z a₁ (x.sub Set.subset_union_left)
    exact b a.2 z a₂ (x.next sep p₀)
  | @rise _ _ _ _ l _ _ _ f => exact f (r:=r-l.toNat) a h v₀ x


variable {B : Base V n} {D : V → Act F n} {f : Fin n → Fin n}
local notation "emb" => Function.Embedding.refl (Fin n)

open Upper.Align NR15.Root.Mid NR15.Flag.Lobby NR53.Branched.Refill
variable {relation : Fin n → Fin n → Prop} {z : Shelf F} {fee : Mem ℤ}
    {χ : Fin n → Bool} {K : Form F (Fin n → F)}

open NR15.Flag.Glass NR53.Branched.UpperFile
namespace Registry
variable {a : Ids} {i₀ : ℕ}

def Extra (f : Mem ℕ) (n k : ℕ) := ∀ i < n, f i ≠ k

structure Overlay (n : ℕ) (μ ν : Replace.Packet F) (π π₁ : Fin n → ℤ)
    (f : Mem ℕ) (I : Finset ℕ) : Prop where
  order : Stretch.Mapped μ.1 ν.1 f
  flags : ∀ k < μ.1, ν.2.1.2 (f k) = μ.2.1.2 k
  cols : ∀ k < μ.1, ν.2.2 (f k) = μ.2.2 k
  selected : ∀ k < ν.1, Extra f μ.1 k → k ∈ I
  firstAt : ∀ k < ν.1, Extra f μ.1 k → (orderTag n ν).Fresh k (Old.area n ν k)
  alone : ∀ k < ν.1, Extra f μ.1 k → ∀ i, i ≠ (ν.2.1.2 k).1 → ν.2.2 k i = 0
  rates : ∀ i, (∀ k < ν.1, Extra f μ.1 k → i ∉ Old.area n ν k) → π i = π₁ i

namespace Scheme
variable (x : Scheme V z c ρ r)
local notation "sink" => routes z r
local notation "sink₁" => tape (sink) z

theorem present (g : V) : g ∈ x.used := by
  obtain ⟨j,h,e⟩ := x.list.listed ((x.names.moved x.sort).hit g)
  have a := x.names.uniq g j (e ▸ x.names.inside g)
  exact a.symm ▸ h

theorem overlay {I : Finset ℕ} {w : Set (Fin n) → Prop}
    (v : Shelf.Ok z c f ρ π p χ Q A K) (h : Strong c)
    (y : Choice w (gauge r) 0 d x.result I) :
    Overlay n z.old (sink₁) π (x.adjust π) (sink).2.1 I := by
  have m := x.names.directory.inj
  have a := x.pass
  have mark (g) := x.list.chosen x.names.inside x.room y (x.present g)
  have clean (g) := x.list.cleared (κ:=orderTag n (sink₁)) x.names.inside x.room (x.present g)
    (v₀:=internal (x.consistent v h).tape.taped)
    (x:=fun _ u => False.elim ((Nat.not_lt_zero _) u))
  have extra (k) (p₀ : k < (sink₁).1) (h₀ : Extra (sink).2.1 z.old.1 k) :
      ∃ g, 0 < bead (q₀ z.old r) x.center g ∧
        Queue.inset (bead (q₀ z.old r) x.center) (gate z.old r x.center)
          (code x.center) g = k := by
    rcases a.complete m p₀ with ⟨j,h₁,e⟩|⟨j,h₁,e⟩
    · exact (h₀ j h₁ e).elim
    exact ⟨x.relabel j,(a.token j).mp h₁,(a.branch j).symm.trans e⟩
  have region (g) (e : 0 < bead (q₀ z.old r) x.center g) :
      Old.area n (sink₁)
        (Queue.inset (bead (q₀ z.old r) x.center) (gate z.old r x.center)
          (code x.center) g) = (x.parts g).zone := by
    have b := (a.added m e).2
    ext i
    have f := congrArg (fun t => t.1.2.2.2.2 i.val) b
    exact (iff_of_eq (congrArg (· = true) f)).trans (a.valid.area_iff g i)
  refine ⟨⟨fun _ b => a.top_lt b,fun _ _ e b => a.order e b.le⟩,?_,?_,?_,?_,?_,?_⟩
  · intro k b;rw [a.top_entry b.le];exact congrArg Prod.fst (a.copied b).2
  · intro k b;rw [a.top_entry b.le];exact congrArg Prod.snd (a.copied b).2
  · intro k b y₀
    obtain ⟨g,e,rfl⟩ := extra k b y₀
    exact mark g e
  · intro k b y₀
    obtain ⟨g,e,rfl⟩ := extra k b y₀
    rw [region g e]
    exact clean g
  · intro k b y₀ i d
    obtain ⟨g,e,rfl⟩ := extra k b y₀
    have b := (a.added m e).2
    have t : _ = code x.center g := congrArg (fun y => y.1.1) b
    have s : _ = raw (F:=F) (code x.center g) := congrArg Prod.snd b
    exact (congrFun s i).trans (store_other _ _ (fun u => d (u.trans t.symm)))
  intro i d
  by_cases b : i ∈ c.hidden
  · obtain ⟨l,α,h₀,k⟩ := hit_site b
    obtain ⟨g,rfl,_⟩ := x.names.covers _ _ h₀
    have g₀ : q₀ z.old r (x.center g) = 0 := by
      by_contra u
      have e : 0 < bead (q₀ z.old r) x.center g := by simp [bead,u]
      exact d _ (a.added m e).1 (fun j r => by rw [a.top_entry r.le]; exact Queue.split_slots e)
        (by rw [region g e];exact k)
    have z₀ := (x.names.moved x.sort).clock x.room k
    simp [adjust,shift,z₀,g₀,stretch]
  exact (x.external b).symm
end Scheme
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

