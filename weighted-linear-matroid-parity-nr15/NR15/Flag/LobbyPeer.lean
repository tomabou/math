import NR15.Flag.LobbyDocket
import NR15.Root.MdBroad
import NR53.PeelPeer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} {t : ℕ}
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR53.Wedge.Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
    {P₀ P₁ P₂ : FamilyOut F (Fin n)}
    {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ζ : Upper (Fin n)} {N : Wedge.Form F (Fin n → F)}

open NR15.Root.Weave NR53.Wedge.Spin.Fold

def localPeer (a : Layout p S n) (c : Upper (Fin n)) (i : Fin n) :=
  if i ∈ c.hidden then i else a.peer i

theorem partners_local (a : Layout p S n) (c : Upper (Fin n)) :
    Lobby.Partners a c (localPeer a c) := by
  intro i b v
  rw [localPeer,ite_eq_right v,Layout.peer_leg]

theorem real_color (h : α.Pairs (mates a)) (u : α.uniform σ) (g : i ∈ α.zone) :
    σ (a.peer i) = σ i := by
  induction α with
  | void => exact g.elim
  | pair j k =>
    obtain ⟨j',b,rfl,rfl⟩ := (show mates a j k from h)
    rcases g with rfl|rfl
    · rw [Layout.peer_leg];exact Eq.symm u
    rw [Layout.peer_leg,Bool.not_not];exact u
  | merge _ _ b d => exact g.elim (b h.1 u.1) (d h.2 u.2)
  | stretchBy _ _ t => exact t h u g

theorem live_color (h : c.full.Pairs (mates a)) (u : c.uniform σ) (g : i ∈ c.zone)
    (b : i ∉ c.hidden) : σ (a.peer i) = σ i := by
  induction c with
  | real α => exact real_color (α:=α) h u g
  | cut => exact (b g).elim
  | merge _ _ v w =>
    rcases g with t|t
    · exact v h.1 u.1 t (fun x => b (.inl x))
    exact w h.2 u.2 t (fun x => b (.inr x))
  | rise _ _ v => exact v h u g b

theorem peer_color {χ : Fin n → Bool} (s : Space a c) (u : c.uniform (signs χ))
    (i : Fin n) : χ (localPeer a c i) = χ i := by
  rw [localPeer]
  split
  · rfl
  rename_i b
  by_cases h : i ∈ c.zone
  · have e := live_color s.pairs u h b
    cases r : χ (a.peer i) <;> cases t : χ i <;> simp [signs,r,t] at e ⊢
  rw [Layout.peer_other (by rwa [← s.cover])]

theorem spacious (s : Strong c) (h : c.FitsLeaves π σ) : Mixed.Spacious c := by
  induction c with
  | real α =>
    change α.Pairs (fun _ _ => True)
    clear s h
    induction α with
    | void | pair => trivial
    | merge _ _ x y => exact ⟨x,y⟩
    | stretchBy _ _ x => exact x
  | cut l α =>
    intro i j b
    obtain ⟨k,u,_⟩ := h.1
    obtain ⟨t,v,w⟩ := h.2.2 k u
    have a := b u
    have d := b v
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a d
    apply s
    refine ⟨i,j,Set.Subset.antisymm b ?_⟩
    intro x r
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at r
    grind
  | merge _ _ b d => exact ⟨b s.1 h.1,d s.2 h.2⟩
  | rise _ _ t => exact t s.1 h

end NR15.Flag.Lobby
